import IGBlueprint.Lib.N1_1LiftAS
import IGBlueprint.Lib.PathMeasurable
import InteractingSLE.Spec.Restart.ChartMeasRandom
import InteractingSLE.Spec.Restart.ChartMeasPath
import InteractingSLE.Spec.Restart.ChartMeas

/-!
# Node 1.1, step 1: the hull map of a prefix is measurable (IG.tex 221-232)

The prefix `x` of a chord is read through its path `zx x` in `ℂ`. On the measurable event `Pre`
the random compact set `Khat x = zx x '' [0,1]` (`∅` off `Pre`) is observed through its dyadic
hits, and its union with the lower half plane is connected. Leo's `Restart.ChartMeasRandom` then
makes the domain events `{z ∈ ℍ \ fill(Khat x)}` and the mapping-out function `g_x` measurable
(Carathéodory kernel convergence of the dyadic outer approximations). Here this is made joint in
`(x, z)` (`measurableSet_memD`, `measurable_gD`): a point is in the domain iff it is in the domain of
one dyadic cover, and `g_x z` is a forward limit along a dense sequence
(`Restart.measurable_of_tendsto_nhdsWithin`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open QuantumZipper (H Hbar)
open scoped NNReal

namespace IGBlueprint.Lib.N1_1

open IGBlueprint InteractingSLE InteractingSLE.YuanCharacterisation

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable
  PathMeasurable.sph_borel

local notation "I" => unitInterval

/-! ### Measurable readings of a curve -/

theorem measurable_run (s : ℝ) : Measurable fun c : Curve => c.run s := by
  have hev : ∀ u : I, Measurable fun c : Curve => c.rep u := fun u =>
    (continuous_eval_const u).measurable.comp CurveRepMeasurable.measurable_rep
  unfold Curve.run
  by_cases h : s ∈ I
  · simp only [dif_pos h]
    exact hev _
  · simp only [dif_neg h]
    split_ifs
    · exact hev 0
    · exact hev 1

theorem measurable_value : Measurable value := by
  classical
  refine measurable_of_isOpen fun U hU => ?_
  have hc : ContinuousOn value {p : Sph | p ≠ OnePoint.infty} := fun p hp => by
    obtain ⟨w, rfl⟩ := OnePoint.ne_infty_iff_exists.1 hp
    exact (continuousAt_value w).continuousWithinAt
  have hopen : IsOpen {p : Sph | p ≠ OnePoint.infty} := isOpen_ne
  obtain ⟨V, hV, hVe⟩ := (_root_.continuousOn_iff'.1 hc) U hU
  have : value ⁻¹' U = (V ∩ {p : Sph | p ≠ OnePoint.infty}) ∪
      ({OnePoint.infty} ∩ {_p : Sph | (0 : ℂ) ∈ U}) := by
    ext p
    by_cases hp : p = OnePoint.infty
    · subst hp
      simp only [mem_preimage, mem_union, mem_inter_iff, mem_setOf_eq, ne_eq, not_true_eq_false,
        and_false, mem_singleton_iff, true_and, false_or]
      rfl
    · have h1 : p ∈ value ⁻¹' U ∩ {p : Sph | p ≠ OnePoint.infty} ↔
          p ∈ V ∩ {p : Sph | p ≠ OnePoint.infty} := by rw [hVe]
      simp only [mem_inter_iff, mem_setOf_eq, ne_eq, hp, not_false_eq_true, and_true,
        mem_preimage] at h1
      simp only [mem_preimage, mem_union, mem_inter_iff, mem_setOf_eq, ne_eq, hp,
        not_false_eq_true, and_true, mem_singleton_iff, false_and, or_false]
      exact h1
  rw [this]
  exact (hV.measurableSet.inter hopen.measurableSet).union
    ((measurableSet_singleton _).inter (MeasurableSet.const _))

theorem measurable_zx (s : ℝ) : Measurable fun x : Curve => zx x s :=
  measurable_value.comp (measurable_run s)

/-! ### The prefix event -/

theorem pre_iff (x : Curve) : Pre x ↔ x.start = pt 0 ∧ x.trace ⊆ closure half ∧
    ∃ m : ℕ, x.trace ⊆ {p : Sph | 1 / ((m : ℝ) + 1) ≤ dist p OnePoint.infty} := by
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine ⟨h1, h2, ?_⟩
    have hc : IsCompact x.trace := isCompact_Icc.image_of_continuousOn (N1_2.continuousOn_run x)
    have hne : x.trace.Nonempty := ⟨x.run 0, 0, unitInterval.zero_mem, rfl⟩
    obtain ⟨p, hp, hmin⟩ := hc.exists_isMinOn hne (continuous_id.dist continuous_const).continuousOn
    have hpos : 0 < dist p OnePoint.infty := by
      obtain ⟨s, hs, rfl⟩ := hp
      exact dist_pos.2 (h3 s hs)
    obtain ⟨m, hm⟩ := exists_nat_one_div_lt hpos
    exact ⟨m, fun q hq => hm.le.trans (isMinOn_iff.1 hmin q hq)⟩
  · rintro ⟨h1, h2, m, h3⟩
    refine ⟨h1, h2, fun s hs he => ?_⟩
    have h4 : 1 / ((m : ℝ) + 1) ≤ dist (x.run s) OnePoint.infty := h3 ⟨s, hs, rfl⟩
    have h0 : dist (x.run s) OnePoint.infty = 0 := by rw [he]; exact dist_self _
    have : (0 : ℝ) < 1 / ((m : ℝ) + 1) := by positivity
    linarith

theorem measurableSet_pre : MeasurableSet {x : Curve | Pre x} := by
  have e : {x : Curve | Pre x} = {x | x.start = pt 0} ∩ {x | x.trace ⊆ closure half} ∩
      ⋃ m : ℕ, {x : Curve | x.trace ⊆ {p : Sph | 1 / ((m : ℝ) + 1) ≤ dist p OnePoint.infty}} := by
    ext x
    simp only [mem_setOf_eq, mem_inter_iff, mem_iUnion, pre_iff, and_assoc]
  rw [e]
  refine ((N4_3Start.measurableSet_start _).inter
    (N17_2Chart.isClosed_traceIn isClosed_closure).measurableSet).inter
    (MeasurableSet.iUnion fun m => (N17_2Chart.isClosed_traceIn ?_).measurableSet)
  exact isClosed_le continuous_const (continuous_id.dist continuous_const)

/-! ### The random compact set of the prefix -/

open Classical in
/-- The image of the prefix on `Pre`, `∅` otherwise. -/
def Khat (x : Curve) : Set ℂ := if Pre x then zx x '' Icc 0 1 else ∅

theorem Khat_of_pre {x : Curve} (hx : Pre x) : Khat x = zx x '' Icc 0 1 := by
  simp [Khat, hx]

theorem Kx_of_pre {x : Curve} (hx : Pre x) : Kx x = fillH (Khat x) := by
  rw [Khat_of_pre hx]; rfl

theorem isCompact_Khat (x : Curve) : IsCompact (Khat x) := by
  by_cases hx : Pre x
  · rw [Khat_of_pre hx]
    exact isCompact_Icc.image_of_continuousOn hx.cont
  · simp [Khat, hx]

theorem isPreconnected_Khat (x : Curve) : IsPreconnected (Khat x ∪ Restart.lowerHalf) := by
  have hL : IsPreconnected Restart.lowerHalf :=
    (convex_halfSpace_le Complex.imLm.isLinear (0 : ℝ)).isPreconnected
  by_cases hx : Pre x
  · rw [Khat_of_pre hx]
    refine IsPreconnected.union 0 ⟨0, unitInterval.zero_mem, hx.zero⟩
      Restart.zero_mem_lowerHalf ?_ hL
    exact (isPreconnected_Icc.image _ hx.cont)
  · simp only [Khat, hx, if_false, empty_union]
    exact hL

/-- The prefix path read on `ℝ≥0`. -/
def zxN (x : Curve) (t : ℝ≥0) : ℂ := zx x t

theorem zxN_cont {x : Curve} (hx : Pre x) : ContinuousOn (zxN x) (Iic 1) := by
  refine hx.cont.comp NNReal.continuous_coe.continuousOn fun t ht => ?_
  exact ⟨t.2, by exact_mod_cast (show t ≤ 1 from ht)⟩

theorem image_zxN {x : Curve} : zxN x '' Iic 1 = zx x '' Icc 0 1 := by
  ext z
  constructor
  · rintro ⟨t, ht, rfl⟩
    exact ⟨t, ⟨t.2, by exact_mod_cast (show t ≤ 1 from ht)⟩, rfl⟩
  · rintro ⟨s, hs, rfl⟩
    refine ⟨⟨s, hs.1⟩, ?_, rfl⟩
    show (⟨s, hs.1⟩ : ℝ≥0) ≤ 1
    exact_mod_cast hs.2

theorem isDyadicHitMeasurable_Khat : Restart.IsDyadicHitMeasurable Khat := by
  intro n k
  have h := Restart.measurableSet_inter_exists_mem measurableSet_pre
    (f := zxN) (fun t => measurable_zx t) (c := fun _ => (1 : ℝ≥0)) measurable_const
    (fun x hx => zxN_cont hx) (Restart.isClosed_dyadicSquare n k)
    (Restart.PairData.dyadicSquare_nonempty n k)
  convert h using 1
  ext x
  simp only [mem_setOf_eq, mem_inter_iff]
  by_cases hx : Pre x
  · rw [Khat_of_pre hx, ← image_zxN]
    constructor
    · rintro ⟨z, hz, t, ht, rfl⟩
      exact ⟨hx, t, ht, hz⟩
    · rintro ⟨-, t, ht, hz⟩
      exact ⟨_, hz, t, ht, rfl⟩
  · simp [Khat, hx]

/-! ### The domain and the mapping-out function, jointly -/

/-- The domain `ℍ \ fill(Khat x)`. -/
def Dom (x : Curve) : Set ℂ := H \ fillH (Khat x)

theorem isHPHull_Khat (x : Curve) : IsHPHull (fillH (Khat x)) :=
  isHPHull_fillH_of_isPreconnected (isCompact_Khat x).isBounded (isPreconnected_Khat x)

theorem isOpen_Dom (x : Curve) : IsOpen (Dom x) := (isHPHull_Khat x).2.2.1

theorem measurableSet_memD : MeasurableSet {p : Curve × ℂ | p.2 ∈ Dom p.1} := by
  have hK := isDyadicHitMeasurable_Khat
  have hKb : ∀ x, Bornology.IsBounded (Khat x) := fun x => (isCompact_Khat x).isBounded
  have heq : {p : Curve × ℂ | p.2 ∈ Dom p.1} = ⋃ n : ℕ,
      ⋃ S ∈ range fun x => Restart.dyadicIdx n (Khat x),
        ((fun x => Restart.dyadicIdx n (Khat x)) ⁻¹' {S}) ×ˢ
          {z : ℂ | z ∈ H \ fillH (Restart.coverOf n S)} := by
    ext ⟨x, z⟩
    simp only [mem_setOf_eq, mem_iUnion, mem_prod, mem_preimage, mem_singleton_iff,
      exists_prop, mem_range]
    constructor
    · intro hz
      have h := mem_iInter.not.1 (show z ∉ ⋂ n, fillH (Restart.dyadicCover n (Khat x)) by
        rw [Restart.iInter_fillH_dyadicCover (isCompact_Khat x)]; exact hz.2)
      obtain ⟨n, hn⟩ := not_forall.1 h
      exact ⟨n, _, ⟨x, rfl⟩, rfl, hz.1, hn⟩
    · rintro ⟨n, S, -, hS, hz, hn⟩
      rw [← hS] at hn
      exact ⟨hz, fun h => hn (Restart.fillH_subset_fillH_dyadicCover n h)⟩
  rw [heq]
  refine MeasurableSet.iUnion fun n => MeasurableSet.biUnion
    (Restart.countable_range_dyadicIdx hKb n) fun S hS => ?_
  refine (Restart.measurableSet_dyadicIdx_eq hK n S).prod ?_
  obtain ⟨x, rfl⟩ := hS
  exact (Restart.isHPHull_fillH_dyadicCover (hKb x) (isPreconnected_Khat x) n).2.2.1.measurableSet

theorem measurableSet_memD_at (z : ℂ) : MeasurableSet {x : Curve | z ∈ Dom x} :=
  Restart.measurableSet_mem_H_diff_fillH isDyadicHitMeasurable_Khat isCompact_Khat z

open Classical in
/-- The mapping-out function of the prefix on its domain, `0` off it. -/
def gD (p : Curve × ℂ) : ℂ := if p.2 ∈ Dom p.1 then ConformalImage.mapOut (fillH (Khat p.1)) p.2 else 0

theorem continuousOn_mapOut (x : Curve) :
    ContinuousOn (ConformalImage.mapOut (fillH (Khat x))) (Dom x) :=
  (ConformalImage.isMapOut_mapOut (isHPHull_Khat x)).1.1.continuousOn

theorem measurable_gD : Measurable gD := by
  classical
  set D' : Curve × ℂ → Set ℂ := fun ω => if ω.2 ∈ Dom ω.1 then Dom ω.1 else univ with hD'
  set f' : Curve × ℂ → ℂ → ℂ := fun ω =>
    if ω.2 ∈ Dom ω.1 then ConformalImage.mapOut (fillH (Khat ω.1)) else fun _ => 0 with hf'
  have hmD := measurableSet_memD
  have hDo : ∀ ω, IsOpen (D' ω) := fun ω => by
    simp only [hD']
    split_ifs
    · exact isOpen_Dom _
    · exact isOpen_univ
  have hDm : ∀ z, MeasurableSet {ω | z ∈ D' ω} := fun z => by
    have e : {ω : Curve × ℂ | z ∈ D' ω} =
        {ω | ω.2 ∈ Dom ω.1} ∩ (Prod.fst ⁻¹' {x | z ∈ Dom x}) ∪ {ω | ω.2 ∈ Dom ω.1}ᶜ := by
      ext ω
      simp only [hD', mem_setOf_eq, mem_union, mem_inter_iff, mem_preimage, mem_compl_iff]
      split_ifs with h <;> simp [h]
    rw [e]
    exact (hmD.inter ((measurableSet_memD_at z).preimage measurable_fst)).union hmD.compl
  have hfm : ∀ z, Measurable ({ω | z ∈ D' ω}.indicator fun ω => f' ω z) := fun z => by
    have hL := (Restart.measurable_indicator_mapOut isDyadicHitMeasurable_Khat isCompact_Khat
      isPreconnected_Khat z).comp (measurable_fst : Measurable (Prod.fst : Curve × ℂ → Curve))
    have e : ({ω | z ∈ D' ω}.indicator fun ω => f' ω z) = {ω : Curve × ℂ | ω.2 ∈ Dom ω.1}.indicator
        (({x : Curve | z ∈ H \ fillH (Khat x)}.indicator
          fun x => ConformalImage.mapOut (fillH (Khat x)) z) ∘ Prod.fst) := by
      funext ω
      by_cases h : ω.2 ∈ Dom ω.1
      · have hD : D' ω = Dom ω.1 := if_pos h
        have hF : f' ω = ConformalImage.mapOut (fillH (Khat ω.1)) := if_pos h
        rw [indicator_of_mem (show ω ∈ {ω : Curve × ℂ | ω.2 ∈ Dom ω.1} from h)]
        by_cases hz : z ∈ Dom ω.1
        · rw [indicator_of_mem (show ω ∈ {ω | z ∈ D' ω} by show z ∈ D' ω; rw [hD]; exact hz),
            Function.comp_apply,
            indicator_of_mem (show ω.1 ∈ {x : Curve | z ∈ H \ fillH (Khat x)} from hz), hF]
        · rw [indicator_of_notMem (show ω ∉ {ω | z ∈ D' ω} by show z ∉ D' ω; rw [hD]; exact hz),
            Function.comp_apply,
            indicator_of_notMem (show ω.1 ∉ {x : Curve | z ∈ H \ fillH (Khat x)} from hz)]
      · have hD : D' ω = univ := if_neg h
        have hF : f' ω = fun _ => 0 := if_neg h
        rw [indicator_of_notMem (show ω ∉ {ω : Curve × ℂ | ω.2 ∈ Dom ω.1} from h),
          indicator_of_mem (show ω ∈ {ω | z ∈ D' ω} by show z ∈ D' ω; rw [hD]; exact mem_univ z),
          hF]
    rw [e]
    exact hL.indicator hmD
  have hw := Restart.measurable_of_tendsto_nhdsWithin (D := D') (f := f') (q := Prod.snd)
    (w := gD) hDo hDm hfm measurable_snd (fun ω => by
      simp only [hD']
      split_ifs with h
      · exact subset_closure h
      · exact subset_closure (mem_univ _)) (fun ω => by
      simp only [hD', hf', gD]
      split_ifs with h
      · exact ((continuousOn_mapOut ω.1) ω.2 h).tendsto
      · exact tendsto_const_nhds)
  exact hw

end IGBlueprint.Lib.N1_1
