import IGBlueprint.Lib.S2_N11_4MiddleRead
import IGBlueprint.Lib.N42_2_Avoid
import IGBlueprint.Lib.S2_N11_4ArrStage
import IGBlueprint.Lib.N14_1Avoid
import IGBlueprint.Lib.N5_1Full
import IGBlueprint.Lib.N7_4FinLMA
import IGBlueprint.Lib.N6_4FinFollow
import IGBlueprint.Lib.CurveRepMeasurable
import IGBlueprint.Lib.N27_5SitesBorel
import IGBlueprint.Lib.N24_5I
import IGBlueprint.Lib.N4_1Meas
import IGBlueprint.Lib.N4_5I
import IGBlueprint.Lib.N1_1Join
import IGBlueprint.Lib.N42_1FinMMap

/-!
# The test set of the middle comparison of 11.4

`midTest` is the set `Kp` of `MiddleStmt`: the chord, stopped at its first hit of `v` in the second
box, is simple, its open trace is in the half plane and off the flanks, it ends on `v`, both central
parts begin in the compact sets and its crossing of the second box is in the compact set.  Every
recorded arc is tested, a chord beginning with a recorded arc is tested, and for almost every chord
what is read of a tested chord is a recorded arc.  `midRead_clauses` is the whole block of
`MiddleStmt` which speaks of `rd`, `phys` and `Kp`.
-/

open MeasureTheory Set Filter Topology
open scoped unitInterval

namespace IGBlueprint.Lib.N11_4

open IGBlueprint IGBlueprint.Lib

local instance : BorelSpace Sph := ⟨rfl⟩

attribute [local instance] IGBlueprint.Lib.CurveBorel.sphMetric
  IGBlueprint.Lib.CurveBorel.sph_secondCountable

/-! ## Measurability -/

/-- A compact family of curves is closed among the parametrised paths. -/
theorem isClosed_raw_of_compactCurves {K : Set Curve} (h : compactCurves K) :
    IsClosed (Curve.ofRaw ⁻¹' K) := by
  refine IsSeqClosed.isClosed fun f γ hf hγ => ?_
  obtain ⟨c, hc, u, hu, hl⟩ := h.2 (fun n => Curve.ofRaw (f n)) hf
  have h1 : Tendsto (fun n => dist (Curve.ofRaw (f (u n))) (Curve.ofRaw γ)) atTop (𝓝 0) := by
    have h2 : Tendsto (fun n => Real.pi / 2 * dist (f (u n)) γ) atTop (𝓝 0) := by
      have := (tendsto_iff_dist_tendsto_zero.1 (hγ.comp hu.tendsto_atTop)).const_mul (Real.pi / 2)
      rwa [mul_zero] at this
    refine squeeze_zero (fun n => dist_nonneg) (fun n => ?_) h2
    rw [Lib.CurveBorel.dist_ofRaw]
    exact Lib.CurveBorel.matchCost_le_dist _ _
  have h3 : Tendsto (fun n => dist (Curve.ofRaw (f (u n))) c) atTop (𝓝 0) := hl
  have h4 : dist c (Curve.ofRaw γ) ≤ 0 := by
    have h5 := h3.add h1
    rw [add_zero] at h5
    exact ge_of_tendsto' h5 fun n => dist_triangle_left _ _ _
  have : c = Curve.ofRaw γ := dist_le_zero.1 h4
  show Curve.ofRaw γ ∈ K
  rw [← this]
  exact hc

/-- To begin in a closed family of curves is a measurable event. -/
theorem measurableSet_startIn {K : Set Curve} (hK : IsClosed (Curve.ofRaw ⁻¹' K)) (e : End) (n m : ℝ) :
    MeasurableSet {c : Curve | startIn K e n m c} := by
  set T : Set (RawCurve × I) := {p | Curve.ofRaw (N27_5.partRaw p.1 0 p.2) ∈ K ∧
    p.1 p.2 ∉ e.near (-n) ∧ ∀ v : I, p.1 (max p.2 v) ∉ e.near (-m)} with hTdef
  have h1 : Continuous fun p : RawCurve × I => N27_5.partRaw p.1 0 (p.2 : ℝ) := by
    refine ContinuousMap.continuous_of_continuous_uncurry _ ?_
    have hc : Continuous fun q : (RawCurve × I) × I =>
        (q.1.1, N27_5.affClock (0, (q.1.2 : ℝ), q.2)) :=
      (continuous_fst.comp continuous_fst).prodMk (N27_5.affClock.continuous.comp
        (continuous_const.prodMk ((continuous_subtype_val.comp
          (continuous_snd.comp continuous_fst)).prodMk continuous_snd)))
    exact continuous_eval.comp hc
  have h2 : Continuous fun p : RawCurve × I => p.1 p.2 := continuous_eval
  have hT : IsClosed T := by
    have h3 : ∀ v : I, Continuous fun p : RawCurve × I => p.1 (max p.2 v) := fun v =>
      continuous_eval.comp (continuous_fst.prodMk (continuous_snd.max continuous_const))
    rw [hTdef]
    simp only [setOf_and, setOf_forall]
    exact (hK.preimage h1).inter
      ((((N10_9Fin.isOpen_near e (-n)).isClosed_compl).preimage h2).inter
        (isClosed_iInter fun v => ((N10_9Fin.isOpen_near e (-m)).isClosed_compl).preimage (h3 v)))
  have hS : IsClosed (Prod.fst '' T) := isClosedMap_fst_of_compactSpace _ hT
  have e1 : {c : Curve | startIn K e n m c} = Curve.rep ⁻¹' (Prod.fst '' T) := by
    ext c
    constructor
    · rintro ⟨t, ht, hK', hn, hm⟩
      refine ⟨(c.rep, ⟨t, ht⟩), ⟨?_, ?_, fun v => ?_⟩, rfl⟩
      · rw [N27_5.part_eq_ofRaw] at hK'
        exact hK'
      · have := N17_2Chart.run_coe c ⟨t, ht⟩
        exact this ▸ hn
      · have h4 := hm ((max ⟨t, ht⟩ v : I) : ℝ)
          ⟨(le_max_left (⟨t, ht⟩ : I) v), (max (⟨t, ht⟩ : I) v).2.2⟩
        rwa [N17_2Chart.run_coe] at h4
    · rintro ⟨⟨γ, t⟩, ⟨hK', hn, hm⟩, rfl : γ = c.rep⟩
      refine ⟨t, t.2, ?_, ?_, fun u hu => ?_⟩
      · rw [N27_5.part_eq_ofRaw]
        exact hK'
      · rw [N17_2Chart.run_coe]
        exact hn
      · have hu0 : u ∈ I := ⟨t.2.1.trans hu.1, hu.2⟩
        have h4 := hm ⟨u, hu0⟩
        have h5 : max t (⟨u, hu0⟩ : I) = ⟨u, hu0⟩ := max_eq_right hu.1
        rw [h5] at h4
        have h6 := N17_2Chart.run_coe c ⟨u, hu0⟩
        exact h6 ▸ h4
  rw [e1]
  exact Lib.CurveRepMeasurable.measurable_rep hS.measurableSet

theorem measurable_zoomEnd_level (e : End) :
    Measurable fun p : ℝ × Curve => zoomEnd e p.1 p.2 := by
  have hc : ∀ h : ℝ, Continuous (dilation (Real.exp (-(e.sign * h)))) := fun h =>
    (Lib.N14_2.dilationHomeo (Real.exp_pos _)).continuous
  have hco : Continuous fun q : (ℝ × RawCurve) × I =>
      dilation (Real.exp (-(e.sign * q.1.1))) (q.1.2 q.2) := by
    have h1 : Continuous fun q : (ℝ × RawCurve) × I => -(e.sign * q.1.1) :=
      (continuous_const.mul (continuous_fst.comp continuous_fst)).neg
    have h2 : Continuous fun q : (ℝ × RawCurve) × I => q.1.2 q.2 :=
      continuous_eval.comp ((continuous_snd.comp continuous_fst).prodMk continuous_snd)
    exact continuous_dilation_exp.comp (h1.prodMk h2)
  set G : ℝ × RawCurve → RawCurve := fun q =>
    ⟨fun u => dilation (Real.exp (-(e.sign * q.1))) (q.2 u), (hc q.1).comp q.2.continuous⟩
    with hG
  have hGc : Continuous G := ContinuousMap.continuous_of_continuous_uncurry _ hco
  have h3 : Measurable fun p : ℝ × Curve => (p.1, p.2.rep) :=
    measurable_fst.prodMk (Lib.CurveRepMeasurable.measurable_rep.comp measurable_snd)
  have h4 : Measurable fun q : ℝ × RawCurve => Curve.ofRaw (G q) :=
    N42_1Fin.measurable_ofRaw.comp hGc.measurable
  have e1 : (fun p : ℝ × Curve => zoomEnd e p.1 p.2) =
      (fun q : ℝ × RawCurve => Curve.ofRaw (G q)) ∘ fun p : ℝ × Curve => (p.1, p.2.rep) :=
    funext fun p => N24_5.map_eq_ofRaw p.2 (hc p.1)
  rw [e1]
  exact h4.comp h3

section Compose

variable {α : Type} [MeasurableSpace α]

theorem measurable_zoom_comp (e : End) {h : α → ℝ} {a : α → Curve} (hh : Measurable h)
    (ha : Measurable a) : Measurable fun p => zoomEnd e (h p) (a p) := by
  have e1 : (fun p => zoomEnd e (h p) (a p)) =
      (fun q : ℝ × Curve => zoomEnd e q.1 q.2) ∘ fun p => (h p, a p) := funext fun _ => rfl
  rw [e1]
  exact (measurable_zoomEnd_level e).comp (hh.prodMk ha)

theorem measurable_rev_comp {a : α → Curve} (ha : Measurable a) :
    Measurable fun p => (a p).rev := by
  have h1 : Measurable fun c : Curve => c.part 1 0 := Lib.CurveMeas.measurable_part.comp
    (measurable_id.prodMk (measurable_const.prodMk measurable_const))
  have e1 : (fun p => (a p).rev) = (fun c : Curve => c.part 1 0) ∘ a := funext fun _ => rfl
  rw [e1]
  exact h1.comp ha

theorem measurable_join_comp {a b : α → Curve} (ha : Measurable a) (hb : Measurable b) :
    Measurable fun p => (a p).join (b p) := by
  have e1 : (fun p => (a p).join (b p)) =
      (fun q : Curve × Curve => q.1.join q.2) ∘ fun p => (a p, b p) := funext fun _ => rfl
  rw [e1]
  exact Lib.CurveMeas.measurable_join.comp (ha.prodMk hb)

theorem measurable_through_comp {V : Set Sph} (hV : IsClosed V) {a : α → Curve}
    (ha : Measurable a) : Measurable fun p => (a p).through V := by
  have e1 : (fun p => (a p).through V) = (fun c : Curve => c.through V) ∘ a := funext fun _ => rfl
  rw [e1]
  exact (Lib.N37_3.measurable_through hV).comp ha

end Compose

/-- The times away from both ends. -/
def midTimes (n : ℕ) : Set I := {u | 1 / ((n : ℝ) + 2) ≤ (u : ℝ) ∧ (u : ℝ) ≤ 1 - 1 / ((n : ℝ) + 2)}

theorem isCompact_midTimes (n : ℕ) : IsCompact (midTimes n) :=
  ((isClosed_le continuous_const continuous_subtype_val).inter
    (isClosed_le continuous_subtype_val continuous_const)).isCompact

theorem openTrace_subset_iff (c : Curve) (U : Set Sph) :
    c.openTrace ⊆ U ↔ ∀ n, ∀ u ∈ midTimes n, c.rep u ∈ U := by
  constructor
  · intro h n u hu
    have h0 : (0 : ℝ) < 1 / ((n : ℝ) + 2) := by positivity
    rw [← N17_2Chart.run_coe]
    exact h ⟨u, ⟨h0.trans_le hu.1, by linarith [hu.2]⟩, rfl⟩
  · rintro h _ ⟨s, hs, rfl⟩
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (lt_min hs.1 (sub_pos.2 hs.2))
    have h1 : 1 / ((n : ℝ) + 2) ≤ 1 / ((n : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) (by linarith)
    have hs' : s ∈ I := ⟨hs.1.le, hs.2.le⟩
    have h2 := h n ⟨s, hs'⟩ ⟨h1.trans (hn.le.trans (min_le_left _ _)),
      by
        have := h1.trans (hn.le.trans (min_le_right _ _))
        show s ≤ 1 - 1 / ((n : ℝ) + 2)
        linarith⟩
    have h3 := N17_2Chart.run_coe c ⟨s, hs'⟩
    exact h3 ▸ h2

theorem measurableSet_openSubset {U : Set Sph} (hU : IsOpen U) :
    MeasurableSet {c : Curve | c.openTrace ⊆ U} := by
  have e1 : {c : Curve | c.openTrace ⊆ U} =
      ⋂ n, Curve.rep ⁻¹' {γ : RawCurve | MapsTo γ (midTimes n) U} := by
    ext c
    rw [mem_iInter]
    exact openTrace_subset_iff c U
  rw [e1]
  exact MeasurableSet.iInter fun n => Lib.CurveRepMeasurable.measurable_rep
    (ContinuousMap.isOpen_setOf_mapsTo (isCompact_midTimes n) hU).measurableSet

theorem measurableSet_openOff :
    MeasurableSet {p : Curve × Curve | Disjoint p.1.openTrace p.2.trace} := by
  set W : ℕ → Set (RawCurve × RawCurve) := fun n =>
    {q | ∀ u ∈ midTimes n, ∀ v : I, q.1 u ≠ q.2 v} with hW
  have hWo : ∀ n, IsOpen (W n) := by
    intro n
    have hB : IsClosed {r : (RawCurve × RawCurve) × (I × I) |
        r.2.1 ∈ midTimes n ∧ r.1.1 r.2.1 = r.1.2 r.2.2} := by
      refine ((isCompact_midTimes n).isClosed.preimage
        (continuous_fst.comp continuous_snd)).inter (isClosed_eq ?_ ?_)
      · exact continuous_eval.comp ((continuous_fst.comp continuous_fst).prodMk
          (continuous_fst.comp continuous_snd))
      · exact continuous_eval.comp ((continuous_snd.comp continuous_fst).prodMk
          (continuous_snd.comp continuous_snd))
    have h1 := isClosedMap_fst_of_compactSpace _ hB
    have e2 : W n = (Prod.fst '' {r : (RawCurve × RawCurve) × (I × I) |
        r.2.1 ∈ midTimes n ∧ r.1.1 r.2.1 = r.1.2 r.2.2})ᶜ := by
      ext q
      constructor
      · rintro h ⟨⟨q', u, v⟩, ⟨hu, he⟩, rfl⟩
        exact h u hu v he
      · intro h u hu v he
        exact h ⟨(q, u, v), ⟨hu, he⟩, rfl⟩
    rw [e2]
    exact h1.isOpen_compl
  have e1 : {p : Curve × Curve | Disjoint p.1.openTrace p.2.trace} =
      ⋂ n, (fun p : Curve × Curve => (p.1.rep, p.2.rep)) ⁻¹' W n := by
    ext p
    have h1 : Disjoint p.1.openTrace p.2.trace ↔ p.1.openTrace ⊆ (p.2.trace)ᶜ :=
      subset_compl_iff_disjoint_right.symm
    rw [mem_setOf_eq, h1, openTrace_subset_iff, mem_iInter]
    refine forall_congr' fun n => forall₂_congr fun u _ => ?_
    constructor
    · intro h v he
      exact h ⟨v, v.2, (N17_2Chart.run_coe p.2 v).trans he.symm⟩
    · rintro h ⟨s, hs, he⟩
      have h6 := N17_2Chart.run_coe p.2 ⟨s, hs⟩
      exact h ⟨s, hs⟩ (he.symm.trans h6)
  rw [e1]
  have hm : Measurable fun p : Curve × Curve => (p.1.rep, p.2.rep) :=
    (Lib.CurveRepMeasurable.measurable_rep.comp measurable_fst).prodMk
      (Lib.CurveRepMeasurable.measurable_rep.comp measurable_snd)
  exact MeasurableSet.iInter fun n => hm (hWo n).measurableSet

/-! ## The test set -/

/-- What the test asks of what is read, `a`, under the record `z`. -/
def midGood (J₀ J₁ : Junction) (κ : Shape) (z : (ℝ × ℝ) × Key) (a : Curve) : Prop :=
  a.Simple ∧ a.openTrace ⊆ half ∧ (∀ t, Disjoint a.openTrace (z.2.1 t).trace) ∧
    (zoomEnd J₁.e (z.1.2 + (J₁.box κ).off) a).finish ∈ (J₁.box κ).F.box.v ∧
    startIn (J₀.box κ).K J₀.e (20 * J₀.L) (15 * J₀.L)
      (z.2.2.join (zoomEnd J₀.e (z.1.1 + (J₀.box κ).off) a)) ∧
    startIn (J₁.box κ).K J₁.e (20 * J₁.L) (15 * J₁.L)
      (zoomEnd J₁.e (z.1.2 + (J₁.box κ).off) a).rev ∧
    (zoomEnd J₁.e (z.1.2 + (J₁.box κ).off) a).rev.through (J₁.box κ).F.box.w ∈ (J₁.box κ).F.K ∧
    Disjoint ((J₁.box κ).F.box.fromW (zoomEnd J₁.e (z.1.2 + (J₁.box κ).off) a).rev).trace
      ((J₁.box κ).F.box.F '' {q ∈ EndBox.frame | q.re ≤ 3/2 ∧ |q.im| ≤ 2}) ∧
    Disjoint (zoomEnd J₀.e (z.1.1 + (J₀.box κ).off) a).trace
      (interior ((J₀.box κ).F.box.F '' {q ∈ EndBox.frame | q.re ≤ 3/2 ∧ |q.im| ≤ 2}))

/-- The set `Kp` of `MiddleStmt`. -/
def midTest (J₀ J₁ : Junction) (κ : Shape) : Set (((ℝ × ℝ) × Key) × Curve) :=
  {p | midGood J₀ J₁ κ p.1 (midRead J₁ κ p)}

theorem box_closed {J : Junction} (hJ : J.OK) {κ : Shape} (hκ : J.allows κ) :
    IsClosed (Curve.ofRaw ⁻¹' (J.box κ).K) := by
  cases κ with
  | walk s => exact isClosed_raw_of_compactCurves (hJ.central.edgeCompact _ s hκ).1
  | redraw => exact isClosed_raw_of_compactCurves (hJ.central.midCompact _).1
  | free => exact isClosed_raw_of_compactCurves (hJ.central.midCompact _).1

theorem box_valid {J : Junction} (hJ : J.OK) {κ : Shape} (hκ : J.allows κ) :
    (J.box κ).F.box.valid ∧ compactCurves (J.box κ).F.K := by
  have h := (box_data hJ hκ).1.valid
  exact ⟨h.1, h.2.2.2.2.2.2.1⟩

theorem isCompact_core {B : EndBox} (hB : B.valid) :
    IsCompact (B.F '' {q ∈ EndBox.frame | q.re ≤ 3/2 ∧ |q.im| ≤ 2}) := by
  have h : IsCompact {q ∈ EndBox.frame | q.re ≤ 3/2 ∧ |q.im| ≤ 2} := by
    have e : {q ∈ EndBox.frame | q.re ≤ 3/2 ∧ |q.im| ≤ 2} =
        (Icc (-4 : ℝ) 5 ×ℂ Icc (-4) 4) ∩ ({q | q.re ≤ 3/2} ∩ {q | |q.im| ≤ 2}) := by
      ext q
      simp only [EndBox.frame, Complex.mem_reProdIm, mem_inter_iff, mem_ofPred_eq, abs_le]
      exact Iff.rfl
    rw [e]
    exact (isCompact_Icc.reProdIm isCompact_Icc).inter_right
      ((isClosed_le Complex.continuous_re continuous_const).inter
        (isClosed_le Complex.continuous_im.abs continuous_const))
  exact h.image_of_continuousOn (hB.1.mono fun q hq => hq.1)

theorem measurableSet_midGood {α : Type} [MeasurableSpace α] {J₀ J₁ : Junction} (hJ₀ : J₀.OK)
    (hJ₁ : J₁.OK) {κ : Shape} (hκ₀ : J₀.allows κ) (hκ₁ : J₁.allows κ) {z : α → (ℝ × ℝ) × Key}
    {a : α → Curve} (hz : Measurable z) (ha : Measurable a) :
    MeasurableSet {p | midGood J₀ J₁ κ (z p) (a p)} := by
  have h0 : Measurable fun p => (z p).1.1 + (J₀.box κ).off :=
    (measurable_fst.comp (measurable_fst.comp hz)).add_const _
  have h1 : Measurable fun p => (z p).1.2 + (J₁.box κ).off :=
    (measurable_snd.comp (measurable_fst.comp hz)).add_const _
  have hc : ∀ t, Measurable fun p => (z p).2.1 t := fun t =>
    (measurable_pi_apply t).comp (measurable_fst.comp (measurable_snd.comp hz))
  have hx : Measurable fun p => (z p).2.2 := measurable_snd.comp (measurable_snd.comp hz)
  have z0 := measurable_zoom_comp J₀.e h0 ha
  have z1 := measurable_zoom_comp J₁.e h1 ha
  have z2 := measurable_rev_comp z1
  have hj := measurable_join_comp hx z0
  have m1 : MeasurableSet {p | (a p).Simple} := N4_5I.measurableSet_simple.preimage ha
  have m2 : MeasurableSet {p | (a p).openTrace ⊆ half} :=
    (measurableSet_openSubset N17_2Far.isOpen_half).preimage ha
  have m3 : MeasurableSet {p | ∀ t, Disjoint (a p).openTrace ((z p).2.1 t).trace} := by
    have e1 : {p | ∀ t, Disjoint (a p).openTrace ((z p).2.1 t).trace} =
        ⋂ t, (fun p => (a p, (z p).2.1 t)) ⁻¹'
          {q : Curve × Curve | Disjoint q.1.openTrace q.2.trace} := by
      ext p
      simp only [mem_iInter]
      rfl
    have e2 : (⋂ t, (fun p => (a p, (z p).2.1 t)) ⁻¹'
          {q : Curve × Curve | Disjoint q.1.openTrace q.2.trace}) =
        (fun p => (a p, (z p).2.1 .left)) ⁻¹'
            {q : Curve × Curve | Disjoint q.1.openTrace q.2.trace} ∩
          (fun p => (a p, (z p).2.1 .right)) ⁻¹'
            {q : Curve × Curve | Disjoint q.1.openTrace q.2.trace} := by
      ext p
      simp only [mem_iInter, mem_inter_iff]
      exact ⟨fun h => ⟨h _, h _⟩, fun h t => by cases t <;> [exact h.1; exact h.2]⟩
    rw [e1, e2]
    exact (measurableSet_openOff.preimage (ha.prodMk (hc _))).inter
      (measurableSet_openOff.preimage (ha.prodMk (hc _)))
  have m4 : MeasurableSet {p | (zoomEnd J₁.e ((z p).1.2 + (J₁.box κ).off) (a p)).finish ∈
      (J₁.box κ).F.box.v} :=
    (N1_1.measurable_finish
      (N11_3Fin.v_closed (box_valid hJ₁ hκ₁).1).measurableSet).preimage z1
  have m5 := (measurableSet_startIn (box_closed hJ₀ hκ₀) J₀.e (20 * J₀.L) (15 * J₀.L)).preimage hj
  have m6 := (measurableSet_startIn (box_closed hJ₁ hκ₁) J₁.e (20 * J₁.L) (15 * J₁.L)).preimage z2
  have m7 := (box_valid hJ₁ hκ₁).2.1.preimage
    (measurable_through_comp (N11_3Fin.w_closed (box_valid hJ₁ hκ₁).1) z2)
  have m8 := (N4_1.measurableSet_disjoint_trace
    (isCompact_core (box_valid hJ₁ hκ₁).1)).preimage
      ((N11_3Fin.meas_fromW (box_valid hJ₁ hκ₁).1).comp z2)
  have m9 : MeasurableSet {p | Disjoint (zoomEnd J₀.e ((z p).1.1 + (J₀.box κ).off) (a p)).trace
      (interior ((J₀.box κ).F.box.F '' {q ∈ EndBox.frame | q.re ≤ 3/2 ∧ |q.im| ≤ 2}))} := by
    have h := (N42_2.measurableSet_trace_closed (isOpen_interior (s :=
      (J₀.box κ).F.box.F '' {q ∈ EndBox.frame | q.re ≤ 3/2 ∧ |q.im| ≤ 2})).isClosed_compl).preimage z0
    simpa only [preimage_ofPred_eq, subset_compl_iff_disjoint_right] using h
  exact ((measurableSet_setOf.1 m1).and ((measurableSet_setOf.1 m2).and
    ((measurableSet_setOf.1 m3).and ((measurableSet_setOf.1 m4).and
    ((measurableSet_setOf.1 m5).and ((measurableSet_setOf.1 m6).and
      ((measurableSet_setOf.1 m7).and ((measurableSet_setOf.1 m8).and
        (measurableSet_setOf.1 m9))))))))).setOf

theorem measurableSet_midTest {J₀ J₁ : Junction} (hJ₀ : J₀.OK) (hJ₁ : J₁.OK) {κ : Shape}
    (hκ₀ : J₀.allows κ) (hκ₁ : J₁.allows κ) : MeasurableSet (midTest J₀ J₁ κ) :=
  measurableSet_midGood hJ₀ hJ₁ hκ₀ hκ₁ measurable_fst
    (measurable_midRead J₁ κ (box_valid hJ₁ hκ₁).1)

/-! ## Recorded arcs are tested -/

theorem region_off {x : MidChord}
    (h : IsComp (half \ ((⋃ t, (x.c t).trace) ∪ x.P.trace)) x.d.region) :
    x.d.region ⊆ half ∧ ∀ t, Disjoint x.d.region (x.c t).trace := by
  obtain ⟨z, -, hz⟩ := h
  have h1 : x.d.region ⊆ half \ ((⋃ t, (x.c t).trace) ∪ x.P.trace) :=
    hz ▸ connectedComponentIn_subset _ _
  refine ⟨fun y hy => (h1 hy).1, fun t => disjoint_left.2 fun y hy hyt => (h1 hy).2 ?_⟩
  exact Or.inl (mem_iUnion.2 ⟨t, hyt⟩)

theorem midTest_of_arc {J₀ J₁ : Junction} {κ : Shape} (hF : (J₁.box κ).F.box.valid) {x : MidChord}
    (hreg : IsComp (half \ ((⋃ t, (x.c t).trace) ∪ x.P.trace)) x.d.region) {m : Curve}
    (h : x.Arc J₀ J₁ κ m) : (x.record J₀ κ, m) ∈ midTest J₀ J₁ κ := by
  have hr := region_off hreg
  show midGood J₀ J₁ κ (x.record J₀ κ) (midRead J₁ κ (x.record J₀ κ, m))
  rw [midRead_arc hF h]
  exact ⟨h.simple, h.inside.trans hr.1, fun t => (hr.2 t).mono_left h.inside, h.finish,
    h.central₀, h.central₁, h.crossing₁, h.center₁, h.center₀⟩

/-! ## What is read of a tested chord is an arc -/

/-- The chord misses every rational interval on which the word reads `0`. -/
theorem ae_miss_zero {k : ℝ} (hk : ordinary k) {w : Word} (hw : w.ready) (s : Side) :
    ∀ᵐ c ∂chordal k w, ∀ pq : ℚ × ℚ, OpenReading w s (Ioo (pq.1 : ℝ) pq.2) 0 →
      Disjoint c.realTrace (Ioo (pq.1 : ℝ) pq.2) := by
  rw [ae_all_iff]
  intro pq
  by_cases h : OpenReading w s (Ioo (pq.1 : ℝ) pq.2) 0
  · filter_upwards [Lib.N5_1Full.n5_1_full k w s _ 0 hk hw h (N14_1.avoid_nonpos hk)] with c hc _ using hc
  · exact Eventually.of_forall fun c hc => absurd hc h

theorem realPt_closure (x : ℝ) : realPt x ∈ closure half := Lib.N4_5.pt_mem_closure_half
  (show 0 ≤ ((x : ℂ)).im by simp)

theorem isClosed_sides (c : Side → Curve) : IsClosed (⋃ t, (c t).trace) := by
  have e1 : (⋃ t, (c t).trace) = (c .left).trace ∪ (c .right).trace := by
    ext y
    simp only [mem_iUnion, mem_union]
    refine ⟨fun ⟨t, h⟩ => ?_, fun h => h.elim (fun h => ⟨_, h⟩) fun h => ⟨_, h⟩⟩
    cases t
    exacts [Or.inl h, Or.inr h]
  rw [e1]
  exact ((isCompact_Icc.image (N17_2Window.continuous_run _)).isClosed).union
    (isCompact_Icc.image (N17_2Window.continuous_run _)).isClosed

/-- What the test asks gives the clauses of a recorded arc. -/
theorem midRead_ae_arc {J₀ J₁ : Junction} (hJ₀ : J₀.OK) (hJ₁ : J₁.OK) {κ : Shape}
    (hκ₀ : J₀.allows κ) (hκ₁ : J₁.allows κ) {x : MidChord}
    {k : ℝ} (hk : ordinary k) (hgood : x.d.good) (hgoal : x.d.goal = J₁.e.turn (pt 0))
    (hreg : IsComp (half \ ((⋃ t, (x.c t).trace) ∪ x.P.trace)) x.d.region)
    (hoff : ∀ s, ∀ u ∈ s.ray, x.d.f (realPt u) ∉ ⋃ t, (x.c t).trace → x.d.w.cum s |u| = 0) :
    ∀ᵐ m ∂(x.d.law k), (x.record J₀ κ, m) ∈ midTest J₀ J₁ κ →
      x.Arc J₀ J₁ κ (midRead J₁ κ (x.record J₀ κ, m)) := by
  have hF := (box_valid hJ₁ hκ₁).1
  set z := x.record J₀ κ with hz
  set Q : Curve → Prop := fun m => m.start = x.d.launch ∧
    (midGood J₀ J₁ κ z (midRead J₁ κ (z, m)) →
      (midRead J₁ κ (z, m)).openTrace ⊆ x.d.region) with hQdef
  have hopen : IsOpen x.d.region := by
    obtain ⟨y, -, hy⟩ := hreg
    rw [hy]
    refine IsOpen.connectedComponentIn (N17_2Far.isOpen_half.sdiff (IsClosed.union ?_ ?_))
    · exact isClosed_sides x.c
    · exact (isCompact_Icc.image (N17_2Window.continuous_run _)).isClosed
  have hQ : MeasurableSet {m | Q m} := by
    have hr : Measurable fun m => midRead J₁ κ (z, m) :=
      (measurable_midRead J₁ κ hF).comp measurable_prodMk_left
    have h1 : MeasurableSet {m : Curve | m.start = x.d.launch} :=
      N1_1.measurable_start (measurableSet_singleton _)
    have h2 : MeasurableSet {m | midGood J₀ J₁ κ z (midRead J₁ κ (z, m))} :=
      (measurableSet_midTest hJ₀ hJ₁ hκ₀ hκ₁).preimage
        (measurable_prodMk_left : Measurable (Prod.mk z : Curve → _))
    have h3 : MeasurableSet {m | (midRead J₁ κ (z, m)).openTrace ⊆ x.d.region} :=
      (measurableSet_openSubset hopen).preimage hr
    exact h1.inter (h2.imp h3)
  have key : ∀ᵐ m ∂(x.d.law k), Q m := by
    change ∀ᵐ m ∂((chordal k x.d.w).map fun c => c.map x.d.f), Q m
    have hcont : ContinuousOn x.d.f (closure half) := hgood.2.1.2
    have htr : ∀ᵐ c ∂chordal k x.d.w, c.trace ⊆ closure half :=
      (N7_4Fin.ae_start hk.1 hgood.1.1).mono fun c hc => hc.1
    have hg := N17_2Chart.aemeasurable_map N6_4Fin.cpt_half hcont htr
    rw [ae_map_iff hg hQ]
    filter_upwards [N7_4Fin.ae_start hk.1 hgood.1.1, ae_miss_zero hk hgood.1 .left,
      ae_miss_zero hk hgood.1 .right] with c hc hl hr'
    have hmiss : ∀ s : Side, ∀ pq : ℚ × ℚ, OpenReading x.d.w s (Ioo (pq.1 : ℝ) pq.2) 0 →
        Disjoint c.realTrace (Ioo (pq.1 : ℝ) pq.2) := fun s => by
      cases s
      exacts [hl, hr']
    have hstart : (c.map x.d.f).start = x.d.launch := by
      rw [N6_4Fin.start_map_on hc.1 hcont, hc.2]
      rfl
    refine ⟨hstart, fun hG => ?_⟩
    set m := c.map x.d.f with hm
    set a := midRead J₁ κ (z, m) with ha
    intro y hy
    have hyhalf : y ∈ half := hG.2.1 hy
    have hyflank : y ∉ ⋃ t, (x.c t).trace := by
      intro h
      obtain ⟨t, ht⟩ := mem_iUnion.1 h
      exact disjoint_left.1 (hG.2.2.1 t) hy ht
    have hyne : y ≠ x.d.launch := by
      obtain ⟨s, hs, rfl⟩ := hy
      intro he
      have h0 : a.run 0 = x.d.launch := by
        have : a.start = m.start := stopArc_start J₁.e _ hF m
        exact this.trans hstart
      have := hG.1 ⟨hs.1.le, hs.2.le⟩ (left_mem_Icc.2 zero_le_one) (he.trans h0.symm)
      exact hs.1.ne' this
    have hym : y ∈ m.trace := by
      have h1 : y ∈ a.trace := image_mono Ioo_subset_Icc_self hy
      obtain ⟨s, hs, rfl⟩ := Lib.N4_1.trace_through_subset m _ h1
      exact ⟨s, ⟨hs.1, hs.2.trans (Lib.N4_1.firstTime_mem _ _).2⟩, rfl⟩
    rw [hm, N6_4Fin.trace_map_on N6_4Fin.cpt_half hc.1 hcont] at hym
    obtain ⟨q, hq, rfl⟩ := hym
    have hcases : q ∈ half ∨ q = pole ∨ ∃ u : ℝ, q = realPt u := by
      rcases closure_half_cases (hc.1 hq) with h | ⟨w, hw, rfl⟩
      · exact Or.inr (Or.inl h)
      rcases eq_or_lt_of_le hw with h3 | h3
      · refine Or.inr (Or.inr ⟨w.re, ?_⟩)
        show pt w = pt (w.re : ℂ)
        congr 1
        exact Complex.ext rfl h3.symm
      · exact Or.inl ⟨w, h3, rfl⟩
    rcases hcases with h | rfl | ⟨u, rfl⟩
    · exact ⟨q, h, rfl⟩
    · exfalso
      have h1 : x.d.f pole = J₁.e.turn (pt 0) := hgoal
      rw [h1] at hyhalf
      obtain ⟨v, hv, he⟩ := hyhalf
      cases hce : J₁.e <;> rw [hce] at he
      · have h2 : (v : Sph) = pt 0 := he
        have h3 : v = 0 := OnePoint.coe_injective h2
        rw [h3] at hv
        exact lt_irrefl _ (show (0 : ℝ) < (0 : ℂ).im from hv)
      · have h2 : (v : Sph) = exchange (pt 0) := he
        rw [N17_2Ends.exchange_pt_zero] at h2
        exact OnePoint.coe_ne_infty v h2
    · exfalso
      have hu0 : u ≠ 0 := by
        rintro rfl
        exact hyne rfl
      obtain ⟨s, hs⟩ : ∃ s : Side, u ∈ s.ray := by
        rcases lt_or_gt_of_ne hu0 with h | h
        · exact ⟨.left, show 0 < (-1 : ℝ) * u by linarith⟩
        · exact ⟨.right, show 0 < (1 : ℝ) * u by linarith⟩
      have hreal : Continuous fun v : ℝ => realPt v :=
        OnePoint.continuous_coe.comp Complex.continuous_ofReal
      have hfc : Continuous fun v : ℝ => x.d.f (realPt v) :=
        hcont.comp_continuous hreal realPt_closure
      have hcl : IsClosed (⋃ t, (x.c t).trace) := isClosed_sides x.c
      have hN : {v : ℝ | v ∈ s.ray ∧ x.d.f (realPt v) ∉ ⋃ t, (x.c t).trace} ∈ 𝓝 u :=
        ((N14_1.isOpen_ray s).inter (hcl.isOpen_compl.preimage hfc)).mem_nhds ⟨hs, hyflank⟩
      obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 hN
      obtain ⟨p, hp1, hp2⟩ := exists_rat_btwn (show u - ε < u by linarith)
      obtain ⟨r, hr1, hr2⟩ := exists_rat_btwn (show u < u + ε by linarith)
      have hsub : ∀ v ∈ Ioo (p : ℝ) r, v ∈ s.ray ∧ x.d.f (realPt v) ∉ ⋃ t, (x.c t).trace := by
        intro v hv
        refine hball ?_
        rw [Metric.mem_ball, Real.dist_eq, abs_lt]
        constructor <;> linarith [hv.1, hv.2]
      have hOR : OpenReading x.d.w s (Ioo ((p, r).1 : ℝ) (p, r).2) 0 :=
        ⟨isOpen_Ioo, isConnected_Ioo (show (p : ℝ) < r by linarith),
          fun v hv => (hsub v hv).1, fun v hv => hoff s v (hsub v hv).1 (hsub v hv).2⟩
      exact disjoint_left.1 (hmiss s (p, r) hOR) (show u ∈ c.realTrace from hq) ⟨hp2, hr1⟩
  filter_upwards [key] with m hm hmem
  have hG : midGood J₀ J₁ κ z (midRead J₁ κ (z, m)) := hmem
  have hin := hm.2 hG
  set a := midRead J₁ κ (z, m) with ha
  obtain ⟨g1, -, -, g4, g5, g6, g7, g8, g9⟩ := hG
  have hstart : a.start = x.d.launch := (stopArc_start J₁.e _ hF m).trans hm.1
  refine ⟨g1, hstart, hin, g4, ?_, g5, g6, g7, g9, g8⟩
  set h := x.height₁ J₁ κ with hh
  have hc : Continuous (dilation (Real.exp (-(J₁.e.sign * h)))) :=
    (Lib.N14_2.dilationHomeo (Real.exp_pos _)).continuous
  have htr : (zoomEnd J₁.e h a).trace = dilation (Real.exp (-(J₁.e.sign * h))) '' a.trace :=
    Lib.N7_1C.trace_map a hc
  have hfin : (zoomEnd J₁.e h a).finish = dilation (Real.exp (-(J₁.e.sign * h))) a.finish :=
    Lib.N6_3Fin.map_finish_of hc a
  rintro p ⟨hp, hpv⟩
  rw [htr] at hp
  obtain ⟨q, hq, rfl⟩ := hp
  rw [mem_singleton_iff, hfin]
  congr 1
  have haf : a.finish = m.run (m.firstTime
      (dilation (Real.exp (-(J₁.e.sign * h))) ⁻¹' (J₁.box κ).F.box.v)) :=
    N1_1J.part_finish m 0 _
  obtain ⟨t, ht, rfl⟩ := Lib.N4_1.trace_through_subset m
    (dilation (Real.exp (-(J₁.e.sign * h))) ⁻¹' (J₁.box κ).F.box.v) hq
  rw [haf]
  congr 1
  refine le_antisymm ht.2 (csInf_le ⟨0, ?_⟩ (mem_insert_of_mem _ ⟨⟨ht.1, ?_⟩, hpv⟩))
  · rintro r (rfl | hr)
    exacts [zero_le_one, hr.1.1]
  · exact ht.2.trans (Lib.N4_1.firstTime_mem _ _).2

/-- **The block of `MiddleStmt` on the reading maps.** -/
theorem midRead_clauses {J₀ J₁ : Junction} (hJ₀ : J₀.OK) (hJ₁ : J₁.OK) {κ : Shape}
    (hκ₀ : J₀.allows κ) (hκ₁ : J₁.allows κ) {k : ℝ} (hk : ordinary k) :
    ∃ (rd phys : ((ℝ × ℝ) × Key) × Curve → Curve) (Kp : Set (((ℝ × ℝ) × Key) × Curve)),
      Measurable rd ∧ Measurable phys ∧ MeasurableSet Kp ∧
      ∀ (r₀ r₁ : Side → ℝ) (ρ : Side → Sph → ℝ) (N₀ : ℕ) (B₀ : ℝ) (x : MidChord),
        x.OK J₀ J₁ κ r₀ r₁ ρ N₀ B₀ →
          let z := x.record J₀ κ
          (∀ m, x.Arc J₀ J₁ κ m → (z, m) ∈ Kp ∧ phys (z, rd (z, m)) = m) ∧
          (∀ m, (z, m) ∈ Kp → (phys (z, rd (z, m))).Prefix m) ∧
          (∀ᵐ m ∂(x.d.law k), (z, m) ∈ Kp → x.Arc J₀ J₁ κ (phys (z, rd (z, m)))) ∧
          ∀ m c, x.Arc J₀ J₁ κ m → m.Prefix c → (z, c) ∈ Kp ∧ rd (z, c) = rd (z, m) := by
  have hF := (box_valid hJ₁ hκ₁).1
  refine ⟨midRead J₁ κ, Prod.snd, midTest J₀ J₁ κ, measurable_midRead J₁ κ hF, measurable_snd,
    measurableSet_midTest hJ₀ hJ₁ hκ₀ hκ₁, fun r₀ r₁ ρ N₀ B₀ x hx => ?_⟩
  intro z
  refine ⟨fun m hm => ⟨midTest_of_arc hF hx.region hm, midRead_arc hF hm⟩,
    fun m _ => midRead_initial J₁ κ z m,
    midRead_ae_arc hJ₀ hJ₁ hκ₀ hκ₁ hk hx.good hx.goal hx.region hx.off_flanks, fun m c hm hpre => ?_⟩
  have h1 : midRead J₁ κ (z, c) = m := midRead_of_prefix hF hm hpre
  have h2 : midRead J₁ κ (z, m) = m := midRead_arc hF hm
  refine ⟨?_, h1.trans h2.symm⟩
  have h3 : midGood J₀ J₁ κ z (midRead J₁ κ (z, m)) := midTest_of_arc hF hx.region hm
  show midGood J₀ J₁ κ z (midRead J₁ κ (z, c))
  rw [h1, ← h2]
  exact h3

end IGBlueprint.Lib.N11_4
