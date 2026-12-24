import IGBlueprint.Lib.N11_1RepRec
import IGBlueprint.Lib.N11_1WidRDefs
import IGBlueprint.Lib.N11_1WidFin

/-! # Node 11.1 for wider gates with bank means: the record is the path cut at a stop -/

set_option autoImplicit false

set_option linter.unusedSectionVars false
noncomputable section

open MeasureTheory
open ProbabilityTheory
open Set
open Filter
open Topology
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.Wid.N11_1Rep

open IGBlueprint.Lib.N11_1Rep

variable [Tall]

open IGBlueprint
open IGBlueprint.Lib.N11_1FinFin hiding Same Same.symm common_sub core_bij core_closed core_cont
  core_image core_inj core_zero dom_point excl_iff excl_imp fw gate_right left_limit leg near_common
  point_dom rect_rails right_limit same_gate same_record stay_core wall_closed wall_iff wall_imp
  wall_sub
open IGBlueprint.Lib.Wid.N11_1FinFin
open IGBlueprint.Lib.N11_1FinHit
open IGBlueprint.Lib.N11_1FinCur (cutE cutE_coe cutE_life)
open IGBlueprint.Lib.N14_4 (mapOnTrace mapOnTrace_apply measurable_mapOnTrace)

variable {n N : ℕ} {k δ B : ℝ} {P : Partition n} {S : PrefixStop}

/-- The closed common part. -/
def Kc (P : Partition n) : Set Sph := P.core '' closure half

/-- The curves on which nothing is decided yet. -/
def Keep (P : Partition n) (S : PrefixStop) : Set Curve :=
  {c | c.trace ⊆ Kc P ∧ Disjoint c.trace P.wall ∧ c.map P.into ∉ S.hits}

/-- The decided curves. -/
def Dec (P : Partition n) (S : PrefixStop) : Set Curve := (Keep P S)ᶜ

theorem kc_compact (h : P.valid N B δ) : IsCompact (Kc P) := half_compact.image_of_continuousOn (core_cont h)

theorem into_cont (h : P.valid N B δ) : ContinuousOn P.into (Kc P) :=
  N14_1.continuousOn_inverseOn half_compact (core_cont h) (core_inj h)

section

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable CurveMeas.sph_borel

attribute [-instance] curveTopology

end

theorem keep_meas (h : P.valid N B δ) (hS : S.Valid) : MeasurableSet (Keep P S) := by
  have h1 : MeasurableSet {c : Curve | c.trace ⊆ Kc P} :=
    meas_sub (kc_compact h).isClosed
  have h2 := N19_1Rep.meas_miss (wall_closed h)
  have h3 := (measurable_mapOnTrace (kc_compact h) (into_cont h)) hS.1.compl
  convert h1.inter (h2.inter h3) using 1
  ext c
  constructor
  · rintro ⟨a, b, d⟩
    exact ⟨a, b, by rw [mem_preimage, mapOnTrace_apply a]; exact d⟩
  · rintro ⟨a, b, d⟩
    rw [mem_preimage, mapOnTrace_apply a] at d
    exact ⟨a, b, d⟩

theorem dec_up (h : P.valid N B δ) (hS : S.Valid) : Upward (Dec P S) where
  meas := (keep_meas h hS).compl
  up c hc d hcd hd := by
    refine hc ⟨(prefix_sub hcd).trans hd.1, hd.2.1.mono_left (prefix_sub hcd), fun hh => hd.2.2 ?_⟩
    have h1 := prefix_map hcd ((into_cont h).mono hd.1)
    exact ((hS.2.2 _ hh).2 _ (StrongMarkov.prefix_trans (hS.2.2 _ hh).1 h1)).1

variable {a : Stage} {γ : ℝ → Sph} {ρ : ℝ → ℝ≥0} {σ : ℝ≥0 → ℝ}

/-- **The record in the physical half-plane is the path cut at the first decided time.** -/
theorem read_cut (h : P.valid N B δ) (hS : S.Valid) (ha : Reg a)
    (hi : InjOn a.η {t : ℝ≥0 | (t : ℝ≥0∞) < a.life}) :
    (P.read S a.path).trace ⊆ closure half ∧ ((P.read S a.path).map P.core).Prefix a.path ∧
      cutE a (stop (Dec P S) a) = (P.read S a.path).map P.core := by
  obtain ⟨γ, ρ, σ, p⟩ := exists_par ha.gen ha.pos
  have L := leg h p ha.gen hi
  obtain ⟨τ, t1, t2, t3, t4, t5⟩ := L.first half_compact
  have hcy : ContinuousOn (P.into ∘ γ) (Icc 0 τ) := L.pull half_compact t1.2 t4
  have hr : P.read S a.path = cl S (upTo (P.into ∘ γ) τ) := by
    rw [← show ((Curve.ofFun γ).through P.wall).map P.into = upTo (P.into ∘ γ) τ from t5, p.path]
    rfl
  -- the record is a part of the path
  have inj : ∀ v u : ℝ, 0 ≤ v → v < u → u ≤ τ → upTo (P.into ∘ γ) v ≠ upTo (P.into ∘ γ) u :=
    fun v u h0 hvu hu e => by
      have e1 := congrArg Curve.trace e
      rw [trace_upTo h0 (hcy.mono (Icc_subset_Icc_right (hvu.le.trans hu))),
        trace_upTo (h0.trans hvu.le) (hcy.mono (Icc_subset_Icc_right hu))] at e1
      have hw : (v + u) / 2 ∈ Icc 0 u := ⟨by linarith, by linarith⟩
      obtain ⟨x, hx, hxe⟩ := e1.symm.subset (mem_image_of_mem _ hw)
      have b1 := N14_1.inverseOn_spec (t4 x ⟨hx.1, hx.2.trans (hvu.le.trans hu)⟩)
      have b2 := N14_1.inverseOn_spec (t4 ((v + u) / 2) ⟨hw.1, hw.2.trans hu⟩)
      have e2 : γ x = γ ((v + u) / 2) := by
        rw [← b1.2, ← b2.2]
        exact congrArg P.core hxe
      have := L.simple ⟨hx.1, by linarith [hx.2, t1.2]⟩ ⟨hw.1, by linarith [t1.2]⟩ e2
      linarith [hx.2]
  obtain ⟨u, hu, hru, hend, hmem, hlt⟩ : ∃ u ∈ Icc 0 τ, P.read S a.path = upTo (P.into ∘ γ) u ∧
      (upTo (P.into ∘ γ) τ ∉ S.hits → u = τ) ∧
      (upTo (P.into ∘ γ) τ ∈ S.hits → upTo (P.into ∘ γ) u ∈ S.hits) ∧
      ∀ v, 0 ≤ v → v < u → upTo (P.into ∘ γ) v ∉ S.hits := by
    have hup : ∀ v ∈ Icc 0 τ, (upTo (P.into ∘ γ) v).Prefix (upTo (P.into ∘ γ) τ) := fun v hv =>
      (prefix_upTo t1.1 hcy).2 ⟨v, hv, rfl⟩
    by_cases hy : upTo (P.into ∘ γ) τ ∈ S.hits
    · have hr' : P.read S a.path = S.cut (upTo (P.into ∘ γ) τ) := by rw [hr, cl, ite_eq_left hy]
      obtain ⟨u, hu, e⟩ := (prefix_upTo t1.1 hcy).1 (hS.2.2 _ hy).1
      refine ⟨u, hu, hr'.trans e, fun h => absurd hy h, fun _ => ?_, fun v h0 hvu hv => ?_⟩
      · have e' : S.cut (upTo (P.into ∘ γ) τ) = upTo (P.into ∘ γ) u := e
        rw [← e']; exact ((hS.2.2 _ hy).2 _ (N43_1Fin.prefix_refl _)).1
      · obtain ⟨c1, c2⟩ := hS.2.2 _ hv
        have c3 := (c2 _ (StrongMarkov.prefix_trans c1 (hup v ⟨h0, hvu.le.trans hu.2⟩))).2
        rw [e] at c3
        rw [← c3] at c1
        obtain ⟨x, hx, hxe⟩ := (prefix_upTo h0 (hcy.mono (Icc_subset_Icc_right (hvu.le.trans hu.2)))).1 c1
        exact inj x u hx.1 (hx.2.trans_lt hvu) hu.2 hxe.symm
    · refine ⟨τ, ⟨t1.1, le_rfl⟩, by rw [hr, cl, ite_eq_right hy], fun _ => rfl, fun h => absurd h hy,
        fun v h0 hv hh => hy ?_⟩
      obtain ⟨c1, c2⟩ := hS.2.2 _ hh
      exact (c2 _ (StrongMarkov.prefix_trans c1 (hup v ⟨h0, hv.le⟩))).1
  have huI : u ∈ unitInterval := ⟨hu.1, hu.2.trans t1.2⟩
  have hin : ∀ v ∈ Icc 0 u, γ v ∈ P.core '' closure half := fun v hv => t4 v ⟨hv.1, hv.2.trans hu.2⟩
  have hmap : (P.read S a.path).map P.core = upTo γ u := by
    rw [hru]; exact L.push half_compact hu.1 huI.2 hin
  have hback : ∀ v ∈ Icc 0 u, (upTo γ v).map P.into = upTo (P.into ∘ γ) v := fun v hv => by
    refine map_upTo hv.1 (p.cont.mono (Icc_subset_Icc_right (hv.2.trans huI.2))) ((into_cont h).mono ?_)
    rintro _ ⟨x, hx, rfl⟩
    exact hin x ⟨hx.1, hx.2.trans hv.2⟩
  have htr : ∀ v ∈ Icc 0 u, (upTo γ v).trace = γ '' Icc 0 v := fun v hv =>
    trace_upTo hv.1 (p.cont.mono (Icc_subset_Icc_right (hv.2.trans huI.2)))
  have low : ∀ t : ℝ≥0, (t : ℝ≥0∞) < a.life → σ t < u → a.segment t ∉ Dec P S := fun t ht htu => by
    have hv : σ t ∈ Icc 0 u := ⟨(p.smem t ht).1.1, htu.le⟩
    rw [segment_upTo p ht, Dec, notMem_compl_iff]
    refine ⟨?_, ?_, ?_⟩
    · rw [htr _ hv]
      rintro _ ⟨x, hx, rfl⟩
      exact hin x ⟨hx.1, hx.2.trans hv.2⟩
    · rw [htr _ hv, disjoint_left]
      rintro _ ⟨x, hx, rfl⟩
      exact t2 x ⟨hx.1, hx.2.trans (hv.2.trans huI.2)⟩ (hx.2.trans_lt (htu.trans_le hu.2))
    · rw [hback _ hv]; exact hlt _ hv.1 htu
  refine ⟨?_, by rw [hmap, p.path]; exact (prefix_iff p.cont).2 ⟨u, huI, rfl⟩, ?_⟩
  · rw [hru, trace_upTo hu.1 (hcy.mono (Icc_subset_Icc_right hu.2))]
    rintro _ ⟨v, hv, rfl⟩
    exact (N14_1.inverseOn_spec (hin v hv)).1
  · rw [hmap]
    rcases huI.2.lt_or_eq with hu1 | hu1
    · obtain ⟨-, b2⟩ := p.val u ⟨hu.1, hu1⟩
      have b3 : σ (ρ u) = u := by
        obtain ⟨c1, c2⟩ := p.smem _ b2
        exact p.rmono.injOn c1 ⟨hu.1, hu1⟩ c2
      have b4 : hit (Dec P S) a = ρ u := by
        refine hit_eq (dec_up h hS) ha b2 (fun s hs => ?_) ?_
        · have hsl := (ENNReal.coe_lt_coe.2 hs).trans b2
          exact low s hsl (b3 ▸ p.smono hsl b2 hs)
        · rw [segment_upTo p b2, b3]
          rintro ⟨-, d1, d2⟩
          by_cases hy : upTo (P.into ∘ γ) τ ∈ S.hits
          · rw [hback u ⟨hu.1, le_rfl⟩] at d2
            exact d2 (hmem hy)
          · have := hend hy
            subst this
            rw [htr u ⟨hu.1, le_rfl⟩, disjoint_left] at d1
            exact d1 (mem_image_of_mem _ ⟨hu.1, le_rfl⟩) (t3 hu1)
      rw [stop, b4, min_eq_left b2.le, cutE_coe, path_cut ha.gen, segment_upTo p b2, b3]
    · have b1 : a.life ≤ hit (Dec P S) a := life_le_hit fun s hs => low s hs (hu1 ▸ (p.smem s hs).1.2)
      rw [stop, min_eq_right b1, cutE_life ha.gen, p.path, hu1, upTo_one]

end IGBlueprint.Lib.Wid.N11_1Rep
