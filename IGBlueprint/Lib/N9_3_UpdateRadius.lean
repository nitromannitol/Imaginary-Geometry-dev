import IGBlueprint.Lib.N7_3
import IGBlueprint.Lib.N3_2FreeLaw
import IGBlueprint.Lib.N9_2
import IGBlueprint.Lib.N17_2Chart
import IGBlueprint.Lib.N10_1Tail
import IGBlueprint.Lib.N9_3_GivenBound
import IGBlueprint.Lib.N9_3_HitSet
import IGBlueprint.Lib.N9_3_ShieldRadius
import IGBlueprint.Lib.N9_3_DrawSupport
import IGBlueprint.Lib.N9_3_TransferBound
import IGBlueprint.Lib.N9_3_RedrawRadius

set_option autoImplicit false

/-! 9.3/63. The new curve of one update misses a small disk. -/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N9_3
open IGBlueprint IGBlueprint.Lib InteractingSLE LQGMetric
open IGBlueprint.Lib.N7_3Geometry IGBlueprint.Lib.N7_3Base

theorem UpdateRadius {k : ℝ} (hk : ordinary k) {n : ℕ} {B C a : ℝ}
    (hC : 0 < C) (ha : 0 < a)
    (hstrip : ∀ (w : Word) (s : Side), w.ready →
    (∀ t, 0 ≤ t → avoid k ≤ w.cum s t) →
    (∀ t, 0 ≤ t → w.cum s.opp t ≤ B) →
    ∀ (f : SphereMap) (U : Region), Extended f half U → U ⊆ half →
    ∀ (x : ℂ) (v r : ℝ), 0 < v → v < r/4 → pt x ∉ U →
    Disjoint (pt '' Metric.ball x r) (f '' closure s.opp.physicalRay) →
    (chordal k w).real {c | ((c.map f).finiteTrace ∩ Metric.ball x v).Nonempty} ≤ C * (v/r)^a)
    {q : ℝ} (hq : q ∈ Ioo (0:ℝ) (1/4)) {s : Side} {x : ℝ} (hx : x ∈ s.opp.ray)
    {p : Profile} (hp : p.valid) (ho : p.one = none) (hb : p.bounded n B) (ht : avoid k ≤ B)
    {μ : Measure Curve} {J : Measure Update} (hj : p.stepLaw k μ J) :
    J {z | z.new ∈ N9_2.approaches x (q^3)} ≤
      ENNReal.ofReal ((2*(n:ℝ)+4)*C*q^a) := by
  obtain ⟨hJ, hold, hmid, hK, hR⟩ := hj
  haveI := hJ
  set A := N9_2.approaches x (q^3) with hAdef
  set D : Set Walks := {W | shield (WalkSide s W) ∈ N9_2.approaches x (q^2)} with hDdef
  have hA : MeasurableSet A := HitSet x (q^3 * |x|)
  have hE : MeasurableSet {w : WalkPair | shield w ∈ N9_2.approaches x (q^2)} :=
    (N17_2Rev.continuous_rev.measurable.comp measurable_snd) (HitSet x (q^2 * |x|))
  have hD : MeasurableSet D := by
    have e : D = (fun W : Walks => WalkSide s W) ⁻¹'
        {w : WalkPair | shield w ∈ N9_2.approaches x (q^2)} := rfl
    rw [e]
    refine hE.preimage ?_
    cases s
    · exact measurable_fst
    · exact measurable_snd
  have hgood : ∀ᵐ z ∂J, p.isMiddle z.old := ae_of_ae_map hK.1 (hold ▸ hmid)
  have hDb : ∀ᵐ z ∂J, p.K k z.old D ≤ ENNReal.ofReal ((2*(n:ℝ)+3)*C*q^a) := by
    filter_upwards [hgood] with z hz
    obtain ⟨hm, hl, hr, _⟩ := DrawSupport hk hp ho hz
    haveI := hl
    haveI := hr
    have e : p.sideKernel k s z.old = bufferedWalks k s (p.wall s) z.old := if_pos (Or.inl ho)
    have h := ShieldRadius hk hC ha hstrip hq hx (hp.1 s) (hb s) hm
    rw [← e] at h
    refine le_trans (le_of_eq ?_) h
    unfold Profile.K
    cases s
    · have eD : D = {w : WalkPair | shield w ∈ N9_2.approaches x (q^2)} ×ˢ univ := by
        ext W
        simp [hDdef, WalkSide, Side.select]
      rw [eD, Measure.prod_prod, measure_univ, mul_one]
    · have eD : D = univ ×ˢ {w : WalkPair | shield w ∈ N9_2.approaches x (q^2)} := by
        ext W
        simp [hDdef, WalkSide, Side.select]
      rw [eD, Measure.prod_prod, measure_univ, one_mul]
  have h1 : J {z | z.draws ∈ D} ≤ ENNReal.ofReal ((2*(n:ℝ)+3)*C*q^a) := by
    have h := GivenBound hK (A := Prod.snd ⁻¹' D) (measurable_snd hD)
      (b := ENNReal.ofReal ((2*(n:ℝ)+3)*C*q^a)) hDb
    rwa [measure_univ, mul_one] at h
  set r : Curve × Walks → ℝ≥0∞ :=
    (Prod.snd ⁻¹' Dᶜ).indicator (fun xs => p.redraw k (shields xs.2) A) with hrdef
  have hr : AEMeasurable r (J.map fun z => (z.old, z.draws)) :=
    ((Measure.measurable_coe hA).comp_aemeasurable hR.2.2.1).indicator (measurable_snd hD.compl)
  have hsec : ∀ᵐ z ∂J, ∀ᵐ y ∂p.K k z.old, r (z.old, y) ≤ ENNReal.ofReal (C*q^a) := by
    filter_upwards [hgood] with z hz
    obtain ⟨hm, _, _, hsafe⟩ := DrawSupport hk hp ho hz
    filter_upwards [hsafe] with y hy
    by_cases hyD : y ∈ D
    · rw [hrdef, indicator_of_notMem (by simpa using hyD)]
      exact zero_le
    · rw [hrdef, indicator_of_mem (by simpa using hyD)]
      exact RedrawRadius hk hC ha hstrip hq hx ht ho hm hy.1 hy.2 hyD
  have hrb := TransferBound hK hr hsec
  have h2 : J {z | z.draws ∉ D ∧ z.new ∈ A} ≤ ENNReal.ofReal (C*q^a) := by
    have hm : MeasurableSet {w : (Curve × Walks) × Curve | w.1.2 ∉ D ∧ w.2 ∈ A} :=
      ((measurable_snd.comp measurable_fst) hD.compl).inter (measurable_snd hA)
    have hsec2 : ∀ᵐ z ∂J, p.redraw k (shields z.draws)
        {y | ((z.old, z.draws), y) ∈ {w : (Curve × Walks) × Curve | w.1.2 ∉ D ∧ w.2 ∈ A}}
          ≤ ENNReal.ofReal (C*q^a) := by
      filter_upwards [hrb] with z hz
      by_cases hzD : z.draws ∈ D
      · have e : {y : Curve | z.draws ∉ D ∧ y ∈ A} = ∅ := by
          ext y
          simp [hzD]
        show p.redraw k (shields z.draws) {y : Curve | z.draws ∉ D ∧ y ∈ A} ≤ _
        rw [e, measure_empty]
        exact zero_le
      · have e : {y : Curve | z.draws ∉ D ∧ y ∈ A} = A := by
          ext y
          simp [hzD]
        show p.redraw k (shields z.draws) {y : Curve | z.draws ∉ D ∧ y ∈ A} ≤ _
        rw [e]
        rw [hrdef, indicator_of_mem (by simpa using hzD)] at hz
        exact hz
    have h := GivenBound hR hm hsec2
    rwa [measure_univ, mul_one] at h
  have hsub : {z : Update | z.new ∈ A} ⊆ {z | z.draws ∈ D} ∪ {z | z.draws ∉ D ∧ z.new ∈ A} := by
    intro z hz
    by_cases h : z.draws ∈ D
    · exact Or.inl h
    · exact Or.inr ⟨h, hz⟩
  refine (measure_mono hsub).trans ((measure_union_le _ _).trans ((add_le_add h1 h2).trans ?_))
  have hq0 : 0 < q := hq.1
  have hqa : 0 ≤ q^a := Real.rpow_nonneg hq0.le _
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  exact le_of_eq (congrArg ENNReal.ofReal (by ring))

end IGBlueprint.Lib.N9_3
