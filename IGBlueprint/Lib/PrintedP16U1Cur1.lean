import IGBlueprint.Lib.PrintedP16U1Cur0

set_option autoImplicit false
noncomputable section

open Complex Set Filter Topology Metric MeasureTheory ProbabilityTheory Function
open scoped NNReal ENNReal Real

/-! # The separator chain at a curve filtration, part 1

The declarations of the chain up to `ae_inv_hs` which name the record Markov property, restated
for `CurveMarkov`. The proofs are those of the library. -/

namespace IGBlueprint.Lib.N21_3U

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N21_3 IGBlueprint.Lib.N21_3Fin

section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real
open IGBlueprint
variable {p : Seed}
/-- **Conditional characters.** Under a plane prescription there are means `M t` with the
prescribed conditional law at every deterministic cut; for every resonant test the conditional
characters agree a.e. with the martingale of conditional expectations of the field character in
the record filtration. -/
theorem exists_charMart (J : Measure (PlanePair p)) (hJ : CurveMarkov p J) :
    ∃ M : ℝ → PlanePair p → PlaneField,
      (∀ t, (∀ᵐ x ∂J, x.1.hasBanks p t ∧
        ∃ n : ℤ, Represents (M t x) (x.1.outside t) (fun z => x.1.mean p t z + n * p.r)) ∧
        ModGreenGiven J (curFilt p J t) Prod.snd (M t) (fun x => x.1.outside t)) ∧
      ∀ φ : PlaneTest, resonant p.r φ →
        Martingale (fun t => J[fun x : PlanePair p => x.2.character φ | curFilt p J t])
          (curFilt p J) J ∧
        ∀ t, J[fun x : PlanePair p => x.2.character φ | curFilt p J t] =ᵐ[J]
          fun x => charGaussian (M t x φ) (greenCov (x.1.outside t) φ φ) := by
  have hM : ∀ t : ℝ, ∃ M : PlanePair p → PlaneField,
      (∀ᵐ x ∂J, x.1.hasBanks p t ∧
        ∃ n : ℤ, Represents (M x) (x.1.outside t) (fun z => x.1.mean p t z + n * p.r)) ∧
      ModGreenGiven J (curFilt p J t) Prod.snd M (fun x => x.1.outside t) := fun t =>
    hJ.2.2.2.1 t
  choose M hM using hM
  have : IsProbabilityMeasure J := hJ.1
  refine ⟨M, hM, fun φ hφ => ⟨martingale_condExp _ _ _, fun t => (hM t).2.2.2 φ hφ⟩⟩
end

section
open Set Filter Topology Metric MeasureTheory Complex
open scoped Real
open IGBlueprint
variable {p : Seed} {J : Measure (PlanePair p)} (hJ : CurveMarkov p J)
include hJ in
/-- **Martingale and bracket of a mean from its conditional characters.** -/
theorem setIntegral_mean_of_char {φ : PlaneTest} (hφ : mass φ = 0) {T : ℝ}
    {m V : ℝ → PlanePair p → ℝ}
    (hchar : ∀ (ξ u : ℝ), u ≤ T →
      J[fun x : PlanePair p => x.2.character (ξ • φ) | curFilt p J u] =ᵐ[J]
        fun x => charGaussian (ξ * m u x) (ξ ^ 2 * V u x))
    {s t : ℝ} (hst : s ≤ t) (htT : t ≤ T) {A : Set (PlanePair p)}
    (hA : MeasurableSet[curFilt p J s] A) {K : ℝ}
    (hb : ∀ x ∈ A, |m t x| ≤ K ∧ |V t x| ≤ K ∧ |m s x| ≤ K ∧ |V s x| ≤ K) :
    ∫ x in A, m t x ∂J = ∫ x in A, m s x ∂J ∧
      ∫ x in A, (m t x ^ 2 + V t x) ∂J = ∫ x in A, (m s x ^ 2 + V s x) ∂J := by
  have : IsProbabilityMeasure J := hJ.1
  obtain ⟨M, -, hmart⟩ := exists_charMart J hJ
  have hA' : MeasurableSet A := (curFilt p J).le s A hA
  have hm : ∀ u, u ≤ T → ∀ ξ : ℝ,
      AEStronglyMeasurable (fun x => charGaussian (ξ * m u x) (ξ ^ 2 * V u x)) J := fun u hu ξ =>
    (stronglyMeasurable_condExp.aestronglyMeasurable.mono ((curFilt p J).le u)).congr
      (hchar ξ u hu)
  refine setIntegral_eq_of_charGaussian hA' hb (hm t htT) (hm s (hst.trans htT)) fun ξ => ?_
  have hM := (hmart _ (resonant_smul_of_mass_zero hφ ξ)).1
  rw [← setIntegral_congr_ae hA' ((hchar ξ t htT).mono fun x hx _ => hx),
    ← setIntegral_congr_ae hA' ((hchar ξ s (hst.trans htT)).mono fun x hx _ => hx)]
  exact (hM.setIntegral_eq hst hA).symm
end

section
open Set Filter Topology Metric MeasureTheory Complex
open scoped Real
open IGBlueprint
variable {p : Seed} {J : Measure (PlanePair p)} (hJ : CurveMarkov p J)
variable {δ T : ℝ} (hδ0 : 0 ≤ δ) (hδ : δ < QuantumZipper.CA.Koebe.koebeCovConst * Real.exp (-T))
  {a : ℂ → ℝ} (hac : Continuous a) (hsupp : ∀ x, δ < ‖x‖ → a x = 0)
  (hrad : ∀ (c : Circle) (y : ℂ), a (c * y) = a y)
include hJ hδ hsupp in
theorem greenCov_mode_smul (bP : LQGMetric.TestOn puncPlane) {c : ℂ → ℝ}
    (hb : ∀ z, bP z = a z * c z) (ξ : ℝ) {u : ℝ} (hu : u ≤ T) :
    ∀ᵐ x ∂J, greenCov (x.1.outside u) (ξ • planeTest bP) (ξ • planeTest bP) =
      ξ ^ 2 * modeVar p (planeTest bP) u x := by
  filter_upwards [hJ.2.2.1] with x he
  have hB : tsupport bP ⊆ closedBall 0 δ :=
    tsupport_subset_closedBall (z := 0) fun y hy => by
      rw [hb, hsupp y (by rwa [sub_zero] at hy), zero_mul]
  exact greenCov_planeTest_smul (reciprocalDisk_inv he u) (isClosed_trace_of_admissible he u) bP
    (hB.trans (closedBall_subset_of_le he hδ hu)) ξ
end

section
open Set Filter Topology Metric MeasureTheory Complex
open scoped Real NNReal
open IGBlueprint IGBlueprint.Lib
variable {p : Seed} {J : Measure (PlanePair p)} (hJ : CurveMarkov p J)
include hJ in
/-- A record set shrinks to the part where an almost sure property holds. -/
theorem exists_recSet_ae {P : PlanePair p → Prop} (hP : ∀ᵐ x ∂J, P x) {s : ℝ}
    {A : Set (PlanePair p)} (hA : MeasurableSet[curFilt p J s] A) :
    ∃ A' ⊆ A, MeasurableSet[curFilt p J s] A' ∧ A' =ᵐ[J] A ∧ ∀ x ∈ A', P x := by
  set S := (toMeasurable J {x | ¬P x})ᶜ with hSdef
  have hS : MeasurableSet S := (measurableSet_toMeasurable _ _).compl
  have hS0 : ∀ᵐ x ∂J, x ∈ S := by
    have h0 : J (toMeasurable J {x | ¬P x}) = 0 := by
      rw [measure_toMeasurable]; exact ae_iff.1 hP
    rw [ae_iff]
    simpa [hSdef] using h0
  have hSr : MeasurableSet[curFilt p J s] S :=
    read_le_curFilt le_rfl _
      (measurableSet_readSigma_of_ae J (fun x : PlanePair p => x.1.prefixTo s) hS hS0)
  refine ⟨A ∩ S, inter_subset_left, hA.inter hSr, ?_, fun x hx => ?_⟩
  · filter_upwards [hS0] with x hx
    exact propext ⟨fun h => h.1, fun h => ⟨h, hx⟩⟩
  · by_contra h
    exact hx.2 (subset_toMeasurable _ _ h)
end

section
open Complex Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal Real
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N21_3
variable {p : Seed} {J : Measure (PlanePair p)} (hJ : CurveMarkov p J)
include hJ
theorem integrable_bdd {f : PlanePair p → ℝ} (hf : Measurable f) {B : ℝ}
    (hB : ∀ x, |f x| ≤ B) : Integrable f J := by
  have : IsProbabilityMeasure J := hJ.1
  exact Integrable.of_bound hf.aestronglyMeasurable B
    (Eventually.of_forall fun x => by rw [Real.norm_eq_abs]; exact hB x)
end

section
open Complex Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal Real
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N21_3
variable {p : Seed} {J : Measure (PlanePair p)} (hJ : CurveMarkov p J)
include hJ
/-- If the integrals of `f` over all `𝓡_s` sets vanish, so do its integrals against bounded
`𝓡_s`-measurable factors. -/
theorem setIntegral_mul_eq_zero {s : ℝ} {f : PlanePair p → ℝ} (hf : Integrable f J)
    (h0 : ∀ A, MeasurableSet[curFilt p J s] A → ∫ x in A, f x ∂J = 0) {g : PlanePair p → ℝ}
    (hg : AEStronglyMeasurable[curFilt p J s] g J) {B : ℝ} {A : Set (PlanePair p)}
    (hA : MeasurableSet[curFilt p J s] A) (hB : ∀ x ∈ A, |g x| ≤ B) :
    ∫ x in A, g x * f x ∂J = 0 := by
  have : IsProbabilityMeasure J := hJ.1
  have hle := (curFilt p J).le s
  have hAm : MeasurableSet A := hle A hA
  have hc : J[f | curFilt p J s] =ᵐ[J] fun _ => (0 : ℝ) := by
    refine (ae_eq_condExp_of_forall_setIntegral_eq hle hf (fun _ _ _ => integrableOn_zero)
      (fun S hS _ => ?_) aestronglyMeasurable_const).symm
    rw [h0 S hS, integral_zero]
  have hG : AEStronglyMeasurable[curFilt p J s] (A.indicator g) J := by
    refine ⟨A.indicator (hg.mk g), hg.stronglyMeasurable_mk.indicator hA, ?_⟩
    filter_upwards [hg.ae_eq_mk] with x hx
    by_cases hxA : x ∈ A
    · rw [indicator_of_mem hxA, indicator_of_mem hxA, hx]
    · rw [indicator_of_notMem hxA, indicator_of_notMem hxA]
  have hGi : Integrable (fun x => A.indicator g x * f x) J := by
    refine hf.bdd_mul (c := max B 0) (hG.mono hle) (Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs]
    by_cases hxA : x ∈ A
    · rw [indicator_of_mem hxA]; exact (hB x hxA).trans (le_max_left _ _)
    · rw [indicator_of_notMem hxA, abs_zero]; exact le_max_right _ _
  have h1 : ∫ x, A.indicator g x * f x ∂J = 0 := by
    rw [← integral_condExp hle]
    have h2 := condExp_mul_of_aestronglyMeasurable_left (m := curFilt p J s) hG hGi hf
    have h3 : J[A.indicator g * f | curFilt p J s] =ᵐ[J] fun _ => (0 : ℝ) := by
      filter_upwards [h2, hc] with x hx hx'
      rw [hx, Pi.mul_apply, hx', mul_zero]
    exact (integral_congr_ae h3).trans (integral_zero _ _)
  rw [← h1, ← integral_indicator hAm]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  by_cases hxA : x ∈ A
  · simp only [indicator_of_mem hxA]
  · simp only [indicator_of_notMem hxA, zero_mul]
end

end IGBlueprint.Lib.N21_3U
