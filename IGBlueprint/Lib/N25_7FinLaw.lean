import IGBlueprint.Lib.N25_7FinGeo
import IGBlueprint.Lib.N25_7FinTv
import IGBlueprint.Lib.N25_1FinRand
import IGBlueprint.Lib.N25_1FinAsm
import IGBlueprint.Lib.N22_1FinGround
import IGBlueprint.Lib.N22_1FinPost
import IGBlueprint.Lib.N42_1FinRead

/-!
# Node 25.7: the conditional law of the field at a stop

`cond_char` : if every test of a random plane distribution `R` is conditionally Gaussian given the
record `F`, then almost every conditional law of `R` given `F` has the Gaussian characters for all
tests at once. `given_push` : the conditional law of `Φ(F, R)` given `F`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology MeasurableSpace
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N25_7Fin

open LQGMetric N22_1Fin

section Kernel

variable {Ω X : Type} [mΩ : MeasurableSpace Ω] [MeasurableSpace X] {P : Measure Ω}
  [IsProbabilityMeasure P]

theorem cond_char {F : Ω → X} (hF : AEMeasurable F P) {R : Ω → PlaneField} (hR : AEMeasurable R P)
    {A : Ω → Set ℂ} (hA : ∀ᵐ x ∂P, Pit (A x))
    (h : ∀ φ : TestC, CG P (readSigma P F) (fun x => R x φ) fun x => greenCov (A x) φ φ) :
    ∀ᵐ x ∂P, ∀ φ : TestC, ∫ g : PlaneField, cis (g φ) ∂condDistrib R F P (F x) =
      charGaussian 0 (greenCov (A x) φ φ) := by
  have hX : Measurable (hF.mk F) := hF.measurable_mk
  have hc : condDistrib R F P = condDistrib R (hF.mk F) P := condDistrib_congr_right hF.ae_eq_mk
  rw [N25_1Fin.readSigma_congr hF.ae_eq_mk] at h
  have hle := N21_3.readSigma_le P (hF.mk F)
  have h1 : ∀ φ : TestC, ∀ᵐ x ∂P, ∫ g : PlaneField, cis (g φ) ∂condDistrib R F P (F x) =
      ((Real.exp (-(greenCov (A x) φ φ / 2)) : ℝ) : ℂ) := fun φ => by
    have hm : Measurable fun g : PlaneField => cis (g φ) :=
      N22_1Fin.continuous_cis'.measurable.comp (LQGMetric.GFFInv.measurable_pair φ)
    have hi : Integrable (fun x => cis (R x φ)) P :=
      Integrable.of_bound (hm.comp_aemeasurable hR).aestronglyMeasurable 1
        (Eventually.of_forall fun x => (norm_cis1 _).le)
    have e1 := condExp_ae_eq_integral_condDistrib (μ := P) hX hR hm.stronglyMeasurable hi
    have e2 := N42_1Fin.condExp_readSigma hX hi
    filter_upwards [e1, e2, (h φ).condExp hle 1, hF.ae_eq_mk] with x h2 h3 h4 h5
    simp only [one_mul, one_pow] at h4
    rw [hc, h5]
    exact h2.symm.trans (h3.symm.trans h4)
  filter_upwards [hA, ae_all_iff.2 fun j => h1 (distGen ⊤ j)] with x h3 h4 φ
  have e0 : charGaussian 0 (greenCov (A x) φ φ) =
      ((Real.exp (-(greenCov (A x) φ φ / 2)) : ℝ) : ℂ) := by
    unfold charGaussian
    push_cast
    congr 1; ring
  rw [e0]
  obtain ⟨j, hj1, hj2⟩ := N25_1Fin.exists_gen_seq φ
  refine tendsto_nhds_unique (f := fun k => ∫ g : PlaneField, cis (g (distGen ⊤ (j k)))
    ∂condDistrib R F P (F x)) (l := atTop) ?_ ?_
  · refine tendsto_integral_of_dominated_convergence (fun _ => 1) (fun k => ?_)
      (integrable_const _) (fun k => Eventually.of_forall fun g => (norm_cis1 _).le)
      (Eventually.of_forall fun g => (N22_1Fin.continuous_cis'.tendsto _).comp (hj1 g))
    exact (N22_1Fin.continuous_cis'.measurable.comp
      (LQGMetric.GFFInv.measurable_pair _)).aestronglyMeasurable
  · simp only [h4]
    have hc : Continuous fun v : ℝ => ((Real.exp (-(v / 2)) : ℝ) : ℂ) := by fun_prop
    exact (hc.tendsto _).comp (hj2 _ h3)

/-- **The conditional law of a function of the record and of a field.** -/
theorem given_push {Y Z : Type} [MeasurableSpace Y] [MeasurableSpace Z] [StandardBorelSpace Z]
    [Nonempty Z] {F : Ω → X} (hF : AEMeasurable F P) {R : Ω → Z} (hR : AEMeasurable R P)
    {Φ : X × Z → Y} (hΦ : Measurable Φ) {G : Ω → Y} (hG : ∀ᵐ x ∂P, G x = Φ (F x, R x)) :
    Given P F G (fun z => (condDistrib R F P z).map fun g => Φ (z, g)) ∧
      Measurable fun z => (condDistrib R F P z).map fun g => Φ (z, g) := by
  have hsec : ∀ z, Measurable fun g => Φ (z, g) := fun z => hΦ.comp measurable_prodMk_left
  have hGm : AEMeasurable G P := (hΦ.comp_aemeasurable (hF.prodMk hR)).congr
    (hG.mono fun _ h => h.symm)
  have hL : Measurable fun z => (condDistrib R F P z).map fun g => Φ (z, g) := by
    refine Measure.measurable_of_measurable_coe _ fun B hB => ?_
    have e : (fun z => ((condDistrib R F P z).map fun g => Φ (z, g)) B) =
        fun z => condDistrib R F P z (Prod.mk z ⁻¹' (Φ ⁻¹' B)) := funext fun z => by
      rw [Measure.map_apply (hsec z) hB]; rfl
    rw [e]
    exact Kernel.measurable_kernel_prodMk_left (hΦ hB)
  refine ⟨given_of_joint hF hGm hL (fun z =>
    (Measure.isProbabilityMeasure_map_iff (hsec z).aemeasurable).2 inferInstance)
    fun A B hA hB => ?_, hL⟩
  have hD : MeasurableSet {y : X × Z | y.1 ∈ A ∧ Φ y ∈ B} :=
    (measurable_fst hA).inter (hΦ hB)
  have e1 : P.map (fun ω => (F ω, G ω)) (A ×ˢ B) =
      P.map (fun ω => (F ω, R ω)) {y : X × Z | y.1 ∈ A ∧ Φ y ∈ B} := by
    rw [Measure.map_apply_of_aemeasurable (hF.prodMk hGm) (hA.prod hB),
      Measure.map_apply_of_aemeasurable (hF.prodMk hR) hD]
    refine measure_congr (hG.mono fun ω h => propext ?_)
    show (F ω ∈ A ∧ G ω ∈ B) ↔ (F ω ∈ A ∧ Φ (F ω, R ω) ∈ B)
    rw [h]
  rw [e1, ← compProd_map_condDistrib hF hR, Measure.compProd_apply hD, ← lintegral_indicator hA]
  refine lintegral_congr fun z => ?_
  by_cases hz : z ∈ A
  · rw [indicator_of_mem hz, Measure.map_apply (hsec z) hB]
    congr 1
    ext g
    exact ⟨fun h => h.2, fun h => ⟨hz, h⟩⟩
  · rw [indicator_of_notMem hz]
    convert measure_empty (μ := condDistrib R F P z)
    ext g
    exact ⟨fun h => hz h.1, fun h => h.elim⟩

end Kernel

end IGBlueprint.Lib.N25_7Fin
