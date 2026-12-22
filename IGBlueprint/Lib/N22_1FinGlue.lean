import IGBlueprint.Laws
import Mathlib.Probability.Kernel.CondDistrib
import Mathlib.Probability.Kernel.CompProdEqIff
import Mathlib.MeasureTheory.Measure.Decomposition.IntegralRNDeriv

/-!
# Node 22.1: gluing two laws along a common reading

Two probability laws `ν` on `X` and `P` on `Z` with readings `π`, `ϖ` in `Y`. If the reading of `P`
is absolutely continuous with respect to the reading of `ν`, there is a law `Q` on `X × Z` with
second marginal `P`, first marginal absolutely continuous with respect to `ν`, equal readings, and
such that the two coordinates are conditionally independent given the reading, the conditional law
of the first one being that of `ν` (`exists_glue`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal

namespace IGBlueprint.Lib.N22_1Fin

variable {X Y Z : Type} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]

/-- the glued law -/
def glue [StandardBorelSpace Z] [Nonempty Z] (ν : Measure X) (P : Measure Z) [IsFiniteMeasure P]
    (π : X → Y) (ϖ : Z → Y) (hπ : Measurable π) : Measure (X × Z) :=
  (ν.withDensity fun x => (P.map ϖ).rnDeriv (ν.map π) (π x)) ⊗ₘ
    ((condDistrib id ϖ P).comap π hπ)

theorem prob_map {P : Measure X} [IsProbabilityMeasure P] {f : X → Y} (hf : Measurable f) :
    IsProbabilityMeasure (P.map f) :=
  (Measure.isProbabilityMeasure_map_iff hf.aemeasurable).2 inferInstance

section Glue

variable [StandardBorelSpace Z] [Nonempty Z] {ν : Measure X} {P : Measure Z}
  [IsProbabilityMeasure ν] [IsProbabilityMeasure P] {π : X → Y} {ϖ : Z → Y}
  (hπ : Measurable π) (hϖ : Measurable ϖ) (hac : P.map ϖ ≪ ν.map π)

include hπ hac in
theorem map_weight : (ν.withDensity fun x => (P.map ϖ).rnDeriv (ν.map π) (π x)).map π =
    P.map ϖ := by
  have := prob_map (P := ν) hπ
  refine Measure.ext fun s hs => ?_
  rw [Measure.map_apply hπ hs, withDensity_apply _ (hπ hs), ← setLIntegral_map hs
    (Measure.measurable_rnDeriv _ _) hπ, ← withDensity_apply _ hs,
    Measure.withDensity_rnDeriv_eq _ _ hac]

include hπ hϖ hac in
theorem isProb_weight :
    IsProbabilityMeasure (ν.withDensity fun x => (P.map ϖ).rnDeriv (ν.map π) (π x)) := by
  have := prob_map (P := P) hϖ
  constructor
  have h := congrArg (fun μ : Measure Y => μ univ) (map_weight hπ hac)
  simp only [Measure.map_apply hπ MeasurableSet.univ, preimage_univ, measure_univ] at h
  exact h

include hϖ hac in
theorem isProb_glue : IsProbabilityMeasure (glue ν P π ϖ hπ) := by
  have := isProb_weight hπ hϖ hac
  unfold glue; infer_instance

include hϖ hac in
theorem glue_fst : (glue ν P π ϖ hπ).map Prod.fst ≪ ν := by
  have := isProb_weight hπ hϖ hac
  have h : (glue ν P π ϖ hπ).map Prod.fst =
      ν.withDensity fun x => (P.map ϖ).rnDeriv (ν.map π) (π x) := by
    unfold glue; exact Measure.fst_compProd _ _
  rw [h]
  exact withDensity_absolutelyContinuous _ _

include hϖ hac in
theorem glue_fst' (hac' : ν.map π ≪ P.map ϖ) : ν ≪ (glue ν P π ϖ hπ).map Prod.fst := by
  have := isProb_weight hπ hϖ hac
  have := prob_map (P := ν) hπ
  have := prob_map (P := P) hϖ
  have h : (glue ν P π ϖ hπ).map Prod.fst =
      ν.withDensity fun x => (P.map ϖ).rnDeriv (ν.map π) (π x) := by
    unfold glue; exact Measure.fst_compProd _ _
  rw [h]
  refine withDensity_absolutelyContinuous'
    ((Measure.measurable_rnDeriv _ _).comp hπ).aemeasurable ?_
  filter_upwards [(hπ.quasiMeasurePreserving (μ := ν)).ae (hac'.ae_le (Measure.rnDeriv_pos hac))]
    with x hx using hx.ne'

include hϖ hac in
/-- the reading of the first coordinate with the second one -/
theorem glue_read : (glue ν P π ϖ hπ).map (fun x => (π x.1, x.2)) = P.map fun z => (ϖ z, z) := by
  have := isProb_weight hπ hϖ hac
  have h1 : (P.map ϖ) ⊗ₘ condDistrib id ϖ P = P.map fun z => (ϖ z, z) :=
    compProd_map_condDistrib (μ := P) (X := ϖ) (Y := id) hϖ.aemeasurable
      measurable_id.aemeasurable
  refine Eq.trans ?_ h1
  have hm : Measurable fun x : X × Z => (π x.1, x.2) :=
    (hπ.comp measurable_fst).prodMk measurable_snd
  refine Measure.ext_of_lintegral _ fun f hf => ?_
  rw [lintegral_map hf hm, Measure.lintegral_compProd hf, ← map_weight hπ hac,
    lintegral_map (hf.lintegral_kernel_prod_right') hπ]
  exact Measure.lintegral_compProd (f := fun x : X × Z => f (π x.1, x.2)) (hf.comp hm)

include hϖ hac in
theorem glue_snd : (glue ν P π ϖ hπ).map Prod.snd = P := by
  have hm : Measurable fun x : X × Z => (π x.1, x.2) :=
    (hπ.comp measurable_fst).prodMk measurable_snd
  have h : ((glue ν P π ϖ hπ).map fun x => (π x.1, x.2)).map Prod.snd =
      (P.map fun z => (ϖ z, z)).map Prod.snd := by rw [glue_read hπ hϖ hac]
  have hm' : Measurable fun z => (ϖ z, z) := hϖ.prodMk measurable_id
  rw [Measure.map_map measurable_snd hm, Measure.map_map measurable_snd hm'] at h
  exact h.trans Measure.map_id

include hϖ hac in
/-- **Conditional independence.** -/
theorem glue_integral {f : X → ℂ} (hf : Measurable f) {C : ℝ} (hfC : ∀ x, ‖f x‖ ≤ C)
    {β : Y → ℂ} (hβ : Measurable β) {B : ℝ} (hβB : ∀ y, ‖β y‖ ≤ B)
    (h : ∀ g : Y → ℂ, Integrable g (ν.map π) →
      ∫ x, g (π x) * f x ∂ν = ∫ x, g (π x) * β (π x) ∂ν)
    {F : Z → ℂ} (hF : Measurable F) {D : ℝ} (hFD : ∀ z, ‖F z‖ ≤ D) :
    ∫ x, F x.2 * f x.1 ∂glue ν P π ϖ hπ = ∫ z, F z * β (ϖ z) ∂P := by
  have := isProb_weight hπ hϖ hac
  have := isProb_glue hπ hϖ hac
  have hνm := prob_map (P := ν) hπ
  have hPm := prob_map (P := P) hϖ
  set K := condDistrib id ϖ P with hK
  set ρ := (P.map ϖ).rnDeriv (ν.map π) with hρ
  have hρm : Measurable ρ := Measure.measurable_rnDeriv _ _
  set Fb : Y → ℂ := fun y => ∫ z, F z ∂K y with hFb
  have hFbm : StronglyMeasurable Fb :=
    StronglyMeasurable.integral_kernel (κ := K) hF.stronglyMeasurable
  have hFbD : ∀ y, ‖Fb y‖ ≤ D := fun y =>
    (norm_integral_le_of_norm_le_const (Eventually.of_forall hFD)).trans (by simp)
  -- both sides through the kernel
  have key : ∀ (w : X → ℂ), Measurable w → ∀ C : ℝ, (∀ x, ‖w x‖ ≤ C) →
      ∫ x, F x.2 * w x.1 ∂glue ν P π ϖ hπ =
        ∫ x, ((ρ (π x)).toReal * Fb (π x)) * w x ∂ν := fun w hw C hwC => by
    have hi : Integrable (fun x : X × Z => F x.2 * w x.1) (glue ν P π ϖ hπ) := by
      refine Integrable.of_bound ((hF.comp measurable_snd).mul
        (hw.comp measurable_fst)).aestronglyMeasurable (D * C) (Eventually.of_forall fun x => ?_)
      rw [norm_mul]
      exact mul_le_mul (hFD _) (hwC _) (norm_nonneg _) ((norm_nonneg _).trans (hFD x.2))
    unfold glue at hi ⊢
    rw [Measure.integral_compProd hi]
    refine (integral_withDensity_eq_integral_toReal_smul (f := fun x => ρ (π x))
      (hρm.comp hπ) ?_ _).trans ?_
    · exact (hπ.quasiMeasurePreserving (μ := ν)).ae (Measure.rnDeriv_lt_top (P.map ϖ) (ν.map π))
    · refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      show (ρ (π x)).toReal • ∫ z, F z * w x ∂K (π x) = _
      rw [integral_mul_const, Complex.real_smul]
      ring
  have hg : Integrable (fun y => ((ρ y).toReal : ℂ) * Fb y) (ν.map π) := by
    have h1 : Integrable (fun y => (ρ y).toReal) (ν.map π) :=
      Measure.integrable_toReal_rnDeriv
    exact h1.ofReal.mul_bdd (c := D) hFbm.aestronglyMeasurable (Eventually.of_forall hFbD)
  have e1 := key f hf C hfC
  have e2 := key (fun x => β (π x)) (hβ.comp hπ) B fun x => hβB _
  rw [e1, h _ hg, ← e2]
  -- the reading
  have hm : Measurable fun x : X × Z => (π x.1, x.2) :=
    (hπ.comp measurable_fst).prodMk measurable_snd
  have hG : Measurable fun y : Y × Z => F y.2 * β y.1 :=
    (hF.comp measurable_snd).mul (hβ.comp measurable_fst)
  have e3 := integral_map (μ := glue ν P π ϖ hπ) hm.aemeasurable
    (f := fun y : Y × Z => F y.2 * β y.1) hG.aestronglyMeasurable
  have e4 := integral_map (μ := P) (φ := fun z => (ϖ z, z)) (hϖ.prodMk measurable_id).aemeasurable
    (f := fun y : Y × Z => F y.2 * β y.1) hG.aestronglyMeasurable
  rw [glue_read hπ hϖ hac] at e3
  exact e3.symm.trans e4

end Glue

end IGBlueprint.Lib.N22_1Fin
