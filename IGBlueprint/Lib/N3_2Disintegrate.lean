import IGBlueprint.Lib.AeFactor
import Mathlib.Probability.Kernel.Disintegration.StandardBorel

/-! Read a conditional law from measurable rectangles. The proposed law
need only be a probability almost everywhere. In particular no measurability
of the arbitrary selection at the remaining arguments is needed. -/
set_option autoImplicit false
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter
open scoped ENNReal
namespace IGBlueprint.Lib.N3_2

variable {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
    [StandardBorelSpace Y] [Nonempty Y]
    {J : Measure (X × Y)} [IsProbabilityMeasure J] {P : Measure X}
    [IsProbabilityMeasure P] {L : X → Measure Y}

theorem probability_of_rectangles (hl : ∀ᵐ x ∂P, IsProbabilityMeasure (L x))
    (hr : ∀ A B, MeasurableSet A → MeasurableSet B →
      J (A ×ˢ B) = ∫⁻ x in A, L x B ∂P) :
    J.fst = P ∧ ∀ᵐ x ∂P, J.condKernel x = L x := by
  have hf : J.fst = P := by
    ext A hA
    rw [Measure.fst_apply hA,← Set.prod_univ,hr _ _ hA MeasurableSet.univ]
    have h : (fun x => L x univ) =ᵐ[P.restrict A] fun _ => 1 :=
      (ae_restrict_of_ae hl).mono fun x hx => by haveI := hx; exact measure_univ
    rw [lintegral_congr_ae h,setLIntegral_one]
  refine ⟨hf,?_⟩
  have hle {B : Set Y} (hB : MeasurableSet B) :
      ∀ᵐ x ∂P, J.condKernel x B ≤ L x B := by
    refine ae_le_of_forall_setLIntegral_le_of_sigmaFinite (J.condKernel.measurable_coe hB)
      (g := fun x => L x B) fun A hA _ => le_of_eq ?_
    rw [← hr _ _ hA hB]
    have h := congrArg (fun m : Measure (X × Y) => m (A ×ˢ B)) (J.disintegrate J.condKernel)
    rwa [Measure.compProd_apply_prod hA hB,hf] at h
  have he (n : Finset ℕ) : ∀ᵐ x ∂P,
      J.condKernel x (AeFactor.piGen Y n) = L x (AeFactor.piGen Y n) := by
    let B := AeFactor.piGen Y n
    have hB : MeasurableSet B := AeFactor.measurableSet_piGen _
    filter_upwards [hl,hle hB,hle hB.compl] with x hx h h'
    haveI := hx
    refine le_antisymm h ?_
    calc
      L x B = 1 - L x Bᶜ := by
        rw [← measure_univ (μ := L x),← measure_compl hB.compl (measure_ne_top _ _),compl_compl]
      _ ≤ 1 - J.condKernel x Bᶜ := tsub_le_tsub_left h' _
      _ = J.condKernel x B := by
        rw [← measure_univ (μ := J.condKernel x),← measure_compl hB.compl (measure_ne_top _ _),
          compl_compl]
  filter_upwards [ae_all_iff.2 he] with x hx
  exact AeFactor.ext_piGen hx

theorem read_joint {Z : Type} [MeasurableSpace Z] {M : Measure Z} {g : X × Y → Z}
    (hg : Measurable g) (hf : J.fst = P)
    (h : ∀ᵐ x ∂P, (J.condKernel x).map (fun y => g (x,y)) = M) :
    J.map g = M := by
  ext B hB
  have e := congrArg (fun m : Measure (X × Y) => m (g ⁻¹' B)) (J.disintegrate J.condKernel)
  rw [Measure.compProd_apply (hg hB),hf] at e
  rw [Measure.map_apply hg hB,← e]
  have a : (fun x => J.condKernel x (Prod.mk x ⁻¹' (g ⁻¹' B))) =ᵐ[P] fun _ => M B := by
    filter_upwards [h] with x hx
    rw [← hx,Measure.map_apply (show Measurable (fun y => g (x,y)) from hg.comp measurable_prodMk_left) hB]
    rfl
  rw [lintegral_congr_ae a,lintegral_const,measure_univ,mul_one]

end IGBlueprint.Lib.N3_2
