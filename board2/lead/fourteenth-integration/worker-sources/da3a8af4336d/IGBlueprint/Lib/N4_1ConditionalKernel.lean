import IGBlueprint.Lib.N4_1ConditionalLaunch
import LQGMetric.Field.StandardBorelRange
import Mathlib.Probability.Kernel.CondDistrib

/-! The conditional character at an announcing stop passes to the actual
joint experiment whenever its parameters are read by the stopped curve.
The tower argument allows a smaller curve record than the driving sigma
algebra. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Complex

namespace IGBlueprint.Lib.N4_1

variable {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Nest} {A : Launch} {q : ℝ}

/-- A stopped-field character with a measurable curve representative
identifies the actual disintegration of the joint launch experiment. -/
theorem launch_kernel_character (hq : 0 < q) (hN : N.valid) (hA : A.valid N)
    {G : MeasurableSpace Ω} (hG : G ≤ mΩ)
    {Z : Ω → Curve} (hZ : Measurable[G] Z) {h : Ω → HField} (hh : Measurable[mΩ] h)
    (hLaw : letI := mΩ; P.map (fun ω => (Z ω, A.localField N q (h ω))) = A.experiment N q)
    (φ : Test N.middle.inside) {g : Curve → ℂ} (hg : Measurable g)
    (hchar : letI := mΩ; P[fun ω => cis (A.localField N q (h ω) φ) | G] =ᵐ[P] g ∘ Z) :
    letI := mΩ
    letI : IsFiniteMeasure (A.experiment N q) := by rw [← hLaw]; infer_instance
    ∀ᵐ c ∂(A.experiment N q).fst,
      ∫ T, cis (T φ) ∂(A.experiment N q).condKernel c = g c := by
  letI := mΩ
  letI : IsFiniteMeasure (A.experiment N q) := by rw [← hLaw]; infer_instance
  let Y := A.localField N q ∘ h
  obtain ⟨_,_,_,_,hfield⟩ := launch_test_read q hN hA
  have hY : Measurable Y := hfield.comp hh
  have hZm : Measurable Z := hZ.mono hG le_rfl
  let f : Fld N.middle.inside → ℂ := fun T => cis (T φ)
  have hf : Measurable f := Complex.measurable_exp.comp
    ((Complex.measurable_ofReal.comp (LQGMetric.measurable_distOn_apply φ)).mul_const I)
  have hi : Integrable (f ∘ Y) P := Integrable.of_bound (hf.comp hY).aestronglyMeasurable 1
    (Eventually.of_forall fun ω => by
      change ‖cexp ((Y ω φ : ℂ) * I)‖ ≤ 1
      rw [Complex.norm_exp_ofReal_mul_I])
  let C := MeasurableSpace.comap Z inferInstance
  letI := mΩ
  have hCG : C ≤ G := hZ.comap_le
  have hCm : C ≤ mΩ := hCG.trans hG
  have hgC : Measurable[C] (g ∘ Z) := hg.comp (comap_measurable Z)
  have hgi : Integrable (g ∘ Z) P := (integrable_condExp (m := G) (f := f ∘ Y)).congr hchar
  have hcond : P[f ∘ Y | C] =ᵐ[P] g ∘ Z := by
    calc
      P[f ∘ Y | C] =ᵐ[P] P[P[f ∘ Y | G] | C] := (condExp_condExp_of_le hCG hG).symm
      _ =ᵐ[P] P[g ∘ Z | C] := condExp_congr_ae hchar
      _ =ᵐ[P] g ∘ Z := EventuallyEq.of_eq (condExp_of_stronglyMeasurable hCm hgC.stronglyMeasurable hgi)
  have hK := condExp_ae_eq_integral_condDistrib hZm hY.aemeasurable hf.stronglyMeasurable hi
  have hKD (μ ν : Measure (Curve × Fld N.middle.inside)) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
      (e : μ = ν) : μ.condKernel = ν.condKernel := by subst ν; rfl
  have hker : condDistrib Y Z P = (A.experiment N q).condKernel := by
    rw [condDistrib]
    exact hKD _ _ hLaw
  rw [hker] at hK
  have hZlaw : P.map Z = (A.experiment N q).fst := by
    rw [← hLaw]
    change P.map Z = (P.map (fun ω => (Z ω,Y ω))).map Prod.fst
    rw [Measure.map_map measurable_fst (hZm.prodMk hY)]
    rfl
  rw [← hZlaw]
  exact (ae_map_iff hZm.aemeasurable (measurableSet_eq_fun
    (hf.stronglyMeasurable.integral_kernel (κ := (A.experiment N q).condKernel)).measurable hg)).2
    (hK.symm.trans hcond)

end IGBlueprint.Lib.N4_1
