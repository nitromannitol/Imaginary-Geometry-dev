import IGBlueprint.Lib.N20_1T
import IGBlueprint.Fields
import Mathlib.Probability.ConditionalExpectation
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut

/-! Conditioning on a record of the active component leaves the Gaussian
contribution from an independent passive component unchanged. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N42_1IndependentPart

variable {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- The conditional characteristic function factors through the active
sigma algebra, with the passive factor averaged unconditionally. -/
theorem condExp_cis_add_of_indep {G A D : MeasurableSpace Ω}
    (hGA : G ≤ A) (hA : A ≤ mΩ) (hD : D ≤ mΩ) (hind : Indep D A P)
    {X Y : Ω → ℝ} (hx : Measurable[A] X) (hy : Measurable[D] Y) :
    P[fun ω => cis (X ω+Y ω)|G] =ᵐ[P] fun ω =>
      P[fun ω => cis (X ω)|G] ω * (∫ ω', cis (Y ω') ∂P) := by
  let f := fun ω => cis (X ω)
  let g := fun ω => cis (Y ω)
  have hc : Continuous cis := by unfold cis; fun_prop
  have hf : StronglyMeasurable[A] f := (hc.measurable.comp hx).stronglyMeasurable
  have hg : StronglyMeasurable[D] g := (hc.measurable.comp hy).stronglyMeasurable
  have hfi : Integrable f P := (integrable_const (1:ℝ)).mono' (hf.mono hA).aestronglyMeasurable
    (Eventually.of_forall fun ω => (norm_cis (X ω)).le)
  have hgi : Integrable g P := (integrable_const (1:ℝ)).mono' (hg.mono hD).aestronglyMeasurable
    (Eventually.of_forall fun ω => (norm_cis (Y ω)).le)
  have hfg : Integrable (fun ω => f ω*g ω) P := (integrable_const (1:ℝ)).mono'
    ((hf.mono hA).mul (hg.mono hD)).aestronglyMeasurable
    (Eventually.of_forall fun ω => by simp [f,g,norm_mul,norm_cis])
  have hprod : (fun ω => cis (X ω+Y ω)) = fun ω => f ω*g ω := by
    funext ω
    simp only [f,g,cis,← Complex.exp_add,Complex.ofReal_add,add_mul]
  have hpass := condExp_indep_eq hD hA hg hind
  have hpull := condExp_bilin_of_stronglyMeasurable_left (ContinuousLinearMap.mul ℝ ℂ) hf hfg hgi
  have hmid : P[fun ω => f ω*g ω|A] =ᵐ[P] fun ω => (∫ ω',g ω' ∂P) • f ω := by
    filter_upwards [hpull,hpass] with ω h1 h2
    simpa [h2,smul_eq_mul,mul_comm] using h1
  rw [hprod]
  calc
    _ =ᵐ[P] P[P[fun ω => f ω*g ω|A]|G] := (condExp_condExp_of_le hGA hA).symm
    _ =ᵐ[P] P[(∫ ω',g ω' ∂P) • f|G] := condExp_congr_ae hmid
    _ =ᵐ[P] (∫ ω',g ω' ∂P) • P[f|G] := condExp_smul _ _ _
    _ =ᵐ[P] fun ω => P[fun ω => cis (X ω)|G] ω * (∫ ω',cis (Y ω') ∂P) := by
      filter_upwards with ω
      simp [f,g,smul_eq_mul,mul_comm]

/-- An independent centred passive Gaussian contributes its variance and
zero mean when the active observation is refined. -/
theorem condExp_gaussian_add_of_indep {G A D : MeasurableSpace Ω}
    (hGA : G ≤ A) (hA : A ≤ mΩ) (hD : D ≤ mΩ) (hind : Indep D A P)
    {X Y : Ω → ℝ} (hx : Measurable[A] X) (hy : Measurable[D] Y)
    (hXi : Integrable X P) (hYi : Integrable Y P) (hY0 : ∫ ω,Y ω ∂P=0)
    {v : ℝ} (hYc : ∫ ω,cis (Y ω) ∂P=charGaussian 0 v)
    {V : Ω → ℝ} (hXc : P[fun ω => cis (X ω)|G] =ᵐ[P]
      fun ω => charGaussian (P[X|G] ω) (V ω)) :
    letI := mΩ
    P[fun ω => cis (X ω+Y ω)|G] =ᵐ[P]
      fun ω => charGaussian (P[fun ω => X ω+Y ω|G] ω) (V ω+v) := by
  letI := mΩ
  have he : P[Y|G] =ᵐ[P] fun _ => 0 := by
    have := condExp_indep_eq hD (hGA.trans hA) hy.stronglyMeasurable (indep_of_indep_of_le_right hind hGA)
    simpa only [hY0] using this
  filter_upwards [condExp_cis_add_of_indep (P := P) hGA hA hD hind hx hy,hXc,
    condExp_add hXi hYi G,he] with ω h1 h2 h3 h4
  rw [h1,h2,hYc,show (fun ω => X ω+Y ω) = X+Y from rfl,h3,Pi.add_apply,h4,add_zero]
  unfold charGaussian
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

end IGBlueprint.Lib.N42_1IndependentPart

#print axioms IGBlueprint.Lib.N42_1IndependentPart.condExp_cis_add_of_indep
#print axioms IGBlueprint.Lib.N42_1IndependentPart.condExp_gaussian_add_of_indep
