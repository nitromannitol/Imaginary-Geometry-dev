import IGBlueprint.Lib.N30_2NoiseContainment
import Mathlib.MeasureTheory.Measure.Prod

/-! A labelled containment test on record events also controls joint
record and local-field events. The extension uses actual rectangles
and countable additivity of the integral over the containment event. -/

set_option autoImplicit false
noncomputable section

open Set Filter MeasureTheory
open IGBlueprint

namespace IGBlueprint.Lib.N30_2JointContainment

open N30_2NoiseContainment N30_2ReadIndependence

variable {Ω X Z : Type} {mΩ : MeasurableSpace Ω} [MeasurableSpace X] [MeasurableSpace Z]
  {P : Measure Ω} [IsFiniteMeasure P]

/-- Centering on all record events extends to all joint local-field
and record events on a fixed containment event. -/
theorem integral_zero_on_joint {R : Ω → X} {L : Ω → Z} (hR : Measurable[mΩ] R) (hL : Measurable[mΩ] L)
    {H J : MeasurableSpace Ω} (hH : H ≤ mΩ) (hJH : J ≤ H) (hLJ : Measurable[J] L)
    {Y : Ω → ℝ} (hYi : Integrable Y P) (hYH : AEStronglyMeasurable[H] Y P)
    (hzero : condExp J P Y =ᵐ[P] 0) {E : Set Ω} (hE : MeasurableSet[observed R] E)
    (htest : ∀ B, MeasurableSet[observed R] B →
      condExp H P ((E ∩ B).indicator (1 : Ω → ℝ)) =ᵐ[P] condExp J P ((E ∩ B).indicator (1 : Ω → ℝ)))
    {B : Set Ω} (hB : MeasurableSet[observed (fun ω => (R ω,L ω))] B) :
    ∫ ω in B, Y ω ∂P.restrict E = 0 := by
  letI := mΩ
  let T (ω : Ω) := (R ω,L ω)
  let ν := P.restrict E
  have hJ := hJH.trans hH
  have hT : Measurable[mΩ] T := hR.prodMk hL
  have hYiν : Integrable Y ν := hYi.restrict
  have hrect (s : Set X) (t : Set Z) (hs : MeasurableSet s) (ht : MeasurableSet t) :
      ∫ ω in T ⁻¹' (s ×ˢ t), Y ω ∂ν = 0 := by
    let B₀ := R ⁻¹' s
    let C := L ⁻¹' t
    let I := C.indicator (1 : Ω → ℝ)
    have hB₀ : MeasurableSet[observed R] B₀ := ⟨s,hs,rfl⟩
    have hCJ : MeasurableSet[J] C := hLJ ht
    have hCm := hJ C hCJ
    have hI : Integrable I P := (integrable_const (1 : ℝ)).indicator hCm
    have hIJ : StronglyMeasurable[J] I := stronglyMeasurable_const.indicator hCJ
    have hIH : StronglyMeasurable[H] I := hIJ.mono hJH
    have hprod : Integrable (Y*I) P := hYi.mul_bdd (c := 1) hI.aestronglyMeasurable (ae_of_all _ fun ω => by
      by_cases hw : ω ∈ C <;> simp [I,hw])
    have hzI : condExp J P (Y*I) =ᵐ[P] 0 :=
      (condExp_mul_of_aestronglyMeasurable_right hIJ.aestronglyMeasurable hprod hYi).trans (hzero.mono fun ω hw => by
        change condExp J P Y ω * I ω = 0
        change condExp J P Y ω = 0 at hw
        rw [hw,zero_mul])
    have hprodH : AEStronglyMeasurable[H] (Y*I) P := hYH.mul hIH.aestronglyMeasurable
    have hz := condExp_zero_on_of_containment hR.comap_le hH hJ hprod hprodH hzI hE htest
    have hzν := (condExp_restrict_ae_eq_restrict hR.comap_le hE hprod).trans hz
    have hInt := integral_congr_ae (ae_restrict_of_ae (μ := ν) hzν : condExp (observed R) ν (Y*I) =ᵐ[ν.restrict B₀] 0)
    have hInt0 : ∫ ω in B₀, (Y*I) ω ∂ν = 0 := by
      rw [← setIntegral_condExp hR.comap_le hprod.restrict hB₀]
      change (∫ ω in B₀, condExp (observed R) ν (Y*I) ω ∂ν) = 0
      rw [hInt]
      simp only [Pi.zero_apply,integral_zero]
    have hEq : T ⁻¹' (s ×ˢ t) = B₀ ∩ C := rfl
    rw [hEq,inter_comm,← Measure.restrict_restrict hCm]
    -- Use the indicator on the local-field event under the record restriction.
    rw [← integral_indicator hCm]
    convert hInt0 using 1
    congr 1
    funext ω
    by_cases hw : ω ∈ C <;> simp [I,hw]
  have hu : ∫ ω, Y ω ∂ν = 0 := by
    simpa using hrect Set.univ Set.univ MeasurableSet.univ MeasurableSet.univ
  obtain ⟨s,hs,rfl⟩ := hB
  refine MeasurableSpace.induction_on_inter generateFrom_prod.symm isPiSystem_prod (by simp) ?_ ?_ ?_ s hs
  · rintro _ ⟨s,hs,t,ht,rfl⟩
    exact hrect s t hs ht
  · intro s hs h
    rw [preimage_compl,setIntegral_compl (hT hs) hYiν,h,hu,sub_zero]
  · intro s hd hm hz
    rw [preimage_iUnion,integral_iUnion (fun n => hT (hm n)) (hd.mono fun _ _ h => h.preimage T) hYiν.integrableOn]
    have heq : (fun n => ∫ ω in T ⁻¹' s n, Y ω ∂ν) = 0 := funext hz
    rw [heq]
    exact tsum_zero

end IGBlueprint.Lib.N30_2JointContainment
