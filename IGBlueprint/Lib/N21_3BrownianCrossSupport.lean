import IGBlueprint.Lib.N21_3GaussianError
import IGBlueprint.Lib.N2_2Brown

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Real Classical
namespace IGBlueprint.Lib.N21_3
open IGBlueprint IGBlueprint.Lib N2_2Ito InteractingSLE

theorem filtered_brownian_increment_law {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {F : Filtration ℝ≥0 (inferInstance : MeasurableSpace Ω)} {B : ℝ≥0→Ω→ℝ}
    (hB : IsFilteredBrownianReal F B P) {s t : ℝ≥0} (hst : s≤t) :
    P.map (fun x=>B t x-B s x)=gaussianReal 0 ((t:ℝ)-s).toNNReal := by
  have h := (hB.1.toIsPreBrownianReal.hasLaw_sub t s).map_eq
  change P.map (fun x=>B t x-B s x)=_ at h
  rw [Real.nndist_eq] at h
  have he : Real.nnabs ((t:ℝ)-(s:ℝ))=((t:ℝ)-s).toNNReal := by
    apply NNReal.eq
    rw [Real.coe_nnabs,abs_of_nonneg (sub_nonneg.2 (NNReal.coe_le_coe.2 hst)),Real.coe_toNNReal _ (sub_nonneg.2 (NNReal.coe_le_coe.2 hst))]
  exact h.trans (congrArg (gaussianReal 0) he)

theorem filtered_brownian_sqMart {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 (inferInstance : MeasurableSpace Ω)} {B : ℝ≥0→Ω→ℝ}
    (hB : IsFilteredBrownianReal F B P)
    (hnull : ∀ t N,MeasurableSet N→P N=0→MeasurableSet[F t] N) :
    IsSqMart F P B (fun t _=>(t:ℝ)) := by
  have h := WholeField.martingale_noiseOn hB hnull (G:=univ) MeasurableSet.univ (by simp)
  have he : WholeField.noiseOn B (univ:Set Ω)=B := by funext t x; simp [WholeField.noiseOn]
  rw [he] at h
  refine ⟨h.1,h.2,fun t=>?_⟩
  have hLaw := hB.1.toIsPreBrownianReal.hasLaw_eval t
  have hh := memLp_id_gaussianReal (μ:=0) (v:=t) 2
  rw [← hLaw.map_eq] at hh
  exact (memLp_map_measure_iff aestronglyMeasurable_id hLaw.aemeasurable).1 hh

end IGBlueprint.Lib.N21_3
