import IGBlueprint.Lib.N21_3BrownianTrig
import IGBlueprint.Lib.N21_3CancelTwist

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory Complex
open scoped NNReal ENNReal Real
namespace IGBlueprint.Lib.N22_1
open IGBlueprint N21_3 N21_2 InteractingSLE

/-- The conditional characteristic of the real increment of the
completed Brownian motion is the ordinary Gaussian characteristic. -/
theorem brownian_real_char_condExp {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ} {B : ℝ≥0→Ω→ℝ}
    (hB : IsFilteredBrownianReal F B P) {s t : ℝ≥0} (hst : s≤t) (a : ℝ) :
    P[fun x=>cis (a*(B t x-B s x))|F s]=ᵐ[P]
      fun _=>(Real.exp (-(a^2*((t:ℝ)-s))/2):ℂ) := by
  let n (x : Ω) := B t x-B s x
  have hn : Measurable n := ((hB.2.1 t).mono (F.le t) le_rfl).sub ((hB.2.1 s).mono (F.le s) le_rfl)
  have hnm : StronglyMeasurable[MeasurableSpace.comap n inferInstance] (fun x=>cis (a*n x)) :=
    (N21_2.continuous_cis.measurable.comp (measurable_const.mul (Measurable.of_comap_le (f:=n) le_rfl))).stronglyMeasurable
  have h := condExp_indep_eq hn.comap_le (F.le s) hnm
    (hB.2.2 s t hst)
  have hLaw := filtered_brownian_increment_law hB hst
  have hInt : ∫ x,cis (a*n x)∂P=(Real.exp (-(a^2*((t:ℝ)-s))/2):ℂ) := by
    rw [←integral_map hn.aemeasurable (show AEStronglyMeasurable (fun y : ℝ=>cis (a*y)) (P.map n) from (N21_2.continuous_cis.comp (continuous_const.mul continuous_id)).aestronglyMeasurable),hLaw]
    have hc := charFun_gaussianReal (μ:=0) (v:=((t:ℝ)-(s:ℝ)).toNNReal) a
    rw [charFun_apply_real,Real.coe_toNNReal _ (sub_nonneg.2 (NNReal.coe_le_coe.2 hst))] at hc
    rw [Complex.ofReal_exp]
    convert hc using 1
    · apply integral_congr_ae
      exact ae_of_all _ fun x=>by unfold cis;congr 1;push_cast;ring
    · congr 1
      push_cast
      ring
  exact h.trans (ae_of_all _ fun _=>hInt)

end IGBlueprint.Lib.N22_1
