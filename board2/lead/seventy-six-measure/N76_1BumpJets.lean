import IGBlueprint.Lib.N76_1BumpScale
import IGBlueprint.Lib.N76_1ConvolutionJets

/-! Spatial derivatives of the actual positive-width mollifier depend
continuously on both the width and the displacement. -/

set_option autoImplicit false
noncomputable section

open Set MeasureTheory Topology Metric Filter
open scoped Classical

namespace IGBlueprint.Lib.N76_1BumpJets

open N76_1CircleRead N76_1BumpScale N76_1TargetSmooth N76_1ConvolutionJets

/-- The exact derivative of the scaled bump, including its area factor. -/
theorem bump_jet_scale {s : ℝ} (hs : 0 < s) (n : ℕ) (z : ℂ) :
    iteratedFDeriv ℝ n (scaledBump s) z=((s^2)⁻¹*(s⁻¹)^n) • iteratedFDeriv ℝ n (scaledBump 1) (s⁻¹ • z) := by
  have he : scaledBump s=fun z : ℂ=>(s^2)⁻¹ • scaledBump 1 (s⁻¹ • z) := by
    funext z
    rw [bump_scale hs,smul_eq_mul,div_eq_mul_inv,mul_comm]
  have hd : ContDiff ℝ n (fun z : ℂ=>scaledBump 1 (s⁻¹ • z)) :=
    ((scaledBump_smooth 1).of_le (by exact_mod_cast (show (n:ℕ∞)≤⊤ from le_top))).comp (contDiff_const_smul _)
  rw [he,iteratedFDeriv_const_smul_apply' hd.contDiffAt,
    iteratedFDeriv_comp_const_smul _ ((scaledBump_smooth 1).of_le (by exact_mod_cast (show (n:ℕ∞)≤⊤ from le_top))),smul_smul]

/-- Joint continuity of every spatial derivative on strictly positive
widths; the zero-width limit is supplied by the Gaussian chaining. -/
theorem continuousOn_bumpJet (n : ℕ) : ContinuousOn
    (fun p : ℝ × ℂ=>iteratedFDeriv ℝ n (scaledBump p.1) p.2) {p | 0<p.1} := by
  have hi : ContinuousOn (fun p : ℝ × ℂ=>p.1⁻¹) {p | 0<p.1} :=
    continuous_fst.continuousOn.inv₀ (fun p hp=>ne_of_gt hp)
  have hscale : ContinuousOn (fun p : ℝ × ℂ=>(p.1^2)⁻¹*(p.1⁻¹)^n) {p | 0<p.1} :=
    ((continuous_fst.continuousOn.pow 2).inv₀ (fun p hp=>pow_ne_zero _ (ne_of_gt hp))).mul (hi.pow n)
  have hJ : Continuous (iteratedFDeriv ℝ n (scaledBump 1)) :=
    ((scaledBump_smooth 1).iteratedFDeriv_right (m:=0) (by simp)).continuous
  have hcomp := hJ.continuousOn.comp (hi.smul continuous_snd.continuousOn) (mapsTo_univ _ _)
  exact (hscale.smul hcomp).congr (fun p hp=>(bump_jet_scale hp n p.2))

/-- The derivative of the actual target smoothing equals the integral
of the translated bump derivative over the same original image law. -/
theorem target_jet {Z : Type*} [MeasurableSpace Z] (ν : Measure Z) [IsFiniteMeasure ν]
    {M : Z→ℂ} (hM : Measurable M) {s : ℝ} (hs : 0 < s) (n : ℕ) (z : ℂ) :
    iteratedFDeriv ℝ n (targetKernel s (ν.map M)) z=
      ∫ u,iteratedFDeriv ℝ n (scaledBump s) (z-M u)∂ν := by
  haveI : IsFiniteMeasure (ν.map M) := inferInstance
  have he := convolution_jet (ν.map M) continuous_id (scaledBump_smooth s) (scaledBump_compact hs) n z
  simp only [id_eq] at he
  unfold targetKernel
  rw [he]
  exact integral_map hM.aemeasurable
    (((scaledBump_smooth s).iteratedFDeriv_right (m:=0) (by simp)).continuous.comp (continuous_const.sub continuous_id)).aestronglyMeasurable

end IGBlueprint.Lib.N76_1BumpJets

#print axioms IGBlueprint.Lib.N76_1BumpJets.bump_jet_scale
#print axioms IGBlueprint.Lib.N76_1BumpJets.continuousOn_bumpJet
#print axioms IGBlueprint.Lib.N76_1BumpJets.target_jet
