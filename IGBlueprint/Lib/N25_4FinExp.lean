import IGBlueprint.Lib.N22_1FinCG
import IGBlueprint.Lib.N26_2L

/-!
# Node 25.4: exponential moments of a conditionally Gaussian variable

`exp_on`: if `Y` is conditionally centred Gaussian given `G` with variance at most `s` on an event
`S` of `G`, then `∫_S e^{|c Y|} ≤ 2 e^{c² s / 2} P(S)`. The law of `Y` on `S` is the mixture of the
laws `N(0, v)`, by comparison of characteristic functions (`law_on`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Real ENNReal

namespace IGBlueprint.Lib.N25_4Fin

open N22_1Fin

variable {Ω : Type} {G : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
  [IsProbabilityMeasure P] {Y v : Ω → ℝ}

theorem gauss_cis (s : ℝ) : ∫ z, cis (s * z) ∂gaussianReal 0 1 =
    ((Real.exp (-(s ^ 2 / 2)) : ℝ) : ℂ) := by
  have h1 := charFun_gaussianReal (μ := 0) (v := 1) s
  rw [charFun_apply_real] at h1
  have e : (fun z : ℝ => cis (s * z)) = fun z : ℝ => Complex.exp (s * z * Complex.I) := by
    funext z; unfold cis; push_cast; rfl
  rw [e, h1, Complex.ofReal_exp]
  congr 1
  push_cast; ring

/-- The law on an event of the past, as a mixture. -/
theorem law_on (hG : G ≤ mΩ) (h : CG P G Y v) {S : Set Ω} (hS : MeasurableSet[G] S) :
    (P.restrict S).map Y =
      ((P.restrict S).prod (gaussianReal 0 1)).map fun p => √(v p.1) * p.2 := by
  have hv : AEMeasurable v (P.restrict S) := (h.vm' hG).restrict
  have hY : AEMeasurable Y (P.restrict S) := h.meas.restrict
  have hZ : AEMeasurable (fun p : Ω × ℝ => √(v p.1) * p.2)
      ((P.restrict S).prod (gaussianReal 0 1)) :=
    (Real.continuous_sqrt.measurable.comp_aemeasurable
      (hv.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst)).mul
      measurable_snd.aemeasurable
  have : IsFiniteMeasure ((P.restrict S).map Y) := inferInstance
  refine Measure.ext_of_charFun (funext fun t => ?_)
  rw [charFun_apply_real, charFun_apply_real, integral_map hY (by fun_prop),
    integral_map hZ (by fun_prop)]
  have hc : Continuous fun y : ℝ => Complex.exp (t * y * Complex.I) := by fun_prop
  have hi : Integrable (fun p : Ω × ℝ => Complex.exp (t * ((√(v p.1) * p.2 : ℝ) : ℂ) * Complex.I))
      ((P.restrict S).prod (gaussianReal 0 1)) := by
    refine Integrable.of_bound (hc.measurable.comp_aemeasurable hZ).aestronglyMeasurable 1
      (ae_of_all _ fun p => ?_)
    rw [← Complex.ofReal_mul]
    exact (Complex.norm_exp_ofReal_mul_I _).le
  rw [integral_prod _ hi]
  have e1 : ∀ ω, Complex.exp (t * (Y ω : ℂ) * Complex.I) = cis (t * Y ω) := fun ω => by
    unfold cis; push_cast; rfl
  simp only [e1]
  rw [h.char t S hS]
  refine integral_congr_ae ?_
  filter_upwards [ae_restrict_of_ae h.nn] with ω hω
  have e2 : ∀ z : ℝ, Complex.exp (t * ((√(v ω) * z : ℝ) : ℂ) * Complex.I) =
      cis (t * √(v ω) * z) := fun z => by unfold cis; push_cast; ring_nf
  simp only [e2]
  rw [gauss_cis, mul_pow, Real.sq_sqrt hω]

/-- **Exponential moment on an event of the past.** -/
theorem exp_on (hG : G ≤ mΩ) (h : CG P G Y v) {S : Set Ω} (hS : MeasurableSet[G] S) {s : ℝ}
    (hs : ∀ᵐ ω ∂P, ω ∈ S → v ω ≤ s) (c : ℝ) :
    ∫⁻ ω in S, ENNReal.ofReal (Real.exp |c * Y ω|) ∂P ≤
      2 * ENNReal.ofReal (Real.exp (c ^ 2 * s / 2)) * P S := by
  have hv : AEMeasurable v (P.restrict S) := (h.vm' hG).restrict
  have hY : AEMeasurable Y (P.restrict S) := h.meas.restrict
  have hZ : AEMeasurable (fun p : Ω × ℝ => √(v p.1) * p.2)
      ((P.restrict S).prod (gaussianReal 0 1)) :=
    (Real.continuous_sqrt.measurable.comp_aemeasurable
      (hv.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst)).mul
      measurable_snd.aemeasurable
  have hF : Measurable fun y : ℝ => ENNReal.ofReal (Real.exp |c * y|) := by fun_prop
  have e1 : ∫⁻ ω in S, ENNReal.ofReal (Real.exp |c * Y ω|) ∂P =
      ∫⁻ y, ENNReal.ofReal (Real.exp |c * y|) ∂(P.restrict S).map Y :=
    (lintegral_map' hF.aemeasurable hY).symm
  have hFZ : AEMeasurable (fun p : Ω × ℝ => ENNReal.ofReal (Real.exp |c * (√(v p.1) * p.2)|))
      ((P.restrict S).prod (gaussianReal 0 1)) := hF.comp_aemeasurable hZ
  rw [e1, law_on hG h hS, lintegral_map' hF.aemeasurable hZ, lintegral_prod _ hFZ,
    ← setLIntegral_const]
  have hg : HasGaussianLaw (id : ℝ → ℝ) (gaussianReal 0 1) :=
    ⟨aemeasurable_id, by rw [Measure.map_id]; infer_instance⟩
  have hg0 : ∫ x, (id : ℝ → ℝ) x ∂gaussianReal 0 1 = 0 := by
    simp
  have hg1 : Var[(id : ℝ → ℝ); gaussianReal 0 1] = 1 := by
    simp
  refine lintegral_mono_ae ?_
  have hSm := hG _ hS
  filter_upwards [ae_restrict_of_ae h.nn, ae_restrict_of_ae hs, self_mem_ae_restrict hSm]
    with ω h0 h1 h2
  have h3 := N26_2.lintegral_exp_abs_add_le hg hg0 0 (c * √(v ω))
  rw [hg1] at h3
  refine (le_of_eq ?_).trans (h3.trans ?_)
  · refine lintegral_congr fun z => ?_
    simp only [id, add_zero, mul_assoc]
  · gcongr
    rw [mul_zero, abs_zero, zero_add, mul_one, mul_pow, Real.sq_sqrt h0]
    gcongr
    exact h1 h2

end IGBlueprint.Lib.N25_4Fin
