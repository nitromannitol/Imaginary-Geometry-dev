import MoTWeld.FourierInversion
import MoTWeld.LabelledPoints
import MoTWeld.StableExponent

/-!
# A planar stable subordinator has jointly continuous densities

The inverse Fourier transform of `exp (-T Ψ)` is jointly continuous in the time `T > 0` and the place, and it is the density of every probability
measure with this Fourier transform.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology FourierTransform
open scoped ENNReal Real RealInnerProductSpace

namespace MoT.Weld.StableDensity

/-- The Fourier transform at the time `T`, in the normalization of Mathlib. -/
def trans (Λ : Measure (ℝ × ℝ)) (T : ℝ) (v : ℝ × ℝ) : ℂ := Complex.exp (-(T * expo Λ ((-(2 * π)) • v)))

/-- The density. -/
def dens (Λ : Measure (ℝ × ℝ)) (T : ℝ) (z : ℝ × ℝ) : ℝ := (∫ v, cs (2 * π * dt v z) * trans Λ T v).re

variable {Λ : Measure (ℝ × ℝ)} {α c : ℝ}

theorem norm_trans_le (hα : 0 < α) (hc : 0 < c) (hl : ∀ ξ, c * ‖ξ‖ ^ α ≤ (expo Λ ξ).re) {T S : ℝ} (hS : 0 < S) (h : S ≤ T)
    (v : ℝ × ℝ) : ‖trans Λ T v‖ ≤ Real.exp (-(S * c * ‖v‖ ^ α)) := by
  have h1 : ‖v‖ ≤ ‖(-(2 * π)) • v‖ := by
    rw [norm_smul, norm_neg, Real.norm_of_nonneg (by positivity)]
    exact le_mul_of_one_le_left (norm_nonneg v) (by linarith [Real.pi_gt_three])
  have h2 := (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (norm_nonneg v) h1 hα.le) hc.le).trans (hl _)
  have h3 : 0 ≤ c * ‖v‖ ^ α := by positivity
  rw [trans, Complex.norm_exp, Complex.neg_re, Complex.re_ofReal_mul]
  refine Real.exp_le_exp.2 (neg_le_neg ?_)
  rw [mul_assoc]
  exact mul_le_mul h h2 h3 (hS.le.trans h)

theorem continuous_trans (hΨ : Continuous (expo Λ)) : Continuous fun p : ℝ × (ℝ × ℝ) => trans Λ p.1 p.2 := by
  unfold trans
  have : Continuous fun p : ℝ × (ℝ × ℝ) => expo Λ ((-(2 * π)) • p.2) := hΨ.comp (by fun_prop)
  fun_prop

theorem integrable_trans (hΨ : Continuous (expo Λ)) (hα : 0 < α) (hc : 0 < c) (hl : ∀ ξ, c * ‖ξ‖ ^ α ≤ (expo Λ ξ).re) {T : ℝ}
    (hT : 0 < T) : Integrable (trans Λ T) :=
  (integrable_stretched (mul_pos hT hc) hα).mono' ((continuous_trans hΨ).comp (Continuous.prodMk_right T)).aestronglyMeasurable
    (Eventually.of_forall (norm_trans_le hα hc hl hT le_rfl))

/-- **Joint continuity.** -/
theorem continuousOn_dens (hΨ : Continuous (expo Λ)) (hα : 0 < α) (hc : 0 < c) (hl : ∀ ξ, c * ‖ξ‖ ^ α ≤ (expo Λ ξ).re) :
    ContinuousOn (fun x : ℝ × (ℝ × ℝ) => dens Λ x.1 x.2) (Ioi 0 ×ˢ univ) := by
  rintro ⟨T, z⟩ ⟨hT, -⟩
  have hT : 0 < T := hT
  refine ContinuousAt.continuousWithinAt (Complex.continuous_re.continuousAt.comp ?_)
  have hcont : ∀ v : ℝ × ℝ, Continuous fun x : ℝ × (ℝ × ℝ) => cs (2 * π * dt v x.2) * trans Λ x.1 v := fun v =>
    (continuous_cs.comp (continuous_const.mul (continuous_dt.comp (by fun_prop : Continuous fun x : ℝ × (ℝ × ℝ) => (v, x.2))))).mul
      ((continuous_trans hΨ).comp (by fun_prop : Continuous fun x : ℝ × (ℝ × ℝ) => (x.1, v)))
  refine continuousAt_of_dominated (bound := fun v => Real.exp (-(T / 2 * c * ‖v‖ ^ α))) (Eventually.of_forall fun x => ?_) ?_
    (integrable_stretched (by positivity) hα) (Eventually.of_forall fun v => (hcont v).continuousAt)
  · exact ((continuous_cs.comp (continuous_const.mul (continuous_dt.comp (Continuous.prodMk_left x.2)))).mul
      ((continuous_trans hΨ).comp (Continuous.prodMk_right x.1))).aestronglyMeasurable
  · have h : ∀ᶠ x : ℝ × (ℝ × ℝ) in 𝓝 (T, z), T / 2 < x.1 := continuous_fst.continuousAt.eventually (lt_mem_nhds (half_lt_self hT))
    filter_upwards [h] with x hx
    refine Eventually.of_forall fun v => ?_
    rw [norm_mul, norm_cs, one_mul]
    exact norm_trans_le hα hc hl (half_pos hT) hx.le v

/-- The plane with its Euclidean norm. -/
abbrev Eu : Type := WithLp 2 (ℝ × ℝ)

theorem inner_eq (x y : Eu) : ⟪x, y⟫ = dt x.ofLp y.ofLp := by
  rw [WithLp.prod_inner_apply]
  simp [dt, mul_comm]

theorem embedding_ofLp : MeasurableEmbedding (WithLp.ofLp : Eu → ℝ × ℝ) := (MeasurableEquiv.toLp 2 (ℝ × ℝ)).symm.measurableEmbedding

theorem continuous_fourierInv {φ : Eu → ℂ} (hi : Integrable φ) : Continuous (𝓕⁻ φ) := by
  have hL : Continuous fun p : Eu × Eu => (-innerₗ Eu) p.1 p.2 := (continuous_inner (𝕜 := ℝ) (E := Eu)).neg
  have h := VectorFourier.fourierIntegral_continuous (μ := (volume : Measure Eu)) Real.continuous_fourierChar hL hi
  exact h

theorem char_eq (z : ℝ × ℝ) (ξ : Eu) : ((𝐞 (-⟪(WithLp.toLp 2 z : Eu), ξ⟫) : Circle) : ℂ) = cs (dt ((-(2 * π)) • ξ.ofLp) z) := by
  rw [inner_eq, Real.fourierChar_apply, cs]
  congr 3
  simp only [dt, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  ring

theorem trans_eq {T : ℝ} (μ : Measure (ℝ × ℝ)) (hμ : ∀ ξ, ∫ z, cs (dt ξ z) ∂μ = Complex.exp (-(T * expo Λ ξ))) (ξ : Eu) :
    trans Λ T ξ.ofLp = ∫ x, ((𝐞 (-⟪x, ξ⟫) : Circle) : ℂ) ∂μ.map (WithLp.toLp 2 : ℝ × ℝ → Eu) := by
  have hc : Continuous fun x : Eu => ((𝐞 (-⟪x, ξ⟫) : Circle) : ℂ) :=
    continuous_subtype_val.comp (Real.continuous_fourierChar.comp (continuous_id.inner continuous_const).neg)
  rw [integral_map (WithLp.volume_preserving_toLp ℝ ℝ).measurable.aemeasurable hc.aestronglyMeasurable, trans, ← hμ]
  exact integral_congr_ae (Eventually.of_forall fun z => (char_eq z ξ).symm)

theorem fourierInv_trans (T : ℝ) (x : Eu) : (𝓕⁻ (fun v : Eu => trans Λ T v.ofLp) x).re = dens Λ T x.ofLp := by
  rw [Real.fourierInv_eq', dens, ← (WithLp.volume_preserving_ofLp ℝ ℝ).integral_comp embedding_ofLp]
  refine congrArg Complex.re (integral_congr_ae (Eventually.of_forall fun v => ?_))
  simp only [inner_eq, smul_eq_mul, cs]

section

open MeasureTheory Set Filter Topology FourierTransform
open scoped ENNReal Real

/-- Densities carried from the Euclidean plane to the product. -/
theorem map_density {μ : Measure (ℝ × ℝ)} {g : ℝ × ℝ → ℝ≥0∞} (hg : Measurable g)
    (h : μ.map (WithLp.toLp 2 : ℝ × ℝ → Eu) = (volume : Measure Eu).withDensity fun x => g x.ofLp) : μ = volume.withDensity g := by
  have mt : Measurable (WithLp.toLp 2 : ℝ × ℝ → Eu) := (WithLp.volume_preserving_toLp ℝ ℝ).measurable
  have po : MeasurePreserving (WithLp.ofLp : Eu → ℝ × ℝ) volume volume := WithLp.volume_preserving_ofLp ℝ ℝ
  have h1 : (μ.map (WithLp.toLp 2 : ℝ × ℝ → Eu)).map (WithLp.ofLp : Eu → ℝ × ℝ) = μ := by
    rw [Measure.map_map po.measurable mt]
    exact Measure.map_id
  rw [← h1, h]
  ext A hA
  rw [Measure.map_apply po.measurable hA, withDensity_apply _ (po.measurable hA), withDensity_apply _ hA]
  exact po.setLIntegral_comp_preimage hA hg

variable {Λ : Measure (ℝ × ℝ)} {α c : ℝ}

theorem continuous_dens (hΨ : Continuous (expo Λ)) (hα : 0 < α) (hc : 0 < c) (hl : ∀ ξ, c * ‖ξ‖ ^ α ≤ (expo Λ ξ).re) {T : ℝ}
    (hT : 0 < T) : Continuous (dens Λ T) := by
  have h1 : Continuous fun z : ℝ × ℝ => (T, z) := Continuous.prodMk_right T
  have h2 : ∀ z : ℝ × ℝ, (T, z) ∈ Ioi (0 : ℝ) ×ˢ (univ : Set (ℝ × ℝ)) := fun z => ⟨hT, mem_univ z⟩
  exact (continuousOn_dens hΨ hα hc hl).comp_continuous h1 h2

theorem integrable_transEu (hΨ : Continuous (expo Λ)) (hα : 0 < α) (hc : 0 < c) (hl : ∀ ξ, c * ‖ξ‖ ^ α ≤ (expo Λ ξ).re) {T : ℝ}
    (hT : 0 < T) : Integrable fun v : Eu => trans Λ T v.ofLp :=
  ((WithLp.volume_preserving_ofLp ℝ ℝ).integrable_comp_emb embedding_ofLp).2 (integrable_trans hΨ hα hc hl hT)

/-- **The density of a measure with the given transform.** -/
theorem eq_dens (hΨ : Continuous (expo Λ)) (hα : 0 < α) (hc : 0 < c) (hl : ∀ ξ, c * ‖ξ‖ ^ α ≤ (expo Λ ξ).re) {T : ℝ} (hT : 0 < T)
    (μ : Measure (ℝ × ℝ)) [IsProbabilityMeasure μ] (hμ : ∀ ξ, ∫ z, cs (dt ξ z) ∂μ = Complex.exp (-(T * expo Λ ξ))) :
    μ = volume.withDensity fun z => ENNReal.ofReal (dens Λ T z) := by
  have hi := integrable_transEu hΨ hα hc hl hT
  have key := eq_withDensity (μ.map (WithLp.toLp 2 : ℝ × ℝ → Eu)) (fun v : Eu => trans Λ T v.ofLp) (trans_eq μ hμ) hi
    (continuous_fourierInv hi)
  have e : (fun x : Eu => ENNReal.ofReal (𝓕⁻ (fun v : Eu => trans Λ T v.ofLp) x).re) = fun x : Eu => ENNReal.ofReal (dens Λ T x.ofLp) :=
    funext fun x => congrArg ENNReal.ofReal (fourierInv_trans T x)
  rw [e] at key
  exact map_density (g := fun z => ENNReal.ofReal (dens Λ T z))
    (ENNReal.measurable_ofReal.comp (continuous_dens hΨ hα hc hl hT).measurable) key

end

section

open MeasureTheory Set

/-- **A planar strictly stable subordinator with full support of directions has jointly continuous densities.** -/
theorem stableSmooth :
    ∀ α ∈ Ioo (0 : ℝ) 1, ∀ Λ : Measure (ℝ × ℝ), Jumps α Λ → ∃ q, Densities Λ q := by
  intro α hα Λ J
  obtain ⟨c, hc, hl⟩ := expo_lower J.pos J.small J.scale J.ratio hα.1
  have hΨ := continuous_expo J.pos J.small
  refine ⟨dens Λ, continuousOn_dens hΨ hα.1 hc hl, fun T μ hT hμ h _ => ?_⟩
  exact eq_dens hΨ hα.1 hc hl hT μ h

end

end MoT.Weld.StableDensity
