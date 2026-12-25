import IGBlueprint.Lib.N21_2FinPush
import IGBlueprint.Lib.N25_6WindowReadMeas
import IGBlueprint.Lib.N76_1FinRefl
import Mathlib

/-!
# F4, part H: a Lipschitz function with compact support is a limit in energy of test functions
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical Convolution

namespace MoT.S03F4

variable {D V : Window}

/-- The convolution of `v` with a bump. -/
def mol (b : ContDiffBump (0 : ℂ)) (v : ℂ → ℝ) (z : ℂ) : ℝ := ∫ t, b.normed volume t * v (z - t)

theorem mol_eq (b : ContDiffBump (0 : ℂ)) (v : ℂ → ℝ) :
    mol b v = (b.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] v) := by
  funext z; rfl

theorem int_bump (b : ContDiffBump (0 : ℂ)) {g : ℂ → ℝ} (hg : Continuous g) :
    Integrable fun t => b.normed volume t * g t :=
  (b.continuous_normed.mul hg).integrable_of_hasCompactSupport
    (b.hasCompactSupport_normed.mul_right)

theorem mol_lip (b : ContDiffBump (0 : ℂ)) {v : ℂ → ℝ} {L : ℝ≥0} (hL : LipschitzWith L v) :
    LipschitzWith L (mol b v) := by
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  have hx := int_bump b (g := fun t => v (x - t)) (hL.continuous.comp (by fun_prop))
  have hy := int_bump b (g := fun t => v (y - t)) (hL.continuous.comp (by fun_prop))
  rw [Real.dist_eq]
  unfold mol
  rw [← integral_sub hx hy]
  have h1 : ∀ t, |b.normed volume t * v (x - t) - b.normed volume t * v (y - t)| ≤
      b.normed volume t * (L * dist x y) := by
    intro t
    rw [← mul_sub, abs_mul, abs_of_nonneg (b.nonneg_normed t)]
    refine mul_le_mul_of_nonneg_left ?_ (b.nonneg_normed t)
    have := hL.dist_le_mul (x - t) (y - t)
    rwa [Real.dist_eq, dist_sub_right] at this
  refine (abs_integral_le_integral_abs).trans ((integral_mono (hx.sub hy).abs
    (b.integrable_normed.mul_const _) h1).trans (le_of_eq ?_))
  rw [integral_mul_const, b.integral_normed, one_mul]

theorem fderiv_mol (b : ContDiffBump (0 : ℂ)) {v : ℂ → ℝ} {L : ℝ≥0} (hL : LipschitzWith L v) (z : ℂ) :
    fderiv ℝ (mol b v) z =
      (b.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] fderiv ℝ v) z := by
  have hd : ∀ᵐ t : ℂ, DifferentiableAt ℝ v (z - t) := by
    have h1 : MeasurePreserving (fun t : ℂ => z - t) volume volume :=
      Measure.measurePreserving_sub_left volume z
    exact h1.quasiMeasurePreserving.ae hL.ae_differentiableAt
  have h := hasFDerivAt_integral_of_dominated_loc_of_lip (μ := (volume : Measure ℂ)) (x₀ := z)
    (F := fun x t => b.normed volume t * v (x - t))
    (F' := fun t => b.normed volume t • fderiv ℝ v (z - t))
    (bound := fun t => b.normed volume t * L) (s := univ) univ_mem
    (Eventually.of_forall fun x => (int_bump b (g := fun t => v (x - t))
      (hL.continuous.comp (by fun_prop))).aestronglyMeasurable)
    (int_bump b (g := fun t => v (z - t)) (hL.continuous.comp (by fun_prop)))
    (b.continuous_normed.aestronglyMeasurable.smul
      ((measurable_fderiv ℝ v).comp (measurable_const.sub measurable_id)).aestronglyMeasurable)
    (Eventually.of_forall fun t => by
      refine LipschitzOnWith.of_dist_le_mul fun x _ y _ => ?_
      have h0 := b.nonneg_normed (μ := volume) t
      rw [Real.coe_nnabs, abs_of_nonneg (mul_nonneg h0 L.coe_nonneg), Real.dist_eq, ← mul_sub, abs_mul,
        abs_of_nonneg h0, mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ h0
      have := hL.dist_le_mul (x - t) (y - t)
      rwa [Real.dist_eq, dist_sub_right] at this)
    (b.integrable_normed.mul_const _)
    (hd.mono fun t ht => by
      have h1 : HasFDerivAt (fun x => v (x - t)) (fderiv ℝ v (z - t)) z := by
        have := HasFDerivAt.comp (f := fun x : ℂ => x - t) z ht.hasFDerivAt
          ((hasFDerivAt_id z).sub_const t)
        rwa [ContinuousLinearMap.comp_id] at this
      exact h1.const_mul _)
  exact h.2.fderiv

/-- **Mollification.** -/
theorem exists_moll {v : ℂ → ℝ} {L : ℝ≥0} (hL : LipschitzWith L v) (hc : HasCompactSupport v)
    (hs : tsupport v ⊆ points D) :
    ∃ f : ℕ → ℂ → ℝ, (∀ n, f n ∈ QuantumZipper.zeroSpace (D : Set ℂ)) ∧ (∀ n, LipschitzWith L (f n)) ∧
      (∃ R, ∀ n z, R < ‖z‖ → f n z = 0) ∧ (∀ z, Tendsto (fun n => f n z) atTop (𝓝 (v z))) ∧
      ∀ᵐ z, Tendsto (fun n => gradient (f n) z) atTop (𝓝 (gradient v z)) := by
  obtain ⟨δ, hδ, hδs⟩ := hc.isCompact.exists_cthickening_subset_open D.isOpen hs
  let b : ℕ → ContDiffBump (0 : ℂ) := fun n =>
    ⟨δ / (n + 1) / 2, δ / (n + 1), by positivity, half_lt_self (by positivity)⟩
  have hb : Tendsto (fun n => (b n).rOut) atTop (𝓝 0) := by
    have := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul δ
    rw [mul_zero] at this
    exact this.congr fun n => by show δ * (1 / ((n : ℝ) + 1)) = δ / (n + 1); ring
  have hbδ : ∀ n, (b n).rOut ≤ δ := fun n => div_le_self hδ.le (by
    have : (0 : ℝ) ≤ n := by positivity
    linarith)
  have hsupp : ∀ n, tsupport (mol (b n) v) ⊆ Metric.cthickening δ (tsupport v) := by
    intro n
    refine closure_minimal (fun z hz => ?_) Metric.isClosed_cthickening
    rw [mol_eq] at hz
    obtain ⟨t, ht, w, hw, rfl⟩ := support_convolution_subset _ hz
    rw [(b n).support_normed_eq, Metric.mem_ball, dist_zero_right] at ht
    refine Metric.mem_cthickening_of_dist_le _ w δ _ (subset_tsupport _ hw) ?_
    rw [dist_eq_norm, show t + w - w = t by ring]
    exact ht.le.trans (hbδ n)
  have hK := hc.isCompact.cthickening (r := δ)
  obtain ⟨R, hR⟩ := hK.isBounded.exists_norm_le
  refine ⟨fun n => mol (b n) v, fun n => ⟨?_, ?_, (hsupp n).trans hδs⟩, fun n => mol_lip _ hL,
    ⟨R, fun n z hz => ?_⟩, fun z => ?_, ?_⟩
  · show ContDiff ℝ _ (mol (b n) v)
    rw [mol_eq]
    exact (b n).hasCompactSupport_normed.contDiff_convolution_left _ (b n).contDiff_normed
      hL.continuous.locallyIntegrable
  · exact HasCompactSupport.of_support_subset_isCompact hK ((subset_tsupport _).trans (hsupp n))
  · by_contra h
    exact absurd (hR z (hsupp n (subset_tsupport _ h))) (not_le.2 hz)
  · simp only [mol_eq]
    exact ContDiffBump.convolution_tendsto_right_of_continuous hb hL.continuous z
  · have hli : LocallyIntegrable (fderiv ℝ v) volume := by
      refine (locallyIntegrable_const (L : ℝ)).mono (measurable_fderiv ℝ v).aestronglyMeasurable
        (Eventually.of_forall fun z => ?_)
      rw [Real.norm_of_nonneg L.coe_nonneg]
      exact norm_fderiv_le_of_lipschitz ℝ hL
    filter_upwards [ContDiffBump.ae_convolution_tendsto_right_of_locallyIntegrable (K := 2) hb
      (Eventually.of_forall fun n => by
        show δ / (n + 1) ≤ 2 * (δ / (n + 1) / 2)
        linarith) hli] with z hz
    have h1 : Tendsto (fun n => fderiv ℝ (mol (b n) v) z) atTop (𝓝 (fderiv ℝ v z)) :=
      hz.congr fun n => (fderiv_mol (b n) hL z).symm
    exact ((InnerProductSpace.toDual ℝ ℂ).symm.continuous.tendsto _).comp h1

theorem gradient_star {f : ℂ → ℝ} (z : ℂ) :
    gradient (fun w => f (star w)) z = star (gradient f (star z)) := by
  let e : ℂ ≃L[ℝ] ℂ := Complex.conjCLE
  have h1 : fderiv ℝ (fun w => f (star w)) z = (fderiv ℝ f (star z)).comp (e : ℂ →L[ℝ] ℂ) := by
    have := e.comp_right_fderiv (f := f) (x := z)
    exact this
  refine ext_inner_right ℝ fun w => ?_
  have h2 : ∀ (g : ℂ → ℝ) (x y : ℂ), inner ℝ (gradient g x) y = fderiv ℝ g x y := by
    intro g x y
    unfold gradient
    exact InnerProductSpace.toDual_symm_apply
  rw [h2, h1]
  have h3 := h2 f (star z) (star w)
  have h4 : inner ℝ (star (gradient f (star z))) w = inner ℝ (gradient f (star z)) (star w) := by
    rw [Complex.inner, Complex.inner]
    simp [Complex.mul_re]
  rw [h4, h3]
  rfl

/-- Mollification of an even function by even functions. -/
theorem exists_moll_even (hsD : MapsTo star (points D) (points D)) {v : ℂ → ℝ} {L : ℝ≥0}
    (hL : LipschitzWith L v) (hc : HasCompactSupport v) (hs : tsupport v ⊆ points D)
    (he : ∀ z, v (star z) = v z) :
    ∃ f : ℕ → ℂ → ℝ, (∀ n, f n ∈ QuantumZipper.zeroSpace (D : Set ℂ) ∧ ∀ z, f n (star z) = f n z) ∧
      (∀ n, LipschitzWith L (f n)) ∧
      (∃ R, ∀ n z, R < ‖z‖ → f n z = 0) ∧ (∀ z, Tendsto (fun n => f n z) atTop (𝓝 (v z))) ∧
      ∀ᵐ z, Tendsto (fun n => gradient (f n) z) atTop (𝓝 (gradient v z)) := by
  obtain ⟨f, hf, hfL, ⟨R, hR⟩, hl, hg⟩ := exists_moll hL hc hs
  let e : ℂ ≃L[ℝ] ℂ := Complex.conjCLE
  have hsm : ∀ n, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) fun w => f n (star w) := fun n =>
    (hf n).1.comp e.contDiff
  have hcs : ∀ n, HasCompactSupport fun w => f n (star w) := fun n =>
    (hf n).2.1.comp_homeomorph e.toHomeomorph
  have hts : ∀ n, tsupport (fun w => f n (star w)) ⊆ points D := by
    intro n z hz
    have h1 : tsupport (fun w => f n (star w)) = e.toHomeomorph ⁻¹' tsupport (f n) :=
      tsupport_comp_eq_preimage (f n) e.toHomeomorph
    rw [h1] at hz
    have := hsD ((hf n).2.2 hz)
    simpa [e] using this
  have hst : ∀ᵐ z : ℂ, Tendsto (fun n => gradient (f n) (star z)) atTop (𝓝 (gradient v (star z))) := by
    have h1 : MeasurePreserving (star : ℂ → ℂ) volume volume :=
      Complex.conjLIE.measurePreserving
    exact h1.quasiMeasurePreserving.ae hg
  refine ⟨fun n z => 2⁻¹ * f n z + 2⁻¹ * f n (star z), fun n => ⟨⟨?_, ?_, ?_⟩, fun z => ?_⟩, fun n => ?_,
    ⟨R, fun n z hz => ?_⟩, fun z => ?_, ?_⟩
  · exact (contDiff_const.mul (hf n).1).add (contDiff_const.mul (hsm n))
  · exact ((hf n).2.1.mul_left (f := fun _ => (2⁻¹ : ℝ))).add
      ((hcs n).mul_left (f := fun _ => (2⁻¹ : ℝ)))
  · refine (tsupport_add _ _).trans (union_subset ?_ ?_)
    · exact (tsupport_mul_subset_right (f := fun _ => (2⁻¹ : ℝ))).trans (hf n).2.2
    · exact (tsupport_mul_subset_right (f := fun _ => (2⁻¹ : ℝ))).trans (hts n)
  · simp only [star_star]; ring
  · refine LipschitzWith.of_dist_le_mul fun x y => ?_
    have h1 := (hfL n).dist_le_mul x y
    have h2 := (hfL n).dist_le_mul (star x) (star y)
    have h3 : dist (star x) (star y) = dist x y := Complex.conjLIE.dist_map x y
    rw [h3] at h2
    rw [Real.dist_eq] at h1 h2 ⊢
    rw [show 2⁻¹ * f n x + 2⁻¹ * f n (star x) - (2⁻¹ * f n y + 2⁻¹ * f n (star y)) =
      2⁻¹ * (f n x - f n y) + 2⁻¹ * (f n (star x) - f n (star y)) by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2⁻¹)]
    linarith
  · show 2⁻¹ * f n z + 2⁻¹ * f n (star z) = 0
    rw [hR n z hz, hR n (star z) (by rwa [norm_star])]; simp
  · have h1 := ((hl z).const_mul 2⁻¹).add ((hl (star z)).const_mul 2⁻¹)
    rw [he z] at h1
    convert h1 using 2
    ring
  · filter_upwards [hg, hst] with z h1 h2
    have h3 : ∀ n, gradient (fun z => 2⁻¹ * f n z + 2⁻¹ * f n (star z)) z =
        (2⁻¹ : ℝ) • gradient (f n) z + (2⁻¹ : ℝ) • star (gradient (f n) (star z)) := by
      intro n
      rw [← gradient_star]
      unfold gradient
      rw [← map_smul, ← map_smul, ← map_add]
      congr 1
      have d1 := (((hf n).1.differentiable (by simp)) z).const_mul (2⁻¹ : ℝ)
      have d2 := (((hsm n).differentiable (by simp)) z).const_mul (2⁻¹ : ℝ)
      rw [fderiv_fun_add d1 d2, fderiv_const_mul (((hf n).1.differentiable (by simp)) z),
        fderiv_const_mul (((hsm n).differentiable (by simp)) z)]
    simp only [h3]
    have h4 : gradient v z = (2⁻¹ : ℝ) • gradient v z + (2⁻¹ : ℝ) • star (gradient v (star z)) := by
      have h5 : star (gradient v (star z)) = gradient v z := by
        rw [← gradient_star]
        congr 1
        funext w
        exact he w
      rw [h5, ← add_smul]; norm_num
    rw [h4]
    exact (h1.const_smul _).add ((continuous_star.tendsto _).comp h2 |>.const_smul _)

end MoT.S03F4
