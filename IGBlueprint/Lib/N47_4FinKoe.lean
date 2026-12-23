import SupercriticalConformalCovariance.Univalent.KoebeCore
import InteractingSLE.Spec.Supplement.R6RefPhase

/-!
# Node 47.4, the last cell: univalent maps on large half-discs

`near_id`: an injective map of a large half-disc into the half-plane which is real on the reals, fixes `0` and keeps a point of modulus 1 on the circle is
close to the identity, with its divided differences.
-/

set_option autoImplicit false
noncomputable section

open Complex Set Metric Filter Topology
open QuantumZipper (H Hbar)
open QuantumZipper.CA (schwarzReflect)
open InteractingSLE.R16 (IsRealBoundaryConformal)

namespace IGBlueprint.Lib.N47_4Fin

theorem exists_bound : ∃ C : ℝ, 0 ≤ C ∧ ∀ (f : ℂ → ℂ) (r : ℝ), 0 < r → DifferentiableOn ℂ f (ball 0 r) → InjOn f (ball 0 r) → deriv f 0 = 1 →
    ∀ z : ℂ, ‖z‖ ≤ r / 4 → ‖deriv f z - 1‖ ≤ C * ‖z‖ / r := by
  obtain ⟨C, hC⟩ : ∃ C : ℝ, ∀ (f : ℂ → ℂ) (r : ℝ), 0 < r → DifferentiableOn ℂ f (ball 0 r) → InjOn f (ball 0 r) → deriv f 0 = 1 →
      ∀ z : ℂ, ‖z‖ ≤ r / 4 → ‖deriv f z - 1‖ ≤ C * ‖z‖ / r :=
    ⟨_, fun f r hr hd hi h0 z hz => SupercriticalConformalCovariance.Univalent.normalized_deriv_bound hr hd hi h0 hz⟩
  refine ⟨|C|, abs_nonneg _, fun f r hr hd hi h0 z hz => (hC f r hr hd hi h0 z hz).trans ?_⟩
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self C) (norm_nonneg _)) hr.le

/-- The derivative at `0` is a positive number. -/
theorem refl_deriv {φ : ℂ → ℂ} {r : ℝ} (hr : 0 < r) (h : IsRealBoundaryConformal φ 0 r) :
    ∃ a : ℝ, 0 < a ∧ deriv (schwarzReflect φ) 0 = a := by
  have h1 := h.deriv_schwarzReflect_pos (y := 0) (by simpa using hr)
  refine ⟨_, h1.2, Complex.ext rfl ?_⟩
  simpa using h1.1

/-- **A univalent map on a large half-disc is close to the identity.** -/
theorem near_id {φ : ℕ → ℂ → ℂ} {r : ℕ → ℝ} (hr : Tendsto r atTop atTop) (h : ∀ n, IsRealBoundaryConformal (φ n) 0 (r n)) (h0 : ∀ n, φ n 0 = 0)
    {z₀ : ℂ} (hz₀ : z₀ ∈ H) (h1 : ‖z₀‖ = 1) (h2 : ∀ n, ‖φ n z₀‖ = 1) {R ε : ℝ} (hR : 1 ≤ R) (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ z ∈ Hbar, ∀ w ∈ Hbar, ‖z‖ ≤ R → ‖w‖ ≤ R → ‖φ n w - φ n z - (w - z)‖ ≤ ε * ‖w - z‖ := by
  obtain ⟨C, hC0, hC⟩ := exists_bound
  obtain ⟨δ, hδ, hδ2, hδ5⟩ : ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 / 2 ∧ 5 * δ ≤ ε := ⟨min (1 / 2) (ε / 5), by positivity, min_le_left _ _, by
    linarith [min_le_right (1 / 2) (ε / 5)]⟩
  have hs : ∀ᶠ n in atTop, C * R / r n < δ := (hr.const_div_atTop (C * R)).eventually (Iio_mem_nhds hδ)
  filter_upwards [hr.eventually_ge_atTop (4 * R), hs] with n hn hsn
  have hrn : 0 < r n := by linarith
  obtain ⟨a, ha, hda⟩ := refl_deriv hrn (h n)
  set G : ℂ → ℂ := schwarzReflect (φ n) with hG
  have hd : DifferentiableOn ℂ G (ball 0 (r n)) := by simpa using (h n).differentiableOn_schwarzReflect
  have hi : InjOn G (ball 0 (r n)) := by simpa using (h n).injOn_schwarzReflect
  have hac : (a : ℂ) ≠ 0 := by exact_mod_cast ha.ne'
  let g : ℂ → ℂ := fun z => G z / a
  have hgd : DifferentiableOn ℂ g (ball 0 (r n)) := hd.div_const _
  have hgi : InjOn g (ball 0 (r n)) := fun x hx y hy hxy => hi hx hy ((div_left_inj' hac).1 hxy)
  have hg0 : deriv g 0 = 1 := by simp only [g, deriv_div_const]; rw [hda, div_self hac]
  have hsub : closedBall (0 : ℂ) R ⊆ ball 0 (r n) := closedBall_subset_ball (by linarith)
  have hdg : ∀ z ∈ closedBall (0 : ℂ) R, DifferentiableAt ℂ g z := fun z hz => hgd.differentiableAt (isOpen_ball.mem_nhds (hsub hz))
  have hb : ∀ z ∈ closedBall (0 : ℂ) R, ‖deriv (fun x => g x - x) z‖ ≤ δ := fun z hz => by
    have hzR : ‖z‖ ≤ R := by simpa using hz
    have e : deriv (fun x => g x - x) z = deriv g z - 1 := (deriv_fun_sub (hdg z hz) differentiableAt_id).trans (by simp)
    rw [e]
    refine (hC g (r n) hrn hgd hgi hg0 z (by linarith)).trans ((div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hzR hC0) hrn.le).trans hsn.le)
  have key : ∀ z ∈ closedBall (0 : ℂ) R, ∀ w ∈ closedBall (0 : ℂ) R, ‖g w - g z - (w - z)‖ ≤ δ * ‖w - z‖ := fun z hz w hw => by
    have h3 := (convex_closedBall (0 : ℂ) R).norm_image_sub_le_of_norm_deriv_le (f := fun x => g x - x) (fun x hx => (hdg x hx).sub differentiableAt_id)
      hb hz hw
    have e : g w - w - (g z - z) = g w - g z - (w - z) := by ring
    rwa [e] at h3
  have hGe : ∀ z ∈ Hbar, G z = φ n z := fun z hz => ite_eq_left hz
  have hG0 : G 0 = 0 := by rw [hGe 0 (show (0 : ℝ) ≤ (0 : ℂ).im by simp), h0]
  have hzb : z₀ ∈ closedBall (0 : ℂ) R := by simpa [h1] using hR
  have h3 := key 0 (by simpa using by linarith) z₀ hzb
  have hg00 : g 0 = 0 := by show G 0 / a = 0; rw [hG0, zero_div]
  rw [hg00, sub_zero, sub_zero, h1, mul_one] at h3
  have h4 : ‖g z₀‖ = a⁻¹ := by
    show ‖G z₀ / a‖ = _
    rw [hGe z₀ (show (0 : ℝ) ≤ z₀.im from (show (0 : ℝ) < z₀.im from hz₀).le), norm_div, h2, Complex.norm_real, Real.norm_of_nonneg ha.le, one_div]
  have h5 : |a⁻¹ - 1| ≤ δ := by
    have := abs_norm_sub_norm_le (g z₀) z₀
    rw [h4, h1] at this
    exact this.trans h3
  have h6 : |a - 1| ≤ 2 * δ ∧ a ≤ 2 := by
    obtain ⟨h7, h8⟩ := abs_le.1 h5
    have h9 : 1 / 2 ≤ a⁻¹ := by linarith
    have h10 : a ≤ 2 := by rw [← inv_inv a]; calc (a⁻¹)⁻¹ ≤ (1 / 2 : ℝ)⁻¹ := inv_anti₀ (by norm_num) h9
                                                _ = 2 := by norm_num
    have h11 : a - 1 = -(a * (a⁻¹ - 1)) := by field_simp; ring
    refine ⟨?_, h10⟩
    rw [h11, abs_neg, abs_mul, abs_of_pos ha]
    exact mul_le_mul h10 h5 (abs_nonneg _) (by norm_num)
  intro z hz w hw hzR hwR
  have h7 := key z (by simpa using hzR) w (by simpa using hwR)
  have h8 : φ n w - φ n z - (w - z) = a * (g w - g z - (w - z)) + (a - 1 : ℝ) * (w - z) := by
    rw [← hGe z hz, ← hGe w hw]
    show _ = (a : ℂ) * (G w / a - G z / a - (w - z)) + _
    push_cast
    field_simp
    ring
  rw [h8]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg ha.le, Real.norm_eq_abs]
  have h9 := mul_le_mul h6.2 h7 (norm_nonneg _) (by norm_num)
  have h10 := mul_le_mul_of_nonneg_right h6.1 (norm_nonneg (w - z))
  have h11 := mul_le_mul_of_nonneg_right hδ5 (norm_nonneg (w - z))
  nlinarith [mul_nonneg hδ.le (norm_nonneg (w - z))]

end IGBlueprint.Lib.N47_4Fin
