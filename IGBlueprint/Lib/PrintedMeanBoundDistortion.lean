import IGBlueprint.Lib.KoebeScaling
import QuantumZipper.Proofs.Complex.KoebeDistortion
import QuantumZipper.Proofs.Complex.BasicsUnivalent

/-!
For the bound on the mean near an old arc.  A univalent function of a disk which omits zero
stays close to its value at the centre, and its derivative close to the derivative at the
centre, on a smaller disk of a universal relative size.
-/

open Set Filter Topology Metric Complex
open scoped Real

namespace IGBlueprint.PrintedP5

/-- A univalent function of a disk which omits zero is close to its value at the centre, and its
derivative to the derivative at the centre, on a disk of universal relative size. -/
theorem univalent_omitting_zero_distortion :
    ∃ c : ℝ, 0 < c ∧ c ≤ 1 / 4 ∧ ∀ (G : ℂ → ℂ) (x : ℂ) (δ : ℝ), 0 < δ →
      DifferentiableOn ℂ G (ball x δ) → InjOn G (ball x δ) → (∀ w ∈ ball x δ, G w ≠ 0) →
      ‖G x‖ = 1 → deriv G x ≠ 0 ∧ ∀ w ∈ ball x (c * δ),
        ‖G w / G x - 1‖ ≤ 1 / 2 ∧ ‖deriv G w / deriv G x - 1‖ ≤ 1 / 2 := by
  set p : ℝ := QuantumZipper.CA.Koebe.koebeDistExp with hp
  have hp0 : 0 < p := QuantumZipper.CA.Koebe.koebeDistExp_pos
  set M : ℝ := (2 : ℝ) ^ p with hM
  set P : ℝ := (4 / 3 : ℝ) ^ p with hP
  have hM0 : 0 < M := Real.rpow_pos_of_pos (by norm_num) _
  have hP1 : 1 ≤ P := Real.one_le_rpow (by norm_num) hp0.le
  set c : ℝ := min (1 / (8 * (4 * M + 1))) (1 / (8 * P)) with hc
  have hc0 : 0 < c := lt_min (by positivity) (by positivity)
  have hc8 : c ≤ 1 / 8 := by
    refine (min_le_right _ _).trans ?_
    exact one_div_le_one_div_of_le (by norm_num) (by linarith)
  refine ⟨c, hc0, by linarith, fun G x δ hδ hd hinj h0 h1 => ?_⟩
  have hx : x ∈ ball x δ := mem_ball_self hδ
  have hd0 : deriv G x ≠ 0 :=
    QuantumZipper.CA.deriv_ne_zero_of_injOn isOpen_ball hd hinj hx
  have hA : 0 < ‖deriv G x‖ := norm_pos_iff.2 hd0
  have hder : δ * ‖deriv G x‖ ≤ 4 := by
    by_contra h
    push Not at h
    have hsub := IGBlueprint.Lib.KoebeScaling.ball_subset_image_quarter_disk hδ hd hinj
    have h2 : (0 : ℂ) ∈ ball (G x) (δ * ‖deriv G x‖ / 4) := by
      rw [mem_ball, dist_zero_left, h1]
      linarith
    obtain ⟨w, hw, he⟩ := hsub h2
    exact h0 w hw he
  have hgrow : ∀ w, ∀ t : ℝ, t < 1 → dist w x ≤ t * δ →
      ‖G w - G x‖ ≤ dist w x * (‖deriv G x‖ * (1 - t) ^ (-p)) := by
    intro w t ht hw
    have hwb : w ∈ ball x δ := by
      refine lt_of_le_of_lt hw ?_
      nlinarith
    refine (QuantumZipper.CA.Koebe.norm_sub_le_growth_global hd hinj hwb).trans ?_
    have h2 : dist w x / δ ≤ t := (div_le_iff₀ hδ).2 hw
    refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)) dist_nonneg
    exact Real.rpow_le_rpow_of_nonpos (by linarith) (by linarith) (by linarith)
  set h : ℂ → ℂ := fun z => (G (x + δ * z) - G x) / (δ * deriv G x) with hh
  have hmap : ∀ z ∈ ball (0 : ℂ) 1, x + δ * z ∈ ball x δ := by
    intro z hz
    rw [mem_ball_zero_iff] at hz
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_of_nonneg hδ.le]
    nlinarith
  have hHD : ∀ z ∈ ball (0 : ℂ) 1,
      HasDerivAt h (deriv G (x + δ * z) / deriv G x) z := by
    intro z hz
    have h2 := (hd.differentiableAt (isOpen_ball.mem_nhds (hmap z hz))).hasDerivAt
    have h3 : HasDerivAt (fun z : ℂ => x + δ * z) δ z := by
      simpa using ((hasDerivAt_id z).const_mul (δ : ℂ)).const_add x
    have h4 := ((h2.comp z h3).sub_const (G x)).div_const (δ * deriv G x)
    have hδ' : (δ : ℂ) ≠ 0 := ofReal_ne_zero.2 hδ.ne'
    refine h4.congr_deriv ?_
    field_simp
  have hhd : DifferentiableOn ℂ h (ball 0 1) := fun z hz =>
    (hHD z hz).differentiableAt.differentiableWithinAt
  have hhb : ∀ v : ℂ, ‖v‖ ≤ 1 / 2 → ‖h v‖ ≤ M := by
    intro v hv
    have h2 : dist (x + δ * v) x = δ * ‖v‖ := by
      rw [dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_of_nonneg hδ.le]
    have h3 := hgrow (x + δ * v) (1 / 2) (by norm_num) (by rw [h2]; nlinarith)
    have h4 : (1 - 1 / 2 : ℝ) ^ (-p) = M := by
      rw [Real.rpow_neg_eq_inv_rpow, hM]
      norm_num
    rw [h2, h4] at h3
    have h5 : ‖h v‖ = ‖G (x + δ * v) - G x‖ / (δ * ‖deriv G x‖) := by
      simp only [hh, norm_div, norm_mul, Complex.norm_of_nonneg hδ.le]
    rw [h5, div_le_iff₀ (mul_pos hδ hA)]
    refine h3.trans ?_
    have : δ * ‖v‖ * (‖deriv G x‖ * M) = (δ * ‖deriv G x‖ * M) * ‖v‖ := by ring
    rw [this, mul_comm M]
    exact mul_le_of_le_one_right (by positivity) (by linarith)
  have hC : ∀ z ∈ ball (0 : ℂ) (1 / 4), ‖deriv h z‖ ≤ 4 * M := by
    intro z hz
    rw [mem_ball_zero_iff] at hz
    have hcl : closedBall z (1 / 4) ⊆ ball (0 : ℂ) 1 := by
      intro v hv
      rw [mem_closedBall, dist_eq_norm] at hv
      rw [mem_ball_zero_iff]
      linarith [norm_le_norm_add_norm_sub' v z]
    have h2 := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (c := z) (R := 1 / 4)
      (C := M) (f := h) (by norm_num) (hhd.diffContOnCl_ball hcl) (fun v hv => by
        rw [mem_sphere, dist_eq_norm] at hv
        exact hhb v (by linarith [norm_le_norm_add_norm_sub' v z]))
    linarith
  have hsmall : ball (0 : ℂ) (1 / 4) ⊆ ball 0 1 := ball_subset_ball (by norm_num)
  set φ : ℂ → ℂ := fun z => deriv h z - 1 with hφ
  have hφd : DifferentiableOn ℂ φ (ball 0 (1 / 4)) :=
    ((hhd.deriv isOpen_ball).mono hsmall).sub_const 1
  have hφ0 : φ 0 = 0 := by
    have h2 := (hHD 0 (mem_ball_self one_pos)).deriv
    rw [mul_zero, add_zero, div_self hd0] at h2
    simp only [hφ, h2, sub_self]
  have hφm : MapsTo φ (ball 0 (1 / 4)) (closedBall (φ 0) (4 * M + 1)) := by
    intro z hz
    rw [hφ0, mem_closedBall_zero_iff]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_one]
    linarith [hC z hz]
  refine ⟨hd0, fun w hw => ?_⟩
  have hw' : dist w x < c * δ := hw
  constructor
  · have h2 := hgrow w (1 / 4) (by norm_num) (by nlinarith)
    have h3 : (1 - 1 / 4 : ℝ) ^ (-p) = P := by
      rw [Real.rpow_neg_eq_inv_rpow, hP]
      norm_num
    rw [h3] at h2
    have hGx : G x ≠ 0 := h0 x hx
    rw [div_sub_one hGx, norm_div, h1, div_one]
    refine h2.trans ?_
    have h4 : dist w x * (‖deriv G x‖ * P) ≤ c * δ * (‖deriv G x‖ * P) :=
      mul_le_mul_of_nonneg_right hw'.le (by positivity)
    have h5 : c * δ * (‖deriv G x‖ * P) = (δ * ‖deriv G x‖) * (c * P) := by ring
    have h6 : c * P ≤ 1 / 8 := by
      have := mul_le_mul_of_nonneg_right (min_le_right (1 / (8 * (4 * M + 1))) (1 / (8 * P)))
        (show 0 ≤ P by positivity)
      rw [← hc] at this
      refine this.trans (le_of_eq ?_)
      field_simp
    have h7 : (δ * ‖deriv G x‖) * (c * P) ≤ 4 * (1 / 8) :=
      mul_le_mul hder h6 (by positivity) (by norm_num)
    linarith
  · set z : ℂ := (w - x) / δ with hz
    have hδ' : (δ : ℂ) ≠ 0 := ofReal_ne_zero.2 hδ.ne'
    have hzn : ‖z‖ < c := by
      rw [hz, norm_div, Complex.norm_of_nonneg hδ.le, div_lt_iff₀ hδ, ← dist_eq_norm]
      exact hw'
    have hzb : z ∈ ball (0 : ℂ) (1 / 4) := by
      rw [mem_ball_zero_iff]; linarith
    have hxz : x + δ * z = w := by rw [hz]; field_simp; ring
    have h2 := Complex.dist_le_div_mul_dist_of_mapsTo_ball hφd hφm hzb
    rw [hφ0, dist_zero_right, dist_zero_right] at h2
    have h3 : φ z = deriv G w / deriv G x - 1 := by
      simp only [hφ, (hHD z (hsmall hzb)).deriv, hxz]
    rw [h3] at h2
    refine h2.trans ?_
    have h4 : (4 * M + 1) * c ≤ 1 / 8 := by
      have := mul_le_mul_of_nonneg_left (min_le_left (1 / (8 * (4 * M + 1))) (1 / (8 * P)))
        (show 0 ≤ 4 * M + 1 by positivity)
      rw [← hc] at this
      refine this.trans (le_of_eq ?_)
      field_simp
    have h5 : (4 * M + 1) / (1 / 4) * ‖z‖ ≤ (4 * M + 1) / (1 / 4) * c :=
      mul_le_mul_of_nonneg_left hzn.le (by positivity)
    have h6 : (4 * M + 1) / (1 / 4) * c = 4 * ((4 * M + 1) * c) := by ring
    linarith

end IGBlueprint.PrintedP5
