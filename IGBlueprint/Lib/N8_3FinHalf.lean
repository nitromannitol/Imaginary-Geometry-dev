import IGBlueprint.Lib.N5_4Transfer
import IGBlueprint.Lib.N5_4FinPt
import IGBlueprint.Lib.N6_1Ball
import InteractingSLE.Spec.Restart.FCDetAnnounce
import InteractingSLE.Spec.Sec5.Prop59NodeTreeFlow

/-!
# Node 8.3: points of small image lie near small real boundary values

`half_disc` is a maximum principle on a half disc: a map of the closed half plane that does not
decrease imaginary parts and is at least `R` on the real segment of half length `M` around `Re u`
has modulus at least `min (M / 2) R` at `u`.
-/

set_option autoImplicit false
noncomputable section

open Set Metric Filter Topology Complex
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N8_3Fin

open QuantumZipper (H Hbar)

theorem isOpen_H : IsOpen H := isOpen_lt continuous_const Complex.continuous_im

theorem half_disc {F : ℂ → ℂ} (hd : DifferentiableOn ℂ F H) (hc : ContinuousOn F Hbar)
    (him : ∀ z ∈ Hbar, z.im ≤ (F z).im) {M R : ℝ} (hM : 0 < M) (hR : 0 < R) {u : ℂ}
    (hu : u ∈ Hbar) (hr : ∀ x : ℝ, |x - u.re| ≤ M → R ≤ ‖F x‖) : min (M / 2) R ≤ ‖F u‖ := by
  have hu0 : 0 ≤ u.im := hu
  have hFu : u.im ≤ ‖F u‖ := (him u hu).trans ((le_abs_self _).trans (Complex.abs_im_le_norm _))
  rcases hu0.eq_or_lt with h0 | h0
  · have : u = (u.re : ℂ) := Complex.ext (by simp) (by simp [← h0])
    have h1 := hr u.re (by simpa using hM.le)
    rw [← this] at h1
    exact (min_le_right _ _).trans h1
  by_cases hbig : M ≤ u.im
  · exact (min_le_left _ _).trans (by linarith)
  replace hbig := not_le.1 hbig
  set x₀ : ℂ := (u.re : ℂ) with hx₀
  set D : Set ℂ := ball x₀ M ∩ H with hD
  have hDo : IsOpen D := isOpen_ball.inter isOpen_H
  have hcl : ∀ z ∈ closure D, ‖z - x₀‖ ≤ M ∧ 0 ≤ z.im := by
    intro z hz
    constructor
    · have := closure_minimal (inter_subset_left.trans ball_subset_closedBall) isClosed_closedBall hz
      rwa [mem_closedBall, dist_eq_norm] at this
    · have hs : D ⊆ {z : ℂ | 0 ≤ z.im} := fun z hz => le_of_lt (show (0 : ℝ) < z.im from hz.2)
      exact closure_minimal hs (isClosed_le continuous_const Complex.continuous_im) hz
  have hreal : ∀ z ∈ closure D, z.im = 0 → R ≤ ‖F z‖ ∧ z = (z.re : ℂ) := by
    intro z hz h
    have he : z = (z.re : ℂ) := Complex.ext (by simp) (by simp [h])
    refine ⟨?_, he⟩
    rw [he]
    refine hr _ ?_
    have := (Complex.abs_re_le_norm (z - x₀)).trans (hcl z hz).1
    simpa [hx₀] using this
  have hne : ∀ z ∈ closure D, F z ≠ 0 := by
    intro z hz h
    rcases (hcl z hz).2.eq_or_lt with h' | h'
    · have := (hreal z hz h'.symm).1
      rw [h, norm_zero] at this
      linarith
    · have := him z (hcl z hz).2
      rw [h, Complex.zero_im] at this
      linarith
  have hDH : D ⊆ H := inter_subset_right
  have hclH : closure D ⊆ Hbar := fun z hz => (hcl z hz).2
  set G : ℂ → ℂ := fun z => ((z - x₀) ^ 2 - (M : ℂ) ^ 2) / F z with hG
  have hGd : DiffContOnCl ℂ G D := by
    refine ⟨?_, ?_⟩
    · refine DifferentiableOn.div ?_ (hd.mono hDH) fun z hz => hne z (subset_closure hz)
      fun_prop
    · refine ContinuousOn.div ?_ (hc.mono hclH) hne
      fun_prop
  have hb : ∀ z ∈ frontier D, ‖G z‖ ≤ max (2 * M) (M ^ 2 / R) := by
    intro z hz
    rw [hDo.frontier_eq] at hz
    obtain ⟨hzc, hzD⟩ := hz
    have hFz : 0 < ‖F z‖ := norm_pos_iff.2 (hne z hzc)
    rw [hG]
    simp only [norm_div]
    rw [div_le_iff₀ hFz]
    rcases (hcl z hzc).2.eq_or_lt with h' | h'
    · obtain ⟨h1, h2⟩ := hreal z hzc h'.symm
      have h3 : ‖(z - x₀) ^ 2 - (M : ℂ) ^ 2‖ ≤ M ^ 2 := by
        have h4 := (hcl z hzc).1
        rw [h2, hx₀, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at h4
        rw [h2, hx₀, ← Complex.ofReal_sub, ← Complex.ofReal_pow, ← Complex.ofReal_pow,
          ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_le]
        have h5 := abs_le.1 h4
        constructor <;> nlinarith [sq_nonneg (z.re - u.re)]
      calc ‖(z - x₀) ^ 2 - (M : ℂ) ^ 2‖ ≤ M ^ 2 := h3
        _ = M ^ 2 / R * R := by field_simp
        _ ≤ M ^ 2 / R * ‖F z‖ := by gcongr
        _ ≤ max (2 * M) (M ^ 2 / R) * ‖F z‖ := by gcongr; exact le_max_right _ _
    · have h1 : ‖z - x₀‖ = M := by
        refine le_antisymm (hcl z hzc).1 (not_lt.1 fun h => hzD ⟨?_, h'⟩)
        rwa [mem_ball, dist_eq_norm]
      set w := z - x₀ with hw
      have hwi : w.im = z.im := by simp [hw, hx₀]
      have h2 : w ^ 2 - (M : ℂ) ^ 2 = w * (2 * (w.im : ℂ) * I) := by
        have h3 : (M : ℂ) ^ 2 = w * (starRingEnd ℂ) w := by
          rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, h1]
          push_cast
          ring
        rw [h3, sq, ← mul_sub]
        congr 1
        rw [Complex.sub_conj]
        push_cast
        ring
      rw [h2, norm_mul, norm_mul, norm_mul, h1, Complex.norm_I, Complex.norm_real, hwi,
        Real.norm_eq_abs, abs_of_pos h']
      have h4 : z.im ≤ ‖F z‖ :=
        (him z h'.le).trans ((le_abs_self _).trans (Complex.abs_im_le_norm _))
      calc M * (‖(2 : ℂ)‖ * z.im * 1) = 2 * M * z.im := by simp; ring
        _ ≤ 2 * M * ‖F z‖ := by gcongr
        _ ≤ max (2 * M) (M ^ 2 / R) * ‖F z‖ := by gcongr; exact le_max_left _ _
  have huD : u ∈ D := by
    refine ⟨?_, h0⟩
    have h1 : u - x₀ = (u.im : ℂ) * I := Complex.ext (by simp [hx₀]) (by simp [hx₀])
    rw [mem_ball, dist_eq_norm, h1, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos h0]
    exact hbig
  have hkey := Complex.norm_le_of_forall_mem_frontier_norm_le
    (isBounded_ball.subset inter_subset_left) hGd hb (subset_closure huD)
  have hFpos : 0 < ‖F u‖ := norm_pos_iff.2 (hne u (subset_closure huD))
  have hnum : M ^ 2 ≤ ‖(u - x₀) ^ 2 - (M : ℂ) ^ 2‖ := by
    have h1 : (u - x₀) ^ 2 - (M : ℂ) ^ 2 = ((-(u.im ^ 2 + M ^ 2) : ℝ) : ℂ) := by
      have h1 : u - x₀ = (u.im : ℂ) * I := Complex.ext (by simp [hx₀]) (by simp [hx₀])
      rw [h1, mul_pow, Complex.I_sq]
      push_cast
      ring
    rw [h1, Complex.norm_real, Real.norm_eq_abs, abs_neg, abs_of_nonneg (by positivity)]
    nlinarith [sq_nonneg u.im]
  have h5 : M ^ 2 ≤ max (2 * M) (M ^ 2 / R) * ‖F u‖ := by
    refine hnum.trans ?_
    rw [hG] at hkey
    simp only [norm_div] at hkey
    rwa [div_le_iff₀ hFpos] at hkey
  rcases le_total (2 * M) (M ^ 2 / R) with h | h
  · rw [max_eq_right h] at h5
    refine (min_le_right _ _).trans ?_
    have hM2 : 0 < M ^ 2 := by positivity
    rw [div_mul_eq_mul_div, le_div_iff₀ hR] at h5
    exact le_of_mul_le_mul_left h5 hM2
  · rw [max_eq_left h] at h5
    refine (min_le_left _ _).trans ?_
    nlinarith

end IGBlueprint.Lib.N8_3Fin
