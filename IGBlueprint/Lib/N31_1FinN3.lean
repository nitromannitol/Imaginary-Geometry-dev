import IGBlueprint.Lib.N31_1FinN3Stm
import IGBlueprint.Lib.N31_1FinN3Dist

/-!
# Node 31.1, piece N3: seats at the banks of a ray

`windowSeats`: one of the two banks has length at least `π`. In it take `m` points with spacing `π / (m + 1)` at height
`1 / (8 m Λ)`. The image of a small disc at each point contains a disc of radius a power of `1 / (m Λ)`
(`ball_dist_sub`), hence a point of the dense family `Y`.
-/

set_option autoImplicit false
noncomputable section

open Set Metric
open scoped Real

namespace IGBlueprint.Lib.N31_1Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N27_1Fin (Bk Lb Rb)
open IGBlueprint.Lib.N24_3Fin (Hull capOf F hull_trace capOf_trace mapOf_trace)
open IGBlueprint.Lib.N29_7Fin (Psi Vis)
open IGBlueprint.Lib.N27_1Q14 (chE)

/-- One bank contains an interval of length `π`. -/
theorem exists_bank_pi (e : PlaneRay) (t : ℝ) : ∃ (d : Side) (a : ℝ), Ioo a (a + π) ⊆ Bk d e t := by
  rcases le_total π (e.X t) with h | h
  · refine ⟨.left, -e.U t - π, fun x hx => ?_⟩
    show x + e.U t ∈ Ioo (-e.X t) 0
    constructor <;> linarith [hx.1, hx.2]
  · refine ⟨.right, -e.U t, fun x hx => ?_⟩
    show x + e.U t ∈ Ioo 0 (2 * π - e.X t)
    constructor <;> linarith [hx.1, hx.2]

/-- The chart is bounded at bounded height. -/
theorem exp_Psi_mem {e : PlaneRay} (he : N29_7Fin.Fine e) {y : ℂ} (hv : Vis e 0 y) (h2 : y.im ≤ 2) :
    Complex.exp (Psi e 0 y) ∈ ball (0 : ℂ) 13 := by
  have hH := hull_trace (he.gen 0) le_rfl
  have hc : capOf (e.trace 0) = 0 := capOf_trace (he.gen 0) le_rfl
  set w := Complex.exp (Complex.I * y) with hw
  have hwn : ‖w‖ = Real.exp (-y.im) := by rw [hw, Complex.norm_exp]; simp
  have hw1 : ‖w‖ ≤ 1 := by rw [hwn]; exact Real.exp_le_one_iff.2 (by linarith [hv.1])
  have hw0 : w ≠ 0 := Complex.exp_ne_zero _
  have h3 : Complex.exp (Psi e 0 y) = F (e.trace 0) w := by
    refine N29_7Fin.exp_Psi he.gen hv ?_
    rw [← mapOf_trace (he.gen 0) le_rfl]
    exact hH.mapOf_eq hw1 hw0
  have h4 := N27_1Q6.F_le hH hw1 hw0
  rw [hc, Real.exp_zero, one_mul, hwn, Real.exp_neg, inv_inv] at h4
  rw [mem_ball_zero_iff, h3]
  have h5 : Real.exp y.im ≤ Real.exp 1 * Real.exp 1 := by
    rw [← Real.exp_add]; exact Real.exp_le_exp.2 (by linarith)
  nlinarith [Real.exp_one_lt_d9, Real.exp_pos 1]

/-- Points of an interval of length `π` with spacing at least `s` stay apart modulo `2 π`. -/
theorem apart_mod {s x x' : ℝ} (hs : 0 < s) (hx : s ≤ |x - x'|) (hx' : |x - x'| ≤ π - s) (n : ℤ) :
    s ≤ |x - x' - 2 * π * n| := by
  have hpi := Real.pi_pos
  rcases eq_or_ne n 0 with rfl | hn
  · simpa using hx
  · have h1 : (1 : ℝ) ≤ |(n : ℝ)| := by exact_mod_cast Int.one_le_abs hn
    have h2 := abs_sub_abs_le_abs_sub (2 * π * n) (x - x')
    rw [abs_sub_comm (2 * π * (n : ℝ)), abs_mul, abs_of_pos (by positivity : 0 < 2 * π)] at h2
    nlinarith

/-- **Piece N3: seats at the banks of a ray at the capacity time zero.** -/
theorem windowSeats : WindowSeats := by
  have hdc := dc_pos
  refine ⟨dN + 1, dc / 2 / 16 ^ (dN + 1), 13, by positivity, by norm_num, fun e he => ?_⟩
  have hH := hull_trace (he.gen 0) le_rfl
  have hc : capOf (e.trace 0) = 0 := capOf_trace (he.gen 0) le_rfl
  refine ⟨fun z hz => ?_, fun y hv h2 => exp_Psi_mem he hv h2, fun m Λ ε hm hΛ hε hle Y hY => ?_⟩
  · have := N27_1Q6.norm_le_of_mem hH hz
    rw [hc, Real.exp_zero] at this
    rw [mem_ball_zero_iff]; linarith
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hpi := Real.pi_gt_three
  obtain ⟨d, a, ha⟩ := exists_bank_pi e 0
  -- the height
  set δ : ℝ := 1 / (8 * (m * Λ)) with hδ
  have hmΛ : 1 ≤ m * Λ := one_le_mul_of_one_le_of_one_le hm1 hΛ
  have hδ0 : 0 < δ := by positivity
  have hδm : Λ * δ = 1 / (8 * m) := by rw [hδ]; field_simp
  have hδ1 : Λ * δ ≤ 1 / 8 := by
    rw [hδm]; exact one_div_le_one_div_of_le (by norm_num) (by linarith)
  have hδΛ : δ ≤ Λ * δ := le_mul_of_one_le_left hδ0.le hΛ
  -- the spacing
  set s : ℝ := π / (m + 1) with hs
  have hs0 : 0 < s := by positivity
  have hsm : s * (m + 1) = π := by rw [hs]; field_simp
  have hsδ : 12 * (Λ * δ) ≤ s := by
    rw [hδm, hs, mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  let t : Fin m → ℝ := fun j => a + s * ((j : ℕ) + 1)
  let p : Fin m → ℂ := fun j => ⟨t j, δ⟩
  have key : ∀ j, ∃ (n : ℕ) (y : ℂ), y ∈ ball (p j) (δ / 2) ∧ Complex.exp (Psi e 0 y) = Y n := fun j => by
    have h1 : Vis e 0 (p j) := N29_7Fin.vis_of_pos he.gen 0 hδ0
    have h2 := exp_Psi_mem he h1 (show δ ≤ 2 by linarith)
    obtain ⟨n, hn⟩ := hY _ (ball_subset_closedBall h2)
    have h3 := ball_dist_sub hH hc (y := p j) hδ0 (show δ ≤ 1 / 2 by linarith)
    have h4 : Y n ∈ ball (chE (e.trace 0) (p j)) (dc * (δ / 2) ^ (dN + 1)) := by
      rw [N27_1Q14.chE_psi he.gen 0 (show 0 < (p j).im from hδ0), mem_ball_iff_norm]
      refine hn.trans_lt ?_
      have h5 : δ / 2 = 1 / (16 * (m * Λ)) := by rw [hδ]; field_simp; norm_num
      have h6 : 0 < (m * Λ) ^ (dN + 1) := by positivity
      rw [h5, div_pow, one_pow, mul_pow, mul_one_div, ← div_div, lt_div_iff₀ h6]
      refine hle.trans_lt ?_
      gcongr
      linarith
    obtain ⟨y, hy, hye⟩ := h3 h4
    refine ⟨n, y, hy, ?_⟩
    have h5 := (Complex.abs_im_le_norm (y - p j)).trans_lt (mem_ball_iff_norm.1 hy)
    rw [Complex.sub_im] at h5
    have h6 : 0 < y.im := by
      have h7 : (p j).im = δ := rfl
      rw [h7] at h5
      linarith [(abs_lt.1 h5).1]
    rw [← N27_1Q14.chE_psi he.gen 0 h6, hye]
  choose n y hy hyY using key
  have him : ∀ j, |(y j).im - δ| < δ / 2 := fun j => by
    have := (Complex.abs_im_le_norm (y j - p j)).trans_lt (mem_ball_iff_norm.1 (hy j))
    rwa [Complex.sub_im] at this
  have hre : ∀ j, |(y j).re - t j| < δ / 2 := fun j => by
    have := (Complex.abs_re_le_norm (y j - p j)).trans_lt (mem_ball_iff_norm.1 (hy j))
    rwa [Complex.sub_re] at this
  have hlo : ∀ j, 0 < (y j).im := fun j => by linarith [(abs_lt.1 (him j)).1]
  have hhi : ∀ j, Λ * (y j).im ≤ 3 / 2 * (Λ * δ) := fun j => by
    have h1 : (y j).im ≤ 3 / 2 * δ := by linarith [(abs_lt.1 (him j)).2]
    calc Λ * (y j).im ≤ Λ * (3 / 2 * δ) := by gcongr
      _ = _ := by ring
  have hj : ∀ j : Fin m, ((j : ℕ) : ℝ) + 1 ≤ m := fun j => by exact_mod_cast j.2
  have hj0 : ∀ j : Fin m, (0 : ℝ) ≤ ((j : ℕ) : ℝ) := fun j => Nat.cast_nonneg _
  refine ⟨d, n, y, ⟨hlo, fun j => (hhi j).trans (by linarith), fun i j hij k => ?_⟩, fun j x hx => ha ?_, hyY⟩
  · have h1 : s ≤ |t i - t j - 2 * π * k| := by
      have e1 : t i - t j = s * (((i : ℕ) : ℝ) - ((j : ℕ) : ℝ)) := by simp only [t]; ring
      have e2 : |t i - t j| = s * |((i : ℕ) : ℝ) - ((j : ℕ) : ℝ)| := by rw [e1, abs_mul, abs_of_pos hs0]
      refine apart_mod hs0 ?_ ?_ k
      · rw [e2]
        refine le_mul_of_one_le_right hs0.le ?_
        have h2 : ((i : ℕ) : ℤ) - ((j : ℕ) : ℤ) ≠ 0 := by
          intro h; exact hij (Fin.ext (by omega))
        exact_mod_cast Int.one_le_abs h2
      · rw [e2]
        have h3 : |((i : ℕ) : ℝ) - ((j : ℕ) : ℝ)| ≤ m - 1 :=
          abs_le.2 ⟨by linarith [hj j, hj0 i], by linarith [hj i, hj0 j]⟩
        have h4 := mul_le_mul_of_nonneg_left h3 hs0.le
        linarith
    have h2 : |t i - t j - 2 * π * k| ≤ |(y i).re - (y j).re - 2 * π * k| + δ := by
      have e1 : t i - t j - 2 * π * k = ((y i).re - (y j).re - 2 * π * k) + (((y j).re - t j) - ((y i).re - t i)) := by
        ring
      rw [e1]
      refine (abs_add_le _ _).trans ?_
      have := abs_sub ((y j).re - t j) ((y i).re - t i)
      linarith [hre i, hre j]
    rw [mul_add]
    linarith [hhi i, hhi j]
  · have h1 := abs_le.1 (hx.trans (hhi j))
    have h2 := abs_lt.1 (hre j)
    have h3 : s ≤ s * (((j : ℕ) : ℝ) + 1) := le_mul_of_one_le_right hs0.le (by linarith [hj0 j])
    have h4 : s * (((j : ℕ) : ℝ) + 1) ≤ s * m := mul_le_mul_of_nonneg_left (hj j) hs0.le
    simp only [t] at h2
    constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

end IGBlueprint.Lib.N31_1Fin
