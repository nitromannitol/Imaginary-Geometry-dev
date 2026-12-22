import IGBlueprint.Lib.N29_8FinAsm

/-!
# Node 29.15: the arithmetic of the spacing

The threshold of a gap (`avoid_iff`), the critical angle (`critical_iff`), and the critical angle as a function of the
parameter: it is increasing, its range is the half line below `n/2`, and it is zero at `8/(n+2)`.
-/

set_option autoImplicit false
noncomputable section
open Set
open scoped Real

namespace IGBlueprint.Lib.N29_15Fin
open IGBlueprint IGBlueprint.Lib

/-- The critical angle. -/
def sv (n : ℕ) (k : ℝ) : ℝ := (n+2 : ℝ)*Real.sqrt k/4 - 2/Real.sqrt k

theorem lam_pos' {k : ℝ} (hk : flowing k) : 0 < lam k := div_pos Real.pi_pos (Real.sqrt_pos.2 hk.1)

/-- **The threshold of a gap.** -/
theorem avoid_iff {k x : ℝ} (hk : flowing k) : avoid k ≤ x / lam k - 2 ↔ k * lam k / 2 ≤ x := by
  have h1 : k / 2 ≤ x / lam k ↔ k / 2 * lam k ≤ x := le_div_iff₀ (lam_pos' hk)
  unfold avoid
  constructor
  · intro h
    have := h1.1 (by linarith)
    linarith
  · intro h
    have := h1.2 (by linarith)
    linarith

/-- The weight of the ray. -/
theorem rho_eq {p : Seed} (hk : flowing p.q) : p.ρ = p.r / lam p.q - 2 := by
  have h := (lam_pos' hk).ne'
  unfold Seed.r
  field_simp
  ring

theorem lam_eq (k : ℝ) : lam k = π / Real.sqrt k := rfl

theorem chi_eq (k : ℝ) : chi k = 2 / Real.sqrt k - Real.sqrt k / 2 := rfl

/-- **The critical angle.** -/
theorem critical_iff {n : ℕ} (hn : 1 ≤ n) {k α β : ℝ} (hk : flowing k) :
    (Seed.flow k α β).r / n = k * lam k / 2 ↔ α = sv n k := by
  have h0 := Real.sqrt_pos.2 hk.1
  have h1 := Real.sq_sqrt hk.1.le
  have h2 := Real.pi_pos
  have h3 : (0 : ℝ) < n := by exact_mod_cast hn
  rw [N28_3.flow_r k α β hk.1]
  have h4 : k * lam k / 2 = π * Real.sqrt k / 2 := by
    rw [lam_eq]
    nth_rw 1 [← h1]
    field_simp
  have h5 : fullTurn * (chi k + α) / n - π * Real.sqrt k / 2 = 2 * π / n * (α - sv n k) := by
    rw [chi_eq]
    unfold fullTurn sv
    field_simp
    ring
  rw [h4, ← sub_eq_zero, h5, mul_eq_zero, or_iff_right (by positivity), sub_eq_zero]

theorem sv_mono (n : ℕ) {k l : ℝ} (hk : 0 < k) (hkl : k < l) : sv n k < sv n l := by
  have h0 := Real.sqrt_pos.2 hk
  have h1 := Real.sqrt_lt_sqrt hk.le hkl
  have h2 : 2 / Real.sqrt l < 2 / Real.sqrt k := div_lt_div_of_pos_left two_pos h0 h1
  have h3 : ((n : ℝ) + 2) * Real.sqrt k < (n + 2) * Real.sqrt l := mul_lt_mul_of_pos_left h1 (by positivity)
  unfold sv
  linarith

theorem sv_four (n : ℕ) : sv n 4 = n / 2 := by
  unfold sv
  rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq two_pos.le]
  ring

/-- **The range of the critical angle.** -/
theorem sv_range (n : ℕ) (α : ℝ) : (∃ k, flowing k ∧ α = sv n k) ↔ α < (n : ℝ) / 2 := by
  constructor
  · rintro ⟨k, hk, rfl⟩
    rw [← sv_four]; exact sv_mono n hk.1 hk.2
  · intro hα
    have hn : (0 : ℝ) < n + 2 := by positivity
    set R := Real.sqrt (α ^ 2 + 2 * (n + 2)) with hR
    have h1 : R ^ 2 = α ^ 2 + 2 * (n + 2) := Real.sq_sqrt (by positivity)
    have h2 : 0 ≤ R := Real.sqrt_nonneg _
    have h3 : 0 < α + R := by
      by_contra h
      have : R ≤ -α := by linarith
      nlinarith
    set s := 2 * (α + R) / (n + 2) with hs
    have hs0 : 0 < s := by positivity
    have hs2 : s < 2 := by
      rw [hs, div_lt_iff₀ hn]
      have h4 : R < n + 2 - α := by
        refine lt_of_pow_lt_pow_left₀ 2 (by linarith) ?_
        rw [h1]
        nlinarith
      linarith
    refine ⟨s ^ 2, ⟨by positivity, by nlinarith⟩, ?_⟩
    unfold sv
    rw [Real.sqrt_sq hs0.le]
    have h5 : (n + 2) * s = 2 * (α + R) := by rw [hs]; field_simp
    have h6 : (n + 2 : ℝ) * s ^ 2 = 4 * α * s + 8 := by
      have h7 : (n + 2 : ℝ) * ((n + 2) * s ^ 2) = (n + 2) * (4 * α * s + 8) := by
        calc (n + 2 : ℝ) * ((n + 2) * s ^ 2) = ((n + 2) * s) ^ 2 := by ring
          _ = 4 * α ^ 2 + 8 * α * R + 4 * R ^ 2 := by rw [h5]; ring
          _ = 4 * α * ((n + 2) * s) + 8 * (n + 2) := by rw [h5, h1]; ring
          _ = _ := by ring
      exact mul_left_cancel₀ hn.ne' h7
    field_simp
    linarith

theorem sv_zero (n : ℕ) : sv n (8 / ((n : ℝ) + 2)) = 0 := by
  have hn : (0 : ℝ) < n + 2 := by positivity
  have h0 : (0 : ℝ) < 8 / (n + 2) := by positivity
  have h1 := Real.sqrt_pos.2 h0
  have h2 := Real.sq_sqrt h0.le
  unfold sv
  have h3 : ((n : ℝ) + 2) * Real.sqrt (8 / (n + 2)) ^ 2 = 8 := by rw [h2]; field_simp
  rw [sub_eq_zero, div_eq_div_iff (by norm_num) h1.ne']
  linarith

end IGBlueprint.Lib.N29_15Fin
