import IGBlueprint.Lib.N34_5FinDriB

/-!
# Node 34.5, `DriveStep`: a transition map which omits points near `W` only maps no point far from `W` close to `W`

`loc`: this is uniform in the transition map, for small times.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N34_5Fin

open IGBlueprint

variable {φ Q : ℂ → ℂ} {h δ : ℝ} {W : ℂ}

theorem Tr.re_small (T : Tr φ h) (hh : 0 < h) (hq : ∀ z ∈ D, φ z = z * Complex.exp (-(h * Q z)))
    (hO : ∀ y ∈ D, y ∉ φ '' D → ‖y - W‖ < δ) {e : ℝ} (he : 0 < e) :
    ∃ r < 1, ∀ z ∈ D, δ ≤ ‖φ z - W‖ → r < ‖z‖ → (Q z).re < e := by
  obtain ⟨r, hr, -, h1⟩ := T.proper hO (e := 1 - Real.exp (-(h * e))) (by
    have : Real.exp (-(h * e)) < 1 := (Real.exp_lt_exp.2 (by nlinarith : -(h * e) < 0)).trans_eq Real.exp_zero
    linarith)
  refine ⟨r, hr, fun z hz h2 h3 => ?_⟩
  have h4 := h1 z hz h2 h3
  rw [sub_sub_cancel, hq z hz, norm_mul, Complex.norm_exp] at h4
  have h5 : (-((h : ℂ) * Q z)).re = -(h * (Q z).re) := by rw [Complex.neg_re, Complex.re_ofReal_mul]
  rw [h5] at h4
  have h6 : Real.exp (-(h * e)) < Real.exp (-(h * (Q z).re)) :=
    h4.trans_le (mul_le_of_le_one_left (Real.exp_pos _).le (mem_D.1 hz).le)
  have h7 := Real.exp_lt_exp.1 h6
  nlinarith

/-- A transition map is close to the identity far from the points with values close to `W`. -/
theorem Tr.near (T : Tr φ h) (hh : 0 < h) (hO : ∀ y ∈ D, y ∉ φ '' D → ‖y - W‖ < δ) {z : ℂ} (hz : z ∈ D) {ρ : ℝ} (hρ : 0 < ρ)
    (hf : ∀ ξ ∈ D, ‖ξ - z‖ < 2 * ρ → δ ≤ ‖φ ξ - W‖) (h1 : h * (2 / ρ) ≤ 1) : ‖φ z - z‖ ≤ 2 * (h * (2 / ρ)) := by
  obtain ⟨Q, q1, q2, q3, q4⟩ := T.exists_q hh
  have h2 := herglotz_bound q1 q2 q3 (p := z) hρ (fun e he => by
    obtain ⟨r, hr, h3⟩ := T.re_small hh q4 hO he
    exact ⟨r, hr, fun ξ hξ h4 h5 => h3 ξ hξ (hf ξ hξ h4) h5⟩) hz (by rwa [sub_self, norm_zero])
  have h7 : ‖-((h : ℂ) * Q z)‖ ≤ h * (2 / ρ) := by
    rw [norm_neg, norm_mul, Complex.norm_real, Real.norm_of_nonneg hh.le]
    exact mul_le_mul_of_nonneg_left h2 hh.le
  rw [q4 z hz, show z * Complex.exp (-(h * Q z)) - z = z * (Complex.exp (-(h * Q z)) - 1) by ring, norm_mul]
  have h8 := Complex.norm_exp_sub_one_le (h7.trans h1)
  have h9 := mem_D.1 hz
  nlinarith [norm_nonneg z, norm_nonneg (Complex.exp (-(h * Q z)) - 1)]

/-- The intermediate value theorem on a preconnected set. -/
theorem ivt {S : Set ℂ} (hS : IsPreconnected S) {g : ℂ → ℝ} (hg : ContinuousOn g S) {a b : ℂ} (ha : a ∈ S) (hb : b ∈ S) {t : ℝ}
    (h₁ : g a ≤ t) (h₂ : t ≤ g b) : ∃ x ∈ S, g x = t := by
  obtain ⟨x, hx, h⟩ := hS.intermediate_value ha hb hg ⟨h₁, h₂⟩
  exact ⟨x, hx, h⟩

theorem radial_pt {ω : ℂ} (hω : ‖ω‖ = 1) {r : ℝ} (h0 : 0 < r) (h1 : r < 1) :
    ((1 - r : ℝ) : ℂ) * ω ∈ D ∧ ‖((1 - r : ℝ) : ℂ) * ω - ω‖ = r := by
  constructor
  · rw [mem_D, norm_mul, hω, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
    linarith
  · rw [show ((1 - r : ℝ) : ℂ) * ω - ω = -((r : ℂ) * ω) by push_cast; ring, norm_neg, norm_mul, hω, Complex.norm_real,
      Real.norm_of_nonneg h0.le, mul_one]

theorem loc (DM : DiamStep) {η : ℝ} (hη : 0 < η) : ∃ ε > 0, ∃ h₀ > 0, ∀ (φ : ℂ → ℂ) (h : ℝ) (W : ℂ), Tr φ h → 0 < h → h ≤ h₀ →
    ‖W‖ = 1 → (∀ y ∈ D, y ∉ φ '' D → ‖y - W‖ < ε) → ∀ z ∈ D, η ≤ ‖z - W‖ → ε ≤ ‖φ z - W‖ := by
  obtain ⟨κ, hκ⟩ : ∃ κ, κ = min η 1 / 100 := ⟨_, rfl⟩
  have κ0 : 0 < κ := by rw [hκ]; exact div_pos (lt_min hη one_pos) (by norm_num)
  have κ1 : 100 * κ ≤ 1 := by rw [hκ]; linarith [min_le_right η 1]
  have κ2 : 100 * κ ≤ η := by rw [hκ]; linarith [min_le_left η 1]
  obtain ⟨ρ, hρ, hD⟩ := DM 1 1 κ one_pos κ0
  obtain ⟨ε, hε⟩ : ∃ ε, ε = min (ρ / 4) κ := ⟨_, rfl⟩
  have ε0 : 0 < ε := by rw [hε]; exact lt_min (by positivity) κ0
  have ε1 : ε ≤ κ := by rw [hε]; exact min_le_right _ _
  have ε2 : 2 * ε < ρ := by
    have : ε ≤ ρ / 4 := by rw [hε]; exact min_le_left _ _
    linarith
  refine ⟨ε, ε0, κ ^ 2 / 4, by positivity, fun φ h W T hh hh0 hW hO z hz hzW => ?_⟩
  have im : ∀ y ∈ D, ε ≤ ‖y - W‖ → y ∈ φ '' D := fun y hy h1 => by
    by_contra h2; exact absurd (hO y hy h2) (not_lt.2 h1)
  have hcφ := T.diff.continuousOn
  -- the point `ω`
  obtain ⟨p1, p2⟩ := radial_pt hW (r := 2 * ε) (by positivity) (by linarith)
  obtain ⟨z₀, hz₀, e₀⟩ := im _ p1 (by rw [p2]; linarith)
  rw [← e₀] at p2
  have n0 : 1 - 2 * ε ≤ ‖z₀‖ := by
    refine le_trans (le_of_eq ?_) (T.norm_le hz₀)
    rw [e₀, norm_mul, hW, Complex.norm_real, Real.norm_of_nonneg (by linarith), mul_one]
  have n1 : 0 < ‖z₀‖ := by linarith
  have n1C : (‖z₀‖ : ℂ) ≠ 0 := by exact_mod_cast n1.ne'
  obtain ⟨ω, hω⟩ : ∃ ω, ω = z₀ / ‖z₀‖ := ⟨_, rfl⟩
  have ω1 : ‖ω‖ = 1 := by rw [hω, norm_div, Complex.norm_real, norm_norm, div_self n1.ne']
  have n2 : ‖z₀ - ω‖ ≤ 2 * κ := by
    have h1 : z₀ - ω = ((‖z₀‖ - 1 : ℝ) : ℂ) * ω := by rw [hω]; push_cast; field_simp
    rw [h1, norm_mul, ω1, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_le]
    have := mem_D.1 hz₀
    constructor <;> linarith
  -- the points with values on the circle of radius `2ε`
  have hK : {x | x ∈ D ∧ ‖φ x - W‖ = 2 * ε} ⊆ ball ω (4 * κ) := by
    rintro x ⟨hx, h1⟩
    have h2 := T.close hh.le hD κ0.le hW (by positivity) ε2 (fun y hy h => im y hy (by rw [h]; linarith)) hx hz₀ h1 p2
    rw [mem_ball, dist_eq_norm]
    have := norm_sub_le_norm_sub_add_norm_sub x z₀ ω
    linarith
  have A : ∀ x ∈ D, 8 * κ ≤ ‖x - ω‖ → 2 * ε < ‖φ x - W‖ := fun x hx h1 => by
    have h2 := far_mem ω1 hK hx (by rw [mem_ball, dist_eq_norm]; linarith)
    by_contra h3
    have h4 := connectedComponentIn_subset (D \ {x | x ∈ D ∧ ‖φ x - W‖ = 2 * ε}) 0
    obtain ⟨y, hy, h5⟩ := ivt isPreconnected_connectedComponentIn (g := fun x => ‖φ x - W‖) (t := 2 * ε)
      ((hcφ.mono fun y hy => (h4 hy).1).sub continuousOn_const).norm h2
      (mem_connectedComponentIn ⟨zero_mem_D, fun h => by
        have := h.2
        rw [T.zero, zero_sub, norm_neg, hW] at this
        linarith⟩) (not_lt.1 h3) (by show 2 * ε ≤ ‖φ 0 - W‖; rw [T.zero, zero_sub, norm_neg, hW]; linarith)
    exact (h4 hy).2 ⟨(h4 hy).1, h5⟩
  have N : ∀ x ∈ D, 12 * κ ≤ ‖x - ω‖ → ‖φ x - x‖ ≤ κ := fun x hx h1 => by
    have h3 : h * (2 / (2 * κ)) ≤ κ / 4 := by
      rw [show (2 : ℝ) / (2 * κ) = 1 / κ by field_simp, mul_one_div, div_le_iff₀ κ0]
      linarith [hh0, show κ ^ 2 / 4 = κ / 4 * κ by ring]
    have h2 := T.near hh hO hx (ρ := 2 * κ) (by positivity) (fun ξ hξ h4 => by
      have h5 := A ξ hξ (by
        have := norm_sub_le_norm_sub_add_norm_sub x ξ ω
        rw [norm_sub_rev x ξ] at this
        linarith)
      linarith) (by linarith)
    linarith
  -- the point `ω` is close to `W`
  have B : ‖ω - W‖ ≤ 40 * κ := by
    by_contra hcon
    push Not at hcon
    obtain ⟨a1, a2⟩ := radial_pt ω1 (r := 20 * κ) (by positivity) (by linarith)
    obtain ⟨b1, b2⟩ := radial_pt ω1 (r := 13 * κ) (by positivity) (by linarith)
    generalize ((1 - 20 * κ : ℝ) : ℂ) * ω = z₂ at a1 a2
    generalize ((1 - 13 * κ : ℝ) : ℂ) * ω = z₁ at b1 b2
    have a3 := N z₂ a1 (by linarith)
    have b3 := N z₁ b1 (by linarith)
    have a4 := norm_sub_le_norm_sub_add_norm_sub (φ z₂) z₂ ω
    have a5 := norm_sub_le_norm_sub_add_norm_sub z₂ (φ z₂) ω
    rw [norm_sub_rev z₂ (φ z₂)] at a5
    have b4 := norm_sub_le_norm_sub_add_norm_sub (φ z₁) z₁ ω
    have key : ∀ x ∈ D ∩ ball ω (16 * κ), ‖φ x - ω‖ ≠ ‖φ z₂ - ω‖ := by
      rintro x ⟨hx, hxω⟩ h1
      rw [mem_ball, dist_eq_norm] at hxω
      obtain ⟨K, -, k2, k3, k4, k5⟩ := arc_join ω1 (by linarith) (T.maps a1) (T.maps hx) rfl h1
      obtain ⟨K', l1, l2, -, l4, l5⟩ := T.back (K := K) fun y hy => im y (k5 y hy).1 (by
        have h2 := norm_sub_le_norm_sub_add_norm_sub ω y W
        rw [norm_sub_rev ω y, (k5 y hy).2] at h2
        linarith)
      obtain ⟨x', hx', h2⟩ := ivt (l4 k2) (g := fun x => ‖x - ω‖) (t := 16 * κ) (by fun_prop) (l5 x hx k4) (l5 z₂ a1 k3) hxω.le
        (by show _ ≤ ‖z₂ - ω‖; linarith)
      have h2 : ‖x' - ω‖ = 16 * κ := h2
      have h3 := N x' (l1 hx') (by linarith)
      have h4 := (k5 _ (l2 ▸ mem_image_of_mem φ hx')).2
      have h5 := norm_sub_le_norm_sub_add_norm_sub (φ x') x' ω
      linarith
    have h6 : ‖φ z₀ - ω‖ < ‖φ z₂ - ω‖ := by
      by_contra h7
      obtain ⟨x, hx, h8⟩ := ivt (((convex_ball (0 : ℂ) 1).inter (convex_ball ω (16 * κ))).isPreconnected) (g := fun x => ‖φ x - ω‖)
        (t := ‖φ z₂ - ω‖) ((hcφ.mono inter_subset_left).sub continuousOn_const).norm
        (a := z₁) (b := z₀) ⟨b1, by rw [mem_ball, dist_eq_norm]; linarith⟩ ⟨hz₀, by rw [mem_ball, dist_eq_norm]; linarith⟩
        (by show ‖φ z₁ - ω‖ ≤ _; linarith) (not_lt.1 h7)
      exact key x hx h8
    have h9 := norm_sub_le_norm_sub_add_norm_sub ω (φ z₀) W
    rw [norm_sub_rev ω (φ z₀)] at h9
    linarith
  have h1 := norm_sub_le_norm_sub_add_norm_sub z ω W
  linarith [A z hz (by linarith)]

end IGBlueprint.Lib.N34_5Fin
