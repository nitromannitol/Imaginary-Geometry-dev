import IGBlueprint.Lib.N68_4FinBox

/-!
# Node 68.4: two collars give winding zero

`q` is a path in the closed disc from `-1` to `1`. `qx` prolongs it on both sides, from `-2` and to `2`, so its ends are visited once. `collar`: if `q b` and `q c`
are joined with points of the circle by disjoint paths, the first one off the path after `c` and the second one off the path before `b`, and the ends are in the right
order on the circle, then the past of `b` does not wind around the future of `c`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N68_4Fin

/-- The point of the circle with the angle `θ`. -/
def ea (θ : ℝ) : ℂ := Complex.exp (θ * Complex.I)

theorem ea_norm (θ : ℝ) : ‖ea θ‖ = 1 := Complex.norm_exp_ofReal_mul_I θ
theorem ea_cont : Continuous ea := by unfold ea; fun_prop
theorem ea_pi : ea π = -1 := Complex.exp_pi_mul_I
theorem ea_zero : ea 0 = 1 := by simp [ea]
theorem ea_two : ea (2 * π) = 1 := by
  unfold ea; push_cast; exact Complex.exp_two_pi_mul_I

theorem ea_inj {x y : ℝ} (hx : x ∈ Ioo 0 (2 * π)) (hy : y ∈ Icc 0 (2 * π)) (h : ea x = ea y) : x = y := by
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 h
  have h1 : (x : ℂ) = y + n * (2 * π) := by
    have := Complex.I_ne_zero
    apply mul_right_cancel₀ this
    linear_combination hn
  have h2 : x = y + n * (2 * π) := by exact_mod_cast h1
  have hp := Real.pi_pos
  have h3 : n = 0 := by
    have a1 : (n : ℝ) < 1 := by nlinarith [hx.2, hy.1]
    have a2 : (-1 : ℝ) < n := by nlinarith [hx.1, hy.2]
    have a3 : n < 1 := by exact_mod_cast a1
    have a4 : -1 < n := by exact_mod_cast a2
    omega
  rw [h2, h3]; simp

/-- Points on rays with positive radius. -/
theorem ray_eq {r s x y : ℝ} (hr : 0 < r) (hs : 0 < s) (h : (r : ℂ) * ea x = s * ea y) : r = s ∧ ea x = ea y := by
  have h1 := congrArg norm h
  rw [norm_mul, norm_mul, ea_norm, ea_norm, mul_one, mul_one, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg hr.le, Real.norm_of_nonneg hs.le] at h1
  subst h1
  exact ⟨rfl, mul_left_cancel₀ (Complex.ofReal_ne_zero.2 hr.ne') h⟩

/-- The path with its two outer pieces. -/
def qx (q : ℝ → ℂ) (t : ℝ) : ℂ := if t ≤ 0 then ((1 - t : ℝ) : ℂ) * q 0 else if t ≤ 1 then q t else (t : ℂ) * q 1

/-- A path in the closed disc from `-1` to `1`. -/
structure Pth (q : ℝ → ℂ) : Prop where
  cont : ContinuousOn q (Icc 0 1)
  disc : ∀ t ∈ Icc (0 : ℝ) 1, ‖q t‖ ≤ 1
  zero : q 0 = -1
  one : q 1 = 1

variable {q : ℝ → ℂ}

theorem qx_mid {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : qx q t = q t := by
  unfold qx
  rcases ht.1.eq_or_lt with rfl | h
  · simp
  · rw [ite_eq_right (not_le.2 h), ite_eq_left ht.2]

theorem Pth.low (h : Pth q) {t : ℝ} (ht : t ≤ 0) : qx q t = ((1 - t : ℝ) : ℂ) * ea π := by
  unfold qx; rw [ite_eq_left ht, h.zero, ea_pi]

theorem Pth.high (h : Pth q) {t : ℝ} (ht : 1 ≤ t) : qx q t = (t : ℂ) * ea 0 := by
  rcases ht.eq_or_lt with rfl | h1
  · rw [qx_mid ⟨zero_le_one, le_rfl⟩, h.one, ea_zero]; simp
  · unfold qx; rw [ite_eq_right (not_le.2 (zero_lt_one.trans h1)), ite_eq_right (not_le.2 h1), h.one, ea_zero]

theorem Pth.qx_cont (h : Pth q) : Continuous (qx q) := by
  have h1 : Continuous fun t => q (cl 0 1 t) := comp_cl zero_le_one h.cont
  have h2 : qx q = fun t => if t ≤ 0 then ((1 - t : ℝ) : ℂ) * q 0 else if t ≤ 1 then q (cl 0 1 t) else (t : ℂ) * q 1 := by
    funext t
    unfold qx
    split_ifs with a b
    · rfl
    · rw [cl_of ⟨(not_le.1 a).le, b⟩]
    · rfl
  rw [h2]
  refine Continuous.if_le (by fun_prop) (Continuous.if_le h1 (by fun_prop) continuous_id continuous_const fun t ht => ?_) continuous_id continuous_const fun t ht => ?_
  · rw [ht, cl_of ⟨zero_le_one, le_rfl⟩]; simp
  · rw [ht, ite_eq_left zero_le_one, cl_of ⟨le_rfl, zero_le_one⟩]; simp

theorem Pth.norm_low (h : Pth q) {t : ℝ} (ht : t < 0) : 1 < ‖qx q t‖ := by
  rw [h.low ht.le, norm_mul, ea_norm, mul_one, Complex.norm_real, Real.norm_of_nonneg (by linarith)]; linarith

theorem Pth.norm_high (h : Pth q) {t : ℝ} (ht : 1 < t) : 1 < ‖qx q t‖ := by
  rw [h.high ht.le, norm_mul, ea_norm, mul_one, Complex.norm_real, Real.norm_of_nonneg (by linarith)]; exact ht

theorem ray_norm {r x : ℝ} (hr : 0 ≤ r) : ‖(r : ℂ) * ea x‖ = r := by
  rw [norm_mul, ea_norm, mul_one, Complex.norm_real, Real.norm_of_nonneg hr]

/-- The two end angles `θ₂, 0 ≡ 2π` do not separate `θ₁, π`. -/
def Unl (θ₁ θ₂ : ℝ) : Prop := (θ₁ < θ₂ ∧ π < θ₂) ∨ (θ₂ < θ₁ ∧ θ₂ < π)

/-- **Two collars.** -/
theorem collar (h : Pth q) {b c : ℝ} (hb : b ∈ Icc (0 : ℝ) 1) (hc : c ∈ Icc (0 : ℝ) 1) {κ₁ κ₂ : ℝ → ℂ} {θ₁ θ₂ : ℝ}
    (k1 : ContinuousOn κ₁ (Icc 0 1)) (k2 : ContinuousOn κ₂ (Icc 0 1)) (d1 : ∀ t ∈ Icc (0 : ℝ) 1, ‖κ₁ t‖ ≤ 1) (d2 : ∀ t ∈ Icc (0 : ℝ) 1, ‖κ₂ t‖ ≤ 1)
    (s1 : κ₁ 0 = q b) (s2 : κ₂ 0 = q c) (e1 : κ₁ 1 = ea θ₁) (e2 : κ₂ 1 = ea θ₂) (hθ₁ : θ₁ ∈ Ioo 0 (2 * π)) (hθ₂ : θ₂ ∈ Ioo 0 (2 * π)) (hu : Unl θ₁ θ₂)
    (a1 : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc c 1, κ₁ s ≠ q t) (a2 : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc 0 b, κ₂ s ≠ q t)
    (a3 : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, κ₁ s ≠ κ₂ t) : box (qx q) (-1) b (qx q) c 2 = 0 := by
  have hp := Real.pi_pos
  have o1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  -- the angle at the outer end
  obtain ⟨β, hβ, hβI, hsep⟩ : ∃ β : ℝ, ea β = 1 ∧ β ∈ Icc 0 (2 * π) ∧ ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, θ₁ + s * (π - θ₁) ≠ β + t * (θ₂ - β) := by
    rcases hu with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · refine ⟨2 * π, ea_two, ⟨by positivity, le_rfl⟩, fun s hs t ht e => ?_⟩
      have l1 : θ₁ + s * (π - θ₁) < θ₂ := by
        have : θ₁ + s * (π - θ₁) = (1 - s) * θ₁ + s * π := by ring
        rw [this]; rcases hs.2.eq_or_lt with rfl | h'
        · simpa using h2
        · nlinarith [hs.1]
      have l2 : θ₂ ≤ 2 * π + t * (θ₂ - 2 * π) := by nlinarith [hθ₂.2, ht.2]
      linarith
    · refine ⟨0, ea_zero, ⟨le_rfl, by positivity⟩, fun s hs t ht e => ?_⟩
      have l1 : θ₂ < θ₁ + s * (π - θ₁) := by
        have : θ₁ + s * (π - θ₁) = (1 - s) * θ₁ + s * π := by ring
        rw [this]; rcases hs.2.eq_or_lt with rfl | h'
        · simpa using h2
        · nlinarith [hs.1]
      have l2 : 0 + t * (θ₂ - 0) ≤ θ₂ := by nlinarith [hθ₂.1, ht.2]
      linarith
  have hπ : π ∈ Ioo 0 (2 * π) := ⟨hp, by linarith⟩
  have i1 : ∀ s ∈ Icc (0 : ℝ) 1, θ₁ + s * (π - θ₁) ∈ Ioo 0 (2 * π) := fun s hs => by
    have e : θ₁ + s * (π - θ₁) = (1 - s) * θ₁ + s * π := by ring
    rw [e]
    constructor
    · rcases hs.1.eq_or_lt with rfl | h'
      · simpa using hθ₁.1
      · nlinarith [hs.2, hθ₁.1]
    · rcases hs.1.eq_or_lt with rfl | h'
      · simpa using hθ₁.2
      · nlinarith [hs.2, hθ₁.2]
  have i2 : ∀ t ∈ Icc (0 : ℝ) 1, β + t * (θ₂ - β) ∈ Icc 0 (2 * π) := fun t ht => by
    have e : β + t * (θ₂ - β) = (1 - t) * β + t * θ₂ := by ring
    rw [e]
    constructor <;> nlinarith [ht.1, ht.2, hβI.1, hβI.2, hθ₂.1, hθ₂.2]
  set γ₁ : ℝ → ℂ := fun s => ((1 + s : ℝ) : ℂ) * ea (θ₁ + s * (π - θ₁)) with hγ₁
  set γ₂ : ℝ → ℂ := fun t => ((2 - t : ℝ) : ℂ) * ea (β + t * (θ₂ - β)) with hγ₂
  have c1 : Continuous γ₁ := by have := ea_cont; fun_prop
  have c2 : Continuous γ₂ := by have := ea_cont; fun_prop
  have n1 : ∀ s ∈ Icc (0 : ℝ) 1, ‖γ₁ s‖ = 1 + s := fun s hs => ray_norm (by linarith [hs.1])
  have n2 : ∀ t ∈ Icc (0 : ℝ) 1, ‖γ₂ t‖ = 2 - t := fun t ht => ray_norm (by linarith [ht.2])
  have g0 : γ₁ 0 = ea θ₁ := by simp [hγ₁]
  have g1 : γ₂ 1 = ea θ₂ := by simp only [hγ₂]; norm_num
  have hb0 : (-1 : ℝ) ≤ b := by linarith [hb.1]
  have hc2 : c ≤ 2 := by linarith [hc.2]
  have hx := h.qx_cont
  have qd : ∀ t ∈ Icc (0 : ℝ) 1, ‖qx q t‖ ≤ 1 := fun t ht => by rw [qx_mid ht]; exact h.disc t ht
  have rv : ContinuousOn (fun t => κ₂ (1 - t)) (Icc 0 1) := k2.comp (by fun_prop) fun t ht => ⟨by linarith [ht.2], by linarith [ht.1]⟩
  have rm : ∀ t ∈ Icc (0 : ℝ) 1, 1 - t ∈ Icc (0 : ℝ) 1 := fun t ht => ⟨by linarith [ht.2], by linarith [ht.1]⟩
  have z01 : (0 : ℝ) ≤ 1 := zero_le_one
  -- the pairs
  have b1 : box (qx q) (-1) b γ₂ 0 1 = 0 := box_disj hb0 z01 hx.continuousOn c2.continuousOn fun s hs t ht e => by
    rcases lt_or_ge s 0 with h0 | h0
    · rw [h.low h0.le] at e
      obtain ⟨-, e'⟩ := ray_eq (by linarith) (by linarith [ht.2]) e
      have := ea_inj hπ (i2 t ht) e'
      exact hsep 1 o1 t ht (by rw [← this]; ring)
    · have hs' : s ∈ Icc (0 : ℝ) 1 := ⟨h0, hs.2.trans hb.2⟩
      have := qd s hs'
      rw [e, n2 t ht] at this
      have ht1 : t = 1 := le_antisymm ht.2 (by linarith)
      rw [ht1, g1, ← e2, qx_mid hs'] at e
      exact a2 1 o1 s ⟨h0, hs.2⟩ e.symm
  have b2 : box (qx q) (-1) b (fun t => κ₂ (1 - t)) 0 1 = 0 := box_disj hb0 z01 hx.continuousOn rv fun s hs t ht e => by
    rcases lt_or_ge s 0 with h0 | h0
    · exact absurd (d2 _ (rm t ht)) (not_le.2 (e ▸ h.norm_low h0))
    · rw [qx_mid ⟨h0, hs.2.trans hb.2⟩] at e
      exact a2 _ (rm t ht) s ⟨h0, hs.2⟩ e.symm
  have b3 : box κ₁ 0 1 (qx q) c 2 = 0 := box_disj z01 hc2 k1 hx.continuousOn fun s hs t ht e => by
    rcases lt_or_ge 1 t with h0 | h0
    · exact absurd (d1 s hs) (not_le.2 (e ▸ h.norm_high h0))
    · rw [qx_mid ⟨hc.1.trans ht.1, h0⟩] at e
      exact a1 s hs t ⟨ht.1, h0⟩ e
  have b4 : box κ₁ 0 1 γ₂ 0 1 = 0 := box_disj z01 z01 k1 c2.continuousOn fun s hs t ht e => by
    have := d1 s hs
    rw [e, n2 t ht] at this
    have ht1 : t = 1 := le_antisymm ht.2 (by linarith)
    rw [ht1, g1, ← e2] at e
    exact a3 s hs 1 o1 e
  have b5 : box κ₁ 0 1 (fun t => κ₂ (1 - t)) 0 1 = 0 := box_disj z01 z01 k1 rv fun s hs t ht => a3 s hs _ (rm t ht)
  have b6 : box γ₁ 0 1 (qx q) c 2 = 0 := box_disj z01 hc2 c1.continuousOn hx.continuousOn fun s hs t ht e => by
    rcases lt_or_ge 1 t with h0 | h0
    · rw [h.high h0.le] at e
      obtain ⟨-, e'⟩ := ray_eq (by linarith [hs.1]) (by linarith) e
      have := ea_inj (i1 s hs) ⟨le_rfl, by positivity⟩ e'
      exact absurd this (i1 s hs).1.ne'
    · have ht' : t ∈ Icc (0 : ℝ) 1 := ⟨hc.1.trans ht.1, h0⟩
      have := qd t ht'
      rw [← e, n1 s hs] at this
      have hs0 : s = 0 := le_antisymm (by linarith) hs.1
      rw [hs0, g0, ← e1, qx_mid ht'] at e
      exact a1 1 o1 t ⟨ht.1, h0⟩ e
  have b7 : box γ₁ 0 1 γ₂ 0 1 = 0 := box_disj z01 z01 c1.continuousOn c2.continuousOn fun s hs t ht e => by
    obtain ⟨-, e'⟩ := ray_eq (by linarith [hs.1]) (by linarith [ht.2]) e
    exact hsep s hs t ht (ea_inj (i1 s hs) (i2 t ht) e')
  have b8 : box γ₁ 0 1 (fun t => κ₂ (1 - t)) 0 1 = 0 := box_disj z01 z01 c1.continuousOn rv fun s hs t ht e => by
    have := d2 _ (rm t ht)
    change γ₁ s = κ₂ (1 - t) at e
    rw [← e, n1 s hs] at this
    have hs0 : s = 0 := le_antisymm (by linarith) hs.1
    rw [hs0, g0, ← e1] at e
    exact a3 1 o1 _ (rm t ht) e
  have key := box_chain (P₁ := qx q) (P₂ := κ₁) (P₃ := γ₁) (Q₁ := qx q) (Q₂ := γ₂) (Q₃ := fun t => κ₂ (1 - t))
    (a₁ := -1) (b₁ := b) (a₂ := 0) (b₂ := 1) (a₃ := 0) (b₃ := 1) (c₁ := c) (d₁ := 2) (c₂ := 0) (d₂ := 1) (c₃ := 0) (d₃ := 1)
    (by rw [qx_mid hb, s1]) (by rw [e1, g0]) (by rw [h.low (by norm_num)]; simp only [hγ₁]; norm_num) (by rw [h.high (by norm_num), ea_zero]; simp [hγ₂, hβ])
    (by rw [g1]; simp [e2]) (by rw [qx_mid hc]; simp [s2])
  rw [b1, b2, b3, b4, b5, b6, b7, b8] at key
  simpa using key

end IGBlueprint.Lib.N68_4Fin
