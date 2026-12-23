import IGBlueprint.Lib.ExtZhanUI

/-! # A hypergeometric series: smoothness, equation, continuity at one, uniform bounds near zero -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology

namespace IGBlueprint.Lib.ExtZhan

/-- The sum of a power series. -/
def ps (a : ℕ → ℝ) (z : ℝ) : ℝ := ∑' n, a n * z ^ n

/-- Coefficients of the derivative. -/
def da (a : ℕ → ℝ) (n : ℕ) : ℝ := (n + 1) * a (n + 1)

/-- Convergence in the open unit disk. -/
def Conv (a : ℕ → ℝ) : Prop := ∀ r : ℝ, 0 ≤ r → r < 1 → Summable fun n => |a n| * r ^ n

variable {a : ℕ → ℝ} {z : ℝ}

theorem Conv.bound (h : Conv a) {r : ℝ} (h0 : 0 ≤ r) (h1 : r < 1) : ∃ C, ∀ n, |a n| * r ^ n ≤ C :=
  ⟨∑' n, |a n| * r ^ n, fun n => (h r h0 h1).le_tsum n fun j _ => by positivity⟩

theorem Conv.da (h : Conv a) : Conv (da a) := by
  intro r h0 h1
  obtain ⟨s, hs, hs1⟩ := exists_between h1
  have hs0 : 0 < s := h0.trans_lt hs
  obtain ⟨C, hC⟩ := h.bound hs0.le hs1
  have hr : |r / s| < 1 := by
    rw [abs_of_nonneg (by positivity), div_lt_one hs0]; exact hs
  have h2 := (summable_pow_mul_geometric_of_norm_lt_one 1 (R := ℝ) (r := r / s) hr).add
    (summable_geometric_of_norm_lt_one hr)
  refine Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_) (h2.mul_left (C / s))
  have h3 := hC (n + 1)
  have h4 : |ExtZhan.da a n| * r ^ n = (|a (n + 1)| * s ^ (n + 1)) * ((n + 1) * (r / s) ^ n / s) := by
    rw [ExtZhan.da, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ n + 1), div_pow, pow_succ]
    field_simp
  rw [h4]
  calc _ ≤ C * ((n + 1) * (r / s) ^ n / s) := mul_le_mul_of_nonneg_right h3 (by positivity)
    _ = _ := by ring

theorem Conv.summable (h : Conv a) (hz : |z| < 1) : Summable fun n => a n * z ^ n :=
  Summable.of_norm (by simpa [abs_mul, abs_pow] using h |z| (abs_nonneg z) hz)

theorem Conv.hasSum (h : Conv a) (hz : |z| < 1) : HasSum (fun n => a n * z ^ n) (ps a z) :=
  (h.summable hz).hasSum

theorem Conv.hasDerivAt (h : Conv a) (hz : |z| < 1) : HasDerivAt (ps a) (ps (ExtZhan.da a) z) z := by
  obtain ⟨r, hr, hr1⟩ := exists_between hz
  have hr0 : 0 < r := (abs_nonneg z).trans_lt hr
  have hd := h.da r hr0.le hr1
  have hu : Summable fun n : ℕ => |(n : ℝ) * a n| * r ^ (n - 1) := by
    rw [← summable_nat_add_iff 1]
    refine hd.congr fun n => ?_
    simp [ExtZhan.da]
  have h1 := hasDerivAt_tsum_of_isPreconnected (𝕜 := ℝ) (g := fun n z => a n * z ^ n)
    (g' := fun n z => a n * (n * z ^ (n - 1))) (t := Ioo (-r) r) (y₀ := 0) hu isOpen_Ioo
    isPreconnected_Ioo (fun n y _ => (hasDerivAt_pow n y).const_mul (a n)) (fun n y hy => by
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_pow, abs_mul]
      have : |y| ≤ r := (abs_lt.2 hy).le
      calc _ = |(n : ℝ)| * |a n| * |y| ^ (n - 1) := by ring
        _ ≤ _ := by gcongr) ⟨by linarith, hr0⟩
      ((h.summable (z := 0) (by simp))) (abs_lt.1 hr)
  convert! h1 using 1
  rw [ps, ← (Summable.tsum_eq_zero_add (f := fun n => a n * (n * z ^ (n - 1))) ?_).symm]
  · simp only [ExtZhan.da]
    have : a 0 * (((0 : ℕ) : ℝ) * z ^ (0 - 1)) = 0 := by simp
    rw [this, zero_add]
    exact tsum_congr fun n => by rw [Nat.add_sub_cancel]; push_cast; ring
  · rw [← summable_nat_add_iff 1]
    refine (h.da.summable hz).congr fun n => ?_
    simp [ExtZhan.da]; ring

theorem Conv.contDiffOn (h : Conv a) (n : ℕ) : ContDiffOn ℝ n (ps a) (Ioo (-1) 1) := by
  induction n generalizing a with
  | zero => exact contDiffOn_zero.2 fun z hz =>
      (h.hasDerivAt (abs_lt.2 hz)).continuousAt.continuousWithinAt
  | succ n ih =>
    rw [show ((n + 1 : ℕ) : WithTop ℕ∞) = (n : WithTop ℕ∞) + 1 by push_cast; rfl,
      contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioo]
    refine ⟨fun z hz => (h.hasDerivAt (abs_lt.2 hz)).differentiableAt.differentiableWithinAt,
      fun h => absurd h (by simp), (ih h.da).congr fun z hz => (h.hasDerivAt (abs_lt.2 hz)).deriv⟩

/-- Multiplication by the variable. -/
theorem Conv.hasSum_shift (h : Conv a) (hz : |z| < 1) :
    HasSum (fun n : ℕ => (if n = 0 then 0 else a (n - 1)) * z ^ n) (z * ps a z) := by
  rw [← hasSum_nat_add_iff' 1]
  simp only [Finset.range_one, Finset.sum_singleton, ite_true, zero_mul, sub_zero]
  refine ((h.hasSum hz).mul_left z).congr_fun fun n => ?_
  simp; ring

/-- The hypergeometric coefficients. -/
def hy (a b c : ℝ) : ℕ → ℝ
  | 0 => 1
  | n + 1 => hy a b c n * ((n + a) * (n + b) / ((n + 1) * (n + c)))

variable {α β c : ℝ}

theorem hy_succ (hc : 0 < c) (n : ℕ) :
    hy α β c (n + 1) * ((n + 1) * (n + c)) = hy α β c n * ((n + α) * (n + β)) := by
  have : (0 : ℝ) < n + c := by positivity
  rw [hy]; field_simp

theorem hy_le (hc : 1 ≤ c) (n : ℕ) : |hy α β c n| ≤ ((1 + |α|) * (1 + |β|)) ^ n := by
  induction n with
  | zero => simp [hy]
  | succ n ih =>
    rw [hy, abs_mul, pow_succ]
    refine mul_le_mul ih ?_ (abs_nonneg _) (by positivity)
    have hn : (0 : ℝ) ≤ n := n.cast_nonneg
    rw [abs_div, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (n + 1) * (n + c)),
      div_le_iff₀ (by positivity)]
    have h1 : ∀ t : ℝ, |n + t| ≤ (1 + |t|) * (n + 1) := fun t => by
      have := abs_add_le (n : ℝ) t
      rw [abs_of_nonneg hn] at this
      nlinarith [abs_nonneg t]
    calc _ ≤ (1 + |α|) * (n + 1) * ((1 + |β|) * (n + 1)) :=
          mul_le_mul (h1 α) (h1 β) (abs_nonneg _) (by positivity)
      _ = (1 + |α|) * (1 + |β|) * ((n + 1) * (n + 1)) := by ring
      _ ≤ _ := by gcongr

/-- Absolute convergence at one. -/
theorem summable_hy (hc : 1 ≤ c) (hs : α + β + 1 < c) : Summable fun n => |hy α β c n| := by
  have hc0 : 0 < c := by linarith
  set g := c - 1 - α - β with hg
  have hg0 : 0 < g := by linarith
  obtain ⟨N, hN⟩ := exists_nat_gt (max (max |α| |β|) ((1 + |α * β|) / g))
  have hNa : ∀ n : ℕ, N ≤ n → 0 < n + α ∧ 0 < n + β ∧ 1 ≤ g * n - α * β := fun n hn => by
    have h1 : max (max |α| |β|) ((1 + |α * β|) / g) < n := hN.trans_le (Nat.cast_le.2 hn)
    have h2 := (le_max_left _ _).trans_lt h1
    have h3 := (le_max_left _ _).trans_lt h2
    have h4 := (le_max_right _ _).trans_lt h2
    have h5 := (le_max_right _ _).trans_lt h1
    rw [div_lt_iff₀ hg0] at h5
    exact ⟨by linarith [neg_abs_le α], by linarith [neg_abs_le β], by linarith [le_abs_self (α * β)]⟩
  set b : ℕ → ℝ := fun n => n * (n + c - 1) * |hy α β c n| with hb
  have hb0 : ∀ n, 0 ≤ b n := fun n => by
    simp only [hb]
    rcases Nat.eq_zero_or_pos n with h | h
    · simp [h]
    · have : (1 : ℝ) ≤ n := by exact_mod_cast h
      have : 0 ≤ (n : ℝ) + c - 1 := by linarith
      positivity
  have key : ∀ n, N ≤ n → |hy α β c n| ≤ b n - b (n + 1) := fun n hn => by
    obtain ⟨h1, h2, h3⟩ := hNa n hn
    have e := congrArg abs (hy_succ (α := α) (β := β) hc0 n)
    have hp : (0 : ℝ) < (n + 1) * (n + c) := by positivity
    rw [abs_mul, abs_mul (hy α β c n), abs_of_pos hp, abs_of_pos (mul_pos h1 h2)] at e
    have e2 : b (n + 1) = |hy α β c n| * ((n + α) * (n + β)) := by
      rw [← e]; simp only [hb]; push_cast; ring
    rw [e2]; simp only [hb]
    have : (n : ℝ) * (n + c - 1) * |hy α β c n| - |hy α β c n| * ((n + α) * (n + β)) =
        |hy α β c n| * (g * n - α * β) := by rw [hg]; ring
    rw [this]
    exact le_mul_of_one_le_right (abs_nonneg _) h3
  rw [← summable_nat_add_iff N]
  refine summable_of_sum_range_le (c := b N) (fun n => abs_nonneg _) fun n => ?_
  have : ∑ i ∈ Finset.range n, |hy α β c (i + N)| ≤ b N - b (n + N) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ]
      have := key (n + N) (by omega)
      rw [show n + 1 + N = n + N + 1 by omega]; linarith
  linarith [hb0 (n + N)]

theorem conv_hy (hs : Summable fun n => |hy α β c n|) : Conv (hy α β c) := fun r h0 h1 =>
  Summable.of_nonneg_of_le (fun n => by positivity)
    (fun n => mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ h0 h1.le)) hs

theorem contOn_ps (hs : Summable fun n => |a n|) : ContinuousOn (ps a) (Icc 0 1) := by
  refine continuousOn_tsum (fun n => by fun_prop) hs fun n z hz => ?_
  rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_nonneg hz.1]
  exact mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ hz.1 hz.2)

/-- **The hypergeometric equation.** -/
theorem ode_hy (hc : 0 < c) (h : Conv (hy α β c)) (hz : |z| < 1) :
    z * (1 - z) * ps (da (da (hy α β c))) z + (c - (α + β + 1) * z) * ps (da (hy α β c)) z -
      α * β * ps (hy α β c) z = 0 := by
  set u := hy α β c with hu
  have s0 := (h.hasSum hz).mul_left (α * β)
  have s1 := (h.da.hasSum hz).mul_left c
  have s1' := (h.da.hasSum_shift hz).mul_left (α + β + 1)
  have s2 := h.da.da.hasSum_shift hz
  have s2' : HasSum (fun n : ℕ => (n : ℝ) * (n - 1) * u n * z ^ n) (z * (z * ps (da (da u)) z)) := by
    rw [← hasSum_nat_add_iff' 1]
    simp only [Finset.range_one, Finset.sum_singleton, Nat.cast_zero, zero_mul, sub_zero]
    refine (s2.mul_left z).congr_fun fun n => ?_
    rcases n with _ | n
    · simp
    · simp [da]; ring
  have hs := (((s2.sub s2').add s1).sub s1').sub s0
  have h0 := hs.unique ((hasSum_zero (α := ℝ) (β := ℕ)).congr_fun fun n => ?_)
  · rw [← h0]; ring
  have e := hy_succ (α := α) (β := β) hc n
  rw [← hu] at e
  rcases n with _ | n
  · simp [da] at e ⊢; linear_combination (e)
  · simp [da] at e ⊢
    linear_combination (z ^ (n + 1)) * e

/-- Uniform bounds near zero. -/
theorem near_zero (hc : 1 ≤ c) {K : ℝ} (hK : (1 + |α|) * (1 + |β|) ≤ K) (h0 : 0 ≤ z)
    (hz : z * (4 * K) ≤ 1) :
    |ps (hy α β c) z - 1| ≤ 1 / 2 ∧ |ps (da (hy α β c)) z| ≤ 2 * K := by
  have hK1 : 1 ≤ K := le_trans (by nlinarith [abs_nonneg α, abs_nonneg β]) hK
  have hu : ∀ n, |hy α β c n| ≤ K ^ n := fun n =>
    (hy_le hc n).trans (pow_le_pow_left₀ (by positivity) hK n)
  have hr0 : 0 ≤ K * z := by positivity
  have hr1 : K * z ≤ 1 / 4 := by linarith
  have g1 := hasSum_geometric_of_lt_one hr0 (by linarith)
  have t : ∀ n, ‖hy α β c n * z ^ n‖ ≤ (K * z) ^ n := fun n => by
    rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_nonneg h0, mul_pow]
    exact mul_le_mul_of_nonneg_right (hu n) (by positivity)
  constructor
  · have hs : Summable fun n => hy α β c n * z ^ n := Summable.of_norm_bounded g1.summable t
    have h1 := hs.hasSum
    rw [← hasSum_nat_add_iff' 1] at h1
    have h2 := g1
    rw [← hasSum_nat_add_iff' 1] at h2
    have h3 := h1.norm_le_of_bounded h2 fun n => t (n + 1)
    simp only [Finset.range_one, Finset.sum_singleton, pow_zero, mul_one, hy] at h3
    refine h3.trans ?_
    rw [sub_le_iff_le_add, inv_le_comm₀ (by linarith) (by norm_num)]
    linarith
  · have hq0 : 0 ≤ 2 * (K * z) := by positivity
    have g2 := (hasSum_geometric_of_lt_one hq0 (by linarith)).mul_left K
    have t2 : ∀ n, ‖da (hy α β c) n * z ^ n‖ ≤ K * (2 * (K * z)) ^ n := fun n => by
      have hn : ((n : ℝ) + 1) ≤ 2 ^ n := by
        have := Nat.lt_two_pow_self (n := n)
        exact_mod_cast this
      rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_nonneg h0, da, abs_mul,
        abs_of_nonneg (by positivity : (0 : ℝ) ≤ n + 1), mul_pow, mul_pow]
      calc _ ≤ 2 ^ n * K ^ (n + 1) * z ^ n := by gcongr; exact hu _
        _ = _ := by ring
    have hs : Summable fun n => da (hy α β c) n * z ^ n := Summable.of_norm_bounded g2.summable t2
    have h3 := hs.hasSum.norm_le_of_bounded g2 t2
    refine h3.trans ?_
    rw [mul_comm 2 K]
    refine mul_le_mul_of_nonneg_left ?_ (by linarith)
    rw [inv_le_comm₀ (by linarith) (by norm_num)]
    linarith

end IGBlueprint.Lib.ExtZhan
