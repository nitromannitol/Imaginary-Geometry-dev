import IGBlueprint.Lib.N31_1FinCoreStm

/-!
# Node 31.1: the choice of the number of windows and of their distance

`coreNumbers : CoreNumbers`. With `t = log (1 / ε)` and `T = 1 + t`, take `m = ⌈(A / p') T⌉ + 1` and `Λ = b T`,
`b = 1 + |Λ₁| + (A + 1) / c`. If `ε (m Λ) ^ κ ≤ c₀` fails then `ε` is bounded below, and `1 ≤ K ε ^ A`.
-/

set_option autoImplicit false
noncomputable section

open Real

namespace IGBlueprint.Lib.N31_1Fin

/-- A power of `T = 1 + t` is at most a constant times `exp (t / 2)`. -/
theorem c1_pow_le (n : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    (1 + t) ^ n ≤ 2 ^ n * (n.factorial : ℝ) * exp (1 / 2) * exp (t / 2) := by
  have h := Real.pow_div_factorial_le_exp ((1 + t) / 2) (by positivity) n
  have hf : (0 : ℝ) < n.factorial := by exact_mod_cast n.factorial_pos
  rw [div_le_iff₀ hf, div_pow, div_le_iff₀ (by positivity)] at h
  have he : exp ((1 + t) / 2) = exp (1 / 2) * exp (t / 2) := by rw [← exp_add]; ring_nf
  rw [he] at h
  calc (1 + t) ^ n ≤ _ := h
    _ = _ := by ring

/-- The failure of independence and the failure of every window, for the chosen numbers. -/
theorem c1_sum_le {p' c C a b t : ℝ} {A m : ℕ} (hp : 0 < p') (hp1 : p' ≤ 1) (hc : 0 < c) (hC : 0 < C)
    (ht : 0 ≤ t) (ha : a * p' = A) (hb1 : 1 ≤ b) (hb : (A + 1 : ℝ) ≤ c * b)
    (hm : a * (1 + t) ≤ m) (hm' : (m : ℝ) ≤ (a + 2) * (1 + t)) :
    C * m * exp (-c * (b * (1 + t)) ^ 2) + (1 - p') ^ m ≤ (C * (a + 2) + 1) * exp (-t) ^ A := by
  have hA : (0 : ℝ) ≤ A := A.cast_nonneg
  have ha0 : 0 ≤ a := by
    by_contra h
    nlinarith [mul_pos (neg_pos.2 (not_le.1 h)) hp]
  have hpow : exp (-t) ^ A = exp (-(A * t)) := by rw [← exp_nat_mul]; ring_nf
  have h1 : exp (-c * (b * (1 + t)) ^ 2) ≤ exp (-(A * t)) * exp (-t) := by
    rw [← exp_add]
    refine exp_le_exp.2 ?_
    have hbt : b * (1 + t) ≤ (b * (1 + t)) ^ 2 := by
      have : 1 ≤ b * (1 + t) := by nlinarith
      nlinarith
    have h2 : c * (b * (1 + t)) ≤ c * (b * (1 + t)) ^ 2 := mul_le_mul_of_nonneg_left hbt hc.le
    have h3 : (A + 1 : ℝ) * (1 + t) ≤ c * b * (1 + t) := mul_le_mul_of_nonneg_right hb (by linarith)
    nlinarith
  have hT : (1 + t) * exp (-t) ≤ 1 := by
    have := add_one_le_exp t
    calc (1 + t) * exp (-t) ≤ exp t * exp (-t) := mul_le_mul_of_nonneg_right (by linarith) (exp_pos _).le
      _ = 1 := by rw [← exp_add]; simp
  have h4 : C * m * exp (-c * (b * (1 + t)) ^ 2) ≤ C * (a + 2) * exp (-(A * t)) := by
    calc C * m * exp (-c * (b * (1 + t)) ^ 2)
        ≤ C * ((a + 2) * (1 + t)) * (exp (-(A * t)) * exp (-t)) := by gcongr
      _ = C * (a + 2) * exp (-(A * t)) * ((1 + t) * exp (-t)) := by ring
      _ ≤ C * (a + 2) * exp (-(A * t)) * 1 := by gcongr
      _ = _ := mul_one _
  have h5 : (1 - p') ^ m ≤ exp (-(A * t)) := by
    calc (1 - p') ^ m ≤ exp (-p') ^ m :=
          pow_le_pow_left₀ (by linarith) (by linarith [add_one_le_exp (-p')]) m
      _ = exp (m * -p') := by rw [← exp_nat_mul]
      _ ≤ _ := by
          refine exp_le_exp.2 ?_
          have h6 := mul_le_mul_of_nonneg_right hm hp.le
          have h7 : a * (1 + t) * p' = A * (1 + t) := by rw [← ha]; ring
          nlinarith
  rw [hpow]
  linarith

/-- **The choice of the windows.** -/
theorem coreNumbers : CoreNumbers := by
  intro κ c₀ p' c C Λ₁ hc₀ hp hp1 hc hC A
  have hA : (0 : ℝ) ≤ A := A.cast_nonneg
  obtain ⟨a, ha⟩ : ∃ a : ℝ, a = A / p' := ⟨_, rfl⟩
  obtain ⟨b, hbd⟩ : ∃ b : ℝ, b = 1 + |Λ₁| + (A + 1) / c := ⟨_, rfl⟩
  have ha0 : 0 ≤ a := by rw [ha]; positivity
  have hap : a * p' = A := by rw [ha]; field_simp
  have hq : 0 < (A + 1 : ℝ) / c := by positivity
  have hb1 : 1 ≤ b := by rw [hbd]; linarith [abs_nonneg Λ₁]
  have hbΛ : Λ₁ ≤ b := by rw [hbd]; linarith [le_abs_self Λ₁]
  have hbc : (A + 1 : ℝ) ≤ c * b := by
    have h : c * ((A + 1) / c) = (A + 1 : ℝ) := by field_simp
    have h' : c * ((A + 1) / c) ≤ c * b :=
      mul_le_mul_of_nonneg_left (by rw [hbd]; linarith [abs_nonneg Λ₁]) hc.le
    linarith
  obtain ⟨M, hM⟩ : ∃ M : ℝ, M = ((a + 2) * b) ^ κ *
      (2 ^ (2 * κ) * ((2 * κ).factorial : ℝ) * exp (1 / 2)) := ⟨_, rfl⟩
  have hf : (0 : ℝ) < (2 * κ).factorial := by exact_mod_cast (2 * κ).factorial_pos
  have hM0 : 0 < M := by rw [hM]; positivity
  refine ⟨C * (a + 2) + 1 + ((M / c₀) ^ 2) ^ A, by positivity, fun ε hε hε1 => ?_⟩
  obtain ⟨t, htd⟩ : ∃ t : ℝ, t = -log ε := ⟨_, rfl⟩
  have ht : 0 ≤ t := by rw [htd]; linarith [log_nonpos hε.le hε1]
  have hεt : ε = exp (-t) := by rw [htd, neg_neg, exp_log hε]
  have hhalf : exp (-t) = exp (-(t / 2)) ^ 2 := by rw [← exp_nat_mul]; congr 1; push_cast; ring
  by_cases hbig : M * exp (-(t / 2)) ≤ c₀
  · right
    have hceil := Nat.le_ceil (a * (1 + t))
    have hceil' := Nat.ceil_lt_add_one (show 0 ≤ a * (1 + t) by positivity)
    have hm : a * (1 + t) ≤ ((⌈a * (1 + t)⌉₊ + 1 : ℕ) : ℝ) := by push_cast; linarith
    have hm' : ((⌈a * (1 + t)⌉₊ + 1 : ℕ) : ℝ) ≤ (a + 2) * (1 + t) := by push_cast; nlinarith
    refine ⟨⌈a * (1 + t)⌉₊ + 1, b * (1 + t), by omega, by nlinarith, ?_, ?_⟩
    · refine le_trans ?_ hbig
      have h1 : ((⌈a * (1 + t)⌉₊ + 1 : ℕ) : ℝ) * (b * (1 + t)) ≤ (a + 2) * b * (1 + t) ^ 2 := by
        calc _ ≤ (a + 2) * (1 + t) * (b * (1 + t)) := mul_le_mul_of_nonneg_right hm' (by positivity)
          _ = _ := by ring
      have h2 := pow_le_pow_left₀ (by positivity) h1 κ
      rw [mul_pow ((a + 2) * b), ← pow_mul] at h2
      have h3 := h2.trans (mul_le_mul_of_nonneg_left (c1_pow_le (2 * κ) ht)
        (show 0 ≤ ((a + 2) * b) ^ κ by positivity))
      have h4 : exp (-t) * exp (t / 2) = exp (-(t / 2)) := by rw [← exp_add]; ring_nf
      calc ε * (((⌈a * (1 + t)⌉₊ + 1 : ℕ) : ℝ) * (b * (1 + t))) ^ κ
          ≤ exp (-t) * (((a + 2) * b) ^ κ *
              (2 ^ (2 * κ) * ((2 * κ).factorial : ℝ) * exp (1 / 2) * exp (t / 2))) := by
            rw [hεt]; exact mul_le_mul_of_nonneg_left h3 (exp_pos _).le
        _ = M * (exp (-t) * exp (t / 2)) := by rw [hM]; ring
        _ = _ := by rw [h4]
    · refine (c1_sum_le hp hp1 hc hC ht hap hb1 hbc hm hm').trans ?_
      rw [← hεt]
      have : (0 : ℝ) ≤ ((M / c₀) ^ 2) ^ A := by positivity
      exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  · left
    have h1 : 1 ≤ M / c₀ * exp (-(t / 2)) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hc₀]; linarith [not_le.1 hbig]
    have h2 : 1 ≤ ((M / c₀) ^ 2) ^ A * ε ^ A := by
      rw [← mul_pow, hεt, hhalf, ← mul_pow]
      exact one_le_pow₀ (one_le_pow₀ h1)
    have h3 : 0 ≤ (C * (a + 2) + 1) * ε ^ A := by positivity
    linarith [add_mul (C * (a + 2) + 1) (((M / c₀) ^ 2) ^ A) (ε ^ A)]

end IGBlueprint.Lib.N31_1Fin
