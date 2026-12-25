import IGBlueprint.Lib.PrintedHeightJumpHalf

/-! The jump of the winding number across a piece of the loop on the real line. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric Complex
open scoped Real ComplexConjugate

namespace IGBlueprint.PrintedHeightJump.Wind
open IGBlueprint

/-- Crossing a piece of the loop which runs westward along the real line. -/
lemma cross {p s : ℝ → ℂ} (h : Loop p s) (hp : ∀ t ∈ Icc (0:ℝ) 1, (p t).im = 0) {q : ℝ}
    (h0 : (p 1).re < q) (h1 : q < (p 0).re) (hs : ∀ t ∈ Icc (0:ℝ) 1, s t ≠ q) :
    ∀ᶠ δ : ℝ in 𝓝[>] 0, wind p s (q - δ * I) = wind p s (q + δ * I) + 2 * π := by
  obtain ⟨t0, ht0, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.2 zero_le_one)
    ((h.right.sub (continuousOn_const (c := (q:ℂ)))).norm)
  set m := ‖s t0 - q‖ with hm
  have hm0 : 0 < m := norm_pos_iff.2 (sub_ne_zero.2 (hs t0 ht0))
  have hmle : ∀ t ∈ Icc (0:ℝ) 1, m ≤ ‖s t - q‖ := fun t ht => hmin ht
  filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ) < m/4 by linarith)] with δ hδ
  set zp : ℂ := q + δ * I with hzp
  set zm : ℂ := q - δ * I with hzm
  have hturnp : ∀ z : ℂ, z.im ≠ 0 → turn p z = (p 1 - z).arg - (p 0 - z).arg := by
    intro z hz
    have him : ∀ t ∈ Icc (0:ℝ) 1, (p t - z).im ≠ 0 := fun t ht => by
      rw [sub_im, hp t ht]; simpa using hz
    refine turn_eq ⟨fun t => (p t - z).arg, ?_, fun t ht => argOf_arg fun e =>
      him t ht (by rw [e]; rfl), rfl⟩
    intro t ht
    exact (continuousAt_arg (Or.inr (him t ht))).comp_continuousWithinAt
      (f := fun t => p t - z) ((h.left t ht).sub continuousWithinAt_const)
  have zpi : zp.im = δ := by simp [hzp]
  have zmi : zm.im = -δ := by simp [hzm]
  have hfar : ∀ t ∈ Icc (0:ℝ) 1, ‖zm - zp‖ < ‖s t - zp‖ := by
    intro t ht
    have e1 : ‖zm - zp‖ = 2 * δ := by
      have : zm - zp = ((-(2 * δ) : ℝ) : ℂ) * I := by rw [hzm, hzp]; push_cast; ring
      rw [this, norm_mul, norm_I, mul_one, norm_real, Real.norm_eq_abs, abs_neg,
        abs_of_pos (by linarith [hδ.1])]
    have e2 : ‖s t - q‖ ≤ ‖s t - zp‖ + δ := by
      have : s t - q = (s t - zp) + δ * I := by rw [hzp]; ring
      rw [this]
      refine (norm_add_le _ _).trans (le_of_eq ?_)
      rw [norm_mul, norm_I, mul_one, norm_real, Real.norm_of_nonneg hδ.1.le]
    have := hmle t ht
    rw [e1]; linarith [hδ.2]
  have hs' := turn_near (z := zp) (w := zm) h.right hfar
  have p1 : p 1 = (((p 1).re : ℝ) : ℂ) := by
    apply Complex.ext <;> simp [hp 1 (by simp)]
  have p0 : p 0 = (((p 0).re : ℝ) : ℂ) := by
    apply Complex.ext <;> simp [hp 0 (by simp)]
  set A : ℂ := p 0 - zm with hA
  set B : ℂ := p 1 - zm with hB
  have cA : p 0 - zp = conj A := by
    rw [hA, hzm, hzp, p0]; apply Complex.ext <;> simp
  have cB : p 1 - zp = conj B := by
    rw [hB, hzm, hzp, p1]; apply Complex.ext <;> simp
  have Ai : A.im = δ := by rw [hA, sub_im, hp 0 (by simp), zmi]; ring
  have Bi : B.im = δ := by rw [hB, sub_im, hp 1 (by simp), zmi]; ring
  have Ar : 0 < A.re := by
    have : A.re = (p 0).re - q := by rw [hA, hzm]; simp
    rw [this]; linarith
  have Br : B.re < 0 := by
    have : B.re = (p 1).re - q := by rw [hB, hzm]; simp
    rw [this]; linarith
  have a1 : 0 < A.arg := lt_of_le_of_ne (arg_nonneg_iff.2 (by rw [Ai]; exact hδ.1.le)) fun e =>
    by have := (arg_eq_zero_iff.1 e.symm).2; linarith [hδ.1]
  have a2 : A.arg < π/2 := by
    have := (abs_lt.1 (abs_arg_lt_pi_div_two_iff.2 (Or.inl Ar))).2; exact this
  have b1 : π/2 < B.arg := by
    have : ¬ |B.arg| ≤ π/2 := fun c => by
      have := abs_arg_le_pi_div_two_iff.1 c; linarith
    have hb0 : 0 ≤ B.arg := arg_nonneg_iff.2 (by rw [Bi]; exact hδ.1.le)
    rw [abs_of_nonneg hb0] at this; exact not_le.1 this
  have b2 : B.arg < π := arg_lt_pi_iff.2 (Or.inr (by rw [Bi]; exact hδ.1.ne'))
  have ratio : ∀ (C : ℂ), C ≠ 0 → ∀ θ ∈ Ioc (-π) π, (∃ n : ℤ, θ = 2 * C.arg + n * (2 * π)) →
      (C / conj C).arg = θ := by
    intro C hC θ hθ ⟨n, hn⟩
    have hcj : C / conj C = Complex.exp ((θ : ℂ) * I) := by
      have e1 := norm_mul_exp_arg_mul_I C
      have e2 : conj C = (‖C‖ : ℂ) * Complex.exp (-((C.arg : ℂ) * I)) := by
        conv_lhs => rw [← e1]
        rw [map_mul, conj_ofReal, ← exp_conj, map_mul, conj_ofReal, conj_I, mul_neg]
      have e3 : Complex.exp ((θ:ℂ) * I)
          = Complex.exp ((C.arg : ℂ) * I) * Complex.exp ((C.arg : ℂ) * I) := by
        rw [← Complex.exp_add, Complex.exp_eq_exp_iff_exists_int]
        exact ⟨n, by rw [hn]; push_cast; ring⟩
      rw [div_eq_iff (by simpa using hC), e2, e3, Complex.exp_neg]
      conv_lhs => rw [← e1]
      field_simp
    rw [hcj, arg_exp_mul_I, toIocMod_eq_self]
    exact ⟨hθ.1, by linarith [hθ.2]⟩
  have A0 : A ≠ 0 := fun e => Ar.ne' (by rw [e]; rfl)
  have B0 : B ≠ 0 := fun e => Br.ne (by rw [e]; rfl)
  have rA : (A / conj A).arg = 2 * A.arg :=
    ratio A A0 _ ⟨by linarith [Real.pi_pos], by linarith⟩ ⟨0, by simp⟩
  have rB : (B / conj B).arg = 2 * B.arg - 2 * π :=
    ratio B B0 _ ⟨by linarith, by linarith [Real.pi_pos]⟩ ⟨-1, by push_cast; ring⟩
  have argc : ∀ C : ℂ, C.arg ≠ π → (conj C).arg = -C.arg := fun C hC => by
    rw [arg_conj, if_neg hC]
  have s1 : s 1 = p 0 := h.close
  have s0 : s 0 = p 1 := h.join.symm
  rw [wind, wind, hs', hturnp zm (by rw [zmi]; linarith [hδ.1]),
    hturnp zp (by rw [zpi]; exact hδ.1.ne'), s1, s0, ← hA, ← hB, cA, cB, rA, rB,
    argc A (by linarith [Real.pi_pos]), argc B b2.ne]
  ring

end IGBlueprint.PrintedHeightJump.Wind
