import IGBlueprint.Lib.N9_2

/-!
# Node 9.2: assembly from the tail bound

IG.tex 3640-3642. If, uniformly in the word and in `x > 0`, the probability of approaching `x`
within `x/(4u)` is at most `C' u^{-κ/32}` for every `u > 2`, then `n9_2` holds with `a = κ/32` and
`C = C' 4^a`. The exponent does not depend on `B`.

The printed proof scales to `x = 1`. The quantities `Y, Z, A, N` of the argument are scale
invariant, so the tail bound can be proved at every `x > 0` directly; no scaling of stage laws is
needed (`stageLaw` is a choice, and no uniqueness is available to transport it by a dilation).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set

namespace IGBlueprint.Lib.N9_2Tail

open IGBlueprint IGBlueprint.Lib.N9_2

/-- **`CapPower` from the tail bound** (`h = 1/(4u)`, and `h < 1/8` means `u > 2`). -/
theorem capPower_of_tail {k B r m a C' : ℝ} (ha : 0 < a) (hC' : 0 < C')
    (htail : ∀ w : Word, w.ready → (∀ z, 0 ≤ z → w.cum .left z ≤ B) → ∀ x : ℝ, 0 < x →
      (∀ z ∈ Ico 0 (2 * x), r ≤ w.cum .right z) → (∀ z, 2 * x ≤ z → m ≤ w.cum .right z) →
      ∀ u : ℝ, 2 < u → (chordal k w).real (approaches x (1 / (4 * u))) ≤ C' * u ^ (-a)) :
    CapPower k B r m a (C' * 4 ^ a) := by
  intro w hw hL x hx hr hm h hh
  have hh0 : 0 < h := hh.1
  have hu : 2 < 1 / (4 * h) := by
    rw [lt_div_iff₀ (by positivity)]
    linarith [hh.2]
  have h1 := htail w hw hL x hx hr hm (1 / (4 * h)) hu
  have e1 : 1 / (4 * (1 / (4 * h))) = h := by field_simp
  have e2 : (1 / (4 * h)) ^ (-a) = 4 ^ a * h ^ a := by
    rw [one_div, Real.inv_rpow (by positivity), Real.rpow_neg (by positivity), inv_inv,
      Real.mul_rpow (by norm_num) hh0.le]
  rw [e1, e2] at h1
  exact h1.trans (le_of_eq (by ring))

/-- **Node 9.2 from the tail bound**, with `a = κ/32`. -/
theorem capPower_of_tails {k : ℝ} (hk : ordinary k)
    (htail : ∀ B : ℝ, 0 ≤ B → ∃ C' : ℝ, 0 < C' ∧ ∀ w : Word, w.ready →
      (∀ z, 0 ≤ z → w.cum .left z ≤ B) → ∀ x : ℝ, 0 < x →
      (∀ z ∈ Ico 0 (2 * x), avoid k ≤ w.cum .right z) →
      (∀ z, 2 * x ≤ z → avoid k ≤ w.cum .right z) →
      ∀ u : ℝ, 2 < u → (chordal k w).real (approaches x (1 / (4 * u))) ≤ C' * u ^ (-(k / 32))) :
    ∃ a : ℝ, 0 < a ∧ ∀ B : ℝ, 0 ≤ B → ∃ C : ℝ, 0 < C ∧
      CapPower k B (avoid k) (avoid k) a C := by
  have ha : 0 < k / 32 := by have := hk.1; positivity
  refine ⟨k / 32, ha, fun B hB => ?_⟩
  obtain ⟨C', hC', h⟩ := htail B hB
  exact ⟨C' * 4 ^ (k / 32), by positivity, capPower_of_tail ha hC' h⟩

end IGBlueprint.Lib.N9_2Tail
