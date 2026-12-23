import IGBlueprint.Lib.N14_1FinOvlEnd

/-!
# Node 14.1, the overlap: the two angle functions

`prof`: for two left curves with the standard ends there are an angle function `h`, whose graph separates both curves from the right wall, and
an angle function `p < h` which is `θ` at the levels of the two windows.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped Real

namespace IGBlueprint.Lib.N14_1FinOvl
open IGBlueprint IGBlueprint.Lib.N14_1FinTst

/-- The ramp from `0` to `1`. -/
def rmp (x : ℝ) : ℝ := max 0 (min 1 x)

theorem rmp_cont : Continuous rmp := continuous_const.max (continuous_const.min continuous_id)
theorem rmp_nonneg (x : ℝ) : 0 ≤ rmp x := le_max_left _ _
theorem rmp_le (x : ℝ) : rmp x ≤ 1 := max_le zero_le_one (min_le_left _ _)
theorem rmp_zero {x : ℝ} (h : x ≤ 0) : rmp x = 0 := max_eq_left ((min_le_right _ _).trans h)
theorem rmp_one {x : ℝ} (h : 1 ≤ x) : rmp x = 1 := by unfold rmp; rw [min_eq_left h]; exact max_eq_right zero_le_one
theorem rmp_lt {x : ℝ} (h : x < 1) : rmp x < 1 := max_lt zero_lt_one ((min_le_right _ _).trans_lt h)

/-- The separating function. -/
def hf (α θ a c M : ℝ) (t : ℝ) : ℝ :=
  α + (3 * θ / 2 - α) * rmp ((|t| - (c - 3 * a)) / (a / 2)) + (π / 2 - 3 * θ / 2) * rmp (|t| - M)

/-- The path in the tube. -/
def pf (α θ a c : ℝ) (t : ℝ) : ℝ := α / 2 + (θ - α / 2) * rmp ((|t| - (c - 5 * a / 2)) / (a / 4))

variable {α θ a M : ℝ} {n : ℕ} {z : Curve}

/-- One curve and the separating function. -/
theorem pro_of (ha : 0 < a) (hθ : 0 < θ) (hθ' : θ < π / 8) (hα : 0 < α) (hαθ : α ≤ 3 * θ / 2) (hM : 0 < M)
    (hMn : n + 5 * a ≤ M) (hz : Filled a θ n z)
    (h1 : ∀ ζ : ℂ, 0 ≤ ζ.im → ζ.im ≤ π → M ≤ |ζ.re| → (logPoint ζ ∈ z.trace ↔ ζ.im = π / 2))
    (h2 : ∀ ζ : ℂ, 0 ≤ ζ.im → ζ.im ≤ α → |ζ.re| ≤ M → logPoint ζ ∉ z.trace) :
    Pro (hf α θ a n M) (M + 1) z := by
  have hπ := Real.pi_pos
  have c1 : 0 ≤ 3 * θ / 2 - α := by linarith
  have c2 : 0 < π / 2 - 3 * θ / 2 := by linarith
  have ang : Ang (hf α θ a n M) := by
    refine ⟨?_, fun t => ?_, fun t => ?_⟩
    · unfold hf
      exact (continuous_const.add (continuous_const.mul (rmp_cont.comp (by fun_prop)))).add
        (continuous_const.mul (rmp_cont.comp (by fun_prop)))
    · have := mul_nonneg c1 (rmp_nonneg ((|t| - (n - 3 * a)) / (a / 2)))
      have := mul_nonneg c2.le (rmp_nonneg (|t| - M))
      unfold hf; linarith
    · have := mul_le_mul_of_nonneg_left (rmp_le ((|t| - (n - 3 * a)) / (a / 2))) c1
      have := mul_le_mul_of_nonneg_left (rmp_le (|t| - M)) c2.le
      unfold hf; linarith
  have far : ∀ t : ℝ, M ≤ |t| → hf α θ a n M t = 3 * θ / 2 + (π / 2 - 3 * θ / 2) * rmp (|t| - M) := fun t ht => by
    unfold hf
    rw [rmp_one (x := (|t| - (n - 3 * a)) / (a / 2)) ((one_le_div (by linarith)).2 (by linarith))]; ring
  have top : ∀ t : ℝ, M + 1 ≤ |t| → hf α θ a n M t = π / 2 := fun t ht => by
    rw [far t (by linarith), rmp_one (by linarith)]; ring
  refine ⟨ang, by linarith, top, fun ζ h0 h3 h4 h5 => ?_, fun t ht => ?_⟩
  · have h6 := ang.lt ζ.re
    rcases le_or_gt M |ζ.re| with h7 | h7
    · have h8 := (h1 ζ h0 (h3.trans h6.le) h7).1 h5
      by_cases h9 : |ζ.re| < M + 1
      · rw [far _ h7] at h3
        have := mul_lt_mul_of_pos_left (rmp_lt (show |ζ.re| - M < 1 by linarith)) c2
        linarith
      · have h10 := h4.resolve_left h9
        rw [top _ (not_lt.1 h9)] at h10
        exact h10.ne h8
    · have e : hf α θ a n M ζ.re = α + (3 * θ / 2 - α) * rmp ((|ζ.re| - (n - 3 * a)) / (a / 2)) := by
        unfold hf; rw [rmp_zero (x := |ζ.re| - M) (by linarith), mul_zero, add_zero]
      rw [e] at h3
      rcases le_or_gt ((n : ℝ) - 3 * a) |ζ.re| with h8 | h8
      · have := mul_le_mul_of_nonneg_left (rmp_le ((|ζ.re| - (n - 3 * a)) / (a / 2))) c1
        exact hz.clear ζ h0 (by linarith) h8 h5
      · rw [rmp_zero (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)), mul_zero, add_zero] at h3
        exact h2 ζ h0 h3 h7.le h5
  · exact (h1 ⟨t, π / 2⟩ (by show 0 ≤ π / 2; positivity) (by show π / 2 ≤ π; linarith) (by show M ≤ |t|; linarith)).2 rfl

/-- The path in the tube is an angle function below the separating one. -/
theorem pf_spec (ha : 0 < a) (hθ : 0 < θ) (hθ' : θ < π / 8) (hα : 0 < α) (hαθ : α ≤ 3 * θ / 2) :
    Ang (pf α θ a n) ∧ (∀ t, pf α θ a n t < hf α θ a n M t) ∧ ∀ t, n - 9 * a / 4 ≤ |t| → pf α θ a n t = θ := by
  have hπ := Real.pi_pos
  have c1 : 0 ≤ 3 * θ / 2 - α := by linarith
  have c2 : 0 < π / 2 - 3 * θ / 2 := by linarith
  have c3 : 0 < θ - α / 2 := by linarith
  have le : ∀ t, pf α θ a n t ≤ θ := fun t => by
    have := mul_le_mul_of_nonneg_left (rmp_le ((|t| - (n - 5 * a / 2)) / (a / 4))) c3.le
    unfold pf; linarith
  refine ⟨⟨?_, fun t => ?_, fun t => (le t).trans_lt (by linarith)⟩, fun t => ?_, fun t ht => ?_⟩
  · unfold pf; exact continuous_const.add (continuous_const.mul (rmp_cont.comp (by fun_prop)))
  · have := mul_nonneg c3.le (rmp_nonneg ((|t| - (n - 5 * a / 2)) / (a / 4)))
    unfold pf; linarith
  · have h0 := mul_nonneg c2.le (rmp_nonneg (|t| - M))
    rcases le_or_gt ((n : ℝ) - 5 * a / 2) |t| with h | h
    · have h1 : hf α θ a n M t = 3 * θ / 2 + (π / 2 - 3 * θ / 2) * rmp (|t| - M) := by
        unfold hf
        rw [rmp_one (x := (|t| - (n - 3 * a)) / (a / 2)) ((one_le_div (by linarith)).2 (by linarith))]; ring
      rw [h1]; linarith [le t]
    · have h1 : pf α θ a n t = α / 2 := by
        unfold pf
        rw [rmp_zero (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)), mul_zero, add_zero]
      have h2 := mul_nonneg c1 (rmp_nonneg ((|t| - (n - 3 * a)) / (a / 2)))
      rw [h1]; unfold hf; linarith
  · unfold pf
    rw [rmp_one ((one_le_div (by linarith)).2 (by linarith))]; ring

/-- **The two functions.** -/
theorem prof : Prof := by
  intro a θ n ha hθ hθ' z z' hz hz'
  obtain ⟨M₁, m1⟩ := ends hz
  obtain ⟨M₂, m2⟩ := ends hz'
  set M := max (n + 5 * a) (max M₁ M₂) with hMd
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have k0 : (n : ℝ) + 5 * a ≤ M := le_max_left _ _
  have k1 : M₁ ≤ M := (le_max_left _ _).trans (le_max_right _ _)
  have k2 : M₂ ≤ M := (le_max_right _ _).trans (le_max_right _ _)
  have hM : 0 < M := by linarith
  obtain ⟨α₁, a1, b1⟩ := wall_gap hz.left M
  obtain ⟨α₂, a2, b2⟩ := wall_gap hz'.left M
  set α := min (3 * θ / 2) (min α₁ α₂)
  have hα : 0 < α := lt_min (by linarith) (lt_min a1 a2)
  have hαθ : α ≤ 3 * θ / 2 := min_le_left _ _
  have l1 : α ≤ α₁ := (min_le_right _ _).trans (min_le_left _ _)
  have l2 : α ≤ α₂ := (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨p1, p2, p3⟩ := pf_spec (n := n) (M := M) ha hθ hθ' hα hαθ
  exact ⟨hf α θ a n M, pf α θ a n, M + 1,
    pro_of ha hθ hθ' hα hαθ hM k0 hz (fun ζ h0 h h' => m1 ζ h0 h (k1.trans h')) (fun ζ h0 h => b1 ζ h0 (h.trans l1)),
    pro_of ha hθ hθ' hα hαθ hM k0 hz' (fun ζ h0 h h' => m2 ζ h0 h (k2.trans h')) (fun ζ h0 h => b2 ζ h0 (h.trans l2)), p1, p2, p3⟩

end IGBlueprint.Lib.N14_1FinOvl
