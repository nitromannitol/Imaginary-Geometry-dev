import Mathlib

/-! # The curve tends to `0`, or its argument is bounded

`u` is a continuous argument (logarithm) of the curve. `hbdd` says that the argument is bounded off each small disc,
`hring` is the lemma on crossings of one disc, `hF` says that no disc off `0` with rational data is crossed infinitely
often when the argument is bounded in it. -/

set_option autoImplicit false

open Set Filter Topology

namespace IGBlueprint.R4AOff

theorem tends_or_bounded (z : ℂ) (hz : 0 < z.im) (u : ℝ → ℂ) (hu : Continuous u)
    (hbdd : ∀ δ : ℝ, 0 < δ → δ < z.im → ∃ M : ℝ, ∀ t : ℝ, 0 ≤ t → Real.log δ ≤ (u t).re → |(u t).im| ≤ M)
    (hring : ∀ (a : ℝ → ℂ), Continuous a → ∀ (z : ℂ) (δ : ℝ), 0 < δ → δ < z.im →
      (∀ T : ℝ, ∃ t, T ≤ t ∧ ‖a t‖ ≤ δ / 2) → (∀ T : ℝ, ∃ t, T ≤ t ∧ δ ≤ ‖a t‖) →
      ∃ (c : ℂ) (r : ℚ), (∃ x y : ℚ, c + z = (x : ℂ) + (y : ℂ) * Complex.I) ∧ 0 ≤ (c + z).im ∧ (0:ℝ) < r ∧ (r:ℝ) < ‖c‖ ∧
        ∃ s t : ℕ → ℝ, (∀ n, 0 ≤ s n ∧ s n < t n ∧ t n < s (n + 1)) ∧
          (∀ n, ‖a (s n) - c‖ ≤ r / 2) ∧ (∀ n, (r:ℝ) ≤ ‖a (t n) - c‖))
    (hF : ∀ (c : ℂ) (r : ℚ), (∃ x y : ℚ, c + z = (x : ℂ) + (y : ℂ) * Complex.I) → 0 ≤ (c + z).im → (0:ℝ) < r →
      (r:ℝ) < ‖c‖ → ∀ M : ℝ, (∀ t : ℝ, 0 ≤ t → ‖Complex.exp (u t) - c‖ ≤ r → |(u t).im| ≤ M) →
        ¬∃ s t : ℕ → ℝ, (∀ n, 0 ≤ s n ∧ s n < t n ∧ t n < s (n + 1)) ∧
          (∀ n, ‖Complex.exp (u (s n)) - c‖ ≤ r / 2) ∧ (∀ n, (r:ℝ) ≤ ‖Complex.exp (u (t n)) - c‖)) :
    Tendsto (fun t => Complex.exp (u t)) atTop (𝓝 0) ∨ ∃ M : ℝ, ∀ t : ℝ, 0 ≤ t → |(u t).im| ≤ M := by
  by_cases hlim : Tendsto (fun t => Complex.exp (u t)) atTop (𝓝 0)
  · exact Or.inl hlim
  refine Or.inr ?_
  by_contra hcon
  have hac : Continuous fun t => Complex.exp (u t) := Complex.continuous_exp.comp hu
  -- a point with a large modulus is an outer point
  have houter : ∀ (d : ℝ) (t : ℝ), 0 < d → d ≤ ‖Complex.exp (u t)‖ → Real.log d ≤ (u t).re := by
    intro d t hd h1
    rw [Complex.norm_exp] at h1
    exact (Real.log_le_iff_le_exp hd).2 h1
  -- the modulus is large at late times
  obtain ⟨ε, hε, hεT⟩ : ∃ ε : ℝ, 0 < ε ∧ ∀ T : ℝ, ∃ t, T ≤ t ∧ ε ≤ ‖Complex.exp (u t)‖ := by
    by_contra hno
    refine hlim (Metric.tendsto_atTop.2 fun ε hε => ?_)
    by_contra hT
    refine hno ⟨ε, hε, fun T => ?_⟩
    by_contra hT'
    refine hT ⟨T, fun t ht => ?_⟩
    rw [dist_zero_right]
    exact not_le.1 fun h1 => hT' ⟨t, ht, h1⟩
  obtain ⟨δ, hδ⟩ : ∃ δ : ℝ, δ = min ε (z.im / 2) := ⟨_, rfl⟩
  have hδ0 : 0 < δ := by rw [hδ]; exact lt_min hε (by linarith)
  have hδε : δ ≤ ε := by rw [hδ]; exact min_le_left _ _
  have hδz : δ < z.im := by
    have h1 : δ ≤ z.im / 2 := by rw [hδ]; exact min_le_right _ _
    linarith
  have hhi : ∀ T : ℝ, ∃ t, T ≤ t ∧ δ ≤ ‖Complex.exp (u t)‖ := fun T => by
    obtain ⟨t, h1, h2⟩ := hεT T
    exact ⟨t, h1, hδε.trans h2⟩
  -- and small at late times
  have hlo : ∀ T : ℝ, ∃ t, T ≤ t ∧ ‖Complex.exp (u t)‖ ≤ δ / 2 := by
    intro T
    by_contra hT
    have hT' : ∀ t, T ≤ t → δ / 2 ≤ ‖Complex.exp (u t)‖ := fun t ht =>
      (not_le.1 fun h1 => hT ⟨t, ht, h1⟩).le
    obtain ⟨M, hM⟩ := hbdd (δ / 2) (by linarith) (by linarith)
    obtain ⟨K, hK⟩ := (isCompact_Icc (a := (0:ℝ)) (b := T)).exists_bound_of_continuousOn
      (f := fun t => (u t).im) (Complex.continuous_im.comp hu).continuousOn
    refine hcon ⟨max M K, fun t ht => ?_⟩
    rcases le_total T t with h1 | h1
    · exact (hM t ht (houter _ t (by linarith) (hT' t h1))).trans (le_max_left _ _)
    · have h2 := hK t ⟨ht, h1⟩
      rw [Real.norm_eq_abs] at h2
      exact h2.trans (le_max_right _ _)
  obtain ⟨c, r, hq, him, hr, hrc, s, t, h1, h2, h3⟩ :=
    hring (fun t => Complex.exp (u t)) hac z δ hδ0 hδz hlo hhi
  obtain ⟨d, hd⟩ : ∃ d : ℝ, d = min (‖c‖ - r) (z.im / 2) := ⟨_, rfl⟩
  have hd0 : 0 < d := by rw [hd]; exact lt_min (by linarith) (by linarith)
  have hdc : d ≤ ‖c‖ - r := by rw [hd]; exact min_le_left _ _
  have hdz : d < z.im := by
    have h4 : d ≤ z.im / 2 := by rw [hd]; exact min_le_right _ _
    linarith
  obtain ⟨M, hM⟩ := hbdd d hd0 hdz
  refine hF c r hq him hr hrc M (fun t' ht' hnear => ?_) ⟨s, t, h1, h2, h3⟩
  refine hM t' ht' (houter d t' hd0 ?_)
  have h4 := norm_sub_norm_le c (Complex.exp (u t'))
  rw [norm_sub_rev] at h4
  linarith

end IGBlueprint.R4AOff

#print axioms IGBlueprint.R4AOff.tends_or_bounded
