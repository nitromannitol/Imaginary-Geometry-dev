import IGBlueprint.Lib.N72_9FinCovDefs

/-!
# Node 72.9, `CoverStep`: a closed bounded set of angles which covers the circle once

`turn_set`: a closed bounded set of angles which has a point in each class modulo `2π`, and two points only in the class of `a`, namely `a` and `b`, is one closed turn
with the ends `a`, `b`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
open scoped Real

namespace IGBlueprint.Lib.N72_9FinCov

/-- **One turn.** -/
theorem turn_set {Y : Set ℝ} (hc : IsClosed Y) {M : ℝ} (hM : ∀ y ∈ Y, |y| ≤ M) (hall : ∀ θ : ℝ, ∃ n : ℤ, θ + n * (2 * π) ∈ Y) {a b : ℝ} (hb : b ∈ Y)
    (hab : a ≠ b) {k : ℤ} (hk : b = a + k * (2 * π)) (huni : ∀ y ∈ Y, ∀ y' ∈ Y, ∀ n : ℤ, y' = y + n * (2 * π) → y ≠ y' → y = a ∨ y' = a)
    (h0 : (0 : ℝ) ∈ Y) (hne : ∀ n : ℤ, a ≠ n * (2 * π)) :
    ∃ e ∈ Ioo (0 : ℝ) (2 * π), Y = Icc (e - 2 * π) e ∧ (∀ y ∈ Y, ∀ n : ℤ, y = a + n * (2 * π) → y = a ∨ y = b) := by
  have hp := Real.pi_pos
  have h2p : (0 : ℝ) < 2 * π := by linarith
  -- points of the class of `a`
  have hcl : ∀ y ∈ Y, ∀ n : ℤ, y = a + n * (2 * π) → y = a ∨ y = b := fun y hy n hn => by
    by_contra! h
    rcases huni y hy b hb (k - n) (by rw [hk, hn]; push_cast; ring) h.2 with h1 | h1
    · exact h.1 h1
    · exact hab h1.symm
  -- an integer multiple of the turn below one turn
  have small : ∀ m : ℤ, |(m : ℝ) * (2 * π)| < 2 * π → m = 0 := fun m hm => by
    rw [abs_mul, abs_of_pos h2p] at hm
    have h1 : |(m : ℝ)| < 1 := by by_contra h; nlinarith [not_lt.1 h]
    have h2 : |m| < 1 := by exact_mod_cast h1
    exact Int.abs_lt_one_iff.1 h2
  set J := Ioo a (a + 2 * π) with hJ
  have hJa : ∀ θ ∈ J, ∀ n : ℤ, θ + n * (2 * π) ≠ a := fun θ hθ n h => by
    have h1 : (n : ℝ) * (2 * π) = a - θ := by linarith
    have h2 := small n (by rw [h1, abs_lt]; constructor <;> linarith [hθ.1, hθ.2])
    rw [h2] at h1; push_cast at h1; linarith [hθ.1]
  have hone : ∀ θ ∈ J, ∀ m n : ℤ, θ + m * (2 * π) ∈ Y → θ + n * (2 * π) ∈ Y → m = n := fun θ hθ m n hm hn => by
    by_contra h
    rcases huni _ hm _ hn (n - m) (by push_cast; ring) (fun e => h (by
      have h1 : ((m : ℝ) - n) * (2 * π) = 0 := by linarith
      have h2 : (m : ℝ) - n = 0 := (mul_eq_zero.1 h1).resolve_right h2p.ne'
      exact_mod_cast sub_eq_zero.1 h2)) with h1 | h1
    · exact hJa θ hθ m h1
    · exact hJa θ hθ n h1
  have hm0 : a + π ∈ J := ⟨by linarith, by linarith⟩
  obtain ⟨m, hm⟩ := hall (a + π)
  -- all points of the open turn have the same lift
  have hJm : ∀ θ ∈ J, θ + m * (2 * π) ∈ Y := by
    by_contra! hno
    obtain ⟨θ₁, h1, h2⟩ := hno
    set S : ℤ → Set ℝ := fun n => {θ | θ + n * (2 * π) ∈ Y} with hS
    have hSc : ∀ n, IsClosed (S n) := fun n => hc.preimage (continuous_id.add continuous_const)
    obtain ⟨N, hN⟩ := exists_nat_ge ((M + |a| + 2 * π) / (2 * π))
    set F : Set ℤ := {n | n ≠ m ∧ n ∈ Icc (-(N : ℤ)) N} with hF
    have hFf : F.Finite := (finite_Icc _ _).subset fun n h => h.2
    have hbd : ∀ θ ∈ J, ∀ n : ℤ, θ + n * (2 * π) ∈ Y → n ∈ Icc (-(N : ℤ)) N := fun θ hθ n hn => by
      have h3 := hM _ hn
      have h4 : |θ| ≤ |a| + 2 * π := by
        rw [abs_le]; constructor <;> linarith [hθ.1, hθ.2, neg_abs_le a, le_abs_self a]
      have h5 : |(n : ℝ) * (2 * π)| ≤ M + |a| + 2 * π := by
        have := abs_sub (θ + n * (2 * π)) θ
        rw [add_sub_cancel_left] at this; linarith
      rw [abs_mul, abs_of_pos h2p] at h5
      have h6 : |(n : ℝ)| ≤ N := ((le_div_iff₀ h2p).2 h5).trans hN
      have h7 : |n| ≤ (N : ℤ) := by exact_mod_cast h6
      exact abs_le.1 h7
    have hB : IsClosed (⋃ n ∈ F, S n) := hFf.isClosed_biUnion fun n _ => hSc n
    obtain ⟨θ, h3, h4, h5⟩ := isPreconnected_closed_iff.1 (isPreconnected_Ioo (a := a) (b := a + 2 * π)) (S m) (⋃ n ∈ F, S n) (hSc m) hB (fun θ hθ => by
        obtain ⟨n, hn⟩ := hall θ
        by_cases e : n = m
        · exact Or.inl (e ▸ hn)
        · exact Or.inr (mem_biUnion (show n ∈ F from ⟨e, hbd θ hθ n hn⟩) hn)) ⟨a + π, hm0, hm⟩ (by
        obtain ⟨n, hn⟩ := hall θ₁
        refine ⟨θ₁, h1, mem_biUnion (show n ∈ F from ⟨fun e => h2 (e ▸ hn), hbd θ₁ h1 n hn⟩) hn⟩)
    simp only [mem_iUnion] at h5
    obtain ⟨n, hn, h5⟩ := h5
    exact hn.1 (hone θ h3 n m h5 h4)
  set e := a + (m + 1) * (2 * π) with he
  have hsub : Icc (e - 2 * π) e ⊆ Y := by
    have h1 : Ioo (e - 2 * π) e ⊆ Y := fun y hy => by
      have := hJm (y - m * (2 * π)) ⟨by linarith [hy.1], by linarith [hy.2]⟩
      rwa [sub_add_cancel] at this
    have h2 := closure_mono h1
    rwa [closure_Ioo (by linarith : e - 2 * π ≠ e), hc.closure_eq] at h2
  have e1 := hcl _ (hsub ⟨le_rfl, by linarith⟩) m (by rw [he]; ring)
  have e2 := hcl _ (hsub ⟨by linarith, le_rfl⟩) (m + 1) (by rw [he]; push_cast; ring)
  have hYs : Y ⊆ Icc (e - 2 * π) e := fun y hy => by
    have haI : a ∈ Icc (e - 2 * π) e ∧ b ∈ Icc (e - 2 * π) e := by
      have m1 : e - 2 * π ∈ Icc (e - 2 * π) e := ⟨le_rfl, by linarith⟩
      have m2 : e ∈ Icc (e - 2 * π) e := ⟨by linarith, le_rfl⟩
      rcases e1 with h | h <;> rcases e2 with h' | h'
      · linarith
      · rw [← h, ← h']; exact ⟨m1, m2⟩
      · rw [← h, ← h']; exact ⟨m2, m1⟩
      · linarith
    by_cases hya : ∃ n : ℤ, y = a + n * (2 * π)
    · obtain ⟨n, hn⟩ := hya
      rcases hcl y hy n hn with h | h
      · rw [h]; exact haI.1
      · rw [h]; exact haI.2
    · set n := ⌊(y - a) / (2 * π)⌋ with hn
      have h1 := Int.floor_le ((y - a) / (2 * π))
      have h2 := Int.lt_floor_add_one ((y - a) / (2 * π))
      rw [← hn, le_div_iff₀ h2p] at h1
      rw [← hn, div_lt_iff₀ h2p] at h2
      have h3 : (n : ℝ) * (2 * π) ≠ y - a := fun h => hya ⟨n, by linarith⟩
      have h4 : y - n * (2 * π) ∈ J := ⟨by have := h1.lt_of_ne h3; linarith, by linarith⟩
      have h5 := hone _ h4 n m (by rwa [sub_add_cancel]) (hJm _ h4)
      rw [h5] at h4
      exact ⟨by linarith [h4.1], by linarith [h4.2]⟩
  have hY := Subset.antisymm hYs hsub
  have h01 := hYs h0
  refine ⟨e, ⟨h01.2.lt_of_ne fun h => hne (-(m + 1)) (by push_cast; linarith), ?_⟩, hY, hcl⟩
  have h3 : e - 2 * π ≠ 0 := fun h => hne (-m) (by push_cast; linarith)
  linarith [h01.1.lt_of_ne h3]

end IGBlueprint.Lib.N72_9FinCov
