import IGBlueprint.Lib.N37_4FinHtsDbl
import IGBlueprint.Lib.N37_4FinLawMeaE

/-!
# Node 37.4, heights at a tip: the side of a point

`Bks.side_right`, `Bks.side_left`: an increasing function with values in the points of the cover, along which the times decrease, has its
values on the right bank between the tip and the force, and if the times increase, on the left bank.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric Complex
open scoped NNReal Real

namespace IGBlueprint.Lib.N37_4Fin
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N29_1 IGBlueprint.Lib.N29_5Fin
open IGBlueprint.Lib.N29_7Fin (Fine Psi Vis Psi_period vis_period inv_exp)

variable {e : PlaneRay} {s s₀ t₀ v : ℝ} {R L : ℝ → ℝ} {J : Set ℝ} {g τ : ℝ → ℝ}

namespace Bks
variable (B : Bks e s s₀ t₀ v R L)
include B

theorem left_arc {y : ℝ} (hy : y ∈ Ioo (v - 2 * π) (-e.U s)) : Vis e s (y : ℂ) ∧ Psi e s (y : ℂ) = e.tipLog (L (y + 2 * π)) := by
  obtain ⟨h1, h2⟩ := B.Lv (y + 2 * π) ⟨by linarith [hy.1], by linarith [hy.2]⟩
  have e1 : ((y + 2 * π : ℝ) : ℂ) = (y : ℂ) + 2 * π * ((1 : ℤ) : ℂ) := by push_cast; ring
  have e2 : (y : ℂ) = ((y + 2 * π : ℝ) : ℂ) + 2 * π * ((-1 : ℤ) : ℂ) := by push_cast; ring
  refine ⟨by rw [e2]; exact vis_period h1 (-1), ?_⟩
  rw [e1, Psi_period] at h2
  have h3 : Psi e s (y : ℂ) = deck (-1) (e.tipLog (L (y + 2 * π))) + 2 * π * ((1 : ℤ) : ℂ) * I := by rw [← h2]; ring
  rw [h3]; unfold deck fullTurn; push_cast; ring

omit B in
/-- Last visits with the same position modulo the period are equal. -/
theorem same_time (h : Ln e) {a b : ℝ} (ha : a < s ∧ ∀ r, a < r → r ≤ s → e.η r ≠ e.η a) (hb : b < s ∧ ∀ r, b < r → r ≤ s → e.η r ≠ e.η b)
    {k : ℤ} (hk : e.tipLog a - 2 * π * k * I = e.tipLog b) : a = b ∧ k = 0 := by
  have h1 : e.η a = e.η b := by
    rw [← h.fine.exp, ← h.fine.exp, ← hk, Complex.exp_sub]
    have : cexp (2 * π * k * I) = 1 := by
      have := Complex.exp_int_mul_two_pi_mul_I k
      rw [← this]; ring_nf
    rw [this, div_one]
  have h2 : a = b := by
    rcases lt_trichotomy a b with h3 | h3 | h3
    · exact absurd h1.symm (ha.2 b h3 hb.1.le)
    · exact h3
    · exact absurd h1 (hb.2 a h3 ha.1.le)
  refine ⟨h2, ?_⟩
  rw [h2, sub_eq_self] at hk
  have h4 : (2 * (π : ℂ)) ≠ 0 := by simp [Real.pi_ne_zero]
  have h5 := (mul_eq_zero.1 ((mul_eq_zero.1 hk).resolve_right Complex.I_ne_zero)).resolve_left h4
  exact_mod_cast h5

/-- **The places of a point of the line whose time is a last visit.** -/
theorem place (h : Ln e) (hf : ∀ u < s, e.η u ≠ e.η s) {y a : ℝ} (hP : Psi e s (y : ℂ) = e.tipLog a)
    (ha : a < s ∧ ∀ r, a < r → r ≤ s → e.η r ≠ e.η a) :
    (y ∈ Ioo (v - 2 * π) (-e.U s) ∧ a = L (y + 2 * π)) ∨ (y ∈ Ioo (-e.U s) v ∧ a = R y) ∨ ∃ k : ℤ, y + 2 * π * k = v := by
  obtain ⟨k, hk, -⟩ := existsUnique_add_zsmul_mem_Ioc (show (0 : ℝ) < 2 * π by positivity) y (v - 2 * π)
  have e0 : y + k • (2 * π) = y + 2 * π * k := by rw [zsmul_eq_mul]; ring
  simp only [e0, sub_add_cancel] at hk
  have hPk : Psi e s ((y + 2 * π * k : ℝ) : ℂ) = e.tipLog a - 2 * π * k * I := by
    rw [← hP]; push_cast; exact Psi_period e s y k
  rcases lt_trichotomy (y + 2 * π * k) (-e.U s) with h1 | h1 | h1
  · have h2 := (B.left_arc ⟨hk.1, h1⟩).2
    rw [hPk] at h2
    have hw : y + 2 * π * k + 2 * π ∈ Ioo v (-e.U s + 2 * π) := ⟨by linarith [hk.1], by linarith⟩
    have h3 : L (y + 2 * π * k + 2 * π) ∈ L '' Ioo v (-e.U s + 2 * π) := mem_image_of_mem _ hw
    rw [B.Li] at h3
    obtain ⟨h4, rfl⟩ := Bks.same_time h ha ⟨h3.2, B.Ll _ hw⟩ h2
    simp only [Int.cast_zero, mul_zero, add_zero] at h1 hk h4
    exact Or.inl ⟨⟨hk.1, h1⟩, h4⟩
  · exfalso
    have h2 := N29_7Fin.Psi_tip e s
    rw [← h1, hPk] at h2
    have h3 : e.η a = e.η s := by
      rw [← h.fine.exp, ← h.fine.exp, ← h2, Complex.exp_sub]
      have : cexp (2 * π * k * I) = 1 := by
        have := Complex.exp_int_mul_two_pi_mul_I k
        rw [← this]; ring_nf
      rw [this, div_one]
    exact hf a ha.1 h3
  · rcases hk.2.lt_or_eq with h2 | h2
    · have h3 := (B.Rv _ ⟨h1, h2⟩).2
      rw [hPk] at h3
      have h4 : R (y + 2 * π * k) ∈ R '' Ioo (-e.U s) v := mem_image_of_mem _ ⟨h1, h2⟩
      rw [B.Ri] at h4
      obtain ⟨h5, rfl⟩ := Bks.same_time h ha ⟨h4.2, B.Rl _ ⟨h1, h2⟩⟩ h3
      simp only [Int.cast_zero, mul_zero, add_zero] at h1 h2 h5
      exact Or.inr (Or.inl ⟨⟨h1, h2⟩, h5⟩)
    · exact Or.inr (Or.inr ⟨k, h2⟩)

/-- **The right side.** -/
theorem side_right (h : Ln e) (hf : ∀ u < s, e.η u ≠ e.η s) (hJ : IsOpen J) (gm : StrictMonoOn g J) (gc : ContinuousOn g J)
    (hP : ∀ y ∈ J, Psi e s (g y : ℂ) = e.tipLog (τ y)) (hl : ∀ y ∈ J, τ y < s ∧ ∀ r, τ y < r → r ≤ s → e.η r ≠ e.η (τ y))
    (ha : StrictAntiOn τ J) : ∀ y ∈ J, g y ∈ Ioo (-e.U s) v := by
  have pl := fun y (hy : y ∈ J) => B.place h hf (hP y hy) (hl y hy)
  have near : ∀ y ∈ J, ∀ a b, g y ∈ Ico a b → ∃ y' ∈ J, y < y' ∧ g y' ∈ Ioo a b := fun y hy a b hab => by
    have h1 : ∀ᶠ y' in 𝓝[>] y, y' ∈ J ∧ g y' < b := by
      refine Filter.Eventually.filter_mono nhdsWithin_le_nhds ((hJ.eventually_mem hy).and ?_)
      exact (gc.continuousAt (hJ.mem_nhds hy)).eventually (gt_mem_nhds hab.2)
    obtain ⟨y', ⟨h2, h3⟩, h4⟩ := (h1.and self_mem_nhdsWithin).exists
    exact ⟨y', h2, h4, hab.1.trans_lt (gm hy h2 h4), h3⟩
  have noL : ∀ y ∈ J, g y ∉ Ioo (v - 2 * π) (-e.U s) := fun y hy hin => by
    obtain ⟨y', hy', hlt, hin'⟩ := near y hy _ _ ⟨hin.1.le, hin.2⟩
    have t : ∀ y ∈ J, g y ∈ Ioo (v - 2 * π) (-e.U s) → τ y = L (g y + 2 * π) := fun y hy hin => by
      rcases pl y hy with ⟨-, h1⟩ | ⟨h1, -⟩ | ⟨k, h1⟩
      · exact h1
      · exact absurd h1.1 (not_lt.2 hin.2.le)
      · exfalso
        have h2 : 0 < 2 * π * (k : ℝ) := by linarith [hin.2, B.v1]
        have h3 : 2 * π * (k : ℝ) < 2 * π * 1 := by linarith [hin.1]
        have h4 : (0 : ℝ) < k := pos_of_mul_pos_right h2 (by positivity)
        have h5 : (k : ℝ) < 1 := lt_of_mul_lt_mul_left h3 (by positivity)
        have h6 : (0 : ℤ) < k := by exact_mod_cast h4
        have h7 : k < (1 : ℤ) := by exact_mod_cast h5
        omega
    have h1 := ha hy hy' hlt
    rw [t y hy hin, t y' hy' hin'] at h1
    exact absurd (B.Lm ⟨by linarith [hin.1], by linarith [hin.2]⟩ ⟨by linarith [hin'.1], by linarith [hin'.2]⟩
      (by linarith [gm hy hy' hlt] : g y + 2 * π < g y' + 2 * π)) (not_lt.2 h1.le)
  intro y hy
  rcases pl y hy with ⟨h1, -⟩ | ⟨h1, -⟩ | ⟨k, h1⟩
  · exact absurd h1 (noL y hy)
  · exact h1
  · exfalso
    obtain ⟨y', hy', hlt, hin⟩ := near y hy (v - 2 * π * k) (-e.U s + 2 * π - 2 * π * k) ⟨by linarith, by linarith [B.v2]⟩
    rcases pl y' hy' with ⟨h2, -⟩ | ⟨h2, -⟩ | ⟨k', h2⟩
    · exact noL y' hy' h2
    · have h2a : 0 < 2 * π * (k : ℝ) := by linarith [hin.1, h2.2]
      have h3 : 2 * π * (k : ℝ) < 2 * π * 1 := by linarith [hin.2, h2.1]
      have h4 : (0 : ℝ) < k := pos_of_mul_pos_right h2a (by positivity)
      have h5 : (k : ℝ) < 1 := lt_of_mul_lt_mul_left h3 (by positivity)
      have h6 : (0 : ℤ) < k := by exact_mod_cast h4
      have h7 : k < (1 : ℤ) := by exact_mod_cast h5
      omega
    · have h2a : 0 < 2 * π * ((k - k' : ℤ) : ℝ) := by push_cast; linarith [hin.1]
      have h3 : 2 * π * ((k - k' : ℤ) : ℝ) < 2 * π * 1 := by push_cast; linarith [hin.2, B.v1]
      have h4 := pos_of_mul_pos_right h2a (by positivity)
      have h5 := lt_of_mul_lt_mul_left h3 (by positivity)
      have h6 : (0 : ℤ) < k - k' := by exact_mod_cast h4
      have h7 : k - k' < (1 : ℤ) := by exact_mod_cast h5
      omega

/-- **The left side.** -/
theorem side_left (h : Ln e) (hf : ∀ u < s, e.η u ≠ e.η s) (hJ : IsOpen J) (gm : StrictMonoOn g J) (gc : ContinuousOn g J)
    (hP : ∀ y ∈ J, Psi e s (g y : ℂ) = e.tipLog (τ y)) (hl : ∀ y ∈ J, τ y < s ∧ ∀ r, τ y < r → r ≤ s → e.η r ≠ e.η (τ y))
    (ha : StrictMonoOn τ J) : ∀ y ∈ J, g y ∈ Ioo (v - 2 * π) (-e.U s) := by
  have pl := fun y (hy : y ∈ J) => B.place h hf (hP y hy) (hl y hy)
  have near : ∀ y ∈ J, ∀ a b, g y ∈ Ioc a b → ∃ y' ∈ J, y' < y ∧ g y' ∈ Ioo a b := fun y hy a b hab => by
    have h1 : ∀ᶠ y' in 𝓝[<] y, y' ∈ J ∧ a < g y' := by
      refine Filter.Eventually.filter_mono nhdsWithin_le_nhds ((hJ.eventually_mem hy).and ?_)
      exact (gc.continuousAt (hJ.mem_nhds hy)).eventually (lt_mem_nhds hab.1)
    obtain ⟨y', ⟨h2, h3⟩, h4⟩ := (h1.and self_mem_nhdsWithin).exists
    exact ⟨y', h2, h4, h3, (gm h2 hy h4).trans_le hab.2⟩
  have one : ∀ k : ℤ, 0 < 2 * π * (k : ℝ) → 2 * π * (k : ℝ) < 2 * π * 1 → False := fun k h2 h3 => by
    have h4 : (0 : ℝ) < k := pos_of_mul_pos_right h2 (by positivity)
    have h5 : (k : ℝ) < 1 := lt_of_mul_lt_mul_left h3 (by positivity)
    have h6 : (0 : ℤ) < k := by exact_mod_cast h4
    have h7 : k < (1 : ℤ) := by exact_mod_cast h5
    omega
  have noR : ∀ y ∈ J, g y ∉ Ioo (-e.U s) v := fun y hy hin => by
    obtain ⟨y', hy', hlt, hin'⟩ := near y hy _ _ ⟨hin.1, hin.2.le⟩
    have t : ∀ y ∈ J, g y ∈ Ioo (-e.U s) v → τ y = R (g y) := fun y hy hin => by
      rcases pl y hy with ⟨h1, -⟩ | ⟨-, h1⟩ | ⟨k, h1⟩
      · exact absurd h1.2 (not_lt.2 hin.1.le)
      · exact h1
      · exact (one k (by linarith [hin.2]) (by linarith [hin.1, B.v2])).elim
    have h1 := ha hy' hy hlt
    rw [t y hy hin, t y' hy' hin'] at h1
    exact absurd (B.Rm hin' hin (gm hy' hy hlt)) (not_lt.2 h1.le)
  intro y hy
  rcases pl y hy with ⟨h1, -⟩ | ⟨h1, -⟩ | ⟨k, h1⟩
  · exact h1
  · exact absurd h1 (noR y hy)
  · exfalso
    obtain ⟨y', hy', hlt, hin⟩ := near y hy (-e.U s - 2 * π * k) (v - 2 * π * k) ⟨by linarith [B.v1], by linarith⟩
    rcases pl y' hy' with ⟨h2, -⟩ | ⟨h2, -⟩ | ⟨k', h2⟩
    · exact one k (by linarith [hin.1, h2.2]) (by linarith [hin.2, h2.1])
    · exact noR y' hy' h2
    · exact one (k' - k) (by push_cast; linarith [hin.2]) (by push_cast; linarith [hin.1, B.v2])

end Bks
end IGBlueprint.Lib.N37_4Fin
