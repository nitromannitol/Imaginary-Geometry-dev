import IGBlueprint.Lib.N69_4FinSeeLoc
import IGBlueprint.Lib.N69_3FinDat
import IGBlueprint.Lib.N69_2FinLeg

/-!
# Node 69.4, `SeedStep`: the data of the first copy near the seam

`flat_dat`: near `0` the outward data of the copy `0` are the two constants of a seam.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N69_4Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N69_2Fin (gapV clsV srcV turnV turnN imR fin stp stp_val stp_valid slit_cases gap_ne)
open IGBlueprint.Lib.N69_3Fin (dat dat_value)

variable {a : Arrival} {K c d : ℝ}

/-- Near `0` a point is in no given finite set. -/
theorem small_off {S : Set ℝ} (hS : S.Finite) : ∃ ρ > 0, ∀ y : ℝ, |y| < ρ → y ≠ 0 → y ∉ S := by
  have h1 : (S \ {0})ᶜ ∈ 𝓝 (0 : ℝ) := (hS.sdiff (t := {0})).isClosed.isOpen_compl.mem_nhds (by simp)
  obtain ⟨ρ, hρ, h2⟩ := Metric.mem_nhds_iff.1 h1
  exact ⟨ρ, hρ, fun y hy h0 hs => h2 (mem_ball_zero_iff.2 hy) ⟨hs, h0⟩⟩

theorem flat_dat (hK : 4 < K) (hz : N62_7Fin.Slit a.stem a.z a.x a.port a.seam) (hb : a.b.valid) (hk : a.k = dual K) (hθ : a.θ = -(π / 2))
    (hc : ∀ y ∉ a.b.changes, a.b.value y + a.θ * chi a.k ∈ Ioo c d) : ∃ ρ > 0, Flat (dual K) (dat K a 0) ρ := by
  have hg : gapV a 0 ≠ 0 := gap_ne hz.mid
  have hm : a.port .left < a.seam ∧ a.seam < a.port .right := hz.mid
  obtain ⟨S, hS, h1⟩ := dat_value hK (stp_valid hz hb hg)
  obtain ⟨ρ₁, r1, h2⟩ := small_off (hS.union ((stp a 0).changes.finite_toSet))
  have hs : srcV a 0 = a.seam := ite_eq_left rfl
  set G := gapV a 0 with hG
  -- the image of a small point
  have him : ∃ ρ₂ > 0, ∀ y : ℝ, |y| < ρ₂ → y ≠ 0 → fin a 0 y ∧ turnN a 0 y = a.index ∧ (y < 0 → imR a 0 y ∈ Ioo (a.port .left) a.seam) ∧
      (0 < y → imR a 0 y ∈ Ioo a.seam (a.port .right)) := by
    have hcont : ContinuousAt (imR a 0) 0 := by
      unfold imR
      by_cases hi : 0 = a.index.natAbs
      · simp only [ite_eq_left hi]; fun_prop
      · simp only [ite_eq_right hi]
        have : gapV a 0 + 0 ≠ 0 := by rwa [add_zero]
        fun_prop (disch := assumption)
    have h0 : imR a 0 0 = a.seam := by unfold imR; rw [hs]; split_ifs <;> simp
    have hn : Ioo (a.port .left) (a.port .right) ∈ 𝓝 (imR a 0 0) := by rw [h0]; exact Ioo_mem_nhds hm.1 hm.2
    obtain ⟨ρ, hρ, h3⟩ := Metric.mem_nhds_iff.1 (hcont.preimage_mem_nhds hn)
    refine ⟨min ρ |G|, lt_min hρ (abs_pos.2 hg), fun y hy h0' => ?_⟩
    have h4 : imR a 0 y ∈ Ioo (a.port .left) (a.port .right) := h3 (mem_ball_zero_iff.2 (hy.trans_le (min_le_left _ _)))
    have h5 := abs_lt.1 (hy.trans_le (min_le_right _ _))
    have h6 : ∃ m > 0, imR a 0 y = m * y + a.seam := by
      unfold imR; rw [hs]
      by_cases hi : 0 = a.index.natAbs
      · exact ⟨1, one_pos, by rw [ite_eq_left hi, one_mul]⟩
      · rw [ite_eq_right hi, ← hG]
        have h7 : 0 < G / (G + y) := by
          rcases lt_or_gt_of_ne hg with h | h
          · rw [abs_of_neg h] at h5; exact div_pos_of_neg_of_neg h (by linarith [h5.2])
          · rw [abs_of_pos h] at h5; exact div_pos h (by linarith [h5.1])
        exact ⟨_, h7, by ring⟩
    obtain ⟨m, hm0, h6⟩ := h6
    refine ⟨Or.inr fun h => ?_, ?_, fun h => ⟨h4.1, ?_⟩, fun h => ⟨?_, h4.2⟩⟩
    · have := hy.trans_le (min_le_right _ _)
      rw [h, abs_neg] at this; exact lt_irrefl _ this
    · unfold turnN
      have ht : turnV a 0 = a.index := by unfold turnV; simp
      rw [ht, ← hG]
      have n1 : ¬ (G < 0 ∧ 0 < y + G) := fun h => by rw [abs_of_neg h.1] at h5; linarith [h5.2, h.2]
      have n2 : ¬ (0 < G ∧ y + G < 0) := fun h => by rw [abs_of_pos h.1] at h5; linarith [h5.1, h.2]
      simp only [ite_eq_right n1, ite_eq_right n2, ite_self, add_zero]
    · rw [h6]; have := mul_neg_of_pos_of_neg hm0 h; linarith
    · rw [h6]; have := mul_pos hm0 h; linarith
  obtain ⟨ρ₂, r2, h3⟩ := him
  refine ⟨min ρ₁ ρ₂, lt_min r1 r2, fun y hy h0 => ?_⟩
  have h4 := h2 y (hy.trans_le (min_le_left _ _)) h0
  rw [mem_union, not_or] at h4
  obtain ⟨g1, g2, g3, g4⟩ := h3 y (hy.trans_le (min_le_right _ _)) h0
  have h5 : imR a 0 y ∉ a.slitData.changes := fun h => h4.2 (N69_2Fin.stp_changes hg g1 h)
  rw [h1 y h4.1, stp_val hg g1, g2, hθ]
  rcases lt_or_gt_of_ne h0 with h | h
  · rw [ite_eq_left h]
    have h6 := g3 h
    rcases slit_cases hz hc h5 with ⟨a1, -⟩ | ⟨a1, -⟩ | ⟨-, a2⟩ | ⟨a1, -⟩
    · exact absurd a1 (not_lt.2 h6.1.le)
    · exact absurd (hm.2.trans a1) (not_lt.2 h6.2.le)
    · rw [a2, hk]; unfold cL; ring
    · exact absurd a1.1 (not_lt.2 h6.2.le)
  · rw [ite_eq_right (not_lt.2 h.le)]
    have h6 := g4 h
    rcases slit_cases hz hc h5 with ⟨a1, -⟩ | ⟨a1, -⟩ | ⟨a1, -⟩ | ⟨-, a2⟩
    · exact absurd (a1.trans hm.1) (not_lt.2 h6.1.le)
    · exact absurd a1 (not_lt.2 h6.2.le)
    · exact absurd a1.2 (not_lt.2 h6.1.le)
    · rw [a2, hk]; unfold cR; ring

end IGBlueprint.Lib.N69_4Fin
