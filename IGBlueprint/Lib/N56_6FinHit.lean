/-
Node 56.6, step 12: a level that is empty from the two collision starts is empty from every start.
Before the first collision there is no contact with the circle; after it the path starts at a
collision. So only the point of the first collision could be left, and a single point has dimension zero.
-/
import IGBlueprint.Lib.N56_6FinTrn
import IGBlueprint.Lib.N56_6FinAll
import IGBlueprint.Lib.N56_6FinAsm

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N56_6Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N38_6Fin (vis_pull tip_split tip_zero)
open IGBlueprint.Lib.N56_1Fin (restart_mem)
open IGBlueprint.Lib.N28_1Fin (allGen_shift ae_radGood contact_collision)
open IGBlueprint.Lib.N23_1Fin (AllGen)
open IGBlueprint.Lib.RadSew (shiftW)

variable {W : Angle}

/-- What is left after an empty restart. -/
theorem lv_sub (hA : AllGen W) {σ : ℝ≥0} {i : ℕ} (hσ : Lv (shiftW W σ) (i + 1) = ∅) {z : ℂ} (hz : z ∈ Lv W (i + 1)) :
    ∃ s ≤ σ, radialTip W s = z := by
  by_contra! hc
  obtain ⟨z', h1, -, h3, h4⟩ := vis_pull hA hc hz.2.2
  refine (eq_empty_iff_forall_notMem.1 hσ z') ⟨h3 hz.1, fun h => hc σ le_rfl ?_, h4⟩
  rw [tip_split hA le_rfl, tsub_self, tip_zero (allGen_shift hA σ), ← h, h1]

/-- **`HitStep` holds.** -/
theorem hitStep : HitStep := by
  intro k ρ μ m hk hρ h1 h2 hv w x hx hD
  have hpi := Real.pi_pos
  obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le' h1
  have m0 : (0:ℝ) ∈ Icc 0 (2 * π) := ⟨le_rfl, by linarith⟩
  have m1 : (2 * π) ∈ Icc 0 (2 * π) := ⟨by linarith, le_rfl⟩
  obtain ⟨S₀, hS₀, hS₀', hS₀''⟩ := full_set (empty_turn (i + 1)) hk.1 hρ m0 (hv 0 (Or.inr rfl))
  obtain ⟨S₁, hS₁, hS₁', hS₁''⟩ := full_set (empty_turn (i + 1)) hk.1 hρ m1 (hv (2 * π) (Or.inl rfl))
  have r0 := ae_all_iff.2 fun n : ℕ => restart_mem (w := w) hS₀ hk.1 hρ hx hS₀'' (n : ℝ≥0)
  have r1 := ae_all_iff.2 fun n : ℕ => restart_mem (w := w) hS₁ hk.1 hρ hx hS₁'' (n : ℝ≥0)
  filter_upwards [hD, ae_radGood (μ := μ) (w := w) hk hρ hx, r0, r1] with r hD hG r0 r1
  have hA := hG.all
  have hc : Continuous r.oneGap := hG.force.cont
  by_contra hne
  obtain ⟨z₀, hz₀⟩ := nonempty_iff_ne_empty.2 hne
  -- a visit is a collision
  have hcol : ∀ z ∈ Lv r.W (i + 1), ∀ s, radialTip r.W s = z → r.oneGap s = 0 ∨ r.oneGap s = 2 * π := fun z hz s hs => by
    refine contact_collision hA hG.force hG.side (pos_iff_ne_zero.2 fun h => hz.2.1 ?_) (hs ▸ hz.1)
    rw [← hs, h, tip_zero hA]
  obtain ⟨t, -, ht⟩ := hz₀.2.2
  obtain ⟨n, hn⟩ := exists_nat_gt (t 0)
  have key : ∃ σ, Lv (shiftW r.W σ) (i + 1) = ∅ ∧ ∀ s < σ, r.oneGap s ≠ 0 ∧ r.oneGap s ≠ 2 * π := by
    let a := N20_1.levelStop 0 0 n r
    let b := N20_1.levelStop (2 * π) 0 n r
    have hbef : ∀ s < min a b, r.oneGap s ≠ 0 ∧ r.oneGap s ≠ 2 * π := fun s hs => by
      have hsn : s < n := (hs.trans_le (min_le_left _ _)).trans_le (N20_1.levelStop_le _ _ _ _)
      exact ⟨fun h => (hs.trans_le (min_le_left _ _)).not_ge ((N20_1.levelStop_le_iff hc hsn).2 ⟨s, ⟨zero_le, le_rfl⟩, h⟩),
        fun h => (hs.trans_le (min_le_right _ _)).not_ge ((N20_1.levelStop_le_iff hc hsn).2 ⟨s, ⟨zero_le, le_rfl⟩, h⟩)⟩
    have hlt : min a b < n := by
      rcases hcol _ hz₀ _ (ht 0) with h | h
      · exact (min_le_left _ _).trans_lt (((N20_1.levelStop_le_iff hc hn).2 ⟨_, ⟨zero_le, le_rfl⟩, h⟩).trans_lt hn)
      · exact (min_le_right _ _).trans_lt (((N20_1.levelStop_le_iff hc hn).2 ⟨_, ⟨zero_le, le_rfl⟩, h⟩).trans_lt hn)
    refine ⟨min a b, ?_, hbef⟩
    rcases min_choice a b with h | h
    · rw [h] at hlt ⊢; exact hS₀' _ (r0 n hlt) (allGen_shift hA _)
    · rw [h] at hlt ⊢; exact hS₁' _ (r1 n hlt) (allGen_shift hA _)
  obtain ⟨σ, hσ, hbef⟩ := key
  have hsub : Lv r.W (i + 1) ⊆ {radialTip r.W σ} := fun z hz => by
    obtain ⟨s, hs, he⟩ := lv_sub hA hσ hz
    rcases hs.lt_or_eq with h | h
    · rcases hcol z hz s he with h3 | h3
      · exact absurd h3 (hbef s h).1
      · exact absurd h3 (hbef s h).2
    · rw [mem_singleton_iff, ← he, h]
  have h3 := hD (i + 1) h1 h2 univ isOpen_univ (by rw [inter_univ]; exact ⟨z₀, hz₀⟩)
  rw [inter_univ, ((subsingleton_singleton.anti hsub).finite.countable).dimH_zero] at h3
  exact (ENNReal.ofReal_pos.2 (dim_pos hk hρ h2)).ne h3

end IGBlueprint.Lib.N56_6Fin
