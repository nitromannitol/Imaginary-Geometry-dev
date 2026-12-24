import IGBlueprint.Lib.N69_2FinBnkGo

/-!
# Node 69.2, `StartStep`: the cases

`GermAt`: from the time at which the bank is at the source of the copy it starts as the walk of the copy.
* `SeamPass`: the left bank passes the seam. `SeamGerm`: there it starts as the left walk of the first copy.
* `port_pass` (deterministic): the bank in the copy `i` passes the source of the copy `i + 1`, before its end.
* `PortGerm`: there it starts as the walk of the copy `i + 1`.

**`startStep_of`**: `StartStep` from `SeamPass`, `SeamGerm` and `PortGerm`; the right walk of the first copy is `startRight`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped Real

namespace IGBlueprint.Lib.N69_2Fin

open IGBlueprint IGBlueprint.Lib

variable {K : ℝ} {a : Arrival} {i : ℕ} {Ψ : SphereMap} {u : ℂ} {S : Curve} {l : ℝ}

/-- **The germ at the source**: at every time at which the bank is at the source it starts as the walk of the copy. -/
def GermAt (K : ℝ) (a : Arrival) (i : ℕ) (Ψ : SphereMap) (Z : BankPair) (s : Side) : Prop :=
  ∀ T ∈ Ico (0 : ℝ) 1, (Z s).run T = chtV a i Ψ pole → ((Z s).part T 1).initialAgreement (mtV K a i Ψ s)

/-- The left bank passes the seam. -/
def SeamPass : Prop := Every fun _ _ _ a _ Ψ Z i s => i = 0 → s = .left → ∃ T ∈ Ico (0 : ℝ) 1, (Z s).run T = chtV a i Ψ pole

/-- The left bank starts at the seam as the left walk of the first copy. -/
def SeamGerm : Prop := Every fun K _ _ a _ Ψ Z i s => i = 0 → s = .left → GermAt K a i Ψ Z s

/-- The bank starts at the source of a later copy as the walk of this copy. -/
def PortGerm : Prop := Every fun K _ _ a _ Ψ Z i s => i ≠ 0 → (∀ j < i, BankAt K a j Ψ Z) → GermAt K a i Ψ Z s

/-- The lap of the source of the copy `i`, for `i ≥ 1`. -/
def lapS (a : Arrival) (l : ℝ) (i : ℕ) : ℝ := (if a.index < 0 then l else l + 1) + shfV a i

theorem src_lap (hS : StemGood u a S l) (hU : Unfold u a S l Ψ) (hi : i ≠ 0) : chtV a i Ψ pole = lapAt (lapS a l i) := by
  rw [cht_pole fun _ => gap_ne hS.slit.mid]
  unfold srcV lapS
  rw [ite_eq_right hi]
  split_ifs with h
  · rw [hU.east, shift_lap]
  · rw [hU.west, shift_lap]

/-- **The closing of the copy `i` is the source of the copy `i + 1`.** -/
theorem cls_src (hS : StemGood u a S l) (hU : Unfold u a S l Ψ) (hi : i + 1 ≤ a.index.natAbs) : chtV a i Ψ (pt 0) = chtV a (i+1) Ψ pole := by
  rw [src_lap hS hU (Nat.succ_ne_zero i), cht_zero (by omega)]
  unfold clsV lapS shfV
  split_ifs with h
  · rw [hU.west, shift_lap]; congr 1; push_cast; ring
  · rw [hU.east, shift_lap]; congr 1; push_cast; ring

/-- The source of a copy is not the pole. -/
theorem src_ne_pole (hS : StemGood u a S l) (hU : Unfold u a S l Ψ) (hi : i ≤ a.index.natAbs) : chtV a i Ψ pole ≠ pole := fun h => by
  have h1 : outF a i Ψ (pt 0) = pole := by
    show chtV a i Ψ (exchange (pt 0)) = pole
    rw [N17_2Ends.exchange_pt_zero]; exact h
  have h2 : pt 0 ∈ closure half := by have := N7_3Fin.realPt_mem 0; unfold realPt at this; rwa [Complex.ofReal_zero] at this
  exact OnePoint.coe_ne_infty _ (cht_far hS hU hi h2 h1)

/-- **`PortPass`**: the bank passes the source of a later copy, before its end. -/
theorem port_pass (hS : StemGood u a S l) (hU : Unfold u a S l Ψ) (hi : i ≤ a.index.natAbs) (h0 : i ≠ 0) {Z : BankPair}
    (hB : ∀ j < i, BankAt K a j Ψ Z) {s : Side} (hf : (Z s).finish = pole) : ∃ T ∈ Ico (0 : ℝ) 1, (Z s).run T = chtV a i Ψ pole := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero h0
  have h1 := (hB j j.lt_succ_self s).1.2.1
  rw [cls_src hS hU hi] at h1
  obtain ⟨T, hT, e⟩ := h1
  refine ⟨T, ⟨hT.1, hT.2.lt_of_ne fun h => src_ne_pole hS hU hi ?_⟩, e⟩
  rw [← e, h]; exact hf

/-- **`StartStep` from the cases.** -/
theorem startStep_of (I : N68_1Fin.Inps) (h1 : SeamPass) (h2 : SeamGerm) (h3 : PortGerm) : StartStep := by
  intro K w u hK hw hu
  obtain ⟨z, hz⟩ := N60_1Fin.exists_dense
  filter_upwards [h1 K w u hK hw hu, h2 K w u hK hw hu, h3 K w u hK hw hu, startRight I K w u hK hw hu, bank_ctx I hK hw hu hz]
    with g g1 g2 g3 g4 g5 hgen l Ψ hS hU i hi s hB
  by_cases h0 : i = 0
  · cases s
    · obtain ⟨T, hT, e⟩ := g1 hgen l Ψ hS hU i hi _ h0 rfl
      exact ⟨T, hT, e, g2 hgen l Ψ hS hU i hi _ h0 rfl T hT e⟩
    · exact g4 hgen l Ψ hS hU i hi _ h0 rfl
  · obtain ⟨-, φ, B⟩ := g5 hgen s
    obtain ⟨T, hT, e⟩ := port_pass hS hU hi h0 hB B.finish
    exact ⟨T, hT, e, g3 hgen l Ψ hS hU i hi s h0 hB T hT e⟩

end IGBlueprint.Lib.N69_2Fin
