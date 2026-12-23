import IGBlueprint.Lib.N62_7FinCrv
import IGBlueprint.Lib.N60_4FinSuf
import IGBlueprint.Lib.N47_2FinPieMea

/-!
# Node 63.1: the clock of a part of a curve
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped Real

namespace IGBlueprint.Lib.N63_1Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N60_4Fin (run_cont)
open IGBlueprint.Lib.N62_7Fin (exists_clocked)
open IGBlueprint.Lib.N47_2Fin (part_of)

local notation "I" => unitInterval

/-- The clock of a part, with its order. -/
theorem sub_clock (c : Curve) (u w : ℝ) : ∃ κ : ℝ → ℝ, κ 0 = 0 ∧ κ 1 = 1 ∧ SurjOn κ I I ∧ MapsTo κ I I ∧ MonotoneOn κ I ∧
    ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ 1 → (c.part u w).part (κ a) (κ b) = c.part (u + (w - u) * a) (u + (w - u) * b) := by
  obtain ⟨κ, hκ⟩ := exists_clocked (F := fun s => c.run (u + (w - u) * s)) ((run_cont c).comp (by fun_prop)).continuousOn
  refine ⟨κ, hκ.zero, hκ.one, hκ.surj, hκ.maps, hκ.mono, fun a b ha hab hb => ?_⟩
  have hs : Icc a b ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc ha hb
  refine (part_of (d := c.part u w) (G := fun s => c.run (u + (w - u) * s)) hab (hκ.cont.mono hs) (hκ.mono.mono hs) fun t ht => hκ.run t (hs ht)).trans ?_
  refine N1_2.ofFun_congr fun s _ => ?_
  show c.run _ = c.run _
  congr 1; ring


end IGBlueprint.Lib.N63_1Fin
