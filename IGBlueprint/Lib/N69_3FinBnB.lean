import IGBlueprint.Lib.N69_3FinCpy
import IGBlueprint.Lib.N69_2FinPcs

/-!
# Node 69.3: `BankStep` is the step `BankStep` of 69.2

`extreme_way`: the extreme programs of a copy are its extreme walks. So the two steps have the same content, and only one of them has to be proved.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped Real

namespace IGBlueprint.Lib.N69_3Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N69_2Fin (stp_valid gap_ne lap_pole)

variable {K : ℝ} {w : Word} {u : ℂ} {g : HField} {l : ℝ}

/-- A good stem ends at a genuine landing. -/
theorem genuine_of (h : StemGood u (low K w u g) (stm K w u g) l) (hl : l ≠ 0) : lowerFirstGenuine K w u g := by
  show (stm K w u g).finish ≠ pole
  rw [h.finish]; exact fun e => hl (lap_pole e)

theorem lap_ne (h : StemGood u (low K w u g) (stm K w u g) l) : l ≠ 0 := by
  intro e
  have h1 := h.lap
  rw [e] at h1
  have h2 : (0:ℝ) < ((1 - (low K w u g).index : ℤ) : ℝ) := by push_cast; linarith [h1.1]
  have h3 : ((1 - (low K w u g).index : ℤ) : ℝ) < 1 := by push_cast; linarith [h1.2]
  have h4 : (0:ℤ) < 1 - (low K w u g).index := by exact_mod_cast h2
  have h5 : 1 - (low K w u g).index < 1 := by exact_mod_cast h3
  omega

/-- **`BankStep` of 69.3 from `BankStep` of 69.2.** -/
theorem bankStep_of (h : N69_2Fin.BankStep) : BankStep := by
  intro D K w u hK hw hu _
  filter_upwards [h K w u hK hw hu] with g h1 l Ψ hS hU s i hi
  obtain ⟨h2, h3⟩ := h1 (genuine_of hS (lap_ne hS)) l Ψ hS hU i hi s
  refine ⟨h2, ?_⟩
  rw [extreme_way hK.1 rfl (stp_valid (i := i) hS.slit (N47_2Fin.outerSteps_valid K w) (gap_ne hS.slit.mid))]
  exact h3

end IGBlueprint.Lib.N69_3Fin
