import IGBlueprint.Lib.N21_2FinPush
import IGBlueprint.Lib.N25_6WindowReadMeas
import IGBlueprint.Lib.N73_1FinSym
import IGBlueprint.S76WeldingData
import Mathlib

/-!
# 6.P9, part D: the clock of an ordered family of intervals with labels (09-marks 324 to 329). No probability.

The intervals `(a i, b i)` are disjoint, the labels `l i` increase with them, and the labels which occur are a lower part of a dense set `L`.
`clk t` is the supremum of the labels of the intervals which have ended by the time `t`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped NNReal ENNReal Classical

namespace MoT.S06P9

variable {ι : Type} {a b l : ι → ℝ≥0} {L : Set ℝ≥0}

variable (a b l L) in
structure Fam : Prop where
  lt : ∀ i, a i < b i
  sep : ∀ i j, a i < a j → b i ≤ a j
  lab : ∀ i j, a i < a j ↔ l i < l j
  dense : ∀ x y : ℝ≥0, x < y → ∃ z ∈ L, x < z ∧ z < y
  mem : ∀ i, l i ∈ L
  low : ∀ i, ∀ z ∈ L, z < l i → ∃ j, l j = z
  bdd : ∀ t, BddAbove {x | ∃ i, b i ≤ t ∧ x = l i}

variable (b l) in
/-- The supremum of the completed labels (zero if there are none). -/
def clk (t : ℝ≥0) : ℝ≥0 := sSup {x | ∃ i, b i ≤ t ∧ x = l i}

namespace Fam

variable (F : Fam a b l L)
include F

theorem le_clk {i : ι} {t : ℝ≥0} (h : b i ≤ t) : l i ≤ clk b l t := le_csSup (F.bdd t) ⟨i, h, rfl⟩

omit F in
theorem clk_le {t x : ℝ≥0} (h : ∀ i, b i ≤ t → l i ≤ x) : clk b l t ≤ x :=
  csSup_le' (by rintro _ ⟨i, hi, rfl⟩; exact h i hi)

theorem mono : Monotone (clk b l) := fun _ _ hst => clk_le fun _ hi => F.le_clk (hi.trans hst)

theorem lt_clk {x t : ℝ≥0} (h : x < clk b l t) : ∃ i, b i ≤ t ∧ x < l i := by
  by_contra! hn
  exact (clk_le hn).not_gt h

/-- An interval with a smaller label ends before the other begins. -/
theorem before {i j : ι} (h : l i < l j) : b i ≤ a j := F.sep i j ((F.lab i j).2 h)

theorem not_after {i j : ι} (h : a i ≤ a j) : l i ≤ l j := not_lt.1 fun hn => h.not_gt ((F.lab j i).2 hn)

theorem at_end (i : ι) : clk b l (b i) = l i := by
  refine le_antisymm (clk_le fun j hj => F.not_after ?_) (F.le_clk le_rfl)
  by_contra hn
  exact ((F.sep i j (not_le.1 hn)).trans_lt (F.lt j)).not_ge hj

theorem at_start (i : ι) : clk b l (a i) = l i := by
  refine le_antisymm ((F.mono (F.lt i).le).trans (F.at_end i).le) (le_of_forall_lt fun x hx => ?_)
  obtain ⟨z, hz, h1, h2⟩ := F.dense x _ hx
  obtain ⟨j, rfl⟩ := F.low i z hz h2
  exact h1.trans_le (F.le_clk (F.before h2))

theorem on_gap (i : ι) {t : ℝ≥0} (ht : t ∈ Icc (a i) (b i)) : clk b l t = l i :=
  le_antisymm ((F.mono ht.2).trans (F.at_end i).le) ((F.at_start i).ge.trans (F.mono ht.1))

theorem zero {s : ℝ≥0} (h : ∀ i, s ≤ a i) : clk b l s = 0 :=
  le_antisymm (clk_le fun i hi => absurd ((h i).trans_lt (F.lt i)) hi.not_gt) bot_le

theorem continuous : Continuous (clk b l) := by
  refine continuous_iff_continuousAt.2 fun t => tendsto_order.2 ⟨fun x hx => ?_, fun y hy => ?_⟩
  · obtain ⟨i, hi, hxi⟩ := F.lt_clk hx
    obtain ⟨z, hz, h1, h2⟩ := F.dense x _ hxi
    obtain ⟨j, rfl⟩ := F.low i z hz h2
    have h3 : b j < t := (F.before h2).trans_lt ((F.lt i).trans_le hi)
    filter_upwards [lt_mem_nhds h3] with s hs using h1.trans_le (F.le_clk hs.le)
  · obtain ⟨z, hz, h1, h2⟩ := F.dense _ y hy
    by_cases hj : ∃ j, l j = z
    · obtain ⟨j, rfl⟩ := hj
      have h3 : t < b j := by
        by_contra hn
        exact (F.le_clk (not_lt.1 hn)).not_gt h1
      filter_upwards [gt_mem_nhds h3] with s hs using ((F.mono hs.le).trans (F.at_end j).le).trans_lt h2
    · refine Eventually.of_forall fun s => (clk_le fun i _ => ?_).trans_lt h2
      by_contra hn
      exact hj (F.low i z hz (not_le.1 hn))

/-- Intervals which have ended by the time `t`: all with a label below `clk t`, and none with a label above it. -/
theorem ended {i : ι} {t : ℝ≥0} (h : l i < clk b l t) : b i ≤ t := by
  obtain ⟨j, hj, hij⟩ := F.lt_clk h
  exact (F.before hij).trans ((F.lt j).le.trans hj)

end Fam

end MoT.S06P9
