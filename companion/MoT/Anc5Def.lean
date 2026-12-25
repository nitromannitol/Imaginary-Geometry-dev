import MoT.Anc4Def

/-!
# Words for the statements of Section 5: half-neighbourhoods, gauges, the record of a chain

The gauges are those of Anc11Def (`Gauge.size`, `scaleOf`, `rescale`, `unitChart`, `unitChartC`). New: the half-area chart of a finite bead, and the
record of a chain. Domains, components, Riemann maps and boundary values as Borel functions: `S05M2Def.lean`, proved in `S05M2.lean`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.Anc

/-- `F⁻¹(W)` contains a half-disk about each point of the open set `I` of the real line: "the same access on that side". -/
def HalfNbhd (F : ℂ → ℂ) (W : Window) (I : Set ℝ) : Prop :=
  IsOpen I ∧ ∀ x ∈ I, ∃ r > 0, F '' (Metric.ball (x : ℂ) r ∩ points hWin) ⊆ points W

/-- `Ω` is a Jordan domain with boundary curve `c`. -/
structure IsJordan (Ω : Window) (c : Circle → ℂ) : Prop where
  cont : Continuous c
  inj : Function.Injective c
  conn : IsConnected (points Ω)
  bdd : Bornology.IsBounded (points Ω)
  front : frontier (points Ω) = range c

/-- The size of the half-disk (disk) of radius `a` in the chart, as a multiple of the whole area: the radius with half the area. -/
def halfScale (γ : ℝ) (h : HField) : ℝ := scaleOf (Gauge.area.size γ univ h) ⊤ (qArea γ h univ / 2)

/-- "For a doubly marked finite bead use half its total area to the left of zero." -/
def halfChart (γ : ℝ) (h : HField) : HField := rescale γ (halfScale γ h) 0 h

/-- The gauge of a bead of a chain: half the area if the area is finite, else area one (the single bead of a thick wedge). -/
def Gauged (γ : ℝ) (h : HField) : Prop :=
  if qArea γ h univ < ⊤ then qArea γ h (Metric.ball 0 1) = qArea γ h univ / 2 else qArea γ h (Metric.ball 0 1) = 1

/-- A fixed list of the rational numbers. -/
def ratSeq (n : ℕ) : ℝ := (TopologicalSpace.denseSeq ℚ n : ℚ)

/-- The rational number number `n` is positive and lies in the interval which the bead `i` occupies on the left bank. -/
def Holds (γ : ℝ) (r : RawChain HField) (i n : ℕ) : Prop :=
  0 < ratSeq n ∧ ENNReal.ofReal (ratSeq n) ∈ Ioo (prefixLen γ r .left i) (endLen γ r .left i)

/-- **The record of a chain**: "record the nonempty open intervals occupied on one bank in `[0,∞)`, retaining their length labels and the fields in
normalized charts. For example index by the first positive rational in each interval, putting a cemetery symbol in unused entries." Entry `n` is
the bead whose interval has the rational number `n` as its first one in the list; its label is the left end of the interval. -/
def IsRecord (γ : ℝ) (r : RawChain HField) : Prop :=
  ∀ n, (r n).isSome → Gauged γ (fieldAt r n) ∧ ENNReal.ofReal (lab r n) = prefixLen γ r .left n ∧ 0 ≤ lab r n ∧
    Holds γ r n n ∧ ∀ m < n, ¬ Holds γ r n m

end MoT.Anc
