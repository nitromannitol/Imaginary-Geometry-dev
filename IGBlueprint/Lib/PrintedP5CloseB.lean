import IGBlueprint.Lib.PrintedP5AssembleB
import IGBlueprint.Lib.PrintedP5HeightExists
import IGBlueprint.Lib.PrintedP5NorLine
import IGBlueprint.Lib.PrintedP5NorWhole
import IGBlueprint.Lib.PrintedP5B8Proof
import IGBlueprint.Lib.PrintedP5B9SplitMean
import IGBlueprint.Lib.PrintedP5B9Read
import IGBlueprint.Lib.PrintedP5B10ZeroLine

/-!
# IG IV, Theorem 1.7, part B: the core for two lines from the bank values

`PrintedP5AssembleB` proves the core for two lines from typed steps. Here the proofs of the steps are put in:

* the heights of the two lines: `exists_heights_of_banks`;
* the law with line 2 whole and line 1 up to a size: `nor_whole`;
* the law at a stopping time of line 1 given line 2: `nor_stopped_of_whole`;
* the split of the field at that time, and the reading on `q ≤ T` from it: `split_stopped`, `read_stopped_of_split`;
* the law with one line whole, and the reading on `T = 0`: `nor_line`, `read_zero_of_line`.

`offPairCore_of_banks` has one hypothesis besides those of the printed theorem: `RayBanksStmt`, the values of the mean
of a stopped ray at its banks. `PrintedP5Law` proves it.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.PrintedP5

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N28_2Fin IGBlueprint.Lib.N28_4Fin

namespace PrintedP5CloseB

/-- The values at the banks: in every background of the core, for every plane version of the rays, the mean of a stopped
ray has at the banks of the ray the values of the plane ray. -/
def RayBanksStmt : Prop :=
  ∀ {b : Background} {p : Seed} (_ : offCoreFits b p) (hp : p.good) (hk : p.q < 4) (hG : PlaneGraph (sd p.q))
    (F : WPField (sd p.q).r → PlaneRay), PlaneVersion (sd p.q) F → RayBanks b p ⟨hp.1, hk⟩ hG F

/-- Two lines of one field have a common pair of heights, given the bank values of the stopped rays. -/
theorem heights_of_banks (h3 : RayBanksStmt) : PrintedP5AssembleB.ExistsHeightsStmt := by
  intro b p hb hp hk h0 u₁ u₂ hu₁ hu₂ v₁ v₂ F₁ F₂ hF₁ hF₂
  exact exists_heights_of_banks hb hp hk (h3 hb hp hk) h0 hu₁ hu₂ hF₁ hF₂

/-- **The core for two lines**, in a proper domain and in the plane with the field known modulo `2πχ`, given the bank
values of the stopped rays. -/
theorem offPairCore_of_banks (h3 : RayBanksStmt)
    {b : Background} {p : Seed} (hb : offCoreFits b p) (hp : p.good) (hk : p.q < 4)
    (h0 : 0 ∈ points b.U) {u₁ u₂ : ℂ} (hu₁ : Complex.exp u₁ ∈ points b.U) (hu₂ : Complex.exp u₂ ∈ points b.U)
    (v₁ v₂ : ℝ) : OffPairCore b p u₁ u₂ v₁ v₂ :=
  PrintedP5AssembleB.offPairCore_of_steps (heights_of_banks h3)
    (PrintedP5AssembleB.nor_stopped_of @nor_whole @nor_stopped_of_whole)
    (PrintedP5AssembleB.read_stopped_of @split_stopped @read_stopped_of_split)
    (PrintedP5AssembleB.read_zero_of @nor_line @read_zero_of_line) hb hp hk h0 hu₁ hu₂ v₁ v₂

end PrintedP5CloseB

end IGBlueprint.PrintedP5
