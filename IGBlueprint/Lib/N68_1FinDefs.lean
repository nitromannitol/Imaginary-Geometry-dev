import IGBlueprint.S64CellData
import IGBlueprint.Lib.N64_2FinDefs
import IGBlueprint.Lib.N64_5FinDefs
import IGBlueprint.Lib.N65_4FinDefs
import IGBlueprint.Lib.N67_1FinDefs
import IGBlueprint.Lib.N56_9FinArmTop
import IGBlueprint.Lib.N57_2FinCov

/-!
# Node 68.1: the statement in the wording of the shared main, and the steps

`Statement` is the 68.1 of the shared main (`S68OrderData.lean`, `WitnessStops`) over the Lib copies `N56_9Fin.stoppedArm`,
`N58_1Fin.witness`, `N64_2Fin.reduces`, `Fusion.past`.

The proof. `F` is the chart of the cell, `b` its word, `q` the place of the target in it. `Z` are the geometric banks of `u`, `Z'` those of `q`.
* The bank `Z s` is `Z' s`, mapped by the lift of `F`, and then a lift of the walk `d.ambient s` from the entrance of the cell to `0`.
* The inner bank runs along the shore after its stop. So the image of `Z s` after the image of the inner stop is the walk `d.ambient s` up to `0`.
* The bank has no designated visit before the image of the inner stop, and its first designated visit is not at a break. So the outer stop
  is the first
  designated point of the walk after the image of the inner stop. This is the last visited point of the shore.

The steps.
* `MainStep` (random): what is used of the outer banks, for one word and one target (`Gd`).
* `CellStep` (random): what is used of the cell, for one witness (`Cel`).
* `LastStep` (deterministic): the stops.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N68_1Fin

open IGBlueprint IGBlueprint.Lib
export IGBlueprint (radialTarget interiorTarget)
export IGBlueprint (targetBranch)
export IGBlueprint.Lib.N36_2Fin (Open35_3)
export IGBlueprint.Lib.N56_9Fin (fullLift properShape geometricBanks stoppedBank stopCandidates matchingAccess stoppedArm stoppingLaw)
export IGBlueprint.Fusion (witness)
export IGBlueprint.TargetFrame (X entered reduces)
open IGBlueprint.Lib.N57_2Fin (wp)

/-! ### The statement -/

section Rep

/-- `WitnessStops`. -/
def WitnessStops (d : TargetFrame) (u : ℂ) (_C : Chamber) (D₀ : RoundCell) :=
  let q := d.relative D₀ u
  let F := d.toCell D₀
  let h := d.gapField D₀
  let P := Fusion.past (fusedAt d.K d.w d.g u)
  let e := if d.e = pole then (0 : ℝ) else -d.p⁻¹
  ∀ s : Side,
    let A := stoppedArm d.K (D₀.b.innerWord d.K) q h s
    let B := stoppedArm d.K d.w u d.g s
    let Y := d.ambient s
    let S := {x : ℝ | realPt x ∈ exchange '' P.trace ∧
      if s = .right then max 0 e < x else x < min 0 e}
    ∃ p ∈ S, (if s = .right then IsLeast S p else IsGreatest S p) ∧
      B.finish = exchange (realPt p) ∧
      ∃ T : Curve, T.subarc Y ∧ B = (A.map F).join T

/-- **68.1** in the wording of the shared main. -/
def Statement : Prop := ∀ (K : ℝ) (w : Word) (u : ℂ) (e : Sph) (_hK : narrow K) (_hw : w.stoppedProfile K) (_hu : u ∈ H) (_he : e ∈ frontier half),
  ∀ᵐ g ∂w.field K, ∀ C D₀, let d : TargetFrame := ⟨K, w, e, g⟩
    witness (fusedAt K w g u) e → d.surrounds C u → reduces d u C D₀ → WitnessStops d u C D₀

end Rep

/-! ### What is used of the outer banks -/

section Outer

/-- The place `α` in the cover is on the sheet and over the shore where the bank `s` stops. -/
def Des (s : Side) (α : ℝ) : Prop := s.opp.sign * α ∈ Ioo 0 (2 * π)

/-- What is used of the banks of `u`, for one field. -/
structure Gd (K : ℝ) (w : Word) (u : ℂ) (g : HField) : Prop where
  shape : properShape K w u g (geometricBanks K w u g)
  stop : stoppingLaw K w u g
  /-- The designated visits belong to the path before the fusion. -/
  old' : ∀ s, ∀ t ∈ Ioo (0 : ℝ) 1, ∀ α : ℝ, (geometricBanks K w u g s).run t = wp α → Des s α → (∃ y ∈ s.opp.ray, coverIn u (wp α) = realPt y) →
    ∃ t ≤ Fusion.time (fusedAt K w g u), N57_2Fin.lc (Fusion.r (fusedAt K w g u)) t = α
  /-- A bank which comes to the line through the open half-plane does not land at a break. -/
  mark : ∀ s, ∀ t ∈ Ioo (0 : ℝ) 1, (∃ a ∈ Ico (0 : ℝ) t, ∀ r ∈ Ioo a t, (geometricBanks K w u g s).run r ∈ half) →
    ∀ y : ℝ, y ≠ 0 → coverIn u ((geometricBanks K w u g s).run t) = realPt y → y ∉ w.breaks
  /-- The path before the fusion ends in the open half-plane. -/
  inner : (Fusion.past (fusedAt K w g u)).finish ∈ half
  /-- The lift does not visit the closing. -/
  miss : ∀ x ∈ (fullLift K w u g).trace, coverIn u x ≠ pole

/-- **The outer banks** (from 35.3, 64.5, 65.2, 65.4, 67.1 and parts of 66.3). -/
def MainStep : Prop := Open35_3 → N64_5Fin.Statement → N65_2Fin.Statement → N56_9Fin.Used66_3 → N67_1Fin.BankMatch → N65_4Fin.RideStep → N56_9Fin.Open67_1 →
  ∀ (K : ℝ) (w : Word) (u : ℂ), narrow K → w.stoppedProfile K → u ∈ H → ∀ᵐ g ∂w.field K, Gd K w u g

end Outer

/-! ### What is used of the cell -/

section Cell

/-- What is used of the cell, for one field, in terms of the outer path. -/
structure Cel (d : TargetFrame) (D₀ : RoundCell) (u : ℂ) : Prop where
  /-- The lifted path is at the lifted entrance only once. -/
  once : let L := fullLift d.K d.w u d.g
    ∀ t ∈ unitInterval, ∀ r ∈ unitInterval, L.run t = L.run r → t = L.firstTime {x | coverIn u x = d.toCell D₀ (pt 0)} → r = t
  /-- On the shore `s.opp` of the cell there is a last visited point `v`, not at a break of the inner word. The bank `s` of `u` is over `v` at some time
  and is over this shore from then on up to the entrance. -/
  ride : ∀ s : Side, let F := d.toCell D₀
    let b := D₀.b.innerWord d.K
    let L := fullLift d.K d.w u d.g
    let Z := geometricBanks d.K d.w u d.g s
    ∃ v ∈ s.opp.ray, v ∉ b.breaks ∧ (∀ x ∈ s.opp.ray, realPt x ∈ (interiorTarget d.K b (d.relative D₀ u) (d.gapField D₀)).trace → |x| ≤ |v|) ∧
      ∃ t ∈ Icc 0 (Z.firstTime {L.run (L.firstTime {x | coverIn u x = F (pt 0)})}), coverIn u (Z.run t) = F (realPt v) ∧
        ∀ r ∈ Icc t (Z.firstTime {L.run (L.firstTime {x | coverIn u x = F (pt 0)})}), coverIn u (Z.run r) ∈ F '' closure s.opp.physicalRay
  /-- The path does not visit the exit of the cell. -/
  exit : d.toCell D₀ pole ∉ (interiorTarget d.K d.w u d.g).trace
  /-- The radial path of the target in the cell is in the closed disc and starts at the root. -/
  disc : let q := d.relative D₀ u
    let R := N56_9Fin.radialPath d.K (D₀.b.innerWord d.K) q (d.gapField D₀)
    R.trace ⊆ closure disc ∧ R.start = cpt (2 * q.arg)

/-- **The cell** (from 35.3, 67.1 and a part of 66.3). -/
def CellStep : Prop := Open35_3 → N56_9Fin.Used66_3 → N56_9Fin.Open67_1 →
  ∀ (K : ℝ) (w : Word) (u : ℂ) (e : Sph), narrow K → w.stoppedProfile K → u ∈ H → e ∈ frontier half → e ≠ pt 0 →
    ∀ᵐ g ∂w.field K, ∀ C D₀, let d : TargetFrame := ⟨K, w, e, g⟩
      d.surrounds C u → reduces d u C D₀ → Cel d D₀ u

/-- The two walks of the frame and the chord between them, for one field. -/
structure Fram (d : TargetFrame) : Prop where
  band : N64_2Fin.Banded d
  chord : halfChord (graphPath d.K d.v d.h)
  ord : frontierOrder (d.walks .left) (d.walks .right) ((graphPath d.K d.v d.h).map exchange)
  path : (graphPath d.K d.v d.h).map d.f = X d

/-- **The walks of the frame** (15.1). -/
def FrameStep : Prop := ∀ (K : ℝ) (w : Word) (e : Sph), narrow K → w.branching K → e ∈ frontier half → e ≠ pt 0 →
  ∀ᵐ g ∂w.field K, Fram ⟨K, w, e, g⟩

end Cell

/-! ### The stops -/

section Last

/-- What the deterministic step uses. -/
structure Sit (d : TargetFrame) (u : ℂ) (C : Chamber) (D₀ : RoundCell) : Prop where
  hK : narrow d.K
  hw : d.w.stoppedProfile d.K
  hu : u ∈ H
  he : d.e ∈ frontier half
  he0 : d.e ≠ pt 0
  gd : Gd d.K d.w u d.g
  run : N49_3Fin.Run (d.w.circular d.K u) (radialTarget d.K d.w u d.g)
  w0 : (radialTarget d.K d.w u d.g).W 0 = 2 * u.arg
  frame : Fram d
  wit : witness (fusedAt d.K d.w d.g u) d.e
  sur : d.surrounds C u
  red : reduces d u C D₀
  cel : Cel d D₀ u

/-- **The stops** (deterministic). -/
def LastStep : Prop := ∀ d u C D₀, Sit d u C D₀ → WitnessStops d u C D₀

end Last

end IGBlueprint.Lib.N68_1Fin
