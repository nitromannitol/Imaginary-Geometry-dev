import IGBlueprint.S64CellData
import IGBlueprint.Lib.N64_1FinDefs
import IGBlueprint.Lib.N58_1FinDefs
import IGBlueprint.Lib.N57_2FinDefs
import IGBlueprint.Lib.N51_1FinTreBdy

/-!
# Node 64.2: the statement, and the steps

Only one listed input is used: 35.3 (`Open35_3`).

The steps. `d` is the frame, `D` the fusion of the target `u`, `A` the branch to `e` up to the entrance of the cell `C` of `u`, `F` the chart
of the cell, `b` its word, `h` its field, `q` the place of the target in it, `E` the fusion of `q` for `b`, `h`.
* `FactStep` (random): what is used of the paths, for one word, one boundary target and one interior target (`Amb`).
* `BandStep`, `MissStep` (random): the band of the frame, and the target is off it.
* `CellStep` (random): a measurable choice of the chart of the cell, such that the pair of its word and its field is conditionally a word with
  its field, given the two walks (`Picks`).
* `MeasStep`: the equations between `D` and `E` hold on null-measurable events.
* `CutStep`, `SideStep`, `TailStep` (deterministic): the past, the force side, the branch after the fusion.
* `WitStep` (deterministic): for a witness the target is in a cell.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N64_2Fin

open IGBlueprint IGBlueprint.Lib
export IGBlueprint.TargetFrame (X entered)
export IGBlueprint.TargetFrame (reduces reduction)
export IGBlueprint (radialTarget interiorTarget)
export IGBlueprint (targetBranch)
export IGBlueprint.Lib.N36_2Fin (Open35_3)
export IGBlueprint.Fusion (witness)
export IGBlueprint (jointGraph)
export IGBlueprint.RoundCell (drawn)
export IGBlueprint.Fusion (inRoot)

/-! ### The statement -/

section Rep

/-- **64.2**. It is false: `Lib/N64_2FinRef.lean`. -/
def Statement : Prop := ∀ (K : ℝ) (w : Word) (u : ℂ) (_hK : narrow K)
    (_hw : w.branching K) (_hu : u ∈ H),
    (∀ e ∈ frontier half \ {pt 0}, ∀ᵐ g ∂w.field K,
      reduction (TargetFrame.mk K w e g) u) ∧
    ∀ E : BoundaryList, E.original → ∀ᵐ g ∂w.field K,
      ∃ i, let d := TargetFrame.mk K w (E i) g
           witness (fusedAt K w g u) (E i) ∧ reduction d u ∧
           ∃ C, d.surrounds C u

/-- The word in the frame of the target `e`. -/
def wordAt (K : ℝ) (w : Word) (e : Sph) : Word := if e = pole then w else w.retarget K (value e).re

/-- **64.2, corrected**: in the first clause the word in the frame of the target is not filling. Otherwise the two walks are the two boundary
rays, there is one cell, the whole disc, and no walk has the piece in the open half-plane which `RoundCell.pins` asks for. -/
def Fixed : Prop := ∀ (K : ℝ) (w : Word) (u : ℂ) (_hK : narrow K)
    (_hw : w.branching K) (_hu : u ∈ H),
    (∀ e ∈ frontier half \ {pt 0}, ¬ (wordAt K w e).filling K → ∀ᵐ g ∂w.field K,
      reduction (TargetFrame.mk K w e g) u) ∧
    ∀ E : BoundaryList, E.original → ∀ᵐ g ∂w.field K,
      ∃ i, let d := TargetFrame.mk K w (E i) g
           witness (fusedAt K w g u) (E i) ∧ reduction d u ∧
           ∃ C, d.surrounds C u

end Rep

/-! ### The paths -/

section Paths

open IGBlueprint.Lib.N49_3Fin (Run)
open IGBlueprint.Lib.N23_1 (radialCoverTip)

/-- What is used of the branch `T` to the boundary point `e` and of the branch to the interior point `u`, for one field. -/
structure Amb (K : ℝ) (w : Word) (e : Sph) (u : ℂ) (g : HField) (T : Curve) : Prop where
  hu : u ∈ H
  he : e ∈ frontier half
  run : Run (w.circular K u) (radialTarget K w u g)
  w0 : (radialTarget K w u g).W 0 = 2 * u.arg
  cut : N51_1Fin.Tre.Cut (targetBranch K w (pt u) g) (Fusion.past (fusedAt K w g u)) u
  root : inRoot (fusedAt K w g u)
  hgt : boundaryValue (Fusion.unsigned (fusedAt K w g u)) univ ((Fusion.side (fusedAt K w g u)).rootHeight K)
  dbl : ∃ p < Fusion.time (fusedAt K w g u), (radialTarget K w u g).tip p = (radialTarget K w u g).tip (Fusion.time (fusedAt K w g u))
  turn : ∀ p < Fusion.time (fusedAt K w g u), (radialTarget K w u g).tip p = (radialTarget K w u g).tip (Fusion.time (fusedAt K w g u)) →
    radialCoverTip (radialTarget K w u g).W (Fusion.time (fusedAt K w g u)) =
      radialCoverTip (radialTarget K w u g).W p + (Fusion.side (fusedAt K w g u)).sign * (2 * π)
  split : T.toSplit half e (pt u) = (targetBranch K w (pt u) g).toSplit half e (pt u)
  runs : N51_1Fin.Tre.Runs T e
  start : T.start = pt 0
  sub : T.trace ⊆ closure half
  rtr : (N49_2Fin.rootBranch K (Fusion.side (fusedAt K w g u)) 0 (pt Complex.I) (Fusion.unsigned (fusedAt K w g u))).trace ⊆ closure half

/-- What is used of the chord in the cell: also that it visits the whole boundary, and that the past of the fusion ends before the end of the
chord. -/
def Inn (K : ℝ) (b : Word) (q : ℂ) (h : HField) : Prop :=
  Amb K b pole q h (jointGraph ((K, b), h)) ∧ frontier half ⊆ (jointGraph ((K, b), h)).trace ∧
    ∃ t ∈ Ico (0:ℝ) 1, (jointGraph ((K, b), h)).part 0 t = Fusion.past (fusedAt K b h q)

/-- **The facts on the paths.** -/
def FactStep : Prop := Open35_3 → ∀ (K : ℝ) (w : Word), narrow K → w.branching K → ∀ u ∈ H,
  (∀ e ∈ frontier half, e ≠ pt 0 → ∀ᵐ g ∂w.field K, Amb K w e u g (targetBranch K w e g)) ∧ (w.filling K → ∀ᵐ g ∂w.field K, Inn K w u g)

end Paths

/-! ### The band and the cell -/

section Cells

/-- The band of the frame. -/
def Banded (d : TargetFrame) : Prop := d.Z.bandLaw d.K d.Y ∧ d.Y.map d.toParent = X d

/-- **The band of the frame** (from 15.1). -/
def BandStep : Prop := ∀ (K : ℝ) (w : Word) (e : Sph), narrow K → w.branching K → e ∈ frontier half → e ≠ pt 0 →
  ∀ᵐ g ∂w.field K, Banded (TargetFrame.mk K w e g)

/-- **The target is off the band.** -/
def MissStep : Prop := ∀ (K : ℝ) (w : Word) (e : Sph) (u : ℂ), narrow K → w.branching K → e ∈ frontier half → e ≠ pt 0 → u ∈ H →
  ∀ᵐ g ∂w.field K, let d := TargetFrame.mk K w e g
    pt u ∉ (X d).trace ∪ d.ambient.rim ∧ pt u ∉ d.toParent '' d.Z.rim

/-- What is used of the chart of the cell, for one field. -/
structure Celled (d : TargetFrame) (C : Chamber) (D₀ : RoundCell) : Prop where
  data : d.data C D₀
  fill : (D₀.b.innerWord d.K).filling d.K
  crit : d.w.returnRange d.K → criticalDisk d.K D₀
  drawn : drawn D₀ d.K Complex.I C d.Y d.h

/-- A measurable choice of the chart of the cell around `u`. `cond`: an event which is null-measurable, and which holds when the word, the place
of the target and the field of the cell are typical, holds almost surely. -/
structure Picks (K : ℝ) (w : Word) (e : Sph) (u : ℂ) (D₀ : HField → RoundCell) : Prop where
  cell : ∀ᵐ g ∂w.field K, let d := TargetFrame.mk K w e g
    ∀ C, d.surrounds C u → Celled d C (D₀ g)
  word : AEMeasurable (fun g => (D₀ g).b.innerWord K) (w.field K)
  place : AEMeasurable (fun g => (TargetFrame.mk K w e g).relative (D₀ g) u) (w.field K)
  fld : AEMeasurable (fun g => (TargetFrame.mk K w e g).gapField (D₀ g)) (w.field K)
  chart : ∀ x ∈ closure half, AEMeasurable (fun g => (TargetFrame.mk K w e g).toCell (D₀ g) x) (w.field K)
  occ : NullMeasurableSet {g | ∃ C, (TargetFrame.mk K w e g).surrounds C u} (w.field K)
  cond : ∀ (R : Word → ℂ → HField → Prop) (T : Set HField), (∀ b q, b.filling K → q ∈ H → ∀ᵐ h ∂b.field K, R b q h) →
    NullMeasurableSet T (w.field K) →
    (∀ᵐ g ∂w.field K, let d := TargetFrame.mk K w e g
      (∃ C, d.surrounds C u) → R ((D₀ g).b.innerWord K) (d.relative (D₀ g) u) (d.gapField (D₀ g)) → g ∈ T) →
    ∀ᵐ g ∂w.field K, (∃ C, (TargetFrame.mk K w e g).surrounds C u) → g ∈ T

/-- **The cell of the target and its field, given the two walks** (the first paper, Theorem 1.4). -/
def CellStep : Prop := ∀ (K : ℝ) (w : Word) (e : Sph) (u : ℂ), narrow K → w.branching K → e ∈ frontier half → e ≠ pt 0 → u ∈ H →
  ¬ (wordAt K w e).filling K → ∃ D₀, Picks K w e u D₀

end Cells

/-! ### The equations -/

section Eqs

/-- The branch to `e` up to the entrance of the cell. -/
def lead (d : TargetFrame) (D₀ : RoundCell) := (X d).through {d.toCell D₀ (pt 0)}

/-- The fusion in the cell. -/
def inner (d : TargetFrame) (D₀ : RoundCell) (u : ℂ) := fusedAt d.K (D₀.b.innerWord d.K) (d.gapField D₀) (d.relative D₀ u)

/-- The equations between the fusion in the half-plane and the fusion in the cell. -/
def Eqs (d : TargetFrame) (D₀ : RoundCell) (u : ℂ) : Prop :=
  let F := d.toCell D₀
  let D := fusedAt d.K d.w d.g u
  let E := inner d D₀ u
  ((Fusion.past E).trace ⊆ closure half ∧ (Fusion.past E).start = pt 0) ∧ Fusion.past D = (lead d D₀).join ((Fusion.past E).map F) ∧ (Fusion.past D).Prefix (X d) ∧ Fusion.side D = Fusion.side E ∧
  interiorTarget d.K d.w u d.g = (lead d D₀).join ((interiorTarget d.K E.w E.u E.g).map F)

/-- **The equations hold on a null-measurable event.** -/
def MeasStep : Prop := Open35_3 → ∀ (K : ℝ) (w : Word) (e : Sph) (u : ℂ) (D₀ : HField → RoundCell), narrow K → w.branching K →
  e ∈ frontier half → e ≠ pt 0 → u ∈ H → Picks K w e u D₀ →
    NullMeasurableSet {g | let d := TargetFrame.mk K w e g
      (∃ C, d.surrounds C u) → Eqs d (D₀ g) u} (w.field K)

/-- What is given for the deterministic steps. -/
structure Setup (d : TargetFrame) (C : Chamber) (D₀ : RoundCell) (u : ℂ) : Prop where
  hK : narrow d.K
  he : d.e ∈ frontier half
  he0 : d.e ≠ pt 0
  hw : d.w.branching d.K
  band : Banded d
  miss : pt u ∉ (X d).trace ∪ d.ambient.rim
  sur : d.surrounds C u
  cell : Celled d C D₀
  out : Amb d.K d.w d.e u d.g (X d)
  inn : Inn d.K (D₀.b.innerWord d.K) (d.relative D₀ u) (d.gapField D₀)

/-- The static part of the reduction: it needs no fact on the inner fusion. -/
def FrameStep : Prop := ∀ (d : TargetFrame) (C : Chamber) (D₀ : RoundCell) (u : ℂ), narrow d.K → d.e ∈ frontier half → d.e ≠ pt 0 → u ∈ H →
  Banded d → d.surrounds C u → Celled d C D₀ →
    d.toCell D₀ (pt 0) = d.toParent C.enter ∧ d.relative D₀ u ∈ H ∧ d.toCell D₀ (pt (d.relative D₀ u)) = pt u ∧
    StripChart (d.toCell D₀) (d.toParent '' C.U) (entered d C).finish (d.toParent C.leave)

/-- **The past of the target** (deterministic). -/
def CutStep : Prop := ∀ d C D₀ u, Setup d C D₀ u →
  Fusion.past (fusedAt d.K d.w d.g u) = (lead d D₀).join ((Fusion.past (inner d D₀ u)).map (d.toCell D₀)) ∧ (Fusion.past (fusedAt d.K d.w d.g u)).Prefix (X d)

/-- **The force side** (deterministic). -/
def SideStep : Prop := ∀ d C D₀ u, Setup d C D₀ u →
  Fusion.past (fusedAt d.K d.w d.g u) = (lead d D₀).join ((Fusion.past (inner d D₀ u)).map (d.toCell D₀)) →
    Fusion.side (fusedAt d.K d.w d.g u) = Fusion.side (inner d D₀ u)

/-- **The branch after the fusion** (deterministic). -/
def TailStep : Prop := ∀ d C D₀ u, Setup d C D₀ u →
  Fusion.past (fusedAt d.K d.w d.g u) = (lead d D₀).join ((Fusion.past (inner d D₀ u)).map (d.toCell D₀)) →
    Fusion.side (fusedAt d.K d.w d.g u) = Fusion.side (inner d D₀ u) →
      interiorTarget d.K d.w u d.g = (lead d D₀).join ((interiorTarget d.K (inner d D₀ u).w (inner d D₀ u).u (inner d D₀ u).g).map (d.toCell D₀))

/-- **From the equation of the pasts to the cells** (deterministic). -/
def CellEqStep : Prop := ∀ d C D₀ u, narrow d.K → d.e ∈ frontier half → d.e ≠ pt 0 → Banded d → d.surrounds C u → Celled d C D₀ →
  Amb d.K d.w d.e u d.g (X d) → (Fusion.past (inner d D₀ u)).trace ⊆ closure half ∧ (Fusion.past (inner d D₀ u)).start = pt 0 →
  Fusion.past (fusedAt d.K d.w d.g u) = (lead d D₀).join ((Fusion.past (inner d D₀ u)).map (d.toCell D₀)) → (Fusion.past (fusedAt d.K d.w d.g u)).Prefix (X d) →
    Fusion.cell (fusedAt d.K d.w d.g u) = d.toCell D₀ '' Fusion.cell (inner d D₀ u) ∧ (lead d D₀).StrictPrefix (Fusion.past (fusedAt d.K d.w d.g u))

/-- **When the past is a beginning of the branch, the target lies in a cell** (deterministic). -/
def WitStep : Prop := ∀ (d : TargetFrame) (u : ℂ), d.e ∈ frontier half → d.e ≠ pt 0 → Banded d → Amb d.K d.w d.e u d.g (X d) →
  pt u ∉ d.toParent '' d.Z.rim → (Fusion.past (fusedAt d.K d.w d.g u)).Prefix (X d) → ∃ C, d.surrounds C u

end Eqs

end IGBlueprint.Lib.N64_2Fin
