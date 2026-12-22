import IGBlueprint.Lib.N27_4PocketCut
import IGBlueprint.Lib.N27_4CapAngle
import IGBlueprint.Lib.N27_4_ChartPrefix
import IGBlueprint.Lib.N4_6Kernel

/-!
# Node 27.4: the data of one cut in the pocket of the held receiver

Definitions only. `HeldPocket` collects the facts about the held receiver `A`, the incoming stage
`B` and the stage `Q` of `B` in the pocket. A cut at the time `r` of `Q` has the scale `cutScale`,
the map `cutMap` of the closed half plane onto the closed remaining pocket, and its argument `cutArg`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N27_4

open IGBlueprint IGBlueprint.Lib InteractingSLE

/-- A proper simple stage that stays in the open half plane. -/
def InnerStage (S : Stage) : Prop :=
  S.generated ∧ Continuous S.W ∧ S.W 0 = 0 ∧ S.life = ⊤ ∧
    S.path.Simple ∧ halfChord S.path ∧ MapsTo S.path.run (Ioo 0 1) half

/-- The receiver `A` is held, `p` is its pocket on side `e`, and `Q` is the incoming stage `B` read
in this pocket. The force point of `Q` starts at the root on the side of the receiver. -/
structure HeldPocket (k b : ℝ) (e : Side) (p : Pocket) (A B Q : Stage) : Prop where
  receiver : InnerStage A
  incoming : InnerStage B
  chord : p.ofChord A.path
  side : p.side = e
  first : p.first = 0
  last : p.last = 1
  follows : p.follows B.path
  branch : p.branch B.path = Q.path
  gen : Q.generated
  cont : Continuous Q.W
  zero : Q.W 0 = 0
  life : Q.life = ⊤
  simple : SimpleStage Q
  path_simple : Q.path.Simple
  path_chord : halfChord Q.path
  /-- The branch meets the real line only on the side of the receiver. -/
  hits : ∀ t : ℝ≥0, 0 < t → (Q.η t).im = 0 → 0 < e.opp.sign * (Q.η t).re
  sle : ∃ β : ℝ≥0 → ℝ, IsIntegratedSLEPath k (Word.one e.opp 0 b).xL (Word.one e.opp 0 b).xR
    (Word.one e.opp 0 b).ρL (Word.one e.opp 0 b).ρR Q.W
    (fun i => Q.toDrive.left (Word.one e.opp 0 b) i)
    (fun i => Q.toDrive.right (Word.one e.opp 0 b) i) β Q.life

/-- Distance from the driver to the force point at the cut. -/
def cutScale (s : Side) (Q : Stage) (b : ℝ) (r : ℝ≥0) : ℝ :=
  s.sign * (((Q.reword (Word.one s 0 b) r).atSide s).getD 0 (0, 0)).1

/-- The map of the closed half plane onto the closed pocket that remains after the cut. -/
def cutMap (p : Pocket) (Q : Stage) (r : ℝ≥0) (ℓ : ℝ) (z : ℂ) : ℂ :=
  value (p.chart (Q.zipChart r (dilation ℓ (pt z))))

/-- The argument of the derivative of `cutMap`. -/
def cutArg (p : Pocket) (Q : Stage) (r : ℝ≥0) (ℓ : ℝ) (z : ℂ) : ℝ :=
  p.arg (Q.unzip r ((ℓ : ℂ) * z)) -
    (QuantumZipper.logDerivFwd Q.toDrive.realDriver r (Q.unzip r ((ℓ : ℂ) * z))).im

/-- The stage after the cut, with its force point at `±1`. Its path is the rescaled lifted future. -/
structure CutStage (s : Side) (b : ℝ) (Q : Stage) (r : ℝ≥0) (Qc : Stage) : Prop where
  gen : Qc.generated
  cont : Continuous Qc.W
  zero : Qc.W 0 = 0
  life : Qc.life = ⊤
  path : Qc.path = (Q.liftedFuture r).map (dilation (cutScale s Q b r)⁻¹)

/-- A visible curve: `c` is read from the path of `S` through `f`, from its time `s` on. -/
structure VisibleRead (f : ℂ → ℂ) (S : Stage) (s : ℝ≥0) (c : ℝ → ℂ) (τ : ℝ → ℝ) : Prop where
  mem : MapsTo c (Ioc 0 1) QuantumZipper.H
  cont : ContinuousOn c (Icc 0 1)
  clock_cont : ContinuousOn τ (Icc 0 1)
  clock_mono : StrictMonoOn τ (Icc 0 1)
  clock_mem : MapsTo τ (Icc 0 1) (Ioo 0 1)
  start : τ 0 = StrongMarkov.cl S s
  read : ∀ u ∈ Ioc (0 : ℝ) 1, pt (f (c u)) = S.path.run (τ u)

end IGBlueprint.Lib.N27_4
