import IGBlueprint.S65OriginalData
import IGBlueprint.S64TurnData
import IGBlueprint.S64RecordsData
import IGBlueprint.JoiningData
import IGBlueprint.S59SideData
import IGBlueprint.S62ChordsData
import IGBlueprint.Lib.N57_2FinPhi
import IGBlueprint.Lib.N60_4FinDefs
import IGBlueprint.Lib.N64_1FinDefs

/-!
# Node 65.2: the statement, and the steps

The definitions `genuineSheets`, `oldNativeSheets`, `parentWitness` (`S65OriginalData`) differ from ours; theirs count.

Inputs used: 35.3, 47.2, 59.1 (through the proof of 60.4), 64.4 (`Open64_4`; only the strict order of the numbers of the contacts), 65.1
(`Open65_1`; it is a clause of the statement). 42.2 is not used.

The proof. `L` is the lifted tip (`radialCoverTip`), `F_T` the lifted inverse chart at the fusion time `T`. A point of the cover with the logarithmic
coordinate `ζ` is `wp ζ = exchange (pt ζ)`, and `lapOf (wp ζ) = ζ/2π` for real `ζ`.
* `ArcStep` (plane): a simple arc in the closed disc off `0` with both ends on the circle turns less than once.
* `InclStep`: the inclusion of the intrinsic cover is `wp ζ ↦ wp (F_T (ζ + W_T) - W 0)`, the map `Ph` of 57.2.
* `NativeStep`: a real point `x` which a late comparison `c` has seen. The path up to `x` misses the slit of `c`, so the root of `c` is still
  accessible from `0`, and the turn from the opening to `x` is the angle on the side of the root on which `x` lies.
* `SheetStep`: a real point `y` on the lap. The arcs from `y` to the opening along the lap, in either direction, and then along the tail are
  simple. Their turns differ by one, so `y` is on the first sheet. The same for two points of the lap gives the order.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N65_2Fin

open IGBlueprint IGBlueprint.Lib
export IGBlueprint.Fusion (matchTime foot)
export IGBlueprint.Fusion (intrinsic rootedArm intrinsicMap beforeFoot forwardGap forwardMarks footRecord embeds inclusion lap nativeOn oldNativeSheets parentWitness genuineSheets)
export IGBlueprint (radialTarget)
export IGBlueprint.Candidate (represents)
export IGBlueprint.Lib.N47_2Fin (Open35_3)
export IGBlueprint (rootBanks)
export IGBlueprint.Fusion (before)
export IGBlueprint (radialComparisons)
export IGBlueprint.Fusion (old rPlus rMinus oneTurn)
export IGBlueprint.Fusion (Γ oldBanks oldLap lateSides)
export IGBlueprint.Lib.N64_1Fin (spot)

/-! ### The statement -/

section Rep

def upp (d : Fusion) := inclusion d ∘ (Fusion.side d).toRight

/-- **65.2**. -/
def Statement : Prop := ∀ (K : ℝ) (w : Word) (u : ℂ) (_hK : narrow K) (_hw : w.branching K) (_hu : u ∈ H),
    ∀ᵐ g ∂w.field K, genuineSheets (fusedAt K w g u)

/-- **64.4**. -/
def Open64_4 : Prop := ∀ (K : ℝ) (w : Word) (u : ℂ) (_hK : narrow K) (_hw : w.branching K) (_hu : u ∈ H),
    ∀ᵐ g ∂w.field K, footRecord (fusedAt K w g u)

/-- **65.1**. -/
def Open65_1 : Prop := ∀ (K : ℝ) (w : Word) (u : ℂ) (_hK : narrow K) (_hw : w.branching K) (_hu : u ∈ H),
    ∀ᵐ g ∂w.field K, let d := fusedAt K w g u
      ∀ e : Side, ∀ t ∈ (rootedArm d e).lapContacts ∩ Iio (beforeFoot d e),
        coverOut u (upp d ((rootedArm d e).run t)) ∈ range realPt → parentWitness d e t

end Rep

/-! ### The steps -/

section Steps

open IGBlueprint.Lib.N49_3Fin (Run)
open IGBlueprint.Lib.N23_1 (radialCoverTip)
open IGBlueprint.Lib.N57_2Fin (wp ph Ph)

/-- **A simple arc turns less than once** (plane). `P` is a logarithm along the arc. -/
def ArcStep : Prop := ∀ (P : ℝ → ℂ) (a b : ℝ), a ≤ b → ContinuousOn P (Icc a b) → (∀ t ∈ Icc a b, 0 ≤ (P t).im) →
  InjOn (fun t => Complex.exp (Complex.I * P t)) (Icc a b) → (P a).im = 0 → (P b).im = 0 → |(P b).re - (P a).re| < 2 * π

/-- The facts on the fusion. -/
structure Good (d : Fusion) : Prop where
  pos : d.u ∈ H
  run : Run d.a (Fusion.r d)
  start : (Fusion.r d).W 0 = 2 * d.u.arg
  time : 0 < Fusion.time d
  marked : Fusion.marked d
  inj : InjOn (Fusion.chart d) (closure half)
  inner : (Fusion.past d).finish ∈ half
  turn : ∃ p < Fusion.time d, (Fusion.r d).tip p = (Fusion.r d).tip (Fusion.time d) ∧ rMinus d = spot d p ∧ rPlus d = spot d (Fusion.time d) ∧
    radialCoverTip (Fusion.r d).W (Fusion.time d) = radialCoverTip (Fusion.r d).W p + (Fusion.side d).sign * (2 * π)

/-- **The inclusion in the logarithmic coordinate** (deterministic). -/
def InclStep : Prop := ∀ d : Fusion, Good d → embeds d (Ph (Fusion.r d).W (Fusion.time d)) ∧
  ∀ F, embeds d F → EqOn F (Ph (Fusion.r d).W (Fusion.time d)) (closure half)

/-- **Real points seen by a late comparison** (deterministic). -/
def NativeStep : Prop := ∀ (d : Fusion) (c : Candidate) (r : ℝ≥0), Good d → N60_4Fin.Fused d → N60_3Fin.Late d c r →
  ∀ x ∈ (coverTrace d.u ((Fusion.r d).arc r)).trace, coverOut d.u x ∈ range realPt → nativeOn d c x

/-- **Real points of the lap** (deterministic). -/
def SheetStep : Prop := ∀ (d : Fusion) (I T : Curve), Good d → N60_4Fin.Fused d → oldLap d (Fusion.side d) I T →
  (∀ t ∈ Ioo (0 : ℝ) 1, InjOn (coverDisk d.u) ((oldBanks d (Fusion.side d)).part t 1).trace) →
  let G : ℝ → ℂ := fun w => ph (Fusion.r d).W (Fusion.time d) ((Fusion.side d).sign * (2 * π * w) : ℝ)
  (∀ w ∈ Ioo (-1 : ℝ) 0, (G w).im = 0 → (Fusion.side d).sign * (G w).re ∈ Ioo 0 (2 * π)) ∧
    ∀ w ∈ Ioo (-1 : ℝ) 0, ∀ w' ∈ Ioo (-1 : ℝ) 0, w' < w → (G w).im = 0 → (G w').im = 0 →
      (Fusion.side d).sign * (G w').re < (Fusion.side d).sign * (G w).re

end Steps

end IGBlueprint.Lib.N65_2Fin
