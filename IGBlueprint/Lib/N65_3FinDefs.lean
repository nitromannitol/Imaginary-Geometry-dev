import IGBlueprint.S65OriginalData
import IGBlueprint.JoiningData
import IGBlueprint.Lib.N65_2FinDefs
import IGBlueprint.Lib.N61_2FinDefs
import IGBlueprint.HalfRays
import IGBlueprint.LensFields

/-!
# Node 65.3: the statement, and the steps

The definition `originalPassages` (`S65OriginalData`) differs from ours and is stronger; theirs counts. At each of the two points `rPlus`,
`q` one listed interior ray follows the new bank into the point and the old bank out of it, and the outgoing piece lies in one flow stage of
the original stopped word of a comparison.

The steps.
* `InteriorStep` (deterministic): the two points are in the open half-plane.
* `TailStep`: short pieces of the old bank behind the point are in one flow stage of a comparison.
* `CrossStep .left`, `CrossStep .right`: a listed ray crosses the point.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N65_3Fin

open IGBlueprint IGBlueprint.Lib
export IGBlueprint.Fusion (ahead newPart)
export IGBlueprint.Fusion (back retained joined changed oldWords glue originalSteps originalField originalPassages)
export IGBlueprint (radialTarget)
export IGBlueprint.Candidate (represents)
export IGBlueprint.Lib.N47_2Fin (Open35_3)
export IGBlueprint.Lib.N56_9Fin (fullLift)
export IGBlueprint.Fusion (before)
export IGBlueprint (radialComparisons)
export IGBlueprint.Fusion (old rPlus rMinus oneTurn)
export IGBlueprint.Fusion (Γ oldBanks oldLap)
export IGBlueprint.Fusion (intrinsic rootedArm intrinsicMap beforeFoot footRecord embeds inclusion lap)
export IGBlueprint.Fusion (matchTime foot)
export IGBlueprint.Lib.N65_2Fin (upp)

/-! ### The statement -/

section Rep

/-- `Fusion.T`, `Z`, `q`, `back`, `ahead`, `newPart`, `retained`, `joined`, `changed`. -/
def tl (d : Fusion) := (oldBanks d (Fusion.side d)).after (lap d)

def oppBank (d : Fusion) := oldBanks d (Fusion.side d).opp

def joint (d : Fusion) := upp d (foot d)

/-- `Fusion.X`, `Fusion.Y`. -/
def liftX (d : Fusion) := fullLift d.K d.w d.u d.g

def liftY (d : Fusion) := fullLift d.K ((Fusion.side d).rootWord d.K) Complex.I (rootSigned d.K 0 (Fusion.unsigned d))

/-- **64.5**. -/
def Open64_5 : Prop := ∀ (K : ℝ) (w : Word) (u : ℂ) (_hK : narrow K) (_hw : w.branching K) (_hu : u ∈ H),
    ∀ᵐ g ∂w.field K, glue (fusedAt K w g u)

/-- **65.3**. -/
def Statement : Prop := ∀ (K : ℝ) (w : Word) (u : ℂ) (_hK : narrow K) (_hw : w.branching K) (_hu : u ∈ H),
    ∀ᵐ g ∂w.field K, originalPassages (fusedAt K w g u)

end Rep

/-! ### The steps -/

section Steps

/-- The physical colour of the bank with the relative label `e`. -/
abbrev col (d : Fusion) (e : Side) : Side := (Fusion.side d).orient e

/-- The point on the bank `e`, and the old bank behind it. -/
def spotOf (d : Fusion) (e : Side) := e.select (rPlus d) (joint d)

def rest (d : Fusion) (e : Side) : Curve := e.select (oppBank d) (retained d)

/-- The listed ray `i` of the colour `s` in the original field. -/
def lray (d : Fusion) (s : Side) (i : ℕ) : Passage :=
  Passage.ray hWin (planeList i) (halfRay (dual d.K) s.θ (originalSteps d) (planeList i) (originalField d)) (dual d.K) s.θ

/-- The passage `R` is a simple path with its secants on `[α, γ]`. -/
def Track (R : Passage) (α γ : ℝ) : Prop :=
  Icc α γ ⊆ R.I ∧ ContinuousOn R.pos (Icc α γ) ∧ InjOn R.pos (Icc α γ) ∧ liftedSecants (Icc α γ) R.pos R.arg

/-- The curve `A` is in one flow stage of the word of colour `s` from the tip of a comparison before the fusion. -/
def Staged (d : Fusion) (s : Side) (A : Curve) : Prop :=
  ∃ c ∈ radialComparisons d.K d.w d.u, c.valid d.K d.w ∧ before d c ∧
    let k := dual d.K
    let L := c.slit d.K d.w d.g
    let a := foreverTurn s.θ s
    let run := Outward.atStage k (L.stepMean k) [a] L.state.h
    ∃ n : ℕ, let r := run n
      r.index = 0 ∧ r.state.runs k s.θ ∧ run (n+1) = r.flow k a ∧
      A.subarc (c.front d.K d.w d.g s) ∧
      A.subarc (((run (n+1)).state.past.after r.state.past).map (c.outward ∘ L.state.chart))

/-- **The two points are in the open half-plane.** The fusion lands inside by 61.2. -/
def InteriorStep : Prop := ∀ d : Fusion, d.u ∈ H → glue d → (Fusion.past d).finish ∈ half → ∀ e, coverOut d.u (spotOf d e) ∈ half

/-- The intrinsic banks are simple curves of the closed half-plane from the seed to the opening. -/
def Rooted (d : Fusion) : Prop := ∀ s, (intrinsic d s).Simple ∧ (intrinsic d s).start = pt 0 ∧ (intrinsic d s).finish = pole ∧
  (intrinsic d s).trace ⊆ closure half

/-- **The intrinsic banks are rooted**, by 57.2. -/
def RootStep : Prop := Open35_3 → N57_2Fin.Statement → ∀ (K : ℝ) (w : Word) (u : ℂ), narrow K → w.branching K → u ∈ H →
  ∀ᵐ g ∂w.field K, Rooted (fusedAt K w g u)

/-- **The curves fit**: the new part is simple and ends at the point, the old bank starts there and is injective below the cover near the point. -/
structure Fits (d : Fusion) (e : Side) : Prop where
  new : (newPart d e).Simple
  fin : (newPart d e).finish = spotOf d e
  start : (rest d e).start = spotOf d e
  simple : (rest d e).Simple
  off : ∀ t ∈ Ioc (0 : ℝ) 1, (newPart d e).run t ≠ pt 0
  off' : pt 0 ∉ (rest d e).trace
  inj : ∃ r ∈ Ioo (0 : ℝ) 1, InjOn (coverOut d.u ∘ (rest d e).run) (Icc 0 r)

def FitStep : Prop := ∀ d : Fusion, d.u ∈ H → glue d → Rooted d → ∀ e, Fits d e

/-- **Short pieces of the old bank behind the point are in one flow stage of a comparison.** -/
def TailStep : Prop := N47_2Fin.Statement → ∀ (K : ℝ) (w : Word) (u : ℂ), narrow K → w.branching K → u ∈ H →
  ∀ᵐ g ∂w.field K, let d := fusedAt K w g u
    glue d → (∀ e, Fits d e) → (∀ e, coverOut u (spotOf d e) ∈ half) → ∀ e, ∀ r ∈ Ioo (0 : ℝ) 1, ∃ a b, 0 < a ∧ a < b ∧ b ≤ r ∧
      Staged d (col d e) (((rest d e).part a b).map (coverOut u))

/-- A listed ray crosses the point of the bank `e`. -/
def Crosses (d : Fusion) (e : Side) : Prop :=
  ∃ i, planeList i ∈ H ∧ let R := lray d (col d e) i
    ∃ α β γ : ℝ, α < β ∧ β < γ ∧ Track R α γ ∧
      ∃ p ∈ Ioo (0 : ℝ) 1, ∃ r ∈ Ioo (0 : ℝ) 1,
        ((newPart d e).part p 1).map (coverOut d.u) = R.piece α β ∧ ((rest d e).part 0 r).map (coverOut d.u) = R.piece β γ

/-- **A listed ray crosses the point.** -/
def CrossStep (e : Side) : Prop := ∀ (K : ℝ) (w : Word) (u : ℂ), narrow K → w.branching K → u ∈ H →
  ∀ᵐ g ∂w.field K, let d := fusedAt K w g u
    glue d → (∀ e, Fits d e) → (∀ e, coverOut u (spotOf d e) ∈ half) → Crosses d e

/-- **The curves are put together** (deterministic). -/
def JoinStep : Prop := ∀ d : Fusion, narrow d.K → d.w.branching d.K → d.u ∈ H → glue d → (∀ e, Fits d e) →
  (∀ e, coverOut d.u (spotOf d e) ∈ half) → (∀ e, Crosses d e) →
  (∀ e, ∀ r ∈ Ioo (0 : ℝ) 1, ∃ a b, 0 < a ∧ a < b ∧ b ≤ r ∧ Staged d (col d e) (((rest d e).part a b).map (coverOut d.u))) →
    originalPassages d

/-- **The assembly.** -/
theorem statement_of (h1 : InteriorStep) (h2 : TailStep) (h3 : ∀ e, CrossStep e) (h4 : JoinStep) (h5 : RootStep) (h6 : FitStep)
    (h35 : Open35_3) (h47 : N47_2Fin.Statement) (h61 : N61_2Fin.Statement) (h57 : N57_2Fin.Statement) (h64 : Open64_5) : Statement := by
  intro K w u hK hw hu
  filter_upwards [h64 K w u hK hw hu, h2 h47 K w u hK hw hu, h3 .left K w u hK hw hu, h3 .right K w u hK hw hu,
    h5 h35 h57 K w u hK hw hu, (h61 K w u hK hw hu).1] with g g1 g2 g3 g4 g5 g6
  have f1 := h6 _ hu g1 g5
  have f2 := h1 _ hu g1 g6.1
  exact h4 _ hK hw hu g1 f1 f2 (fun e => by cases e; exacts [g3 g1 f1 f2, g4 g1 f1 f2]) (g2 g1 f1 f2)

end Steps

end IGBlueprint.Lib.N65_3Fin
