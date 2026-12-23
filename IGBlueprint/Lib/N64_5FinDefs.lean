import IGBlueprint.JoiningData
import IGBlueprint.Lib.N65_2FinDefs
import IGBlueprint.Lib.N65_2FinEmb
import IGBlueprint.Lib.N64_5FinRes

/-!
# Node 64.5: the statement, and the steps

Inputs used: 35.3, 47.2, 57.2, 60.4, 64.4 (`N65_2Fin.Open64_4`). 34.4 is not used.

The proof. `F = inclusion d` is the lifted chart at the fusion time (65.2, `Good.incl`), `σ` the side of the old lap, `A` the intrinsic band.
* `LapStep` (deterministic): the lap `I` of 60.4 is the image `lap d` of the boundary, its tail is `tl d`, and the foot cuts it into `back`
  and `ahead`.
* `BandStep` (deterministic): the plane theorem (`Setup.result`) for `A[0, foot]` followed by the ray, the old band and the joined walks.
* `LiftStep` (random): the lifted path is the old one and then the image of the intrinsic one.
* `WordStep` (random): a tail of an old bank is a tail of the original arm of a late comparison.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N64_5Fin

open IGBlueprint IGBlueprint.Lib
export IGBlueprint.Fusion (ahead newPart)
export IGBlueprint.Fusion (back retained joined changed oldWords glue)
export IGBlueprint.Candidate (represents)
export IGBlueprint.Lib.N47_2Fin (Open35_3)
export IGBlueprint.Lib.N56_9Fin (fullLift)
export IGBlueprint.Fusion (before)
export IGBlueprint (radialComparisons)
export IGBlueprint.Fusion (old rPlus rMinus oneTurn)
export IGBlueprint.Fusion (Γ oldShape oldBanks oldLap)
export IGBlueprint.Fusion (intrinsic rootedArm intrinsicMap beforeFoot forwardMarks footRecord embeds inclusion lap)
export IGBlueprint.Fusion (matchTime foot)
export IGBlueprint.Lib.N65_2Fin (upp Open64_4)

/-! ### The statement -/

section Rep

/-- `Fusion.T`. -/
def tail (d : Fusion) := (oldBanks d (Fusion.side d)).after (lap d)

/-- `Fusion.Z`. -/
def oppo (d : Fusion) := oldBanks d (Fusion.side d).opp

/-- `Fusion.X`. -/
def liftX (d : Fusion) := fullLift d.K d.w d.u d.g

/-- `Fusion.Y`. -/
def liftY (d : Fusion) := fullLift d.K ((Fusion.side d).rootWord d.K) Complex.I (rootSigned d.K 0 (Fusion.unsigned d))

/-- **64.5**. -/
def Statement : Prop := ∀ (K : ℝ) (w : Word) (u : ℂ) (_hK : narrow K) (_hw : w.branching K) (_hu : u ∈ H),
    ∀ᵐ g ∂w.field K, glue (fusedAt K w g u)

end Rep

/-! ### The steps -/

section Steps

/-- What the deterministic steps use. -/
structure Base (d : Fusion) : Prop where
  good : N65_2Fin.Good d
  foot : footRecord d
  lap : ∃ I T, oldLap d (Fusion.side d) I T
  inn : (intrinsic d).encloses (liftY d)
  start : (liftY d).start = pole
  finish : (liftY d).finish = pt 0

/-- **The lap in the coordinates of the intrinsic cover** (deterministic). The time `w₀` is the time of the joint on the old bank. -/
def LapStep : Prop := ∀ d : Fusion, Base d → oldLap d (Fusion.side d) (lap d) (tail d) ∧ lap d = (back d).rev.join (ahead d) ∧
  ∃ w₀ ∈ Ioo (0 : ℝ) 1, (oldBanks d (Fusion.side d)).run w₀ = upp d (foot d) ∧ retained d = (oldBanks d (Fusion.side d)).part w₀ 1 ∧
    (back d).rev = (oldBanks d (Fusion.side d)).part 0 w₀

/-- **The bands** (deterministic). -/
def BandStep : Prop := ∀ d : Fusion, Base d → liftX d = (old d).join ((liftY d).map (inclusion d)) →
  (joined d).bounds (liftX d) ∧ (joined d).closed ⊆ closure half ∧ (changed d).closed ∩ (oldBanks d).closed = (back d).trace ∧
    (joined d).closed = (changed d).closed ∪ (oldBanks d).closed ∧ inclusion d '' (intrinsic d).closed ⊆ (changed d).closed

/-- **The facts on the fusion.** -/
def BaseStep : Prop := Open35_3 → N47_2Fin.Statement → N57_2Fin.Statement → N60_4Fin.Statement → Open64_4 →
  ∀ (K : ℝ) (w : Word) (u : ℂ), narrow K → w.branching K → u ∈ H → ∀ᵐ g ∂w.field K, Base (fusedAt K w g u)

/-- **The lifted path.** -/
def LiftStep : Prop := Open35_3 → ∀ (K : ℝ) (w : Word) (u : ℂ), narrow K → w.branching K → u ∈ H → ∀ᵐ g ∂w.field K,
  let d := fusedAt K w g u
  Base d → (liftX d).liftsFrom d.u (Fusion.r d).path ∧ liftX d = (old d).join ((liftY d).map (inclusion d))

/-- **The old words.** -/
def WordStep : Prop := Open35_3 → N47_2Fin.Statement → ∀ (K : ℝ) (w : Word) (u : ℂ), narrow K → w.branching K → u ∈ H → ∀ᵐ g ∂w.field K,
  let d := fusedAt K w g u
  Base d → oldWords d

/-- **64.5 from the steps.** -/
theorem statement_of_steps (s1 : LapStep) (s2 : BandStep) (s3 : BaseStep) (s4 : LiftStep) (s5 : WordStep) (h35 : Open35_3) (h47 : N47_2Fin.Statement)
    (h57 : N57_2Fin.Statement) (h60 : N60_4Fin.Statement) (h64 : Open64_4) : Statement := by
  intro K w u hK hw hu
  filter_upwards [s3 h35 h47 h57 h60 h64 K w u hK hw hu, s4 h35 K w u hK hw hu, s5 h35 h47 K w u hK hw hu] with g hB hL hW
  obtain ⟨l1, l2⟩ := hL hB
  obtain ⟨a1, a2, -⟩ := s1 _ hB
  exact ⟨hB.foot, Classical.epsilon_spec (p := embeds _) ⟨_, hB.good.embeds_Ph⟩, a1, hW hB, a2, l1, l2, s2 _ hB l2⟩

end Steps

end IGBlueprint.Lib.N64_5Fin
