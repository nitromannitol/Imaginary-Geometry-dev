import IGBlueprint.S64RecordsData
import IGBlueprint.S64DiskData
import IGBlueprint.JoiningData
import IGBlueprint.S63GapData
import IGBlueprint.Lib.N64_3FinDefs
import IGBlueprint.Lib.N60_4FinDefs
import IGBlueprint.Lib.N61_2FinDefs

/-!
# Node 64.6: the statement, and the steps

The first definitions are those of 64.4 (`N64_4FinDefs` has the same text).

Inputs: 35.3, 47.2, 57.2, 60.4, 61.2, 64.5, and the step `N64_4Fin.NullStep` of 64.4. (61.4 is proved.)

The proof. All places on the two sides are read in the first times of the whole path `X = old.join (Y.map inclusion)`: the points of the old sides
are visited in the first part, the points of the upper arms, except their ends, in the second part.
* `GapStep`, `KindStep`, `OffStep` (deterministic): the one disk from `p` to `y`, and the other disks.
* `OldGraphStep`, `InnerGraphStep` (random): the graphs in the old and in the intrinsic disks.
* `BirthStep` (random): `rMinus` is not on the opposite old side.
* `FootStep` (random): `q` is not on the opposite old side.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N64_6Fin

open IGBlueprint IGBlueprint.Lib
export IGBlueprint (lapOf)
export IGBlueprint.Curve (number)
export IGBlueprint.Fusion (matchTime foot up T Z q ahead newPart Y J)
export IGBlueprint.Side (orient)
export IGBlueprint (lapAt lapArc)
export IGBlueprint.Curve (lapContacts trueGap)
export IGBlueprint.Fusion (rootedArm intrinsicMap beforeFoot forwardGap forwardMarks footRecord embeds inclusion lap back retained joined changed X oldWords glue p y betweenJoins inheritedOld inheritedInside oneJoin)
export IGBlueprint.BankPair (bounds)
export IGBlueprint.Lib.N36_2Fin (Open35_3)
export IGBlueprint.Lib.N56_9Fin (fullLift)
export IGBlueprint.RoundCell (tracesGap)
export IGBlueprint (rootBanks)
export IGBlueprint.Candidate (cut)
export IGBlueprint.RoundCell (drawn)
export IGBlueprint.Fusion (before)
export IGBlueprint (radialComparisons)
export IGBlueprint.Fusion (old rPlus rMinus Γ oldShape oldBanks oldLap)
export IGBlueprint.Fusion (intrinsic)

/-! ### The statement -/

section Rep

/-- **64.5**. -/
def Open64_5 : Prop := ∀ (K : ℝ) (w : Word) (u : ℂ) (_hK : narrow K) (_hw : w.branching K) (_hu : u ∈ H),
    ∀ᵐ g ∂w.field K, glue (fusedAt K w g u)

/-- **64.6**. -/
def Statement : Prop := ∀ (K : ℝ) (w : Word) (u : ℂ) (_hK : narrow K) (_hw : w.branching K) (_hu : u ∈ H),
    ∀ᵐ g ∂w.field K, oneJoin (fusedAt K w g u)

end Rep

/-! ### The deterministic steps -/

section Det

/-- What the deterministic steps use. -/
structure Base (d : Fusion) : Prop where
  glue : glue d
  inn : (intrinsic d).encloses (Y d)
  start : (Y d).start = pole
  finish : (Y d).finish = pt 0
  foot : q d ∉ (Z d).trace

/-- **The gap between the two contacts**, and the order of the first visits. -/
def GapStep : Prop := ∀ d : Fusion, Base d →
  p d ∈ (newPart d .right).trace ∩ (newPart d .left).trace ∧
  (∀ x ∈ (newPart d .right).trace ∩ (newPart d .left).trace, (newPart d .right).precedes x (p d)) ∧
  y d ∈ (retained d).trace ∩ (Z d).trace ∧ y d ≠ q d ∧ (∃! C, betweenJoins d C) ∧ ∀ s, BackwardsOn (X d) (joined d s)

/-- `C` is an old disk, with its traversal. -/
def OldKind (d : Fusion) (C : Chamber) : Prop :=
  C ∈ (oldBanks d).disks ∧ C.leave ≠ rPlus d ∧ C.piece (X d) = C.piece (old d)

/-- `C` is an intrinsic disk, with its traversal. -/
def InnerKind (d : Fusion) (C : Chamber) : Prop :=
  ∃ B ∈ (intrinsic d).disks, C = B.image (inclusion d) ∧ C.piece (X d) = (B.piece (Y d)).map (inclusion d)

/-- **Every other disk is old or intrinsic.** -/
def KindStep : Prop := ∀ d : Fusion, Base d → ∀ C ∈ (joined d).disks, betweenJoins d C ∨ OldKind d C ∨ InnerKind d C

/-- **The joining disk is new.** -/
def OffStep : Prop := ∀ d : Fusion, Base d → ∀ C, betweenJoins d C → C ∉ (oldBanks d).disks ∧ ∀ B ∈ (intrinsic d).disks, C ≠ B.image (inclusion d)

end Det

/-! ### The random steps -/

section Random

/-- The foot of the matching bank `Z` of the side `s`, in the cover before the reflection. -/
def footOf (s : Side) (Z : Curve) : Sph :=
  s.toRight ((Z.map s.toRight).run ((Z.map s.toRight).firstTime (lapAt '' Icc (-1) 0)))

/-- **The foot avoids a null set** (the step `N64_4Fin.NullStep` of 64.4, the same text), for the root fields. -/
def NullStep : Prop := ∀ (K : ℝ) (s : Side), narrow K → ∀ N : Set ℝ, volume N = 0 →
  ∀ᵐ h ∂s.rootLaw K, ∃ x : ℝ, x ∉ N ∧ coverOut Complex.I (footOf s (rootBanks K s Complex.I h s)) = realPt x

/-- The graphs in the old disks. -/
def OldGraphs (d : Fusion) : Prop := ∀ C ∈ (oldBanks d).disks, C.leave ≠ rPlus d →
  ∃ c ∈ radialComparisons d.K d.w d.u, before d c ∧
    let B := C.image (coverDisk d.u)
    let W := c.banks d.K d.w d.u d.g
    let X' := cut c d.K d.w d.u d.g
    B ∈ W.disks ∧ (C.piece (old d)).map (coverDisk d.u) = B.piece X' ∧
    ∃ R : RoundCell, R.valid d.K d.w d.u W B ∧ drawn R d.K d.u B X' d.g

/-- The graphs in the intrinsic disks. -/
def InnerGraphs (d : Fusion) : Prop := ∀ B ∈ (intrinsic d).disks,
  ∃ R : RoundCell, R.coverValid d.K ((Fusion.side d).rootWord d.K) Complex.I (intrinsic d) B ∧
    criticalDisk d.K R ∧ tracesGap R d.K Complex.I B (Y d) (rootSigned d.K 0 (Fusion.unsigned d))

/-- **The graphs in the old disks**: those of a late comparison. -/
def OldGraphStep : Prop := Open35_3 → N47_2Fin.Statement → N60_4Fin.Statement → ∀ (K : ℝ) (w : Word) (u : ℂ), narrow K → w.branching K → u ∈ H →
  ∀ᵐ g ∂w.field K, OldGraphs (fusedAt K w g u)

/-- **The graphs in the intrinsic disks**, and the band of the intrinsic path. -/
def InnerGraphStep : Prop := N57_2Fin.Statement → ∀ (K : ℝ) (w : Word) (u : ℂ), narrow K → w.branching K → u ∈ H →
  ∀ᵐ g ∂w.field K, let d := fusedAt K w g u
    ((intrinsic d).encloses (Y d) ∧ (Y d).start = pole ∧ (Y d).finish = pt 0) ∧ InnerGraphs d

/-- **The older birth is off the opposite side.** -/
def BirthStep : Prop := Open35_3 → N47_2Fin.Statement → N60_4Fin.Statement → N61_2Fin.Statement →
  ∀ (K : ℝ) (w : Word) (u : ℂ), narrow K → w.branching K → u ∈ H → ∀ᵐ g ∂w.field K, let d := fusedAt K w g u
    rMinus d ∉ (Z d).trace

/-- **The foot is off the opposite side.** -/
def FootStep : Prop := Open35_3 → N47_2Fin.Statement → N57_2Fin.Statement → N60_4Fin.Statement → Open64_5 → NullStep →
  ∀ (K : ℝ) (w : Word) (u : ℂ), narrow K → w.branching K → u ∈ H → ∀ᵐ g ∂w.field K, let d := fusedAt K w g u
    q d ∉ (Z d).trace

end Random

/-! ### The assembly -/

/-- The deterministic assembly. -/
theorem oneJoin_of (h1 : GapStep) (h2 : KindStep) (h3 : OffStep) {d : Fusion} (h : Base d) (hr : rMinus d ∉ (Z d).trace) (hO : OldGraphs d)
    (hI : InnerGraphs d) : oneJoin d := by
  obtain ⟨a1, a2, a3, a4, a5, a6⟩ := h1 d h
  have hJ : betweenJoins d (J d) := Classical.epsilon_spec a5.exists
  have key : ∀ C ∈ (joined d).disks, C ≠ J d → inheritedOld d C ∨ inheritedInside d C := fun C hC hne => by
    rcases h2 d h C hC with hb | ⟨b1, b2, b3⟩ | ⟨B, b1, b2, b3⟩
    · exact absurd (a5.unique hb hJ) hne
    · obtain ⟨c, hc, hc', c1, c2, c3⟩ := hO C b1 b2
      exact Or.inl ⟨b1, b3, c, hc, hc', c1, by rw [b3]; exact c2, c3⟩
    · exact Or.inr ⟨B, b1, b2, b3, hI B b1⟩
  refine ⟨hr, h.foot, a1, a2, a3, a4, a5, a6, fun C hC => ⟨⟨?_, ?_⟩, key C hC⟩⟩
  · rintro rfl
    obtain ⟨c1, c2⟩ := h3 d h _ hJ
    exact ⟨fun ⟨B, hB, e, _⟩ => c2 B hB e, fun hc => c1 hc.1⟩
  · rintro ⟨c1, c2⟩
    by_contra hne
    exact (key C hC hne).elim c2 c1

/-- **64.6 from the steps.** -/
theorem statement_of_steps (h1 : GapStep) (h2 : KindStep) (h3 : OffStep) (h4 : OldGraphStep) (h5 : InnerGraphStep) (h6 : BirthStep) (h7 : FootStep)
    (h35 : Open35_3) (h47 : N47_2Fin.Statement) (h57 : N57_2Fin.Statement) (h604 : N60_4Fin.Statement) (h61 : N61_2Fin.Statement)
    (h645 : Open64_5) (hN : NullStep) : Statement := by
  intro K w u hK hw hu
  filter_upwards [h645 K w u hK hw hu, h4 h35 h47 h604 K w u hK hw hu, h5 h57 K w u hK hw hu, h6 h35 h47 h604 h61 K w u hK hw hu,
    h7 h35 h47 h57 h604 h645 hN K w u hK hw hu] with g g1 g2 g3 g4 g5
  exact oneJoin_of h1 h2 h3 ⟨g1, g3.1.1, g3.1.2.1, g3.1.2.2, g5⟩ g4 g2 g3.2

end IGBlueprint.Lib.N64_6Fin
