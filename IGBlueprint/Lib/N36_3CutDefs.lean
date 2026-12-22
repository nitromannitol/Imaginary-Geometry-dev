import IGBlueprint.S36CLEData
import IGBlueprint.Lib.N36_3Defs

/-!
# Node 36.3, `cut_transport`: the cut time and the match of the branches after it

`cutTime` and `Late` are the words of the task `usual_of_bare`. `CutMatch` says that after the cut
every branch of the CLE word is the `φ`-image of a branch of the bare word, read from the field `h'`
with the seed list `y`, with the same gap.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N36_3

variable (K : ℝ) (z : SeedList)

/-- The first time at which the gap of the branch of probe 0 reaches `1/(n+1)`. -/
def cutTime (h : HField) (n : ℕ) : ℝ≥0 :=
  sInf {s | gapAt (radialTarget K (cleWord K) (z 0) h) 2 s = 1/(n+1)}

/-- The excursion starts on a branch which follows probe 0 up to `cutTime`. -/
def Late (h : HField) (n : ℕ) (a : Excursion) : Prop :=
  (pieceAt K (cleWord K) z h ⟨0, 0, 0⟩ 0 (cutTime K z h n)).Prefix (stemAt K (cleWord K) z h a)

/-- The branch of probe `q` after time `s₀` is the `φ`-image of the bare branch of the seed `q'`,
with the same gap. -/
def Follows (h h' : HField) (φ : Sph → Sph) (y : SeedList) (q q' : ℕ) (s₀ : ℝ≥0) : Prop :=
  (∀ t : ℝ≥0,
      diskToHalf (z q) (pt ((radialTarget K (cleWord K) (z q) h).tip (s₀+t))) =
        φ (diskToHalf (y q') (pt ((radialTarget K .bare (y q') h').tip t)))) ∧
    ∀ t : ℝ≥0, gapAt (radialTarget K (cleWord K) (z q) h) 2 (s₀+t) =
      gapAt (radialTarget K .bare (y q') h') 1 t

/-- Every branch which follows probe 0 up to the cut is matched, and every seed of `y` matches
one of them. -/
def CutMatch (h : HField) (n : ℕ) (h' : HField) (φ : Sph → Sph) (y : SeedList) : Prop :=
  (∀ (q : ℕ) (s : ℝ≥0),
      (pieceAt K (cleWord K) z h ⟨0, 0, 0⟩ 0 (cutTime K z h n)).Prefix
          (pieceAt K (cleWord K) z h ⟨q, 0, 0⟩ 0 s) →
        ∃ q' s₀, Follows K z h h' φ y q q' s₀ ∧
          pieceAt K (cleWord K) z h ⟨q, 0, 0⟩ 0 s₀ =
            pieceAt K (cleWord K) z h ⟨0, 0, 0⟩ 0 (cutTime K z h n)) ∧
    ∀ q' : ℕ, ∃ q s₀, Follows K z h h' φ y q q' s₀ ∧
      pieceAt K (cleWord K) z h ⟨q, 0, 0⟩ 0 s₀ =
        pieceAt K (cleWord K) z h ⟨0, 0, 0⟩ 0 (cutTime K z h n)

end IGBlueprint.Lib.N36_3
