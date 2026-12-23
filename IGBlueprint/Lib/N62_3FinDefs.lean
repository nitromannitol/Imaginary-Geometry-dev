import IGBlueprint.S62CornerData
import IGBlueprint.Lib.N63_9FinDefs

/-!
# Node 62.3: the statement, and the steps

Every clause on a single attempt is about a corner with jump `0`. There the weight is `-2`, the word is not legal, and the attempt is a walk
along the real line, which reads neither the mirrored field nor the graph. `Core` lists what is used of the attempts.

The steps; each stands alone:
* `MirrorStep`: `h ↦ flip h + 3λ/2` preserves the law and carries the mark `n` to `3 - n`;
* `LandedStep`: the ray lands (from 25.6);
* `KnownStep`: the jump law and the slit data at a landing; the integer is measurable;
* `PointStep`: the landing point is not a given point;
* `WalkStep` (deterministic): the attempt at a corner with weight `-2` runs along the whole genuine ray from the landing point;
* `LineStep`: the rooted branch contains no interval of the real line;
* `BankStep` (deterministic): if the banks exist, they lie on the branch. If not, `geometricBanks` is one fixed pair, and `PointStep` applies.
  So node 57.2 is not needed.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N62_3Fin

open IGBlueprint IGBlueprint.Lib
export IGBlueprint (succeeds rootBranch rootPhysical)
export IGBlueprint.Lib.N56_9Fin (properShape geometricBanks)
export IGBlueprint.Arrival (singleArc singleCompletion)
open IGBlueprint.Lib.N62_7Fin (Slit)

/-! ### The statement -/

/-- **62.3**. -/
def Statement : Prop :=
    bothHalves ∧
    ∀ᵐ h ∂cornerLaw,
      let a := cornerTest h
      let X := rootBranch (16/3) .right 0 (pt Complex.I) h
      a.c = lam 3 ∧ a.jumpLaw ∧
      (a.jumps = (0,lam 3) ∨ a.jumps = (lam 3,0)) ∧
      (a.jumps = (lam 3,0) → ¬ succeeds h .right) ∧
      ∀ e, (a.jump e = 0 → a.forwardWeight e = -2 ∧
          ∃ l r : ℝ, l < r ∧ realPt '' Ioo l r ⊆ (singleArc a e).trace) ∧
        ((singleCompletion a e).trace ⊆ X.trace → a.jump e = lam 3)

/-! ### The steps -/

/-- The mirrored field with the constant of the same law. -/
def turnover (h : HField) : HField := shift (N43_3Fin.flip h) (3/2*lam 3)

/-- **The mirror symmetry.** -/
def MirrorStep : Prop := HasLawOn cornerLaw turnover cornerLaw ∧
  ∀ᵐ h ∂cornerLaw, ∀ n : ℤ, (cornerTest h).marked n → (cornerTest (turnover h)).marked (3-n)

/-- **The ray lands.** -/
def LandedStep : Prop := ∀ᵐ h ∂cornerLaw, (cornerTest h).landed

/-- **The data at a landing.** -/
def KnownStep : Prop := (∀ᵐ h ∂cornerLaw, (cornerTest h).landed →
    (cornerTest h).jumpLaw ∧ Slit (cornerTest h).stem Complex.I (cornerTest h).x (cornerTest h).port (cornerTest h).seam) ∧
  (LandedStep → AEMeasurable (fun h => (cornerTest h).index) cornerLaw)

/-- **A given point is not the landing point.** -/
def PointStep : Prop := ∀ x : ℝ, ∀ᵐ h ∂cornerLaw, (cornerTest h).landed → (cornerTest h).x ≠ x

/-- The real points of `c` are those from `x` on in the direction `s`, and `c` starts at `x`. -/
def RunsFrom (c : Curve) (x : ℝ) (s : Side) : Prop := c.start = realPt x ∧ ∀ y : ℝ, realPt y ∈ c.trace ↔ 0 ≤ s.sign*(y-x)

/-- **The attempt at a corner with weight `-2`**, for constant data and any field `f` in the slit. -/
def WalkStep : Prop := ∀ (a : Arrival) (s : Side) (c : ℝ) (f : HField), a.b = StepConstant c → flowing a.k →
  Slit a.stem a.z a.x a.port a.seam → a.forwardWeight s = -2 → ¬ (a.singleWord s).legal ∧
    RunsFrom ((Outward.result a.k (a.singleData s) [foreverTurn 0 .right] f).state.past.map (a.place s)) a.x s

/-- No interval of the real line lies on the curve. -/
def Clear (c : Curve) : Prop := ∀ l r : ℝ, l < r → ¬ realPt '' Ioo l r ⊆ c.trace

/-- **The rooted branch contains no real interval.** -/
def LineStep : Prop := ∀ᵐ h ∂cornerLaw, Clear (rootBranch (16/3) .right 0 (pt Complex.I) h)

/-- **The banks lie on the branch.** -/
def BankStep : Prop := ∀ (K : ℝ) (s : Side) (u : ℂ) (h : HField), u ∈ H →
  (∃ Z, properShape K (s.rootWord K) (-u⁻¹) (rootSigned K 0 h) Z) →
    ∀ t, (rootPhysical K s u h t).trace ⊆ (rootBranch K s 0 (pt u) h).trace

/-! ### The core -/

/-- The attempts `arc`, the bank `Y` and the branch `X` . -/
structure Core (arc : HField → Side → Curve) (Y X : HField → Curve) : Prop where
  walk : ∀ h s, ¬ ((cornerTest h).singleWord s).legal → ∃ f, arc h s =
    (Outward.result (cornerTest h).k ((cornerTest h).singleData s) [foreverTurn 0 .right] f).state.past.map ((cornerTest h).place s)
  clear : ∀ᵐ h ∂cornerLaw, Clear (X h)
  bank : ∃ Y₀ : Curve, ∀ h, (Y h).trace ⊆ (X h).trace ∨ Y h = Y₀

/-- 62.3 for the attempts `arc`, the bank `Y` and the branch `X`. -/
def Text (arc : HField → Side → Curve) (Y X : HField → Curve) : Prop :=
  bothHalves ∧
    ∀ᵐ h ∂cornerLaw,
      let a := cornerTest h
      a.c = lam 3 ∧ a.jumpLaw ∧
      (a.jumps = (0,lam 3) ∨ a.jumps = (lam 3,0)) ∧
      (a.jumps = (lam 3,0) → ¬ a.stem.join (arc h .right) = Y h) ∧
      ∀ e, (a.jump e = 0 → a.forwardWeight e = -2 ∧
          ∃ l r : ℝ, l < r ∧ realPt '' Ioo l r ⊆ (arc h e).trace) ∧
        ((a.stem.join (arc h e)).trace ⊆ (X h).trace → a.jump e = lam 3)

theorem statement_iff : Statement ↔ Text (fun h => singleArc (cornerTest h)) (fun h => rootPhysical (16/3) .right Complex.I h .right)
    (rootBranch (16/3) .right 0 (pt Complex.I)) := Iff.rfl

end IGBlueprint.Lib.N62_3Fin
