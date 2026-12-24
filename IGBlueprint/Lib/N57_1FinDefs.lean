import IGBlueprint.S57CutsData
import IGBlueprint.Lib.N49_2FinDefs

/-!
# Node 57.1: definitions and steps

`Early c`: the curve `c` has separating cuts at arbitrarily small times. `Leaves c`: it never returns to its start.

The steps, each a `def … : Prop`.
* `ChordStep`: the boundary chord of the root word has early cuts. Of its two walks one misses the real ray beside it, so the other one lives in one
  pocket, with the weight `-κ/2` along the first, and meets it arbitrarily close to the start (5.3, 6.2). A common point of the walks is a cut (15.1).
* `BranchStep` (deterministic): a radial path which agrees with a chord until `v` and infinity are separated has the early cuts of the chord.
* `MapStep` (deterministic): the claim passes through a chart.
* `LawStep`: the law of the signed field.

`statement_of`: these steps and 35.3 give the statement. Of 35.3 only the existence of the graphs and the agreement up to the split are used. 42.2 and
49.2 are not needed.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N57_1Fin

open IGBlueprint IGBlueprint.Lib
export IGBlueprint (radialTarget interiorTarget interiorGraph)
export IGBlueprint (targetBranch)
export IGBlueprint.Lib.N36_2Fin (Open35_3)
export IGBlueprint (rootBranch)

/-- **57.1**. -/
def Stm57_1 : Prop := ∀ (K : ℝ) (s : Side) (x : ℝ) (u : ℂ), narrow K → u ∈ H →
    ∀ᵐ h ∂s.rootLaw K, (rootBranch K s x (pt u) h).rootCuts

/-- Separating cuts at arbitrarily small times. -/
def Early (c : Curve) : Prop := ∀ ε : ℝ, 0 < ε → ∃ t ∈ Ioo (0 : ℝ) ε, c.separatingCut t

/-- The curve never returns to its start. -/
def Leaves (c : Curve) : Prop := ∀ t ∈ Ioc (0 : ℝ) 1, c.start ∉ c.run '' Icc t 1

/-- **The boundary chord of the root word has early cuts.** -/
def ChordStep : Prop := ∀ (K : ℝ) (s : Side), narrow K → ∀ᵐ c ∂chordal K (s.rootWord K), Early c

/-- **The radial branch has the early cuts of the chord.** -/
def BranchStep : Prop := ∀ (c : Curve) (r : Radial) (v : ℂ), v ∈ H → halfChord c → EndScreen c → Early c →
  r.life = ⊤ → r.valid → Tendsto r.tip atTop (𝓝 0) → Continuous r.W →
  agreeToSplit half pole (pt v) c (r.path.map (diskToHalf v)) →
    Early (r.path.map (diskToHalf v)) ∧ Leaves (r.path.map (diskToHalf v))

/-- **The claim passes through a chart.** -/
def MapStep : Prop := ∀ (X : Curve) (F : SphereMap), ContinuousOn F (closure half) → InjOn F (closure half) → X.trace ⊆ closure half →
  Early X → Leaves X → (X.map F).rootCuts

/-- **The law of the signed field.** -/
def LawStep : Prop := ∀ (K : ℝ) (s : Side) (x : ℝ), narrow K → HasLawOn (s.rootLaw K) (rootSigned K x) ((s.rootWord K).field K)

end IGBlueprint.Lib.N57_1Fin
