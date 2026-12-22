import IGBlueprint.S57CutsData
import IGBlueprint.Lib.N51_1FinDefs

/-!
# Node 58.1: the statement, and the steps

Only one listed input is used: `Open35_3`. 43.4, 47.2 and 51.1 are not needed; of 51.1 its two proved steps `treeStep` and `markStep` are used.

The steps. `τ` is the time of the first full fusion of the radial path to `u`.
* `MissStep` (random): after a fixed time `s` the path does not come to the last mark, if this mark is near the driver at the time `s`; the
  same for the first mark on the other side. This is 2.5 in a chart window.
* `SkipStep` (deterministic): so at `τ` a whole interval of untouched boundary points is cut off from the target.
* `ReadStep` (deterministic): the interval in the half-plane.
* `ListStep`: the branches to the listed points of the interval are witnesses.
* `FaceStep`: every component off the skeleton is the cell of a target.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N58_1Fin

open IGBlueprint IGBlueprint.Lib
export IGBlueprint.Fusion (witness witnessInterval)
export IGBlueprint (radialTarget interiorTarget interiorGraph)
export IGBlueprint (targetBranch)
export IGBlueprint.Lib.N36_2Fin (Open35_3)
export IGBlueprint (boundaryTree)

/-! ### The statement -/

section Rep

/-- **58.1**. -/
def Statement : Prop := ∀ (K : ℝ) (w : Word) (e : BoundaryList) (_hK : narrow K) (_hw : w.branching K) (_he : e.original),
    (∀ u ∈ H, ∀ᵐ g ∂w.field K, witnessInterval (fusedAt K w g u) e) ∧
    (e.good → ∀ᵐ g ∂w.field K,
      ∀ U ∈ componentsOf (half \ (boundaryTree K w e g).skeleton),
        ∃ u ∈ H, let d := fusedAt K w g u
                 Fusion.cell d = U ∧ witnessInterval d e)

end Rep

/-! ### The radial path -/

section Radial

open IGBlueprint.Lib.N49_3Fin (Free Run Marks2)

/-- The mark `m` is near the driver on its low side, and it is the last one: all weight lies at or below it. -/
structure Last (K : ℝ) (b : CircleWord) (m : b.Idx) : Prop where
  pos : 0 < b.gap m
  near : b.gap m ≤ 3 * π / 4
  cov : ∃ i, b.gap i < b.gap m
  low : -2 < ∑ i, if b.gap i < b.gap m then b.ρ i else 0
  tot : K / 2 - 4 < ∑ i, if b.gap i ≤ b.gap m then b.ρ i else 0

/-- The mark `m` is near the driver on its high side, and it is the first one. -/
structure Front (K : ℝ) (b : CircleWord) (m : b.Idx) : Prop where
  pos : b.gap m < 2 * π
  near : 5 * π / 4 ≤ b.gap m
  cov : ∃ i, b.gap m < b.gap i
  low : -2 < ∑ i, if b.gap m < b.gap i then b.ρ i else 0
  tot : K / 2 - 4 < ∑ i, if b.gap m ≤ b.gap i then b.ρ i else 0

/-- The rest of the path after `s` does not come to the place of the mark `m` in the time `T`, while the driver moves little. -/
def Miss (r : Radial) (m : ℕ) (s T : ℝ≥0) : Prop :=
  (∀ v ≤ T, |r.W (s + v) - r.W s| ≤ π / 16) → ∀ v ≤ T, (r.rest s).tip v ≠ cis (r.V m s)

/-- **The path does not come to the outermost mark** (2.5 in a chart window, after a fixed time). -/
def MissStep : Prop := ∀ (K : ℝ) (a : CircleWord), 0 < K → a.legal → -2 < a.total → ∀ (m : a.Idx) (s T : ℝ≥0), 0 < T → (T : ℝ) ≤ π / 16 →
  ∀ᵐ r ∂radial K 0 a, ∀ m' : (r.atCut a s).Idx, m'.val = m.val → Last K (r.atCut a s) m' ∨ Front K (r.atCut a s) m' → Miss r m.val s T

/-- An interval of circle points which are not touched up to `τ` and lie at the domain before `τ`. -/
def Skip (W : Angle) (τ : ℝ≥0) : Prop := ∃ α β : ℝ, α < β ∧ ∀ x ∈ Ioo α β, (∀ s ≤ τ, radialTip W s ≠ cis x) ∧ ∀ t < τ, Free W t x

/-- The two extreme marks are missed after each rational time while they are apart and near the driver. -/
def Clear (a : CircleWord) (r : Radial) : Prop := ∀ (i j : a.Idx), (∀ t k, r.gap a i t ≤ r.gap a k t ∧ r.gap a k t ≤ r.gap a j t) →
  ∀ (s : ℚ) (n : ℕ), let σ := (s : ℝ).toNNReal
    r.gap a i σ < r.gap a j σ → (0 < r.gap a j σ ∧ r.gap a j σ ≤ 3 * π / 4 → Miss r j.val σ (1 / ((n : ℝ≥0) + 6))) ∧
      (r.gap a i σ < 2 * π ∧ 5 * π / 4 ≤ r.gap a i σ → Miss r i.val σ (1 / ((n : ℝ≥0) + 6)))

/-- **The marks of the circular word are missed.** -/
def ClearStep : Prop := MissStep → ∀ (K : ℝ) (w : Word), narrow K → w.branching K → ∀ u ∈ H, ∀ᵐ r ∂radial K 0 (w.circular K u),
  Clear (w.circular K u) r

/-- **A strict landing cuts off an interval** (deterministic). -/
def SkipStep : Prop := ∀ (a : CircleWord) (r : Radial), Run a r → Clear a r → Skip r.W (r.firstFull a)

end Radial

/-! ### The half-plane -/

section Half

/-- Untouched points of an open real interval which lie at the component of the target before the fusion. -/
def Gap (d : Fusion) : Prop := ∃ a b : ℝ, a < b ∧ ∀ v ∈ realPt '' Ioo a b, v ≠ pt 0 ∧ v ∉ (Fusion.past d).trace ∧
  ∀ t ∈ Ico (0 : ℝ) 1, availableTogether half v (pt d.u) (Fusion.past d) t

/-- **The interval read in the half-plane** (deterministic). -/
def ReadStep : Prop := ∀ d : Fusion, d.u ∈ H → N49_3Fin.Run d.a (Fusion.r d) →
  Skip (Fusion.r d).W (Fusion.time d) → Gap d

/-- **The branches to the listed points of the interval are witnesses.** -/
def ListStep : Prop := Open35_3 → ∀ (K : ℝ) (w : Word) (e : BoundaryList), narrow K → w.branching K → e.original → ∀ u ∈ H, ∀ᵐ g ∂w.field K,
  Gap (fusedAt K w g u) → witnessInterval (fusedAt K w g u) e

/-- **Every component off the skeleton is the cell of a listed target.** -/
def FaceStep : Prop := ∀ (T : BoundaryTree) (z : ℕ → ℂ) (C : ℕ → Region), denseList hWin z → (∀ i, pt (z i) ∈ C i) →
  (∀ i, C i = T.face (z i)) → ∀ U ∈ componentsOf (half \ T.skeleton), ∃ i, C i = U

end Half

end IGBlueprint.Lib.N58_1Fin
