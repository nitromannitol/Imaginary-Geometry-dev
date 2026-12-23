import IGBlueprint.S47TipsData
import IGBlueprint.S60ShoreData
import IGBlueprint.Lib.N51_1FinDefs
import IGBlueprint.Lib.N49_3FinDefs

/-!
# Node 60.1: the statement, and the steps

Inputs used: 35.3 and 47.2. Of 51.1 only the step `N51_1Fin.MarkStep` (the marked cell). 34.4 and 42.2 are not used.

The proof. `d` is the fusion of the branch to `u`, `P` its past, `U` its cell.
* `ScreenStep` (probability): when a chord to a boundary target has visited the fixed boundary point `x`, then at once `x` is cut off from
  the target. (15.3: a visit needs a cumulative at most `K/2-4`; then the restart has weights below `K/2-2` at the tip, and 15.1 screens.)
* `EndStep` (plane topology): the cell cannot have `x` on its boundary if `P` visits `x` for the first time at its end.
* `EarlyStep` (deterministic): nor if it visits `x` earlier, by the screens for the rational targets.
* `CellMeas`: Fubini then gives that the closure of the cell meets the real line in a null set.
* `NestStep`: a null set of the half-plane is null seen from the cell.
* `CollarStep` (deterministic): at an access over the open half-plane a late comparison has the same boundary; the access lies in one pocket
  of one of the two walks, on its outer side, and the chart runs along this walk. Contacts of the two walks play no role.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N60_1Fin

open IGBlueprint IGBlueprint.Lib
export IGBlueprint.Fusion (before outerCollar exposedShore)
export IGBlueprint (radialComparisons)
export IGBlueprint (radialTarget interiorTarget interiorGraph)
export IGBlueprint (targetBranch comparisons)
export IGBlueprint.Candidate (represents cut comparison)
export IGBlueprint.Lib.N47_2Fin (Whole Slit Open35_3)
open IGBlueprint.Lib.N51_1Fin (MarkStep)

/-! ### The statement -/

section Rep

/-- **60.1**. -/
def Statement : Prop := ∀ (K : ℝ) (w : Word) (z : SeedList) (_hK : narrow K) (_hw : w.branching K) (_hz : range z ⊆ H),
    ∀ᵐ g ∂w.field K, ∀ i,
      exposedShore (fusedAt K w g (z i)) (radialComparisons K w (z i))

end Rep

/-! ### The steps -/

/-- The curve `X` has left `x` for good on the way to `e`: after a visit of `x`, while `e` is not visited, `x` is not on the boundary of a
component next to `e`. -/
def Screened (X : Curve) (x : ℝ) (e : Sph) : Prop :=
  ∀ s ∈ unitInterval, ∀ t ∈ unitInterval, s < t → X.run s = realPt x → e ∉ (X.part 0 t).trace →
    ∀ V, IsComp (half \ (X.part 0 t).trace) V → e ∈ closure V → realPt x ∉ closure V

/-- **A boundary point is screened at once after a visit**, for all points outside a countable set. -/
def ScreenStep : Prop := Open35_3 → ∀ (K : ℝ) (w : Word), narrow K → w.branching K → ∀ e : ℝ, e ≠ 0 →
  ∃ N : Set ℝ, N.Countable ∧ ∀ x ∉ N, ∀ᵐ g ∂w.field K, Screened (targetBranch K w (realPt e) g) x (realPt e)

/-- **A first visit at the end leaves an untouched boundary point** (plane topology). -/
def EndStep : Prop := ∀ (P : Curve) (x : ℝ) (U : Region), P.start ∈ frontier half → P.trace ⊆ closure half → U ∈ P.faces →
  realPt x ∈ closure U → P.finish = realPt x → (∀ t ∈ Ico (0 : ℝ) 1, P.run t ≠ realPt x) → P.collarAt U

/-- **An early visit is screened** (deterministic). `Q` is the whole branch to `u`, `X e` the branch to the real point `e`. -/
def EarlyStep : Prop := ∀ (P Q : Curve) (X : ℝ → Curve) (u : ℂ) (x : ℝ), u ∈ H → P.Nontrivial → P.trace ⊆ closure half →
  P.Prefix Q → (∀ B : Curve, B.StrictPrefix P → pt u ∈ B.atPoint u ∧ B.collarAt (B.atPoint u)) → pt u ∈ P.atPoint u →
  (∀ e : ℚ, (e : ℝ) ≠ 0 → (e : ℝ) ≠ x → agreeToSplit half (realPt e) (pt u) (X e) Q ∧ Screened (X e) x (realPt e)) →
    ∀ s ∈ Ico (0 : ℝ) 1, P.run s = realPt x → realPt x ∉ closure (P.atPoint u)

/-- **The cell is measurable.** -/
def CellMeas : Prop := Open35_3 → ∀ (K : ℝ) (w : Word), narrow K → w.branching K → ∀ u ∈ H, ∀ q ∈ H,
  NullMeasurableSet {g : HField | pt q ∈ Fusion.cell (fusedAt K w g u)} (w.field K)

/-- **A null set of the line is null seen from a smaller domain.** -/
def NestStep : Prop := ∀ (f : SphereMap) (U : Region) (E : Set Sph), Extended f half U → U ⊆ half → IsCompact E → E ⊆ frontier half →
  volume {x : ℝ | realPt x ∈ E} = 0 → volume {x : ℝ | f (realPt x) ∈ E} = 0

/-- **The outer collar of a late comparison** (deterministic). -/
def CollarStep : Prop := ∀ (d : Fusion) (c : Candidate) (t : ℝ≥0) (x : ℝ), d.u ∈ H → Fusion.marked d → Whole (Fusion.r d) →
  c.valid d.K d.w → t < Fusion.time d → represents c d.K d.w d.u d.g t → comparison c d.K d.w d.u d.g →
  Slit (c.slit d.K d.w d.g) (c.walks d.K d.w d.g) → pt 0 ∉ planarFill ((Fusion.r d).arc t).trace →
  Fusion.chart d (realPt x) ∈ half → (∀ s ∈ Icc t (Fusion.time d), Fusion.chart d (realPt x) ≠ diskToHalf d.u (pt ((Fusion.r d).tip s))) →
    ∃ s, outerCollar d c s x

end IGBlueprint.Lib.N60_1Fin
