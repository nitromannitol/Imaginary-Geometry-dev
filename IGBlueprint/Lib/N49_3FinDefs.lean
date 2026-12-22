import IGBlueprint.S49SplitData
import IGBlueprint.Lib.N47_2FinDefs
import IGBlueprint.Lib.N23_1FinFlow
import QuantumZipper.Proofs.Complex.TopoJaniszewski

/-!
# Node 49.3: the statement and the steps

`Statement` is 49.3.

43.4 and 47.2 are not used. The clauses on splits are deterministic: they hold for every curve in the closed
half-plane which starts on its boundary. Everything there follows from one fact of plane topology.

* `RootStep`, `ThreeStep` (plane): **a path cannot separate three points from each other at one and the same time.** The three winding
  numbers of the path about the points, taken at the closing time, include two of the same parity, and an even winding number is
  impossible at a first separation: the double cover would contain a connected set disjoint from its negative which surrounds zero.
* `CutStep` (first clause of `splitLaw`): `ThreeStep` with the boundary circle put before the path.
* `LoseStep` (second clause, and the last clause of 49.3): `ThreeStep` for the two targets and a point of the lower half-plane. While both
  components have an untouched boundary point, all three are joined off the path alone.
* `MergeStep`, `EndStep`, `OpenStep` (radial flow, deterministic): the two extreme marks meet only at the driver; a boundary point is left
  on the component of the target exactly while they are apart.
* `HalfStep`: the same in the half-plane, in the form of the second clause of 49.3.
* `StartStep`, `RunStep`: what is used of the random curves.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical Pointwise

namespace IGBlueprint.Lib.N49_3Fin

export IGBlueprint (radialTarget targetBranch)
export IGBlueprint.Fusion (time past cell)

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N47_2Fin (Whole)
open IGBlueprint.Lib.N23_1Fin (AllGen)
open QuantumZipper.CA.Topo (HasLogOn)

/-! ### The statement -/

/-- **Node 49.3**. -/
def Statement : Prop := ∀ (K : ℝ) (w : Word) (_hK : narrow K) (_hw : w.branching K),
    (∀ v ∈ closure half, ∀ᵐ g ∂w.field K, (targetBranch K w v g).splitLaw) ∧
    ∀ u ∈ H, ∀ v ∈ H, ∀ᵐ g ∂w.field K,
      let c : Fusion := ⟨K,w,u,g⟩
      let d : Fusion := ⟨K,w,v,g⟩
      Fusion.valid c ∧ Fusion.valid d ∧ (past c = past d → cell c = cell d)

/-! ### Plane topology -/

/-- A connected compact set which is disjoint from its negative and does not contain zero does not surround zero. -/
def RootStep : Prop := ∀ Q : Set ℂ, IsCompact Q → IsPreconnected Q → (0 : ℂ) ∉ Q → Disjoint Q (-Q) → HasLogOn id Q

/-- **Three points are not separated at once.** -/
def ThreeStep : Prop := ∀ (γ : ℝ → ℂ) (a : Fin 3 → ℂ), ContinuousOn γ (Icc 0 1) → (∀ i, a i ∉ γ '' Icc 0 1) →
  (∀ s ∈ Ico (0 : ℝ) 1, ∀ i j, a j ∈ connectedComponentIn (γ '' Icc 0 s)ᶜ (a i)) →
    ∃ i j, i ≠ j ∧ a j ∈ connectedComponentIn (γ '' Icc 0 1)ᶜ (a i)

/-! ### Curves in the closed half-plane -/

/-- **Two components at a split.** -/
def CutStep : Prop := ∀ A : Curve, A.start ∈ frontier half → A.trace ⊆ closure half →
  ∀ U ∈ A.faces, ∀ V ∈ A.faces, ∀ W ∈ A.faces, (∀ B : Curve, B.StrictPrefix A → ∃ O ∈ B.faces, U ∪ V ∪ W ⊆ O) →
    U = V ∨ U = W ∨ V = W

/-- **Two components do not lose their last untouched boundary points together.** -/
def LoseStep : Prop := ∀ A : Curve, A.start ∈ frontier half → A.trace ⊆ closure half → ∀ U ∈ A.faces, ∀ V ∈ A.faces,
  (∀ B : Curve, B.StrictPrefix A → (∃ O ∈ B.faces, U ⊆ O ∧ B.collarAt O) ∧ ∃ O ∈ B.faces, V ⊆ O ∧ B.collarAt O) →
    ¬ A.collarAt U → ¬ A.collarAt V → U = V

/-! ### The two extreme marks of the radial flow -/

/-- The driver `W` and the marks `P`, `Q` which start at its two sides. -/
structure Marks2 (W P Q : Angle) : Prop where
  contP : Continuous P
  contQ : Continuous Q
  startP : P 0 = W 0
  startQ : Q 0 = W 0 + 2 * π
  le : ∀ t, P t ≤ Q t
  low : ∀ t, W t ≤ P t
  high : ∀ t, Q t ≤ W t + 2 * π
  ncP : ∀ t, noCollisionTime (fun s => P s - W s) t
  ncQ : ∀ t, noCollisionTime (fun s => Q s - W s) t
  eqP : ∀ t, P t = P 0 + cotInt (fun s => P s - W s) t
  eqQ : ∀ t, Q t = Q 0 + cotInt (fun s => Q s - W s) t

/-- **The marks meet at the driver** the first time they meet. -/
def MergeStep : Prop := ∀ W P Q : Angle, Continuous W → Marks2 W P Q → ∀ t, P t = Q t →
  ∃ s ≤ t, P s = Q s ∧ (P s = W s ∨ P s = W s + 2 * π)

/-- The circle point at the angle `a` is untouched at the time `t` and lies on the boundary of the domain. -/
def Free (W : Angle) (t : ℝ≥0) (a : ℝ) : Prop :=
  (∀ s ≤ t, radialTip W s ≠ cis a) ∧ cis a ∈ closure (radialDomain W t)

/-- **After the marks have met no circle point is free.** -/
def EndStep : Prop := ∀ W P Q : Angle, AllGen W → Marks2 W P Q → ∀ t, P t = Q t → ∀ a, ¬ Free W t a

/-- **While the marks are apart a circle point is free.** -/
def OpenStep : Prop := ∀ W P Q : Angle, AllGen W → Marks2 W P Q → ∀ t, P t < Q t → ∃ a, Free W t a

/-! ### The random curves -/

/-- Every branch starts on the boundary and stays in the closed half-plane. -/
def StartStep : Prop := ∀ (K : ℝ) (w : Word), narrow K → w.branching K → ∀ v ∈ closure half, ∀ᵐ g ∂w.field K,
  (targetBranch K w v g).start ∈ frontier half ∧ (targetBranch K w v g).trace ⊆ closure half

/-- **The law of the field seen from an interior target**: `N35_3.diskField35`. -/
def DiskLaw : Prop := ∀ (K : ℝ) (w : Word) (_hK : 4 < K) (_hw : w.branching K) (u : ℂ) (_hu : u ∈ H)
    (_ha : let a := w.circular K u
          a.legal ∧ a.total = K-6 ∧ a.strength K = 0),
    HasLawOn (w.field K) (diskTargetField K u)
      (gffLaw dWin ((w.circular K u).harmonic K (w.diskConstant K u)))

/-- What is used of the radial path with the marks of the word `a`. -/
structure Run (a : CircleWord) (r : Radial) : Prop where
  whole : Whole r
  gen : AllGen r.W
  marks : ∃ i j : a.Idx, a.offset i = 0 ∧ a.offset j = 0 ∧ Marks2 r.W (r.V i.val) (r.V j.val) ∧
    ∀ t k, r.gap a i t ≤ r.gap a k t ∧ r.gap a k t ≤ r.gap a j t
  cont : ∀ k, Continuous (r.gap a k)
  fused : ∃ t, r.fullFusion a t

/-- **The full fusion in the half-plane**, for one path (from the three steps on the marks). -/
def HalfStep : Prop := ∀ d : Fusion, d.u ∈ H → Run d.a (Fusion.r d) →
  Fusion.valid d ∧ (past d).start ∈ frontier half ∧ (past d).trace ⊆ closure half

/-- **The radial path of an interior target.** -/
def RunStep : Prop := ∀ (K : ℝ) (w : Word), narrow K → w.branching K → ∀ u ∈ H, ∀ᵐ g ∂w.field K,
  Run (w.circular K u) (radialTarget K w u g)

end IGBlueprint.Lib.N49_3Fin
