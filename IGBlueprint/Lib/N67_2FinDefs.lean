import IGBlueprint.LowStopsData
import IGBlueprint.Lib.N56_9FinDefs
import IGBlueprint.Lib.N51_3FinDefs
import IGBlueprint.Lib.N49_4FinDet
import IGBlueprint.Lib.N49_4FinDefs
import IGBlueprint.Lib.N49_2FinNst
import IGBlueprint.Lib.N64_5FinDefs

/-!
# Node 67.2: the statement, and the steps

The filling of a fused cell enters through `Fusion.block`. All definitions which read it take the rooted filling `R : ℝ → Side → HGraph` as
an argument:
`R = rootFill` gives the statement (`insertedFill_typed`).

Inputs: `Open49_4 R` (the first clause of 49.4), `N64_5Fin.Statement` (64.5), `Open64_7 R` (64.7), `N56_9Fin.Used66_3` (the lifted geometry of 66.3),
`N56_9Fin.Open67_1` (67.1) and `Open35_3`. Not used: 35.4, 51.1, 60.4, 65.4.

The steps, all deterministic. `F = coverIn u`, `Z` the geometric banks, `X` the lifted path.
* `BandStep`: the arguments along `F ∘ Z right` and `F ∘ Z left` about `z` differ by a full turn if `z` is in `F '' Z.occupied`, else by nothing.
* `TailStep`: the arms are images of beginnings of the banks; the rest of a bank runs along the shore and covers its visited points.
* `PastStep`: a seed is visited before `u` if and only if it is in `F '' Z.occupied`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N67_2Fin

open IGBlueprint IGBlueprint.Lib

/-- `IGBlueprint.stoppedLoop` with the arms of `N56_9Fin` (the same text, equal by `rfl`). -/
def stoppedLoop (K : ℝ) (w : Word) (u : ℂ) (g : HField) (E : Curve) :=
  ((N56_9Fin.stoppedArm K w u g .right).join E).join (N56_9Fin.stoppedArm K w u g .left).rev

/-- `IGBlueprint.exteriorClose` with the arms of `N56_9Fin` (the same text, equal by `rfl`). -/
def exteriorClose (K : ℝ) (w : Word) (u : ℂ) (g : HField) (E : Curve) :=
  E.start = (N56_9Fin.stoppedArm K w u g .right).finish ∧
  E.finish = (N56_9Fin.stoppedArm K w u g .left).finish ∧
  E.openTrace ⊆ halfᶜ ∧ pt 0 ∈ E.trace ∧ pole ∉ E.trace


export IGBlueprint (targetBranch jordanFilling)
export IGBlueprint.Lib.N36_2Fin (Open35_3)
export IGBlueprint.Lib.N56_9Fin (radialPath properShape geometricBanks stoppedBank stopCandidates matchingAccess stoppedArm stoppingLaw)
export IGBlueprint.Fusion (joined changed)

/-! ### The statement -/

section Rep

/-- A choice of the rooted fillings. -/
abbrev Rooting := ℝ → Side → HGraph

/-- `Fusion.block`. -/
def block (R : Rooting) (d : Fusion) := (R d.K (Fusion.side d) (Fusion.unsigned d)).map (Fusion.chart d)

/-- `Fusion.inserted`. -/
def inserted (R : Rooting) (d : Fusion) (X : Curve) :=
  Fusion.marked d ∧ X.singleBlock (Fusion.cell d) ∧ X.inBlock (Fusion.cell d) = block R d ∧
    (block R d).start = (Fusion.past d).finish ∧ (block R d).finish = (Fusion.past d).finish

def chordInsertions (R : Rooting) (K : ℝ) (w : Word) (g : HField) (z : SeedList) (a : Curve) :=
  let c := graphPath K w g
  let B := fusedAt K w g ∘ z
  c.singleBirths ∧ frontier half ⊆ c.trace ∧ volume c.finiteTrace = 0 ∧
    c.faces = range (fun i => Fusion.cell (B i)) ∧
    ∃ T, a.collapse half pole c T ∧
      ∀ i, let d := B i
           inserted R d a ∧
           ∃ t, c.born (Fusion.cell d) t ∧ c.part 0 t = Fusion.past d ∧
             ∀ s ∈ unitInterval, T s = t ↔ s ∈ Icc (a.firstIn (Fusion.cell d)) (a.lastIn (Fusion.cell d))

def insertsInChord (R : Rooting) (K : ℝ) (w : Word) (G : HGraph) :=
  jordanFilling K w G ∧
    ∀ z, inHalf z → ∀ᵐ g ∂w.field K, chordInsertions R K w g z (G g)

def insertedFill (R : Rooting) (K : ℝ) (w : Word) := Classical.epsilon (insertsInChord R K w)

/-- For `R = rootFill` this is the function of 49.4. -/
theorem insertedFill_typed : insertedFill N49_2Fin.rootFill = N51_3Fin.insertedFill := rfl

/-- **67.2**. -/
def Statement (R : Rooting) : Prop := ∀ (K : ℝ) (w : Word) (u : ℂ)
    (_hK : narrow K) (_hw : w.filling K) (_hu : u ∈ H),
    ∀ᵐ g ∂w.field K,
      let A := insertedFill R K w g
      let X := targetBranch K w (pt u) g
      let t := A.firstTime {pt u}
      (∀ s : Side,
        let B := (stoppedBank K w u g s).after (stoppedArm K w u g s)
        B.start = (stoppedArm K w u g s).finish ∧
        B.finish = pt 0 ∧ B.trace ⊆ closure s.opp.physicalRay ∧
        ∀ y ∈ X.trace ∩ s.opp.physicalRay, y ∈ B.trace) ∧
      ∀ E, exteriorClose K w u g E → ∀ z ∈ H,
        let Y := stoppedLoop K w u g E
        pt z ∉ Y.trace → ∀ v ∈ A.times (pt z),
          Y.winds z (if v < t then 1 else 0)

/-! ### The inputs -/

/-- The first clause of **49.4**. -/
def Open49_4 (R : Rooting) : Prop := ∀ (K : ℝ) (w : Word) (_hK : narrow K) (_hw : w.filling K), insertsInChord R K w (insertedFill R K w)

/-- `Fusion.rootedPast`. -/
def rootedPast (R : Rooting) (d : Fusion) :=
  let F := coverIn d.u
  let V := changed d
  let X := (block R d).byLabel d.u
  let E := Fusion.cell d \ F '' V.rim
  X.trace ∩ E = (F '' V.occupied) ∩ E ∧
  InjOn F (interior V.closed) ∧
  InjOn F (interior (joined d).closed) ∧
  InjOn F (joined d).occupied ∧
  Disjoint (F '' (joined d).occupied) (F '' (joined d).rim) ∧
  ∀ C ∈ (joined d).disks,
    IsComp (half \ F '' (joined d).rim) (F '' C.U) ∧
    ∀ B ∈ (joined d).disks, C ≠ B → Disjoint (F '' C.U) (F '' B.U)

/-- **64.7**. -/
def Open64_7 (R : Rooting) : Prop := ∀ (K : ℝ) (w : Word) (u : ℂ) (_hK : narrow K) (_hw : w.branching K) (_hu : u ∈ H),
    ∀ᵐ g ∂w.field K, rootedPast R (fusedAt K w g u)

end Rep

/-! ### The steps -/

section Steps

/-- What the deterministic steps use, at one field. `A` is the filling, `z` a dense list with the point `u`. -/
structure Sit (R : Rooting) (K : ℝ) (w : Word) (u : ℂ) (g : HField) (z : SeedList) (A : Curve) : Prop where
  pos : u ∈ H
  good : N65_2Fin.Good (fusedAt K w g u)
  chd : N49_4Fin.Chd (graphPath K w g)
  list : inHalf z
  mem : u ∈ range z
  ins : chordInsertions R K w g z A
  start : A.start = pt 0
  finish : A.finish = pole
  dense : A.denseVisits z
  shape : properShape K w u g (geometricBanks K w u g)
  stop : stoppingLaw K w u g
  glue : N64_5Fin.glue (fusedAt K w g u)
  past : rootedPast R (fusedAt K w g u)

/-- **The index of a band.** -/
def BandStep : Prop := ∀ (Z : BankPair) (X : Curve) (u z : ℂ), u ∈ H → Z.occupiedAt u X → pole ∉ coverIn u '' Z.rim → pt z ∉ coverIn u '' Z.rim →
  ∀ a : Side → ℝ → ℝ, (∀ s, ContinuousOn (a s) unitInterval ∧ ∀ t ∈ unitInterval, ArgOf (a s t) (value (coverIn u ((Z s).run t)) - z)) →
    a .right 1 - a .right 0 - (a .left 1 - a .left 0) = if pt z ∈ coverIn u '' Z.occupied then fullTurn else 0

/-- **The arms and the remainders of the banks.** -/
def TailStep : Prop := ∀ (R : Rooting) (K : ℝ) (w : Word) (u : ℂ) (g : HField) (z : SeedList) (A : Curve), Sit R K w u g z A → ∀ s : Side,
  let Z := geometricBanks K w u g
  let F := coverIn u
  ∃ τ ∈ Ioo (0 : ℝ) 1, stoppedArm K w u g s = ((Z s).part 0 τ).map F ∧
    (stoppedBank K w u g s).after (stoppedArm K w u g s) = ((Z s).part τ 1).map F ∧
    F '' ((Z s).run '' Icc τ 1) ⊆ closure s.opp.physicalRay \ {pole} ∧
    ∀ y ∈ (targetBranch K w (pt u) g).trace ∩ s.opp.physicalRay, y ∈ F '' ((Z s).run '' Icc τ 1)

/-- **The past of `u` at the seeds.** -/
def PastStep : Prop := ∀ (R : Rooting) (K : ℝ) (w : Word) (u : ℂ) (g : HField) (z : SeedList) (A : Curve), Sit R K w u g z A →
  let Z := geometricBanks K w u g
  ∀ i, pt (z i) ∉ coverIn u '' Z.rim → ∀ v ∈ A.times (pt (z i)), v < A.firstTime {pt u} ↔ pt (z i) ∈ coverIn u '' Z.occupied

end Steps

end IGBlueprint.Lib.N67_2Fin
