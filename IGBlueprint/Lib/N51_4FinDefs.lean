import IGBlueprint.S57RootedData
import IGBlueprint.Lib.N57_2FinDefs
import IGBlueprint.Lib.N49_1FinCha

/-!
# Node 51.4: the statement in the agreed wording, and the steps

`targetGerm` cuts one bank at a ball about `0` in the plane and the other one at a ball in the half-plane of the cut. `Statement` is the
text on which both groups agreed: both banks are cut at the first exit from the same physical ball about the target
(`awayFrom`), and one lift `Φ` of the chart of the cut is used for both banks (`liftsTo`). `W.encloses` determines the pair `W`. Everything
else is the text.

`FieldLaw` (theorem `n51_4_field`) is not a part of the agreed text: after the cut the field is the unweighted one, given the past.

Inputs: `Open35_3`, and of 50.2 the first clause (`Used50_2`). 40.4, 49.2 and 51.1 as statements are not needed.

The steps.
* `CutStep`: almost surely the cut exists after the fusion, the path after it is the plain path of the field after the cut, and `FieldLaw`: the
  field after the cut is the plain field given the past.
* `CondStep` (measure theory): a law given the banks of the later field is a law given the past and these banks.
* `ChartStep` (deterministic): the path after the cut is the image of its lift; the banks agree near the target.
* `CritStep`: a disk of the plain path has the critical word.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N51_4Fin

open IGBlueprint IGBlueprint.Lib
export IGBlueprint (awayFrom)
export IGBlueprint.OneCut (liftsTo)
export IGBlueprint.Fusion (piCut targetGerm)
export IGBlueprint (radialTarget interiorTarget interiorGraph)
export IGBlueprint (targetBranch)
export IGBlueprint.Lib.N36_2Fin (Open35_3)
export IGBlueprint.Lib.N56_9Fin (radialPath fullLift properShape geometricBanks liftedGeometry)
export IGBlueprint (coverGraphs)
export IGBlueprint.Lib.N57_2Fin (Used50_2)

section Rep

/-- **51.4** in the agreed wording. -/
def Statement : Prop := ∀ (K : ℝ) (w : Word) (e : BoundaryList) (u : ℂ)
    (_hK : narrow K) (_hw : w.branching K) (_he : e.good) (_hu : u ∈ H),
    let d := fun g => fusedAt K w g u
    let c := piCut ∘ d
    let field := fun g => (c g).field K g
    let Z := fun g => geometricBanks K .bare (c g).v (field g)
    Conditional (w.field K)
      (fun g => (Fusion.code (d g),oneMark (Fusion.r (d g)) (c g).index (c g).t,Z g)) id
      (fun z M => ∃ D, coverGraphs K .bare (cis (π/2)) z.2.2 D
         (M.map field) ∧ ∀ B ∈ z.2.2.disks, criticalDisk K (D B)) ∧
    ∀ᵐ g ∂w.field K, targetGerm (d g) (c g)

end Rep

/-! ### The law after the cut -/

/-- The cut and the field after it. -/
abbrev cc (K : ℝ) (w : Word) (u : ℂ) (g : HField) : OneCut := piCut (fusedAt K w g u)

abbrev cf (K : ℝ) (w : Word) (u : ℂ) (g : HField) : HField := (cc K w u g).field K g

/-- The past at the cut: the code of the fusion, and the driver and the mark up to the cut. -/
abbrev cp (K : ℝ) (w : Word) (u : ℂ) (g : HField) :=
  (Fusion.code (fusedAt K w g u), oneMark (Fusion.r (fusedAt K w g u)) (cc K w u g).index (cc K w u g).t)

/-- **The field after the cut is the plain field**, given the past. -/
def FieldLaw (K : ℝ) (w : Word) (u : ℂ) : Prop := Given (w.field K) (cp K w u) (cf K w u) fun _ => Word.bare.field K

/-- The path after the cut `c` is the turned plain path of the field `h`. -/
def AfterCut (K : ℝ) (c : OneCut) (h : HField) : Prop :=
  ∀ t : ℝ≥0, (radialTarget K .bare c.v h).W t = c.r.W (c.t + t) + (2*π - c.V)

/-- **The cut after the fusion.** -/
def CutStep : Prop := Open35_3 → ∀ K w, narrow K → w.branching K → ∀ u ∈ H, FieldLaw K w u ∧
  ∀ᵐ g ∂w.field K, Fusion.time (fusedAt K w g u) < (cc K w u g).t ∧ (cc K w u g).gap = π ∧ AfterCut K (cc K w u g) (cf K w u g)

/-- **Given the past and a function of the later field** (measure theory). -/
def CondStep : Prop := ∀ {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y] (P ν : Measure HField) [IsProbabilityMeasure P]
  [IsProbabilityMeasure ν] (F : HField → X) (G : HField → HField) (Z : HField → Y) (R : Y → Measure HField → Prop),
  Given P F G (fun _ => ν) → Conditional ν Z id R →
    Conditional P (fun g => (F g, Z (G g))) id fun z M => R z.2 (M.map G)

/-- **The disks of the plain path are critical** (deterministic). -/
def CritStep : Prop := ∀ (K : ℝ) (u : ℂ) (Z : BankPair) (C : Chamber) (d : RoundCell), narrow K → u ∈ H →
  d.coverValid K .bare u Z C → criticalDisk K d

/-! ### Deterministic steps -/

/-- **The path after a cut is the image of the later lift.** -/
def ChartStep : Prop := ∀ (c : OneCut) (r' : Radial), N49_1Fin.Cu c → N47_2Fin.Whole c.r → N23_1Fin.AllGen c.r.W → c.r.W 0 = 2 * c.u.arg →
  N47_2Fin.Whole r' → N23_1Fin.AllGen r'.W → r'.W 0 = 2 * c.v.arg → (∀ t : ℝ≥0, r'.W t = c.r.W (c.t + t) + (2*π - c.V)) →
    ∃ Φ : SphereMap, liftsTo c c.u Φ ∧
      (c.r.path.map (diskToHalf c.u)).after ((c.r.arc c.t).map (diskToHalf c.u)) = (coverTrace c.v r'.path).map (c.f ∘ coverIn c.v) ∧
      ∀ Z' : BankPair, Z'.occupiedAt c.v (coverTrace c.v r'.path) →
        ∃ r > 0, ∀ W : BankPair, W.encloses (coverTrace c.u c.r.path) → ∀ s,
          (W s).through (awayFrom c.u r) = ((Z' s).map Φ).through (awayFrom c.u r)

end IGBlueprint.Lib.N51_4Fin
