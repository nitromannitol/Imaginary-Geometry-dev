import IGBlueprint.S48ReverseData
import IGBlueprint.S62ChordsData
import IGBlueprint.S66ProperData
import IGBlueprint.S49RootData
import IGBlueprint.Lib.N33_1RepDefs

/-!
# Node 56.9: definitions, inputs and steps

The section `Rep` repeats, word for word, the author's definitions which read his `radialTarget` (`Targets.lean`: one jointly measurable
choice `jointDisk`) or his `stopCandidates` (`LowStopsData.lean`: the landing is on the shore `s.opp`, on the sheet `s.select 0 (-1)`).
These two are the only definitions below 56.9 whose text differs from the frozen one. `Main56_9` is his statement of 56.9.

Inputs. `Open51_3` and `Open67_1` are his statements of 51.3 and 67.1. `Used66_3` is the part of his 66.3 (`lowerProper K w u`) which is
used: `liftedGeometry`, and the first clause of `actualParentBanks` for the geometric banks (the part of a bank before the real line is the
ordinary ray). 51.3 is needed since `treeFill` is a choice; 66.3 and 67.1 since the codes are cut out of `geometricBanks` at `matchingAccess`.

Steps.
* `StemStep`: the ordinary rays of one angle from a dense list, as curves up to the real line, determine the field (26.3).
* `CodeStep`: the interior part of a stopped arm is the interior part of its bank (deterministic).
* `ArmStep`: the stopped arms are measurable.
* `TargetStep`: the branches to prescribed targets are measurable.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N56_9Fin

export IGBlueprint.Lib.N33_1Rep (radialTarget interiorTarget)

/-! ### The author's definitions -/

section Rep

def targetBranch (K : ℝ) (w : Word) (y : Sph) (h : HField) :=
  if y = pt 0 then Curve.const (pt 0)
  else if y = pole then graphPath K w h
  else if y ∈ half then interiorTarget K w (value y) h
  else boundaryTarget K w (value y).re h

def FillingGraph (K : ℝ) (w : Word) (G : HGraph) :=
  let J := w.field K
  Measurable G ∧ Recovers J G id ∧
  (∀ᵐ h ∂J, (G h).start = pt 0 ∧ (G h).finish = pole ∧ (G h).times pole = {1} ∧
    (G h).trace = closure half ∧ (G h).blocks half ∧ (G h).fillsBefore half pole) ∧
  (∀ v ∈ closure half, ∀ᵐ h ∂J, (G h).projectsTo half v (targetBranch K w v h)) ∧
  ∀ z : SeedList, inHalf z → ∀ᵐ h ∂J, (G h).denseVisits z

def physicalFilling (K : ℝ) (w : Word) (G : HGraph) (f : SphereMap) (U : Window) :=
  let J := w.field K
  let Y := fun h => (G h).map f
  AEMeasurable (areaPath U ∘ Y) J ∧
  (∀ᵐ h ∂J, (Y h).fillsByArea U) ∧ Recovers J Y id ∧
  (∀ a, Lift (points U) (localCoord (InverseOn f half)) a →
    Recovers J Y (fieldIn U f a K) ∧ Recovers J (fieldIn U f a K) Y) ∧
  ∀ v ∈ closure half, ∀ᵐ h ∂J,
    (Y h).projectsTo (onSphere U) (f v) ((targetBranch K w v h).map f)

def rootBranch (K : ℝ) (s : Side) (x : ℝ) (v : Sph) (h : HField) :=
  (targetBranch K (s.rootWord K) (rootBack x v) (rootSigned K x h)).map (rootMap x)

def rootCut (s : Side) (K : ℝ) (u : ℂ) (ε : ℝ) (g : HField) : OneCut :=
  let r := radialTarget K (s.rootWord K) u g
  let i := s.select 3 1
  ⟨u, r, i, sInf {t : ℝ≥0 | r.V i t - r.W t = s.select (fullTurn - ε) ε}⟩

def rooted (K : ℝ) (s : Side) (G : HGraph) :=
  let P := s.rootLaw K
  let w := s.rootWord K
  Measurable G ∧ Recovers P G id ∧ w.branching K ∧ w.balance K = 0 ∧
  (∀ᵐ h ∂P, IsChord half pole pole (G h) ∧ (G h).trace = closure half) ∧
  (∀ z, inHalf z → ∀ᵐ h ∂P, (G h).denseVisits z) ∧
  (∀ x, HasLawOn P (rootSigned K x) (w.field K) ∧
    ∀ v ∈ closure half, ∀ᵐ h ∂P, (G h).projectsTo half v (rootBranch K s x v h)) ∧
  (∀ u ∈ H, ∀ ε ∈ Ioo 0 fullTurn, ∀ᵐ h ∂P,
    let g := rootSigned K 0 h
    (rootCut s K u ε g).resolves K g ((G h).map exchange)) ∧
  ∀ x : ℝ, ∀ a : ℝ, 0 < a → ∀ᵐ h ∂P,
    let F := translate x ∘ dilation a
    (G (pullAdd hWin (localCoord F) 0 h)).map F = G h

def rootFill (K : ℝ) (s : Side) := Classical.epsilon (rooted K s)

structure Fusion where
  K : ℝ
  w : Word
  u : ℂ
  g : HField

namespace Fusion

def r (d : Fusion) := radialTarget d.K d.w d.u d.g
def a (d : Fusion) := d.w.circular d.K d.u
def time (d : Fusion) := d.r.firstFull d.a
def side (d : Fusion) := d.r.fusionSide d.a

def past (d : Fusion) := (d.r.arc d.time).map (diskToHalf d.u)
def cell (d : Fusion) := d.past.atPoint d.u

def valid (d : Fusion) :=
  0 < d.time ∧ IsLeast {t | d.r.allFused d.a t} d.time ∧
    pt d.u ∈ d.cell ∧ ¬ d.past.collarAt d.cell ∧
    ∀ B, Curve.StrictPrefix B d.past → B.collarAt (B.atPoint d.u)

def W (d : Fusion) := d.r.W d.time

def F (d : Fusion) := atInfinity (fun z => cis d.W*z) ∘ roundIn Complex.I

def chart (d : Fusion) :=
  diskToHalf d.u ∘ atInfinity (d.r.inv d.time) ∘ d.F

def arg (d : Fusion) (z : ℂ) :=
  d.W-fullTurn-π/2 + 2*(1-localCoord (roundIn Complex.I) z).arg

def unsigned (d : Fusion) :=
  let h := d.r.rechart 0 (chi d.K) 0 d.time (diskTargetField d.K d.u d.g)
  Neg.neg (coordField hWin (localCoord d.F) d.arg (chi d.K) h)

def marked (d : Fusion) :=
  d.valid ∧ Extended d.chart half d.cell ∧ d.chart pole = d.past.finish ∧
    d.chart (pt Complex.I) = pt d.u ∧ d.F pole = cpt d.W ∧
    Lift H (localCoord d.F) d.arg ∧
    ∀ i : d.a.Idx, d.r.gap d.a i d.time = d.side.select fullTurn 0

def block (d : Fusion) := (rootFill d.K d.side d.unsigned).map d.chart

def inserted (d : Fusion) (X : Curve) :=
  d.marked ∧ X.singleBlock d.cell ∧ X.inBlock d.cell = d.block ∧
    d.block.start = d.past.finish ∧ d.block.finish = d.past.finish

end Fusion

def fusedAt (K : ℝ) (w : Word) (g : HField) (z : ℂ) : Fusion := ⟨K,w,z,g⟩

def chordInsertions (K : ℝ) (w : Word) (g : HField) (z : SeedList) (a : Curve) :=
  let c := graphPath K w g
  let B := fusedAt K w g ∘ z
  c.singleBirths ∧ frontier half ⊆ c.trace ∧ volume c.finiteTrace = 0 ∧
    c.faces = range (fun i => (B i).cell) ∧
    ∃ T, a.collapse half pole c T ∧
      ∀ i, let d := B i
           d.inserted a ∧
           ∃ t, c.born d.cell t ∧ c.part 0 t = d.past ∧
             ∀ s ∈ unitInterval, T s = t ↔ s ∈ Icc (a.firstIn d.cell) (a.lastIn d.cell)

def jordanFilling (K : ℝ) (w : Word) (G : HGraph) :=
  FillingGraph K w G ∧
  ∀ (U : Window) (a b : Sph) (f : SphereMap),
    Bornology.IsBounded (points U) → StripChart f (onSphere U) a b →
      physicalFilling K w G f U

def insertsInChord (K : ℝ) (w : Word) (G : HGraph) :=
  jordanFilling K w G ∧
    ∀ z, inHalf z → ∀ᵐ g ∂w.field K, chordInsertions K w g z (G g)

def insertedFill (K : ℝ) (w : Word) := Classical.epsilon (insertsInChord K w)

def boundaryTree (K : ℝ) (w : Word) (e : BoundaryList) (g : HField) : BoundaryTree :=
  fun i => targetBranch K w (e i) g

namespace BoundaryTree

def decodes (T : BoundaryTree) (d : Fusion) :=
  d.marked ∧ d.cell = T.face d.u ∧ d.past.trace ⊆ T.skeleton ∧
    ∀ A, Curve.StrictPrefix A d.past → ∃ i, A.Prefix (T i)

def position (T : BoundaryTree) (v : Curve → ℝ) (d : Fusion) :=
  sSup (v '' {A ∈ T.events | A.StrictPrefix d.past})

end BoundaryTree

/-- `BoundaryTree.position B`, `BoundaryTree.decodes B` stand for the author's `B.position`, `B.decodes`. -/
def tourInsertions (K : ℝ) (w : Word) (g : HField) (e : BoundaryList) (z : SeedList)
    (X : Curve) :=
  let B := boundaryTree K w e g
  let D := fusedAt K w g ∘ z
  ∃ (Z : Curve) (v : Curve → ℝ) (T : ℝ → ℝ),
    let t := BoundaryTree.position B v ∘ D
    B.tours e Z v ∧ erasureClock T ∧ closure (range t) = unitInterval ∧
    (∀ i j, t i = t j ↔ (D i).cell = (D j).cell) ∧
    (∀ i, let d := D i
          BoundaryTree.decodes B d ∧ d.inserted X ∧ Z.run (t i) = d.past.finish ∧
            ∀ s ∈ unitInterval, T s = t i ↔
              s ∈ Icc (X.firstIn d.cell) (X.lastIn d.cell)) ∧
    (∀ s ∈ unitInterval, ¬flatInterior T s → X.run s = Z.run (T s)) ∧
    ∀ s ∈ unitInterval, ∀ r ∈ unitInterval, s < r → T s = T r → T s ∈ range t

def toursBoundary (K : ℝ) (w : Word) (G : HGraph) :=
  jordanFilling K w G ∧
  ∀ e : BoundaryList, e.good → ∀ z, inHalf z →
    ∀ᵐ g ∂w.field K, tourInsertions K w g e z (G g)

def treeFill (K : ℝ) (w : Word) := Classical.epsilon (toursBoundary K w)

def radialPath (K : ℝ) (w : Word) (u : ℂ) (g : HField) :=
  (radialTarget K w u g).path

def fullLift (K : ℝ) (w : Word) (u : ℂ) (g : HField) :=
  coverTrace u (radialPath K w u g)

def properShape (K : ℝ) (w : Word) (u : ℂ) (g : HField) (Z : BankPair) :=
  let A := radialPath K w u g
  let X := fullLift K w u g
  X.liftsFrom u A ∧ X.finish = pt 0 ∧ X.times (pt 0) = {1} ∧
  (∀ Y : Curve, Y.liftsFrom u A → X = Y) ∧ Z.occupiedAt u X

def geometricBanks (K : ℝ) (w : Word) (u : ℂ) (g : HField) :=
  Classical.epsilon (properShape K w u g)

def liftedGeometry (K : ℝ) (w : Word) (u : ℂ) :=
  let B := geometricBanks K w u
  AEMeasurable B (w.field K) ∧ AEMeasurable (fullLift K w u) (w.field K) ∧
  ∀ᵐ g ∂w.field K, properShape K w u g (B g) ∧
    ∀ Z, properShape K w u g Z → Z = B g

def stoppedBank (K : ℝ) (w : Word) (u : ℂ) (g : HField) (s : Side) :=
  (geometricBanks K w u g s).map (coverIn u)

def stopCandidates (K : ℝ) (w : Word) (u : ℂ) (g : HField)
    (s : Side) (X : Curve) :=
  {a : StopAccess | a.isMatching K w s.opp X ∧ a.sheet = s.select 0 (-1) ∧
    ∃ t ∈ Ioo (0 : ℝ) 1,
      let v := (geometricBanks K w u g s).run t
      a.vertex = coverIn u v ∧ lapOf v ∈ Ioo (a.sheet : ℝ) (a.sheet+1) ∧
      (X.part 0 a.time) = ((geometricBanks K w u g s).part 0 t).map (coverIn u)}

def matchingAccess (K : ℝ) (w : Word) (u : ℂ) (g : HField) (s : Side) :=
  let X := stoppedBank K w u g s
  Classical.epsilon fun a : StopAccess =>
    a ∈ stopCandidates K w u g s X ∧
      IsLeast (StopAccess.time '' stopCandidates K w u g s X) a.time

def stoppedArm (K : ℝ) (w : Word) (u : ℂ) (g : HField) (s : Side) :=
  (stoppedBank K w u g s).part 0 (matchingAccess K w u g s).time

def stoppingLaw (K : ℝ) (w : Word) (u : ℂ) (g : HField) :=
  ∀ s : Side,
    let X := stoppedBank K w u g s
    let a := matchingAccess K w u g s
    let A := stopCandidates K w u g s X
    a ∈ A ∧ IsLeast (StopAccess.time '' A) a.time ∧
      ∃ t ∈ Ioo (0 : ℝ) 1,
        let Y := (geometricBanks K w u g s).part 0 t
        Y.Simple ∧ Y.map (coverIn u) = stoppedArm K w u g s

def stopsExchange (K : ℝ) (w : Word) (u : ℂ) (g : HField) :=
  let v := localCoord exchange u
  ∀ s : Side, stoppedArm K (w.complement K) v (exchangeSigned K g) s.opp =
    (stoppedArm K w u g s).map exchange

def stoppedCode (K : ℝ) (w : Word) (z : SeedList) (g : HField) :=
  fun i (s : Side) => stoppedArm K w (z i) g s

def interiorCode (K : ℝ) (w : Word) (z : SeedList) (g : HField) :=
  fun i (s : Side) =>
    (stoppedArm K w (z i) g s).through (frontier half)

def tourTargets (K : ℝ) (w : Word) (v : Sph) (g : HField) :=
  (treeFill K w g,targetBranch K w v g)

/-- **56.9**, the author's statement. -/
def Main56_9 : Prop := ∀ (K : ℝ) (w : Word) (z : SeedList)
    (_hK : narrow K) (_hw : w.stoppedProfile K) (_hz : inHalf z),
    Recovers (w.field K) (interiorCode K w z) (treeFill K w) ∧
    Recovers (w.field K) (stoppedCode K w z) (treeFill K w) ∧
    ∀ v ∈ closure half, Recovers (w.field K) (interiorCode K w z) (tourTargets K w v)

/-! ### The inputs -/

/-- **51.3**, the author's statement. -/
def Open51_3 : Prop := ∀ (K : ℝ) (w : Word) (_hK : narrow K) (_hw : w.twoEnded K),
    toursBoundary K w (treeFill K w) ∧
    (∀ G, toursBoundary K w G → G =ᵐ[w.field K] treeFill K w) ∧
    (w.filling K → treeFill K w =ᵐ[w.field K] insertedFill K w)

/-- **67.1**, the author's statement. -/
def Open67_1 : Prop := ∀ (K : ℝ) (w : Word) (u : ℂ)
    (_hK : narrow K) (_hw : w.stoppedProfile K) (_hu : u ∈ H),
    (w.complement K).stoppedProfile K ∧
    HasLawOn (w.field K) (exchangeSigned K) ((w.complement K).field K) ∧
    ∀ᵐ g ∂w.field K, stoppingLaw K w u g ∧ stopsExchange K w u g

/-- The part of the author's **66.3** which is used: the geometric banks, and their parts before the real line. -/
def Used66_3 : Prop := ∀ (K : ℝ) (w : Word) (u : ℂ)
    (_hK : narrow K) (_hw : w.branching K) (_hu : u ∈ H),
    liftedGeometry K w u ∧
    ∀ᵐ g ∂w.field K, ∀ s : Side, ((geometricBanks K w u g s).map (coverOut u)).through (frontier half) =
      (outwardArrival K w u (s.θ + π) g).stem

end Rep

/-! ### The steps -/

/-- **The ordinary rays of one angle, as curves up to the real line, determine the field.** -/
def StemStep : Prop := ∀ (k θ : ℝ) (b : Steps) (z : SeedList), flowing k → b.valid → denseList hWin z →
  Recovers b.law (fun h i => halfPath k θ b (z i) h) id

/-- **The stop is not before the first real point of the bank** (deterministic). -/
def CodeStep : Prop := ∀ (K : ℝ) (w : Word) (u : ℂ) (g : HField), u ∈ H →
  properShape K w u g (geometricBanks K w u g) → stoppingLaw K w u g → ∀ s : Side,
    (stoppedArm K w u g s).through (frontier half) =
      (((geometricBanks K w u g s).map (coverOut u)).through (frontier half)).map exchange

/-- **The stopped arms are measurable.** -/
def ArmStep : Prop := ∀ (K : ℝ) (w : Word) (u : ℂ), u ∈ H → AEMeasurable (geometricBanks K w u) (w.field K) →
  (∀ᵐ g ∂w.field K, properShape K w u g (geometricBanks K w u g)) → (∀ᵐ g ∂w.field K, stoppingLaw K w u g) →
    ∀ s : Side, AEMeasurable (fun g => stoppedArm K w u g s) (w.field K)

/-- **The branches to prescribed targets are measurable.** At an interior target the branch is the image of the lift `fullLift`. -/
def TargetStep : Prop := ∀ (K : ℝ) (w : Word) (v : Sph), 0 < K → w.ordered → v ∈ closure half →
  (∀ u ∈ H, liftedGeometry K w u) → AEMeasurable (targetBranch K w v) (w.field K)

end IGBlueprint.Lib.N56_9Fin
