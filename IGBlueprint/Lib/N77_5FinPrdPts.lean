import IGBlueprint.S78AnnulusData

/-!
# 77.5, the product clause: the parts

The law of (middle of the first path, exterior part of the second path, pockets) on a pair of ribbons is computed twice: given the
first path (`FirstLaw`, `FirstGeo`) and given the second path (`SecondLaw`, `SecondGeo`). `CleanStep` says that on the event the paths
stay away from each other's ribbon, `RefStep` compares a ribbon with a larger disk (77.3, third clause), `CoreStep` is measurability.
The assembly is in `N77_5FinPrdAsm`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

attribute [-instance] IGBlueprint.curveTopology

namespace IGBlueprint.Lib.N77_5FinPrd

open IGBlueprint

/-- The retained data: the inner stub, the reversed and inverted outer stub, the integer. -/
abbrev Data := Curve × Curve × ℤ

/-- A property of the conditional law of the pair given its retained data, at almost all data whose filled stubs are disjoint. The last
hypothesis (the paths keep the stubs) is what the root has from `stubs_kept`, `tips_free` and `lifts_ordered`. -/
def AtData (Φ : PairParameters → Measure DirectedPair → Curve → Curve → ℤ → Prop) : Prop :=
  ∀ (p : PairParameters), p.good → ∀ (P : Measure DirectedPair), OrderedResampling p P → ∀ (s t : ℚ),
    AEMeasurable (fun x : DirectedPair => retainedPair x.1 s t) P →
    NullMeasurableSet {x : DirectedPair | singleEnds x.1 s t} P →
    ∀ (K : Kernel Data DirectedPair) [IsMarkovKernel K],
      (((P.restrict {x | singleEnds x.1 s t}).map fun x => retainedPair x.1 s t) ⊗ₘ K) =
        (P.restrict {x | singleEnds x.1 s t}).map (fun x => (retainedPair x.1 s t, x)) →
      (∀ᵐ w ∂((P.restrict {x | singleEnds x.1 s t}).map fun x => retainedPair x.1 s t), ∀ᵐ x ∂K w,
        keepsStubs w.1 (invertedReverse w.2.1) w.2.2 x) →
      ∀ᵐ w ∂((P.restrict {x | singleEnds x.1 s t}).map fun x => retainedPair x.1 s t),
        Disjoint (innerFill w.1) (outerFill (invertedReverse w.2.1)) →
          Φ p (K w) w.1 (invertedReverse w.2.1) w.2.2

/-- The first path between the two tips. -/
def mid (A D X : Curve) : Curve := X.between A.finish D.start

/-- The exterior part of the second path and its two pockets. -/
def cutUp (a b : Sph) (Y : Curve) : Curve × (Curve × Curve) := (Y.outerPart a b, Y.pocketPart a b)

/-- The confined paths, with the flanks which the closed ribbon really has. This set is Borel. -/
def core (B : Ribbon) : Set Curve :=
  {A | A.start = B.entry ∧ A.finish = B.exit ∧ A.openTrace ⊆ B.inner ∪ (closure B.inner \ B.outer)}

/-- The lens of the first path which has the tip of the inner stub on its boundary: it lies outside both filled stubs. -/
def BigLens (A X : Curve) (l : Lens) : Prop :=
  l.incident (heldLift X) ((heldLift X).translate 1) ∧ A.finish ∈ closure (pt '' l.physical)

/-- The chart of a lens, read in the sphere. -/
def lensMap (l : Lens) : SphereMap := expPacked ∘ l.chart

/-- **1. Cores.** No path runs along the stubs, so being confined is a Borel event up to a null set. -/
def CoreStep : Prop :=
  AtData fun _ μ A D j => ∀ᵐ x ∂μ, ∀ B C, ribbonPair B C A D j →
    (B.confined (mid A D x.1) ↔ mid A D x.1 ∈ core B) ∧
      (C.confined (x.2.outerPart C.entry C.exit) ↔ x.2.outerPart C.entry C.exit ∈ core C)

/-- **2. Reference.** On a ribbon the chord of the ribbon and the chord of a larger disk with the same two accesses have the same
null events (77.3, third clause, for complete chords). The exit is read at countably many places of the larger chart. -/
def RefStep : Prop :=
  ∀ (q : ℝ), q ∈ Ioo 0 4 → ∀ (w : Word), w.legal → (∀ s r t, 0 ≤ r → 0 ≤ t → w.cum s r = w.cum s t) →
    ∀ (B : Ribbon) (G : Region) (f : SphereMap), B.valid → endsFull B → B.sitsIn f G →
      {z ∈ closure half | f z = B.exit}.Countable → Equivalent (B.reference q w) ((inChart f (chordal q w)).restrict (core B))

/-- **3. Clean.** If both paths are confined, the first one touches no stub and the second one stays off the first ribbon. -/
def CleanStep : Prop :=
  AtData fun _ μ A D j => ∀ᵐ x ∂μ, ∀ B C, ribbonPair B C A D j →
    B.confined (mid A D x.1) → C.confined (x.2.outerPart C.entry C.exit) →
      (mid A D x.1).openTrace ⊆ B.outer ∧ Disjoint x.2.trace B.outer

/-- The middle of the first path runs in a disk away from the stubs. So it touches no stub, and it does not touch itself around 0
(then the big lens would end at that point). -/
def FreeMid (A D X : Curve) : Prop :=
  ∃ (U : Region) (f : SphereMap), IsUniformization f half U ∧ Disjoint U (A.trace ∪ D.trace) ∧ (mid A D X).openTrace ⊆ U

/-- **4. Law given the first path.** The exterior part is the chord of the big lens, the pockets are independent of it, and their law
is one law for all first paths with these stubs whose middle runs in a disk. -/
def FirstLaw : Prop :=
  AtData fun p μ A D _ => ∃ (a b : Sph) (Z : Measure (Curve × Curve)), IsFiniteMeasure Z ∧
    Conditional μ Prod.fst Prod.snd fun X M =>
      FreeMid A D X → ∀ l, BigLens A X l →
        lensMap l (pt 0) = a ∧ lensMap l pole = b ∧
          HasLawOn M (cutUp a b) ((inChart (lensMap l) (chordal p.q p.word)).prod Z)

/-- **5. Geometry given the first path.** The second ribbon sits in the big lens, with the same two accesses. -/
def FirstGeo : Prop :=
  ∀ (A D : Curve) (j : ℤ) (x : DirectedPair) (B C : Ribbon), Disjoint (innerFill A) (outerFill D) →
    keepsStubs A D j x → ribbonPair B C A D j → (mid A D x.1).openTrace ⊆ B.outer →
      ∃ l, BigLens A x.1 l ∧ C.sitsIn (lensMap l) (pt '' l.physical)

/-- `f` is a chart of a component of the complement of the stubs and the second path, from tip to tip, each read once. -/
def TipChart (A D Y : Curve) (G : Region) (f : SphereMap) : Prop :=
  IsComp (A.trace ∪ D.trace ∪ Y.trace)ᶜ G ∧ ChordChart f G A.finish D.start ∧
    (∀ z ∈ closure half, f z = A.finish → z = pt 0) ∧ ∀ z ∈ closure half, f z = D.start → z = pole

/-- **6. Law given the second path.** In the component which has both tips, the middle of the first path has the null events of the
chord without weights. -/
def SecondLaw : Prop :=
  AtData fun p μ A D _ => Conditional μ Prod.snd (fun x => mid A D x.1) fun Y M =>
    ∀ G f, TipChart A D Y G f →
      Equivalent (M.restrict {m | m.openTrace ⊆ G}) (inChart f (chordal p.q .bare))

/-- **7. Geometry given the second path.** The first ribbon sits in the component which has both tips. -/
def SecondGeo : Prop :=
  ∀ (A D : Curve) (j : ℤ) (x : DirectedPair) (B C : Ribbon), Disjoint (innerFill A) (outerFill D) →
    keepsStubs A D j x → ribbonPair B C A D j → Disjoint x.2.trace B.outer →
      ∃ G f, TipChart A D x.2 G f ∧ B.sitsIn f G

/-- The product clause. -/
def Goal : Prop :=
  AtData fun p μ A D j => ∃ Z : Sph → Sph → Measure (Curve × Curve), (∀ a b, IsFiniteMeasure (Z a b)) ∧
    ∀ B C, ribbonPair B C A D j → Positive μ {x | inStubRibbons B C x} →
      Equivalent ((μ.restrict {x | inStubRibbons B C x}).map fun x =>
          (x.1.between B.entry B.exit, x.2.outerPart C.entry C.exit, x.2.pocketPart C.entry C.exit))
        ((B.reference p.q .bare).prod ((C.reference p.q p.word).prod (Z C.entry C.exit)))

end IGBlueprint.Lib.N77_5FinPrd
