import IGBlueprint.S53ReadingsData
import IGBlueprint.Lib.N53_1FinDefs
import IGBlueprint.Lib.N50_2FinDefs

/-!
# Node 53.3: real target readings below eight: the statement and its steps

All objects are written for a filling `G` in place of `plainFill K`, as in `Lib/N53_1FinDefs.lean`.

`Typed`: the text of the shared repository. Its first clause asks that `ConeVisits.record` be measurable; the last entry of the record is
`outerPatch`, which picks a period representative with a choice at the random window (the fault found in 46.2). `Corrected`: the same text with the
corrected record `N46_2Fin.record'`, whose last entry is the field outside in the pin outside.

The steps; each of them stands alone:
* `HeightStep`: the two heights of the harmonic function of the marks (elementary).
* `LocStep`: the vertex is read from the traces of the lifted prefixes, or from the access at infinity.
* `MeasStep`: the disk view is read from the record.
* `ReadStep`: the conditional mean, seen in the disk, is the harmonic function of the two marks (the main step).
* `KnownStep`: the conditional mean is read from the record alone. `LawStep`: the conditional law in the disk.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N53_3Fin

open scoped IGBlueprint.Lib.N46_2Fin

open IGBlueprint IGBlueprint.Lib
export IGBlueprint.ThinCut (driver feet)
export IGBlueprint.OuterView (fresh circleAt)
export IGBlueprint.Lib.N53_1Fin (Inp Labels lowVisits atField filledFix filledVer dom)
export IGBlueprint.Lib.N46_2Fin (record')

/-! ### The view of a cut, with the driver of the shared repository -/

/-- `OuterView.valid`, for a filling `G`. -/
def valid (G : HGraph) (o : OuterView) (c : ThinCut) :=
  N53_1Fin.valid G c ∧ feet c ∧ normalizedDisk (dom G c) o.time o.f ∧
    ContinuousOn o.f (closure disc) ∧ Continuous o.impression ∧
    o.w - o.v ∈ Icc 0 fullTurn ∧ ∀ j, circleAt o c j

/-! ### The statements -/

section Rep

variable (K : ℝ) (G : HGraph) (p : Seed) (z : SeedList)

/-- The marked cut at the visit to the label `i`, in the section pinned outside. -/
def cutAt (i : ℕ) (h : WPField p.r) : ThinCut := (lowVisits K G p z).thinAt K h i ((lowVisits K G p z).pin h i)

/-- The conclusion of 53.2. -/
def views : Prop :=
  let d := lowVisits K G p z
  ∀ᵐ h ∂wpField p.r, ∀ i, h ∈ d.visited i → ∀ n, ∃ o : OuterView, valid G o (d.thinAt K h i n)

/-- `lowReadings`, for a filling `G` and a record `Z`. -/
def readingsFor {X : Type} [MeasurableSpace X] (Z : ConeVisits p (WPField p.r) → ℕ → WPField p.r → X) (i : ℕ) : Prop :=
  let d := lowVisits K G p z
  let Q := d.event (wpField p.r) i
  let Z := Z d i
  let H₀ := d.realField i
  let q := p.exteriorSeed K
  let A := fun h => points (d.target h i)
  ∃ (o : WPField p.r → OuterView) (M : WPField p.r → PlaneField),
    Recovers Q Z (OuterView.data ∘ o) ∧
    GreenGiven Q (readSigma Q Z) H₀ M A ∧
    (∀ᵐ h ∂Q,
      let c := d.thinAt K h i (d.pin h i)
      valid G (o h) c ∧ (o h).locates c ∧ (o h).heights K p ∧
        (o h).read p (M h) = regular dWin ((o h).mean q)) ∧
    Given Q (fun h => (Z h,CircleWord.reciprocal (o h).w (o h).v q.ρ))
      (fun h => (o h).read p (H₀ h))
      (fun y => gffLaw dWin (y.2.harmonic K (q.C+q.P)))

end Rep

/-- **53.2 in the wording of the shared main.** -/
def Open53_2 : Prop := ∀ (K : ℝ) (p : Seed) (z : SeedList), narrow K → p.sector K → DenseRange z → (∀ i, z i ≠ 0) →
  views K (N36_2Fin.plainFill K) p z

/-- **53.3 in the wording of the shared main.** -/
def Typed : Prop := ∀ (K : ℝ) (p : Seed) (z : SeedList), narrow K → p.sector K → DenseRange z → (∀ i, z i ≠ 0) →
  ∀ i, readingsFor K (N36_2Fin.plainFill K) p z (fun d => d.record) i

/-- **53.3, corrected**: the record has the field outside in the pin outside. -/
def Corrected : Prop := ∀ (K : ℝ) (p : Seed) (z : SeedList), narrow K → p.sector K → DenseRange z → (∀ i, z i ≠ 0) →
  ∀ i, readingsFor K (N36_2Fin.plainFill K) p z (fun d => record' d) i

/-! ### What is used of the inputs -/

/-- The conclusions of 53.1 and 53.2 for one filling, cone and list. The projection test itself is not used. -/
structure Env (K : ℝ) (G : HGraph) (p : Seed) (z : SeedList) : Prop where
  inp : Inp K G
  sector : p.sector K
  lab : Labels z
  adm : (lowVisits K G p z).admissible (wpField p.r)
  tst : (lowVisits K G p z).tested (wpField p.r)
  cone : ∀ᵐ h ∂wpField p.r, atField K G p z h
  view : views K G p z

/-- A mean of the field, given a record `Z` and the mean itself. -/
structure IsMean (K : ℝ) (G : HGraph) (p : Seed) (z : SeedList) {X : Type} [MeasurableSpace X] (Z : WPField p.r → X) (i : ℕ)
    (M : WPField p.r → PlaneField) : Prop where
  read : Recovers ((lowVisits K G p z).event (wpField p.r) i) Z ((lowVisits K G p z).exteriorRecord i)
  fld : AEMeasurable ((lowVisits K G p z).realField i) ((lowVisits K G p z).event (wpField p.r) i)
  green : GreenGiven ((lowVisits K G p z).event (wpField p.r) i) (readSigma ((lowVisits K G p z).event (wpField p.r) i) fun h => (Z h, M h))
    ((lowVisits K G p z).realField i) M (fun h => points ((lowVisits K G p z).target h i))
  grow : ∀ᵐ h ∂(lowVisits K G p z).event (wpField p.r) i, fieldGrowth ((lowVisits K G p z).target h i) (M h)

/-- A choice of the views at the visits to the label `i`. -/
def IsView (K : ℝ) (G : HGraph) (p : Seed) (z : SeedList) (i : ℕ) (o : WPField p.r → OuterView) : Prop :=
  ∀ᵐ h ∂(lowVisits K G p z).event (wpField p.r) i, valid G (o h) (cutAt K G p z i h)

/-! ### The steps -/

/-- **The two heights.** Elementary. -/
def HeightStep : Prop := ∀ (K : ℝ) (p : Seed), narrow K → p.sector K → ∀ o : OuterView, o.w - o.v ∈ Icc 0 fullTurn → o.heights K p

/-- **The vertex.** -/
def LocStep : Prop := ∀ (K : ℝ) (G : HGraph) (p : Seed) (z : SeedList), Env K G p z → ∀ i,
  ∀ᵐ h ∂(lowVisits K G p z).event (wpField p.r) i, ∀ o, valid G o (cutAt K G p z i h) → o.locates (cutAt K G p z i h)

/-- **The view is read from the record**, for each record which gives the past, the change of the section and the field outside, and the lift of the label. -/
def MeasStep : Prop := ∀ (K : ℝ) (G : HGraph) (p : Seed) (z : SeedList), Env K G p z → ∀ i (o : WPField p.r → OuterView),
  IsView K G p z i o → Recovers ((lowVisits K G p z).event (wpField p.r) i) (record' (lowVisits K G p z) i) (OuterView.data ∘ o)

/-- **The mean in the disk.** The main step. -/
def ReadStep : Prop := ∀ (K : ℝ) (G : HGraph) (p : Seed) (z : SeedList), Env K G p z → ∀ i (o : WPField p.r → OuterView)
  (M : WPField p.r → PlaneField), IsView K G p z i o → IsMean K G p z (record' (lowVisits K G p z) i) i M →
    ∀ᵐ h ∂(lowVisits K G p z).event (wpField p.r) i, (o h).read p (M h) = regular dWin ((o h).mean (p.exteriorSeed K))

/-- **The mean is read from the record.** -/
def KnownStep : Prop := ∀ (K : ℝ) (G : HGraph) (p : Seed) (z : SeedList), Env K G p z → ∀ i (o : WPField p.r → OuterView)
  (M : WPField p.r → PlaneField), IsView K G p z i o → IsMean K G p z (record' (lowVisits K G p z) i) i M →
    Recovers ((lowVisits K G p z).event (wpField p.r) i) (record' (lowVisits K G p z) i) (OuterView.data ∘ o) →
    (∀ᵐ h ∂(lowVisits K G p z).event (wpField p.r) i, (o h).read p (M h) = regular dWin ((o h).mean (p.exteriorSeed K))) →
    Recovers ((lowVisits K G p z).event (wpField p.r) i) (record' (lowVisits K G p z) i) M

/-- **The conditional law in the disk.** -/
def LawStep : Prop := ∀ (K : ℝ) (G : HGraph) (p : Seed) (z : SeedList), Env K G p z → ∀ i (o : WPField p.r → OuterView)
  (M : WPField p.r → PlaneField), IsView K G p z i o → IsMean K G p z (record' (lowVisits K G p z) i) i M →
    Recovers ((lowVisits K G p z).event (wpField p.r) i) (record' (lowVisits K G p z) i) (OuterView.data ∘ o) →
    (∀ᵐ h ∂(lowVisits K G p z).event (wpField p.r) i, (o h).read p (M h) = regular dWin ((o h).mean (p.exteriorSeed K))) →
    Given ((lowVisits K G p z).event (wpField p.r) i)
      (fun h => (record' (lowVisits K G p z) i h, CircleWord.reciprocal (o h).w (o h).v (p.exteriorSeed K).ρ))
      (fun h => (o h).read p ((lowVisits K G p z).realField i h))
      (fun y => gffLaw dWin (y.2.harmonic K ((p.exteriorSeed K).C + (p.exteriorSeed K).P)))

end IGBlueprint.Lib.N53_3Fin
