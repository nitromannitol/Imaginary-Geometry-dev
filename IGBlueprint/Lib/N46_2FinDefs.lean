import IGBlueprint.S46VisitsData
import IGBlueprint.Gauges
import IGBlueprint.Lib.N22_1FinInv

/-!
# Node 46.2: the corrected statement and the steps of its proof

`Corrected` reads the remainder up to null sets.

A second fault: `outerPatch` picks the period representative with `unitTest B`, an arbitrary choice at the random window `B`, so nothing
says that the record is measurable. `Corrected` stores the field in `B` in the pin of `exteriorPin` (`record'`).

The proof lives on the space of the field alone. `Sight` collects, for each label, the event of a visit, the domain of
zero and the record as functions of the field modulo the period; `Sight.Good` says that adding a smooth function
supported in the domain changes none of them.

* `LocStep`: the two rays and their marks do not see the field off the rays. `MeasStep`: they are measurable.
* `AreaStep`, `PastStep`: the path in spherical area, and its past read from the earlier labels. Deterministic.
* `SightStep`: the hypotheses of the node give a good sight. `TestStep`: a good sight has the projection test.
* `MeanStep`: the harmonic mean and its growth. `RecordStep`, `DiskStep`, `CarryStep`: back to the sample.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N46_2Fin

open IGBlueprint

scoped instance markSigma : MeasurableSpace RegularMark := inferInstance
scoped instance pairSigma : MeasurableSpace RegularPair := inferInstance

/-! ### The corrected statement -/

/-- The projection test with the remainder read up to null sets. -/
def ProjTest {Ω : Type} (G : MeasurableSpace Ω) [mΩ : MeasurableSpace Ω] {U : Window} (P : Measure Ω) (h : Ω → Fld U)
    (m : ℂ → ℝ) (A : Ω → Set ℂ) : Prop :=
  ∀ (n : ℕ) (v : Fin n → Test U), OrthonormalTests v → ∀ u : Fin n → ℝ,
    let J := G ⊔ readSigma P (remainder v m ∘ h)
    let Y := fun ω => cis (∑ i, u i * coefficients v m (h ω) i)
    ∀ᵐ ω ∂P, (∀ i, tsupport (v i) ⊆ A ω) → condExp J P Y ω = charGaussian 0 (∑ i, (u i)^2)

/-- The field outside, in the pin outside. This is the last entry of `exteriorRecord`. -/
def outer {r : ℝ} (h : WPField r) (B : Window) : Patch := ⟨B, restrictField B (exteriorPin h B)⟩

/-- `ConeVisits.record` with `outer` for `outerPatch`. -/
def record' {p : Seed} {Ω : Type} (d : ConeVisits p Ω) (i : ℕ) (x : Ω) :=
  let c := d.past x i
  (c.sTime 1, c.sPath, d.kept i x, outer (d.h x) (d.outside x i))

/-- `freshDomain` with the test `T`. -/
def Fresh {p : Seed} {Ω : Type} [MeasurableSpace Ω] (d : ConeVisits p Ω) (P : Measure Ω) (i : ℕ)
    (T : MeasurableSpace Ω → (Ω → PlaneField) → (Ω → Set ℂ) → Measure Ω → Prop) : Prop :=
  let Q := d.event P i
  let h := d.realField i
  let A := fun x => points (d.target x i)
  let Z := record' d i
  AEMeasurable h Q ∧ Recovers Q Z (d.exteriorRecord i) ∧ T (readSigma Q Z) h A Q ∧
  ∃ M : Ω → PlaneField, GreenGiven Q (readSigma Q (fun x => (Z x,M x))) h M A ∧
    ∀ᵐ x ∂Q, fieldGrowth (d.target x i) (M x)

def Conclusion {p : Seed} {Ω : Type} [MeasurableSpace Ω] (d : ConeVisits p Ω) (P : Measure Ω)
    (T : MeasurableSpace Ω → (Ω → PlaneField) → (Ω → Set ℂ) → Measure Ω → Prop) : Prop :=
  (∀ᵐ x ∂P, (d.path x).areaRegular) ∧ ∀ i, Fresh d P i T

/-- 46.2 with a given form of the test. -/
def With (T : ∀ {Ω : Type} (_ : MeasurableSpace Ω) [_m : MeasurableSpace Ω], (Ω → PlaneField) → (Ω → Set ℂ) → @Measure Ω _m → Prop) : Prop :=
  ∀ {Ω : Type} [mΩ : MeasurableSpace Ω] (K : ℝ) (p : Seed) (P : Measure Ω) (d : ConeVisits p Ω), p.sector K →
    d.admissible P → d.tested P → Conclusion d P fun G h A Q => @T Ω G mΩ h A Q

/-- **46.2, corrected**: the remainder is read up to null sets. -/
def Corrected : Prop := With fun G _ h A P => ProjTest G P h 0 A

/-- 46.2 in the form in which the other group repaired 34.2: the frozen test for a measurable version of the field. -/
def Versioned : Prop := With fun G _ h A P => ∃ X, Measurable X ∧ X =ᵐ[P] h ∧ ProjectionTest P G X 0 A

/-! ### The two rays -/

/-- The rays do not see the field off the rays. -/
def LocStep : Prop :=
  ∀ (p : Seed), p.good → p.q < 4 → ∀ (u : ℂ) (n : ℤ) (ψ : PlaneTest), ∀ᵐ g ∂wpField p.r,
    let h := shift g.rep (n*p.r)
    let a := regularArms p h u
    Disjoint (closure (range a.1.pos ∪ range a.2.pos)) (tsupport ψ) →
      regularPair p (h + regular ⊤ ψ) u = regularPair p h u

/-- The rays and their marks are measurable. -/
def MeasStep : Prop :=
  ∀ (p : Seed), p.good → p.q < 4 → ∀ (u : ℂ) (n : ℤ),
    AEMeasurable (fun g : WPField p.r => regularPair p (shift g.rep (n*p.r)) u) (wpField p.r) ∧
    (∀ t : ℝ, AEMeasurable (fun g : WPField p.r => (regularArms p (shift g.rep (n*p.r)) u).1.pos t) (wpField p.r) ∧
      AEMeasurable (fun g : WPField p.r => (regularArms p (shift g.rep (n*p.r)) u).2.pos t) (wpField p.r)) ∧
    ∀ᵐ g ∂wpField p.r, Continuous (regularArms p (shift g.rep (n*p.r)) u).1.pos ∧
      Continuous (regularArms p (shift g.rep (n*p.r)) u).2.pos

/-! ### The path in spherical area -/

def AreaStep : Prop := ∀ (c : Curve) (z : SeedList), DenseRange z → c.cellFilling z → c.areaRegular

/-- The closed set of the labels in `β`. -/
def hull (z : SeedList) (β : ℕ → Prop) : Region := closure ((fun j => pt (z j)) '' {j | β j})

/-- The path in area, read from the labels `β`, their areas and the last label. -/
def areaPath (z : SeedList) (β : ℕ → Prop) (a : ℕ → ℝ) (i : ℕ) (t : ℝ) : Sph :=
  if t ≤ 0 then pole else if a i ≤ t then pt (z i) else
    limUnder atTop fun n : ℕ => pt (z (sInf {j | β j ∧ |a j - t| < 1/((n : ℝ)+1)}))

def PastStep : Prop :=
  ∀ (c : Curve) (z : SeedList), DenseRange z → (∀ i, z i ≠ 0) → c.cellFilling z → ∀ i, z i ∈ c.finiteTrace →
    let τ := fun j => c.firstTime {pt (z j)}
    let β := fun k j => z j ∈ c.finiteTrace ∧ τ j ≤ τ k
    let a := fun k => sphericalArea (hull z (β k))
    let b := c.part 0 (τ i)
    b.trace = hull z (β i) ∧ b.sTime 1 = a i ∧ b.sPath = areaPath z (β i) a i

/-! ### Functions of the field -/

abbrev Rec := ℝ × (ℝ → Sph) × (ℕ → Option RegularPair) × Patch

structure Sight (p : Seed) where
  E : ℕ → Set (WPField p.r)
  U : ℕ → WPField p.r → Window
  Z : ℕ → WPField p.r → Rec

/-- The outside of a window. -/
def out (U : Window) : Window := win (points U)ᶜ

/-- The section of the field which is pinned outside `U`. -/
def pinned {r : ℝ} (U : Window) (g : WPField r) : PlaneField := shift g.rep (exteriorIndex g (out U) * r)

/-- Add a test function to the field. -/
def add {r : ℝ} (ψ : PlaneTest) (g : WPField r) : WPField r := N22_1Fin.slide (regular ⊤ ψ) g

/-- A domain with a pin outside. -/
def Site (U : Window) : Prop := (points (out U)).Nonempty

/-- `fieldGrowth` without the existence of a chart. -/
def Grows (U : Window) (M : PlaneField) : Prop :=
  HarmonicDist M (points U) ∧ ∀ t f, normalizedDisk U t f → ∃ C : ℝ, 0 < C ∧ ∀ z ∈ D,
    |hvalue M (localCoord f z)| ≤ C*(1 - Real.log (1-‖z‖))

namespace Sight

variable {p : Seed} (S : Sight p)

def law (i : ℕ) : Measure (WPField p.r) := (wpField p.r).restrict (S.E i)
def f (i : ℕ) (g : WPField p.r) : PlaneField := pinned (S.U i g) g
def A (i : ℕ) (g : WPField p.r) : Set ℂ := points (S.U i g)

structure Good : Prop where
  event : ∀ i, NullMeasurableSet (S.E i) (wpField p.r)
  dom : ∀ i, Recovers (S.law i) (S.Z i) (S.U i)
  site : ∀ i, ∀ᵐ g ∂S.law i, Site (S.U i g)
  inv : ∀ i (ψ : PlaneTest), ∀ᵐ g ∂wpField p.r, g ∈ S.E i → tsupport ψ ⊆ points (S.U i g) →
    add ψ g ∈ S.E i ∧ S.Z i (add ψ g) = S.Z i g

/-- The sight reads the sample. -/
def Reads {Ω : Type} [MeasurableSpace Ω] (d : ConeVisits p Ω) (P : Measure Ω) : Prop :=
  ∀ᵐ x ∂P, ∀ i, (x ∈ d.visited i ↔ d.h x ∈ S.E i) ∧
    (x ∈ d.visited i → d.target x i = S.U i (d.h x) ∧ record' d i x = S.Z i (d.h x))

end Sight

def SightStep : Prop :=
  ∀ {Ω : Type} [MeasurableSpace Ω] (K : ℝ) (p : Seed) (P : Measure Ω) (d : ConeVisits p Ω), p.sector K →
    d.admissible P → d.tested P → ∃ S : Sight p, S.Good ∧ S.Reads d P

def TestStep : Prop :=
  ∀ (p : Seed), p.good → ∀ S : Sight p, S.Good → ∀ i, AEMeasurable (S.f i) (S.law i) ∧
    ProjTest (readSigma (S.law i) (S.Z i)) (S.law i) (S.f i) 0 (S.A i)

/-- The mean and the conditional law. -/
def Mean {p : Seed} (S : Sight p) (i : ℕ) (M : WPField p.r → PlaneField) : Prop :=
  GreenGiven (S.law i) (readSigma (S.law i) fun g => (S.Z i g, M g)) (S.f i) M (S.A i) ∧
    ∀ᵐ g ∂S.law i, HarmonicDist (M g) (S.A i g)

def MeanStep : Prop :=
  ∀ (p : Seed), p.good → ∀ S : Sight p, S.Good → ∀ i, ∃ M, Mean S i M ∧ ∀ᵐ g ∂S.law i, Grows (S.U i g) (M g)

/-! ### Back to the sample -/

def RecordStep : Prop :=
  ∀ {Ω : Type} [MeasurableSpace Ω] (K : ℝ) (p : Seed) (P : Measure Ω) (d : ConeVisits p Ω), p.sector K →
    d.admissible P → d.tested P → ∀ S : Sight p, S.Good → S.Reads d P →
      ∀ i, Recovers (d.event P i) (record' d i) (d.exteriorRecord i)

/-- The domain of zero is a disk. -/
def DiskStep : Prop :=
  ∀ (c : Curve) (z : SeedList), DenseRange z → (∀ i, z i ≠ 0) → c.cellFilling z → ∀ i, z i ∈ c.finiteTrace →
    ∃ t f, normalizedDisk (win (pt ⁻¹' zeroComponent (c.part 0 (c.firstTime {pt (z i)})).trace)) t f

def CarryStep : Prop :=
  ∀ {Ω : Type} [MeasurableSpace Ω] (p : Seed) (P : Measure Ω) (d : ConeVisits p Ω), p.good →
    HasLawOn P d.h (wpField p.r) → ∀ S : Sight p, S.Good → S.Reads d P → ∀ i M,
      AEMeasurable (S.f i) (S.law i) → ProjTest (readSigma (S.law i) (S.Z i)) (S.law i) (S.f i) 0 (S.A i) →
      Mean S i M → (∀ᵐ g ∂S.law i, Grows (S.U i g) (M g)) →
      let Q := d.event P i
      let A := fun x => points (d.target x i)
      AEMeasurable (d.realField i) Q ∧ ProjTest (readSigma Q (record' d i)) Q (d.realField i) 0 A ∧
      ∃ N : Ω → PlaneField, GreenGiven Q (readSigma Q (fun x => (record' d i x,N x))) (d.realField i) N A ∧
        ∀ᵐ x ∂Q, Grows (d.target x i) (N x)

/-! ### The splitting lemma of 33.2 -/

/-- `IGBlueprint.Lib.N33_2.MarkedSplit`'s repository (proved there), word for word. -/
def Split : Prop :=
  ∀ {Ω : Type} [mΩ : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (U : Window) (m : ℂ → ℝ) (h : Ω → Fld U)
    (G : MeasurableSpace Ω) (W : Ω → Window) (_ : G ≤ mΩ) (_ : ∀ᵐ x ∂P, W x ≤ U) (_ : letI := mΩ; Recorded P G W)
    (_ : Greenian U) (_ : Harmonic (points U) m) (_ : letI := mΩ; GFF P h m)
    (_ : letI := mΩ; ProjectionTest P G h m (points ∘ W)),
    ∃ M : Ω → Fld U, letI := mΩ; SplitMean (.proper U m) P (G ⊔ (letI := mΩ; readSigma P M)) h W M

end IGBlueprint.Lib.N46_2Fin
