import IGBlueprint.S53PastData
import IGBlueprint.ConeBlocks
import IGBlueprint.Lib.N48_3FinDefs
import IGBlueprint.Lib.N46_2FinDefs
import IGBlueprint.Lib.N48_6FinRea

/-!
# Node 53.1: target component in a paired conical cell: the statement and its steps

All objects are written for a filling `G` in place of `plainFill K`.

`Typed` contains `freshDomain`, which was found faulty in node 46.2: the projection test reads a field which is exactly measurable, and
`record` reads a period representative chosen for each window separately. Here the field is read through a path which is itself a chosen
value, so exact measurability cannot be shown.

The steps, each of which stands alone:
* `PathStep`: almost surely one path in the logarithmic plane gives the only interpolation in each section. `MeasStep`: it is measurable.
* `LiftStep`: a label is visited exactly if one of its logarithms is in the open band, and then only one is.
* `FillStep`: the interpolation is a filling by cells. `EraseStep`: its zero-capacity erasure is the chord path.
* `CutStep`: the marked cut in the cell, and the domain at zero. `ArmStep`: the two arms bound the past.
* `BoundStep`: the domain at zero is bounded exactly for `r < 2 lam`. `OrderStep`: success and order are read from the marked pairs.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N53_1Fin

open scoped IGBlueprint.Lib.N46_2Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N34_5Fin (Open34_4)
open IGBlueprint.Lib.N48_1Fin (pairG)
open IGBlueprint.Lib.N48_3Fin (Fill)
open IGBlueprint.Lib.N46_2Fin (Fresh ProjTest)

/-! ### The objects of `ConeBlocks`, for a filling `G` -/

section Rep

variable (K : ℝ) (G : HGraph) (p : Seed)

/-- The paired filling of a cell. -/
def cel (g : PlaneField) (l : Lens) : Curve := pairG K G (l.signedGap p g)

/-- `Lens.pairedBlock`. -/
def pairedBlock (l : Lens) (g : PlaneField) := (cel K G p g l).map (l.chart ∘ exchange)

/-- `interpolates`. -/
def interpolates (g : PlaneField) (X : Curve) :=
  let d := sectorWalls p g
  sectorFrontiers p d X ∧ tiledLifts p d X ∧ X.trace = packedSector p d ∧
    ∀ l : Lens, l.occupied p d → l.scaled → l.inward X = pairedBlock K G p l g

/-- `lowInterpolation`. -/
def lowInterpolation (g : PlaneField) := Classical.epsilon (interpolates K G p g)

/-- `lowVisits`. -/
def lowVisits (z : SeedList) : ConeVisits p (WPField p.r) :=
  ⟨id, fun h => (lowInterpolation K G p h.rep).map expPacked, z, fun h i => cellLift p h.rep (z i)⟩

variable (c : ThinCut)

/-- `ThinCut.passed`. -/
def passed := ((lowInterpolation c.K G c.p c.h).through {packed c.u}).map expPacked

/-- `ThinCut.U`. -/
def dom := win (pt ⁻¹' zeroComponent (passed G c).trace)

/-- The clauses of `ThinCut.valid` about the chord of the cell. -/
def chordPart (c : ThinCut) : Prop :=
  c.l.occupied c.p c.d ∧ c.l.scaled ∧ c.u ∈ points c.l.dom ∧ c.q ∈ H ∧
  c.stop ∈ Ioo 0 1 ∧ pt c.q ∉ c.chord.trace ∧
  c.cut.detachedAt c.q ∧ c.chord.born (c.cut.atPoint c.q) c.stop ∧ c.raw.Prefix c.X

/-- The clauses about the domain at zero. -/
def domPart : Prop := c.V = c.Q ∩ points (dom G c) ∧ zeroComponent (c.raw.map expPacked).trace = onSphere (dom G c)

/-- The two arms with their ends. -/
def armSet (c : ThinCut) : Region := c.arms.1.physical.trace ∪ c.arms.2.physical.trace

/-- The clauses about the two arms. -/
def armPart : Prop := frontier (passed G c).trace ⊆ armSet c ∧ armSet c ⊆ (passed G c).trace ∧ zeroComponent (armSet c) = onSphere (dom G c)

/-- `ThinCut.valid`. -/
def valid :=
  c.l.occupied c.p c.d ∧ c.l.scaled ∧ c.u ∈ points c.l.dom ∧ c.q ∈ H ∧
  c.stop ∈ Ioo 0 1 ∧ pt c.q ∉ c.chord.trace ∧
  c.cut.detachedAt c.q ∧ c.chord.born (c.cut.atPoint c.q) c.stop ∧
  c.raw.Prefix c.X ∧ c.V = c.Q ∩ points (dom G c) ∧
  zeroComponent (c.raw.map expPacked).trace = onSphere (dom G c) ∧
  (Bornology.IsBounded (points (dom G c)) ↔ c.p.r < 2*lam c.p.q) ∧
  let B := c.arms.1.physical.trace ∪ c.arms.2.physical.trace
  frontier (passed G c).trace ⊆ B ∧ B ⊆ (passed G c).trace ∧
    zeroComponent B = onSphere (dom G c)

theorem valid_of {c : ThinCut} (h1 : chordPart c) (h2 : domPart G c) (h3 : armPart G c)
    (h4 : Bornology.IsBounded (points (dom G c)) ↔ c.p.r < 2*lam c.p.q) : valid G c := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9⟩ := h1
  exact ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, h2.1, h2.2, h4, h3⟩

/-- The clauses of `filledCone` at one field. -/
def atField (z : SeedList) (h : WPField p.r) : Prop :=
  let d := lowVisits K G p z
  (d.path h).areaRegular ∧
    ∀ n : ℤ,
      let g := d.liftField h n
      let Y := lowInterpolation K G p g
      let X := lowStrip K p g
      interpolates K G p g Y ∧ Y.map expPacked = d.path h ∧
      (∃ T, (d.path h).collapse univ (pt 0) (X.map expPacked) T) ∧
      ∀ i, h ∈ d.visited i →
        let c := d.thinAt K h i n
        valid G c ∧ passed G c = d.past h i ∧ dom G c = d.target h i ∧
        ∀ j : ℤ, d.logarithm i j ∈ sectorInterior p c.d ↔ j = d.chosen h i+n

/-- `filledCone`. -/
def filledCone (z : SeedList) :=
  let d := lowVisits K G p z
  let P := wpField p.r
  d.admissible P ∧ d.tested P ∧ (∀ i, d.freshDomain P i) ∧ ∀ᵐ h ∂P, atField K G p z h

/-- The frozen test for a measurable version of the field. -/
def verTest {Ω : Type} (F : MeasurableSpace Ω) [MeasurableSpace Ω] (h : Ω → PlaneField) (A : Ω → Set ℂ) (P : Measure Ω) : Prop :=
  ∃ X, Measurable X ∧ X =ᵐ[P] h ∧ ProjectionTest P F X 0 A

/-- The two forms of the test, on the space of a sample. -/
def setTest {p : Seed} {Ω : Type} [mΩ : MeasurableSpace Ω] (_d : ConeVisits p Ω) (F : MeasurableSpace Ω) (h : Ω → PlaneField) (A : Ω → Set ℂ)
    (P : @Measure Ω mΩ) : Prop := @ProjTest Ω F mΩ _ P h 0 A
def setVer {p : Seed} {Ω : Type} [mΩ : MeasurableSpace Ω] (_d : ConeVisits p Ω) (F : MeasurableSpace Ω) (h : Ω → PlaneField) (A : Ω → Set ℂ)
    (P : @Measure Ω mΩ) : Prop := @verTest Ω F mΩ h A P

/-- `filledCone` with the repaired projection test, read up to null sets. -/
def filledFix (z : SeedList) :=
  let d := lowVisits K G p z
  let P := wpField p.r
  d.admissible P ∧ d.tested P ∧ (∀ i, Fresh d P i (setTest d)) ∧ ∀ᵐ h ∂P, atField K G p z h

/-- `filledCone` with the frozen projection test for a measurable version. -/
def filledVer (z : SeedList) :=
  let d := lowVisits K G p z
  let P := wpField p.r
  d.admissible P ∧ d.tested P ∧ (∀ i, Fresh d P i (setVer d)) ∧ ∀ᵐ h ∂P, atField K G p z h

end Rep

/-- A list of labels: dense, and off the pole. -/
def Labels (z : SeedList) : Prop := DenseRange z ∧ ∀ i, z i ≠ 0

/-- **53.1 as typed on the shared main.** -/
def Typed : Prop := ∀ (K : ℝ) (p : Seed) (z : SeedList), narrow K → p.sector K → DenseRange z → (∀ i, z i ≠ 0) →
  filledCone K (N36_2Fin.plainFill K) p z

/-- **53.1, corrected**: the remainder is read up to null sets, the record in the pin outside. -/
def Corrected : Prop := ∀ (K : ℝ) (p : Seed) (z : SeedList), narrow K → p.sector K → DenseRange z → (∀ i, z i ≠ 0) →
  filledFix K (N36_2Fin.plainFill K) p z

/-- **53.1, corrected**, with the frozen test for a measurable version of the field. -/
def Versioned : Prop := ∀ (K : ℝ) (p : Seed) (z : SeedList), narrow K → p.sector K → DenseRange z → (∀ i, z i ≠ 0) →
  filledVer K (N36_2Fin.plainFill K) p z

/-- With our `plainFill` the text is the frozen one. -/
theorem frozen_eq (H : ∀ (K : ℝ) (p : Seed) (z : SeedList), narrow K → p.sector K → DenseRange z → (∀ i, z i ≠ 0) →
    filledCone K (IGBlueprint.plainFill K) p z) :
    ∀ (K : ℝ) (p : Seed) (z : SeedList), narrow K → p.sector K → DenseRange z → (∀ i, z i ≠ 0) → IGBlueprint.filledCone K p z := H

/-! ### The steps -/

/-- What is used of the filling: 36.2 and 48.3 in one of the two forms. -/
structure Inp (K : ℝ) (G : HGraph) : Prop where
  narrow : narrow K
  fill : Fill K G
  clos : N48_3Fin.closingG K G

/-- The lifts of the path `S` are the only interpolations in the sections of the field `g`. -/
structure Lay (K : ℝ) (G : HGraph) (p : Seed) (g : PlaneField) (S : ℝ → ℂ) : Prop where
  cont : Continuous S
  top : Tendsto (Complex.re ∘ S) atBot atTop
  bot : Tendsto (Complex.re ∘ S) atTop atBot
  low : ∀ j : ℤ, interpolates K G p (shift g (j * p.r)) (N48_4Fin.strip fun s => deck j (S s)) ∧
    ∀ Y, interpolates K G p (shift g (j * p.r)) Y → Y = N48_4Fin.strip fun s => deck j (S s)

/-- **The interpolation in every section.** -/
def PathStep : Prop := ∀ (K : ℝ) (G : HGraph) (p : Seed), Inp K G → p.sector K → ∀ᵐ h ∂wpField p.r, ∃ S, Lay K G p h.rep S

/-- **The interpolation is measurable.** -/
def MeasStep : Prop := ∀ (K : ℝ) (G : HGraph) (p : Seed), Inp K G → p.sector K →
  AEMeasurable (fun h : WPField p.r => lowInterpolation K G p h.rep) (wpField p.r)

/-- **The logarithms of a label.** -/
def LiftStep : Prop := ∀ (K : ℝ) (p : Seed) (v : ℂ), narrow K → p.sector K → v ≠ 0 →
  AEMeasurable (fun h : WPField p.r => cellLift p h.rep v) (wpField p.r) ∧ ∀ᵐ h ∂wpField p.r,
    (pt v ∈ expPacked '' packedSector p (sectorWalls p h.rep) → ∀ n j : ℤ,
      deck j v.log ∈ sectorInterior p (sectorWalls p (shift h.rep (n * p.r))) ↔ j = cellLift p h.rep v + n)

/-- **The interpolation is a filling by cells.** -/
def FillStep : Prop := ∀ (K : ℝ) (G : HGraph) (p : Seed) (z : SeedList), Inp K G → p.sector K → Labels z →
  ∀ᵐ h ∂wpField p.r, ((lowVisits K G p z).path h).cellFilling z

/-- **The erasure.** -/
def EraseStep : Prop := ∀ (K : ℝ) (G : HGraph) (p : Seed), Inp K G → p.sector K → ∀ᵐ h ∂wpField p.r,
  ∃ T, ((lowInterpolation K G p h.rep).map expPacked).collapse univ (pt 0) ((lowStrip K p h.rep).map expPacked) T

/-- **The marked cut in the cell and the domain at zero**, at one label and all its logarithms in the band. -/
def CutStep : Prop := ∀ (K : ℝ) (G : HGraph) (p : Seed) (v : ℂ), Inp K G → p.sector K → v ≠ 0 → ∀ᵐ h ∂wpField p.r, ∀ n j : ℤ,
  let c : ThinCut := ⟨K, p, shift h.rep (n * p.r), deck j v.log⟩
  c.u ∈ sectorInterior p c.d → chordPart c ∧ domPart G c

/-- **The two arms bound the past.** The finite parts of the arms are in the past also in the form of node 46.2. -/
def ArmStep : Prop := ∀ (K : ℝ) (G : HGraph) (p : Seed) (v : ℂ), Inp K G → p.sector K → v ≠ 0 → ∀ᵐ h ∂wpField p.r, ∀ n j : ℤ,
  let c : ThinCut := ⟨K, p, shift h.rep (n * p.r), deck j v.log⟩
  c.u ∈ sectorInterior p c.d → armPart G c ∧ c.arms.1.toInfinity ∧ c.arms.2.toInfinity

/-- **The domain at zero is bounded exactly for `r < 2 lam`.** -/
def BoundStep : Prop := ∀ (K : ℝ) (G : HGraph) (p : Seed) (v : ℂ), Inp K G → p.sector K → v ≠ 0 → ∀ᵐ h ∂wpField p.r, ∀ n j : ℤ,
  let c : ThinCut := ⟨K, p, shift h.rep (n * p.r), deck j v.log⟩
  c.u ∈ sectorInterior p c.d → (Bornology.IsBounded (points (dom G c)) ↔ p.r < 2*lam p.q)

/-- **Success is read from the marked pair**, by one function for all sections. -/
def HitStep : Prop := ∀ (K : ℝ) (p : Seed) (v : ℂ), narrow K → p.sector K → v ≠ 0 →
  ∃ hit : ℤ → RegularPair → Bool, (∀ j, Measurable (hit j)) ∧ ∀ᵐ h ∂wpField p.r, ∀ n j : ℤ,
    hit j (regularPair p (shift h.rep (n * p.r)) (deck j v.log)) = true ↔
      deck j v.log ∈ sectorInterior p (sectorWalls p (shift h.rep (n * p.r)))

/-- **The order of two visits is read from the two marked pairs**, by one function for all sections. -/
def OrderStep : Prop := ∀ (K : ℝ) (G : HGraph) (p : Seed) (v w : ℂ), Inp K G → p.sector K → v ≠ 0 → w ≠ 0 →
  ∃ le : RegularPair × RegularPair → Bool, Measurable le ∧ ∀ᵐ h ∂wpField p.r, ∀ n i j : ℤ,
    let g := shift h.rep (n * p.r)
    let Y := lowInterpolation K G p g
    deck i v.log ∈ sectorInterior p (sectorWalls p g) → deck j w.log ∈ sectorInterior p (sectorWalls p g) →
      (le (regularPair p g (deck i v.log), regularPair p g (deck j w.log)) = true ↔
        Y.firstTime {packed (deck i v.log)} ≤ Y.firstTime {packed (deck j w.log)})

end IGBlueprint.Lib.N53_1Fin
