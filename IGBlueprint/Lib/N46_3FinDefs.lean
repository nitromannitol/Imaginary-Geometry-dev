import IGBlueprint.S46DualData
import IGBlueprint.S46Strip
import IGBlueprint.Lib.N34_5FinDefs
import IGBlueprint.Lib.N42_4FinDefs
import IGBlueprint.Lib.N46_2FinDefs

/-!
# Node 46.3: whole-plane counterflow in the occupied strip: the statement and its steps

`Stm46_3` is the statement of node 46.3 in the wording of the shared repository. The only difference below it is `HeldRay.change`,
which reads the radial path from `jointDisk` there; it is seen only by `dense`, `strictRanges`, `strictPhysical` (copies in
`Lib/N40_2RepDefs.lean`, `Lib/N42_4FinDefs.lean`).

The sample space is the space of plane fields modulo the period `p.r`. For a field `g`:
* `strp K p g`: the lifted chord of the strip, on the real line, and its projection;
* `chn K p g`: the radial chain of the projection in the clock of capacity (45.1);
* `dom`, `tm`, `act`: the domain of zero, the time and the event of the first visit to the label `z i`;
* `pin`: the section of the field which is pinned outside that domain;
* `sight`: the record of node 46.2 with the lifted path added; `srv`: the survey of node 34.2, whose history is this record.

The steps; each of them stands alone:
* `GeoStep`: the projected chord is a proper inward traversal, its separator exists, first visits to labels are dense.
* `MeasStep`: the chain is measurable in the field.
* `GoodStep`: a change of the field inside the domain of zero changes neither the event nor the record of a visit.
* `ReadStep`: the conditional mean at a visit is the harmonic function of the two marks.
* `PackStep`: these facts make a valid survey which passes the tests of 34.2.
* `EndStep`: the entrance of 34.2 read in the strip. `RangeStep`: the clauses about the ranges.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N46_3Fin

open scoped IGBlueprint.Lib.N46_2Fin

open IGBlueprint
open IGBlueprint.Lib.N46_2Fin (Sight out outer Rec Mean Grows Split)
open IGBlueprint.Lib.N34_5Fin (Open34_2 tests')

/-! ### The statement -/

/-- 46.1; the other group has the same text. -/
def Open46_1 : Prop := type_of% @IGBlueprint.n46_1

/-- The clauses of the node about the ranges, for one dictionary. -/
def Ranges (K : ℝ) (p : Seed) (D : PlaneDictionary) : Prop :=
  ∀ᵐ x ∂wpField p.r,
    let a := highStrip K p x.rep
    let d := sectorWalls p x.rep
    let L := lowLine p x.rep
    let R := highLine p x.rep
    a.trace = packedSector p d ∧
    frontier a.trace = L.packedLine.trace ∪ R.packedLine.trace ∧
    a.trace = N42_4Fin.strictRanges D p x.rep ∧
    (a.map expPacked).trace = N42_4Fin.strictPhysical D p x.rep

/-- The shared statement of node 46.3. -/
def Stm46_3 : Prop :=
  ∀ (K : ℝ) (p : Seed), 8 ≤ K → p.sector K →
    inwardGraph K p (highStrip K p) ∧ ∀ D : PlaneDictionary, N40_2Rep.dense D p rationalAngles → Ranges K p D

/-! ### One field -/

/-- The path of a curve in packed coordinates, on the real line. -/
def lft (c : Curve) (t : ℝ) : ℂ := unpack (c.run (Real.exp t / (1 + Real.exp t)))

/-- The projection and its logarithm. -/
def lin (c : Curve) : InwardLift := ⟨fun t => Complex.exp (lft c t), lft c⟩

/-- The two ends of a curve in the packed plane. -/
structure Ends (c : Curve) : Prop where
  start : c.start = pt 1
  finish : c.finish = pt (-1)
  inner : ∀ t ∈ Ioo (0 : ℝ) 1, ∃ w : ℂ, c.run t = packed w

/-- The driver and the separator. -/
def drv (d : InwardLift) : ℝ → ℝ := Classical.epsilon d.drives
def sep (d : InwardLift) : ℝ → ℝ := Classical.epsilon (d.separator (drv d))

/-- The radial chain of a traversal in its own clock. -/
def chain (d : InwardLift) (w v : ℝ → ℝ) : Inward := ⟨univ, d.X ∘ d.phys, id, fun s => win (d.regionAt s), w, v⟩

section Field

variable (K : ℝ) (p : Seed) (z : ℕ → ℂ)

def strp (g : WPField p.r) : InwardLift := lin (highStrip K p g.rep)
def chn (g : WPField p.r) : Inward := chain (strp K p g) (drv (strp K p g)) (sep (strp K p g))

/-- The capacity time of the first visit. -/
def tm (i : ℕ) (g : WPField p.r) : ℝ := (chn K p g).visit (z i)
def act (i : ℕ) : Set (WPField p.r) := {g | (chn K p g).occurs (z i)}
def dom (i : ℕ) (g : WPField p.r) : Window := (chn K p g).U (tm K p z i g)
def pin (i : ℕ) (g : WPField p.r) : ℤ := exteriorIndex g (out (dom K p z i g))

/-- The section of the field in which the visit to the label `z i` has the principal logarithm. -/
def sec (i : ℕ) (g : WPField p.r) : ℤ := ⌊((Complex.log (z i) - (strp K p g).liftAt (tm K p z i g)).im / fullTurn + 1/2 : ℝ)⌋

/-- The marked pair at the label `z i`, in the section `sec`. It does not depend on the stored section. -/
def pr (i : ℕ) (g : WPField p.r) : RegularPair := regularPair p (shift g.rep (sec K p z i g * p.r)) (Complex.log (z i))

/-- The marked pairs of the labels up to the visit to `z i`. -/
def kept (i : ℕ) (g : WPField p.r) (j : ℕ) : Option RegularPair :=
  if g ∈ act K p z j ∧ tm K p z j g ≤ tm K p z i g then some (pr K p z j g) else none

/-- The lifted path up to the visit in the section `pin`, the marked pairs, and the field outside. -/
def rcd (i : ℕ) (g : WPField p.r) : Rec :=
  (tm K p z i g, fun t => pt (deck (pin K p z i g) ((strp K p g).liftAt (min t (tm K p z i g)))), kept K p z i g,
    outer g (out (dom K p z i g)))

def sight : Sight p := ⟨act K p z, dom K p z, rcd K p z⟩

/-- The history at a time: the record, if this is the time of a visit to a label. -/
def hst (t : ℝ) (g : WPField p.r) : Option Rec :=
  if h : ∃ i, g ∈ act K p z i ∧ tm K p z i g = t then some (rcd K p z h.choose g) else none

/-- The survey of 34.2. -/
def srv : InwardSurvey (p.exteriorSeed K) (WPField p.r) (Option Rec) where
  h g := reduceField (p.exteriorSeed K).r g.rep
  e := chn K p
  labels := z
  history := hst K p z
  turn := pin K p z
  pin := pin K p z

/-- What holds for the projected chord of one field. -/
structure Geo (g : WPField p.r) : Prop where
  ends : Ends (highStrip K p g.rep)
  valid : (strp K p g).valid
  mark : ∀ w, (strp K p g).drives w → (strp K p g).openEnd ∨ (strp K p g).boundedCase w
  dense : ∀ s t : ℝ, s < t → ∃ i, ∃ r ∈ Ioo s t, {a | (strp K p g).X a = z i} = {r}

/-- The chain at a fixed time is measurable. -/
structure Mbl : Prop where
  curve : AEMeasurable (fun g : WPField p.r => highStrip K p g.rep) (wpField p.r)
  lift : ∀ s, AEMeasurable (fun g => (strp K p g).liftAt s) (wpField p.r)
  U : ∀ s, AEMeasurable (fun g => (chn K p g).U s) (wpField p.r)
  w : ∀ s, AEMeasurable (fun g => (chn K p g).w s) (wpField p.r)
  v : ∀ s, AEMeasurable (fun g => (chn K p g).v s) (wpField p.r)

/-- The harmonic function of the marks, seen in the disk of the domain at the visit: `M` is the mean of the section `pin`. -/
def Reads (i : ℕ) (M : PlaneField) (g : WPField p.r) : Prop :=
  let q := p.exteriorSeed K
  let s := tm K p z i g
  let F := localCoord ((chn K p g).f s)
  ∀ ζ ∈ D, -hvalue M (F ζ) + (q.a * (logRatio D F (-s) ζ).im + q.b * (logRatio D F (-s) ζ).re -
    q.σ * (logDeriv D F (-s) ζ).im) = ((chn K p g).word q s (pin K p z i g)).harmonic q.q (q.C + q.P) ζ

end Field

/-! ### The steps -/

/-- The labels: a dense list off the pole. -/
def Labels (z : ℕ → ℂ) : Prop := DenseRange z ∧ ∀ i, z i ≠ 0

/-- **Step 1. The traversal.** -/
def GeoStep : Prop := ∀ (K : ℝ) (p : Seed) (z : ℕ → ℂ), 8 ≤ K → p.sector K → Labels z →
  ∀ᵐ g ∂wpField p.r, Geo K p z g

/-- **Step 2. Measurability.** -/
def MeasStep : Prop := ∀ (K : ℝ) (p : Seed), 8 ≤ K → p.sector K → Mbl K p

/-- **Step 3. The field in the domain of zero is not seen.** -/
def GoodStep : Prop := ∀ (K : ℝ) (p : Seed) (z : ℕ → ℂ), 8 ≤ K → p.sector K → Labels z →
  (∀ᵐ g ∂wpField p.r, Geo K p z g) → Mbl K p → (sight K p z).Good

/-- **Step 4. The mean at a visit.** -/
def ReadStep : Prop := ∀ (K : ℝ) (p : Seed) (z : ℕ → ℂ), 8 ≤ K → p.sector K → Labels z →
  (∀ᵐ g ∂wpField p.r, Geo K p z g) → Mbl K p → (sight K p z).Good → ∀ i M, Mean (sight K p z) i M → (∀ᵐ g ∂(sight K p z).law i, Grows (dom K p z i g) (M g)) →
    ∀ᵐ g ∂(sight K p z).law i, Reads K p z i (M g) g

/-- **Step 5. The survey.** -/
def PackStep : Prop := ∀ (K : ℝ) (p : Seed) (z : ℕ → ℂ), 8 ≤ K → p.sector K → Labels z →
  (∀ᵐ g ∂wpField p.r, Geo K p z g) → Mbl K p → (sight K p z).Good →
  (∀ i, ∃ M, Mean (sight K p z) i M ∧ ∀ᵐ g ∂(sight K p z).law i, Reads K p z i (M g) g) →
  (srv K p z).valid (wpField p.r) ∧ tests' (srv K p z) (wpField p.r)

/-- **Step 6. The entrance in the strip.** -/
def EndStep : Prop := ∀ (K : ℝ) (p : Seed) (z : ℕ → ℂ), 8 ≤ K → p.sector K → Mbl K p →
  (∀ᵐ g ∂wpField p.r, Geo K p z g) → ∀ X : WPField p.r → PlaneRay,
  HasLawOn (wpField p.r) (fun g => (X g, exteriorCoordinate p K g)) (entrance (p.exteriorSeed K)) →
  (∀ᵐ g ∂wpField p.r, (chn K p g).inverts (X g)) → inwardGraph K p (highStrip K p)

/-- **Step 7. The ranges.** -/
def RangeStep : Prop := N42_4Fin.Stm42_4 → ∀ (K : ℝ) (p : Seed), 8 ≤ K → p.sector K →
  ∀ D : PlaneDictionary, N40_2Rep.dense D p rationalAngles → Ranges K p D

end IGBlueprint.Lib.N46_3Fin
