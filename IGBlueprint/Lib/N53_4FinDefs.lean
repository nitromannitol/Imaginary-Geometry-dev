import IGBlueprint.Lib.Stm53_4
import IGBlueprint.Lib.N53_3FinDefs
import IGBlueprint.Lib.N46_3FinDefs
import IGBlueprint.Lib.N48_6FinRea

/-!
# Node 53.4: conical entrance below eight: the statement and its steps

`Shared53_4` is the statement of the node; the text and all definitions below it are the same on the shared main. Inputs: 34.2 (`Open34_2`), 53.1 and
53.3 in their corrected forms. 46.2, 48.6 (as a statement), 53.2 are not needed.

The sample space is the space of plane fields modulo the period `p.r`. For a field `h`:
* `strp K p h`: the concatenated path in the logarithmic plane, on the real line, and its projection (`N46_3Fin.lin`);
* `chn`: the inward exploration of 34.2. Its path is the filling of the cells, in the logarithm of the spherical area of the past; its
  regions and marks
  are those of `strp` in the clock of capacity (45.1). So the clock `clk` has flat pieces, and the labels are visited.
* `srv`: the survey of 34.2. Its history is the record of node 46.2, with the field outside in the pin outside.

The steps; each of them stands alone:
* `ChordStep`: the chord of each cell has a continuous own future and starts anew at its driver.
* `NearStep` (deterministic): the concatenated path satisfies the hypotheses of 45.1.
* `ViewStep` (deterministic): the driver and the separator of 45.1 at a visit are the marks of the disk view of 53.3.
* `MarkStep` (deterministic): the separator exists.
* `MeasStep`: the chain is measurable. `SrvStep`: the survey is valid and passes the tests. `EndStep`: the entrance in the strip.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N53_4Fin

open scoped IGBlueprint.Lib.N46_2Fin

open IGBlueprint IGBlueprint.Lib
-- `export`, not `open`: the frozen names of the same spelling would win otherwise.
export IGBlueprint.Lib.N53_1Fin (Labels lowVisits atField)
export IGBlueprint.Lib.N53_3Fin (cutAt)
export IGBlueprint.Lib.N46_2Fin (record' Rec)
export IGBlueprint.Lib.N46_3Fin (lin Ends drv sep)
open IGBlueprint.Lib.N48_4Fin (crd)
open IGBlueprint.Lib.N34_5Fin (Open34_2 tests')

/-- The statement of the node. -/
def Shared53_4 : Prop := ∀ (K : ℝ) (p : Seed), narrow K → p.sector K →
  occupiedLow K p ∧ inwardGraph K p (lowStrip K p) ∧ conicalTraceLaw K p (lowStrip K p)

/-- The text of the frozen node. -/
theorem frozen (H : Shared53_4) : IGBlueprint.Lib.Stm.n53_4 := H

/-! ### One chord -/

/-- The past of a curve. -/
def Pst (c : Curve) (v : ℝ) : Region := c.run '' Icc 0 v

/-- After each time the chord is seen through connected sets off the past, and it grows at once. -/
structure Own (c : Curve) : Prop where
  loc : ∀ v₀ ∈ Ioo (0:ℝ) 1, ∀ v ∈ Ico v₀ 1, ∀ N ∈ 𝓝 (c.run v), ∃ W ⊆ N, IsPreconnected W ∧ W ⊆ half \ Pst c v₀ ∧
    ∀ᶠ v' in 𝓝[Ici v₀] v, c.run v' ∈ half \ Pst c v₀ → c.run v' ∈ W
  grow : ∀ v₀ v₁ : ℝ, 0 ≤ v₀ → v₀ < v₁ → v₁ ≤ 1 → ∃ v ∈ Ioo v₀ v₁, c.run v ∈ half \ Pst c v₀

/-- After the time `v₀` the chord starts at the driver of the field `g`, seen in the chart of its past. -/
def Tip (K : ℝ) (g : HField) (c : Curve) : Prop := ∀ v₀ ∈ Ioo (0:ℝ) 1,
  ∃ (v : ℕ → ℝ) (ζ : ℕ → ℂ), (∀ n, v n ∈ Ioo v₀ 1) ∧ Tendsto v atTop (𝓝 v₀) ∧ (∀ n, ζ n ∈ H) ∧
    Tendsto ζ atTop (𝓝 ((N50_2Fin.criticalStage K g).W ((c.part 0 v₀).halfCut.cap 1) : ℂ)) ∧
    ∀ n, (c.part 0 v₀).hydroChart (pt (ζ n)) = c.run (v n) ∧ c.run (v n) ∈ half \ Pst c v₀

/-- **Step 1. The chords of the cells**, in every section. -/
def ChordStep : Prop := ∀ (K : ℝ) (p : Seed), narrow K → p.sector K → ∀ᵐ h ∂wpField p.r, ∀ (n : ℤ) (l : Lens),
  let g := shift h.rep (n * p.r)
  l.occupied p (sectorWalls p g) → l.scaled → Own (crd K p g l) ∧ Tip K (l.signedGap p g) (crd K p g l)

/-! ### One field -/

/-- What is used of one field. -/
structure Fld (K : ℝ) (G : HGraph) (p : Seed) (z : SeedList) (h : WPField p.r) : Prop where
  sct : N48_6Fin.Sct K p h.rep
  chd : ∀ (n : ℤ) (l : Lens), l.occupied p (sectorWalls p (shift h.rep (n * p.r))) → l.scaled →
    Own (crd K p (shift h.rep (n * p.r)) l) ∧ Tip K (l.signedGap p (shift h.rep (n * p.r))) (crd K p (shift h.rep (n * p.r)) l)
  cone : atField K G p z h
  fill : ((lowVisits K G p z).path h).cellFilling z
  view : ∀ i, h ∈ (lowVisits K G p z).visited i → ∃ o, N53_3Fin.valid G o (cutAt K G p z i h) ∧ o.locates (cutAt K G p z i h)

section Field

variable (K : ℝ) (G : HGraph) (p : Seed) (z : SeedList)

/-- The concatenated path on the real line, and its projection. -/
def strp (h : WPField p.r) : InwardLift := lin (lowStrip K p h.rep)

/-- **Step 2. The hypotheses of 45.1.** -/
def NearStep : Prop := ∀ (K : ℝ) (G : HGraph) (p : Seed) (z : SeedList) (h : WPField p.r), narrow K → p.sector K → Labels z →
  Fld K G p z h → (strp K p h).valid ∧ Ends (lowStrip K p h.rep)

/-- **Step 3. The marks at a visit.** `s` is the capacity time of the visit. -/
def ViewStep : Prop := ∀ (K : ℝ) (G : HGraph) (p : Seed) (z : SeedList) (h : WPField p.r), narrow K → p.sector K → Labels z →
  Fld K G p z h → (strp K p h).valid → ∀ w, (strp K p h).drives w → ∀ i, h ∈ (lowVisits K G p z).visited i →
  ∀ o, N53_3Fin.valid G o (cutAt K G p z i h) → o.locates (cutAt K G p z i h) →
    let s := o.time
    let n := (lowVisits K G p z).pin h i
    win ((strp K p h).regionAt s) = (lowVisits K G p z).target h i ∧ o.w = w s + n * fullTurn ∧
    (p.r < 2 * lam p.q → (strp K p h).test s (w s) (o.v - n * fullTurn)) ∧
    ∀ v, (strp K p h).separator w v → o.v = v s + n * fullTurn

/-- **Step 4. The separator exists.** -/
def MarkStep : Prop := ∀ (K : ℝ) (G : HGraph) (p : Seed) (z : SeedList) (h : WPField p.r), narrow K → p.sector K → Labels z →
  Fld K G p z h → (strp K p h).valid → ∀ w, (strp K p h).drives w → (strp K p h).openEnd ∨ (strp K p h).boundedCase w

/-- The strip of one field satisfies the hypotheses of 45.1. -/
structure Geo (h : WPField p.r) : Prop where
  ends : Ends (lowStrip K p h.rep)
  valid : (strp K p h).valid
  mark : ∀ w, (strp K p h).drives w → (strp K p h).openEnd ∨ (strp K p h).boundedCase w

/-! ### The survey -/

/-- The clock of capacity of a region. -/
def lev (U : Window) : ℝ := Classical.epsilon fun s => ∃ F, normalizedDisk U s F

/-- The filling in the logarithm of the area. -/
def eta (h : WPField p.r) (t : ℝ) : ℂ := value (((lowVisits K G p z).path h).sPath (Real.exp t))

/-- The clock of capacity along the filling. -/
def clk (h : WPField p.r) (t : ℝ) : ℝ := lev (win (connectedComponentIn (eta K G p z h '' Iic t)ᶜ 0))

/-- The inward exploration. -/
def chn (h : WPField p.r) : Inward :=
  ⟨Iio (Real.log (((lowVisits K G p z).path h).sTime 1)), eta K G p z h, clk K G p z h, fun s => win ((strp K p h).regionAt s),
    drv (strp K p h), sep (strp K p h)⟩

/-- The time of the visit to a label. -/
def tm (i : ℕ) (h : WPField p.r) : ℝ := (chn K G p z h).visit (z i)

/-- The history at a time: the record, if this is the time of a visit. -/
def hst (t : ℝ) (h : WPField p.r) : Option Rec :=
  if H : ∃ i, h ∈ (lowVisits K G p z).visited i ∧ tm K G p z i h = t then some (record' (lowVisits K G p z) H.choose h) else none

/-- The survey of 34.2. -/
def srv : InwardSurvey (p.exteriorSeed K) (WPField p.r) (Option Rec) where
  h g := reduceField (p.exteriorSeed K).r g.rep
  e := chn K G p z
  labels := z
  history := hst K G p z
  turn i g := (lowVisits K G p z).pin g i
  pin i g := (lowVisits K G p z).pin g i

/-- The strip and its chain are measurable. -/
structure Mbl : Prop where
  curve : AEMeasurable (fun g : WPField p.r => lowStrip K p g.rep) (wpField p.r)
  w : ∀ s, AEMeasurable (fun g => drv (strp K p g) s) (wpField p.r)
  v : ∀ s, AEMeasurable (fun g => sep (strp K p g) s) (wpField p.r)
  U : ∀ s, AEMeasurable (fun g => win ((strp K p g).regionAt s)) (wpField p.r)

end Field

/-- What is used of 53.1 and 53.3 at almost every field and at the visits. -/
structure Env (K : ℝ) (G : HGraph) (p : Seed) (z : SeedList) : Prop where
  narrow : narrow K
  sector : p.sector K
  lab : Labels z
  adm : (lowVisits K G p z).admissible (wpField p.r)
  vis : ∀ i, NullMeasurableSet ((lowVisits K G p z).visited i) (wpField p.r)
  dom : ∀ i, N46_2Fin.Fresh (lowVisits K G p z) (wpField p.r) i (N53_1Fin.setTest (lowVisits K G p z))
  rea : ∀ i, N53_3Fin.readingsFor K G p z (fun d => record' d) i
  fld : ∀ᵐ h ∂wpField p.r, Fld K G p z h

/-- **Step 5. The chain is measurable.** -/
def MeasStep : Prop := ∀ (K : ℝ) (p : Seed), narrow K → p.sector K → (∀ᵐ h ∂wpField p.r, Geo K p h) → Mbl K p

/-- **Step 6. The survey.** -/
def SrvStep : Prop := ∀ (K : ℝ) (G : HGraph) (p : Seed) (z : SeedList), Env K G p z → (∀ᵐ h ∂wpField p.r, Geo K p h) → Mbl K p → ViewStep →
  (srv K G p z).valid (wpField p.r) ∧ tests' (srv K G p z) (wpField p.r)

/-- **Step 7. The entrance in the strip.** -/
def EndStep : Prop := ∀ (K : ℝ) (G : HGraph) (p : Seed) (z : SeedList), narrow K → p.sector K → Mbl K p →
  (∀ᵐ h ∂wpField p.r, Geo K p h) → ∀ X : WPField p.r → PlaneRay,
  HasLawOn (wpField p.r) (fun h => (X h, exteriorCoordinate p K h)) (entrance (p.exteriorSeed K)) →
  (∀ᵐ h ∂wpField p.r, (chn K G p z h).inverts (X h)) → inwardGraph K p (lowStrip K p) ∧ conicalTraceLaw K p (lowStrip K p)

end IGBlueprint.Lib.N53_4Fin
