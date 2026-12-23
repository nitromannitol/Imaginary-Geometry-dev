import IGBlueprint.Lib.N48_6FinRun
import IGBlueprint.Lib.N48_4FinSec
import IGBlueprint.Lib.N42_4FinDefs
import IGBlueprint.S48ConcatData

/-!
# Node 48.6: inward concatenation over conical cells: the statement and its steps

`Stm48_6` is the statement of node 48.6 in the wording of the shared repository. The only difference below it is `HeldRay.change`,
which reads the radial path from `jointDisk` there; it enters through `PlaneDictionary.dense`, `strictRanges` and `strictPhysical`, for
which `Lib/N40_2RepDefs.lean` and `Lib/N42_4FinDefs.lean` have the copies with this text.

The steps; each of them stands alone:
* `PathStep`: for lenses between two walls and a chord in each lens there is a continuous path which runs through all lenses.
* `RealStep`: in almost every realization the walls have the shape of a sector and share no arc, a whole period moves them by one sheet,
  and the chord of the field of each lens is a chord which covers both rays in order.
* `SecStep`: in such a realization the lifts of one path are the only concatenations in the sections of the field.
* `MeasStep`: the canonical concatenation is a measurable function of the field.
* `KerStep`: hence `occupiedLow`.
* `WordStep`: with 42.4, the closure of the strict words is the trace of the concatenation.

Of the listed inputs, 46.1 is not needed, 40.4 is needed only through the two parts `shapeStep` and `fieldStep`, which are proved, and
42.4 only for `WordStep`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N48_6Fin

export IGBlueprint (lowWordClosure)

open IGBlueprint IGBlueprint.Lib.N48_4Fin
open IGBlueprint.Lib.N42_4Fin (Stm42_4)

/-! ### The statement -/

/-- The shared statement of node 48.6. -/
def Stm48_6 : Prop :=
  ∀ (K : ℝ) (p : Seed), narrow K → p.sector K → occupiedLow K p ∧ lowWordClosure K p

/-! ### The steps -/

/-- **A path through all lenses.** -/
def PathStep : Prop := ∀ (a c : Passage) (T : Set Lens) (B : Lens → Curve), Fam a c T B → ∃ φ S, Run a c T B φ S

/-- What the concatenation uses of the field `g`. -/
structure Sct (K : ℝ) (p : Seed) (g : PlaneField) : Prop where
  shape : sectorShape K p (sectorWalls p g)
  str : Str (wallLines p (sectorWalls p g)).1 (wallLines p (sectorWalls p g)).2
  shf : ∀ m : ℤ, Shf m (wallLines p (sectorWalls p g)).1 (wallLines p (sectorWalls p (shift g (m * p.r)))).1 ∧
    Shf m (wallLines p (sectorWalls p g)).2 (wallLines p (sectorWalls p (shift g (m * p.r)))).2
  chd : ∀ l : Lens, l.occupied p (sectorWalls p g) → l.scaled → Chd (crd K p g l)

/-- **Almost every realization.** -/
def RealStep : Prop := ∀ (K : ℝ) (p : Seed), narrow K → p.sector K → ∀ᵐ x ∂wpField p.r, Sct K p x.rep

/-- The lifts of the path `S` are the only concatenations in the sections of the field `g`. -/
structure Stg (K : ℝ) (p : Seed) (g : PlaneField) (S : ℝ → ℂ) : Prop where
  cont : Continuous S
  top : Tendsto (Complex.re ∘ S) atBot atTop
  bot : Tendsto (Complex.re ∘ S) atTop atBot
  low : ∀ j : ℤ, concatenates K p (shift g (j * p.r)) (strip fun s => deck j (S s)) ∧
    ∀ Y, concatenates K p (shift g (j * p.r)) Y → Y = strip fun s => deck j (S s)

/-- **The concatenation in every section.** -/
def SecStep : Prop := ∀ (K : ℝ) (p : Seed) (g : PlaneField), narrow K → p.sector K → Sct K p g → ∃ S, Stg K p g S

/-- **The concatenation is measurable.** -/
def MeasStep : Prop := ∀ (K : ℝ) (p : Seed), narrow K → p.sector K →
  AEMeasurable (fun x : WPField p.r => lowStrip K p x.rep) (wpField p.r)

/-- **The conditional law and the sections.** -/
def KerStep : Prop := ∀ (K : ℝ) (p : Seed), narrow K → p.sector K → (∀ᵐ x ∂wpField p.r, ∃ S, Stg K p x.rep S) →
  AEMeasurable (fun x : WPField p.r => lowStrip K p x.rep) (wpField p.r) → occupiedLow K p

/-- **The closure of the strict words.** -/
def WordStep : Prop := Stm42_4 → ∀ (K : ℝ) (p : Seed), narrow K → p.sector K → (∀ᵐ x ∂wpField p.r, ∃ S, Stg K p x.rep S) →
  lowWordClosure K p

/-- **The assembly.** -/
theorem n48_6_of_steps (hR : RealStep) (hS : SecStep) (hM : MeasStep) (hK : KerStep) (hW : WordStep) (h42 : Stm42_4) : Stm48_6 :=
  fun K p h hp => by
    have h1 : ∀ᵐ x ∂wpField p.r, ∃ S, Stg K p x.rep S := (hR K p h hp).mono fun x hx => hS K p x.rep h hp hx
    exact ⟨hK K p h hp h1 (hM K p h hp), hW h42 K p h hp h1⟩

end IGBlueprint.Lib.N48_6Fin
