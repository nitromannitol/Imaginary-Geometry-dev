import IGBlueprint.ConeVisits

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint
namespace ConeVisits

local instance markSigma : MeasurableSpace RegularMark := inferInstance
local instance pairSigma : MeasurableSpace RegularPair := inferInstance

variable {p : Seed} {Ω : Type} [MeasurableSpace Ω] (d : ConeVisits p Ω)

/-- Test one marked pair for success and for the domain, two pairs
for order. Use the SAME functions in all real sections. -/
def tested (P : Measure Ω) :=
  ∃ (hit : ℕ → ℤ → RegularPair → Bool) (read : ℕ → RegularPair → Window)
    (le : ℕ → ℕ → RegularPair × RegularPair → Bool),
    (∀ i j, Measurable (hit i j)) ∧ (∀ i, Measurable (read i)) ∧
    (∀ i j, Measurable (le i j)) ∧
    (∀ i n j, AEMeasurable (fun x => d.test x i n j) P) ∧
    ∀ᵐ x ∂P, ∀ i n,
      (∀ j, hit i j (d.test x i n j) = true ↔ x ∈ d.visited i ∧ j = d.chosen x i+n) ∧
      (x ∈ d.visited i →
        let u := d.logarithm i (d.chosen x i+n)
        let a := regularArms p (d.liftField x n) u
        let B := (d.past x i).finiteTrace
        range a.1.pos ∪ range a.2.pos ⊆ B ∧ read i (d.success x i n) = d.target x i ∧
          ∀ j, x ∈ d.visited j →
            (le j i (d.success x j n,d.success x i n) = true ↔ d.time x j ≤ d.time x i))

def exteriorRecord (i : ℕ) (x : Ω) :=
  let B := d.outside x i
  let g : Patch := ⟨B,restrictField B (d.realField i x)⟩
  (d.past x i,d.target x i,d.changes i x,g)

def freshDomain (P : Measure Ω) (i : ℕ) :=
  let Q := d.event P i
  let h := d.realField i
  let A := fun x => points (d.target x i)
  let Z := d.record i
  AEMeasurable h Q ∧ Recovers Q Z (d.exteriorRecord i) ∧
  (∃ X : Ω → PlaneField, Measurable X ∧ X =ᵐ[Q] h ∧ ProjectionTest Q (readSigma Q Z) X 0 A) ∧
  ∃ M : Ω → PlaneField, GreenGiven Q (readSigma Q (fun x => (Z x,M x))) h M A ∧
    ∀ᵐ x ∂Q, fieldGrowth (d.target x i) (M x)

end ConeVisits

/-- 46.2. Accumulated spherical area, all successful marks up to
the visit and the open exterior period field. No failures disclosed. -/
theorem n46_2 {Ω : Type} [MeasurableSpace Ω] (K : ℝ) (p : Seed)
    (P : Measure Ω) (d : ConeVisits p Ω) (hp : p.sector K)
    (ha : d.admissible P) (ht : d.tested P) :
    (∀ᵐ x ∂P, (d.path x).areaRegular) ∧ ∀ i, d.freshDomain P i := by
  sorry

end IGBlueprint
