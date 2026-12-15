import IGBlueprint.S34Inward
import IGBlueprint.S34Cells

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint
/-! A simultaneous countable version. Use the centered area
parametrization to describe the sample. Condition only on the
directed past, its marks and the exterior field. -/

def ordinaryInversion (k : ℝ) : Seed := ⟨dual k,dual k-6,0⟩

namespace Inward

def fromContour (e : Inward) (u : ℂ) (c : Contour) :=
  e.I = Iio (c.through u) ∧ (∀ t ∈ e.I, e.η t = c.η t - u) ∧ e.chain

/-- Match the two accesses in uniformizing coordinates before
applying the physical boundary map. -/
def identifies (e : Inward) (s : ℝ) (z u : ℂ) (l : Lens) :=
  e.w s - e.v s ∈ Ioo 0 fullTurn ∧
  ∃ T, StripChart T disc (cpt (e.w s)) (cpt (e.v s)) ∧
    EqOn (translate u ∘ e.f s ∘ T) (l.chartAt z) half

def levels (e : Inward) (p : Seed) (s : ℝ) (i : ℤ) :=
  (s,e.U ∘ min s,fun t => e.word p (min s t) i)

end Inward

variable {Ω : Type} [MeasurableSpace Ω]

def atEarlierVisit (P : Measure Ω) (k : ℝ) (z u : ℂ) (h : Ω → PlaneField)
    (L R : Ω → Ray) (e : Ω → Inward) :=
  let p := ordinaryInversion k
  let c := ordinaryContour k ∘ h
  let Q := P.restrict {x | (c x).through z < (c x).through u}
  let B := fun x => (c x).side z .left
  let d := wallData L R
  let H₀ := wallSection k L h
  let l := fun x => diskAt k (d x) .right (u-z)
  let s := fun x => (e x).A ((c x).through z)
  (∀ᵐ x ∂Q, (l x).atWalls k (d x) .right ∧ u ∈ points ((l x).window z) ∧
    (e x).identifies (s x) z u (l x)) ∧
  ∃ i : Ω → ℤ,
    let M := fun x => (d x,(l x).chartCode,(e x).levels p (s x) (i x))
    let Z := fun x => (B x,M x,offDisk (l x) z (H₀ x),(e x).word p (s x) (i x))
    let D₀ := fun x => (e x).diskField p (s x) (moveField ⊤ u 0 (H₀ x))
    Recovers Q B M ∧ Given Q Z (fun x => ((e x).future (s x) (i x),D₀ x))
      (fun y => diskK p.q 0 (p.C+p.P) y.2.2.2)

def ordinaryProjection (P : Measure Ω) (k : ℝ) (u : ℂ) (h : Ω → PlaneField)
    (z : ℕ → ℂ) (L R : ℕ → Ω → Ray) :=
  let p := ordinaryInversion k
  let c := ordinaryContour k ∘ h
  let F := fun x => reduceField p.r (moveField ⊤ u 0 (h x))
  ∃ (e : Ω → Inward) (X : Ω → PlaneRay),
    HasLawOn P (fun x => (X x,invertedField p (F x))) (entrance p) ∧
    Recovers P F X ∧ Recovers P c X ∧
    (∀ᵐ x ∂P, (c x).atMark u ∧ (e x).fromContour u (c x) ∧
      (e x).projects (X x) ∧ (8 ≤ dual k → StrictMonoOn (e x).A (e x).I)) ∧
    ∀ i, atEarlierVisit P k (z i) u h (L i) (R i) e

/-- 34.5. One full-probability event for the countable lists.
Every flat is collapsed with both endpoints retained. -/
theorem n34_5 (k : ℝ) (P : Measure Ω) (z u : ℕ → ℂ) (h : Ω → PlaneField)
    (L R : ℕ → Ω → Ray) (hk : flowing k) (hp : IsProbabilityMeasure P)
    (hl : ∀ i, ordinarySample P (.plane (period k)) k (z i) (π/2) h (L i))
    (hr : ∀ i, ordinarySample P (.plane (period k)) k (z i) (-π/2) h (R i)) :
    (∀ᵐ x ∂P, ∀ i, (ordinaryContour k (h x)).atMark (z i)) ∧
    ∀ j, ordinaryProjection P k (u j) h z L R := by
  sorry

end IGBlueprint
