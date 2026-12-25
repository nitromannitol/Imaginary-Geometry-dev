import MoT.SrfFan

/-!
# Words for piece 13-F (the fan, text §13.1)

* `ray γ T x`: the curve at the position `x` of the fan of weight `T`, a function of the field.
* `Beyond s y x`: the position `x` lies on the side `s` of the position `y`.
* `width s T y`, `subPos s y x`: weight of the part on the side `s` of the ray `y`, and the position `x` counted in it.
* `sideField γ y p h`: the field of a component `p` of the complement of the ray `y`, as the field of a smaller fan.
* `FieldGiven`: what the field looks like given the ray `y`. `CurvesGiven`: the same for the curves on one side only.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S13F

/-- The curve at the position `x` of the fan of weight `T`: angle `(1-x) λ/χ` (text §13.1). -/
def ray (γ T x : ℝ) : HField → Curve :=
  (fanData γ T).line (γ ^ 2) 0 ((1 - x) * lam (γ ^ 2) / chi (γ ^ 2))

/-- The position `x` lies on the side `s` of the position `y`. Positions grow to the right. -/
def Beyond (s : Side) (y x : ℝ) : Prop := s.select (x < y) (y < x)

/-- The weight of the part of a fan of weight `T` on the side `s` of the position `y`. -/
def width (s : Side) (T y : ℝ) : ℝ := s.select y (T - y)

/-- The position `x`, counted from the left end of the part on the side `s` of the position `y`. -/
def subPos (s : Side) (y x : ℝ) : ℝ := s.select x (x - y)

/-- The field in the chart of a component `p` of the complement of the ray `y`, with the height `yλ` of the left bank
taken off if `p` is on the right. It has the boundary heights of the fan of weight `width p.side T y`. -/
def sideField (γ y : ℝ) (p : Pocket) (h : HField) : HField :=
  shift (p.inPocket (γ ^ 2) h) (-(p.side.select 0 (y * lam (γ ^ 2))))

/-- The rays on the side `s` of the position `y`, as one random family. -/
def sideRays (γ T y : ℝ) {ι : Type} (x : ι → ℝ) (s : Side) (h : HField) (i : {i // Beyond s y (x i)}) : Curve :=
  ray γ T (x i) h

/-- **The conditional law `μ` of the field given that the ray `y` is the curve `c`.** A component of the complement of `c`
is a library `Pocket` `p` with `p.ofChord c`; `p.chart` is *any* chart of it from opening to closing, so every statement
holds for all normalizations at once.
* `same`: the ray `y` is `c`.
* `pocket`: in each component, on either side, the field is the field of a fan of the weight of that side, and the pieces
  of the rays on that side are the rays of this smaller fan, all functions of the same component field.
* `across`: the fields of all components, *of both sides together*, are independent.
* `pasted`: a ray on the side `s` runs through the closed components on that side, in their order, and nowhere else.
* `sides`: the family of the rays on the left and the family of the rays on the right are independent. -/
structure FieldGiven (γ T y : ℝ) {ι : Type} (x : ι → ℝ) (c : Curve) (μ : Measure HField) : Prop where
  prob : IsProbabilityMeasure μ
  same : ∀ᵐ h ∂μ, ray γ T y h = c
  pocket : ∀ p : Pocket, p.ofChord c → HasLawOn μ (sideField γ y p) (fanData γ (width p.side T y)).law ∧
    ∀ᵐ h ∂μ, ∀ i, Beyond p.side y (x i) →
      p.branch (ray γ T (x i) h) = ray γ (width p.side T y) (subPos p.side y (x i)) (sideField γ y p h)
  across : Across μ (fun p => p.ofChord c) (sideField γ y)
  pasted : ∀ᵐ h ∂μ, ∀ s i, Beyond s y (x i) → Pasted c (ray γ T (x i) h) s
  sides : IndepFun (sideRays γ T y x .left) (sideRays γ T y x .right) μ

/-- The law of a fan of weight `T'` with rays at the positions `x'`. -/
def raysLaw (γ T' : ℝ) {J : Type} (x' : J → ℝ) : Measure (J → Curve) :=
  (fanData γ T').law.map fun h i => ray γ T' (x' i) h

/-- **The conditional law `ν` of the rays on the side `s` of the ray `y = c`**: in each component on that side, in any of
its charts, they are the rays of a fan of the weight of that side; independent over the components. -/
structure CurvesGiven (γ T y : ℝ) {ι : Type} (x : ι → ℝ) (s : Side) (c : Curve)
    (ν : Measure ({i // Beyond s y (x i)} → Curve)) : Prop where
  prob : IsProbabilityMeasure ν
  pasted : ∀ᵐ r ∂ν, ∀ i, Pasted c (r i) s
  pocket : ∀ p : Pocket, p.ofChord c → p.side = s → HasLawOn ν (fun r i => p.branch (r i))
    (raysLaw γ (width s T y) fun i : {i // Beyond s y (x i)} => subPos s y (x i))
  across : Across ν (fun p => p.ofChord c ∧ p.side = s) fun p r i => p.branch (r i)

end MoT.S13F
