import IGBlueprint.Lib.N11_4TrimChoiceGeom

/-! # Node 11.4: `GeomStep` for the shape `.redraw`, cut in three

`TrimFit` is proved (`Choice.fitStep`).  What is left is `RoomFactsStep` (a Borel set of records on which
`Room` holds), `EndsStep` (local connectivity at the tip, the first end and the far end) and `ChartStep`
(the chart, with the three points in the right order).  `geomStep_redraw_of_parts` gives `GeomStep .redraw`.

`Room` speaks of the record only.  The closings are those of the fixed chord `x₀` moved to the heights of the
record; all of it is seen from the box at the other end, as in `trimK`: flanks and closings moved by `midS`,
the crossed box by `midT`. -/

set_option autoImplicit false
open MeasureTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real

noncomputable section

namespace IGBlueprint.Lib.N11_4
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4Rdm2 IGBlueprint.Lib.N11_4Tfg IGBlueprint.Lib.N11_4F
  IGBlueprint.Lib.N11_4BorelChart

namespace Choice

/-- A flank of the record with its two closings, as it stands in `trimK`. -/
def seenFlank (J₀ J₁ : Junction) (x₀ : MidChord) (z : MidRec) (t : Side) : Set Sph :=
  dilation (Real.exp (midS J₁ .redraw z)) '' flankSet J₀ J₁ .redraw x₀ z t

/-- The crossed box, as it stands in `trimK`. -/
def seenBox (J₀ J₁ : Junction) (z : MidRec) : Set Sph :=
  dilation (Real.exp (midT J₀ J₁ .redraw z)) '' (J₀.box .redraw).F.box.area

/-- The region of the base point between the flanks and their closings, before anything else is drawn. -/
def bare (J₀ J₁ : Junction) (x₀ : MidChord) (z : MidRec) : Set Sph :=
  region (halfᶜ ∪ ⋃ t, seenFlank J₀ J₁ x₀ z t) (midBasePoint J₁ .redraw)

/-- **What the record has to satisfy.** -/
structure Room (J₀ J₁ : Junction) (x₀ : MidChord) (z : MidRec) : Prop where
  /-- the crossing of the first box -/
  across : (J₀.box .redraw).F.box.across z.2.2
  /-- the trimmed flanks are arcs which stay away from the two ends -/
  flankSimple : ∀ t, (z.2.1 t).Simple
  flankOff : ∀ t, pt 0 ∉ (z.2.1 t).trace ∧ pole ∉ (z.2.1 t).trace
  /-- a flank without a label at one of the two ends reaches the boundary -/
  flankWall : ∀ t, J₀.flank .redraw t = none ∨ J₁.flank .redraw t = none →
    ((z.2.1 t).trace ∩ halfᶜ).Nonempty
  /-- close to the launch the domain does not touch the negative ray, behind a closing ray in the half plane -/
  flankNeg : ∀ t : Side, J₀.e.turn '' t.physicalRay = realPt '' Iio 0 → ∀ P ∈ J₀.flank .redraw t,
    (farTail J₀ .redraw (x₀.c t) x₀.D₀ t P).finish ∈ half →
    ∀ᶠ r in nhdsWithin (0 : ℝ) (Iio 0), J₀.e.turn (realPt r) ∉ closure (bare J₀ J₁ x₀ z)
  /-- farther out it touches the negative ray only at points of the flanks themselves -/
  flankOffRay : ∀ t : Side, J₀.e.turn '' t.physicalRay = realPt '' Iio 0 → ∀ P ∈ J₀.flank .redraw t,
    (farTail J₀ .redraw (x₀.c t) x₀.D₀ t P).finish ∈ half →
    closure (bare J₀ J₁ x₀ z) ∩ dilation (Real.exp (midT J₀ J₁ .redraw z)) ''
      (J₀.e.near (-(5 * J₀.L)) ∩ J₀.e.turn '' (realPt '' Iio 0)) ⊆ ⋃ t', seenFlank J₀ J₁ x₀ z t'
  /-- flanks and closings miss the crossed box -/
  boxOff : ∀ t, Disjoint (seenFlank J₀ J₁ x₀ z t) (seenBox J₀ J₁ z)
  /-- the base point is off the flanks, off the crossed box and beyond the reach of the alternative chord -/
  baseFlank : ∀ t, pt (midBasePoint J₁ .redraw) ∉ seenFlank J₀ J₁ x₀ z t
  baseBox : pt (midBasePoint J₁ .redraw) ∉ seenBox J₀ J₁ z
  baseNear : pt (midBasePoint J₁ .redraw) ∉
    dilation (Real.exp (midT J₀ J₁ .redraw z)) '' J₀.e.near (-(5 * J₀.L))
  /-- the region of the base point reaches the crossed box and both ends -/
  meetsBox : (seenBox J₀ J₁ z ∩ bare J₀ J₁ x₀ z).Nonempty
  atFirst : J₀.e.turn (pt 0) ∈ closure (bare J₀ J₁ x₀ z)
  atOther : J₁.e.turn (pt 0) ∈ closure (bare J₀ J₁ x₀ z)

/-- **The facts hold on a Borel set which holds all trimmed records.** -/
def RoomFactsStep : Prop := Every .redraw fun J₀ J₁ r₀ r₁ ρ N₀ B₀ _ _ _ x₀ =>
  ∃ G : Set MidRec, MeasurableSet G ∧
    (∀ x : MidChord, x.OK J₀ J₁ .redraw r₀ r₁ ρ N₀ B₀ → HalfFlanks x → trim J₀ J₁ .redraw x ∈ G) ∧
    ∀ z ∈ G, Room J₀ J₁ x₀ z

/-- The three clauses of `TrimGeom` on local connectivity. -/
structure EndsAt (J₀ J₁ : Junction) (x₀ : MidChord) (R : Curve) (z : MidRec) : Prop where
  tip : LocalAt (trimU J₀ J₁ .redraw x₀ R z) (midTip J₀ J₁ .redraw z)
  first : LocalAt (trimU J₀ J₁ .redraw x₀ R z) (J₀.e.turn (pt 0))
  other : LocalAt (trimU J₀ J₁ .redraw x₀ R z) (J₁.e.turn (pt 0))

/-- The chart clause of `TrimGeom`: the region has a chart with the tip at `0`, the far end at the
point at infinity and the first end on the positive reals. -/
def HasChart (J₀ J₁ : Junction) (x₀ : MidChord) (R : Curve) (z : MidRec) : Prop :=
  ∃ f : SphereMap, ∃ r : ℝ, 0 < r ∧ Extended f half (trimU J₀ J₁ .redraw x₀ R z) ∧
    f (pt 0) = midTip J₀ J₁ .redraw z ∧ f pole = J₁.e.turn (pt 0) ∧ f (pt r) = J₀.e.turn (pt 0)

/-- **Local connectivity at the three points.** -/
def EndsStep : Prop := Every .redraw fun J₀ J₁ _ _ _ _ _ _ W _ x₀ =>
  ∀ (z : MidRec) (R : Curve), Room J₀ J₁ x₀ z → Good J₀ J₁ .redraw x₀ W R z →
    TrimFit J₀ J₁ .redraw x₀ R z → EndsAt J₀ J₁ x₀ R z

/-- **The chart.** -/
def ChartStep : Prop := Every .redraw fun J₀ J₁ _ _ _ _ _ _ W _ x₀ =>
  ∀ (z : MidRec) (R : Curve), Room J₀ J₁ x₀ z → Good J₀ J₁ .redraw x₀ W R z →
    TrimFit J₀ J₁ .redraw x₀ R z → EndsAt J₀ J₁ x₀ R z → HasChart J₀ J₁ x₀ R z

/-- The three statements give `GeomStep .redraw`. -/
theorem geomStep_redraw_of_parts (hr : RoomFactsStep) (he : EndsStep) (hc : ChartStep) :
    GeomStep .redraw := by
  intro J₀ J₁ r₀ r₁ ρ N₀ B₀ phys W S x₀ st h₀ h₁ hρ
  obtain ⟨G, mG, gx, gz⟩ := fitStep .redraw _ _ _ _ _ _ _ _ _ _ _ st h₀ h₁ hρ
  obtain ⟨G', mG', gx', gz'⟩ := hr _ _ _ _ _ _ _ _ _ _ _ st h₀ h₁ hρ
  refine ⟨G ∩ G', mG.inter mG', fun x hx hs => ⟨gx x hx hs, gx' x hx hs⟩, ?_⟩
  rintro z ⟨h, h'⟩ R g
  have room := gz' z h'
  have fit := gz z h R g
  have a := he _ _ _ _ _ _ _ _ _ _ _ st h₀ h₁ hρ z R room g fit
  have ch := hc _ _ _ _ _ _ _ _ _ _ _ st h₀ h₁ hρ z R room g fit a
  exact ⟨fit, ⟨a.tip, a.first, a.other, ch⟩⟩

end Choice
end IGBlueprint.Lib.N11_4
