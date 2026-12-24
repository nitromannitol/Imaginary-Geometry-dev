import IGBlueprint.Lib.N11_4TrimChoicePoly

/-! # Node 11.4: the connectivity of `PathStep`, in three statements

`p` is a point of the past of the chord just before the crossing, `q` a point deep at the end between the two
closing rays.  `OffA` joins them off the gates and the levels far from the end, `OffB` off the closings.  `Finish`
joins them off both (Janiszewski) and ends the path on the negative side.  The paper proof is s2's `EXISTSSTEP.md`.

The two obstacle sets share the boundary, the two flanks from their cuts on, the crossing, and on each side of the
crossed box a curve from the crossing to the flank on that side (the curve of `LabelRoom`). -/

set_option autoImplicit false

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Real unitInterval ComplexConjugate

noncomputable section

namespace IGBlueprint.Lib.N11_4

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4Rdm2 IGBlueprint.Lib.N11_4Tfg IGBlueprint.Lib.N11_4F

namespace Choice

/-- From box coordinates at the first end to the coordinates of the chord. -/
def up (J₀ : Junction) (κ : Shape) (x : MidChord) : Sph → Sph :=
  dilation (Real.exp (J₀.e.sign * x.height₀ J₀ κ))

/-- The flank of the side `t` from its cut at the first end on. -/
def beyond (J₀ : Junction) (κ : Shape) (x : MidChord) (t : Side) : Set Sph :=
  closure ((x.c t).trace \ ((x.c t).cutTo J₀.e (cutOf J₀ κ t x.D₀)).trace)

/-- On each side `s` a curve which starts at the point `F ξ` of the crossing, goes straight in the chart to the
face of the crossed box on the side of `s`, and from there follows the curve `γ s` of `LabelRoom`.  Where the
side `s` has a flank label, the curve ends on a face of the box of that label, and goes on straight in that
chart from `ζ s` to the point `ξ' s` of the flank after its cut. -/
structure Bridge (J₀ : Junction) (κ : Shape) (x : MidChord) where
  τ : ℝ
  γ : Side → ℝ → Sph
  t₀ : Side → ℝ
  ξ : ℂ
  η : Side → ℂ
  sign : τ = 1 ∨ τ = -1
  time : ∀ s, t₀ s ∈ Ioo (0 : ℝ) 1
  cont : ∀ s, ContinuousOn (γ s) (Icc 0 1)
  inside : ∀ s, ∀ u ∈ Ico (0 : ℝ) 1, γ s u ∈ half
  start : ξ ∈ roomStart
  onCross : (J₀.box κ).X.B.F ξ ∈ (x.cross J₀ κ).trace
  face : ∀ s, η s ∈ roomStart ∧ (η s).im = τ * s.sign * 2
  meet : ∀ s, γ s (t₀ s) = dilation (Real.exp (J₀.e.sign * (J₀.box κ).off)) ((J₀.box κ).X.B.F (η s))
  block : ∀ s, Disjoint (γ s '' Icc (t₀ s) 1) (J₀.roomBlock κ s)
  goal : ∀ s, γ s 1 ∈ J₀.roomGoal κ s
  level : ∀ s, γ s '' Icc (t₀ s) 1 ⊆ J₀.e.near (-(14 * J₀.L)) \ closure (J₀.e.near (8 * J₀.L))
  offMid : ∀ s, Disjoint (γ s '' Icc (t₀ s) 1)
    (dilation (Real.exp (J₀.e.sign * (J₀.box κ).off)) '' vMid (J₀.box κ).F.box)
  ζ : Side → ℂ
  ξ' : Side → ℂ
  tie : ∀ s P, J₀.flank κ s = some P → ζ s ∈ roomStart ∧ ξ' s ∈ roomStart ∧
    γ s 1 = dilation (Real.exp (J₀.e.sign * P.off)) (P.X.B.F (ζ s)) ∧
    dilation (Real.exp (J₀.e.sign * (x.D₀ + P.off))) (P.X.B.F (ξ' s)) ∈ beyond J₀ κ x s

/-- The curve of the side `s`. -/
def Bridge.arm {J₀ : Junction} {κ : Shape} {x : MidChord} (b : Bridge J₀ κ x) (s : Side) : Set Sph :=
  up J₀ κ x '' ((J₀.box κ).X.B.F '' segment ℝ b.ξ (b.η s)) ∪
    dilation (Real.exp (J₀.e.sign * x.D₀)) '' (b.γ s '' Icc (b.t₀ s) 1) ∪
    ⋃ P ∈ J₀.flank κ s, dilation (Real.exp (J₀.e.sign * (x.D₀ + P.off))) ''
      (P.X.B.F '' segment ℝ (b.ζ s) (b.ξ' s))

/-- What both obstacle sets contain. -/
def shared (J₀ : Junction) (κ : Shape) (x : MidChord) (b : Bridge J₀ κ x) : Set Sph :=
  halfᶜ ∪ (⋃ t, beyond J₀ κ x t) ∪ up J₀ κ x '' (x.cross J₀ κ).trace ∪ ⋃ s, b.arm s

/-- The obstacles of the gates: the closed gates, and the levels more than `5 L` behind the box. -/
def setA (J₀ J₁ : Junction) (κ : Shape) (phys : (ℝ × ℝ) × Key × Key → Fin 2 → ℂ → Sph) (x : MidChord)
    (b : Bridge J₀ κ x) : Set Sph :=
  shared J₀ κ x b ∪ (⋃ i, closure (phys (x.key J₀ J₁ κ) i '' withRails)) ∪
    (J₀.e.near (x.height₀ J₀ κ - 5 * J₀.L))ᶜ

/-- The obstacles of the closings. -/
def setB (J₀ J₁ : Junction) (κ : Shape) (x₀ x : MidChord) (b : Bridge J₀ κ x) : Set Sph :=
  shared J₀ κ x b ∪ closings J₀ J₁ κ x₀ (trim J₀ J₁ κ x)

/-- A point of the past, so near the crossing that the past from it on stays in the half plane and out of `near (D₀ + 7 L)`. -/
def AtPast (J₀ : Junction) (κ : Shape) (x : MidChord) (p : Sph) : Prop :=
  ∃ u ∈ Ico (0 : ℝ) 1, p = up J₀ κ x (((J₀.box κ).F.box.toV (x.past J₀ κ)).run u) ∧ p ∈ half ∧
    ∀ v ∈ Icc u 1, up J₀ κ x (((J₀.box κ).F.box.toV (x.past J₀ κ)).run v) ∈ half ∧
      up J₀ κ x (((J₀.box κ).F.box.toV (x.past J₀ κ)).run v) ∉ closure (J₀.e.near (x.D₀ + 7 * J₀.L))

/-- The angle, seen from the end point, of the closing ray of the side `t` moved to the height `D`; of the
physical ray where there is no flank label. -/
def dirOf (J₀ : Junction) (κ : Shape) (x₀ : MidChord) (D : ℝ) (t : Side) : ℝ :=
  match J₀.flank κ t with
  | some P => Complex.arg (value (J₀.e.turn (dilation (Real.exp (J₀.e.sign * (D - x₀.D₀)))
      (farTail J₀ κ (x₀.c t) x₀.D₀ t P).finish)))
  | none => if J₀.e.turn '' t.physicalRay = realPt '' Iio 0 then π else 0

/-- A point deep at the end, between the two closing rays. -/
def AtDeep (J₀ : Junction) (κ : Shape) (x₀ x : MidChord) (q : Sph) : Prop :=
  ∃ ρ θ : ℝ, 0 < ρ ∧
    θ ∈ Ioo (min (dirOf J₀ κ x₀ x.D₀ .left) (dirOf J₀ κ x₀ x.D₀ .right))
      (max (dirOf J₀ κ x₀ x.D₀ .left) (dirOf J₀ κ x₀ x.D₀ .right)) ∧
    q = J₀.e.turn (pt ((ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))) ∧ q ∈ J₀.e.near (x.D₀ + 12 * J₀.L)

/-- The path so far stays in the closed half plane.  `MidChord.OK` does not say so yet; once it has this as a field,
this is one line. -/
def PastHalf (κ : Shape) : Prop := Every κ fun J₀ J₁ r₀ r₁ ρ N₀ B₀ _ _ _ _ =>
  ∀ x : MidChord, x.OK J₀ J₁ κ r₀ r₁ ρ N₀ B₀ → x.P.trace ⊆ closure half

/-- At the first end, the far tail of a labelled flank does not touch the physical ray of the other side when that
side is a wall.  `MidChord.OK` does not say so, and the order of the two closing rays needs it too. -/
def TailsOffWall (κ : Shape) : Prop := Every κ fun J₀ _ _ _ _ _ _ _ _ _ x₀ =>
  ∀ t : Side, J₀.flank κ t = none → ∀ P, J₀.flank κ t.opp = some P →
    Disjoint (farTail J₀ κ (x₀.c t.opp) x₀.D₀ t.opp P).trace t.physicalRay

/-- `p` and `q` are joined off the gates. -/
def OffA (κ : Shape) : Prop := Every κ fun J₀ J₁ r₀ r₁ ρ N₀ B₀ phys _ _ x₀ =>
  ∀ x : MidChord, x.OK J₀ J₁ κ r₀ r₁ ρ N₀ B₀ → HalfFlanks x → x.P.trace ⊆ closure half →
    ∀ (b : Bridge J₀ κ x) (p q : Sph),
    AtPast J₀ κ x p → AtDeep J₀ κ x₀ x q → q ∈ connectedComponentIn (setA J₀ J₁ κ phys x b)ᶜ p

/-- `p` and `q` are joined off the closings. -/
def OffB (κ : Shape) : Prop := Every κ fun J₀ J₁ r₀ r₁ ρ N₀ B₀ _ _ _ x₀ =>
  ∀ x : MidChord, x.OK J₀ J₁ κ r₀ r₁ ρ N₀ B₀ → HalfFlanks x → x.P.trace ⊆ closure half →
    (J₀.box κ).K.Nonempty →
    (∀ t : Side, J₀.flank κ t = none → ∀ P, J₀.flank κ t.opp = some P →
      Disjoint (farTail J₀ κ (x₀.c t.opp) x₀.D₀ t.opp P).trace t.physicalRay) →
    ∀ (b : Bridge J₀ κ x) (p q : Sph),
    AtPast J₀ κ x p → AtDeep J₀ κ x₀ x q → q ∈ connectedComponentIn (setB J₀ J₁ κ x₀ x b)ᶜ p

/-- **The order of the two closing rays at the first end.**  Seen from the end point, the ray of the side which
lies on the negative side of the launch has the larger angle, so from a point between the two rays one reaches the
negative real line by crossing that ray only.  No clause on the labels orders the two sides: this has to come from
the orientation of `d.f` and the banks of the chord. -/
def SideOrder (κ : Shape) : Prop := Every κ fun J₀ J₁ _ _ _ _ _ _ _ _ x₀ =>
  ∀ (D : ℝ) (t : Side), J₀.e.turn '' t.physicalRay = realPt '' Iio 0 →
    dirOf J₀ κ x₀ D t.opp < dirOf J₀ κ x₀ D t

/-- Some arc is declared for the central parts of the middle box.  Only this keeps a labelled flank off the middle
box (`Central.mixed`).  Where the set is empty, `MidChord.Arc` has no member. -/
def MidMet (κ : Shape) : Prop := Every κ fun J₀ _ _ _ _ _ _ _ _ _ _ => (J₀.box κ).K.Nonempty

/-- From the two joins to the path. -/
def Finish (κ : Shape) : Prop := Every κ fun J₀ J₁ r₀ r₁ ρ N₀ B₀ phys W _ x₀ =>
  ∀ x : MidChord, x.OK J₀ J₁ κ r₀ r₁ ρ N₀ B₀ → HalfFlanks x → (J₀.box κ).K.Nonempty →
    (∀ (D : ℝ) (t : Side), J₀.e.turn '' t.physicalRay = realPt '' Iio 0 →
      dirOf J₀ κ x₀ D t.opp < dirOf J₀ κ x₀ D t) →
    (∀ (b : Bridge J₀ κ x) (p q : Sph), AtPast J₀ κ x p → AtDeep J₀ κ x₀ x q →
      q ∈ connectedComponentIn (setA J₀ J₁ κ phys x b)ᶜ p) →
    (∀ (b : Bridge J₀ κ x) (p q : Sph), AtPast J₀ κ x p → AtDeep J₀ κ x₀ x q →
      q ∈ connectedComponentIn (setB J₀ J₁ κ x₀ x b)ᶜ p) →
    RoughPath J₀ J₁ κ x₀ W (trim J₀ J₁ κ x)

theorem pathStep_of (κ : Shape) (o : SideOrder κ) (h : PastHalf κ) (w : TailsOffWall κ) (m : MidMet κ)
    (a : OffA κ) (b : OffB κ) (f : Finish κ) : PathStep κ := by
  intro J₀ J₁ r₀ r₁ ρ N₀ B₀ phys W S x₀ St hr₀ hr₁ hρ x ok hs
  exact f J₀ J₁ r₀ r₁ ρ N₀ B₀ phys W S x₀ St hr₀ hr₁ hρ x ok hs (m J₀ J₁ r₀ r₁ ρ N₀ B₀ phys W S x₀ St hr₀ hr₁ hρ)
    (o J₀ J₁ r₀ r₁ ρ N₀ B₀ phys W S x₀ St hr₀ hr₁ hρ)
    (a J₀ J₁ r₀ r₁ ρ N₀ B₀ phys W S x₀ St hr₀ hr₁ hρ x ok hs (h J₀ J₁ r₀ r₁ ρ N₀ B₀ phys W S x₀ St hr₀ hr₁ hρ x ok))
    (b J₀ J₁ r₀ r₁ ρ N₀ B₀ phys W S x₀ St hr₀ hr₁ hρ x ok hs (h J₀ J₁ r₀ r₁ ρ N₀ B₀ phys W S x₀ St hr₀ hr₁ hρ x ok) (m J₀ J₁ r₀ r₁ ρ N₀ B₀ phys W S x₀ St hr₀ hr₁ hρ) (w J₀ J₁ r₀ r₁ ρ N₀ B₀ phys W S x₀ St hr₀ hr₁ hρ))

/-- `ExistsStep` for `.redraw` from the seven statements. -/
theorem existsStep_redraw (o : SideOrder .redraw) (h : PastHalf .redraw) (w : TailsOffWall .redraw)
    (m : MidMet .redraw) (a : OffA .redraw) (b : OffB .redraw) (f : Finish .redraw) : ExistsStep .redraw :=
  existsStep_of_path _ (pathStep_of _ o h w m a b f)

end Choice

end IGBlueprint.Lib.N11_4
