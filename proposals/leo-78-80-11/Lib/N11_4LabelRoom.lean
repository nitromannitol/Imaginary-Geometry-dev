import IGBlueprint.Lib.S2_N11_4Frames

/-! # Node 11.4: room beside the other flank

The clause on the labels without which the statements of the first gates of 11.4 are false: the models `J.OK` does not forbid that a tube of the middle
label fills the whole gap between the middle box and a shield, and then the past of a chord, which is only kept out of that tube, reaches any point where
a gate could end on a flank.

`LabelRoom J κ`: the box of `J` has a crossing which goes far (`FarArc`), and for each side `s` there is a curve in the half plane which starts in the
part of the crossed box just beyond its side `v`, leaves that part on the side `s`, and goes to a face of the box of the flank on `s` (if that flank has no
label, to the wall short of the cut). After it has left, it meets nothing of the crossed box nor of either flank: broad tube, middle of the side `v` of the
box, central arcs, crossings (`strand`), nor the box of the other flank; and it stays between the levels `-14 L` and `8 L`, where the gates may lie, and
off the middle of the side `v`. The box has a crossing (`F.K` is not empty). Which of the two faces `im = ±2` of the crossed box belongs to the left side is not fixed (`τ`). The clause and the
statements which assume it are asked only for `.redraw` (the labels have it for `.free` too, but for `.walk s` the end clause can fail). `J.OK` is
unchanged. -/

set_option autoImplicit false
open Set
open scoped Real

noncomputable section

namespace IGBlueprint.Lib.N11_4
open IGBlueprint IGBlueprint.Lib

/-- The part of the box frame just beyond the side `v`. -/
def roomStart : Set ℂ := {z | 1 / 2 < z.re ∧ z.re < 3 / 2 ∧ |z.im| ≤ 2}

/-- The middle of the side `v` of a box.  Every crossing of the box starts here; an arc may come back and cross the rest of `v`. -/
def vMid (B : EndBox) : Set Sph := B.F '' {z ∈ EndBox.frame | z.re = 0 ∧ |z.im| ≤ 1}

/-- The closed patches of a tube, moved by the offset `t` towards the end `e`. -/
def closedPatches (e : End) (t : ℝ) (T : Tube) : Set Sph := ⋃ k ∈ Iio T.n, closure (patchAt e t T k)

/-- The traces of a family of central arcs, moved likewise. -/
def movedArcs (e : End) (t : ℝ) (K : Set Curve) : Set Sph := ⋃ c ∈ K, (movedTo e t c).trace

namespace Junction

variable (J : Junction)

/-- Some crossing in the compact set of the box starts on `v` and goes beyond `-20 L`. -/
def FarArc (κ : Shape) : Prop :=
  ∃ c ∈ (J.box κ).K, c.start ∈ (J.box κ).F.box.v ∧ c.finish ∉ J.e.near (-(20 * J.L))

/-- What a label occupies near its box: the broad tube, the middle of the side `v`, the central arcs and the crossings. -/
def strand (P : Piece) : Set Sph :=
  closedPatches J.e P.off P.X.broad ∪ dilation (Real.exp (J.e.sign * P.off)) '' vMid P.X.B ∪ movedArcs J.e P.off P.K ∪
    movedArcs J.e P.off P.F.K

/-- What the curve of the side `s` must miss once it has left the crossed box. -/
def roomBlock (κ : Shape) (s : Side) : Set Sph :=
  J.strand (J.box κ) ∪ (⋃ t : Side, ⋃ Q ∈ J.flank κ t, J.strand Q) ∪
    ⋃ t ∈ {t : Side | t ≠ s}, ⋃ Q ∈ J.flank κ t, boxAt J.e Q.off Q.X.B

/-- Where the curve of the side `s` ends. -/
def roomGoal (κ : Shape) (s : Side) : Set Sph :=
  match J.flank κ s with
  | some P => dilation (Real.exp (J.e.sign * P.off)) '' (P.X.B.F '' {z | z ∈ roomStart ∧ |z.im| = 2})
  | none => s.physicalRay \ closure (J.e.near (J.deep 0))

/-- **The room clause.** -/
def LabelRoom (κ : Shape) : Prop :=
  J.FarArc κ ∧ (∃ τ : ℝ, (τ = 1 ∨ τ = -1) ∧ ∀ s : Side, ∃ γ : ℝ → Sph, ∃ t₀ ∈ Ioo (0 : ℝ) 1,
    ContinuousOn γ (Icc 0 1) ∧ (∀ u ∈ Ico (0 : ℝ) 1, γ u ∈ half) ∧
    (∀ u ∈ Icc 0 t₀, γ u ∈ dilation (Real.exp (J.e.sign * (J.box κ).off)) '' ((J.box κ).X.B.F '' roomStart)) ∧
    γ t₀ ∈ dilation (Real.exp (J.e.sign * (J.box κ).off)) ''
      ((J.box κ).X.B.F '' {z | z ∈ roomStart ∧ z.im = τ * s.sign * 2}) ∧
    Disjoint (γ '' Icc t₀ 1) (J.roomBlock κ s) ∧ γ 1 ∈ J.roomGoal κ s ∧
    γ '' Icc t₀ 1 ⊆ J.e.near (-(14 * J.L)) \ closure (J.e.near (8 * J.L)) ∧
    Disjoint (γ '' Icc t₀ 1) (dilation (Real.exp (J.e.sign * (J.box κ).off)) '' vMid (J.box κ).F.box)) ∧
  (J.box κ).F.K.Nonempty

end Junction
end IGBlueprint.Lib.N11_4
