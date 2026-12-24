import IGBlueprint.Lib.N11_4GeoKeep

/-!
# Node 11.4: `GeomLabels` cut into a statement on one family and one on routes

* `FamilyStep`: the labels of one compact family of chords; each has the clauses `LabelOK`, and every
  chord which passes the test of the family uses one of them.
* `RoutesStep`: labels whose boxes, crossings and chords are apart have routes which are apart.

`Ready` and `Sep` are the notions of the draft `N11_4Routes` of the other group, with their words
(`square` is written out).  The assembly is in `N11_4GeoAsm`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped Real

namespace IGBlueprint.Lib.N11_4Geo
open IGBlueprint IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4GeoA

/-- A set moved towards the end `e` by `t`. -/
def shift (e : End) (t : ℝ) (S : Set Sph) : Set Sph := dilation (Real.exp (e.sign * t)) '' S

/-- The part of the box round `v` in which a route starts. -/
def square (ρ : ℝ) : Set ℂ := {z : ℂ | z.re ∈ Icc (-1) ρ ∧ |z.im| ≤ 1}

/-- What one label needs for its route. -/
structure Ready (e : End) (B : EndBox) (T : Tube) (a : Curve) (K : Set Curve) (U : Set Sph) :
    Prop where
  emb : IsOpenEmbedding B.F
  area : B.area ⊆ half
  tube : T.valid
  first : ∀ ρ < (1 / 2 : ℝ), B.F '' square ρ ⊆ T.patch 0
  later : ∀ i, 1 ≤ i → i < T.n → ∀ ρ < (1 / 2 : ℝ), Disjoint (T.patch i) (B.F '' square ρ)
  chord : halfChord a
  simple : a.Simple
  passes : B.passes (e.outward a)
  follows : T.follows (B.toV (e.outward a)).rev
  crossing : B.crossing (e.outward a) ∈ K
  member : ∀ x ∈ K, x.start ∈ B.v ∧
    x.trace ⊆ B.F '' {z ∈ EndBox.frame | z.re ∈ Icc 0 2 ∧ |z.im| ≤ 1 / 2} ∧ x.trace ⊆ U
  closed : IsClosed U

/-- The labels of two routes are apart. -/
structure Sep (e : End) (s t : ℝ) (B B' : EndBox) (a a' : Curve) (U U' : Set Sph) : Prop where
  boxes : Disjoint (shift e s B.area) (shift e t B'.area)
  boxSet : Disjoint (shift e s B.area) (shift e t U')
  boxChord : Disjoint (shift e s B.area) (shift e t a'.trace)
  chordSet : Disjoint (shift e s a.trace) (shift e t U')
  chords : shift e s a.trace ∩ shift e t a'.trace ⊆ {e.turn (pt 0), e.turn pole}

/-- Routes for several labels at once. -/
def RoutesStep : Prop :=
  ∀ (ι : Type) [Finite ι] (e : End) (τ : ι → ℝ) (B : ι → EndBox) (T : ι → Tube)
    (a : ι → Curve) (U : ι → Set Sph) (K : ι → Set Curve),
    (∀ k, Ready e (B k) (T k) (a k) (K k) (U k)) →
    (∀ k k', k ≠ k' → Sep e (τ k) (τ k') (B k) (B k') (a k) (a k') (U k) (U k')) →
    ∃ δ > 0, ∀ y : ι → Curve, (∀ k, y k ∈ K k) → ∃ r : ι → Curve,
      (∀ k, Route (T k) e (B k) δ (y k) (r k)) ∧
      ∀ k k', k ≠ k' →
        meetAtEnd e (movedTo e (τ k) (r k)) (movedTo e (τ k') (r k')) ∧
        Disjoint (movedTo e (τ k) (r k)).trace (movedTo e (τ k') (y k')).trace

/-- The points of the recorded crossings. -/
def recorded (F : BoxData) : Set Sph := closure (⋃ x ∈ F.K, x.trace)

/-- The tubes of the label climb at the gates below their last patches. -/
def ClimbsTo (e : End) (L : ℝ) (T : Tube) (n : ℝ) : Prop :=
  ∀ i, 0 < gates i → gates i ≤ n → Climbs e L T (gates i)

/-- Every clause on one label: `K` is the family of the chords, `P` the arcs of the label. -/
structure LabelOK (e : End) (L ρ n1 n2 m : ℝ) (K : Set Curve) (N0 : ℕ) (A : ArcLabel) (F : BoxData)
    (P : Set Curve) : Prop where
  check : A.checkArc = checkArc e L P
  basic : A.B.valid ∧ A.B.area ⊆ band 0 (L / 2) ∧ A.broad.valid ∧ A.longer.valid
  near : ∀ T ∈ ({A.broad, A.longer} : Set Tube), ∀ k < T.n, T.patch k ∩ closure half ⊆ e.near (-L)
  box : ∀ N, N0 ≤ N → LabelBox A e N (L / 2) F
  inner : Inner F
  through : Through A.broad e L n1 ∧ Through A.longer e L n2
  narrower : ∀ c, A.longer.follows c → A.broad.follows c
  ends : A.broad.patch (A.broad.n - 1) = e.near (n1 * L) ∧
    A.longer.patch (A.longer.n - 1) = e.near (n2 * L)
  compact : compactCurves P
  under : ∀ x ∈ P, ∃ c ∈ K, x.trace ⊆ c.trace
  arcs : ∀ x ∈ P, x.Simple ∧ OffTube e 0 A.broad 1 x ∧ OffTube e 0 A.longer 1 x ∧ Staged e L x ∧
    Straight A.B x
  tight : TightOne ρ L e A F P {A.broad} ∧ TightLong ρ L e A
  lane : A.broad.n ≤ A.longer.n ∧ ∀ k, k + 1 < A.broad.n → A.longer.patch k ⊆ A.broad.patch k
  held : HeldTo e L A.broad n1 m
  climbs : ClimbsTo e L A.broad n1 ∧ ClimbsTo e L A.longer n2
  ready : ∀ (x : Bool) (a : Curve), halfChord a → a.Simple → A.uses e x a →
    Ready e A.B (if x then A.longer else A.broad) a F.K (recorded F)

/-- A compact family of simple chords' arcs: open middles, or shields off the opposite ray and without
an interval on their own. -/
structure FamOK (K : Set Curve) : Prop where
  compact : compactCurves K
  simple : ∀ c ∈ K, c.Simple ∧ c.trace ⊆ closure half
  shape : (∀ c ∈ K, c.trace ⊆ half) ∨
    ∃ s : Side, ∀ c ∈ K, Disjoint c.trace s.opp.physicalRay ∧ noRealInterval c s

/-- The levels of the tubes: last patches, and the bound of the discs of the broad tube. -/
def Levels (n1 n2 m : ℝ) : Prop := (n1 = 8 ∧ n2 = 16 ∧ m = 12) ∨ (n1 = 12 ∧ n2 = 16 ∧ m = 15)

/-- The labels of one family. -/
def FamilyStep : Prop :=
  ∀ᶠ L : ℝ in atTop, ∀ (e : End) (K : Set Curve), FamOK K → ∀ n1 n2 m : ℝ, Levels n1 n2 m →
    ∀ ρ : ℝ, 0 < ρ → ∀ margin : ℝ, 0 < margin →
      ∃ (J : Type) (_ : Finite J) (lab : J → ArcLabel) (G : J → BoxData) (P : J → Set Curve) (N0 : ℕ),
        (∀ j, LabelOK e L ρ n1 n2 m K N0 (lab j) (G j) (P j)) ∧
        ∀ c, halfChord c → c.Simple → subarcIn K (40 * L) margin c →
          (∀ i, noReturn (gates i * L) (L / 10) c) →
          ∃ j, (lab j).uses e false c ∧ (lab j).uses e true c

end IGBlueprint.Lib.N11_4Geo
