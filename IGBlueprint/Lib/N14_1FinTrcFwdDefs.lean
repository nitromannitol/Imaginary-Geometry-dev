import IGBlueprint.Lib.N14_1FinTrcMea
import IGBlueprint.Rectangles

/-!
# Node 11.4 for models without returns: the parts of the forward comparison `Fwd`

`Fwd` compares the laws of the right record for two left curves `x`, `z` with the same record. The two ends are changed one
at a time (`Glue`, `FwdE`). In the picture of a window both ends are the same situation: a chord of the region to the right of
a left curve `X` which runs INTO the window, from `∞` to `0` (at the top the picture is a reflection, at the bottom the chord is
reversed). `Pic` are the left curves of a picture, `InCh X d` the data of an inward chord, `OutCh X d` of an outward chord.

* `EndIn`: the comparison of two inward chords. Its two halves are the comparison (the paths up to the line `v`; node 11.1 with one
  gate) and the lower bound (the rest is good with a probability which is at least a constant; node 11.2).
* `Trf`: at the bottom an outward chord with any word is compared with the one whose word has only the mark at the origin.
* `TurnTop`, `TurnBot`: the laws of the chords at the two ends are the laws in the picture, by reflection and by reversal.

The assembly is in `N14_1FinTrcFwdAsm.lean`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal

namespace IGBlueprint.Lib.N14_1FinTrc
open IGBlueprint IGBlueprint.Lib.N14_1FinTst

attribute [-instance] curveTopology

/-! ### One end at a time -/

/-- The common quantifiers of `Fwd`: the constant `M` and the level `N` do not depend on the level `n` and on the curves. -/
def Uni (Q : (a θ : ℝ) → (End → Curve) → (End → EndBox) → (σ : ℝ) → ℝ≥0∞ → ℕ → Prop) : Prop :=
  ∃ a₀ : ℝ, 1 ≤ a₀ ∧ ∀ a, a₀ ≤ a → ∀ θ, 0 < θ → θ < Real.pi / 8 →
    ∀ γ : End → Curve, (∀ e, ModelIn a θ (γ e)) → ∀ G : End → EndBox, (∀ e, Fits a θ (G e) (turn e (γ e))) →
      ∃ σ₀ : ℝ, 0 < σ₀ ∧ ∀ σ, 0 < σ → σ ≤ σ₀ → ∃ (M : ℝ≥0∞) (N : ℕ), M ≠ ∞ ∧ ∀ n, N ≤ n → Q a θ γ G σ M n

/-- The good right curves in the picture of a window. -/
def OutGood (a θ : ℝ) (Y : Curve) : Prop :=
  Pass (rayBox θ) (rext a θ) Y ∧ ((rayBox θ).fromW ((rayBox θ).fromV Y)).trace ⊆ rrec a θ

/-- The right test at one end. -/
def RightE (a θ : ℝ) (n : ℕ) (e : End) : Set Curve := {y | OutGood a θ (cen n e y)}

/-- Room for the right curve in one picture. -/
def RoomP (a θ : ℝ) (X : Curve) : Prop :=
  ∀ ζ : ℂ, 0 ≤ ζ.im → ζ.im ≤ 3 * θ / 2 → |ζ.re| ≤ 3 * a → logPoint ζ ∉ X.trace

/-- The other end. -/
def oth : End → End
  | .bottom => .top
  | .top => .bottom

/-- **Surgery on a chord.** The right test is the test at both ends, each end can be read after the cut at the other one, and
the record is the cut at both ends in any order. -/
def Surg : Prop := ∀ a θ : ℝ, 1 ≤ a → 0 < θ → θ < Real.pi / 8 → ∃ N : ℕ, ∀ n, N ≤ n → ∀ y : Curve,
  y.start = pt 0 → y.finish = pole → ∀ e,
    (y ∈ RightT a θ n ↔ y ∈ RightE a θ n e ∧ cut n (rayBox θ) e y ∈ RightE a θ n (oth e)) ∧
    (y ∈ RightE a θ n e → cut n (rayBox θ) e y ∈ RightE a θ n (oth e) →
      recR θ n y = cut n (rayBox θ) (oth e) (cut n (rayBox θ) e y))

/-- **Gluing.** The curve with the exterior part of `z` at the bottom and the one of `x` at the top. -/
def Glue : Prop := Uni fun a θ γ G σ _ n => ∀ x ∈ Short a σ γ G n, ∀ z ∈ Short a σ γ G n, Lft x → Lft z → Roomy a θ n z →
  reading n G x = reading n G z → ∃ x' ∈ Short a σ γ G n, Lft x' ∧ RoomP a θ (cen n .bottom x') ∧
    cut n (G .bottom) .bottom x' = cut n (G .bottom) .bottom x ∧ cut n (G .top) .top x' = cut n (G .top) .top z

/-- **The comparison at one end.** The two left curves differ only in the exterior part at the end `e`. -/
def FwdE (e : End) (k : ℝ) (w : Word) : Prop := Uni fun a θ γ G σ M n =>
  ∀ x ∈ Short a σ γ G n, ∀ z ∈ Short a σ γ G n, Lft x → Lft z → RoomP a θ (cen n e z) →
    cut n (G e) e x = cut n (G e) e z →
      ((lawR k w x).restrict (RightE a θ n e)).map (cut n (rayBox θ) e) ≤
        M • ((lawR k w z).restrict (RightE a θ n e)).map (cut n (rayBox θ) e)

/-! ### The pictures -/

/-- The left curves of a picture. -/
structure Pic (a σ : ℝ) (Γ : Curve) (G : EndBox) (X : Curve) : Prop where
  lft : Lft X
  pass : Pass G (lextS σ a Γ G) X
  rcd : (G.fromW (G.fromV X)).trace ⊆ lrec σ a Γ G

/-- An inward chord of the region to the right of `X`: from `∞` to `0`. The right ray is on its left side. -/
structure InCh (X : Curve) (d : ChordData) : Prop where
  legal : d.w.legal
  strip : ∃ U, StripChart d.f U pole (pt 0)
  up : MapsTo d.f half half
  ray : bank d.f .left = Side.right.physicalRay
  crv : bank d.f .right = X.openTrace
  only : d.w.right = []

/-- An outward chord of the region to the right of `X`: from `0` to `∞`. -/
structure OutCh (X : Curve) (d : ChordData) : Prop where
  legal : d.w.legal
  strip : ∃ U, StripChart d.f U (pt 0) pole
  up : MapsTo d.f half half
  ray : bank d.f .right = Side.right.physicalRay
  crv : bank d.f .left = X.openTrace
  only : d.w.left = []

/-- The marks which are not at the origin of the chart have images above the level `b`. -/
def Far (b : ℝ) (d : ChordData) : Prop := ∀ s, ∀ m ∈ d.w.atSide s, m.1 = 0 ∨ high b (d.f (realPt m.1))

/-- The two words have the same readings at the points of the right ray. -/
def SameRay (d d' : ChordData) : Prop := ∀ s t t', t ∈ s.ray → t' ∈ s.ray → d.f (realPt t) = d'.f (realPt t') →
  d.f (realPt t) ∈ Side.right.physicalRay → d.w.cum s |t| = d'.w.cum s |t'|

/-- The quantifiers of the picture. The numbers `B`, `L` bound the words. -/
def UniP (Q : (a θ : ℝ) → Curve → EndBox → (σ : ℝ) → ℝ≥0∞ → Prop) : Prop :=
  ∃ a₀ : ℝ, 1 ≤ a₀ ∧ ∀ a, a₀ ≤ a → ∀ θ, 0 < θ → θ < Real.pi / 8 → ∀ e γ, ModelIn a θ γ → ∀ G, Fits a θ G (turn e γ) →
    ∃ σ₀ : ℝ, 0 < σ₀ ∧ ∀ σ, 0 < σ → σ ≤ σ₀ → ∃ M : ℝ≥0∞, M ≠ ∞ ∧ Q a θ (turn e γ) G σ M

/-- The pairs of data which are compared. -/
structure Two (P : Curve → ChordData → Prop) (a σ : ℝ) (Γ : Curve) (G : EndBox) (L : ℕ) (B : ℝ) (X Z : Curve)
    (d d' : ChordData) : Prop where
  pic : Pic a σ Γ G X
  pic' : Pic a σ Γ G Z
  same : G.fromV X = G.fromV Z
  ch : P X d
  ch' : P Z d'
  bdd : d.bounded L B
  bdd' : d'.bounded L B
  far : Far (5 * a) d
  far' : Far (5 * a) d'
  words : SameRay d d'

/-- **The comparison of two inward chords.** -/
def EndIn (k : ℝ) : Prop := ∀ (L : ℕ) (B r : ℝ), 0 < B → -2 < r → UniP fun a θ Γ G σ M => ∀ X Z d d',
  Two InCh a σ Γ G L B X Z d d' → d.w.total .left = r → d'.w.total .left = r → RoomP a θ Z → ∀ A, MeasurableSet A →
    d.law k {c | OutGood a θ c.rev ∧ (rayBox θ).fromV c.rev ∈ A} ≤ M * d'.law k {c | OutGood a θ c.rev ∧ (rayBox θ).fromV c.rev ∈ A}

/-- The conclusion of `Trf` for one box. -/
def TrfAt (k : ℝ) (L : ℕ) (B : ℝ) (M₀ M : ℝ≥0∞) (a θ : ℝ) (Γ : Curve) (G : EndBox) (σ : ℝ) : Prop := ∀ X Z d d' b b',
  Two OutCh a σ Γ G L B X Z d d' → Two OutCh a σ Γ G L B X Z b b' → d.f = b.f → d'.f = b'.f →
  d.w.cum .right 0 = b.w.cum .right 0 → (∀ m ∈ b.w.right, m.1 = 0) → (∀ m ∈ b'.w.right, m.1 = 0) → RoomP a θ Z →
  (∀ A, MeasurableSet A → b.law k {c | OutGood a θ c ∧ (rayBox θ).fromV c ∈ A} ≤
    M₀ * b'.law k {c | OutGood a θ c ∧ (rayBox θ).fromV c ∈ A}) → ∀ A, MeasurableSet A →
    d.law k {c | OutGood a θ c ∧ (rayBox θ).fromV c ∈ A} ≤ M * d'.law k {c | OutGood a θ c ∧ (rayBox θ).fromV c ∈ A}

/-- **The transfer to a word with one mark.** `d`, `d'` have any word, `b`, `b'` are the same charts with the mark at the origin. If
the records are comparable for `b`, `b'`, then they are for `d`, `d'`. -/
def Trf (k : ℝ) : Prop := ∀ (L : ℕ) (B : ℝ), 0 < B →
  ∃ a₀ : ℝ, 1 ≤ a₀ ∧ ∀ a, a₀ ≤ a → ∀ θ, 0 < θ → θ < Real.pi / 8 → ∀ e γ, ModelIn a θ γ → ∀ G, Fits a θ G (turn e γ) →
    ∃ σ₀ : ℝ, 0 < σ₀ ∧ ∀ σ, 0 < σ → σ ≤ σ₀ → ∀ M₀ : ℝ≥0∞, M₀ ≠ ∞ → ∃ M : ℝ≥0∞, M ≠ ∞ ∧ TrfAt k L B M₀ M a θ (turn e γ) G σ

/-! ### From the curves to the pictures -/

/-- The left curves of the test are left curves of the pictures. -/
def ShortPic : Prop := Uni fun a _ γ G σ _ n => ∀ x ∈ Short a σ γ G n, Lft x → ∀ e, Pic a σ (turn e (γ e)) (G e) (cen n e x)

/-- **The top.** The right curve, read in the upper picture and against its direction, is an inward chord. -/
def TurnTop (k : ℝ) (w : Word) : Prop := ∃ (L : ℕ) (B r : ℝ), 0 < B ∧ -2 < r ∧ ∀ a, 1 ≤ a → ∃ N : ℕ, ∀ n, N ≤ n →
  ∀ x z, Lft x → Lft z → ∃ d d', InCh (cen n .top x) d ∧ InCh (cen n .top z) d' ∧ d.bounded L B ∧ d'.bounded L B ∧
    Far (5 * a) d ∧ Far (5 * a) d' ∧ SameRay d d' ∧ d.w.total .left = r ∧ d'.w.total .left = r ∧
    (lawR k w x).map (fun y => (cen n .top y).rev) = d.law k ∧ (lawR k w z).map (fun y => (cen n .top y).rev) = d'.law k

/-- **The bottom.** The right curve is an outward chord of the lower picture, for the word with the mark at the origin the
reversed chord is an inward chord. -/
def TurnBot (k : ℝ) (w : Word) : Prop := ∃ (L : ℕ) (B r : ℝ), 0 < B ∧ -2 < r ∧ ∀ a, 1 ≤ a → ∃ N : ℕ, ∀ n, N ≤ n →
  ∀ x z, Lft x → Lft z → ∃ d d' b b' i i', OutCh (cen n .bottom x) d ∧ OutCh (cen n .bottom z) d' ∧
    OutCh (cen n .bottom x) b ∧ OutCh (cen n .bottom z) b' ∧ InCh (cen n .bottom x) i ∧ InCh (cen n .bottom z) i' ∧
    (∀ h ∈ [d, d', b, b', i, i'], h.bounded L B ∧ Far (5 * a) h) ∧ SameRay d d' ∧ SameRay b b' ∧ SameRay i i' ∧
    d.f = b.f ∧ d'.f = b'.f ∧ d.w.cum .right 0 = b.w.cum .right 0 ∧ (∀ m ∈ b.w.right, m.1 = 0) ∧ (∀ m ∈ b'.w.right, m.1 = 0) ∧
    i.w.total .left = r ∧ i'.w.total .left = r ∧
    (lawR k w x).map (cen n .bottom) = d.law k ∧ (lawR k w z).map (cen n .bottom) = d'.law k ∧
    (b.law k).map Curve.rev = i.law k ∧ (b'.law k).map Curve.rev = i'.law k

end IGBlueprint.Lib.N14_1FinTrc
