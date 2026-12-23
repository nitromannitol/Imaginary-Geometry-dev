import IGBlueprint.Lib.N14_1FinTrcFwdDefs

/-!
# Node 11.4 for models without returns: the backward comparison with one end at a time

`Bwd` compares the laws of the left record for two right curves `y`, `y'` with the same record. As in the forward comparison
(`N14_1FinTrcFwdDefs.lean`) the exterior parts are changed one end at a time (`GlueR`), and at each end the left curve is read
INTO the window, from `∞` to `0`. Then the comparison is over before the box of the left curve is reached.

The definitions have a side `s`, the side of the curve which is sampled. The case `s = .right` is the forward comparison, the case
`s = .left` the backward one.

* `Tst`: a test of a curve at one end, that is a box, the region of the exterior part and the region of the record. `rayT`: the
  right test, `lftT`: the left test.
* `Cur s X`: `X` is a curve which bounds the region of the side `s`. `InS s X d`, `OutS s X d`: inward and outward chords of the
  region between `X` and the ray of the side `s`. `TwoS`: two such data for two curves with the same record.
* `CmpIn`: the comparison of two inward chords. `CmpTrf`: the transfer from words with one mark to all words.

The parts of `Bwd k w`: `SurgL`, `GlueR`, `PicR` (curves), `TurnTopS .left k w`, `TurnBotS .left k w` (the laws in the pictures),
`EndB k`, `TrfB k` (the comparison). The assembly is in `N14_1FinTrcBweAsm.lean`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal

namespace IGBlueprint.Lib.N14_1FinTrc
open IGBlueprint IGBlueprint.Lib.N14_1FinTst

attribute [-instance] curveTopology

/-! ### Tests at one end -/

/-- A test at one end: the box, the region of the exterior part, the region of the record after the line `w`. -/
structure Tst where
  E : EndBox
  U : Region
  R : Region

/-- The curve passes the test. The conditions on the exterior part and on the record are separate. -/
def Tst.good (T : Tst) (X : Curve) : Prop := Pass T.E T.U X ∧ (T.E.fromW (T.E.fromV X)).trace ⊆ T.R

/-- The test of the right curves. `(rayT a θ).good` is `OutGood a θ`. -/
def rayT (a θ : ℝ) : Tst := ⟨rayBox θ, rext a θ, rrec a θ⟩

/-- The test of the left curves. -/
def lftT (a σ : ℝ) (Γ : Curve) (G : EndBox) : Tst := ⟨G, lextS σ a Γ G, lrec σ a Γ G⟩

/-- The left test at one end. -/
def LeftE (a σ : ℝ) (γ : End → Curve) (G : End → EndBox) (n : ℕ) (e : End) : Set Curve :=
  {x | (lftT a σ (turn e (γ e)) (G e)).good (cen n e x)}

/-! ### Chords of the region on one side of a curve -/

/-- The curves which bound the region of the side `s`: the left curves for `s = .right`, the right curves for `s = .left`. -/
def Cur (s : Side) (X : Curve) : Prop := match s with
  | .right => Lft X
  | .left => Rgt X

/-- The conditional law of the curve on the side `s`. -/
def lawS (s : Side) (k : ℝ) (w : Word) (x : Curve) : Measure Curve := match s with
  | .right => lawR k w x
  | .left => lawL k w x

/-- An inward chord, from `∞` to `0`, of the region between `X` and the ray of the side `s`. -/
structure InS (s : Side) (X : Curve) (d : ChordData) : Prop where
  legal : d.w.legal
  strip : ∃ U, StripChart d.f U pole (pt 0)
  up : MapsTo d.f half half
  ray : bank d.f s.opp = s.physicalRay
  crv : bank d.f s = X.openTrace
  only : d.w.atSide s = []

/-- An outward chord, from `0` to `∞`, of the region between `X` and the ray of the side `s`. -/
structure OutS (s : Side) (X : Curve) (d : ChordData) : Prop where
  legal : d.w.legal
  strip : ∃ U, StripChart d.f U (pt 0) pole
  up : MapsTo d.f half half
  ray : bank d.f s = s.physicalRay
  crv : bank d.f s.opp = X.openTrace
  only : d.w.atSide s.opp = []

/-- The two words have the same readings at the points of the ray of the side `s`. -/
def SameS (s : Side) (d d' : ChordData) : Prop := ∀ j t t', t ∈ j.ray → t' ∈ j.ray → d.f (realPt t) = d'.f (realPt t') →
  d.f (realPt t) ∈ s.physicalRay → d.w.cum j |t| = d'.w.cum j |t'|

/-- The data which are compared: two curves `X`, `Z` in the test `T`, equal from the line `v` on, and two chords. -/
structure TwoS (K : Curve → ChordData → Prop) (s : Side) (T : Tst) (a : ℝ) (L : ℕ) (B : ℝ) (X Z : Curve)
    (d d' : ChordData) : Prop where
  cur : Cur s X
  cur' : Cur s Z
  pic : T.good X
  pic' : T.good Z
  same : T.E.fromV X = T.E.fromV Z
  ch : K X d
  ch' : K Z d'
  bdd : d.bounded L B
  bdd' : d'.bounded L B
  far : Far (5 * a) d
  far' : Far (5 * a) d'
  words : SameS s d d'

/-! ### The comparison -/

/-- **The comparison of two inward chords.** `P` is the test of the curves which bound the region, `Q` the test of the chord, `V`
the condition of room for the second curve. -/
def CmpIn (s : Side) (k : ℝ) (L : ℕ) (B r a : ℝ) (P Q : Tst) (V : Curve → Prop) (M : ℝ≥0∞) : Prop := ∀ X Z d d',
  TwoS (InS s) s P a L B X Z d d' → d.w.total s.opp = r → d'.w.total s.opp = r → V Z → ∀ A, MeasurableSet A →
    d.law k {c | Q.good c.rev ∧ Q.E.fromV c.rev ∈ A} ≤ M * d'.law k {c | Q.good c.rev ∧ Q.E.fromV c.rev ∈ A}

/-- **The transfer to a word with one mark.** If the records are comparable for the words with the mark at the origin, then they
are for all words. -/
def CmpTrf (s : Side) (k : ℝ) (L : ℕ) (B a : ℝ) (P Q : Tst) (V : Curve → Prop) (M₀ M : ℝ≥0∞) : Prop := ∀ X Z d d' b b',
  TwoS (OutS s) s P a L B X Z d d' → TwoS (OutS s) s P a L B X Z b b' → d.f = b.f → d'.f = b'.f →
  d.w.cum s 0 = b.w.cum s 0 → (∀ m ∈ b.w.atSide s, m.1 = 0) → (∀ m ∈ b'.w.atSide s, m.1 = 0) → V Z →
  (∀ A, MeasurableSet A → b.law k {c | Q.good c ∧ Q.E.fromV c ∈ A} ≤ M₀ * b'.law k {c | Q.good c ∧ Q.E.fromV c ∈ A}) →
  ∀ A, MeasurableSet A → d.law k {c | Q.good c ∧ Q.E.fromV c ∈ A} ≤ M * d'.law k {c | Q.good c ∧ Q.E.fromV c ∈ A}

/-- **The comparison of two inward chords to the left of two right curves.** -/
def EndB (k : ℝ) : Prop := ∀ (L : ℕ) (B r : ℝ), 0 < B → -2 < r → UniP fun a θ Γ G σ M =>
  CmpIn .left k L B r a (rayT a θ) (lftT a σ Γ G) (fun _ => True) M

/-- **The transfer to a word with one mark**, for the left curve. -/
def TrfB (k : ℝ) : Prop := ∀ (L : ℕ) (B : ℝ), 0 < B →
  ∃ a₀ : ℝ, 1 ≤ a₀ ∧ ∀ a, a₀ ≤ a → ∀ θ, 0 < θ → θ < Real.pi / 8 → ∀ e γ, ModelIn a θ γ → ∀ G, Fits a θ G (turn e γ) →
    ∃ σ₀ : ℝ, 0 < σ₀ ∧ ∀ σ, 0 < σ → σ ≤ σ₀ → ∀ M₀ : ℝ≥0∞, M₀ ≠ ∞ → ∃ M : ℝ≥0∞, M ≠ ∞ ∧
      CmpTrf .left k L B a (rayT a θ) (lftT a σ (turn e γ) G) (fun _ => True) M₀ M

/-- The same comparison to the right of two left curves. It gives `EndIn`. -/
def EndR (k : ℝ) : Prop := ∀ (L : ℕ) (B r : ℝ), 0 < B → -2 < r → UniP fun a θ Γ G σ M =>
  CmpIn .right k L B r a (lftT a σ Γ G) (rayT a θ) (RoomP a θ) M

/-- The same transfer for the right curve. It gives `Trf`. -/
def TrfR (k : ℝ) : Prop := ∀ (L : ℕ) (B : ℝ), 0 < B →
  ∃ a₀ : ℝ, 1 ≤ a₀ ∧ ∀ a, a₀ ≤ a → ∀ θ, 0 < θ → θ < Real.pi / 8 → ∀ e γ, ModelIn a θ γ → ∀ G, Fits a θ G (turn e γ) →
    ∃ σ₀ : ℝ, 0 < σ₀ ∧ ∀ σ, 0 < σ → σ ≤ σ₀ → ∀ M₀ : ℝ≥0∞, M₀ ≠ ∞ → ∃ M : ℝ≥0∞, M ≠ ∞ ∧
      CmpTrf .right k L B a (lftT a σ (turn e γ) G) (rayT a θ) (RoomP a θ) M₀ M

/-! ### The curves -/

/-- **Surgery on the left curve.** The left test is the test at both ends, each end can be read after the cut at the other one,
and the record is the cut at both ends in any order. -/
def SurgL : Prop := Uni fun a _ γ G σ _ n => ∀ x : Curve, x.start = pt 0 → x.finish = pole → ∀ e,
  (x ∈ Short a σ γ G n ↔ x ∈ LeftE a σ γ G n e ∧ cut n (G e) e x ∈ LeftE a σ γ G n (oth e)) ∧
  (x ∈ LeftE a σ γ G n e → cut n (G e) e x ∈ LeftE a σ γ G n (oth e) →
    reading n G x = cut n (G (oth e)) (oth e) (cut n (G e) e x))

/-- **Gluing.** The right curve with the exterior part of `y'` at the bottom and the one of `y` at the top. -/
def GlueR : Prop := ∀ a θ : ℝ, 1 ≤ a → 0 < θ → θ < Real.pi / 8 → ∃ N : ℕ, ∀ n, N ≤ n → ∀ y ∈ RightT a θ n, ∀ y' ∈ RightT a θ n,
  Rgt y → Rgt y' → recR θ n y = recR θ n y' → ∃ u ∈ RightT a θ n, Rgt u ∧
    cut n (rayBox θ) .bottom u = cut n (rayBox θ) .bottom y ∧ cut n (rayBox θ) .top u = cut n (rayBox θ) .top y'

/-- The right curves of the test are right curves of the pictures. -/
def PicR : Prop := ∀ a θ : ℝ, 1 ≤ a → 0 < θ → θ < Real.pi / 8 → ∃ N : ℕ, ∀ n, N ≤ n → ∀ y ∈ RightT a θ n, Rgt y →
  ∀ e, Rgt (cen n e y) ∧ (rayT a θ).good (cen n e y)

/-! ### The laws in the pictures -/

/-- **The top.** The curve on the side `s`, read in the upper picture and against its direction, is an inward chord. -/
def TurnTopS (s : Side) (k : ℝ) (w : Word) : Prop := ∃ (L : ℕ) (B r : ℝ), 0 < B ∧ -2 < r ∧ ∀ a, 1 ≤ a → ∃ N : ℕ, ∀ n, N ≤ n →
  ∀ x z, Cur s x → Cur s z → ∃ d d', InS s (cen n .top x) d ∧ InS s (cen n .top z) d' ∧ d.bounded L B ∧ d'.bounded L B ∧
    Far (5 * a) d ∧ Far (5 * a) d' ∧ SameS s d d' ∧ d.w.total s.opp = r ∧ d'.w.total s.opp = r ∧
    (lawS s k w x).map (fun y => (cen n .top y).rev) = d.law k ∧ (lawS s k w z).map (fun y => (cen n .top y).rev) = d'.law k

/-- **The bottom.** The curve on the side `s` is an outward chord of the lower picture; for the word with the mark at the origin
the reversed chord is an inward chord. -/
def TurnBotS (s : Side) (k : ℝ) (w : Word) : Prop := ∃ (L : ℕ) (B r : ℝ), 0 < B ∧ -2 < r ∧ ∀ a, 1 ≤ a → ∃ N : ℕ, ∀ n, N ≤ n →
  ∀ x z, Cur s x → Cur s z → ∃ d d' b b' i i', OutS s (cen n .bottom x) d ∧ OutS s (cen n .bottom z) d' ∧
    OutS s (cen n .bottom x) b ∧ OutS s (cen n .bottom z) b' ∧ InS s (cen n .bottom x) i ∧ InS s (cen n .bottom z) i' ∧
    (∀ h ∈ [d, d', b, b', i, i'], h.bounded L B ∧ Far (5 * a) h) ∧ SameS s d d' ∧ SameS s b b' ∧ SameS s i i' ∧
    d.f = b.f ∧ d'.f = b'.f ∧ d.w.cum s 0 = b.w.cum s 0 ∧ (∀ m ∈ b.w.atSide s, m.1 = 0) ∧ (∀ m ∈ b'.w.atSide s, m.1 = 0) ∧
    i.w.total s.opp = r ∧ i'.w.total s.opp = r ∧
    (lawS s k w x).map (cen n .bottom) = d.law k ∧ (lawS s k w z).map (cen n .bottom) = d'.law k ∧
    (b.law k).map Curve.rev = i.law k ∧ (b'.law k).map Curve.rev = i'.law k

/-- For the side `.right` these are the parts of the forward comparison. -/
theorem turnTopS_right {k : ℝ} {w : Word} (h : TurnTopS .right k w) : TurnTop k w := by
  obtain ⟨L, B, r, hB, hr, h⟩ := h
  refine ⟨L, B, r, hB, hr, fun a ha => ?_⟩
  obtain ⟨N, h⟩ := h a ha
  refine ⟨N, fun n hn x z hx hz => ?_⟩
  obtain ⟨d, d', i, i', h⟩ := h n hn x z hx hz
  exact ⟨d, d', ⟨i.1, i.2, i.3, i.4, i.5, i.6⟩, ⟨i'.1, i'.2, i'.3, i'.4, i'.5, i'.6⟩, h⟩

theorem turnBotS_right {k : ℝ} {w : Word} (h : TurnBotS .right k w) : TurnBot k w := by
  obtain ⟨L, B, r, hB, hr, h⟩ := h
  refine ⟨L, B, r, hB, hr, fun a ha => ?_⟩
  obtain ⟨N, h⟩ := h a ha
  refine ⟨N, fun n hn x z hx hz => ?_⟩
  obtain ⟨d, d', b, b', i, i', h1, h2, h3, h4, h5, h6, h⟩ := h n hn x z hx hz
  exact ⟨d, d', b, b', i, i', ⟨h1.1, h1.2, h1.3, h1.4, h1.5, h1.6⟩, ⟨h2.1, h2.2, h2.3, h2.4, h2.5, h2.6⟩,
    ⟨h3.1, h3.2, h3.3, h3.4, h3.5, h3.6⟩, ⟨h4.1, h4.2, h4.3, h4.4, h4.5, h4.6⟩, ⟨h5.1, h5.2, h5.3, h5.4, h5.5, h5.6⟩,
    ⟨h6.1, h6.2, h6.3, h6.4, h6.5, h6.6⟩, h⟩

theorem InCh.toS {X : Curve} {d : ChordData} (h : InCh X d) : InS .right X d := ⟨h.1, h.2, h.3, h.4, h.5, h.6⟩

theorem OutCh.toS {X : Curve} {d : ChordData} (h : OutCh X d) : OutS .right X d := ⟨h.1, h.2, h.3, h.4, h.5, h.6⟩

theorem Two.toS {K : Curve → ChordData → Prop} {K' : Curve → ChordData → Prop} (hK : ∀ X d, K X d → K' X d) {a σ : ℝ} {Γ : Curve}
    {G : EndBox} {L : ℕ} {B : ℝ} {X Z : Curve} {d d' : ChordData} (h : Two K a σ Γ G L B X Z d d') :
    TwoS K' .right (lftT a σ Γ G) a L B X Z d d' :=
  ⟨h.pic.lft, h.pic'.lft, ⟨h.pic.pass, h.pic.rcd⟩, ⟨h.pic'.pass, h.pic'.rcd⟩, h.same, hK _ _ h.ch, hK _ _ h.ch', h.bdd, h.bdd',
    h.far, h.far', h.words⟩

theorem endIn_of {k : ℝ} (h : EndR k) : EndIn k := by
  intro L B r hB hr
  obtain ⟨a₀, b, h⟩ := h L B r hB hr
  refine ⟨a₀, b, fun a ha θ h0 h1 e γ hγ G hG => ?_⟩
  obtain ⟨σ₀, hs, h⟩ := h a ha θ h0 h1 e γ hγ G hG
  refine ⟨σ₀, hs, fun σ i0 i1 => ?_⟩
  obtain ⟨M, hM, h⟩ := h σ i0 i1
  exact ⟨M, hM, fun X Z d d' t r1 r2 hR => h X Z d d' (t.toS fun _ _ => InCh.toS) r1 r2 hR⟩

theorem trf_of {k : ℝ} (h : TrfR k) : Trf k := by
  intro L B hB
  obtain ⟨a₀, b, h⟩ := h L B hB
  refine ⟨a₀, b, fun a ha θ h0 h1 e γ hγ G hG => ?_⟩
  obtain ⟨σ₀, hs, h⟩ := h a ha θ h0 h1 e γ hγ G hG
  refine ⟨σ₀, hs, fun σ i0 i1 M₀ hM0 => ?_⟩
  obtain ⟨M, hM, h⟩ := h σ i0 i1 M₀ hM0
  exact ⟨M, hM, fun X Z d d' b b' t t' e1 e2 e3 e4 e5 hR => h X Z d d' b b' (t.toS fun _ _ => OutCh.toS)
    (t'.toS fun _ _ => OutCh.toS) e1 e2 e3 e4 e5 hR⟩

end IGBlueprint.Lib.N14_1FinTrc
