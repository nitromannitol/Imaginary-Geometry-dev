import IGBlueprint.Lib.N72_4FinMrgDefs
import IGBlueprint.Lib.N72_4FinMrgTrp
import IGBlueprint.Lib.N72_4FinMrgExw

/-!
# Node 72.4, the merging: the parts of `Merge`

Three worlds. The *disk*: the field `f` in a window `V` with a real interval `J` as its flat side, the wall `A`. The *chord world*: a sample `(c, F)` of the word
`Word.one .left (-m) h`, `m = 0` or `m = 1`; its part beyond `-m` has the constant height `fh k h`. The *flat world*: a sample `(C, G)` of the word `adjacent h (-2-h)`.

* `Crd`: the field `f` is the field `F` in a coordinate `Θ`, which is real on `J`.
* `Ln`: the curve `E` is a line of the field `f` from the real point `y`, until the time `s₁`: the image of a sample of a word which is flat on the image of `J`.
* `View`: the wall `A` on `(ta, tb]` is the chord `c` of a sample of the chord world.
* `Cl`, `Jl`: a line joins the chord (the wall) near a contact, on its right, without a visit to the real line on the left of the contact.

The parts (each stands alone): `FlatStep`, `PrbExStep`, `ChdStep`, `LaterStep`, `FstAStep`, `FstBStep`, `CarryStep`, `TailStep`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N72_4Fin.Mg

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N72_3Fin (Fit)
open IGBlueprint.Lib.N5_2Fin (shiftField)
open IGBlueprint.Lib.N62_6Fin (Lk)

/-! ### Common notions -/

/-- The real points of `J` as complex numbers. -/
def rj (J : Set ℝ) : Set ℂ := (fun y : ℝ => (y : ℂ)) '' J

/-- The window with its flat side. -/
def dJ (V : Window) (J : Set ℝ) : Set ℂ := points V ∪ rj J

/-- **The window `V` has the real interval `J` as its flat side**: it is the image of the upper half of the unit disc, the diameter goes to `J`. -/
structure Flt (V : Window) (J : Set ℝ) : Prop where
  op : IsOpen J
  conn : J.OrdConnected
  up : points V ⊆ H
  nbd : ∀ y ∈ J, ∀ᶠ w in 𝓝[{z : ℂ | 0 ≤ z.im}] (y : ℂ), w ∈ dJ V J
  chart : ∃ κ : ℂ → ℂ, ContinuousOn κ (hbc 0 1) ∧ InjOn κ (hbc 0 1) ∧ DifferentiableOn ℂ κ (points (hb 0 1)) ∧
    κ '' points (hb 0 1) = points V ∧ κ '' rj (Ioo (-1) 1) = rj J

/-- **The field `f` is the field `F` in the coordinate `Θ`**, which is real and increasing on `J`; `θ` is the argument of its derivative, zero on `J`. -/
structure Crd (k : ℝ) {V : Window} (J : Set ℝ) (f : Fld V) (Θ : ℂ → ℂ) (θ : ℂ → ℝ) (F : HField) : Prop where
  flt : Flt V J
  cont : ContinuousOn Θ (dJ V J)
  inj : InjOn Θ (dJ V J)
  diff : DifferentiableOn ℂ Θ (points V)
  maps : MapsTo Θ (points V) H
  real : ∀ y ∈ J, (Θ y).im = 0
  mono : StrictMonoOn (fun y : ℝ => (Θ y).re) J
  lift : Lift (points V) Θ θ
  zero : ∀ y ∈ J, Tendsto θ (𝓝[points V] (y : ℂ)) (𝓝 0)
  field : f = coordField V Θ θ (chi k) F

/-- The word has the flat height, and no marks, on `S`, away from the root. -/
def Fla (k h : ℝ) (W : Word) (S : Set ℝ) : Prop := ∀ y ∈ S, y ≠ 0 → y ∉ W.marks ∧ W.heights k y = fh k h

/-- **The curve `E` is a line of the field `f` from `y` until the time `s₁`.** -/
def Ln (k h : ℝ) (U : TestFamily) {V : Window} (J : Set ℝ) (f : Fld V) (y : ℝ) (E : Curve) (s₁ : ℝ) : Prop :=
  ∃ (W : Word) (D : Curve) (G : HField) (Θ : ℂ → ℂ) (θ : ℂ → ℝ) (ω : ℝ → ℝ), W.ready ∧ (W, D, G) ∈ U ∧ D = jointGraph ((k, W), G) ∧ Crd k J f Θ θ G ∧
    y ∈ J ∧ Θ y = 0 ∧ Fla k h W ((fun y : ℝ => (Θ y).re) '' J) ∧ E.run 0 = realPt y ∧
    ContinuousOn ω (Icc 0 s₁) ∧ StrictMonoOn ω (Icc 0 s₁) ∧ ω 0 = 0 ∧
    ∀ q ∈ Icc 0 s₁, ω q ∈ Icc (0:ℝ) 1 ∧ ∃ w ∈ dJ V J, E.run q = pt w ∧ D.run (ω q) = pt (Θ w)

/-! ### Part 1: the flat world -/

/-- A line of the flat field from `z` to infinity. `land`: right after a landing on the left of `z` it returns to the real line, on the left. -/
structure FlatL (z : ℝ) (C : Curve) : Prop where
  simple : C.Simple
  upper : C.trace ⊆ closure half
  start : C.run 0 = realPt z
  fin : C.run 1 = pole
  land : ∀ r ∈ Ioo (0:ℝ) 1, ∀ y < z, C.run r = realPt y → (∃ a ∈ Ico 0 r, ∀ q ∈ Ioo a r, C.run q ∈ half) →
    ∀ η > 0, ∃ r' ∈ Ioo r (r+η), ∃ y' < y, C.run r' = realPt y'

/-- **A good sample of the flat word.** `along`: for almost every `y`, after a contact with a line from `y + z` the curve runs along this line. -/
structure FlatOk (k h : ℝ) (U : TestFamily) (C : Curve) (G : HField) : Prop where
  line : ∀ z : ℝ, FlatL z (C.map (translate (z : ℂ)))
  along : ∀ᵐ y : ℝ, ∀ z R : ℝ, 0 < R → ∀ f : Fld (hb z R),
    restrictField (N6_3Nest.semiCap R).inside G = coordField (N6_3Nest.semiCap R).inside (fun y => y + (z : ℂ)) (fun _ => 0) (chi k) f →
    ∀ (V : Window) (J : Set ℝ) (E : Curve) (s₁ : ℝ), points V ⊆ points (hb z R) → s₁ ∈ Icc (0:ℝ) 1 → E.Simple →
      Ln k h U J (restrictField V f) (y + z) E s₁ → Along (C.map (translate (z : ℂ))) E s₁

/-- **Part 1.** Lines of one flat field merge at each contact, for almost every start, and all charts at once. -/
def FlatStep : Prop := ∀ k h, flowing k → h ∈ Ioo (-2 : ℝ) 0 → ∃ U, Full k U ∧ ∀ᵐ u ∂paired k (.adjacent h (-2-h)), FlatOk k h U u.1 u.2

/-! ### Part 2: the probes exist -/

/-- **Part 2.** The field of the collision disk near a fixed point is the field of a sample of the flat word (absolute continuity). -/
def PrbExStep : Prop := ∀ p, Fit p → ∀ w s j T, 1 ≤ j → gap p s j ∈ Ioo 0 (2 * lam p.K) → Full (dual p.K) T → ∀ z ∈ Ioo ((j:ℝ)-1) j,
  ∀ᵐ u ∂one p w, ∃ C G, Probe (dual p.K) (gap p s j / lam (dual p.K) - 2) T z (rad z) (shift (dfl p (u.1.W 0) u.2 s _) (period (dual p.K))) C G

/-! ### Part 3: the chord world -/

/-- **The line from `ξ` joins the chord** at a time `v` in `(a, b)`, in the set `O`, with no visit to the real line at or on the left of `y₀`; it follows the chord forever. -/
def Cl (k h m : ℝ) (U : TestFamily) (c : Curve) (F : HField) (O : Set Sph) (y₀ a b ξ : ℝ) : Prop :=
  ξ < -m ∧ ∃ (W : Word) (D : Curve) (s v : ℝ), W.ready ∧ (W, D, shiftField ξ F) ∈ U ∧ D = jointGraph ((k, W), shiftField ξ F) ∧
    Fla k h W ((fun y => y - ξ) '' Iio (-m)) ∧ D.Simple ∧ D.run 0 = pt 0 ∧ D.trace ⊆ closure half ∧ s ∈ Ioo (0:ℝ) 1 ∧ v ∈ Ioo a b ∧
    (∀ r ∈ Ico 0 s, translate (ξ : ℂ) (D.run r) ∉ c.trace) ∧ (∀ r ∈ Icc 0 s, translate (ξ : ℂ) (D.run r) ∈ O) ∧
    (∀ r ∈ Icc 0 s, ∀ y : ℝ, translate (ξ : ℂ) (D.run r) = realPt y → y₀ < y) ∧
    ∀ τ₁ ∈ Ico v 1, ∃ s₁ ∈ Ico s 1, Lk (fun r => translate (ξ : ℂ) (D.run r)) c.run s v s₁ τ₁

/-- **A good sample of the chord word.** `near`: at a contact `y₀` with the flat part, for each `ξ` right of `y₀` and near it, lines from both sides of `ξ` join one and
the same arc of the chord, before the contact. `one`: a line from the right of `y₀` joins the chord, also when `y₀` is an accumulation. -/
structure ChdOk (k h m : ℝ) (U : TestFamily) (c : Curve) (F : HField) : Prop where
  simple : c.Simple
  upper : c.trace ⊆ closure half
  start : c.run 0 = pt 0
  fin : c.run 1 = pole
  acc : m = 0 → ∀ η > 0, ∃ r ∈ Ioo 0 η, ∃ y < (0:ℝ), c.run r = realPt y
  near : ∀ τ₀ ∈ Ioo (0:ℝ) 1, ∀ y₀ < -m, c.run τ₀ = realPt y₀ → ∀ O ∈ 𝓝 (realPt y₀), ∃ δ > 0, ∀ ξ ∈ Ioo y₀ (y₀+δ), realPt ξ ∉ c.run '' Icc 0 τ₀ →
    ∀ N : Set ℝ, volume N = 0 → ∃ a b, 0 ≤ a ∧ a < b ∧ b ≤ τ₀ ∧ (∀ v ∈ Ioo a b, c.run v ∈ half) ∧
      (∃ ξ' ∈ Ioo y₀ ξ, ξ' ∉ N ∧ Cl k h m U c F O y₀ a b ξ') ∧ ∃ ξ' > ξ, ξ' ∉ N ∧ Cl k h m U c F O y₀ a b ξ'
  one : ∀ τ₀ ∈ Ioo (0:ℝ) 1, ∀ y₀ < -m, c.run τ₀ = realPt y₀ → ∀ O ∈ 𝓝 (realPt y₀), ∀ N : Set ℝ, volume N = 0 →
    ∃ a b, 0 ≤ a ∧ a < b ∧ b ≤ τ₀ ∧ (∀ v ∈ Ioo a b, c.run v ∈ half) ∧ ∃ ξ > y₀, ξ ∉ N ∧ Cl k h m U c F O y₀ a b ξ

/-- **Part 3.** The chord world. -/
def ChdStep : Prop := ∀ k h, flowing k → h ∈ Ioo (-2 : ℝ) (k/2-2) → ∀ U, Full k U → ∃ U', Full k U' ∧
  ∀ m, m = 0 ∨ m = 1 → ∀ c F, (Word.one .left (-m) h, c, F) ∈ U' → ChdOk k h m U c F

/-! ### Parts 4 to 6: the wall seen as a chord -/

/-- **The curve `A` on `(ta, tb]` is the chord of a sample.** -/
structure View (k h m : ℝ) (U' : TestFamily) {V : Window} (J : Set ℝ) (f : Fld V) (A : Curve) (ta tb : ℝ) (c : Curve) (F : HField) (Θ : ℂ → ℂ) (θ : ℂ → ℝ)
    (τ : ℝ → ℝ) : Prop where
  mark : m = 0 ∨ m = 1
  mem : (Word.one .left (-m) h, c, F) ∈ U'
  crd : Crd k J f Θ θ F
  left : ∀ y ∈ J, (Θ y).re < -m
  lo : 0 ≤ ta
  lt : ta < tb
  hi : tb < 1
  cont : ContinuousOn τ (Ioc ta tb)
  mono : StrictMonoOn τ (Ioc ta tb)
  track : ∀ q ∈ Ioc ta tb, τ q ∈ Ioo (0:ℝ) 1 ∧ ∃ w ∈ dJ V J, A.run q = pt w ∧ c.run (τ q) = pt (Θ w)

/-- There is a view in a small window at `x`. -/
def HasView (k h m : ℝ) (U' : TestFamily) {x r : ℝ} (f : Fld (hb x r)) (A : Curve) (ta tb ε : ℝ) (Q : Set ℝ → (ℝ → ℝ) → Prop) : Prop :=
  ∃ (V : Window) (J : Set ℝ) (c : Curve) (F : HField) (Θ : ℂ → ℂ) (θ : ℂ → ℝ) (τ : ℝ → ℝ), points V ⊆ points (hb x r) ∧ points V ⊆ Metric.ball (x:ℂ) ε ∧
    J ⊆ Ioo (x-ε) (x+ε) ∧ Q J τ ∧ View k h m U' J (restrictField V f) A ta tb c F Θ θ τ

/-- **Part 4.** At a contact of a gate pair which has an earlier contact the second line is a chord, before and after the contact (27.4). -/
def LaterStep : Prop := ∀ k, flowing k → ∀ U', Full k U' → ∃ T' : GatePair → Set HField, Typical k T' ∧
  ∀ g G x r (f : Fld (hb x r)) A t φ α u v ρ τ, g.ordered k .right → g.height k / lam k - 2 < k/2 - 2 → G ∈ T' g → Match k g G x r f A t φ α u v ρ τ →
    N53_3Fin.Rd.RdAt f (fun y => y) (fun _ => 0) x (lam k - g.height k) →
    A.Simple → A.trace ⊆ closure half → (∃ q ∈ (g.first k G).gateContacts (g.second k G), q.2 < v) →
    ∀ ε > 0, ∃ ta tb, t ∈ Ioo ta tb ∧ HasView k (g.height k / lam k - 2) 0 U' f A ta tb ε fun J _ => x ∈ J

/-- **Part 5.** At the first contact of a gate pair the second line is a chord until the contact: the field of the pocket of the first line. -/
def FstAStep : Prop := ∀ k, flowing k → ∀ U', Full k U' → ∃ T' : GatePair → Set HField, Typical k T' ∧
  ∀ g G x r (f : Fld (hb x r)) A t φ α u v ρ τ, g.ordered k .right → g.height k / lam k - 2 < k/2 - 2 → G ∈ T' g → Match k g G x r f A t φ α u v ρ τ →
    N53_3Fin.Rd.RdAt f (fun y => y) (fun _ => 0) x (lam k - g.height k) →
    A.Simple → A.trace ⊆ closure half → (∀ q ∈ (g.first k G).gateContacts (g.second k G), v ≤ q.2) →
    ∀ ε > 0, ∃ ta m, (∀ q ∈ Ioo ta t, A.run q ∈ half) ∧ HasView k (g.height k / lam k - 2) m U' f A ta t ε fun J _ => x ∈ J

/-- **Part 6.** After the first contact of a gate pair the second line is a chord from this contact (27.4). -/
def FstBStep : Prop := ∀ k, flowing k → ∀ U', Full k U' → ∃ T' : GatePair → Set HField, Typical k T' ∧
  ∀ g G x r (f : Fld (hb x r)) A t φ α u v ρ τ, g.ordered k .right → g.height k / lam k - 2 < k/2 - 2 → G ∈ T' g → Match k g G x r f A t φ α u v ρ τ →
    N53_3Fin.Rd.RdAt f (fun y => y) (fun _ => 0) x (lam k - g.height k) →
    A.Simple → A.trace ⊆ closure half → (∀ q ∈ (g.first k G).gateContacts (g.second k G), v ≤ q.2) →
    ∀ ε > 0, ∃ tb, HasView k (g.height k / lam k - 2) 0 U' f A t tb ε fun J τ => (∃ r' > 0, J = Ioo (x-r') x) ∧ Tendsto τ (𝓝[>] t) (𝓝 0)

/-! ### Part 7: from the chord to the wall -/

/-- **A line of `f` from `y` joins the wall** at a time in `(a, b)`, near `x`, with no visit to the real line at or on the left of `x`, and follows it until `tb`. -/
def Jl (k h : ℝ) (U : TestFamily) {V : Window} (J : Set ℝ) (f : Fld V) (A : Curve) (x ε tb a b y : ℝ) : Prop :=
  ∃ (E : Curve) (s v s₁ : ℝ), Ln k h U J f y E s₁ ∧ E.Simple ∧ 0 ≤ s ∧ s ≤ s₁ ∧ s₁ ≤ 1 ∧ v ∈ Ioo a b ∧ E.run '' Icc 0 s₁ ⊆ closure half ∧
    E.run '' Icc 0 s ⊆ bl x ε ∧ (∀ r ∈ Ico 0 s, E.run r ∉ A.run '' Icc 0 tb) ∧ Lk E.run A.run s v s₁ tb ∧
    ∀ r ∈ Icc 0 s, ∀ y' : ℝ, E.run r = realPt y' → x < y'

/-- **Part 7** (deterministic). The lines of the chord world become lines of the field `f` which join the wall. -/
def CarryStep : Prop := ∀ (k h m : ℝ) (U U' : TestFamily) (V : Window) (J : Set ℝ) (f : Fld V) (A : Curve) (ta tb : ℝ) (c : Curve) (F : HField) (Θ : ℂ → ℂ)
  (θ : ℂ → ℝ) (τ : ℝ → ℝ), ChdOk k h m U c F → View k h m U' J f A ta tb c F Θ θ τ → A.Simple → A.trace ⊆ closure half →
  ∀ t ∈ Ioc ta tb, ∀ x ∈ J, A.run t = realPt x → ∀ ε > 0,
    (∃ δ > 0, ∀ z ∈ Ioo x (x+δ), realPt z ∉ A.trace → ∀ N : Set ℝ, volume N = 0 → ∃ a b, 0 ≤ a ∧ a < b ∧ b ≤ t ∧ (∀ v ∈ Ioo a b, A.run v ∈ half) ∧
      (∃ y ∈ Ioo x z, y ∉ N ∧ Jl k h U J f A x ε tb a b y) ∧ ∃ y > z, y ∉ N ∧ Jl k h U J f A x ε tb a b y) ∧
    ∀ N : Set ℝ, volume N = 0 → ∃ a b, 0 ≤ a ∧ a < b ∧ b ≤ t ∧ ∃ y > x, y ∉ N ∧ Jl k h U J f A x ε tb a b y

/-! ### Part 8: after the first contact -/

/-- **Part 8** (deterministic, one crossing). Two curves come to the same real point `x`; right after it both return to the real line on the left of `x`. If `C` runs
along `A` until `tb` from each common point after `x`, then it does so from `x`. -/
def TailStep : Prop := ∀ (A C : Curve) (x t tb ρ : ℝ), A.Simple → A.trace ⊆ closure half → C.Simple → C.trace ⊆ closure half → t ∈ Ioo 0 tb → tb < 1 →
  ρ ∈ Ioo (0:ℝ) 1 → A.run t = realPt x → C.run ρ = realPt x →
  (∀ η > 0, ∃ q ∈ Ioo t (t+η), ∃ y < x, A.run q = realPt y) → (∀ η > 0, ∃ r ∈ Ioo ρ (ρ+η), ∃ y < x, C.run r = realPt y) →
  (∀ r ∈ Ioo ρ 1, ∀ q ∈ Ioc t tb, C.run r = A.run q → ∃ r' ∈ Ico r 1, Lk C.run A.run r q r' tb) →
  ∃ r' ∈ Ioo ρ 1, Lk C.run A.run ρ t r' tb

end IGBlueprint.Lib.N72_4Fin.Mg
