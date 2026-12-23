import IGBlueprint.Lib.N14_1FinTrcBweDefs
import IGBlueprint.Lib.N11_3FinMkv
import IGBlueprint.Lib.N14_1FinTrcTrfFlk

/-!
# Node 11.4 for models without returns: the transfer to a word with one mark, its parts

The outward chord `c` is cut at its first visit of the line `w` of the box of its test: `ℓ = toW c` is the lower part, `fromW c` the
upper part. The test is a condition on `ℓ` (`LowG`) and one on the upper part (`UppG`); the record is a function of the crossing
`crs ℓ` and of the upper part.

* `LowP`: two words with the same force up to the level `5 a`, in the same region: the laws of the good lower parts are comparable.
* `UppP`: two curves `X`, `Z` with the same record, two good lower parts with the same crossing: the laws of the good upper parts
  are comparable. The upper part is the chord of the data `d.after a t`.
* `PosW`: if the good upper part has a positive chance for the given word, then also for the word with one mark. No uniformity.

`N14_1FinTrcTrf.lean`: these parts give `CmpTrf`, for both sides, so `TrfB k` and `TrfR k`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal

namespace IGBlueprint.Lib.N14_1FinTrc
open IGBlueprint IGBlueprint.Lib.N14_1FinTst

attribute [-instance] curveTopology

/-- The crossing of a path which ends at the line `w`. -/
def crs (E : EndBox) (ℓ : Curve) : Curve := (ℓ.rev.through E.v).rev

/-- The exterior part of a path which ends at the line `w`. -/
def pre (E : EndBox) (ℓ : Curve) : Curve := (ℓ.rev.after (crs E ℓ).rev).rev

/-- The lower part passes the test. -/
structure LowG (Q : Tst) (ℓ : Curve) : Prop where
  stop : ℓ.finish ∈ Q.E.w
  ext : Q.E.exterior (pre Q.E ℓ)
  out : (pre Q.E ℓ).trace ⊆ Q.U
  mid : (crs Q.E ℓ).trace ⊆ Q.E.F '' {z ∈ EndBox.frame | |z.im| ≤ 1 / 2 ∧ z.re ∈ Icc 0 2}
  tameV : Tame Q.E (1 / 4) (3 / 8) (crs Q.E ℓ)
  tameW : Tame Q.E (7 / 4) (15 / 8) (crs Q.E ℓ)

/-- The upper part passes the test. -/
structure UppG (Q : Tst) (u : Curve) : Prop where
  inn : Q.E.center u
  off : Disjoint u.trace Q.E.v
  rcd : u.trace ⊆ Q.R

/-- The path `ℓ` is the image of the part of the stage `a` up to the time `t`, it meets `w` first at its end, and `d.after a t` are the data
of the chord after `ℓ`. -/
structure Aft (d : ChordData) (E : EndBox) (a : Stage) (t : ℝ≥0) (ℓ : Curve) : Prop where
  use : N11_3Fin.Usable d.w a
  rat : Rat d.w a
  pos : 0 < t
  eq : (a.segment t).map d.f = ℓ
  slit : SlitMap a t
  good : (d.after a t).good
  legal : (d.after a t).w.legal
  hit : ℓ.finish ∈ E.w
  first : ℓ.through E.w = ℓ

/-- One curve `X` in the test `P` with the data of an outward chord. -/
structure OneS (s : Side) (P : Tst) (a : ℝ) (L : ℕ) (B : ℝ) (X : Curve) (d : ChordData) : Prop where
  cur : Cur s X
  pic : P.good X
  ch : OutS s X d
  bdd : d.bounded L B
  far : Far (5 * a) d

/-- **The lower parts for two words.** -/
def LowP (s : Side) (k : ℝ) (L : ℕ) (B a : ℝ) (P Q : Tst) (M : ℝ≥0∞) : Prop := ∀ X d b, OneS s P a L B X d → OneS s P a L B X b →
  d.f = b.f → d.w.cum s 0 = b.w.cum s 0 → ∀ A, MeasurableSet A →
    d.law k {c | LowG Q (Q.E.toW c) ∧ Q.E.toW c ∈ A} ≤ M * b.law k {c | LowG Q (Q.E.toW c) ∧ Q.E.toW c ∈ A}

/-- **The upper parts for two regions.** -/
def UppP (s : Side) (k : ℝ) (L : ℕ) (B a : ℝ) (P Q : Tst) (M : ℝ≥0∞) : Prop := ∀ X Z d d', TwoS (OutS s) s P a L B X Z d d' →
  ∀ c t c' t' ℓ ℓ', Aft d Q.E c t ℓ → Aft d' Q.E c' t' ℓ' → LowG Q ℓ → LowG Q ℓ' → crs Q.E ℓ = crs Q.E ℓ' →
    ∀ A, MeasurableSet A → (∀ u ∈ A, UppG Q u) → (d.after c t).law k A ≤ M * (d'.after c' t').law k A

/-- **A positive chance above the line `w`.** If the good upper part has a positive probability for the word `d`, then it has one for a word `b` with
the same force at the origin and no other marks, in the same region, for each good lower part with the same crossing. There is no uniform bound: a
right curve which bounds the region is free above the level `3 a / 2` and can leave the left curve a passage as narrow as one likes. -/
def PosW (s : Side) (k : ℝ) (L : ℕ) (B a : ℝ) (P Q : Tst) : Prop := ∀ X d b, OneS s P a L B X d → OneS s P a L B X b →
  d.f = b.f → d.w.cum s 0 = b.w.cum s 0 → (∀ m ∈ b.w.atSide s, m.1 = 0) → ∀ c t c' t' ℓ ℓ', Aft d Q.E c t ℓ → Aft b Q.E c' t' ℓ' →
    LowG Q ℓ → LowG Q ℓ' → crs Q.E ℓ = crs Q.E ℓ' → (d.after c t).law k {u | UppG Q u} ≠ 0 → (b.after c' t').law k {u | UppG Q u} ≠ 0

/-- The test of the curves which bound the region. -/
def inT (s : Side) (a θ : ℝ) (Γ : Curve) (G : EndBox) (σ : ℝ) : Tst := match s with
  | .left => rayT a θ
  | .right => lftT a σ Γ G

/-- The test of the chord. -/
def outT (s : Side) (a θ : ℝ) (Γ : Curve) (G : EndBox) (σ : ℝ) : Tst := match s with
  | .left => lftT a σ Γ G
  | .right => rayT a θ

def LowS (s : Side) (k : ℝ) : Prop := ∀ (L : ℕ) (B : ℝ), 0 < B →
  UniP fun a θ Γ G σ M => LowP s k L B a (inT s a θ Γ G σ) (outT s a θ Γ G σ) M

def UppS (s : Side) (k : ℝ) : Prop := ∀ (L : ℕ) (B : ℝ), 0 < B →
  UniP fun a θ Γ G σ M => UppP s k L B a (inT s a θ Γ G σ) (outT s a θ Γ G σ) M

def PosS (s : Side) (k : ℝ) : Prop := ∀ (L : ℕ) (B : ℝ), 0 < B →
  UniP fun a θ Γ G σ _ => PosW s k L B a (inT s a θ Γ G σ) (outT s a θ Γ G σ)

end IGBlueprint.Lib.N14_1FinTrc
