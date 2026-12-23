import IGBlueprint.Lib.N14_1FinTrcRomDefs

/-!
# The comparison of two inward chords, its parts

The inward chord `c` is stopped at its first visit of the line `v` of the box of its test: `y = c.through v` is the record, read from the far end, the rest is
`c.after y`. The test is a condition on `y` (`RecE`) and one on the rest (`RestE`).

* `UppC`: the laws of the good records for two regions with the same record are comparable, from above (gate lemma, bridge, corridor).
* `LowC`: given a good record, the rest is good with a chance bounded below (room at the tip, then no return).
* `NoRet`: a chord which is stopped at the level `-b` with a clear way to the wall does not come back to the level `-b + g`, up to the probability `1 / 2`.
* `RomVS`: the room beyond `v` with the angle of the tip at the exit.
* `cmpIn_of_parts`: the assembly.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N14_1FinTrcFwd
open IGBlueprint IGBlueprint.Lib.N14_1FinTst IGBlueprint.Lib.N14_1FinTrc IGBlueprint.Lib.N14_1FinTrcRom

attribute [-instance] curveTopology

/-- **The record passes the test.** The path `y` comes from the far end and stops at `v`. -/
structure RecE (Q : Tst) (y : Curve) : Prop where
  fin : y.finish ∈ Q.E.v
  mid : (Q.E.toW y.rev).trace ⊆ Q.E.F '' {z ∈ EndBox.frame | |z.im| ≤ 1 / 2 ∧ z.re ∈ Icc 0 2}
  inn : Q.E.center (Q.E.fromW y.rev)
  off : Disjoint (Q.E.fromW y.rev).trace Q.E.v
  tameV : Tame Q.E (1 / 4) (3 / 8) (Q.E.toW y.rev)
  tameW : Tame Q.E (7 / 4) (15 / 8) (Q.E.toW y.rev)
  rcd : (Q.E.fromW y.rev).trace ⊆ Q.R

/-- The paths whose record is good and in `A`. -/
def ev (Q : Tst) (A : Set Curve) : Set Curve := {c | RecE Q (c.through Q.E.v) ∧ (c.through Q.E.v).rev ∈ A}

/-- **The rest passes the test.** -/
def RestE (Q : Tst) (u : Curve) : Prop := ∀ p ∈ u.trace, p ∈ Q.U ∧ p ∉ Q.E.F '' {z ∈ EndBox.frame | 1 / 2 ≤ z.re}

/-- The test is the test of the record and of the rest. -/
def EvE (Q : Tst) : Prop := (∀ A c, Q.good c.rev → Q.E.fromV c.rev ∈ A → c ∈ ev Q A) ∧
  ∀ A c, c ∈ ev Q A → RestE Q (c.after (c.through Q.E.v)) → Q.good c.rev ∧ Q.E.fromV c.rev ∈ A

/-- **The comparison of the records.** -/
def UppC (s : Side) (k : ℝ) (L : ℕ) (B r a : ℝ) (P Q : Tst) (M : ℝ≥0∞) : Prop := ∀ X Z d d',
  TwoS (InS s) s P a L B X Z d d' → d.w.total s.opp = r → d'.w.total s.opp = r → ∀ A, MeasurableSet A →
    d.law k (ev Q A) ≤ M * d'.law k (ev Q A)

/-- **The rest is good with a chance bounded below.** -/
def LowC (s : Side) (k : ℝ) (L : ℕ) (B r a : ℝ) (P Q : Tst) (V : Curve → Prop) (M : ℝ≥0∞) : Prop := ∀ X d,
  Cur s X → P.good X → InS s X d → d.bounded L B → Far (5 * a) d → d.w.total s.opp = r → V X → ∀ A, MeasurableSet A →
    d.law k (ev Q A) ≤ M * d.law k {c | c ∈ ev Q A ∧ RestE Q (c.after (c.through Q.E.v))}

/-- **The assembly.** -/
theorem cmpIn_of_parts {s : Side} {k : ℝ} {L : ℕ} {B r a : ℝ} {P Q : Tst} {V : Curve → Prop} {M₁ M₂ : ℝ≥0∞} (hE : EvE Q)
    (h1 : UppC s k L B r a P Q M₁) (h2 : LowC s k L B r a P Q V M₂) : CmpIn s k L B r a P Q V (M₁ * M₂) := by
  intro X Z d d' h hr hr' hV A hA
  refine (measure_mono fun c hc => hE.1 A c hc.1 hc.2).trans ((h1 X Z d d' h hr hr' A hA).trans ?_)
  rw [mul_assoc]
  gcongr
  refine (h2 Z d' h.cur' h.pic' h.ch' h.bdd' h.far' hr' hV A hA).trans ?_
  exact mul_le_mul' le_rfl (measure_mono fun c hc => hE.2 A c hc.1 hc.2)

/-- The zone of angles between the angle `φ` and the ray of the side `s`. -/
def Zone (s : Side) (φ : ℝ) : Set ℂ := match s with
  | .right => {ζ | 0 ≤ ζ.im ∧ ζ.im ≤ φ}
  | .left => {ζ | φ ≤ ζ.im ∧ ζ.im ≤ Real.pi}

/-- **No return.** The chord `d` is stopped at its first visit of the level `-b`, at an angle between `φ` and the ray. Below this place the way to the ray
is clear. All marks are above the level `-b + g`. -/
def NoRet (k : ℝ) : Prop := ∀ (L : ℕ) (B r : ℝ), 0 < B → -2 < r → ∃ g₀ : ℝ, 1 ≤ g₀ ∧ ∀ g, g₀ ≤ g → ∀ (s : Side) (X : Curve) (d : ChordData) (b φ : ℝ),
  Cur s X → InS s X d → d.bounded L B → Far (-b + g) d → d.w.total s.opp = r →
  (∀ ζ ∈ Zone s φ, -b - 1 ≤ ζ.re → ζ.re ≤ -b → logPoint ζ ∉ X.trace) →
  ∀ (a : Stage) (t : ℝ≥0), 0 < t → N11_3Fin.Usable d.w a → ∀ ζ₀ ∈ Zone s φ, 0 < ζ₀.im → ζ₀.im < Real.pi → ζ₀.re = -b →
    ((a.segment t).map d.f).finish = logPoint ζ₀ → (∀ u ∈ Ico (0 : ℝ) 1, high (-b) (((a.segment t).map d.f).run u)) →
      (d.after a t).law k {c | ∃ p ∈ c.trace, high (-b + g) p} ≤ 1 / 2

/-- **The room beyond `v`** with the exit level `-b` and the angles `S` before the exit. -/
def RomVS (s : Side) (P Q : Tst) (V : Curve → Prop) (a b : ℝ) (S : Region) : Prop := ∃ (T : Tube) (δ : ℝ), 0 < δ ∧ T.valid ∧ T.n = 3 ∧
  (∀ c, T.follows c → ∃ t ∈ Icc (0 : ℝ) 1, low (-b) (c.run t) ∧
    ∀ u ∈ Icc 0 t, c.run u ∈ Q.U ∧ c.run u ∈ S ∧ c.run u ∉ Q.E.F '' {z ∈ EndBox.frame | 1 / 2 ≤ z.re}) ∧
  ∀ X d y, Cur s X → P.good X → V X → InS s X d → d.good → Far (5 * a) d → RecV Q y →
    beyondU T d (one s.opp (d.w.total s.opp)) δ y

/-- The angles near the ray, and near the model. -/
def nearRay (θ : ℝ) : Region := logPoint '' {ζ | 0 < ζ.im ∧ ζ.im < 5 * θ / 4}
def nearMod (θ : ℝ) : Region := logPoint '' {ζ | 3 * θ / 2 < ζ.im ∧ ζ.im < Real.pi}

/-- `RoomVR`, `RoomVL` with the angles. -/
def RoomVRS : Prop := UniR fun a θ Γ G σ => RomVS .right (lftT a σ Γ G) (rayT a θ) (RoomP a θ) a (9 * a / 4) (nearRay θ)
def RoomVLS : Prop := UniR fun a θ Γ G σ => RomVS .left (rayT a θ) (lftT a σ Γ G) (fun _ => True) a (11 * a / 8) (nearMod θ)

/-- **The parts of `EndR k`, `EndB k`.** -/
def UppR (k : ℝ) : Prop := ∀ (L : ℕ) (B r : ℝ), 0 < B → -2 < r → UniP fun a θ Γ G σ M => UppC .right k L B r a (lftT a σ Γ G) (rayT a θ) M
def UppB (k : ℝ) : Prop := ∀ (L : ℕ) (B r : ℝ), 0 < B → -2 < r → UniP fun a θ Γ G σ M => UppC .left k L B r a (rayT a θ) (lftT a σ Γ G) M
def LowR (k : ℝ) : Prop := ∀ (L : ℕ) (B r : ℝ), 0 < B → -2 < r → UniP fun a θ Γ G σ M =>
  LowC .right k L B r a (lftT a σ Γ G) (rayT a θ) (RoomP a θ) M
def LowL (k : ℝ) : Prop := ∀ (L : ℕ) (B r : ℝ), 0 < B → -2 < r → UniP fun a θ Γ G σ M =>
  LowC .left k L B r a (rayT a θ) (lftT a σ Γ G) (fun _ => True) M

theorem uni_mul {F G H : (a θ : ℝ) → Curve → EndBox → (σ : ℝ) → ℝ≥0∞ → Prop} (h1 : UniP F) (h2 : UniP G)
    (h : ∀ a θ e γ E σ M M', 0 < θ → θ < Real.pi / 8 → Fits a θ E (turn e γ) → F a θ (turn e γ) E σ M → G a θ (turn e γ) E σ M' →
      H a θ (turn e γ) E σ (M * M')) : UniP H := by
  obtain ⟨a₁, b1, h1⟩ := h1
  obtain ⟨a₂, b2, h2⟩ := h2
  refine ⟨max a₁ a₂, b1.trans (le_max_left _ _), fun a ha θ h0 hθ e γ hγ E hE => ?_⟩
  obtain ⟨σ₁, c1, h1⟩ := h1 a ((le_max_left _ _).trans ha) θ h0 hθ e γ hγ E hE
  obtain ⟨σ₂, c2, h2⟩ := h2 a ((le_max_right _ _).trans ha) θ h0 hθ e γ hγ E hE
  refine ⟨min σ₁ σ₂, lt_min c1 c2, fun σ s0 s1 => ?_⟩
  obtain ⟨M, m1, h1⟩ := h1 σ s0 (s1.trans (min_le_left _ _))
  obtain ⟨M', m2, h2⟩ := h2 σ s0 (s1.trans (min_le_right _ _))
  exact ⟨M * M', ENNReal.mul_ne_top m1 m2, h a θ e γ E σ M M' h0 hθ hE h1 h2⟩

/-- **`EndR k` from its parts.** -/
theorem endR_of (hE : ∀ Q : Tst, Q.E.valid → EvE Q) (hv : ∀ θ, 0 < θ → θ < Real.pi / 8 → (rayBox θ).valid) {k : ℝ} (h1 : UppR k)
    (h2 : LowR k) : EndR k := fun L B r hB hr =>
  uni_mul (h1 L B r hB hr) (h2 L B r hB hr) fun _ θ _ _ _ _ _ _ h0 h1 _ a b => cmpIn_of_parts (hE _ (hv θ h0 h1)) a b

/-- **`EndB k` from its parts.** -/
theorem endB_of (hE : ∀ Q : Tst, Q.E.valid → EvE Q) {k : ℝ} (h1 : UppB k) (h2 : LowL k) : EndB k := fun L B r hB hr =>
  uni_mul (h1 L B r hB hr) (h2 L B r hB hr) fun _ _ _ _ _ _ _ _ _ _ hf a b => cmpIn_of_parts (hE _ hf.valid) a b

end IGBlueprint.Lib.N14_1FinTrcFwd
