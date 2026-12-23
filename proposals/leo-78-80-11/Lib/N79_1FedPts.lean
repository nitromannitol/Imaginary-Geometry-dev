import IGBlueprint.Lib.GaLines79
import IGBlueprint.Lib.N79_1CovPts

/-!
# `follows_edge` of node 79.1: the parts

The reference line of `ref_line` near its contacts with the inner edge. `EdgeAt r`: the clause of `follows_edge` at one time, with the radius
of the half disc below `r`. Three parts:

* `ZeroStep`: the start;
* `FreshStep`: the contacts at which the path is, in the annulus, at a point which it has not visited before (`Fresh`);
* `RepeatStep`: the other contacts. After one turn around the annulus the path can touch the edge at a point which its earlier turn touched too:
  the heights there differ by a whole turn. For `(n+1) r / λ < q/2` this has positive probability.

`edge_small_of`, `edge_of`: the parts give `follows_edge`, first with half discs as small as one likes.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N79_1Fed

open IGBlueprint IGBlueprint.QLines

/-- The edge clause for the line of angle 0 at the time `t`, with the radius of the half disc below `r`. -/
def EdgeAt (p : PairParameters) (I : AnnularCut) (h : Fld I.window) (A : Curve) (t r : ℝ) : Prop :=
  ∃ (c ε : ℚ) (y a b : ℝ), 0 < ε ∧ 2*(ε : ℝ) < min π I.modulus ∧ (ε : ℝ) < r ∧ |y-c| < ε ∧
    ((t = 0 ∧ a = 0 ∧ y = I.driver) ∨ (0 < a ∧ a < t ∧ ∃ x : ℚ, y = x)) ∧
    ((I.edgeSteps p c ε).word p.q (-y) (AnnularCut.pathAngle p false)).ready ∧ t < b ∧ b < 1 ∧
    (A.part a b).subarc (I.edgeLine p false c ε y h)

/-- The path has not been at a point over the same point of the annulus. -/
def Fresh (A : Curve) (t : ℝ) : Prop :=
  ∀ t' ∈ Ico (0:ℝ) t, ∀ k : ℤ, A.run t' ≠ pt (value (A.run t) + (k * (2 * π) : ℝ) * Complex.I)

/-- The situation of `follows_edge`, with a property of the path, the field and the time in the edge clause. -/
def InRef (T : (I : AnnularCut) → Curve → ℝ → Prop) : Prop :=
  ∀ (p : PairParameters) (I : AnnularCut), p.good → I.marked → I.separated → TipRead I → ∀ x ∈ Ioo 0 I.modulus,
    ∀ L : CircleWord → Measure DiskPair, IGBlueprint.Lib.N21_1Parts.DiskKernelsBody p.q 0 (refC p) L → ∀ r : ℝ, 0 < r →
      ∀ᵐ y ∂L (refWord p I), ∀ A : Curve, RefLine I x y.1 A → ∀ h : Fld I.window,
        restrictField (collar I (mid I x)) h = toCollar p I (mid I x) y.2 → ∀ t ∈ Ico (0 : ℝ) 1, A.run t ∈ I.base → T I A t →
          EdgeAt p I h A t r

/-- **Part: the start.** -/
def ZeroStep : Prop := InRef fun _ _ t => t = 0

/-- **Part: fresh contacts.** -/
def FreshStep : Prop := InRef fun _ A t => 0 < t ∧ Fresh A t

/-- **Part: repeated contacts.** -/
def RepeatStep : Prop := InRef fun _ A t => 0 < t ∧ ¬ Fresh A t

/-- **The edge clause with small half discs**, from the parts. -/
theorem edge_small_of (h0 : ZeroStep) (h1 : FreshStep) (h2 : RepeatStep) (p : PairParameters) (I : AnnularCut) (hp : p.good) (hI : I.marked)
    (hs : I.separated) (ht : TipRead I) (x : ℝ) (hx : x ∈ Ioo 0 I.modulus)
    (L : CircleWord → Measure DiskPair) (hL : IGBlueprint.Lib.N21_1Parts.DiskKernelsBody p.q 0 (refC p) L) (r : ℝ) (hr : 0 < r) :
    ∀ᵐ y ∂L (refWord p I), ∀ A : Curve, RefLine I x y.1 A → ∀ h : Fld I.window,
      restrictField (collar I (mid I x)) h = toCollar p I (mid I x) y.2 → ∀ t ∈ Ico (0 : ℝ) 1, A.run t ∈ I.base →
      ∃ (c ε : ℚ) (y a b : ℝ), 0 < ε ∧ 2*(ε : ℝ) < min π I.modulus ∧ (ε : ℝ) < r ∧ |y-c| < ε ∧
        ((t = 0 ∧ a = 0 ∧ y = I.driver) ∨ (0 < a ∧ a < t ∧ ∃ x : ℚ, y = x)) ∧
        ((I.edgeSteps p c ε).word p.q (-y) (AnnularCut.pathAngle p false)).ready ∧ t < b ∧ b < 1 ∧
        (A.part a b).subarc (I.edgeLine p false c ε y h) := by
  filter_upwards [h0 p I hp hI hs ht x hx L hL r hr, h1 p I hp hI hs ht x hx L hL r hr, h2 p I hp hI hs ht x hx L hL r hr]
    with y a0 a1 a2 A hA h hh t htt hb
  rcases htt.1.eq_or_lt with e | h3
  · exact a0 A hA h hh t htt hb e.symm
  · by_cases hf : Fresh A t
    · exact a1 A hA h hh t htt hb ⟨h3, hf⟩
    · exact a2 A hA h hh t htt hb ⟨h3, hf⟩

/-- **`follows_edge`, word by word**, from the parts. -/
theorem edge_of (h0 : ZeroStep) (h1 : FreshStep) (h2 : RepeatStep) (p : PairParameters) (I : AnnularCut) (hp : p.good) (hI : I.marked)
    (hs : I.separated) (ht : TipRead I) (x : ℝ) (hx : x ∈ Ioo 0 I.modulus)
    (L : CircleWord → Measure DiskPair) (hL : IGBlueprint.Lib.N21_1Parts.DiskKernelsBody p.q 0 (refC p) L) :
    ∀ᵐ y ∂L (refWord p I), ∀ A : Curve, RefLine I x y.1 A → ∀ h : Fld I.window,
      restrictField (collar I (mid I x)) h = toCollar p I (mid I x) y.2 → ∀ t ∈ Ico (0 : ℝ) 1, A.run t ∈ I.base →
      ∃ (c ε : ℚ) (y a b : ℝ), 0 < ε ∧ 2*(ε : ℝ) < min π I.modulus ∧ |y-c| < ε ∧
        ((t = 0 ∧ a = 0 ∧ y = I.driver) ∨ (0 < a ∧ a < t ∧ ∃ x : ℚ, y = x)) ∧
        ((I.edgeSteps p c ε).word p.q (-y) (AnnularCut.pathAngle p false)).ready ∧ t < b ∧ b < 1 ∧
        (A.part a b).subarc (I.edgeLine p false c ε y h) := by
  filter_upwards [edge_small_of h0 h1 h2 p I hp hI hs ht x hx L hL 1 one_pos] with y hy A hA h hh t htt hb
  obtain ⟨c, ε, y', a, b, a1, a2, -, a4⟩ := hy A hA h hh t htt hb
  exact ⟨c, ε, y', a, b, a1, a2, a4⟩

end IGBlueprint.Lib.N79_1Fed
