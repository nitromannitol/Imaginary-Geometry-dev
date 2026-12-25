import IGBlueprint.Lib.PrintedP5B7Defs
import IGBlueprint.Lib.PrintedP5B7c
import Mathlib.Probability.ConditionalProbability

/-!
# IG IV, Theorem 1.7, part B: line 2 whole and line 1 at a stopping time, the common forms

All statements are on the space of the field. `T` is a stopping time of the pair (line 2 whole, line 1 up to its
size) which line 1 reaches. The set is all of line 2 and line 1 up to the size `T`.

* `NorStopped`: the law at the time `T`, on the event `q ≤ T`, one mean for each test.
* `SplitStopped`: one mean for all tests, as a split of the field, under the law on the event `q ≤ T`.
* `ReadOn`: what the next step takes. On an event `E`, with the heights `J` on the record, one measurable function
  of the record is the mean, with the outer data, the values on both lines and the law of every test.

In the whole plane the field is known up to the period, so only resonant tests have a character.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.PrintedP5

open IGBlueprint

/-- All of line 2, read from its record, and the stopped line 1 (nothing if it has not moved). -/
def offBoth (D : (ℚ → Option Curve) × Curve) : Set ℂ := offWhole D.1 ∪ offHit D.2

/-- Line 2 whole and line 1 up to the size `T`. -/
def stoppedLines (b : Background) (F₁ F₂ : Fld b.U → OffRay) (T : Fld b.U → ℝ) (f : Fld b.U) :
    (ℚ → Option Curve) × Curve :=
  ((F₂ f).sample, offStopped (F₁ f) (T f))

/-- The heights which are seen, line 1 read at the reference size for `q` and line 2 at the one for `1`. -/
def stoppedHeights (b : Background) (F₁ F₂ : Fld b.U → OffRay) (N₁ N₂ : ℝ → Fld b.U → ℤ) (q : ℝ)
    (f : Fld b.U) : ℤ × ℤ :=
  seenHeights b (N₁ (refSize (F₁ f) q) f) (N₂ (refSize (F₂ f) 1) f)

/-- What is known: the two lines and the integers `J`. -/
def stoppedRecord (b : Background) (F₁ F₂ : Fld b.U → OffRay) (T : Fld b.U → ℝ) (J : Fld b.U → ℤ × ℤ)
    (f : Fld b.U) : ((ℚ → Option Curve) × Curve) × ℤ × ℤ :=
  (stoppedLines b F₁ F₂ T f, J f)

/-- On the event `q ≤ T`, every test given the two lines and the heights is normal with variance the
Green covariance off the two lines. The variance is
measurable for the record only almost everywhere, since the lines are fixed only almost everywhere. -/
def NorStopped (b : Background) (p : Seed) (F₁ F₂ : Fld b.U → OffRay) (T : Fld b.U → ℝ)
    (N₁ N₂ : ℝ → Fld b.U → ℤ) (q : ℝ) : Prop :=
  ∀ φ : Test b.U, (b.U = ⊤ → resonant (period p.q) φ) →
    AEStronglyMeasurable[readSigma b.law (stoppedRecord b F₁ F₂ T (stoppedHeights b F₁ F₂ N₁ N₂ q))]
        (fun f => greenCov (points b.U \ offBoth (stoppedLines b F₁ F₂ T f)) φ φ) b.law ∧
      NorZ b.law (readSigma b.law (stoppedRecord b F₁ F₂ T (stoppedHeights b F₁ F₂ N₁ N₂ q)))
        {f | q ≤ T f} (fun f => f φ)
        (fun f => greenCov (points b.U \ offBoth (stoppedLines b F₁ F₂ T f)) φ φ)

/-- `M` splits the field off the two lines, given the two lines and the heights, under the law on the
event `q ≤ T`. -/
def SplitStopped (b : Background) (F₁ F₂ : Fld b.U → OffRay) (T : Fld b.U → ℝ) (N₁ N₂ : ℝ → Fld b.U → ℤ)
    (q : ℝ) (M : Fld b.U → Fld b.U) : Prop :=
  SplitMean b (ProbabilityTheory.cond b.law {f | q ≤ T f})
    (readSigma b.law (stoppedRecord b F₁ F₂ T (stoppedHeights b F₁ F₂ N₁ N₂ q))) id
    (fun f => win (points b.U \ offBoth (stoppedLines b F₁ F₂ T f))) M

/-- **The common form.** On the event `E`, with the integers `J` on the record: one measurable function `M` of the
record has the outer data and the values on both lines, and every test given the record is normal with mean `M`. -/
def ReadOn (b : Background) (p : Seed) (v₁ v₂ : ℝ) (F₁ F₂ : Fld b.U → OffRay) (T : Fld b.U → ℝ)
    (E : Set (Fld b.U)) (J : Fld b.U → ℤ × ℤ) : Prop :=
  ∃ M : ((ℚ → Option Curve) × Curve) × ℤ × ℤ → Fld b.U, Measurable M ∧
    (∀ᵐ f ∂b.law, f ∈ E →
      let S := offBoth (stoppedLines b F₁ F₂ T f)
      let m := M (stoppedRecord b F₁ F₂ T J f)
      offOuter b.U b.m S m ∧
        offLine p (F₁ f) (Icc 0 (offTime (F₁ f) (T f))) v₁ 0 S m ∧
        offLine p (F₂ f) (Ici 0) v₂ 0 S m) ∧
    ∀ φ : Test b.U, (b.U = ⊤ → resonant (period p.q) φ) → ∀ᵐ f ∂b.law, f ∈ E →
      condExp (readSigma b.law (stoppedRecord b F₁ F₂ T J)) b.law (fun g => cis (g φ)) f =
        charGaussian (M (stoppedRecord b F₁ F₂ T J f) φ)
          (greenCov (points b.U \ offBoth (stoppedLines b F₁ F₂ T f)) φ φ)

/-- `offLine` fixes the constant only up to the period, so the integer on the record does not enter it. -/
theorem offLine_shift {U : Window} {p : Seed} {a : OffRay} {J : Set ℝ} {v c : ℝ} {K : Set ℂ} {M : Fld U}
    (h : offLine p a J v c K M) (m : ℤ) : offLine p a J v (c + m * period p.q) K M := by
  intro s r hs hJ hi
  obtain ⟨E, T, n, h1, h2, h3, h4⟩ := h s r hs hJ hi
  refine ⟨E, T, n - m, h1, h2, h3, ?_⟩
  have e : c + m * period p.q + ((n - m : ℤ) : ℝ) * period p.q - v = c + n * period p.q - v := by
    push_cast
    ring
  rw [e]
  exact h4

end IGBlueprint.PrintedP5
