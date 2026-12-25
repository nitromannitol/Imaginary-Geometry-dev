import MoT.S03F2K
import MoT.S03F2L

/-!
# F2.

The text: "split off the closed subspace of functions supported there with zero trace on the new cuts.
Orthogonality says exactly that the remainder is harmonic there with zero normal derivative on retained
free arcs. The two Gaussian parts are independent before imposing any pin. For regular cuts [...] with a
pin outside, the field given the open exterior is the harmonic extension plus an independent mixed GFF."

Differences from the plan.
* (b) says `h|_B = (Z + Z ∘ conj)/√2 + 𝔥`. The odd part of `Z` is no function of `h`, so such a `Z` need
  not exist on the space of `h`. On the space of `h` we have the mixed field `Y` with the law of
  `(Z + Z ∘ conj)/√2` (`Cell.half`, `IsMixed`); `half_literal` gives `Z` itself on a larger space.
* The pin only has to give no mass to the open cells (their doubles), instead of having its support off
  the closed cells.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S03F2

open MoT.S03F1

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {U : Window} {K : ℂ → ℂ → ℝ}

/-- **F2 (a), (b), (c).** `h` free on `ℂ` or `ℍ` with the pin `σ`; finitely many disjoint cells of `U`
which are not charged by `σ`. Then `h` is the independent sum of local fields in the cells and of a
field which is harmonic in the cells. -/
theorem split (hM : Flat U K) {σ : Measure ℂ} (hσ : IsPin U σ) {h : Ω → Fld U}
    (hh : IsGauss U (pinKer K σ) P h) {ι : Type} [Finite ι] (C : ι → Cell) (hC : ∀ i, (C i).Fits U)
    (hd : Pairwise fun i j => Disjoint (points (C i).dom) (points (C j).dom))
    (h0 : ∀ i, σ (points (C i).full) = 0) :
    ∃ (Z : ∀ i, Ω → Fld (C i).dom) (R : Ω → Fld U), Splits P h C Z R :=
  split_aux hM hσ hh C hC hd h0

/-- **F2, last sentence.** With any other pin, or an arbitrary (also random) additive constant, the same
holds after subtraction of a random constant `c`. -/
theorem split_free (hM : Flat U K) {h : Ω → Fld U} (hh : IsFree U K P h) {ι : Type} [Finite ι]
    (C : ι → Cell) (hC : ∀ i, (C i).Fits U)
    (hd : Pairwise fun i j => Disjoint (points (C i).dom) (points (C j).dom)) :
    ∃ (c : Ω → ℝ) (Z : ∀ i, Ω → Fld (C i).dom) (R : Ω → Fld U), AEMeasurable c P ∧
      Splits P (fun ω => shift (h ω) (-c ω)) C Z R :=
  split_free_aux hM hh C hC hd

/-- **F2 (b), literally**, on a larger probability space `Ω'` over `Ω` (projection `q`): a zero boundary
field `Z'` on the disk whose normalized even part is the mixed field `Y`, still independent of all that
was independent of `Y`. -/
theorem half_literal {x r : ℝ} [IsProbabilityMeasure P] {Y : Ω → Fld (Cell.half x r).dom}
    (hY : IsMixed x r P Y) :
    ∃ (Ω' : Type) (_ : MeasurableSpace Ω') (P' : Measure Ω') (q : Ω' → Ω)
      (Z' : Ω' → Fld (ballWin (x : ℂ) r)), MeasurePreserving q P' P ∧
      LQGMetric.IsZeroBoundaryGFF (ballWin (x : ℂ) r) Z' P' ∧
      (∀ᵐ ω ∂P', Y (q ω) = evenFld (Cell.half x r).dom (Z' ω)) ∧
      ∀ {β : Type} [MeasurableSpace β] (R : Ω → β), Measurable R → IndepFun Y R P →
        IndepFun Z' (R ∘ q) P' :=
  half_literal_aux hY

end MoT.S03F2
