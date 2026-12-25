import IGBlueprint.Lib.PrintedP5B7Law
import IGBlueprint.Lib.PrintedP5HeightsMean

/-!
# IG IV, Theorem 1.7, part B, the law when one line is whole

`nor_whole`: line 2 whole and line 1 up to the size `q`, from `nor_whole_of_means` and `mean_of_heights`.

**Tests.** In the whole plane the field is known up to the period, so only resonant tests have a character, and then
only its integer multiples. In a proper domain the statement is for every test.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.PrintedP5

open IGBlueprint

/-- **The law with line 2 whole.** `T₁` and `T₂` are any increasing stopping times of the two lines which pass every
size of the line; the conclusion does not mention them. -/
theorem nor_whole {b : Background} {p : Seed} (hb : offCoreFits b p) (hp : p.good) (hk : p.q < 4)
    (h0 : 0 ∈ points b.U) {u₁ u₂ : ℂ} (hu₁ : Complex.exp u₁ ∈ points b.U) (hu₂ : Complex.exp u₂ ∈ points b.U)
    {v₁ v₂ : ℝ} {F₁ F₂ : Fld b.U → OffRay} (hF₁ : OffGraph b p u₁ v₁ F₁) (hF₂ : OffGraph b p u₂ v₂ F₂)
    {W₁ W₂ : ArcRule} {N₁ N₂ : ℝ → Fld b.U → ℤ} (hN : IsHeightPair b p v₁ v₂ F₁ F₂ W₁ W₂ N₁ N₂)
    {T₁ T₂ : ℕ → Fld b.U → ℝ} (hT₁ : ∀ n, LineStop b F₁ (T₁ n)) (hT₂ : ∀ n, LineStop b F₂ (T₂ n))
    (hm₁ : ∀ᵐ f ∂b.law, Monotone fun n => T₁ n f) (hm₂ : ∀ᵐ f ∂b.law, Monotone fun n => T₂ n f)
    (he₁ : ∀ᵐ f ∂b.law, ∀ t : ℝ, 0 ≤ t → ∀ᶠ n in atTop, (F₁ f).size t ≤ T₁ n f)
    (he₂ : ∀ᵐ f ∂b.law, ∀ t : ℝ, 0 ≤ t → ∀ᶠ n in atTop, (F₂ f).size t ≤ T₂ n f)
    {q : ℝ} (hq : 0 < q) (φ : Test b.U) (hφ : b.U = ⊤ → resonant (period p.q) φ) :
    AEStronglyMeasurable[readSigma b.law (wholeRecord b F₁ F₂ N₁ N₂ q)]
        (fun f => greenCov (wholeDomain b F₁ F₂ q f) φ φ) b.law ∧
      NorZ b.law (readSigma b.law (wholeRecord b F₁ F₂ N₁ N₂ q)) univ (fun f => f φ)
        (fun f => greenCov (wholeDomain b F₁ F₂ q f) φ φ) :=
  nor_whole_of_means hb hp hk h0 hu₁ hu₂ hF₁ hF₂ hN hT₁ hT₂ hm₁ hm₂ he₁ he₂
    (fun _ _ _ h1 h2 hM _ _ hq₁ hq₂ => mean_of_heights hb hp hk h0 hu₁ hu₂ hF₁ hF₂ hN h1 h2 hM hq₁ hq₂) hq φ hφ

end IGBlueprint.PrintedP5
