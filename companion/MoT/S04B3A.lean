import MoT.S04B3AH
import MoT.Pf.S02_B6
import MoT.S04B3AE
import MoT.S07CP

/-!
# 4.B3a: the zero set of the Bessel process is regenerative, with a local time of index `1/2 - a`

Text: 06-levels 301-329. `X` is the reflected Bessel process of dimension `1 + 2a`, `0 < a < 1/2`, started from zero, driven by the Brownian
motion `B` with independent increments relative to `𝓕`.

* the zero set satisfies the hypotheses of Lemma 2.1: `S04B3A.isRegen` (strong Markov property of `B`, pathwise uniqueness, scaling);
* Lemma 2.1 gives an index `β` and a local time;
* `β = 1/2 - a`: `S04B3A.index`, without the law of the zeros: with `D` the first zero after `1/2`, both exponents solve
  `1 = 2^{-γ} + E((1-D)^γ; D ≤ 1)`, one from the harmonic function `X^{1-2a}`, one from the mean of the local time.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal

namespace MoT.S04B3A

/-- **4.B3a.** -/
theorem n4_B3a {a : ℝ} (ha : a ∈ Ioo 0 (1 / 2)) {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {𝓕 : Filtration ℝ≥0 mΩ} {B X : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B P) (h𝓕 : Lev.IsIncrFilt 𝓕 B P) (hX : ∀ t, Measurable[𝓕 t] (X t))
    (hs : ∀ᵐ ω ∂P, InteractingSLE.Bessel.IsBesselPath a 0 (B · ω) (X · ω)) :
    Lev.IsRegen 𝓕 (fun ω => {t | X t ω = 0}) X P ∧
    ∃ ℓ : ℝ≥0 → Ω → ℝ≥0, Lev.IsLocalTime 𝓕 (fun ω => {t | X t ω = 0}) X (1 / 2 - a) ℓ P := by
  obtain ⟨B₁, h1, h2, h3, h4⟩ := S07C.good_bm hB h𝓕
  have h : Bes 𝓕 a B₁ X P := by
    refine ⟨ha, h3, h1, h2, hX, ?_, h𝓕.null⟩
    filter_upwards [hs, h4] with ω a1 a2
    have e : (B₁ · ω) = (B · ω) := funext a2
    rw [e]; exact a1
  have hr := isRegen h
  obtain ⟨β, b0, b1, ℓ, hℓ⟩ := MoT.Pf.S02_B6.lemma_2_1 hr
  obtain rfl := index h b0 b1 hℓ
  exact ⟨hr, ℓ, hℓ⟩

end MoT.S04B3A
