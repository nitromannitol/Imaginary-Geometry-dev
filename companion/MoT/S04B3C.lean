import MoT.S04B3CF
import MoT.S04B3B

/-!
# 4.B3c: reversal of a block of the recurrent Bessel process between inverse local times (text 06-levels 323-329)

Proof. The marks with labels in `(u,u')`, with the labels reflected, `v ↦ u + u' - v`, and the marks reversed, have the same Poisson law (part D; part C
for the excursion measure). Duration and path of the block are one measurable function `read` of the marks (part B), and the reversed block is the same
function of the reflected marks (parts A, E); no time is lost, since the zero set is null.
-/

set_option autoImplicit false
noncomputable section

namespace MoT.S04B3C

open scoped MeasureTheory ProbabilityTheory Set Filter Topology NNReal ENNReal Real Classical in
/-- **4.B3c.** For fixed labels `0 ≤ u ≤ u'` the path on `[T_u, T_{u'}]`, with its duration, and its reversal have the same law; a fixed label is
almost surely not the label of a gap, and `X` vanishes at `T_u`. -/
theorem block_reversal : ∀ {a : ℝ} (ha : a ∈ Set.Ioo 0 (1 / 2)) {Ω : Type} [mΩ : MeasurableSpace Ω] {P : MeasureTheory.Measure Ω} [MeasureTheory.IsProbabilityMeasure P]
    {𝓕 : MeasureTheory.Filtration ℝ≥0 mΩ} {B X : ℝ≥0 → Ω → ℝ} (hB : ProbabilityTheory.IsBrownianReal B P) (h𝓕 : Lev.IsIncrFilt 𝓕 B P) (hX : ∀ t, Measurable[𝓕 t] (X t))
    (hs : ∀ᵐ ω ∂P, InteractingSLE.Bessel.IsBesselPath a 0 (B · ω) (X · ω)) {ℓ : ℝ≥0 → Ω → ℝ≥0}
    (hℓ : Lev.IsLocalTime 𝓕 (fun ω => {t | X t ω = 0}) X (1 / 2 - a) ℓ P),
    (∀ u : ℝ≥0, ∀ᵐ ω ∂P, Lev.invL (Lev.path ℓ ω) u = Lev.invR (Lev.path ℓ ω) u ∧ X (Lev.invR (Lev.path ℓ ω) u) ω = 0) ∧
    ∀ u u' : ℝ≥0, u ≤ u' →
      ProbabilityTheory.IdentDistrib (fun ω => MoT.Sk04.blockRev (X · ω) (Lev.invR (Lev.path ℓ ω) u) (Lev.invR (Lev.path ℓ ω) u'))
        (fun ω => MoT.Sk04.block (X · ω) (Lev.invR (Lev.path ℓ ω) u) (Lev.invR (Lev.path ℓ ω) u')) P P :=
  @block_reversal_from fun h1 h2 h3 h4 => MoT.S04B3B.excursions h1 h2 h3 h4

end MoT.S04B3C
