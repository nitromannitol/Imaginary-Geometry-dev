import MoT.S05M3D

/-!
# 5.M3: two charts with a common one-sided boundary arc (text §7, `07-charts.tex` lines 99 to 110)

`S05M3.n5_M3a` the transition is analytic across the arc with positive derivative; `S05M3.n5_M3b` both charts read the same length on the arc; `S05M3.n5_M3c` the
criterion with a Jordan domain.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S05M3

open Anc

/-- **5.M3, first part: the transition is analytic** (lines 99 to 110). Two domains `D₁, D₂` with charts `F₁, F₂` agree on one side `W` of a common arc, which
is the interval `I₁` in one chart and `I₂` in the other; `g` are the boundary values of `F₂⁻¹ ∘ F₁`. Then `F₂⁻¹ ∘ F₁` extends analytically across `I₁`
with positive derivative. -/
theorem n5_M3a {D₁ D₂ W : Window} (hW₁ : W ≤ D₁) (hW₂ : W ≤ D₂) {F₁ F₂ : ℂ → ℂ} (hF₁ : ConfOnto F₁ hWin D₁)
    (hF₂ : ConfOnto F₂ hWin D₂) {I₁ I₂ : Set ℝ} (hI₁ : HalfNbhd F₁ W I₁) (hI₂ : HalfNbhd F₂ W I₂) {g : ℝ → ℝ} (hg : BijOn g I₁ I₂)
    (ht : ∀ x ∈ I₁, Tendsto (fun z => Function.invFunOn F₂ (points hWin) (F₁ z)) (𝓝[points hWin] (x : ℂ)) (𝓝 (g x : ℂ))) :
    ∃ T : ℂ → ℂ, ∀ x ∈ I₁, AnalyticAt ℂ T x ∧ T x = g x ∧ (∃ d : ℝ, 0 < d ∧ deriv T x = d) ∧
      ∀ᶠ z in 𝓝[points hWin] (x : ℂ), F₂ (T z) = F₁ z :=
  analytic hW₂ hF₁ hF₂ hI₁ ht

/-- **5.M3, second part: both charts read the same length** (lines 106 to 110). Fields `k₁, k₂` on the two domains agree on `W`; the rule of the length holds
for the second chart. Then the length of the first chart exists as a limit on `I₁`, and `g` carries it to the length of the second. -/
theorem n5_M3b {γ : ℝ} (hγ : γ ∈ Ioo 0 2) {D₁ D₂ W : Window} (hW₁ : W ≤ D₁) (hW₂ : W ≤ D₂) {F₁ F₂ : ℂ → ℂ} (hF₁ : ConfOnto F₁ hWin D₁)
    (hF₂ : ConfOnto F₂ hWin D₂) {I₁ I₂ : Set ℝ} (hI₁ : HalfNbhd F₁ W I₁) (hI₂ : HalfNbhd F₂ W I₂) {g : ℝ → ℝ} (hg : BijOn g I₁ I₂)
    (ht : ∀ x ∈ I₁, Tendsto (fun z => Function.invFunOn F₂ (points hWin) (F₁ z)) (𝓝[points hWin] (x : ℂ)) (𝓝 (g x : ℂ)))
    (k₁ : Fld D₁) (k₂ : Fld D₂) (hk : restrictField W k₁ = restrictField W k₂) (hr : EdgeRule γ hWin I₂ (chg γ hWin F₂ k₂)) :
    QuantumZipper.IsVagueLimitOnR I₁ (lenSeq γ (chg γ hWin F₁ k₁)) (qLenOn γ I₁ (chg γ hWin F₁ k₁)) ∧
      ∀ B ⊆ I₁, MeasurableSet B → qLenOn γ I₁ (chg γ hWin F₁ k₁) B = qLenOn γ I₂ (chg γ hWin F₂ k₂) (g '' B) :=
  length hW₁ hW₂ hF₁ hF₂ hI₁ hg ht k₁ k₂ hk hr

/-- **5.M3, third part: a criterion for the hypotheses** (lines 104 to 106): the common part contains a Jordan domain `Ω` whose boundary arc `J = c(A)` belongs
to neither domain, and `∞` of the charts is not on the arc. Then `J` is an open interval in each chart, on which the chart is continuous and injective. -/
theorem n5_M3c {D₁ D₂ Ω : Window} (hΩ₁ : Ω ≤ D₁) (hΩ₂ : Ω ≤ D₂) {F₁ F₂ : ℂ → ℂ} (hF₁ : ConfOnto F₁ hWin D₁)
    (hF₂ : ConfOnto F₂ hWin D₂) {c : Circle → ℂ} (hc : IsJordan Ω c) {A : Set Circle} (hA : IsOpen A) (hA' : IsConnected A)
    (hJ₁ : Disjoint (c '' A) (points D₁)) (hJ₂ : Disjoint (c '' A) (points D₂))
    (hb₁ : Bornology.IsBounded (points hWin ∩ F₁ ⁻¹' points Ω)) (hb₂ : Bornology.IsBounded (points hWin ∩ F₂ ⁻¹' points Ω)) :
    ∃ (I₁ I₂ : Set ℝ) (p₁ p₂ : ℝ → ℂ) (g : ℝ → ℝ), I₁.OrdConnected ∧ I₂.OrdConnected ∧ HalfNbhd F₁ Ω I₁ ∧ HalfNbhd F₂ Ω I₂ ∧
      (BijOn p₁ I₁ (c '' A) ∧ ContinuousOn p₁ I₁ ∧ ∀ x ∈ I₁, Tendsto F₁ (𝓝[points hWin] (x : ℂ)) (𝓝 (p₁ x))) ∧
      (BijOn p₂ I₂ (c '' A) ∧ ContinuousOn p₂ I₂ ∧ ∀ x ∈ I₂, Tendsto F₂ (𝓝[points hWin] (x : ℂ)) (𝓝 (p₂ x))) ∧
      BijOn g I₁ I₂ ∧ (∀ x ∈ I₁, p₂ (g x) = p₁ x) ∧
      ∀ x ∈ I₁, Tendsto (fun z => Function.invFunOn F₂ (points hWin) (F₁ z)) (𝓝[points hWin] (x : ℂ)) (𝓝 (g x : ℂ)) :=
  jordan hΩ₁ hΩ₂ hF₁ hF₂ hc hA hA' hJ₁ hJ₂ hb₁ hb₂

end MoT.S05M3
