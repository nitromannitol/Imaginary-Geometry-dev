import MoT.S05M7
import MoT.S05M3
import MoT.S05M4B
import MoT.S05M5

/-!
# The join of Section 5: the numbered statements `Anc_5_text` (and `anc_16_text_extension`) from the pieces.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.Sk06

/-- From the libraries. -/
theorem spaces : (∀ U : Window, StandardBorelSpace (Fld U)) ∧ StandardBorelSpace Curve :=
  ⟨fun U => LQGMetric.standardBorelSpace_distOn U, Lib.N56_3Fin.borel_curve⟩

theorem arc : ∀ {γ : ℝ} (hγ : γ ∈ Ioo 0 2) {D₁ D₂ W : Window} (hW₁ : W ≤ D₁) (hW₂ : W ≤ D₂) {F₁ F₂ : ℂ → ℂ} (hF₁ : ConfOnto F₁ hWin D₁)
    (hF₂ : ConfOnto F₂ hWin D₂) {I₁ I₂ : Set ℝ} (hI₁ : MoT.Anc.HalfNbhd F₁ W I₁) (hI₂ : MoT.Anc.HalfNbhd F₂ W I₂) {g : ℝ → ℝ} (hg : BijOn g I₁ I₂)
    (ht : ∀ x ∈ I₁, Tendsto (fun z => Function.invFunOn F₂ (points hWin) (F₁ z)) (𝓝[points hWin] (x : ℂ)) (𝓝 (g x : ℂ))),
    (∃ T : ℂ → ℂ, ∀ x ∈ I₁, AnalyticAt ℂ T x ∧ T x = g x ∧ (∃ d : ℝ, 0 < d ∧ deriv T x = d) ∧
      ∀ᶠ z in 𝓝[points hWin] (x : ℂ), F₂ (T z) = F₁ z) ∧
    ∀ (k₁ : Fld D₁) (k₂ : Fld D₂), restrictField W k₁ = restrictField W k₂ → MoT.Anc.EdgeRule γ hWin I₂ (chg γ hWin F₂ k₂) →
      QuantumZipper.IsVagueLimitOnR I₁ (lenSeq γ (chg γ hWin F₁ k₁)) (qLenOn γ I₁ (chg γ hWin F₁ k₁)) ∧
      ∀ B ⊆ I₁, MeasurableSet B → qLenOn γ I₁ (chg γ hWin F₁ k₁) B = qLenOn γ I₂ (chg γ hWin F₂ k₂) (g '' B) := by
  intro γ hγ D₁ D₂ W hW₁ hW₂ F₁ F₂ hF₁ hF₂ I₁ I₂ hI₁ hI₂ g hg ht
  exact ⟨MoT.S05M3.n5_M3a hW₁ hW₂ hF₁ hF₂ hI₁ hI₂ hg ht, fun k₁ k₂ hk hr => MoT.S05M3.n5_M3b hγ hW₁ hW₂ hF₁ hF₂ hI₁ hI₂ hg ht k₁ k₂ hk hr⟩

theorem jordan : ∀ {D₁ D₂ Ω : Window} (hΩ₁ : Ω ≤ D₁) (hΩ₂ : Ω ≤ D₂) {F₁ F₂ : ℂ → ℂ} (hF₁ : ConfOnto F₁ hWin D₁)
    (hF₂ : ConfOnto F₂ hWin D₂) {c : Circle → ℂ} (hc : MoT.Anc.IsJordan Ω c) {A : Set Circle} (hA : IsOpen A) (hA' : IsConnected A)
    (hJ₁ : Disjoint (c '' A) (points D₁)) (hJ₂ : Disjoint (c '' A) (points D₂))
    (hb₁ : Bornology.IsBounded (points hWin ∩ F₁ ⁻¹' points Ω)) (hb₂ : Bornology.IsBounded (points hWin ∩ F₂ ⁻¹' points Ω)),
    ∃ (I₁ I₂ : Set ℝ) (p₁ p₂ : ℝ → ℂ) (g : ℝ → ℝ), I₁.OrdConnected ∧ I₂.OrdConnected ∧ MoT.Anc.HalfNbhd F₁ Ω I₁ ∧ MoT.Anc.HalfNbhd F₂ Ω I₂ ∧
      (BijOn p₁ I₁ (c '' A) ∧ ContinuousOn p₁ I₁ ∧ ∀ x ∈ I₁, Tendsto F₁ (𝓝[points hWin] (x : ℂ)) (𝓝 (p₁ x))) ∧
      (BijOn p₂ I₂ (c '' A) ∧ ContinuousOn p₂ I₂ ∧ ∀ x ∈ I₂, Tendsto F₂ (𝓝[points hWin] (x : ℂ)) (𝓝 (p₂ x))) ∧
      BijOn g I₁ I₂ ∧ (∀ x ∈ I₁, p₂ (g x) = p₁ x) ∧
      ∀ x ∈ I₁, Tendsto (fun z => Function.invFunOn F₂ (points hWin) (F₁ z)) (𝓝[points hWin] (x : ℂ)) (𝓝 (g x : ℂ)) := @MoT.S05M3.n5_M3c

theorem gauge : ∀ {γ : ℝ} (hγ : γ ∈ Ioo 0 2),
    (∀ (W : ℝ) (g : MoT.Anc.Gauge), γ ^ 2 / 2 ≤ W → AEMeasurable (MoT.Anc.unitChart γ g) (thickField γ W) ∧ ∀ᵐ h ∂thickField γ W,
      (∀ m : ℝ, 0 < m → ∃! a : ℝ, 0 < a ∧ g.size γ univ h a = ENNReal.ofReal m) ∧
      ∀ s : ℝ, 0 < s → MoT.Anc.unitChart γ g (chg γ hWin (mulChart s) h) = MoT.Anc.unitChart γ g h) ∧
    (∀ c : ℝ, 0 < c → AEMeasurable (MoT.Anc.halfChart γ) (beadMeasure γ c) ∧ ∀ᵐ h ∂beadMeasure γ c,
      (∃! a : ℝ, 0 < a ∧ MoT.Anc.Gauge.area.size γ univ h a = qArea γ h univ / 2) ∧ MoT.Anc.Gauged γ (MoT.Anc.halfChart γ h) ∧
      ∀ s : ℝ, 0 < s → MoT.Anc.halfChart γ (chg γ hWin (mulChart s) h) = MoT.Anc.halfChart γ h) ∧
    ∀ W : ℝ, 0 < W → AEMeasurable (MoT.Anc.unitChartC γ) (coneField γ W) ∧ ∀ᵐ h ∂coneField γ W,
      (∀ m : ℝ, 0 < m → ∃! a : ℝ, 0 < a ∧ MoT.Anc.discSize γ univ h a = ENNReal.ofReal m) ∧
      ∀ s : ℂ, s ≠ 0 → MoT.Anc.unitChartC γ (chg γ ⊤ (mulChart s) h) = chg γ ⊤ (mulChart (s / ‖s‖)) (MoT.Anc.unitChartC γ h) := fun hγ =>
  ⟨fun W g hW => MoT.S05M4.thick_gauge hγ W g hW, fun c hc => MoT.S05M4.bead_gauge hγ c hc, fun W hW => MoT.S05M4.cone_gauge hγ W hW⟩

theorem soft : ∃ A : Measure ℂ → ℝ, Measurable A ∧ ∀ μ : Measure ℂ, IsFiniteMeasure μ → μ ≠ 0 → μ (points hWin)ᶜ = 0 →
    (∀ a : ℝ, (0 < a ∧ ∫ z, 1 / (1 + ‖z‖ / a) ∂μ = μ.real univ / 2) ↔ a = A μ) ∧
    ∀ s : ℝ, 0 < s → A (μ.map (mulChart s)) = s * A μ := MoT.S05M4.soft_gauge

theorem record : ∀ {γ W : ℝ} (hγ : γ ∈ Ioo 0 2) (hW : 0 < W) {n : ℕ} (μ : Measure (Fin n → Curve)),
    (∀ᵐ r ∂rawDecorated γ W μ, ∃! s : RawChain (Dec hWin n), beads γ s = beads γ r ∧ MoT.Anc.IsRecord γ (forget s)) ∧
    (∃ Ψ : Chain (DBead γ n) → RawChain (Dec hWin n), Measurable Ψ ∧
      ∀ᵐ c ∂(rawDecorated γ W μ).map (beads γ), beads γ (Ψ c) = c ∧ MoT.Anc.IsRecord γ (forget (Ψ c))) ∧
    ∀ (s : Side) (i : ℕ), AEMeasurable (fun r => (MoT.Anc.prefixLen γ (forget r) s i, MoT.Anc.endLen γ (forget r) s i)) (rawDecorated γ W μ) := by
  intro γ W hγ hW n μ
  exact ⟨MoT.S05M5.record hγ hW μ, MoT.S05M5.record_borel hγ hW μ, MoT.S05M5.prefix_ae hγ hW μ⟩

/-- 5.M7 is proved. -/
theorem extension : ∀ {S U V : Region} (hS : IsCompact S) (hl : LocallyConnectedSpace S) (hU : IsComp Sᶜ U)
    (hV : V = half ∨ V = disc) {f : SphereMap} (hf : IsUniformization f V U),
    ∃ g : SphereMap, EqOn g f V ∧ ContinuousOn g (closure V) := @S05M7.extension

end MoT.Sk06
