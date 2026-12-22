import IGBlueprint.Lib.N30_2EnergyDistribution
import IGBlueprint.Lib.N30_2CompletedMultiplier
import IGBlueprint.Lib.N25_3_PlaneProfile
import IGBlueprint.Lib.N25_3_MoveProfile
import IGBlueprint.Lib.N25_3_JointSubseq
import IGBlueprint.Lib.N25_3_FreeLimit
import IGBlueprint.Lib.N25_3_NoiseLimit
import IGBlueprint.Lib.N25_3_Identify
import IGBlueprint.Lib.N25_3_FreeWeighted
import IGBlueprint.Lib.N25_3_CompareChar

/-! 25.3: the event and its local conditional probability weigh every allowed character equally. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric TopologicalSpace
open scoped NNReal ENNReal Real Classical RealInnerProductSpace
namespace IGBlueprint.Lib.N25_3
open QuantumZipper QuantumZipper.K3 LQGMetric LQGMetric.MarkovZB LQGMetric.MarkovGauss
open LQGMetric.MarkovGermVer LQGMetric.Blueprint
open N22_1 N30_2CompletedMultiplier N30_2EnergyDistribution

theorem ProfileChar {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {g : Gauge} (hg : g.plane) {F : Ω → Fld ⊤} (hm : Measurable F)
    (hl : P.map F = g.planeLaw ⊤) {A : Ω → Window} (ha : Measurable A)
    {M : Ω → Fld ⊤} (hM : Measurable M) (hs : LocalMean (⟨⊤, 0, g⟩ : Background) P F A M)
    {Ω₀ : Type} [MeasurableSpace Ω₀] {Q : Measure Ω₀}
    {D : Ω₀ → Window} (hd : AEMeasurable D Q)
    (he : P.map A = Q.map D) (had : ∀ᵐ x ∂Q, ZBAdmissible (D x)) {O : Window}
    (ho : (points O).Nonempty) {B : Set Window} (hB : MeasurableSet B)
    (hcover : ∀ W ∈ B, (Set.univ : Set ℂ) ⊆ points W ∪ points O) {q : Ω → ℝ}
    (hq : Measurable[observed (g.localize O ∘ F)] q)
    (hq1 : ∀ᵐ x ∂P, ‖q x‖ ≤ 1)
    (hqE : q =ᵐ[P] condExp (observed (g.localize O ∘ F)) P ((A ⁻¹' B).indicator (1 : Ω → ℝ)))
    {ψ : PlaneTest} (hp : g.frequencies ψ) :
    (∫ x in (A ⁻¹' B), IGBlueprint.cis (F x ψ) ∂P) =
      ∫ x, (q x : ℂ) * IGBlueprint.cis (F x ψ) ∂P := by
  obtain ⟨ξ, s, hs0, hloc, hc, hu, hcov⟩ := PlaneProfile ho ψ
  obtain ⟨hb, hlm⟩ := MoveProfile ha hd he had ho hB hcover hcov
  obtain ⟨Z, Y, m, k, hz, hy, hmr, hk, hZ, hY, hsum⟩ := JointSubseq hg hm hl ha hM hs hb hc
  obtain ⟨hlaw, hfac⟩ := FreeLimit hg hm hl ho hs0 hk hz hZ hu
  have hn := NoiseLimit hg hm hl ha hM hs ho hB hs0 hk hb hlm hy hY
  have heq := Identify hg hm hl ha hM hs hB hs0 hz hy hmr hlaw hsum hn
  have hf := FreeWeighted hg hm hl ho hz hfac
  exact CompareChar hg hm hl ha hM hs ho hB hq hq1 hqE hp hz hloc hZ heq hf hn

end IGBlueprint.Lib.N25_3
