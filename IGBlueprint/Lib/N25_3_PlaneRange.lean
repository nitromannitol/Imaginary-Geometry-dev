import IGBlueprint.Lib.N30_2EnergyDistribution
import IGBlueprint.Lib.N30_2CompletedMultiplier
import IGBlueprint.Lib.N25_3_PlaneAnchor
import IGBlueprint.Lib.N22_1SupportedEnergyOpen
import IGBlueprint.Lib.N22_1PlaneLocalProjection
import IGBlueprint.Lib.N22_1PlanePredictorPin
import IGBlueprint.Lib.N25_3Inclusion

/-! 25.3: the invisible variable lies in the energy space of any covering window. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric TopologicalSpace
open scoped NNReal ENNReal Real Classical RealInnerProductSpace
namespace IGBlueprint.Lib.N25_3
open QuantumZipper QuantumZipper.K3 LQGMetric LQGMetric.MarkovZB LQGMetric.MarkovGauss
open LQGMetric.MarkovGermVer LQGMetric.Blueprint
open N22_1 N30_2CompletedMultiplier N30_2EnergyDistribution N30_2AmbientCov

theorem eq_zero_of_empty_window {B : Window} (hB : ¬ (points B).Nonempty)
    (u : gradClosure B (zeroSpace B)) : u = 0 := by
  refine DenseRange.induction_on (denseRange_gradLin B) u (p := fun y => y = 0)
    (isClosed_eq continuous_id continuous_const) fun F => ?_
  have hF : F = 0 := by
    refine Subtype.ext (funext fun x => ?_)
    by_contra hx
    exact hB ⟨x, F.2.2.2 (subset_tsupport _ hx)⟩
  rw [hF, map_zero]

theorem PlaneRange {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {f : Ω → Fld ⊤} (hf : IsNormalizedWPGFF f P) {O : Window} (ho : (points O).Nonempty) {X : Lp ℝ 2 P}
    (hx : X ∈ gaussSpace (pairProc f) (memLp_pair hf.1))
    (horth : ∀ u ∈ germSpan hf.1 (points O), ⟪u, X⟫ = (0 : ℝ)) {A : Window} (ha : ZBAdmissible A)
    (hc : (Set.univ : Set ℂ) ⊆ points A ∪ points O) :
    ∃ w : gradClosure A (zeroSpace A), cmIso hf.1 A w = X ∧
      ∀ θ : PlaneTest, tsupport θ ⊆ points O → ⟪ambientVector A θ, w⟫ = (0 : ℝ) := by
  obtain ⟨V, α, v, hVne, hVa, hα, hαO, hdis, hvX, hvo⟩ := PlaneAnchor hf ho hx horth
  have hsup : v ∈ supportedEnergy V (points A) :=
    mem_supported_of_vanish hVne hVa (fun z _ => hc (mem_univ z)) v hvo
  rw [supportedEnergy_inter_range] at hsup
  obtain ⟨u, hu⟩ := hsup
  have hu' : inclEnergy (show V ⊓ A ≤ V from inf_le_left) u = v := hu
  set w := inclEnergy (show V ⊓ A ≤ A from inf_le_right) u with hw
  have hwX : cmIso hf.1 A w = X := by
    rw [hw, cmIso_inclEnergy hf.1, ← hvX, ← hu', cmIso_inclEnergy hf.1]
  refine ⟨w, hwX, fun θ hθ => ?_⟩
  by_cases hD : (points (V ⊓ A)).Nonempty
  swap
  · rw [hw, eq_zero_of_empty_window hD u, map_zero, inner_zero_right]
  have hAne : (points A).Nonempty := hD.mono fun z hz => hz.2
  set β : PlaneTest := θ - IGBlueprint.mass θ • α with hβ
  have hβ0 : IGBlueprint.mass β = 0 := by
    rw [hβ, N21_2.mass_sub_smul, hα, mul_one, sub_self]
  set χ : TestC0 := ⟨β, hβ0⟩ with hχ
  have hβx : ∀ x, β x = θ x - IGBlueprint.mass θ * α x := fun x => rfl
  have hβs : tsupport (β : ℂ → ℝ) ⊆ points O := by
    have h1 : tsupport (β : ℂ → ℝ) ⊆ tsupport (θ : ℂ → ℝ) ∪ tsupport (α : ℂ → ℝ) := by
      refine closure_minimal (fun x hx => ?_) ((isClosed_tsupport _).union (isClosed_tsupport _))
      by_contra hcon
      rw [mem_union, not_or] at hcon
      apply hx
      rw [hβx, image_eq_zero_of_notMem_tsupport hcon.1, image_eq_zero_of_notMem_tsupport hcon.2]
      ring
    exact h1.trans (union_subset hθ hαO)
  have h0 := horth _ (toLp_mem_germSpan hf.1 χ hβs)
  have hβA : ⟪ambientVector A β, w⟫ = (0 : ℝ) := by
    have h1 : (cmIso hf.1 A).toContinuousLinearMap.adjoint
        ((memLp_pair hf.1 χ).toLp (pairProc f χ)) = ambientVector A β :=
      plane_pair_adjoint hf.1 ha hAne χ
    rw [← h1, ContinuousLinearMap.adjoint_inner_left]
    change ⟪(memLp_pair hf.1 χ).toLp (pairProc f χ), cmIso hf.1 A w⟫ = (0 : ℝ)
    rw [hwX]
    exact h0
  have hmove : ∀ φ : PlaneTest, ⟪ambientVector A φ, w⟫ = ⟪ambientVector (V ⊓ A) φ, u⟫ :=
    fun φ => plane_ambient_inner_incl ha _ hD φ u
  have hsame : ambientVector (V ⊓ A) θ = ambientVector (V ⊓ A) β := by
    apply Subtype.ext
    change ambientRiesz (V ⊓ A) θ = ambientRiesz (V ⊓ A) β
    rw [ambientRiesz_eq_plane_rieszFun, ambientRiesz_eq_plane_rieszFun]
    congr 1
    refine Set.indicator_congr fun x hx => ?_
    have hα0 : α x = 0 :=
      image_eq_zero_of_notMem_tsupport fun h => Set.disjoint_left.1 hdis h hx.1
    rw [hβx, hα0, mul_zero, sub_zero]
  rw [hmove, hsame, ← hmove]
  exact hβA

end IGBlueprint.Lib.N25_3
