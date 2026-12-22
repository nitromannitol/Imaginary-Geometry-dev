import IGBlueprint.Lib.N30_2MultiplierRiesz
import IGBlueprint.Lib.N30_2EnergyDistribution
import IGBlueprint.Lib.N30_2CompletedMultiplier
import IGBlueprint.Lib.N25_3_AnchorBall
import IGBlueprint.Lib.N22_1PlaneLocalProjection
import IGBlueprint.Lib.N22_1PlanePredictorPin
import IGBlueprint.Lib.N21_2WindowUnique
import IGBlueprint.Lib.N25_3Forward
import IGBlueprint.Lib.N25_3Inclusion

/-! 25.3: a variable invisible on the observed window lives in an auxiliary zero-boundary domain. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric TopologicalSpace
open scoped NNReal ENNReal Real Classical RealInnerProductSpace
namespace IGBlueprint.Lib.N25_3
open N30_2MultiplierRiesz
open QuantumZipper QuantumZipper.K3 LQGMetric LQGMetric.MarkovZB LQGMetric.MarkovGauss
open LQGMetric.MarkovGermVer LQGMetric.Blueprint
open N22_1 N30_2CompletedMultiplier N30_2EnergyDistribution

theorem PlaneAnchor {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {f : Ω → Fld ⊤} (hf : IsNormalizedWPGFF f P) {O : Window} (ho : (points O).Nonempty) {X : Lp ℝ 2 P}
    (hx : X ∈ gaussSpace (pairProc f) (memLp_pair hf.1))
    (horth : ∀ u ∈ germSpan hf.1 (points O), ⟪u, X⟫ = (0 : ℝ)) :
    ∃ (V : Window) (α : PlaneTest) (v : gradClosure V (zeroSpace V)),
      (points V).Nonempty ∧ ZBAdmissible V ∧ IGBlueprint.mass α = 1 ∧ tsupport α ⊆ points O ∧
      Disjoint (tsupport α) (points V) ∧ cmIso hf.1 V v = X ∧
      ∀ φ : Test V, tsupport φ ⊆ points O → ⟪testVector φ, v⟫ = (0 : ℝ) := by
  obtain ⟨V, ε, α, hε, hVne, hVa, hα, hdis, hαn, hnO⟩ := AnchorBall ho
  have hαO : tsupport (α : ℂ → ℝ) ⊆ points O := hαn.trans hnO
  obtain ⟨u, hu⟩ : X ∈ Set.range (cmIso hf.1 ⊤) :=
    MarkovGermVer.gaussSpace_le_range_cmIso_top hf.1
      (MarkovGermVer.pair_mem_range_cmIso_top hf.1) hx
  have hmono : germSpan hf.1 (points (nbhdO ε (points V)ᶜ)) ≤ germSpan hf.1 (points O) := by
    unfold germSpan
    exact Submodule.topologicalClosure_mono
      (Submodule.span_mono (image_mono fun χ hχ => Set.Subset.trans hχ hnO))
  have hrange := plane_germ_range_anchor hf hε α hα hαn u
    (fun y hy => by rw [hu]; exact horth y (hmono hy))
  rw [hu] at hrange
  obtain ⟨v, hv⟩ := hrange
  refine ⟨V, α, v, hVne, hVa, hα, hαO, hdis, hv, fun φ hφ => ?_⟩
  set β : PlaneTest := InteractingSLE.GFF.testIncl V ⊤ φ - IGBlueprint.mass φ • α with hβ
  have hβ0 : IGBlueprint.mass β = 0 := by
    rw [hβ, N21_2.mass_sub_smul, N25_2.mass_testIncl, hα, mul_one, sub_self]
  set χ : TestC0 := ⟨β, hβ0⟩ with hχ
  have hicoe : (InteractingSLE.GFF.testIncl V ⊤ φ : ℂ → ℝ) = (φ : ℂ → ℝ) :=
    InteractingSLE.GFF.coe_testIncl le_top _
  have hβx : ∀ x, β x = φ x - IGBlueprint.mass φ * α x := fun x => by
    change (InteractingSLE.GFF.testIncl V ⊤ φ : ℂ → ℝ) x - IGBlueprint.mass φ * α x = _
    rw [hicoe]
  have hβs : tsupport (β : ℂ → ℝ) ⊆ points O := by
    have h1 : tsupport (β : ℂ → ℝ) ⊆ tsupport (φ : ℂ → ℝ) ∪ tsupport (α : ℂ → ℝ) := by
      refine closure_minimal (fun x hx => ?_) ((isClosed_tsupport _).union (isClosed_tsupport _))
      by_contra hcon
      rw [mem_union, not_or] at hcon
      apply hx
      rw [hβx, image_eq_zero_of_notMem_tsupport hcon.1, image_eq_zero_of_notMem_tsupport hcon.2]
      ring
    exact h1.trans (union_subset hφ hαO)
  have h0 := horth _ (toLp_mem_germSpan hf.1 χ hβs)
  have hpair : ⟪cmIso hf.1 V v, (memLp_pair hf.1 χ).toLp (pairProc f χ)⟫ =
      ⟪v, testVector φ⟫ := by
    refine DenseRange.induction_on (denseRange_gradLin V) v
      (p := fun y => ⟪cmIso hf.1 V y, (memLp_pair hf.1 χ).toLp (pairProc f χ)⟫ =
        ⟪y, testVector φ⟫)
      (isClosed_eq ((cmIso hf.1 V).continuous.inner continuous_const)
        (continuous_id.inner continuous_const)) fun F => ?_
    rw [inner_cmIso_gradLin]
    have h2 : ⟪gradLin V F, testVector φ⟫ = ∫ x, F.1 x * φ x := by
      rw [real_inner_comm]
      exact inner_zbRiesz_gradFeat hVa
        (exists_pos_energy_zeroSpace_m7d V.isOpen hVne) φ F.2
    rw [h2]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    change β x * F.1 x = F.1 x * φ x
    rw [hβx]
    by_cases hxV : x ∈ points V
    · have hα0 : α x = 0 :=
        image_eq_zero_of_notMem_tsupport fun h => Set.disjoint_left.1 hdis h hxV
      rw [hα0]; ring
    · have hF0 : F.1 x = 0 := image_eq_zero_of_notMem_tsupport fun h => hxV (F.2.2.2 h)
      rw [hF0]; ring
  rw [real_inner_comm, ← hv, hpair] at h0
  rw [real_inner_comm]
  exact h0

end IGBlueprint.Lib.N25_3
