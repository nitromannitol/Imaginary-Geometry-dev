import IGBlueprint.Lib.N30_2EnergyDistribution
import IGBlueprint.Lib.N30_2CompletedMultiplier
import IGBlueprint.Lib.N21_1DiskJointStop
import IGBlueprint.Lib.N25_2Pin

/-! 25.3: measurable versions of a plane local mean representation. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric TopologicalSpace
open scoped NNReal ENNReal Real Classical RealInnerProductSpace
namespace IGBlueprint.Lib.N25_3
open QuantumZipper QuantumZipper.K3 LQGMetric LQGMetric.MarkovZB LQGMetric.MarkovGauss
open LQGMetric.MarkovGermVer LQGMetric.Blueprint
open N22_1 N30_2CompletedMultiplier N30_2EnergyDistribution

theorem PlaneVersions {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {g : Gauge} (hg : g.plane) {h M : Ω → Fld ⊤} {A : Ω → Window}
    (hm : AEMeasurable h P) (hs : LocalMean (⟨⊤, 0, g⟩ : Background) P h A M) :
    ∃ (F N : Ω → Fld ⊤) (W : Ω → Window),
      Measurable F ∧ Measurable N ∧ Measurable W ∧
      h =ᵐ[P] F ∧ M =ᵐ[P] N ∧ A =ᵐ[P] W ∧ LocalMean (⟨⊤, 0, g⟩ : Background) P F W N := by
  have htop : (points (⊤ : Window)).Nonempty := ⟨0, trivial⟩
  obtain ⟨hrA, hMa, hrM, hharm, h0a, h0k, hgreen⟩ := hs
  set F := hm.mk h with hF
  set N := hMa.mk M with hN
  set W := hrA.1.mk A with hW
  have eF : h =ᵐ[P] F := hm.ae_eq_mk
  have eN : M =ᵐ[P] N := hMa.ae_eq_mk
  have eW : A =ᵐ[P] W := hrA.1.ae_eq_mk
  have hNm : Measurable N := hMa.measurable_mk
  have hWm : Measurable W := hrA.1.measurable_mk
  have erec : (fun x => (A x, g.pin (M x))) =ᵐ[P] (fun x => (W x, g.pin (N x))) := by
    filter_upwards [eN, eW] with x h1 h2
    rw [h1, h2]
  have eG : readSigma P (fun x => (A x, g.pin (M x))) =
      readSigma P (fun x => (W x, g.pin (N x))) := N21_1Pair.disk_readSigma_congr erec
  refine ⟨F, N, W, hm.measurable_mk, hNm, hWm, eF, eN, eW, ?_⟩
  change SplitMean (⟨⊤, 0, g⟩ : Background) P (readSigma P (fun x => (W x, g.pin (N x)))) F W N
  rw [← eG]
  refine ⟨⟨hWm.aemeasurable, fun B hB => ?_⟩, hNm.aemeasurable,
    ⟨((N25_2Pin.measurable_pin htop hg).comp hNm).aemeasurable, fun B hB => ?_⟩, ?_,
    h0a, h0k, fun φ => ?_⟩
  · obtain ⟨C, hC, hCe⟩ := hrA.2 B hB
    refine ⟨C, hC, ?_⟩
    filter_upwards [hCe, eW] with x h1 h2
    refine Iff.trans ?_ h1
    change W x ∈ B ↔ A x ∈ B
    rw [h2]
  · obtain ⟨C, hC, hCe⟩ := hrM.2 B hB
    refine ⟨C, hC, ?_⟩
    filter_upwards [hCe, eN] with x h1 h2
    refine Iff.trans ?_ h1
    change g.pin (N x) ∈ B ↔ g.pin (M x) ∈ B
    rw [h2]
  · filter_upwards [hharm, eN, eW] with x h1 h2 h3
    rw [← h2, ← h3]
    exact h1
  · have e1 : (fun x => IGBlueprint.cis ((F x - N x) φ)) =ᵐ[P]
        fun x => IGBlueprint.cis ((h x - M x) φ) := by
      filter_upwards [eF, eN] with x h1 h2
      rw [h1, h2]
    refine (condExp_congr_ae e1).trans ((hgreen φ).trans ?_)
    filter_upwards [eW] with x hx
    change charGaussian _ (greenCov (points (A x)) φ φ) =
      charGaussian _ (greenCov (points (W x)) φ φ)
    rw [hx]

end IGBlueprint.Lib.N25_3
