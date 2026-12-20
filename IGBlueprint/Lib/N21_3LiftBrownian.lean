import IGBlueprint.Lib.N21_3Global
import IGBlueprint.Lib.N21_3BrownianCrossSupport

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory Complex
open scoped NNReal ENNReal Real Classical
namespace IGBlueprint.Lib.N21_3
open IGBlueprint IGBlueprint.Lib InteractingSLE N2_2Ito

theorem exists_adapted_lift_center {p : Seed} {J : Measure (PlanePair p)}
    (hJ : PlanePrescription p J) (hr : 0<p.r) :
    ∃ L : ℝ→PlanePair p→ℝ,(∀ u,Measurable (L u)) ∧
      (∀ u,0≤u→Measurable[recFilt J p.ρ u] (L u)) ∧
      (∀ x,Continuous fun u=>L u x) ∧
      (∀ u,0≤u→∀ᵐ x∂J,(L u x:AddCircle p.r)=centerValue x.1 p u) ∧
      IsFilteredBrownianReal (recFiltNN J p.ρ) (fun t x=>L t x-L 0 x) J := by
  haveI : IsProbabilityMeasure J := hJ.1
  obtain ⟨L,hLm,hLad,hLc,hLN,hLchar⟩ := exists_lift_center_all hJ hr
  refine ⟨L,hLm,hLad,hLc,hLN,Semimart.isFilteredBrownianReal_of_char (fun t => ?_)
    (Eventually.of_forall fun ω => by simp) (Eventually.of_forall fun ω => ?_)
    fun ξ s t hst A hA => ?_⟩
  · exact (hLad t t.2).sub ((hLad 0 le_rfl).mono ((recFilt J p.ρ).mono t.2) le_rfl)
  · exact ((hLc ω).comp NNReal.continuous_coe).sub continuous_const
  · have h := hLchar s t s.2 (NNReal.coe_le_coe.2 hst) ξ A hA
    convert h using 2
    · ext ω; congr 1; push_cast; ring
    · congr 1; push_cast; ring

theorem recFilt_null {p : Seed} {J : Measure (PlanePair p)} {t : ℝ} {N : Set (PlanePair p)}
    (hNm : MeasurableSet N) (hN : J N=0) : MeasurableSet[recFilt J p.ρ t] N := by
  apply MeasurableSpace.measurableSet_generateFrom
  refine ⟨hNm,∅,@MeasurableSet.empty _ (observed (fun x : PlanePair p=>x.1.record p.ρ t)),?_⟩
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 hN] with x hx
  simp [hx]

theorem recFilt_measurable_congr {p : Seed} {J : Measure (PlanePair p)} {t : ℝ} {A E : Set (PlanePair p)}
    (hA : MeasurableSet A) (hE : MeasurableSet[recFilt J p.ρ t] E) (he : ∀ᵐ x∂J,x∈A↔x∈E) :
    MeasurableSet[recFilt J p.ρ t] A :=
  MeasurableSpace.measurableSet_generateFrom ⟨hA,known_congr (known_of_readSigma J _ hE) he⟩

end IGBlueprint.Lib.N21_3
