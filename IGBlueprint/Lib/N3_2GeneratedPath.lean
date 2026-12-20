import IGBlueprint.Lib.N4_6LandingStop
import IGBlueprint.Lib.N5_2U
import IGBlueprint.Lib.N5_2P
import InteractingSLE.Spec.Sec7.Lemma71Joint

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N3_2
open IGBlueprint InteractingSLE N2_3KK N4_6 N4_6Gen

/-- Any actual infinite-lifetime optional hull coupling with its generating
trace has the paired completed law. The field component is the same
actual field in that coupling. -/
theorem pathOf_of_actual_coupling {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {k : ℝ} (hk : 0<k) {w : Word} (hw : w.ordered)
    {F : Filtration ℝ≥0 mΩ} {W : ℝ≥0→Ω→ℝ}
    {VL : Fin w.left.length→ℝ≥0→Ω→ℝ} {VR : Fin w.right.length→ℝ≥0→Ω→ℝ}
    {B : ℝ≥0→Ω→ℝ} {ζ : Ω→ℝ≥0∞} {H : Ω→HField} {η : Ω→ℝ≥0→ℂ}
    (hC : IsOptionalHullCoupling k w.xL w.xR w.ρL w.ρR P F W VL VR B ζ H)
    (hTop : ∀ᵐ ω ∂P,ζ ω=⊤) (hη : ∀ᵐ ω ∂P,IsGeneratingTrace (fun t=>W t ω) (ζ ω) (η ω)) :
    PathOf k w P H (fun ω=>completedTrace (η ω) ⊤) := by
  let A := stageOfC w W VL VR ζ
  have hAm : Measurable A := N4_6.measurable_stageOfC hC
  have hμ := isCoupledLaw_of_coupling hk hw hC
  have hgen := ae_of_ae_map (hAm.prodMk hC.2.1).aemeasurable (ae_gen_of_coupled hμ)
  have hEq : P.map (fun ω=>(A ω,H ω))=coupled k w := by
    obtain ⟨e,X,h,hcomp,hLaw⟩ := hμ
    obtain ⟨hm,⟨F,B,hS⟩,hfg⟩ := hcomp
    letI : IsProbabilityMeasure e.law := hS.1
    exact hLaw.2.symm.trans (N5_2.coupledByLaw hk hw F X B h hm.aemeasurable hS hfg).2
  have hpair : AEMeasurable (fun a : Stage×HField=>(a.1.path,a.2)) (coupled k w) := by
    refine ⟨fun a=>(Curve.ofRaw (PathMeasurable.raw a.1),a.2),
      (PathMeasurable.measurable_path'.comp measurable_fst).prodMk measurable_snd,?_⟩
    rw [←hEq]
    filter_upwards [ae_gen_of_coupled hμ] with a ha
    rw [PathMeasurable.path_eq_raw (PathMeasurable.good_of_generated (generated_of_mem ha))]
  have hAe : AEMeasurable (fun ω=>(A ω,H ω)) P := (hAm.prodMk hC.2.1).aemeasurable
  have hAeq : (fun ω=>(completedTrace (η ω) ⊤,H ω))=ᵐ[P]
      (fun a : Stage×HField=>(a.1.path,a.2)) ∘ fun ω=>(A ω,H ω) := by
    filter_upwards [hTop,hη,hgen,hC.1.ae_isIntegratedSLEPath] with ω htop hη hgen hp
    have hgood := StageLaw.mkDrive_good (w:=w) hp (by rw [htop]; intro t ht he; exact (ENNReal.coe_ne_top he).elim)
    have hW : (A ω).W=(fun t=>W t ω) := by
      funext t
      exact (hgood.2.2 t (by rw [htop]; exact ENNReal.coe_lt_top)).1
    have hLife : (A ω).life=⊤ := htop
    have htrace : IsGeneratingTrace (fun t=>W t ω) (ζ ω) (A ω).η := by
      rw [←hW]
      exact (generated_of_mem hgen).1
    have he : (A ω).η=η ω := by
      funext t
      exact htrace.eq_of_le hη hp.2.2.2.1 hp.1 (by rw [htop]; exact le_top)
    change (completedTrace (η ω) ⊤,H ω)=((A ω).path,H ω)
    rw [show (A ω).path=completedTrace (A ω).η ⊤ from N5_2.path_eq_completedTrace hLife,he]
  unfold PathOf paired
  have hm : AEMeasurable (fun a : Stage×HField=>(a.1.path,a.2)) (P.map fun ω=>(A ω,H ω)) := by rw [hEq]; exact hpair
  refine ⟨(hm.comp_aemeasurable hAe).congr hAeq.symm,?_⟩
  rw [Measure.map_congr hAeq,←AEMeasurable.map_map_of_aemeasurable hm hAe,hEq]

/-- The actual conditional branch law follows from the optional
characteristic-function identity and hull locality, once the driver has
been reconstructed by the martingale characterization. -/
theorem pathOf_of_actual_charFun {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {k : ℝ} (hk : 0<k) {w : Word} (hw : w.ordered)
    {F : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ}
    {VL : Fin w.left.length → ℝ≥0 → Ω → ℝ} {VR : Fin w.right.length → ℝ≥0 → Ω → ℝ}
    {B : ℝ≥0 → Ω → ℝ} {ζ : Ω → ℝ≥0∞} {H : Ω → HField} {η : Ω → ℝ≥0 → ℂ}
    (hE : IsIntegratedSLEEvolution k w.xL w.xR w.ρL w.ρR P F W VL VR B ζ)
    (hH : Measurable H)
    (hcf : Coupling.MartMeans.IsCouplingCharFun k w.ρL w.ρR P (usualAugmentation F P) W VL VR ζ H)
    (hloc : ∀ τ : Ω → WithTop ℝ≥0,IsStoppingTime (usualAugmentation F P) τ →
      (∀ᵐ ω ∂P,(τ ω:ℝ≥0∞)<ζ ω) →
      IsLocalSet (fun ω=>QuantumZipper.fwdHull (fun s : ℝ=>W s.toNNReal ω) ((τ ω).untopD 0 : ℝ≥0)) H P)
    (hTop : ∀ᵐ ω ∂P,ζ ω=⊤) (hη : ∀ᵐ ω ∂P,IsGeneratingTrace (fun t=>W t ω) (ζ ω) (η ω)) :
    PathOf k w P H (fun ω=>completedTrace (η ω) ⊤) := by
  have hpos : ∀ᵐ ω ∂P,0<ζ ω := hTop.mono fun ω h=>by rw [h]; exact ENNReal.zero_lt_top
  exact pathOf_of_actual_coupling hk hw (Sec7.Lemma71J.isOptionalHullCoupling_of_isCouplingCharFun hE hH hcf hpos hloc) hTop hη

end IGBlueprint.Lib.N3_2
