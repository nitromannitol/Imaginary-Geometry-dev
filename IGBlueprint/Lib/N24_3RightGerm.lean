import IGBlueprint.Lib.N24_3RadialGermFiber
import IGBlueprint.Lib.N24_3StrictRecordCore

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal
namespace IGBlueprint.Lib.N24_3
open IGBlueprint IGBlueprint.Lib N21_3
open QuantumZipper.GermZeroOne

/-- Right continuity in the exact completed record sense follows from
the dominating anchored restart experiment. The later absolute
record readers are evaluated under the dominating law, and their
agreement with the original event is used only under the source law. -/
theorem absolute_right_germ_of_restart {H : Type} [MeasurableSpace H]
    {μ : Measure H} [IsProbabilityMeasure μ] (K : Kernel H Radial) [IsMarkovKernel K]
    {q μ₀ : ℝ} {a : H→CircleWord}
    (hLaw : ∀ᵐ h∂μ,RadialLaw q μ₀ (a h) (K h))
    (hStrong : ∀ᵐ h∂μ,RadialStrong q μ₀ (a h))
    {Y : H×Radial→PlaneRay} (hY : Measurable Y)
    (hCont : ∀ᵐ x∂μ⊗ₘK,Y x∈N20_0.planeCont)
    {P : Measure PlaneRay} (hAc : P≪(μ⊗ₘK).map Y)
    (s : ℝ) {B : PlaneRay→H} (hBm : Measurable B)
    {E₀ : Set PlaneRay} (hE₀ : MeasurableSet E₀)
    (hInitial : ∀ᵐ x∂μ⊗ₘK,(Y x).absolute s∉E₀→B ((Y x).absolute s)=x.1)
    (hFrozen : ∀ n,∀ᵐ x∂μ⊗ₘK,(Y x).absolute s∈E₀→
      (Y x).absolute (s+epsSeq n)=(Y x).absolute s)
    (hLater : ∀ n,∃ f : H×RadialPast→PlaneRay,Measurable f ∧
      ∀ᵐ x∂μ⊗ₘK,f (x.1,x.2.past (epsSeq n))=(Y x).absolute (s+epsSeq n))
    {A : Set PlaneRay}
    (hKnown : ∀ n,Known P (observed (fun e=>e.absolute (s+epsSeq n))) A) :
    Known P (observed (fun e=>e.absolute s)) A := by
  let Q := μ⊗ₘK
  let ν := Q.map Y
  have hPc : ∀ᵐ e∂P,e∈N20_0.planeCont :=
    hAc.ae_le ((ae_map_iff hY.aemeasurable N20_0.measurableSet_planeCont).2 hCont)
  have hD (n : ℕ) : ∃ D : Set PlaneRay,MeasurableSet D ∧
      ∀ᵐ e∂P,e∈A↔e.absolute (s+epsSeq n)∈D := by
    obtain ⟨C,hC,hCe⟩ := hKnown n
    obtain ⟨D,hD,rfl⟩ := MeasurableSpace.measurableSet_comap.1 hC
    exact ⟨D,hD,hCe⟩
  choose D hDm hDe using hD
  choose f hfm hfe using hLater
  let C : Set PlaneRay := ⋂ k : ℕ,⋃ n≥k, (strictAbsoluteRead (s+epsSeq n)) ⁻¹' D n
  have hCm : MeasurableSet C := MeasurableSet.iInter fun k=>
    MeasurableSet.biUnion (Set.to_countable _) fun n _=>(measurable_strictAbsoluteRead _) (hDm n)
  have hCA : ∀ᵐ e∂P,e∈A↔e∈C := by
    filter_upwards [ae_all_iff.2 hDe,hPc] with e he hc
    have hRead (n : ℕ) : strictAbsoluteRead (s+epsSeq n) e=e.absolute (s+epsSeq n) := by
      rw [strictAbsoluteRead,N20_0.planeContinuous,if_pos hc]
    simp only [C,mem_iInter,mem_iUnion,mem_preimage,hRead]
    exact ⟨fun h k=>⟨k,le_rfl,(he k).1 h⟩,fun h=>by obtain ⟨n,_,hn⟩ := h 0;exact (he n).2 hn⟩
  let D' (n : ℕ) := f n ⁻¹' D n
  have hD' (n : ℕ) : MeasurableSet (D' n) := hfm n (hDm n)
  obtain ⟨S,hS,hSE⟩ := radialFiberLimsup_record K hLaw hStrong hD'
  let D₀ : Set PlaneRay := ⋂ k : ℕ,⋃ n≥k,D n
  have hD₀ : MeasurableSet D₀ := MeasurableSet.iInter fun k=>
    MeasurableSet.biUnion (Set.to_countable _) fun n _=>hDm n
  let S₀ : Set PlaneRay := (E₀∩D₀)∪(E₀ᶜ∩B⁻¹' S)
  have hS₀ : MeasurableSet S₀ := (hE₀.inter hD₀).union (hE₀.compl.inter (hBm hS))
  let E : Set PlaneRay := strictAbsoluteRead s ⁻¹' S₀
  have hEm : MeasurableSet E := measurable_strictAbsoluteRead s hS₀
  have hCE : ∀ᵐ x∂Q,Y x∈C↔Y x∈E := by
    filter_upwards [hSE,hInitial,ae_all_iff.2 hfe,hCont,ae_all_iff.2 hFrozen] with x hx hi hLater hc hfroz
    have hRead (n : ℕ) : strictAbsoluteRead (s+epsSeq n) (Y x)=f n (x.1,x.2.past (epsSeq n)) := by
      rw [strictAbsoluteRead,N20_0.planeContinuous,if_pos hc,←hLater n]
    have hRead₀ : strictAbsoluteRead s (Y x)=(Y x).absolute s := by
      rw [strictAbsoluteRead,N20_0.planeContinuous,if_pos hc]
    by_cases h : (Y x).absolute s∈E₀
    · have hRead' (n : ℕ) : strictAbsoluteRead (s+epsSeq n) (Y x)=(Y x).absolute s := by
        rw [strictAbsoluteRead,N20_0.planeContinuous,if_pos hc,hfroz n h]
      simp [E,S₀,C,D₀,hRead₀,hRead',h]
    · have hRead₁ : B (strictAbsoluteRead s (Y x))=x.1 := by rw [hRead₀,hi h]
      simpa only [C,E,S₀,mem_iInter,mem_iUnion,mem_preimage,hRead,mem_union,mem_inter_iff,
        mem_compl_iff,hRead₀,h,false_and,true_and,false_or,not_false_eq_true,
        radialFiberLimsup,D',hi h] using hx
  have hνE : ∀ᵐ e∂ν,e∈C↔e∈E := by
    apply (ae_map_iff hY.aemeasurable ?_).2 hCE
    have he : {e|e∈C↔e∈E}=(C∩E)∪(Cᶜ∩Eᶜ) := by
      ext e
      by_cases h1 : e∈C <;> by_cases h2 : e∈E <;> simp [h1,h2]
    rw [he]
    exact (hCm.inter hEm).union (hCm.compl.inter hEm.compl)
  refine ⟨(fun e=>e.absolute s) ⁻¹' S₀,MeasurableSpace.measurableSet_comap.2
    ⟨_,hS₀,rfl⟩,?_⟩
  filter_upwards [hCA,hAc.ae_le hνE,hPc] with e h1 h2 hc
  refine h1.trans (h2.trans ?_)
  change strictAbsoluteRead s e∈S₀↔e.absolute s∈S₀
  rw [strictAbsoluteRead,N20_0.planeContinuous,if_pos hc]

end IGBlueprint.Lib.N24_3
