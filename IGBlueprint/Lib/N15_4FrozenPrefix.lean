import IGBlueprint.Lib.N15_4StoppedField
import IGBlueprint.Lib.N4_6Stop
import IGBlueprint.Lib.N4_6Active
import IGBlueprint.Lib.CondKernelAe

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 400000
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N15_4
open IGBlueprint InteractingSLE InteractingSLE.LocalExt InteractingSLE.Sec7

/-- Equal actual driving histories determine equal alive traces throughout the stopped interval. -/
theorem frozen_history_prefix {Ω : Type} {k : ℝ} {nL nR : ℕ}
    {xL : Fin nL→ℝ} {xR : Fin nR→ℝ} {ρL : Fin nL→ℝ} {ρR : Fin nR→ℝ}
    {W : ℝ≥0→Ω→ℝ} {VL : Fin nL→ℝ≥0→Ω→ℝ} {VR : Fin nR→ℝ≥0→Ω→ℝ}
    {B : ℝ≥0→Ω→ℝ} {ζ : Ω→ℝ≥0∞} {η : Ω→ℝ≥0→ℂ} {T : Ω→ℝ≥0}
    {ω ω₀ : Ω}
    (hp : IsIntegratedSLEPath k xL xR ρL ρR (fun t=>W t ω) (fun i t=>VL i t ω)
      (fun j t=>VR j t ω) (fun t=>B t ω) (ζ ω))
    (hp₀ : IsIntegratedSLEPath k xL xR ρL ρR (fun t=>W t ω₀) (fun i t=>VL i t ω₀)
      (fun j t=>VR j t ω₀) (fun t=>B t ω₀) (ζ ω₀))
    (hη : IsGeneratingTrace (fun t=>W t ω) (ζ ω) (η ω))
    (hη₀ : IsGeneratingTrace (fun t=>W t ω₀) (ζ ω₀) (η ω₀))
    (ht' : (T ω:ℝ≥0∞)<ζ ω) (hlt : (T ω₀:ℝ≥0∞)<ζ ω₀)
    (he : stoppedHistory (completedState W VL VR ζ) (fun ω=>(T ω:WithTop ℝ≥0)) ω=
      stoppedHistory (completedState W VL VR ζ) (fun ω=>(T ω:WithTop ℝ≥0)) ω₀) :
    T ω=T ω₀ ∧ (T ω:ℝ≥0∞)<ζ ω ∧ ∀ t ≤ T ω₀,η ω t=η ω₀ t := by
  let S := stoppedHistory (completedState W VL VR ζ) (fun ω=>(T ω:WithTop ℝ≥0))
  have htime : T ω=T ω₀ := by
    have h := congrArg histTime he
    change histTime (stoppedHistory (completedState W VL VR ζ) (fun ω=>(T ω:WithTop ℝ≥0)) ω)=
      histTime (stoppedHistory (completedState W VL VR ζ) (fun ω=>(T ω:WithTop ℝ≥0)) ω₀) at h
    rw [histTime_stoppedHistory _ T ω,histTime_stoppedHistory _ T ω₀] at h
    exact h
  have hDrv (u : ℝ≥0) (hu : u ≤ T ω₀) : W u ω=W u ω₀ := by
    have h := congrArg (fun K=>histDrv K u) he
    change histDrv (S ω) u=histDrv (S ω₀) u at h
    rw [show S ω=stoppedHistory (completedState W VL VR ζ) (fun ω=>(T ω:WithTop ℝ≥0)) ω from rfl,
      show S ω₀=stoppedHistory (completedState W VL VR ζ) (fun ω=>(T ω:WithTop ℝ≥0)) ω₀ from rfl,
      histDrv_stoppedHistory hp.2.2.2.1 hp.1 ht',histDrv_stoppedHistory hp₀.2.2.2.1 hp₀.1 hlt,htime,min_eq_left hu] at h
    exact h
  refine ⟨htime,ht',fun t ht=>?_⟩
  have hlt₁ : (t:ℝ≥0∞)<ζ ω := (ENNReal.coe_le_coe.2 (htime.symm ▸ ht)).trans_lt ht'
  have hlt₀ : (t:ℝ≥0∞)<ζ ω₀ := (ENNReal.coe_le_coe.2 ht).trans_lt hlt
  rw [←LP.traceAt_eq_of_isGeneratingTrace hη hp.2.2.2.1 hp.1 hlt₁,
    ←LP.traceAt_eq_of_isGeneratingTrace hη₀ hp₀.2.2.2.1 hp₀.1 hlt₀]
  exact LP.traceAt_congr fun u hu=>hDrv u (hu.trans ht)


/-- A measurable stopped-history version fixes both the alive event and the recorded history. -/
theorem fixed_conditional_history {Ω : Type} {m : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω]
    [StandardBorelSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {nL nR : ℕ}
    {K S : Ω→DrivingHist nL nR} (hle : m ≤ mΩ) (hKm : Measurable[m] K)
    {A : Set Ω} (hAm : MeasurableSet[m] A) (hKae : ∀ᵐ ω ∂P,ω∈A → K ω=S ω) :
    ∀ᵐ ω₀ ∂P,ω₀∈A → ∀ᵐ ω ∂condExpKernel (mΩ:=mΩ) P m ω₀,ω∈A ∧ S ω=S ω₀ := by
  have hKt := Lemma725RefK2.ae_ae_condExpKernel_eq_self (P:=P) hle hKm.fst
  have hKq (q : ℚ≥0) := Lemma725RefK2.ae_ae_condExpKernel_eq_self (P:=P) hle ((measurable_pi_apply q).comp hKm.snd)
  have hKv : ∀ᵐ ω₀ ∂P,∀ᵐ ω ∂condExpKernel (mΩ:=mΩ) P m ω₀,K ω=K ω₀ := by
    filter_upwards [hKt,ae_all_iff.mpr hKq] with ω₀ ht hq
    filter_upwards [ht,ae_all_iff.mpr hq] with ω ht hq
    exact Prod.ext ht (funext hq)
  have hA := Aux122Disint.ae_ae_condExpKernel_mem (P:=P) hle hAm
  have hKQ := CondKernelAe.ae_ae_condExpKernel (P:=P) (mΩ:=mΩ) (m:=m) hKae
  filter_upwards [hKae,hKv,hA,hKQ] with ω₀ hk₀ hfix halive hKQ hlt
  filter_upwards [hfix,halive hlt,hKQ] with ω hfix' ht' hk
  exact ⟨ht', (hk ht').symm.trans (hfix'.trans (hk₀ hlt))⟩

/-- The same alive history is fixed under the stopping-time conditional law. -/
theorem ae_frozen_history {Ω : Type} {mΩ : MeasurableSpace Ω} [StandardBorelSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {k : ℝ} {nL nR : ℕ}
    {xL : Fin nL→ℝ} {xR : Fin nR→ℝ} {ρL : Fin nL→ℝ} {ρR : Fin nR→ℝ}
    {F : Filtration ℝ≥0 mΩ} {W : ℝ≥0→Ω→ℝ} {VL : Fin nL→ℝ≥0→Ω→ℝ} {VR : Fin nR→ℝ≥0→Ω→ℝ}
    {B : ℝ≥0→Ω→ℝ} {ζ : Ω→ℝ≥0∞} {H : Ω→HField}
    (hC : IsOptionalHullCoupling k xL xR ρL ρR P F W VL VR B ζ H)
    (hX : IsMeasurableKilledDriving W VL VR ζ) {T : Ω→ℝ≥0}
    (hT : IsStoppingTime (drivingFiltration P hX) fun ω=>(T ω:WithTop ℝ≥0)) :
    ∀ᵐ ω₀ ∂P,(T ω₀:ℝ≥0∞)<ζ ω₀ → ∀ᵐ ω ∂condExpKernel P hT.measurableSpace ω₀,
      (T ω:ℝ≥0∞)<ζ ω ∧
      stoppedHistory (completedState W VL VR ζ) (fun ω=>(T ω:WithTop ℝ≥0)) ω=
        stoppedHistory (completedState W VL VR ζ) (fun ω=>(T ω:WithTop ℝ≥0)) ω₀ := by
  obtain ⟨K,hKm,hK⟩ := exists_measurable_stoppedHistory_version
    (κ:=k) (xL:=xL) (xR:=xR) (ρL:=ρL) (ρR:=ρR) (B:=B) hX hT
  let S := stoppedHistory (completedState W VL VR ζ) (fun ω=>(T ω:WithTop ℝ≥0))
  have hKae : ∀ᵐ ω ∂P,(T ω:ℝ≥0∞)<ζ ω → K ω=S ω :=
    hC.1.2.2.2.2.mono fun ω hp=>hK ω hp
  have hle : killedDrivingFiltration hX ≤ drivingFiltration P hX := Ito.le_usualAugmentation _ P
  have hζ : IsStoppingTime (drivingFiltration P hX) fun ω=>(ζ ω : WithTop ℝ≥0) :=
    Ito.isStoppingTime_lifetime (Ito.adaptedBefore_mono hle (Coupling.adaptedBefore_killedDriving_W hX))
  have hAm : MeasurableSet[hT.measurableSpace] {ω | (T ω:ℝ≥0∞)<ζ ω} := by
    have hm := IsStoppingTime.measurableSet_stopping_time_le hζ hT
    have e : {ω | (T ω:ℝ≥0∞)<ζ ω} = {ω | (ζ ω:WithTop ℝ≥0)≤(T ω:WithTop ℝ≥0)}ᶜ := by
      ext ω
      exact (not_le (a := (ζ ω:ℝ≥0∞)) (b := (T ω:ℝ≥0∞))).symm
    rw [e]
    exact hm.compl
  exact fixed_conditional_history (P:=P) (m:=hT.measurableSpace) (K:=K) (S:=S)
    (A:={ω | (T ω:ℝ≥0∞)<ζ ω}) hT.measurableSpace_le hKm hAm hKae


/-- The same actual stopped history freezes the alive capacity prefix under
its conditional kernel, including the terminal tip of that prefix. -/
theorem ae_frozen_prefix {Ω : Type} {mΩ : MeasurableSpace Ω} [StandardBorelSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {k : ℝ} {nL nR : ℕ}
    {xL : Fin nL→ℝ} {xR : Fin nR→ℝ} {ρL : Fin nL→ℝ} {ρR : Fin nR→ℝ}
    {F : Filtration ℝ≥0 mΩ} {W : ℝ≥0→Ω→ℝ} {VL : Fin nL→ℝ≥0→Ω→ℝ} {VR : Fin nR→ℝ≥0→Ω→ℝ}
    {B : ℝ≥0→Ω→ℝ} {ζ : Ω→ℝ≥0∞} {H : Ω→HField} {η : Ω→ℝ≥0→ℂ}
    (hC : IsOptionalHullCoupling k xL xR ρL ρR P F W VL VR B ζ H)
    (hgen : ∀ᵐ ω ∂P,IsGeneratingTrace (fun t=>W t ω) (ζ ω) (η ω))
    (hX : IsMeasurableKilledDriving W VL VR ζ) {T : Ω→ℝ≥0}
    (hT : IsStoppingTime (drivingFiltration P hX) fun ω=>(T ω:WithTop ℝ≥0)) :
    ∀ᵐ ω₀ ∂P,(T ω₀:ℝ≥0∞)<ζ ω₀ → ∀ᵐ ω ∂condExpKernel P hT.measurableSpace ω₀,
      T ω=T ω₀ ∧ (T ω:ℝ≥0∞)<ζ ω ∧ ∀ t ≤ T ω₀,η ω t=η ω₀ t := by
  have hp : ∀ᵐ ω ∂P, IsIntegratedSLEPath k xL xR ρL ρR (fun t=>W t ω)
    (fun i t=>VL i t ω) (fun j t=>VR j t ω) (fun t=>B t ω) (ζ ω) := hC.1.2.2.2.2
  have hhist := ae_frozen_history hC hX hT
  have hpQ := CondKernelAe.ae_ae_condExpKernel (P:=P) (mΩ:=mΩ) (m:=hT.measurableSpace) hp
  have hηQ := CondKernelAe.ae_ae_condExpKernel (P:=P) (mΩ:=mΩ) (m:=hT.measurableSpace) hgen
  filter_upwards [hp,hgen,hhist,hpQ,hηQ] with ω₀ hp₀ hη₀ hhist hpQ hηQ hlt
  filter_upwards [hhist hlt,hpQ,hηQ] with ω hh hp hη
  exact frozen_history_prefix hp hp₀ hη hη₀ hh.1 hlt hh.2

end IGBlueprint.Lib.N15_4
