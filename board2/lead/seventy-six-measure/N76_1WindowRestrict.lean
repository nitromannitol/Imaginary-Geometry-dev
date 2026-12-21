import IGBlueprint.Lib.N76_1FreeWindowCore
import IGBlueprint.Lib.N76_1

/-! The common deterministic window estimates restrict to every open
subdomain on the same sample. The tests have compact support in that
subdomain, so the original limits and both envelope integrals agree. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory Metric
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N76_1WindowRestrict
open N76_1FreeWindowCore N76_1VagueLocal

variable {X : Type*} [MetricSpace X] [ProperSpace X] [SecondCountableTopology X]
  [MeasurableSpace X] [BorelSpace X]

/-- A locally supported test can be read against the restricted measure
without altering its scalar integral, independently of the measure. -/
theorem integral_restrict_supported {μ : Measure X} {D : Set X} {f : X→ℝ}
    (hfD : tsupport f⊆D) : ∫ x,f x∂μ.restrict D=∫ x,f x∂μ :=
  setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx=>image_eq_zero_of_notMem_tsupport (fun h=>hx (hfD h)))

theorem lintegral_restrict_supported {μ : Measure X} {D O : Set X} (hD : MeasurableSet D)
    (hO : MeasurableSet O) (hOD : O⊆D) {f : X→ℝ} (hf : tsupport f⊆O) (g : X→ℝ≥0∞) :
    (∫⁻ x in O,g x*ENNReal.ofReal (f x)∂μ)=∫⁻ x in D,g x*ENNReal.ofReal (f x)∂μ := by
  rw [←lintegral_indicator hO,←lintegral_indicator hD]
  apply lintegral_congr
  intro x
  by_cases ho : x∈O
  · rw [indicator_of_mem ho,indicator_of_mem (hOD ho)]
  · have hx := image_eq_zero_of_notMem_tsupport (fun h=>ho (hf h))
    rw [hx,ENNReal.ofReal_zero,mul_zero]
    simp

/-- Exact restriction of the window limit, including compact finiteness,
full support and all continuous signed tests. -/
theorem window_restrict {vol : Measure X} {D O : Set X} (hD : IsOpen D) (hO : IsOpen O)
    (hOD : O⊆D) {a b : ℝ} {c c' : ℕ→ℝ} {Z : X→ℝ→ℝ} {μ : Measure X}
    (h : HasWindowProperty vol D a b c c' Z μ) :
    HasWindowProperty vol O a b c c' Z (μ.restrict O) := by
  obtain ⟨hc,hV,hS,hWin⟩ := h
  have hQ (r : ℝ) : qMeasure vol O a b Z r=(qMeasure vol D a b Z r).restrict O := by
    unfold qMeasure weight
    rw [Measure.restrict_withDensity hO.measurableSet,Measure.restrict_restrict hO.measurableSet,inter_eq_left.2 hOD]
  refine ⟨hc.mono (prod_mono hOD subset_rfl),?_,?_,?_⟩
  · obtain ⟨h0,hFin,hSeq,hLim⟩ := hV
    refine ⟨by rw [Measure.restrict_apply hO.measurableSet.compl];simp,fun K hK hKc=>lt_of_le_of_lt (Measure.restrict_le_self μ _) (hFin K (hK.trans hOD) hKc),?_,?_⟩
    · intro K hK hKc
      filter_upwards [hSeq K (hK.trans hOD) hKc] with n hn
      rw [hQ]
      exact lt_of_le_of_lt (Measure.restrict_le_self _ _) hn
    · intro f hf hfs hSupp
      have hh := hLim f hf hfs (hSupp.trans hOD)
      simp_rw [hQ,integral_restrict_supported hSupp]
      exact hh
  · refine ⟨fun x=>le_antisymm (by simpa [hS.1 x] using (Measure.restrict_le_self μ ({x}:Set X))) zero_le,?_⟩
    intro B hBO hOpen hNe
    rw [Measure.restrict_apply hOpen.measurableSet,inter_eq_left.2 hBO]
    exact hS.2 B (hBO.trans hOD) hOpen hNe
  · intro N hN f hf hfs hSupp hf0
    obtain ⟨hUp,hDown⟩ := hWin N hN f hf hfs (hSupp.trans hOD) hf0
    simp_rw [lintegral_restrict_supported hD.measurableSet hO.measurableSet hOD hSupp,
      integral_restrict_supported hSupp]
    exact ⟨hUp,hDown⟩

/-- A full local vague limit and eventual compact finiteness select the
exact frozen dyadic measure. -/
theorem choose_dyadic {D : Set X} (hD : IsOpen D) {m : ℝ→Measure X} {μ : Measure X}
    (h : vagueLocal D m μ) (hFin : ∀ K⊆D,IsCompact K→∀ᶠ n : ℕ in atTop,m ((2:ℝ)^n)⁻¹ K<⊤) :
    dyadicMeasure D m=μ := by
  have hR : Tendsto (fun n : ℕ=>((2:ℝ)^n)⁻¹) atTop (𝓝[>] (0:ℝ)) := by
    apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
    · have he := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ)≤1/2) (by norm_num : (1/2:ℝ)<1)
      simpa only [one_div,inv_pow] using he
    · exact Filter.Eventually.of_forall fun _=>by positivity
  have hd : dyadicVague D m μ := ⟨h.1,h.2.1,hFin,fun f hf hfs hD=>(h.2.2 f hf hfs hD).comp hR⟩
  unfold dyadicMeasure
  rw [dif_pos ⟨μ,hd⟩]
  obtain ⟨h0,hc,_,hl⟩ := Classical.choose_spec (show ∃ m',dyadicVague D m m' from ⟨μ,hd⟩)
  let ν := Classical.choose (show ∃ m',dyadicVague D m m' from ⟨μ,hd⟩)
  have he (f : X→ℝ) (hf : Continuous f) (hfs : HasCompactSupport f) (hSupp : tsupport f⊆D) :
      (∫ x,f x∂ν)=(∫ x,f x∂μ) := tendsto_nhds_unique (hl f hf hfs hSupp) (hd.2.2.2 f hf hfs hSupp)
  apply N76_1.vague_unique hD (m:=fun _=>ν) ⟨h0,hc,fun _ _ _ _=>tendsto_const_nhds⟩
  refine ⟨h.1,h.2.1,fun f hf hfs hSupp=>?_⟩
  rw [←he f hf hfs hSupp]
  exact tendsto_const_nhds

end IGBlueprint.Lib.N76_1WindowRestrict

#print axioms IGBlueprint.Lib.N76_1WindowRestrict.window_restrict
#print axioms IGBlueprint.Lib.N76_1WindowRestrict.choose_dyadic
