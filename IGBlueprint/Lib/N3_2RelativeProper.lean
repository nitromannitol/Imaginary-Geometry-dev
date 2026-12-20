import IGBlueprint.Lib.N3_2ActualFree
import IGBlueprint.Lib.N1_2Tail
import IGBlueprint.Lib.N5_3HolderUnique
import InteractingSLE.Spec.Sec7.PocketTraversal

set_option autoImplicit false
noncomputable section
open Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N3_2
open IGBlueprint InteractingSLE.Supp9B

/-- The finite parametrization of a simple completed chord obtained from
its own normalized clock. -/
def properParam (c : Curve) (t : ℝ≥0) : ℂ := value (c.run (N1_2.psi t))

theorem properParam_pt {c : Curve} (hc : c.Simple ∧ halfChord c) (t : ℝ≥0) :
    pt (properParam c t)=c.run (N1_2.psi t) := by
  apply N17_2Chart.pt_value
  intro h
  have he := hc.1 (N1_2.psi_mem t.2) (by norm_num : (1:ℝ)∈unitInterval) (h.trans hc.2.2.1.symm)
  exact (N1_2.psi_lt_one t.2).ne he

/-- Every simple half-plane chord is the completion of an actual proper
parametrization, including chords touching the real boundary. -/
theorem properParam_proper {c : Curve} (hc : c.Simple ∧ halfChord c) :
    IsProperCurve (properParam c) ∧ properParam c 0=0 := by
  have hψ : Continuous (fun t : ℝ≥0=>N1_2.psi t) := by
    unfold N1_2.psi
    exact continuous_subtype_val.div (continuous_const.add continuous_subtype_val) (fun t=>by linarith [t.2])
  have hrun : Continuous (fun t : ℝ≥0=>c.run (N1_2.psi t)) := (N17_2Window.continuous_run c).comp hψ
  have hfin (t : ℝ≥0) : c.run (N1_2.psi t)≠pole := by
    rw [←properParam_pt hc t]
    exact OnePoint.coe_ne_infty _
  have hcont : Continuous (properParam c) := continuous_iff_continuousAt.2 fun t=>
    ContinuousAt.comp' (f:=fun t : ℝ≥0=>c.run (N1_2.psi t)) (g:=value) (x:=t)
      (N4_5.continuousAt_value (hfin t)) hrun.continuousAt
  have hinj : Function.Injective (properParam c) := by
    intro t u h
    apply le_antisymm
    · by_contra! hn
      have he := hc.1 (N1_2.psi_mem t.2) (N1_2.psi_mem u.2)
        ((properParam_pt hc t).symm.trans ((congrArg pt h).trans (properParam_pt hc u)))
      exact (N1_2.psi_lt u.2 (show (u:ℝ)<t from hn)).ne he.symm
    · by_contra! hn
      have he := hc.1 (N1_2.psi_mem t.2) (N1_2.psi_mem u.2)
        ((properParam_pt hc t).symm.trans ((congrArg pt h).trans (properParam_pt hc u)))
      exact (N1_2.psi_lt t.2 (show (t:ℝ)<u from hn)).ne he
  have hhalf (t : ℝ≥0) : 0≤(properParam c t).im := by
    have ht := hc.2.2.2 (N9_8.run_mem_trace c (N1_2.psi t))
    rw [←properParam_pt hc t] at ht
    exact N1_1.mem_closure_half ht
  have hψlim : Tendsto (fun t : ℝ≥0=>N1_2.psi t) atTop (𝓝 1) := by
    have he : (fun t : ℝ≥0=>N1_2.psi t)=fun t : ℝ≥0=> (1:ℝ)-(1+(t:ℝ))⁻¹ := by
      funext t
      unfold N1_2.psi
      field_simp [show (1+(t:ℝ))≠0 by linarith [t.2]] <;> ring
    rw [he]
    have hden : Tendsto (fun t : ℝ≥0=>1+(t:ℝ)) atTop atTop :=
      tendsto_atTop_add_const_left _ _ (NNReal.tendsto_coe_atTop.2 tendsto_id)
    simpa using ((tendsto_const_nhds : Tendsto (fun _ : ℝ≥0=>(1:ℝ)) atTop (𝓝 1))).sub (tendsto_inv_atTop_zero.comp hden)
  have htr : Tendsto (pt ∘ properParam c) atTop (𝓝 pole) := by
    have h := (N17_2Window.continuous_run c).continuousAt.tendsto.comp hψlim
    rw [show c.run 1=pole from hc.2.2.1] at h
    exact h.congr' (Eventually.of_forall fun t=>(properParam_pt hc t).symm)
  have h0 : properParam c 0=0 := by
    apply OnePoint.coe_injective
    change pt (properParam c 0)=pt 0
    rw [properParam_pt hc]
    simpa [N1_2.psi,Curve.start] using hc.2.1
  exact ⟨⟨hcont,hinj,hhalf,N2_8Transfer.tendsto_norm_of_pole htr⟩,h0⟩

theorem properParam_completedTrace {c : Curve} (hc : c.Simple ∧ halfChord c) :
    completedTrace (properParam c) ⊤=c := by
  rw [N5_2.completedTrace_eq]
  have he : Curve.ofRaw c.rep=c := N17_2Chart.ofRaw_rep c
  refine (N17_2Chart.ofFun_eq (p:=c.rep) ?_).trans he
  intro u
  rw [←N1_2.run_eq_rep]
  rcases u.2.2.lt_or_eq with hu|hu
  · rw [N5_2.ctFun_lt hu,properParam_pt hc,Real.coe_toNNReal _ (div_nonneg u.2.1 (by linarith)),N1_2.psi_of_ratio hu]
  · rw [hu,N5_2.ctFun_one]
    exact hc.2.2.1

/-- A charted simple chord has local Loewner drivers when its real
contact times contain no interval. This allows nonempty real contact sets. -/
theorem isDrivenCurve_of_properParam {c : Curve} (hc : c.Simple ∧ halfChord c)
    (hReal : interior {u ∈ Ici (0:ℝ) | 0<u ∧ (properParam c u.toNNReal).im=0}=∅) :
    InteractingSLE.Sec7.PocketTraversal.IsDrivenCurve (fun u : ℝ=>properParam c u.toNNReal) := by
  obtain ⟨hp,h0⟩ := properParam_proper hc
  apply InteractingSLE.Sec7.PocketTraversal.isDrivenCurve_of_isSegCurve
  refine ⟨(hp.1.comp continuous_real_toNNReal).continuousOn,?_,?_,?_,?_,hReal⟩
  · intro s hs t ht he
    have h := hp.2.1 he
    have h' := congrArg ((↑) : ℝ≥0→ℝ) h
    simpa [Real.coe_toNNReal _ hs,Real.coe_toNNReal _ ht] using h'
  · intro t ht
    exact hp.2.2.1 _
  · simpa using h0
  · exact hp.2.2.2.comp tendsto_real_toNNReal_atTop

end IGBlueprint.Lib.N3_2
