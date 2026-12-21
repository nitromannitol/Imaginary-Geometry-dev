import IGBlueprint.Lib.N3_2ActualColumnTrace
import IGBlueprint.Lib.N3_2IntermediateInteriorEvent

set_option autoImplicit false
noncomputable section
open Set Topology
open scoped NNReal ENNReal
namespace IGBlueprint.Lib.N3_2
open InteractingSLE InteractingSLE.Zhan.Retarget

/-- Two continuous generating traces with identical stopped driver
have identical tip values through the attained stopping time,
including the endpoint. -/
theorem generatingTrace_tip_eq_closed_prefix {w W : ℝ≥0→ℝ} {T : ℝ≥0}
    {η η' : ℝ≥0→ℂ} (hη : IsGeneratingTrace w T η) (hη' : IsGeneratingTrace W T η')
    (hw : ContinuousOn w {s | (s:ℝ≥0∞)<T})
    (hW : ContinuousOn W {s | (s:ℝ≥0∞)<T}) (hw0 : w 0=0) (hW0 : W 0=0)
    (he : ∀ t≤T,w t=W t) :
    ∀ t≤T,η t=η' t := by
  have h₁ := LP.drivingTrace_eq hη hw hw0 (w':=w) (fun _ _=>rfl)
  have h₂ := LP.drivingTrace_eq hη' hW hW0 (w':=w)
    (fun t ht=>he t (ENNReal.coe_le_coe.1 ht.le))
  intro t ht
  have hh := congrArg (fun r=>r.2 t) (h₁.symm.trans h₂)
  simpa only [min_eq_left (ENNReal.coe_le_coe.2 ht),ENNReal.toNNReal_coe] using hh

/-- The actual physical mapped column and the universal intermediate
trace agree exactly at the actual normalized capacity parameter,
including the terminal point of the protected prefix. -/
theorem physical_column_tip_eq_universal {k ρ d S : ℝ}
    (hk : 0<k) (hk4 : k<4) (hρ : 0≤ρ)
    {v A W : ℝ→ℝ} {E : ℝ→ℂ} (hv : IsRate v S)
    (hWc : Continuous W) (hW0 : W 0=0)
    (hWe : ∀ t∈Icc 0 (clk v S),W t=A (invClk v t))
    (hGen : IsGeneratingTrace (fun t=>W t) (ENNReal.ofReal (clk v S))
      (fun t=>E (invClk v t)))
    {z : GapRecord} (hz : GapInteriorTrace k ρ d z)
    (hDriver : ∀ t∈Icc 0 (clk v S),A (invClk v t)=gapDriver z t.toNNReal) :
    ∀ s∈Icc 0 S,E s=LP.traceAt (clk v s).toNNReal (gapDriver z) := by
  have hC := hv.clk_nonneg ⟨hv.nonneg,le_rfl⟩
  let T := (clk v S).toNNReal
  have hT : (T:ℝ)=clk v S := Real.coe_toNNReal _ hC
  obtain ⟨hGlobal,hInterior,hUnbounded⟩ := gapInteriorTrace_has_trace hk hk4 hρ hz
  have hLocal : IsGeneratingTrace (fun t : ℝ≥0=>W t) (T:ℝ≥0∞) (fun t=>E (invClk v t)) := by
    rw [←ENNReal.ofReal_coe_nnreal,hT]
    exact hGen
  have hGlobal' := hGlobal.mono_horizon (show (T:ℝ≥0∞)≤⊤ from le_top)
  have hWc' : Continuous (fun t : ℝ≥0=>W t) := hWc.comp NNReal.continuous_coe
  have hD0 : gapDriver z 0=0 := by simp [gapDriver,hz.1.2.1]
  have he (t : ℝ≥0) (ht : t≤T) : W t=gapDriver z t := by
    have hi : (t:ℝ)∈Icc 0 (clk v S) := ⟨t.coe_nonneg,(NNReal.coe_le_coe.2 ht).trans hT.le⟩
    rw [hWe t hi,hDriver t hi,Real.toNNReal_coe]
  have hTip := generatingTrace_tip_eq_closed_prefix hLocal hGlobal' hWc'.continuousOn
    (continuous_gapDriver hk hk4 hρ hz.1).continuousOn hW0 hD0 he
  intro s hs
  have hcs := hv.clk_nonneg hs
  have hle : (clk v s).toNNReal≤T := Real.toNNReal_le_toNNReal
    ((hv.clk_le_clk hs ⟨hv.nonneg,le_rfl⟩).2 hs.2)
  have hh := hTip _ hle
  rw [Real.coe_toNNReal _ hcs,hv.invClk_clk hs] at hh
  exact hh

end IGBlueprint.Lib.N3_2
