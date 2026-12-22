import IGBlueprint.Lib.N27_4_SlitDefs
import IGBlueprint.Lib.N27_4_CutData
import IGBlueprint.Lib.N27_4PocketBridge
import IGBlueprint.Lib.N4_6PostPhys
import IGBlueprint.Lib.N27_4_CutRead
import IGBlueprint.Lib.N27_4CapBoundary

/-! The map out of one slit and its inverse, with the limits at the tip (Node 27.4, card 119). -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric Complex
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_4

open IGBlueprint IGBlueprint.Lib InteractingSLE

theorem slit_inverse {a : Stage} (ha : InnerStage a) {s : ℝ≥0} (hs : 0 < s) :
    let D := H \ fillH (a.track s)
    DifferentiableOn ℂ (a.unzip s) H ∧ BijOn (a.unzip s) H D ∧
    ContinuousOn (slitForward a s) D ∧ MapsTo (slitForward a s) D H ∧
    LeftInvOn (slitForward a s) (a.unzip s) H ∧
    RightInvOn (slitForward a s) (a.unzip s) D ∧
    Tendsto (a.unzip s) (𝓝[H] (0 : ℂ)) (𝓝 (a.η s)) ∧
    Tendsto (slitForward a s) (𝓝[D] (a.η s)) (𝓝 (0 : ℂ)) := by
  intro D
  obtain ⟨hga, hWa, h0a, hla, hsa, hha, hia⟩ := ha
  have hW' : Continuous a.toDrive.realDriver := hWa.comp continuous_real_toNNReal
  have h0' : a.toDrive.realDriver 0 = 0 := by
    change a.W (0 : ℝ).toNNReal = 0
    rw [Real.toNNReal_zero, h0a]
  have hWs : a.toDrive.realDriver s = a.W s := by
    change a.W ((s : ℝ)).toNNReal = a.W s
    rw [Real.toNNReal_coe]
  have hf : QuantumZipper.fwdHull a.toDrive.realDriver s = fillH (a.track s) :=
    InteractingSLE.Sec7.SideHeight.fwdHull_eq_fillH_of_isGeneratingTrace hga.1 (by simp [hla])
  have hh : InteractingSLE.IsHPHull (fillH (a.track s)) :=
    N29_3.isHPHull (N2_5.continuous_eta_of_generated hga) hga.1.1 s
  have hm1 := ConformalImage.isMapOut_mapOut hh
  have hm2 := InteractingSLE.isMapOut_fwdMap hW' h0' s.coe_nonneg
  rw [hf] at hm2
  have he : EqOn (slitForward a s) (QuantumZipper.fwdMap a.toDrive.realDriver s) D := fun z hz => by
    have h1 := InteractingSLE.IsMapOut.eqOn hh hm1 hm2 hz
    unfold slitForward
    rw [h1, hWs, add_sub_cancel_right]
  have hD : ∀ {z}, z ∈ D → z ∈ QuantumZipper.H \ QuantumZipper.fwdHull a.toDrive.realDriver s :=
    fun {z} hz => by
      rw [hf]
      exact hz
  obtain ⟨u1, -, u3, -⟩ := unzip_facts hWa h0a s
  have k1 : MapsTo (a.unzip s) H D := fun z hz => by
    have h1 := QuantumZipper.RS.fwdMapInv_mem_compl_fwdHull hW' h0' s.coe_nonneg hz
    rw [hf] at h1
    exact h1
  have k2 : MapsTo (slitForward a s) D H := fun z hz => by
    rw [he hz]
    exact QuantumZipper.FwdHolo.mapsTo_fwdMap hW' s.coe_nonneg (hD hz)
  have k3 : LeftInvOn (slitForward a s) (a.unzip s) H := fun z hz => by
    rw [he (k1 hz)]
    exact QuantumZipper.RS.fwdMap_fwdMapInv hW' h0' s.coe_nonneg hz
  have k4 : RightInvOn (slitForward a s) (a.unzip s) D := fun z hz => by
    rw [he hz]
    exact QuantumZipper.RS.fwdMapInv_fwdMap hW' h0' s.coe_nonneg (hD hz)
  have k5 : ContinuousOn (slitForward a s) D :=
    hm1.1.1.continuousOn.sub continuousOn_const
  obtain ⟨z1, -, z3, z4⟩ := N4_6PostPhys.zipChart_geom hga hWa h0a hs (by simp [hla])
  have k6 : Tendsto (a.unzip s) (𝓝[H] (0 : ℂ)) (𝓝 (a.η s)) := by
    have h1 : Tendsto pt (𝓝[H] (0 : ℂ)) (𝓝[closure half] (pt 0)) := by
      refine tendsto_nhdsWithin_iff.2
        ⟨(OnePoint.continuous_coe.tendsto (0 : ℂ)).mono_left nhdsWithin_le_nhds, ?_⟩
      exact eventually_mem_nhdsWithin.mono fun z hz => subset_closure ⟨z, hz, rfl⟩
    have h2 : ContinuousWithinAt (a.zipChart s) (closure half) (pt 0) :=
      z1 (pt 0) (N14_1.mem_closure_half_of_im Complex.zero_im.ge)
    have h3 := h2.tendsto.comp h1
    rw [z4] at h3
    refine OnePoint.isOpenEmbedding_coe.isEmbedding.tendsto_nhds_iff.2 (h3.congr' ?_)
    exact eventually_mem_nhdsWithin.mono fun z hz => z3 z hz
  obtain ⟨w₀, -, -, -, -, -, k7⟩ := exists_singleSlit_retChart hs hga hWa h0a hla hsa hha hia
  have k8 : Tendsto (slitForward a s) (𝓝[D] (a.η s)) (𝓝 ((w₀ : ℂ) - (a.W s : ℂ))) :=
    k7.sub_const _
  have k9 : Tendsto (a.unzip s) (𝓝[H] (0 : ℂ)) (𝓝[D] (a.η s)) :=
    tendsto_nhdsWithin_iff.2 ⟨k6, eventually_mem_nhdsWithin.mono fun z hz => k1 hz⟩
  haveI : (𝓝[H] (0 : ℂ)).NeBot := N27_4CapBoundary.neBot_nhdsWithin_H Complex.zero_im.ge
  have k10 : Tendsto (fun z : ℂ => z) (𝓝[H] (0 : ℂ)) (𝓝 ((w₀ : ℂ) - (a.W s : ℂ))) :=
    (k8.comp k9).congr' (eventually_mem_nhdsWithin.mono fun z hz => k3 hz)
  have k11 : (w₀ : ℂ) - (a.W s : ℂ) = 0 :=
    tendsto_nhds_unique k10 (tendsto_id.mono_left nhdsWithin_le_nhds)
  rw [k11] at k8
  exact ⟨u1, ⟨k1, u3, fun z hz => ⟨slitForward a s z, k2 hz, k4 hz⟩⟩, k5, k2, k3, k4, k6, k8⟩

end IGBlueprint.Lib.N27_4
