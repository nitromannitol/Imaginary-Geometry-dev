import IGBlueprint.Lib.N59_2ExposedSlit
import IGBlueprint.Lib.N59_2ContinuationAccess

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric Complex
namespace IGBlueprint.Lib.N59_2
open InteractingSLE QuantumZipper

/-- Each interior point of a disjoint simple continuation to infinity is
in the actual unbounded exterior of the finite preceding history. -/
theorem joined_continuation_exterior {A Y : Curve} (ha : A.exposedTip)
    (hy : Y.Simple) (hj : Y.start=A.finish) (hPole : Y.finish=pole)
    (hY : Y.trace⊆closure half) (hdis : Y.trace∩A.trace={A.finish})
    {s : ℝ} (hs : s∈Ioo 0 1) (hsH : Y.run s∈half) :
    value (Y.run s)∈H\fillH (A.halfCut.track 1) := by
  let K := A.halfCut.track 1
  have hK : IsCompact K := by
    change IsCompact (A.halfCut.track 1)
    rw [halfCut_track_trace]
    exact (isCompact_Icc.image_of_continuousOn (N1_2.continuousOn_run A)).image_of_continuousOn
      (fun p hp => (N4_5.continuousAt_value (fun h => (ha.1 hp).2 (by simp [h]))).continuousWithinAt)
  obtain ⟨R,hR⟩ := hK.isBounded.subset_ball 0
  let M := max R 1
  have hM : 0<M := zero_lt_one.trans_le (le_max_right _ _)
  have hKM : K⊆ball 0 M := hR.trans (ball_subset_ball (le_max_left _ _))
  have hpc : IsCompact (pt '' closedBall (0:ℂ) M) := (isCompact_closedBall (0:ℂ) M).image OnePoint.continuous_coe
  have hpout : pole∉pt '' closedBall (0:ℂ) M := by rintro ⟨z,hz,he⟩; exact OnePoint.coe_ne_infty z he
  have h1 : Y.run 1∈(pt '' closedBall (0:ℂ) M)ᶜ := by
    change Y.finish∉pt '' closedBall (0:ℂ) M
    rw [hPole]
    exact hpout
  have hnear := (N17_2Window.continuous_run Y).continuousAt.eventually_mem (hpc.isClosed.isOpen_compl.mem_nhds h1)
  have hnear' : ∀ᶠ t in 𝓝[<] (1:ℝ),Y.run t∉pt '' closedBall (0:ℂ) M := nhdsWithin_le_nhds hnear
  have hst : ∀ᶠ t in 𝓝[<] (1:ℝ),s<t := nhdsWithin_le_nhds (Ioi_mem_nhds hs.2)
  obtain ⟨t,htFar,hst,ht1⟩ := (hnear'.and (hst.and self_mem_nhdsWithin)).exists
  have hfin (v : ℝ) (hv : v∈Icc s t) : Y.run v≠pole := by
    intro h
    have he : Y.run v=Y.run 1 := h.trans hPole.symm
    have h1 := hy ⟨hs.1.le.trans hv.1,hv.2.trans ht1.le⟩ unitInterval.one_mem he
    linarith [hv.2,ht1]
  let C := (value ∘ Y.run) '' Icc s t
  have hcont : ContinuousOn (value ∘ Y.run) (Icc s t) := by
    intro v hv
    exact (N4_5.continuousAt_value (hfin v hv)).comp (N17_2Window.continuous_run Y).continuousAt |>.continuousWithinAt
  have hC : IsCompact C := isCompact_Icc.image_of_continuousOn hcont
  have hCc : IsPreconnected C := isPreconnected_Icc.image _ hcont
  have hCH : C⊆Hbar := by
    rintro _ ⟨v,hv,rfl⟩
    apply N1_1.mem_closure_half
    change pt (value (Y.run v))∈closure half
    rw [show pt (value (Y.run v))=Y.run v from N4_5.pt_value' (hfin v hv)]
    exact hY ⟨v,⟨hs.1.le.trans hv.1,hv.2.trans ht1.le⟩,rfl⟩
  have hdisCK : Disjoint C K := by
    apply disjoint_left.2
    rintro _ ⟨v,hv,rfl⟩ hk
    rw [show K=value '' A.trace from halfCut_track_trace A] at hk
    obtain ⟨p,hp,he⟩ := hk
    have hpfin : p≠pole := fun h => (ha.1 hp).2 (by simp [h])
    have hpY : p=Y.run v := by rw [←N4_5.pt_value' hpfin,he,Function.comp_apply,N4_5.pt_value' (hfin v hv)]
    have he' : Y.run v∈Y.trace∩A.trace := ⟨⟨v,⟨hs.1.le.trans hv.1,hv.2.trans ht1.le⟩,rfl⟩,hpY ▸ hp⟩
    rw [hdis] at he'
    have hEq : Y.run v=Y.run 0 := (show Y.run v=A.finish from he').trans hj.symm
    have hzero := hy ⟨hs.1.le.trans hv.1,hv.2.trans ht1.le⟩ unitInterval.zero_mem hEq
    linarith [hs.1,hv.1]
  have hpH : value (Y.run s)∈H := by obtain ⟨z,hz,he⟩ := hsH; rw [←he]; exact hz
  have hqFar : M<‖value (Y.run t)‖ := by
    by_contra! h
    exact htFar ⟨value (Y.run t),by simpa [mem_closedBall,dist_zero_right] using h,N4_5.pt_value' (hfin t ⟨hst.le,le_rfl⟩)⟩
  exact continuation_reaches_exterior hK.isClosed hC hCc hdisCK hCH hM hKM
    (show value (Y.run s)∈C from ⟨s,⟨le_rfl,hst.le⟩,rfl⟩) hpH
    (show value (Y.run t)∈C from ⟨t,⟨hst.le,le_rfl⟩,rfl⟩) hqFar

/-- The initial point of such a continuation is accessible from the
unbounded exterior even when the old history touched the real line. -/
theorem joined_tip_access {A Y : Curve} (ha : A.exposedTip)
    (hy : Y.Simple) (hj : Y.start=A.finish) (hPole : Y.finish=pole)
    (hY : Y.trace⊆closure half) (hdis : Y.trace∩A.trace={A.finish}) :
    value A.finish∈closure (H\fillH (A.halfCut.track 1)) := by
  have h0 : Y.run 0∈half := by change Y.start∈half; rw [hj]; exact ha.2.1
  have h0fin : Y.run 0≠pole := by obtain ⟨z,hz,he⟩ := h0; rw [←he]; exact OnePoint.coe_ne_infty z
  have hc := (N4_5.continuousAt_value h0fin).comp (N17_2Window.continuous_run Y).continuousAt
  have ht : Tendsto (value ∘ Y.run) (𝓝[>] (0:ℝ)) (𝓝 (value A.finish)) := by
    rw [←hj]
    exact hc.tendsto.mono_left nhdsWithin_le_nhds
  apply mem_closure_of_tendsto ht
  have hH : ∀ᶠ s in 𝓝[>] (0:ℝ),Y.run s∈half :=
    nhdsWithin_le_nhds ((N17_2Window.continuous_run Y).continuousAt.eventually_mem (N1_1.isOpen_half.mem_nhds h0))
  have hlt : ∀ᶠ s in 𝓝[>] (0:ℝ),s<1 := nhdsWithin_le_nhds (Iio_mem_nhds zero_lt_one)
  filter_upwards [hH,hlt,self_mem_nhdsWithin (s:=Ioi (0:ℝ))] with s hsH hs1 hs0
  exact joined_continuation_exterior ha hy hj hPole hY hdis ⟨hs0,hs1⟩ hsH

end IGBlueprint.Lib.N59_2
