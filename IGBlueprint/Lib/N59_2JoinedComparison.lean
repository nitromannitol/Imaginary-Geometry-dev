import IGBlueprint.Lib.N59_2JoinedExteriorData
import IGBlueprint.Lib.N59_2JoinedFresh
import IGBlueprint.Lib.N59_2IncomingClock
import IGBlueprint.Lib.N59_2LocalComparison
import IGBlueprint.Lib.N59_2CommonSlitExterior

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric Complex
open ComplexConjugate
namespace IGBlueprint.Lib.N59_2
open InteractingSLE QuantumZipper

/-- The finite complex trace is represented faithfully by its planar
halfCut track whenever the physical history avoids the sphere pole. -/
theorem pt_mem_trace_iff_track {A : Curve} (ha : A.trace⊆closure half\{pole}) (z : ℂ) :
    pt z∈A.trace ↔ z∈A.halfCut.track 1 := by
  rw [halfCut_track_trace]
  constructor
  · intro hz
    exact ⟨pt z,hz,rfl⟩
  · rintro ⟨p,hp,he⟩
    have hfin : p≠pole := fun h => (ha hp).2 (by simp [h])
    rw [←he,N4_5.pt_value' hfin]
    exact hp

/-- A genuine joined word yields its actual fresh driver and a reflected
local comparison of the two hydro charts at the common physical tip. -/
theorem joined_word_local_comparison {A B Y : Curve} {u : ℂ} (hu : u∈H)
    (hj :
      let P := coverOut u
      let T := Y.map P
      A.liftedStem u ∧ (A.map P).commonIncoming B 1 1 ∧
        B.start ∈ frontier half ∧ B.finish = T.start ∧
        T.Simple ∧ T.finish = pole ∧ T.trace ∩ B.trace = {B.finish} ∧
        pt (-u⁻¹) ∉ T.trace ∧ Y.Simple ∧ Y.trace ⊆ closure half ∧
        Y.start = A.finish ∧ Y.finish = pole ∧ ContinuousOn P Y.trace ∧
        Y.trace ∩ A.trace = {A.finish}) (hb : B.freshChart B.driver) :
    A.freshChart A.driver ∧ ∃ G : ℂ→ℂ,∃ ε>0,
      G A.driver=(B.driver:ℂ) ∧ DifferentiableOn ℂ G (ball (A.driver:ℂ) ε) ∧
      (∀ z∈ball (A.driver:ℂ) ε,G (conj z)=conj (G z)) ∧
      MapsTo G (ball (A.driver:ℂ) ε∩H) H ∧ InjOn G (ball (A.driver:ℂ) ε∩H) ∧
      EqOn (localCoord (coverOut u ∘ A.hydroChart)) (localCoord B.hydroChart ∘ G) (ball (A.driver:ℂ) ε∩H) ∧
      (∃ d : ℝ,0<d ∧ deriv G A.driver=(d:ℂ)) := by
  let P := coverOut u
  let T := Y.map P
  obtain ⟨N,hN,hYN,hN0,hNi,hpair⟩ := joined_exterior_data hu hj hb.1
  obtain ⟨ha,hcommon,hBstart,hjoint,hT,hTPole,hTB,hseed,hY,hYtrace,hYstart,hYPole,hPc,hYA⟩ := hj
  have hA0 : ∃ t : ℝ,A.start=realPt t := ⟨0,ha.2.1⟩
  have hBstartfin : B.start≠pole := fun h => (hb.1.1 (show B.start∈B.trace from ⟨0,unitInterval.zero_mem,rfl⟩)).2 (by simp [h])
  obtain ⟨b₀,hb₀⟩ := (N17_2Far.frontier_half_cases hBstart).resolve_left hBstartfin
  have hB0 : ∃ t : ℝ,B.start=realPt t := ⟨b₀,hb₀⟩
  have hAfresh := joined_freshChart hA0 ha.2.2.1 hY hYstart hYPole hYtrace hYA
  have hTstart : T.start=P Y.start := by
    rw [show T=Curve.ofRaw (N17_2Chart.comp P Y.rep hPc (fun u => N17_2Chart.rep_mem_trace Y u)) from
      N17_2Chart.map_eq (isCompact_Icc.image_of_continuousOn (N1_2.continuousOn_run Y)) subset_rfl hPc,N4_3Rep.start_ofRaw]
    exact congrArg P (N1_2.run_eq_rep Y 0).symm
  have hPtip : P A.finish=B.finish := by rw [←hYstart,←hTstart,←hjoint]
  have hpN : A.finish∈N := hYstart ▸ hYN ⟨0,unitInterval.zero_mem,rfl⟩
  have hPNc : ContinuousOn P N := fun z hz => (coverOut_continuousAt hu (fun h => hN0 (h ▸ hz))).continuousWithinAt
  have hloc (p : Sph) (hp : p∈A.openTrace) : ∃ V∈𝓝 p,InjOn P V := by
    obtain ⟨t,ht,rfl⟩ := hp
    apply coverOut_locally_injective hu
    intro h
    have he : A.run t=A.run 0 := h.trans ha.2.1.symm
    exact ht.1.ne' (ha.1 (Ioo_subset_Icc_self ht) unitInterval.zero_mem he)
  obtain ⟨a,haI,b,hbI,he,hAN⟩ := matched_incoming_suffix_near ha.1 hb.1 ha.2.2.2 hloc hcommon hN hpN
  obtain ⟨N',hN'o,hpN',hN'N,hagree⟩ := local_trace_agreement_of_suffix ha.2.2.1 hb.1 hPtip haI hbI he hN hpN hPNc hNi hAN
  let K := A.halfCut.track 1
  let L := B.halfCut.track 1
  let O := pt ⁻¹' N'∩H
  let S := localCoord P
  have hO : IsOpen O := (hN'o.preimage OnePoint.continuous_coe).inter QuantumZipper.isOpen_H
  have hAf := ha.2.2.1.1
  have hBf := hb.1.1
  have hfin : A.finish≠pole := fun h => (hAf (show A.finish∈A.trace from ⟨1,unitInterval.one_mem,rfl⟩)).2 (by simp [h])
  have hpO : value A.finish∈O := by
    refine ⟨?_,?_⟩
    · change pt (value A.finish)∈N'; rwa [N4_5.pt_value' hfin]
    · obtain ⟨v,hv,he⟩ := ha.2.2.1.2.1
      rw [←he]; exact hv
  have hSdiff : DifferentiableOn ℂ S O := fun z hz =>
    (differentiableAt_of_deriv_ne_zero ((cover_out_lift hu).2 z hz.2).1).differentiableWithinAt
  have hSfin (z : ℂ) (hz : z∈O) : P (pt z)≠pole := by obtain ⟨v,hv,he⟩ := cover_out_mem_half hu hz.2; change coverOut u (pt z)≠pole; rw [←he]; exact OnePoint.coe_ne_infty _
  have hSpt (z : ℂ) (hz : z∈O) : pt (S z)=P (pt z) := N4_5.pt_value' (hSfin z hz)
  have hSm : MapsTo S O H := by
    intro z hz
    obtain ⟨v,hv,he⟩ := cover_out_mem_half hu hz.2
    change value (coverOut u (pt z))∈H
    rw [←he]; exact hv
  have hSi : InjOn S O := by
    intro z hz w hw he
    apply OnePoint.coe_injective
    apply hNi (hN'N hz.1) (hN'N hw.1)
    change P (pt z)=P (pt w)
    rw [←hSpt z hz,←hSpt w hw,he]
  have hKL (z : ℂ) (hz : z∈O) : z∈K ↔ S z∈L := by
    change z∈A.halfCut.track 1 ↔ S z∈B.halfCut.track 1
    rw [←pt_mem_trace_iff_track hAf,←pt_mem_trace_iff_track hBf,hSpt z hz]
    exact hagree _ hz.1
  have hKc : IsCompact K := by
    change IsCompact (A.halfCut.track 1)
    rw [halfCut_track_trace]
    exact (isCompact_Icc.image_of_continuousOn (N1_2.continuousOn_run A)).image_of_continuousOn
      (fun p hp => (N4_5.continuousAt_value (fun h => (hAf hp).2 (by simp [h]))).continuousWithinAt)
  have hLc : IsCompact L := by
    change IsCompact (B.halfCut.track 1)
    rw [halfCut_track_trace]
    exact (isCompact_Icc.image_of_continuousOn (N1_2.continuousOn_run B)).image_of_continuousOn
      (fun p hp => (N4_5.continuousAt_value (fun h => (hBf hp).2 (by simp [h]))).continuousWithinAt)
  have haccess : value A.finish∈closure {z∈O | z∈H\fillH K ∧ S z∈H\fillH L} := by
    have hY0 : Y.run 0∈half := by change Y.start∈half; rw [hYstart]; exact ha.2.2.1.2.1
    have hYfin : Y.run 0≠pole := by obtain ⟨v,hv,he⟩ := hY0; rw [←he]; exact OnePoint.coe_ne_infty _
    have hc := (N4_5.continuousAt_value hYfin).comp (N17_2Window.continuous_run Y).continuousAt
    have ht : Tendsto (value ∘ Y.run) (𝓝[>] (0:ℝ)) (𝓝 (value A.finish)) := by rw [←hYstart]; exact hc.tendsto.mono_left nhdsWithin_le_nhds
    apply mem_closure_of_tendsto ht
    have hH : ∀ᶠ s in 𝓝[>] (0:ℝ),Y.run s∈half := nhdsWithin_le_nhds ((N17_2Window.continuous_run Y).continuousAt.eventually_mem (N1_1.isOpen_half.mem_nhds hY0))
    have hlt : ∀ᶠ s in 𝓝[>] (0:ℝ),s<1 := nhdsWithin_le_nhds (Iio_mem_nhds zero_lt_one)
    filter_upwards [hH,hlt,self_mem_nhdsWithin (s:=Ioi (0:ℝ)),ht.eventually (hO.mem_nhds hpO)] with s hsH hs1 hs0 hsO
    exact ⟨hsO,hpair s ⟨hs0,hs1⟩ hsH⟩
  obtain ⟨F,hF,r,hr,hFH,hflat⟩ := exposed_slit_neighborhood ha.2.2.1 hY hYstart hYA
  obtain ⟨V,hV,hpV,hVO,hAex,hBex⟩ := common_slit_exterior hKc.isClosed hLc.isClosed hpO hO S
    hSdiff.continuousOn (hSm.mono_left inter_subset_left) hKL F hF hr hFH hflat haccess
  refine ⟨hAfresh,local_hydro_comparison hA0 hB0 hAfresh hb hPtip hV hpV (fun z hz => (hVO hz).2)
    (hSdiff.mono (hVO.trans inter_subset_left)) (hSi.mono (hVO.trans inter_subset_left)) (fun z hz => hSfin z (hVO hz).1) (hSm.mono_left (hVO.trans inter_subset_left)) ?_ ?_ ?_⟩
  · intro z hz
    exact (hKL z (hVO hz.1).1).1 hz.2
  · rw [finite_halfCut_exterior hA0 hAf]
    exact hAex
  · rw [finite_halfCut_exterior hB0 hBf]
    exact hBex

end IGBlueprint.Lib.N59_2
