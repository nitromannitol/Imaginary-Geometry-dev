import IGBlueprint.Lib.N59_2JoinedAccess
import IGBlueprint.Lib.N59_2CoverFarReal
import IGBlueprint.Lib.N4_1PhysicalRecordTrace
import IGBlueprint.S59SideData

set_option autoImplicit false
noncomputable section
open Set Filter Topology Complex
namespace IGBlueprint.Lib.N59_2

/-- The cover preserves the compactified closed upper half-plane away
from its singular initial seed. -/
theorem cover_out_mem_closure_half {u : ℂ} (hu : u∈H) {p : Sph}
    (hp : p∈closure half) (hp0 : p≠pt 0) : coverOut u p∈closure half := by
  induction p using OnePoint.rec with
  | infty => change coverOut u pole∈closure half; rw [coverOut_pole hu]; exact N4_5.pole_mem_closure_half
  | coe z =>
    have hz : 0≤z.im := N1_1.mem_closure_half hp
    rcases eq_or_lt_of_le hz with h|h
    · have he : z=(z.re:ℂ) := by apply Complex.ext <;> simp [←h]
      have hreal : z.re≠0 := fun h0 => hp0 (by change pt z=pt 0; rw [he,h0]; simp)
      change coverOut u (pt z)∈closure half
      rw [he,show pt (z.re:ℂ)=realPt z.re from rfl]
      exact frontier_subset_closure (coverOut_real_boundary hu hreal)
    · exact subset_closure (cover_out_mem_half hu h)

/-- The actual joined-word continuation is contained in an injective
cover neighborhood. Its interior visits lie in both unbounded
exteriors, with the corresponding physical cover coordinate. -/
theorem joined_exterior_data {u : ℂ} (hu : u∈H) {A B Y : Curve}
    (hj :
      let P := coverOut u
      let T := Y.map P
      A.liftedStem u ∧ (A.map P).commonIncoming B 1 1 ∧
        B.start ∈ frontier half ∧ B.finish = T.start ∧
        T.Simple ∧ T.finish = pole ∧ T.trace ∩ B.trace = {B.finish} ∧
        pt (-u⁻¹) ∉ T.trace ∧ Y.Simple ∧ Y.trace ⊆ closure half ∧
        Y.start = A.finish ∧ Y.finish = pole ∧ ContinuousOn P Y.trace ∧
        Y.trace ∩ A.trace = {A.finish}) (hb : B.exposedTip) :
    ∃ N : Set Sph,IsOpen N ∧ Y.trace⊆N ∧ pt 0∉N ∧ InjOn (coverOut u) N ∧
      ∀ t∈Ioo (0:ℝ) 1,Y.run t∈half →
        value (Y.run t)∈H\InteractingSLE.fillH (A.halfCut.track 1) ∧
        localCoord (coverOut u) (value (Y.run t))∈H\InteractingSLE.fillH (B.halfCut.track 1) := by
  let P := coverOut u
  let T := Y.map P
  obtain ⟨ha,hcommon,hBstart,hjoint,hT,hTPole,hTB,hseed,hY,hYtrace,hYstart,hYPole,hPc,hYA⟩ := hj
  obtain ⟨N,hN,hYN,hN0,hNi⟩ := joined_cover_injective_neighborhood hu ha hY hT hPc hYA
  have hYcomp : IsCompact Y.trace := isCompact_Icc.image_of_continuousOn (N1_2.continuousOn_run Y)
  have hTtrace : T.trace=P '' Y.trace := N4_1.trace_map_compact hYcomp subset_rfl hPc
  have hTstart : T.start=P Y.start := by
    rw [show T=Curve.ofRaw (N17_2Chart.comp P Y.rep hPc (fun u => N17_2Chart.rep_mem_trace Y u)) from N17_2Chart.map_eq hYcomp subset_rfl hPc,N4_3Rep.start_ofRaw]
    exact congrArg P (N1_2.run_eq_rep Y 0).symm
  have hTcl : T.trace⊆closure half := by
    rw [hTtrace]
    rintro _ ⟨p,hp,rfl⟩
    exact cover_out_mem_closure_half hu (hYtrace hp) (fun h => hN0 (h ▸ hYN hp))
  refine ⟨N,hN,hYN,hN0,hNi,?_⟩
  intro s hs hsH
  have hYAex := joined_continuation_exterior ha.2.2.1 hY hYstart hYPole hYtrace hYA hs hsH
  have hsY : Y.run s∈Y.trace := ⟨s,Ioo_subset_Icc_self hs,rfl⟩
  have hsfin : Y.run s≠pole := by obtain ⟨z,hz,he⟩ := hsH; rw [←he]; exact OnePoint.coe_ne_infty z
  have hsP : P (Y.run s)∈half := by
    rw [←N4_5.pt_value' hsfin]
    exact cover_out_mem_half hu hYAex.1
  have hsT : P (Y.run s)∈T.trace := by rw [hTtrace]; exact ⟨_,hsY,rfl⟩
  obtain ⟨t,ht,he⟩ := hsT
  have ht0 : 0<t := by
    refine lt_of_le_of_ne ht.1 ?_
    intro ht'
    rw [←ht',show T.run 0=T.start from rfl,hTstart] at he
    have h0 := hNi (hYN (show Y.start∈Y.trace from ⟨0,unitInterval.zero_mem,rfl⟩)) (hYN hsY) he
    exact hs.1.ne' ((hY (Ioo_subset_Icc_self hs) unitInterval.zero_mem h0.symm))
  have ht1 : t<1 := by
    refine lt_of_le_of_ne ht.2 ?_
    intro h
    rw [h,show T.run 1=T.finish from rfl,hTPole] at he
    have hh : pole∈half := he.symm ▸ hsP
    obtain ⟨z,hz,heq⟩ := hh
    exact OnePoint.coe_ne_infty z heq
  have hTex := joined_continuation_exterior hb hT hjoint.symm hTPole hTcl hTB ⟨ht0,ht1⟩ (he.symm ▸ hsP)
  refine ⟨hYAex,?_⟩
  change value (P (pt (value (Y.run s))))∈H\InteractingSLE.fillH (B.halfCut.track 1)
  rw [N4_5.pt_value' hsfin,←he]
  exact hTex

end IGBlueprint.Lib.N59_2
