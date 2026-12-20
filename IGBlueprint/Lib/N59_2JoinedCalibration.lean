import IGBlueprint.Lib.N59_2TipComparisonDomain
import IGBlueprint.Lib.N59_2FarDomain
import IGBlueprint.Lib.N59_2MiddleArc
import IGBlueprint.Lib.N59_2FarComparison
import IGBlueprint.Lib.N59_2FarConnector
import IGBlueprint.Lib.N59_2CrosscutTrim
import IGBlueprint.Lib.N59_2ComparisonCrosscut
import IGBlueprint.Lib.N59_2ReadReflectedTransition

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric Complex Function
namespace IGBlueprint.Lib.N59_2

/-- The actual joined word selects a common unbounded exterior
comparison, whose literal derivative argument is calibrated by its
positive far real access. Hence the two actual fresh-tip field
readings agree for every boundary test profile. -/
theorem joined_word_calibrated {A B Y : Curve} {u : ℂ} (hu : u∈H)
    (hj :
      let P := coverOut u
      let T := Y.map P
      A.liftedStem u ∧ (A.map P).commonIncoming B 1 1 ∧
        B.start ∈ frontier half ∧ B.finish = T.start ∧
        T.Simple ∧ T.finish = pole ∧ T.trace ∩ B.trace = {B.finish} ∧
        pt (-u⁻¹) ∉ T.trace ∧ Y.Simple ∧ Y.trace ⊆ closure half ∧
        Y.start = A.finish ∧ Y.finish = pole ∧ ContinuousOn P Y.trace ∧
        Y.trace ∩ A.trace = {A.finish}) {k : ℝ} {h : HField} {b : Side→ℝ}
    (hbRead : B.trueRead k h b) : A.coverRead k u h b := by
  let P := coverOut u
  let x := A.driver
  let y := B.driver
  have hb : B.freshChart B.driver := hbRead.1
  obtain ⟨ha,G,ε,hε,hG0,hGd,hGref,hGm,hGi,hGE,d,hd,hGder⟩ := joined_word_local_comparison hu hj hb
  obtain ⟨N,hN,hYN,hN0,hNi,hpair⟩ := joined_exterior_data hu hj hb.1
  have hjcopy := hj
  obtain ⟨hstem,hcommon,hBstart,hjoint,hT,hTPole,hTB,hseed,hY,hYtrace,hYstart,hYPole,hPc,hYA⟩ := hjcopy
  have hA0 : ∃ t : ℝ,A.start=realPt t := ⟨0,hstem.2.1⟩
  have hA := ha.1.1
  have hB := hb.1.1
  have hBstartfin : B.start≠pole := fun he => (hB (show B.start∈B.trace from ⟨0,unitInterval.zero_mem,rfl⟩)).2 (by simp [he])
  obtain ⟨b₀,hb₀⟩ := (N17_2Far.frontier_half_cases hBstart).resolve_left hBstartfin
  have hB0 : ∃ t : ℝ,B.start=realPt t := ⟨b₀,hb₀⟩
  have hTipN : A.finish∈N := by
    rw [←hYstart]
    exact hYN ⟨0,unitInterval.zero_mem,rfl⟩
  have hNPole : pole∈N := by
    rw [←hYPole]
    exact hYN ⟨1,unitInterval.one_mem,rfl⟩
  let U := joinedSourceDomain A B u N
  let J := joinedHydroComparison A B u
  let α := fun z => coverArgument (localCoord A.hydroChart z)+A.hydroArg z-B.hydroArg (J z)
  obtain ⟨hVo,hUo,hfb,hgm,hJd,hJi,hJm,hJE,hLift⟩ := joined_comparison_domain hu hA0 hB0 hA hB hN hNi
  obtain ⟨r,hr,hrε,hUR,hGJ⟩ := joined_tip_comparison_in_domain hu hA0 hB0 ha hb hN hTipN hε hGm hGE
  obtain ⟨R,hR,hRV,hRU⟩ := joined_far_domains hu hA0 hB0 hA hB hN hNPole
  let M := max R (|x|+r+1)
  have hM : 0<M := hR.trans_le (le_max_left _ _)
  have hfar (z : ℂ) (hz : z∈H) (hzM : M<‖z‖) : z∈U := hRU z hz ((le_max_left _ _).trans_lt hzM)
  obtain ⟨C,p,w,hC,hC0,hC1,hp,hw,hwM,hCU⟩ := joined_middle_arc hu hA0 hB0 ha hb.1 hj hN hYN hN0 hNi hpair hr (R:=M)
  let X := max (max x M) w.re
  obtain ⟨q,v,hq,hv,δ,hδ,T,hUT,hT0,hTd,hTref,hTm,hTi,hTJ,⟨e,he,hTder⟩,hfar0⟩ := joined_far_comparison hu hA0 hB0 hA hB hN hN0 hNPole hNi X y
  have hxq : x<q := ((le_max_left x M).trans (le_max_left _ _)).trans_lt hq
  have hMq : M<q := ((le_max_right x M).trans (le_max_left _ _)).trans_lt hq
  have hwq : w.re<q := (le_max_right _ _).trans_lt hq
  obtain ⟨D,hD,hD0,hD1,hDU,hDfar⟩ := exists_far_connector hM hfar hw hwM hMq hwq
  have hxp : (x:ℂ)≠p := by intro h; have hh := congrArg Complex.im h; exact (show 0<p.im from hp.2).ne' (by simpa using hh.symm)
  obtain ⟨L,hL,hL0,hL1,hLt⟩ := exists_straight_segment_curve hxp
  have hLball : L.trace⊆pt '' ball (x:ℂ) r := by
    rw [hLt]
    rintro _ ⟨t,ht,rfl⟩
    refine ⟨_,?_,rfl⟩
    rw [mem_ball,dist_eq_norm,show (x:ℂ)+(t:ℂ)*(p-(x:ℂ))-(x:ℂ)=(t:ℂ)*(p-(x:ℂ)) by ring,
      norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg ht.1]
    have hpb := hp.1
    rw [mem_ball,dist_eq_norm] at hpb
    exact (mul_le_of_le_one_left (norm_nonneg _) ht.2).trans_lt hpb
  have hLU : L.trace⊆pt '' U∪{realPt x} := by
    intro z hz
    have hzt : z∈(fun t : ℝ => pt ((x:ℂ)+(t:ℂ)*(p-(x:ℂ)))) '' Icc 0 1 := hLt ▸ hz
    obtain ⟨t,ht,heq⟩ := hzt
    by_cases ht0 : t=0
    · right
      rw [←heq,ht0]
      simp [realPt]
    · left
      obtain ⟨a,ha',hea⟩ := hLball hz
      have ha0 : a=(x:ℂ)+(t:ℂ)*(p-(x:ℂ)) := OnePoint.coe_injective (hea.trans heq.symm)
      have haH : a∈H := by
        rw [ha0]
        change 0<((x:ℂ)+(t:ℂ)*(p-(x:ℂ))).im
        simpa [Complex.add_im,Complex.mul_im,Complex.sub_im] using mul_pos (lt_of_le_of_ne ht.1 (Ne.symm ht0)) (show 0<p.im from hp.2)
      exact ⟨a,hUR ⟨ha',haH⟩,hea⟩
  have hLD : Disjoint L.trace D.trace := by
    apply disjoint_left.2
    intro z hzL hzD
    obtain ⟨a,ha,hae⟩ := hLball hzL
    obtain ⟨b,hb,hbe⟩ := hDfar hzD
    have hab := OnePoint.coe_injective (hae.trans hbe.symm)
    rw [←hab] at hb
    have hna := norm_sub_norm_le a (x:ℂ)
    rw [mem_ball,dist_eq_norm] at ha
    rw [Complex.norm_real,Real.norm_eq_abs] at hna
    exact (show ¬M<‖a‖ from by dsimp [M]; linarith [le_max_right R (|x|+r+1)]) hb
  obtain ⟨K,hK,hK0,hK1,hKU⟩ := crosscut_of_three_pieces (show U⊆H from inter_subset_left)
    hL hC hD (show L.start=realPt x from hL0) hD1 (hL1.trans hC0.symm) (hC1.trans hD0.symm) hLD hLU hCU hDU
  obtain ⟨s,hs,hsr,hzero⟩ := comparison_crosscut_zero hUo (show U⊆H from inter_subset_left)
    hJd hJi hJm hLift hxq hv hr hδ (hGd.mono (ball_subset_ball hrε)) hTd
    (fun z hz => hGref z (ball_subset_ball hrε hz)) hTref hG0 hT0 hUR hUT hGJ hTJ hfar0 hK hK0 hK1 hKU
  let e := fun z => -chi k*(coverArgument (localCoord A.hydroChart z)+A.hydroArg z-B.hydroArg (G z))
  have hsub : ball (x:ℂ) s∩H⊆ball (x:ℂ) r∩H := inter_subset_inter_left _ (ball_subset_ball hsr)
  have hL := cover_chart_lift_finite hu hA0 hA
  have hEc : ContinuousOn e (ball (x:ℂ) s∩H) := by
    have hEq : EqOn e (fun z => -chi k*α z) (ball (x:ℂ) s∩H) := by intro z hz; dsimp [e,α]; rw [hGJ (hsub hz)]
    exact (continuousOn_const.mul (hLift.1.mono (hsub.trans hUR))).congr hEq
  have hEeq : ∀ z∈ball (x:ℂ) s∩H,
      -chi k*(coverArgument (localCoord A.hydroChart z)+A.hydroArg z)=
      -chi k*((0:ℂ→ℝ) (localCoord B.hydroChart (G z))+B.hydroArg (G z))+e z := by
    intro z hz
    dsimp [e]
    simp <;> ring
  have hElim (t : ℝ) (ht : t∈Ioo (x-s) (x+s)) : Tendsto e (𝓝[H] (t:ℂ)) (𝓝 (0:ℝ)) := by
    have htB : (t:ℂ)∈ball (x:ℂ) s := by
      rw [mem_ball,dist_eq_norm,←Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,abs_lt]
      constructor <;> linarith [ht.1,ht.2]
    have hlim := (hzero t htB).const_mul (-chi k)
    rw [mul_zero] at hlim
    apply hlim.congr'
    filter_upwards [mem_nhdsWithin_of_mem_nhds (isOpen_ball.mem_nhds htB),self_mem_nhdsWithin] with z hz hzH
    have hEq : G z=J z := hGJ (hsub ⟨hz,hzH⟩)
    simp [e,hEq,J]
  have hread := readsAtTip_reflected_transfer (A:=B) (B:=A) (P:=id) (Q:=coverOut u) (α:=0) (β:=coverArgument)
    hbRead ha hs (hGd.mono (ball_subset_ball (hsr.trans hrε))) (fun z hz => hGref z (ball_subset_ball (hsr.trans hrε) hz))
    (hGm.mono_left (hsub.trans (inter_subset_inter_left _ (ball_subset_ball hrε)))) hG0 hd hGder
    (hGE.mono (hsub.trans (inter_subset_inter_left _ (ball_subset_ball hrε)))) hL hEc hEeq hElim
  simpa [Curve.coverRead] using hread

end IGBlueprint.Lib.N59_2
