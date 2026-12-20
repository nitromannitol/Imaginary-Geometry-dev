import IGBlueprint.Lib.N59_2ComparisonDomain
import IGBlueprint.Lib.N59_2TranslatedContinuation
import IGBlueprint.Lib.N59_2ParametricArc
import IGBlueprint.Lib.N59_2JoinedExteriorData
import IGBlueprint.Lib.N59_2JoinedComparison

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric Complex Function
namespace IGBlueprint.Lib.N59_2
open InteractingSLE QuantumZipper

/-- A translated finite segment of the actual continuation gives a
simple source arc from the near-tip collar to arbitrarily far out. -/
theorem joined_middle_arc {A B Y : Curve} {u : ℂ} (hu : u∈H)
    (hA0 : ∃ t : ℝ,A.start=realPt t) (hB0 : ∃ t : ℝ,B.start=realPt t)
    (ha : A.freshChart A.driver) (hb : B.exposedTip)
    (hj :
      let P := coverOut u
      let T := Y.map P
      A.liftedStem u ∧ (A.map P).commonIncoming B 1 1 ∧
        B.start ∈ frontier half ∧ B.finish = T.start ∧
        T.Simple ∧ T.finish = pole ∧ T.trace ∩ B.trace = {B.finish} ∧
        pt (-u⁻¹) ∉ T.trace ∧ Y.Simple ∧ Y.trace ⊆ closure half ∧
        Y.start = A.finish ∧ Y.finish = pole ∧ ContinuousOn P Y.trace ∧
        Y.trace ∩ A.trace = {A.finish}) {N : Set Sph} (hN : IsOpen N) (hYN : Y.trace⊆N)
    (hN0 : pt 0∉N) (hNi : InjOn (coverOut u) N)
    (hpair : ∀ t∈Ioo (0:ℝ) 1,Y.run t∈half →
      value (Y.run t)∈H\fillH (A.halfCut.track 1) ∧
      localCoord (coverOut u) (value (Y.run t))∈H\fillH (B.halfCut.track 1))
    {ε R : ℝ} (hε : 0<ε) :
    ∃ C : Curve,∃ p q : ℂ,C.Simple ∧ C.start=pt p ∧ C.finish=pt q ∧
      p∈ball (A.driver:ℂ) ε∩H ∧ q∈H ∧ R<‖q‖ ∧ C.trace⊆pt '' joinedSourceDomain A B u N := by
  let P := coverOut u
  let S := localCoord P
  let V := joinedPhysicalDomain A B u N
  let U := joinedSourceDomain A B u N
  let g := A.halfCut.g 1
  let w := value ∘ Y.run
  obtain ⟨hstem,hcommon,hBstart,hjoint,hT,hTPole,hTB,hseed,hY,hYtrace,hYstart,hYPole,hPc,hYA⟩ := hj
  have hAf := ha.1.1
  have hBf := hb.1
  have hg := finite_halfCut_mapOut hA0 hAf
  have hExA := finite_halfCut_exterior hA0 hAf
  have hExB := finite_halfCut_exterior hB0 hBf
  obtain ⟨hVo,hUo,hfb,hgm,hGd,hGi,hGm,hGE,hLift⟩ := joined_comparison_domain hu hA0 hB0 hAf hBf hN hNi
  have hgC : ContinuousOn g (A.halfCut.exterior 1) := by rw [hExA]; exact hg.1.1.continuousOn
  have hgI : InjOn g (A.halfCut.exterior 1) := by rw [hExA]; exact hg.1.2.injOn
  have hAclosed : IsClosed A.trace := (isCompact_Icc.image_of_continuousOn (N1_2.continuousOn_run A)).isClosed
  have hBclosed : IsClosed B.trace := (isCompact_Icc.image_of_continuousOn (N1_2.continuousOn_run B)).isClosed
  have hAc : IsCompact (A.halfCut.track 1) := by
    rw [halfCut_track_trace]
    exact hAclosed.isCompact.image_of_continuousOn (fun p hp => (N4_5.continuousAt_value (fun h => (hAf hp).2 (by simp [h]))).continuousWithinAt)
  have hBc : IsCompact (B.halfCut.track 1) := by
    rw [halfCut_track_trace]
    exact hBclosed.isCompact.image_of_continuousOn (fun p hp => (N4_5.continuousAt_value (fun h => (hBf hp).2 (by simp [h]))).continuousWithinAt)
  let O := pt ⁻¹' (N\A.trace)∩(P ∘ pt) ⁻¹' (B.trace)ᶜ
  have hOo : IsOpen O := by
    have hO₁ : IsOpen (pt ⁻¹' (N\A.trace)) := (show IsOpen (N\A.trace) from IsOpen.inter hN hAclosed.isOpen_compl).preimage OnePoint.continuous_coe
    have hc : ContinuousOn (P ∘ pt) (pt ⁻¹' (N\A.trace)) := by
      intro z hz
      exact ((coverOut_continuousAt hu (fun h => hN0 (h ▸ hz.1))).comp OnePoint.continuous_coe.continuousAt).continuousWithinAt
    exact hc.isOpen_inter_preimage hO₁ hBclosed.isOpen_compl
  let Q := V∩g ⁻¹' ball (A.driver:ℂ) ε
  have hQ : IsOpen Q := (hgC.mono (fun z hz => hz.1.1)).isOpen_inter_preimage hVo isOpen_ball
  have hY0 : Y.run 0∈half := by change Y.start∈half; rw [hYstart]; exact ha.1.2.1
  have hY0fin : Y.run 0≠pole := by obtain ⟨z,hz,he⟩ := hY0; rw [←he]; exact OnePoint.coe_ne_infty _
  have hw0 : Tendsto w (𝓝[>] (0:ℝ)) (𝓝 (value A.finish)) := by
    rw [←hYstart]
    exact ((N4_5.continuousAt_value hY0fin).comp (N17_2Window.continuous_run Y).continuousAt).tendsto.mono_left nhdsWithin_le_nhds
  have hYnear : ∀ᶠ t in 𝓝[>] (0:ℝ),Y.run t∈half ∧ t∈Ioo 0 1 := by
    filter_upwards [nhdsWithin_le_nhds ((N17_2Window.continuous_run Y).continuousAt.eventually_mem (N1_1.isOpen_half.mem_nhds hY0)),nhdsWithin_le_nhds (Iio_mem_nhds zero_lt_one),self_mem_nhdsWithin (s:=Ioi (0:ℝ))] with t htH ht1 ht0
    exact ⟨htH,ht0,ht1⟩
  have hWex : ∀ᶠ t in 𝓝[>] (0:ℝ),w t∈A.halfCut.exterior 1 := hYnear.mono fun t ht => by rw [hExA]; exact (hpair t ht.2 ht.1).1
  have hgw : Tendsto (g ∘ w) (𝓝[>] (0:ℝ)) (𝓝 (A.driver:ℂ)) :=
    (fresh_hydro_approach hA0 ha).comp (tendsto_nhdsWithin_iff.2 ⟨hw0,hWex⟩)
  have hQnear : ∀ᶠ t in 𝓝[>] (0:ℝ),w t∈Q ∧ t∈Ioo 0 1 := by
    filter_upwards [hYnear,hgw.eventually (ball_mem_nhds _ hε)] with t ht hgt
    have hfin : Y.run t≠pole := by obtain ⟨z,hz,he⟩ := ht.1; rw [←he]; exact OnePoint.coe_ne_infty _
    have hex := hpair t ht.2 ht.1
    refine ⟨⟨⟨⟨hExA.symm ▸ hex.1,?_⟩,hExB.symm ▸ hex.2⟩,hgt⟩,ht.2⟩
    change pt (value (Y.run t))∈N
    rw [N4_5.pt_value' hfin]
    exact hYN ⟨t,Ioo_subset_Icc_self ht.2,rfl⟩
  obtain ⟨s,hsQ,hs⟩ := hQnear.exists
  have hNorm := hg.2.eventually (ball_mem_nhds (0:ℂ) zero_lt_one)
  obtain ⟨D,hD,W,hW,hDW⟩ := mem_inf_iff_superset.1 hNorm
  rw [Metric.cobounded_eq_cocompact] at hD
  obtain ⟨K,hK⟩ := Metric.closedBall_compl_subset_of_mem_cocompact hD (0:ℂ)
  let L := max (K+1) (R+2)+1
  have hFar : ∀ᶠ t in 𝓝[<] (1:ℝ),Y.run t∉pt '' closedBall (0:ℂ) L ∧ s<t ∧ t<1 := by
    have hc : IsCompact (pt '' closedBall (0:ℂ) L) := (isCompact_closedBall _ _).image OnePoint.continuous_coe
    have h1 : Y.run 1∉pt '' closedBall (0:ℂ) L := by
      rw [show Y.run 1=Y.finish from rfl,hYPole]
      rintro ⟨z,hz,he⟩; exact OnePoint.coe_ne_infty z he
    filter_upwards [nhdsWithin_le_nhds ((N17_2Window.continuous_run Y).continuousAt.eventually_mem (hc.isClosed.isOpen_compl.mem_nhds h1)),nhdsWithin_le_nhds (Ioi_mem_nhds hs.2),self_mem_nhdsWithin (s:=Iio (1:ℝ))] with t ht hst ht1
    exact ⟨ht,hst,ht1⟩
  obtain ⟨t,htFar,hst,ht1⟩ := hFar.exists
  have hvI (v : ℝ) (hv : v∈Icc s t) : v∈Ioo 0 1 := ⟨hs.1.trans_le hv.1,hv.2.trans_lt ht1⟩
  have hvfin (v : ℝ) (hv : v∈Icc s t) : Y.run v≠pole := by
    intro h
    exact (hvI v hv).2.ne (hY (Ioo_subset_Icc_self (hvI v hv)) unitInterval.one_mem (h.trans hYPole.symm))
  have hwC : ContinuousOn w (Icc s t) := fun v hv => ((N4_5.continuousAt_value (hvfin v hv)).comp (N17_2Window.continuous_run Y).continuousAt).continuousWithinAt
  have hwI : InjOn w (Icc s t) := by
    intro v hv v' hv' he
    apply hY (Ioo_subset_Icc_self (hvI v hv)) (Ioo_subset_Icc_self (hvI v' hv'))
    rw [←N4_5.pt_value' (hvfin v hv),←N4_5.pt_value' (hvfin v' hv')]
    exact congrArg pt he
  have hTtrace : (Y.map P).trace=P '' Y.trace := N4_1.trace_map_compact
    (isCompact_Icc.image_of_continuousOn (N1_2.continuousOn_run Y)) subset_rfl hPc
  have hYno (v : ℝ) (hv : v∈Icc s t) : Y.run v∉A.trace := by
    intro h
    have hh : Y.run v∈Y.trace∩A.trace := ⟨⟨v,Ioo_subset_Icc_self (hvI v hv),rfl⟩,h⟩
    rw [hYA] at hh
    exact (hvI v hv).1.ne' (hY (Ioo_subset_Icc_self (hvI v hv)) unitInterval.zero_mem (hh.trans hYstart.symm))
  have hPtip : P Y.start=B.finish := by
    rw [hjoint]
    rw [show Y.map P=Curve.ofRaw (N17_2Chart.comp P Y.rep hPc (fun u => N17_2Chart.rep_mem_trace Y u)) from
      N17_2Chart.map_eq (isCompact_Icc.image_of_continuousOn (N1_2.continuousOn_run Y)) subset_rfl hPc,N4_3Rep.start_ofRaw]
    exact congrArg P (N1_2.run_eq_rep Y 0)
  have hwO : MapsTo w (Icc s t) O := by
    intro v hv
    have hev := N4_5.pt_value' (hvfin v hv)
    have hvY : Y.run v∈Y.trace := ⟨v,Ioo_subset_Icc_self (hvI v hv),rfl⟩
    change (pt (value (Y.run v))∈N\A.trace) ∧ P (pt (value (Y.run v)))∉B.trace
    rw [hev]
    refine ⟨⟨hYN hvY,hYno v hv⟩,?_⟩
    intro h
    have hh : P (Y.run v)∈(Y.map P).trace∩B.trace := ⟨hTtrace.symm ▸ ⟨_,hvY,rfl⟩,h⟩
    rw [hTB] at hh
    have he := hNi (hYN hvY) (hYN ⟨0,unitInterval.zero_mem,rfl⟩) (hh.trans hPtip.symm)
    exact (hvI v hv).1.ne' (hY (Ioo_subset_Icc_self (hvI v hv)) unitInterval.zero_mem he)
  have hwH : MapsTo w (Icc s t) Hbar := by
    intro v hv
    apply N1_1.mem_closure_half
    change pt (value (Y.run v))∈closure half
    rw [N4_5.pt_value' (hvfin v hv)]
    exact hYtrace ⟨v,Ioo_subset_Icc_self (hvI v hv),rfl⟩
  obtain ⟨δ,hδ,hδ1,htrans,hstart⟩ := translate_continuation_into_half hwC hst.le hwH hOo hQ hwO hsQ
  let w' (v : ℝ) := w v+(δ:ℂ)*I
  let D' := w' '' Icc s t
  have hw'c : ContinuousOn w' (Icc s t) := hwC.add continuousOn_const
  have hD'c : IsPreconnected D' := isPreconnected_Icc.image _ hw'c
  have hD'OH : D'⊆O∩H := image_subset_iff.2 htrans
  have hD'A : D'⊆H\A.halfCut.track 1 := by
    intro z hz
    refine ⟨(hD'OH hz).2,?_⟩
    intro h
    exact (hD'OH hz).1.1.2 ((pt_mem_trace_iff_track hAf z).2 h)
  have hSD' : MapsTo S D' H := by
    intro z hz
    obtain ⟨v,hv,he⟩ := cover_out_mem_half hu (hD'OH hz).2
    change value (coverOut u (pt z))∈H
    rw [←he]; exact hv
  have hSc : ContinuousOn S H := (cover_out_lift hu).2 |> fun h => (show DifferentiableOn ℂ S H from fun z hz => (differentiableAt_of_deriv_ne_zero (h z hz).1).differentiableWithinAt).continuousOn
  have hSD'B : S '' D'⊆H\B.halfCut.track 1 := by
    rintro _ ⟨z,hz,rfl⟩
    refine ⟨hSD' hz,?_⟩
    intro h
    have hfin : P (pt z)≠pole := by obtain ⟨v,hv,he⟩ := cover_out_mem_half hu (hD'OH hz).2; change coverOut u (pt z)≠pole; rw [←he]; exact OnePoint.coe_ne_infty _
    have h' := (pt_mem_trace_iff_track hBf (S z)).2 h
    change pt (value (P (pt z)))∈B.trace at h'
    rw [N4_5.pt_value' hfin] at h'
    exact (hD'OH hz).1.2 h'
  have hstartD : w' s∈D' := ⟨s,⟨le_rfl,hst.le⟩,rfl⟩
  have hAex : D'⊆H\fillH (A.halfCut.track 1) := connected_subset_exterior hAc.isClosed hD'c hD'A hstartD (hExA ▸ hstart.1.1.1)
  have hBex : S '' D'⊆H\fillH (B.halfCut.track 1) := connected_subset_exterior hBc.isClosed
    (hD'c.image _ (hSc.mono (fun z hz => (hD'OH hz).2))) hSD'B (mem_image_of_mem _ hstartD) (hExB ▸ hstart.1.2)
  have hD'V : D'⊆V := fun z hz => ⟨⟨hExA.symm ▸ hAex hz,(hD'OH hz).1.1.1⟩,hExB.symm ▸ hBex (mem_image_of_mem _ hz)⟩
  let k := pt ∘ g ∘ w'
  have hkc : ContinuousOn k (Icc s t) := OnePoint.continuous_coe.continuousOn.comp
    (hgC.comp hw'c (fun v hv => (hD'V (mem_image_of_mem _ hv)).1.1)) (mapsTo_univ _ _)
  have hki : InjOn k (Icc s t) := by
    intro v hv v' hv' he
    apply hwI hv hv'
    exact add_right_cancel (hgI (hD'V (mem_image_of_mem _ hv)).1.1 (hD'V (mem_image_of_mem _ hv')).1.1 (OnePoint.coe_injective he))
  obtain ⟨C,hC,hCs,hCf,hCt⟩ := exists_curve_of_parametric_arc hst hkc hki
  have htNorm : L<‖w t‖ := by
    by_contra! h
    exact htFar ⟨w t,by simpa [mem_closedBall,dist_zero_right] using h,N4_5.pt_value' (hvfin t ⟨hst.le,le_rfl⟩)⟩
  have htFar' : max K (R+1)<‖w' t‖ := translated_far_endpoint hδ.le hδ1 (by rw [←max_add_add_right,show R+1+1=R+2 by ring]; dsimp [L] at htNorm; linarith)
  have htEx := hAex (show w' t∈D' from ⟨t,⟨hst.le,le_rfl⟩,rfl⟩)
  have htG := hDW ⟨hK (by rw [mem_compl_iff,mem_closedBall,dist_zero_right,not_le]; exact (le_max_left K (R+1)).trans_lt htFar'),mem_principal.1 hW htEx⟩
  have htGfar : R<‖g (w' t)‖ := by
    have hh := norm_sub_norm_le (w' t) (g (w' t))
    rw [norm_sub_rev] at hh
    change dist (g (w' t)-w' t) 0<1 at htG
    rw [dist_zero_right] at htG
    linarith [(le_max_right K (R+1)).trans_lt htFar']
  refine ⟨C,g (w' s),g (w' t),hC,hCs,hCf,⟨hstart.2,(hgm hstart.1).1⟩,(hgm (hD'V ⟨t,⟨hst.le,le_rfl⟩,rfl⟩)).1,htGfar,?_⟩
  rw [hCt]
  exact fun z ⟨v,hv,he⟩ => ⟨g (w' v),hgm (hD'V (mem_image_of_mem _ hv)),he⟩

end IGBlueprint.Lib.N59_2
