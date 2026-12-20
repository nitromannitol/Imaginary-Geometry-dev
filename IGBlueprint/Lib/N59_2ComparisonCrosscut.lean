import IGBlueprint.Lib.N59_2CrosscutComponent
import IGBlueprint.Lib.N59_2CrosscutCalibration
import IGBlueprint.Lib.N59_2RegularUpperCollar
import IGBlueprint.Lib.N59_2MappedCrosscut
import IGBlueprint.Lib.N59_2LocalBoundaryTurn

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric Complex Function
open ComplexConjugate
namespace IGBlueprint.Lib.N59_2

/-- A connected actual comparison corridor with two reflected endpoint
collars calibrates its literal lift to zero at the near endpoint when
its far endpoint has a zero lift and the endpoints have the same order. -/
theorem comparison_crosscut_zero {O : Set ℂ} (hO : IsOpen O) (hOH : O⊆H)
    {G L R : ℂ→ℂ} {a : ℂ→ℝ} (hG : DifferentiableOn ℂ G O) (hGi : InjOn G O)
    (hGm : MapsTo G O H) (hLift : Lift O G a)
    {x y p q ε δ : ℝ} (hxy : x<y) (hpq : p<q)
    (hε : 0<ε) (hδ : 0<δ)
    (hL : DifferentiableOn ℂ L (ball (x:ℂ) ε)) (hR : DifferentiableOn ℂ R (ball (y:ℂ) δ))
    (hLr : ∀ z∈ball (x:ℂ) ε,L (conj z)=conj (L z))
    (hRr : ∀ z∈ball (y:ℂ) δ,R (conj z)=conj (R z))
    (hL0 : L x=(p:ℂ)) (hR0 : R y=(q:ℂ))
    (hOL : ball (x:ℂ) ε∩H⊆O) (hOR : ball (y:ℂ) δ∩H⊆O)
    (hLE : EqOn L G (ball (x:ℂ) ε∩H)) (hRE : EqOn R G (ball (y:ℂ) δ∩H))
    (hfar : Tendsto a (𝓝[H] (y:ℂ)) (𝓝 0))
    {C : Curve} (hC : Crosscut half C) (hC0 : C.start=realPt x) (hC1 : C.finish=realPt y)
    (hCin : C.openTrace⊆pt '' O) :
    ∃ r>0, r≤ε ∧ ∀ t : ℝ,(t:ℂ)∈ball (x:ℂ) r → Tendsto a (𝓝[H] (t:ℂ)) (𝓝 0) := by
  classical
  let b := min (min ε δ) ((y-x)/3)
  have hb : 0<b := lt_min (lt_min hε hδ) (by linarith)
  have hbε : b≤ε := (min_le_left _ _).trans (min_le_left _ _)
  have hbδ : b≤δ := (min_le_left _ _).trans (min_le_right _ _)
  have hbxy : b≤(y-x)/3 := min_le_right _ _
  have hsubL : ball (x:ℂ) b⊆ball (x:ℂ) ε := ball_subset_ball hbε
  have hsubR : ball (y:ℂ) b⊆ball (y:ℂ) δ := ball_subset_ball hbδ
  have hdis (z : ℂ) (hz : z∈ball (y:ℂ) b) : z∉ball (x:ℂ) b := by
    intro hh
    have ht := dist_triangle (x:ℂ) z (y:ℂ)
    rw [dist_comm (x:ℂ) z] at ht
    have hxyd : dist (x:ℂ) (y:ℂ)=y-x := by rw [dist_eq_norm,←Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,abs_of_neg (sub_neg.2 hxy)]; ring
    rw [hxyd] at ht
    exact (show ¬ y-x<2*b from by linarith) (lt_of_le_of_lt ht (by linarith [mem_ball.1 hh,mem_ball.1 hz]))
  have hOL' := (inter_subset_inter_left H hsubL).trans hOL
  have hOR' := (inter_subset_inter_left H hsubR).trans hOR
  obtain ⟨U,hU,hUO,hCU,hUL,hUR⟩ := crosscut_component_with_collars hO hOH hC0 hC1 hb hb hOL' hOR' hCin
  let F : SphereMap := fun z => pt (if value z∈H then G (value z) else if value z∈ball (x:ℂ) b then L (value z) else R (value z))
  have hFG (z : ℂ) (hz : z∈H) : F (pt z)=pt (G z) := by
    change pt (if z∈H then G z else if z∈ball (x:ℂ) b then L z else R z)=pt (G z)
    rw [if_pos hz]
  have hFL (z : ℂ) (hz : z∈ball (x:ℂ) b∩QuantumZipper.Hbar) : F (pt z)=pt (L z) := by
    by_cases h : z∈H
    · rw [hFG z h, hLE ⟨hsubL hz.1,h⟩]
    · change pt (if z∈H then G z else if z∈ball (x:ℂ) b then L z else R z)=pt (L z)
      rw [if_neg h,if_pos hz.1]
  have hFR (z : ℂ) (hz : z∈ball (y:ℂ) b∩QuantumZipper.Hbar) : F (pt z)=pt (R z) := by
    by_cases h : z∈H
    · rw [hFG z h,hRE ⟨hsubR hz.1,h⟩]
    · change pt (if z∈H then G z else if z∈ball (x:ℂ) b then L z else R z)=pt (R z)
      rw [if_neg h,if_neg (hdis z hz.1)]
  have hFc0 : F (realPt x)=realPt p := by change F (pt (x:ℂ))=_; rw [hFL _ ⟨mem_ball_self hb,by simp [QuantumZipper.Hbar]⟩,hL0]; rfl
  have hFc1 : F (realPt y)=realPt q := by change F (pt (y:ℂ))=_; rw [hFR _ ⟨mem_ball_self hb,by simp [QuantumZipper.Hbar]⟩,hR0]; rfl
  have hFcoord : EqOn (localCoord F) G U := fun z hz => congrArg value (hFG z (hOH (hUO hz)))
  have hFdiff : DifferentiableOn ℂ (localCoord F) U := (hG.mono hUO).congr hFcoord
  have hFI : InjOn F (pt '' U) := by
    rintro _ ⟨z,hz,rfl⟩ _ ⟨w,hw,rfl⟩ he
    rw [hFG z (hOH (hUO hz)),hFG w (hOH (hUO hw))] at he
    exact congrArg pt (hGi (hUO hz) (hUO hw) (OnePoint.coe_injective he))
  have hFH : MapsTo F (pt '' U) half := by
    rintro _ ⟨z,hz,rfl⟩
    rw [hFG z (hOH (hUO hz))]
    exact ⟨G z,hGm (hUO hz),rfl⟩
  have hLr' (z : ℂ) (hz : z∈ball (x:ℂ) b) (hz0 : z.im=0) : (L z).im=0 := by
    have hz' : conj z=z := by apply Complex.ext <;> simp [hz0]
    have hh := congrArg Complex.im (hLr z (hsubL hz))
    rw [hz',conj_im] at hh
    linarith
  have hRr' (z : ℂ) (hz : z∈ball (y:ℂ) b) (hz0 : z.im=0) : (R z).im=0 := by
    have hz' : conj z=z := by apply Complex.ext <;> simp [hz0]
    have hh := congrArg Complex.im (hRr z (hsubR hz))
    rw [hz',conj_im] at hh
    linarith
  have hLm : MapsTo L (ball (x:ℂ) b∩H) H := fun z hz => (hLE ⟨hsubL hz.1,hz.2⟩).symm ▸ hGm (hOL' hz)
  have hRm : MapsTo R (ball (y:ℂ) b∩H) H := fun z hz => (hRE ⟨hsubR hz.1,hz.2⟩).symm ▸ hGm (hOR' hz)
  have hLi : InjOn L (ball (x:ℂ) b∩H) := (hGi.mono hOL').congr (hLE.mono (inter_subset_inter_left _ hsubL)).symm
  have hRi : InjOn R (ball (y:ℂ) b∩H) := (hGi.mono hOR').congr (hRE.mono (inter_subset_inter_left _ hsubR)).symm
  obtain ⟨d,hd,hLd⟩ := N4_6PositiveReal.reflected_deriv_positive hb (hL.mono hsubL) hLr' hLm hLi
  obtain ⟨e,he_pos,hRd⟩ := N4_6PositiveReal.reflected_deriv_positive hb (hR.mono hsubR) hRr' hRm hRi
  have hcolL := upperCollar_of_reflected hb hUL (hL.mono hsubL) (fun z hz => hLr z (hsubL hz)) hLm hL0 hd hLd hFL
  have hcolR := upperCollar_of_reflected hb hUR (hR.mono hsubR) (fun z hz => hRr z (hsubR hz)) hRm hR0 he_pos hRd hFR
  have hCcases : C.trace⊆C.openTrace∪{realPt x,realPt y} := by
    rintro _ ⟨t,ht,rfl⟩
    rcases eq_or_lt_of_le ht.1 with h|h
    · exact Or.inr (Or.inl (by rw [←h]; exact hC0))
    rcases eq_or_lt_of_le ht.2 with h'|h'
    · exact Or.inr (Or.inr (by rw [h']; exact hC1))
    exact Or.inl ⟨t,⟨h,h'⟩,rfl⟩
  have hCfin (z : Sph) (hz : z∈C.trace) : z≠pole := by
    rcases hCcases hz with ho|h|h
    · obtain ⟨v,hv,hev⟩ := hCU ho
      rw [←hev]; exact OnePoint.coe_ne_infty _
    · rw [show z=realPt x from h]; exact OnePoint.coe_ne_infty _
    · rw [show z=realPt y from h]; exact OnePoint.coe_ne_infty _
  have hCbar (z : Sph) (hz : z∈C.trace) : value z∈QuantumZipper.Hbar := by
    rcases hCcases hz with ho|h|h
    · obtain ⟨v,hv,hev⟩ := hCU ho
      rw [←hev]
      exact (show 0<v.im from hOH (hUO hv)).le
    · rw [show z=realPt x from h]; change 0≤(x:ℂ).im; simp
    · rw [show z=realPt y from h]; change 0≤(y:ℂ).im; simp
  have hFc : ContinuousOn F C.trace := by
    intro z hz
    have hv := N4_5.continuousAt_value (hCfin z hz)
    rcases hCcases hz with ho|h|h
    · obtain ⟨v,hvU,hvEq⟩ := hCU ho
      have hvO := hUO hvU
      have hvval : value z=v := by rw [←hvEq]; rfl
      have hGc : ContinuousAt (pt ∘ G ∘ value) z := OnePoint.continuous_coe.continuousAt.comp (((hG.differentiableAt (hO.mem_nhds (hvval.symm ▸ hvO))).continuousAt).comp (f := value) hv)
      apply hGc.continuousWithinAt.congr_of_eventuallyEq_of_mem _ hz
      filter_upwards [nhdsWithin_le_nhds (hv.eventually_mem (hO.mem_nhds (hvval.symm ▸ hvO))),self_mem_nhdsWithin] with w hw hwt
      change F w=pt (G (value w))
      exact (congrArg F (N4_5.pt_value' (hCfin w hwt)).symm).trans (hFG (value w) (hOH hw))
    · have heq : z=realPt x := h
      subst z
      have hLc : ContinuousAt (pt ∘ L ∘ value) (realPt x) := OnePoint.continuous_coe.continuousAt.comp (((hL.differentiableAt (isOpen_ball.mem_nhds (mem_ball_self hε))).continuousAt).comp (f := value) hv)
      apply hLc.continuousWithinAt.congr_of_eventuallyEq_of_mem _ hz
      filter_upwards [nhdsWithin_le_nhds (hv.eventually_mem (ball_mem_nhds (x:ℂ) hb)),self_mem_nhdsWithin] with w hw hwt
      change F w=pt (L (value w))
      exact (congrArg F (N4_5.pt_value' (hCfin w hwt)).symm).trans (hFL (value w) ⟨hw,hCbar w hwt⟩)
    · have heq : z=realPt y := h
      subst z
      have hRc : ContinuousAt (pt ∘ R ∘ value) (realPt y) := OnePoint.continuous_coe.continuousAt.comp (((hR.differentiableAt (isOpen_ball.mem_nhds (mem_ball_self hδ))).continuousAt).comp (f := value) hv)
      apply hRc.continuousWithinAt.congr_of_eventuallyEq_of_mem _ hz
      filter_upwards [nhdsWithin_le_nhds (hv.eventually_mem (ball_mem_nhds (y:ℂ) hb)),self_mem_nhdsWithin] with w hw hwt
      change F w=pt (R (value w))
      exact (congrArg F (N4_5.pt_value' (hCfin w hwt)).symm).trans (hFR (value w) ⟨hw,hCbar w hwt⟩)
  have hFinj : InjOn F C.trace := by
    intro z hz w hw h
    rcases hCcases hz with hz'|hz'|hz' <;> rcases hCcases hw with hw'|hw'|hw'
    · exact hFI (hCU hz') (hCU hw') h
    · rw [show w=realPt x from hw',hFc0] at h
      exact ((N4_5B.realPt_mem_frontier p).2 (h ▸ hFH (hCU hz'))).elim
    · rw [show w=realPt y from hw',hFc1] at h
      exact ((N4_5B.realPt_mem_frontier q).2 (h ▸ hFH (hCU hz'))).elim
    · rw [show z=realPt x from hz',hFc0] at h
      exact ((N4_5B.realPt_mem_frontier p).2 (h.symm ▸ hFH (hCU hw'))).elim
    · exact hz'.trans hw'.symm
    · rw [show z=realPt x from hz',show w=realPt y from hw',hFc0,hFc1] at h
      exact (hpq.ne (N4_5D.realPt_inj h)).elim
    · rw [show z=realPt y from hz',hFc1] at h
      exact ((N4_5B.realPt_mem_frontier q).2 (h.symm ▸ hFH (hCU hw'))).elim
    · rw [show z=realPt y from hz',show w=realPt x from hw',hFc1,hFc0] at h
      exact (hpq.ne' (N4_5D.realPt_inj h)).elim
    · exact hz'.trans hw'.symm
  have hFmap : Crosscut half (C.map F) := mapped_crosscut hC hFc hFinj (hFH.mono_left hCU)
    (by rw [hC0,hFc0]; exact N1_1.isOpen_half.frontier_eq.symm ▸ N4_5B.realPt_mem_frontier p)
    (by rw [hC1,hFc1]; exact N1_1.isOpen_half.frontier_eq.symm ▸ N4_5B.realPt_mem_frontier q)
  have hLF : Lift U (localCoord F) a := ⟨hLift.1.mono hUO,fun z hz => by rw [hFcoord.deriv hU.1 hz]; exact hLift.2 z (hUO hz)⟩
  obtain ⟨r,hr,c,hlim⟩ := local_corridor_boundary_turn hLift hb hOL' (hL.mono hsubL)
    (hLE.mono (inter_subset_inter_left _ hsubL)) hLr' hLm hLi
  have horder : 0<(y-x)*((value (F (realPt y))).re-(value (F (realPt x))).re) := by rw [hFc0,hFc1]; change 0<(y-x)*(q-p); exact mul_pos (sub_pos.2 hxy) (sub_pos.2 hpq)
  have hc0 := crosscut_calibrates_lift hU (hUO.trans hOH) hFdiff hFI hFH hcolL hcolR hC hC0 hC1 hCU hFmap hLF (hlim x (mem_ball_self hr)) hfar horder
  refine ⟨min r ε,lt_min hr hε,min_le_right _ _,fun t ht => ?_⟩
  rw [←hc0]
  exact hlim t (ball_subset_ball (min_le_left _ _) ht)

end IGBlueprint.Lib.N59_2
