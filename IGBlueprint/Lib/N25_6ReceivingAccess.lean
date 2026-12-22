import IGBlueprint.Lib.N25_6ReceivingCollar
import IGBlueprint.Lib.N25_6FiniteReceiving
import IGBlueprint.Lib.N4_6ReflectedInverse

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric Complex
namespace IGBlueprint.Lib.N25_6
open IGBlueprint IGBlueprint.Lib QuantumZipper

/-- The genuine real receiving collar forces every upper-side access
to the receiving point to use that very prime end. This follows from
the reflected local inverse, with no global boundary injectivity. -/
theorem receiving_inverse_limit {F : SphereMap} {A : Region} {p : Sph} {x : ℝ}
    (hF : ChordChart F A p (realPt x)) (hA : A⊆half)
    (hreal : ∀ᶠ u in 𝓝 (0:ℝ),∃ v:ℝ,F (exchange (realPt u))=realPt v)
    {L : Filter ℝ} {η : ℝ→ℂ}
    (hη : Tendsto η L (𝓝 (x:ℂ))) (hηH : ∀ᶠ t in L,η t∈H)
    (hηA : ∀ᶠ t in L,pt (η t)∈A) :
    Tendsto (fun t=>finiteReceive (Function.invFunOn (localCoord F) H (η t))) L (𝓝 1) := by
  obtain ⟨R,hR,G,hG,hGe,hG₀,_,_,_,_⟩:=receiving_reflection hF hA hreal
  obtain ⟨r,hr,hrealr⟩:=Metric.eventually_nhds_iff.1 hreal
  let D:=min R r
  have hD : 0<D:=lt_min hR hr
  have hDR : ball (0:ℂ) D⊆ball 0 R:=ball_subset_ball (min_le_left _ _)
  let f:=localCoord F
  let I:=Function.invFunOn f H
  let P (w:ℂ):= -(I w)⁻¹
  have hFfin (w:ℂ) (hw:w∈H) : F (pt w)≠pole :=
    fun he=>N17_2Comp.pole_not_mem_half (he ▸ hA (hF.1.1.2.2.1.mapsTo (N1_1.pt_mem_half_iff.2 hw)))
  have hfi : InjOn f H := by
    intro u hu v hv he
    apply OnePoint.coe_injective
    apply hF.1.1.2.2.1.injOn (N1_1.pt_mem_half_iff.2 hu) (N1_1.pt_mem_half_iff.2 hv)
    exact ((N4_5.pt_value' (hFfin u hu)).symm.trans (congrArg pt he)).trans (N4_5.pt_value' (hFfin v hv))
  have hGexpr (w:ℂ) (hw:w∈ball (0:ℂ) R∩H) : G w=f (-w⁻¹) := by
    have hn : w≠0:=fun he=>by have hh : 0<w.im := hw.2; rw [he] at hh; simp at hh
    rw [hGe ⟨show 0≤w.im from (show 0<w.im from hw.2).le,hw.1⟩]
    change value (F (exchange (pt w)))=_
    rw [N17_2Raw.exchange_pt hn]
    simp [localCoord]
    try rfl
  have hinvH (w:ℂ) (hw:w∈H) : -w⁻¹∈H := by
    change 0<(-w⁻¹).im
    rw [neg_im,inv_im,neg_div,neg_neg]
    exact div_pos hw (normSq_pos.2 (fun h=>by have h2 : 0<w.im := hw; rw [h] at h2; simp at h2))
  have hGm : MapsTo G (ball (0:ℂ) R∩H) H := by
    intro w hw
    rw [hGexpr w hw]
    have hh := hA (hF.1.1.2.2.1.mapsTo (N1_1.pt_mem_half_iff.2 (hinvH w hw.2)))
    obtain ⟨v,hv,he⟩:=hh
    change value (F (pt (-w⁻¹)))∈H
    rw [←he,N4_1.value_pt]
    exact hv
  have hGi : InjOn G (ball (0:ℂ) R∩H) := by
    intro u hu v hv he
    rw [hGexpr u hu,hGexpr v hv] at he
    have hh:=hfi (hinvH u hu.2) (hinvH v hv.2) he
    exact inv_injective (neg_injective hh)
  have hGr : ∀ w∈ball (0:ℂ) D,w.im=0→(G w).im=0 := by
    intro w hw hwr
    rw [hGe ⟨by simpa [Hbar,hwr],hDR hw⟩]
    have he : w=(w.re:ℂ):=Complex.ext rfl (by simp [hwr])
    have hw' : w.re∈ball (0:ℝ) r := by
      have hh := ball_subset_ball (min_le_right R r) hw
      rw [he,mem_ball_zero_iff,Complex.norm_real,Real.norm_eq_abs] at hh
      simpa [mem_ball_zero_iff,Real.norm_eq_abs] using hh
    obtain ⟨v,hv⟩:=hrealr hw'
    rw [he]
    change (value (F (exchange (realPt w.re)))).im=0
    rw [hv]
    exact Complex.ofReal_im _
  have hP : ∀ w∈ball (0:ℂ) R∩H,P (G w)=w := by
    intro w hw
    rw [hGexpr w hw]
    unfold P I
    rw [hfi.leftInvOn_invFunOn (hinvH w hw.2)]
    simp
  obtain ⟨δ,hδ,Q,hQ,hQ₀,hQe,_,_⟩:=
    N4_6ReflectedInverse.reflected_inverse (x:=0) hD (by simpa using hG.mono hDR)
      (by simpa using hGr) (by simpa using hGm.mono_left (inter_subset_inter_left _ hDR))
      (by simpa using hGi.mono (inter_subset_inter_left _ hDR))
      (fun w hw=>hP w ⟨hDR hw.1,hw.2⟩)
  simp only [Complex.ofReal_zero,hG₀] at hQ hQ₀ hQe
  have hPη : Tendsto (P∘η) L (𝓝 0) := by
    have h := (hQ.continuousOn.continuousAt (ball_mem_nhds _ hδ)).tendsto.comp hη
    rw [hQ₀] at h
    refine h.congr' ?_
    filter_upwards [hηH,hη.eventually (ball_mem_nhds _ hδ)] with t ht hb
    exact hQe ⟨hb,ht⟩
  have h0 : ContinuousAt (fun w:ℂ=>1/(1-w)) 0 :=
    continuousAt_const.div (continuousAt_const.sub continuousAt_id) (by norm_num)
  have h := h0.tendsto.comp hPη
  simp only [sub_zero,div_one] at h
  refine h.congr' ?_
  filter_upwards [hηA] with t ht
  have hIm : η t∈f '' H := by
    obtain ⟨q,hq,hEq⟩:=hF.1.1.2.2.1.surjOn ht
    obtain ⟨w,hw,rfl⟩:=hq
    refine ⟨w,hw,?_⟩
    change value (F (pt w))=η t
    rw [hEq,N4_1.value_pt]
  have hw : I (η t)∈H := Function.invFunOn_mem hIm
  have hn : I (η t)≠0:=fun he=>by
    rw [he] at hw; exact absurd (show (0:ℝ)<(0:ℂ).im from hw) (by simp)
  have hn' : 1+I (η t)≠0:=fun he=>by have hh:=congrArg Complex.im he;simp at hh;linarith [show 0<(I (η t)).im from hw]
  unfold P finiteReceive
  change 1/(1-(-(I (η t))⁻¹))=_
  field_simp [hn,hn'];ring

end IGBlueprint.Lib.N25_6
