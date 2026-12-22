import IGBlueprint.Lib.N25_6ReceivingAccess
import IGBlueprint.Lib.N25_6FiniteAimedReceiver

set_option autoImplicit false
noncomputable section
open Set Filter Topology Complex
open scoped unitInterval
namespace IGBlueprint.Lib.N25_6
open IGBlueprint IGBlueprint.Lib QuantumZipper InteractingSLE

/-- The true finite coordinate of an arbitrary fresh crossing is
continuous up to both endpoints. At launch the specified access is
used, and at reception the real reflected inverse forces the access. -/
theorem aimed_finite_path {F : SphereMap} {c : Sph} {x : ℝ}
    (hChord : ChordChart F (F '' half) c (realPt x))
    (hUpper : F '' half⊆half)
    (hBank : ∀ᶠ u in 𝓝 (0:ℝ),∃ v:ℝ,F (exchange (realPt u))=realPt v)
    {η : ℝ→ℂ} (hc : ContinuousOn η unitInterval) (hi : InjOn η unitInterval)
    (hη₁ : η 1=(x:ℂ)) (hTail : ∀ u∈Ioo 0 1,pt (η u)∈F '' half)
    (hLaunch : Tendsto (fun u=>Function.invFunOn (localCoord F) H (η u))
      (𝓝[Ioo (0:ℝ) 1] 0) (𝓝 0)) :
    ∃ γ : ℝ→ℂ,ContinuousOn γ unitInterval∧InjOn γ unitInterval∧
      γ 0=0∧γ 1=1∧(∀ u∈Ioo 0 1,γ u∈H)∧
      ∀ u∈Ioo 0 1,localCoord F (poleReceive (γ u))=η u := by
  let f:=localCoord F
  have hFfin (w:ℂ) (hw:w∈H) : F (pt w)≠pole :=
    fun h=>N17_2Comp.pole_not_mem_half (h ▸ hUpper ⟨pt w,N1_1.pt_mem_half_iff.2 hw,rfl⟩)
  have hfd : DifferentiableOn ℂ f H := fun w hw=>
    (hChord.1.1.2.2.2.2 w (N1_1.pt_mem_half_iff.2 hw) (hFfin w hw)).differentiableWithinAt
  have hfi : InjOn f H := by
    intro w hw v hv h
    apply OnePoint.coe_injective
    apply hChord.1.1.2.2.1.injOn (N1_1.pt_mem_half_iff.2 hw) (N1_1.pt_mem_half_iff.2 hv)
    exact ((N4_5.pt_value' (hFfin w hw)).symm.trans (congrArg pt h)).trans (N4_5.pt_value' (hFfin v hv))
  let Iv:=Function.invFunOn f H
  have hConf : SupercriticalConformalCovariance.IsConformalBijection f H (f '' H) := ⟨hfd,hfi.bijOn_image⟩
  have hIc := (isConformalBijection_invFunOn isOpen_H hConf).1.continuousOn
  have hImg (u:ℝ) (hu:u∈Ioo 0 1) : η u∈f '' H := by
    obtain ⟨w,hw,he⟩:=hTail u hu
    obtain ⟨v,hv,rfl⟩:=hw
    exact ⟨v,hv,congrArg value he⟩
  have hIH (u:ℝ) (hu:u∈Ioo 0 1) : Iv (η u)∈H := Function.invFunOn_mem (hImg u hu)
  have hIeq (u:ℝ) (hu:u∈Ioo 0 1) : f (Iv (η u))=η u := (surjOn_image f H).rightInvOn_invFunOn (hImg u hu)
  have hFin (v:ℂ) (hv:v∈H) : finiteReceive v∈H ∧ poleReceive (finiteReceive v)=v := by
    have hn : 1+v≠0:=fun h=>by have he:=congrArg Complex.im h;simp at he;exact hv.ne' he
    constructor
    · change 0<(v/(1+v)).im
      rw [Complex.div_im]
      simp only [Complex.add_re,Complex.one_re,Complex.add_im,Complex.one_im,zero_add]
      rw [div_sub_div_same]
      refine div_pos ?_ (normSq_pos.2 hn)
      rw [show v.im*(1+v.re)-v.re*v.im=v.im by ring]
      exact hv
    · unfold finiteReceive poleReceive
      field_simp [hn] <;> ring
  let γ (u:ℝ):=if u=0 then 0 else if u=1 then 1 else finiteReceive (Iv (η u))
  have hγe (u:ℝ) (hu:u∈Ioo 0 1) : γ u=finiteReceive (Iv (η u)) := by
    simp [γ,hu.1.ne',hu.2.ne]
  have hγH (u:ℝ) (hu:u∈Ioo 0 1) : γ u∈H := (hγe u hu).symm ▸ (hFin _ (hIH u hu)).1
  have hγ0 : γ 0=0:=by simp [γ]
  have hγ1 : γ 1=1:=by simp [γ]
  have hγEq (u:ℝ) (hu:u∈Ioo 0 1) : f (poleReceive (γ u))=η u := by
    rw [hγe u hu,(hFin _ (hIH u hu)).2,hIeq u hu]
  have hγc : ContinuousOn γ (Ioo 0 1) := by
    have hIη := hIc.comp (hc.mono Ioo_subset_Icc_self) hImg
    refine ((hIη.div (continuousOn_const.add hIη) ?_)).congr hγe
    intro u hu h
    have he:=congrArg Complex.im h
    simp at he
    exact (hIH u hu).ne' he
  have hγL0 : Tendsto γ (𝓝[Ioo (0:ℝ) 1] 0) (𝓝 0) := by
    have hF0 : ContinuousAt finiteReceive (0:ℂ) :=
      continuousAt_id.div (continuousAt_const.add continuousAt_id) (by norm_num)
    have h0 : Tendsto (fun u=>finiteReceive (Iv (η u))) (𝓝[Ioo (0:ℝ) 1] 0) (𝓝 0) := by
      have h:=hF0.tendsto.comp hLaunch
      have hz : finiteReceive (0:ℂ)=0:=by simp [finiteReceive]
      rw [hz] at h
      exact h
    refine h0.congr' ?_
    exact eventually_mem_nhdsWithin.mono fun u hu=>(hγe u hu).symm
  have hγL1 : Tendsto γ (𝓝[Ioo (0:ℝ) 1] 1) (𝓝 1) := by
    have hL := (hc 1 (by norm_num)).tendsto.mono_left (nhdsWithin_mono _ Ioo_subset_Icc_self)
    rw [hη₁] at hL
    have h := receiving_inverse_limit hChord hUpper hBank hL
      (eventually_mem_nhdsWithin.mono fun u hu=>N1_1.pt_mem_half_iff.1 (hUpper (hTail u hu)))
      (eventually_mem_nhdsWithin.mono fun u hu=>hTail u hu)
    exact h.congr' (eventually_mem_nhdsWithin.mono fun u hu=>(hγe u hu).symm)
  have hγcl : ContinuousOn γ unitInterval := by
    intro u hu
    rcases hu.1.eq_or_lt with h0|h0
    · rw [←h0]
      have h : ContinuousWithinAt γ (Ioo (0:ℝ) 1) 0 := by
        simpa only [ContinuousWithinAt,hγ0] using hγL0
      have h' : ContinuousWithinAt γ (insert 1 (insert 0 (Ioo (0:ℝ) 1))) 0 :=
        continuousWithinAt_insert.2 (continuousWithinAt_insert_self.2 h)
      refine h'.mono ?_
      intro v hv
      rcases hv.1.eq_or_lt with h0|h0
      · exact Or.inr (Or.inl h0.symm)
      rcases hv.2.eq_or_lt with h1|h1
      · exact Or.inl h1
      · exact Or.inr (Or.inr ⟨h0,h1⟩)
    rcases hu.2.eq_or_lt with h1|h1
    · rw [h1]
      have h : ContinuousWithinAt γ (Ioo (0:ℝ) 1) 1 := by
        simpa only [ContinuousWithinAt,hγ1] using hγL1
      have h' : ContinuousWithinAt γ (insert 0 (insert 1 (Ioo (0:ℝ) 1))) 1 :=
        continuousWithinAt_insert.2 (continuousWithinAt_insert_self.2 h)
      refine h'.mono ?_
      intro v hv
      rcases hv.1.eq_or_lt with h0|h0
      · exact Or.inl h0.symm
      rcases hv.2.eq_or_lt with h1|h1
      · exact Or.inr (Or.inl h1)
      · exact Or.inr (Or.inr ⟨h0,h1⟩)
    · exact (hγc.continuousAt (isOpen_Ioo.mem_nhds ⟨h0,h1⟩)).continuousWithinAt
  refine ⟨γ,hγcl,?_,hγ0,hγ1,hγH,hγEq⟩
  intro u hu v hv he
  rcases hu.1.eq_or_lt with h0|h0 <;> rcases hv.1.eq_or_lt with h0'|h0'
  · exact h0.symm.trans h0'
  · rcases hv.2.lt_or_eq with h1'|h1'
    · have h:=hγH v ⟨h0',h1'⟩
      rw [←he,←h0,hγ0] at h
      change 0<Complex.im _ at h;simp at h
    · rw [←h0,hγ0,h1',hγ1] at he
      norm_num at he
  · rcases hu.2.lt_or_eq with h1|h1
    · have h:=hγH u ⟨h0,h1⟩
      rw [he,←h0',hγ0] at h
      change 0<Complex.im _ at h;simp at h
    · rw [h1,hγ1,←h0',hγ0] at he
      norm_num at he
  · rcases hu.2.lt_or_eq with h1|h1 <;> rcases hv.2.lt_or_eq with h1'|h1'
    · exact hi hu hv (by rw [←hγEq u ⟨h0,h1⟩,←hγEq v ⟨h0',h1'⟩,he])
    · have h:=hγH u ⟨h0,h1⟩
      rw [he,h1',hγ1] at h
      change 0<Complex.im _ at h;simp at h
    · have h:=hγH v ⟨h0',h1'⟩
      rw [←he,h1,hγ1] at h
      change 0<Complex.im _ at h;simp at h
    · exact h1.trans h1'.symm

end IGBlueprint.Lib.N25_6
