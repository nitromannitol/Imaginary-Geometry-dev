import IGBlueprint.Lib.N25_6CommonFiniteChart

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric Complex
open scoped ComplexConjugate
namespace IGBlueprint.Lib.N25_6
open IGBlueprint IGBlueprint.Lib InteractingSLE QuantumZipper QuantumZipper.CA N5_4
open InteractingSLE.WangWu (jordanIn)

/-- A protected endpoint access supplies the continuous boundary
value of the disk coordinate along the actual open crossing. -/
theorem slit_crossing_disk_limit {U : Set ℂ} {ψ J P G : ℂ→ℂ} {γ : ℝ→ℂ}
    {r : ℝ} (hr : 0<r) (hG : DifferentiableOn ℂ G (ball 0 r))
    (hGe : EqOn G (ψ∘J) (ball 0 r∩H))
    {t : ℝ} (hP : Tendsto (P∘γ) (𝓝[Ioo (0:ℝ) 1] t) (𝓝 0))
    (hPH : ∀ u∈Ioo 0 1,P (γ u)∈H)
    (hJP : ∀ u∈Ioo 0 1,J (P (γ u))=γ u) :
    Tendsto (ψ∘γ) (𝓝[Ioo (0:ℝ) 1] t) (𝓝 (G 0)) := by
  apply ((hG.continuousOn.continuousAt (ball_mem_nhds _ hr)).tendsto.comp hP).congr'
  filter_upwards [hP.eventually (ball_mem_nhds (0:ℂ) hr),self_mem_nhdsWithin] with u hu hU
  change G (P (γ u))=ψ (γ u)
  have h := hGe (show P (γ u)∈ball (0:ℂ) r∩H from ⟨hu,hPH u hU⟩)
  rw [h]
  exact congrArg ψ (hJP u hU)

/-- Exact two-ended Jordan tube within a simply connected slit
component, with both endpoint collar images retained. The original
open crossing and both genuine half-neighborhoods lie in its
interior. -/
theorem slit_tube_assembly {U : Set ℂ} (hUo : IsOpen U) (hUc : IsConnected U)
    (hUs : IsSimplyConnected U) (hUne : U≠univ)
    {γ : ℝ→ℂ} (hγc : ContinuousOn γ (Icc 0 1))
    (hγi : InjOn γ (Icc 0 1)) (hγU : MapsTo γ (Ioo 0 1) U)
    {J₀ J₁ P₀ P₁ : ℂ→ℂ} {r₀ r₁ : ℝ}
    (hr₀ : 0<r₀) (hr₁ : 0<r₁)
    (hγ₀ : γ 0=J₀ 0) (hγ₁ : γ 1=J₁ 0)
    (hd₀ : DifferentiableOn ℂ J₀ (ball 0 r₀)) (hd₁ : DifferentiableOn ℂ J₁ (ball 0 r₁))
    (hi₀ : InjOn J₀ (ball 0 r₀)) (hi₁ : InjOn J₁ (ball 0 r₁))
    (hm₀ : MapsTo J₀ (ball 0 r₀∩H) U) (hm₁ : MapsTo J₁ (ball 0 r₁∩H) U)
    (hb₀ : ∀ z∈ball 0 r₀,z.im=0→J₀ z∉U)
    (hb₁ : ∀ z∈ball 0 r₁,z.im=0→J₁ z∉U)
    (hPl₀ : ∀ z∈ball 0 r₀∩H,P₀ (J₀ z)=z)
    (hPl₁ : ∀ z∈ball 0 r₁∩H,P₁ (J₁ z)=z)
    (hJp₀ : ∀ z∈U,J₀ (P₀ z)=z) (hJp₁ : ∀ z∈U,J₁ (P₁ z)=z)
    (hPH₀ : ∀ u∈Ioo 0 1,P₀ (γ u)∈H)
    (hPH₁ : ∀ u∈Ioo 0 1,P₁ (γ u)∈H)
    (hT₀ : Tendsto (P₀∘γ) (𝓝[Ioo (0:ℝ) 1] 0) (𝓝 0))
    (hT₁ : Tendsto (P₁∘γ) (𝓝[Ioo (0:ℝ) 1] 1) (𝓝 0))
    (hdis : Disjoint (J₀ '' ball 0 r₀) (J₁ '' ball 0 r₁)) :
    ∃ v : ℂ→ℂ,ContinuousOn v (closedBall 0 1)∧InjOn v (closedBall 0 1)∧
      v (-1)=γ 0∧v 1=γ 1∧IsOpen (v '' ball 0 1)∧
      v '' ball 0 1⊆U∧γ '' Ioo (0:ℝ) 1⊆v '' ball 0 1∧
      v '' closedBall 0 1⊆U∪(J₀ '' ball 0 r₀)∪(J₁ '' ball 0 r₁)∧
      v '' ball 0 1=jordanIn (v '' sphere 0 1)∧
      (∃ d>0,J₀ '' (ball (0:ℂ) d∩H)⊆v '' ball 0 1)∧
      (∃ d>0,J₁ '' (ball (0:ℂ) d∩H)⊆v '' ball 0 1) := by
  obtain ⟨ψ,⟨hψ,-,-⟩,hF,-,-⟩ := exists_isConformalBijection_ball_and_inv hUo hUc hUs hUne
    (hγU (show (1/2:ℝ)∈Ioo 0 1 by norm_num))
  let F:=Function.invFunOn ψ U
  have hFleft : ∀ z∈U,F (ψ z)=z:=hψ.2.injOn.leftInvOn_invFunOn
  obtain ⟨s₀,hs₀,hsr₀,G₀,hGd₀,hGe₀,hGr₀,_,_,_⟩ :=
    disk_reflected_collar hr₀ hψ hF.1.continuousOn hFleft hF.2.mapsTo hd₀ hi₀ hm₀
      (fun x hx=>hb₀ x hx (by simp))
  obtain ⟨s₁,hs₁,hsr₁,G₁,hGd₁,hGe₁,hGr₁,_,_,_⟩ :=
    disk_reflected_collar hr₁ hψ hF.1.continuousOn hFleft hF.2.mapsTo hd₁ hi₁ hm₁
      (fun x hx=>hb₁ x hx (by simp))
  have hsub₀ : ball (0:ℂ) s₀⊆ball 0 r₀:=ball_subset_ball hsr₀
  have hsub₁ : ball (0:ℂ) s₁⊆ball 0 r₁:=ball_subset_ball hsr₁
  have hms₀ : MapsTo J₀ (ball 0 s₀∩H) U:=fun z hz=>hm₀ ⟨hsub₀ hz.1,hz.2⟩
  have hms₁ : MapsTo J₁ (ball 0 s₁∩H) U:=fun z hz=>hm₁ ⟨hsub₁ hz.1,hz.2⟩
  have hPs₀ : ∀ z∈ball 0 s₀∩H,P₀ (J₀ z)=z:=fun z hz=>hPl₀ z ⟨hsub₀ hz.1,hz.2⟩
  have hPs₁ : ∀ z∈ball 0 s₁∩H,P₁ (J₁ z)=z:=fun z hz=>hPl₁ z ⟨hsub₁ hz.1,hz.2⟩
  obtain ⟨ε₀,hε₀,V₀,_,_,hVm₀,_,_,hVe₀⟩:=
    disk_collar_inverse hs₀ hψ hFleft hF.2.mapsTo (hd₀.mono hsub₀) (hi₀.mono hsub₀)
      hms₀ hPs₀ hJp₀ hGd₀ hGe₀ hGr₀
  obtain ⟨ε₁,hε₁,V₁,_,_,hVm₁,_,_,hVe₁⟩:=
    disk_collar_inverse hs₁ hψ hFleft hF.2.mapsTo (hd₁.mono hsub₁) (hi₁.mono hsub₁)
      hms₁ hPs₁ hJp₁ hGd₁ hGe₁ hGr₁
  have hsep : G₀ 0≠G₁ 0 := by
    intro he
    exact distinct_disk_collars hε₀ hε₁ (fun z hz=>hsub₀ (hVm₀ hz.1))
      (fun z hz=>hsub₁ (hVm₁ hz.1)) hVe₀ hVe₁ hdis (by rw [he])
  have hnorm₀ := hGr₀ 0 (mem_ball_self hs₀) (by simp)
  have hnorm₁ := hGr₁ 0 (mem_ball_self hs₁) (by simp)
  obtain ⟨ω,hω,hpole₀,hpole₁⟩:=rotation_avoids_two (G₀ 0) (G₁ 0)
  let P := fun z=>cayleyInv (ω*ψ z)
  let f := fun z=>F (ω⁻¹*cayley z)
  obtain ⟨hP,hf,hPf,hfP⟩:=common_finite_chart hUo hψ hFleft hF.2.mapsTo hω
  have hL₀ := slit_crossing_disk_limit (U:=U) hs₀ hGd₀ hGe₀ hT₀ hPH₀ (fun u hu=>hJp₀ _ (hγU hu))
  have hL₁ := slit_crossing_disk_limit (U:=U) hs₁ hGd₁ hGe₁ hT₁ hPH₁ (fun u hu=>hJp₁ _ (hγU hu))
  let a := cayleyInv (ω*G₀ 0)
  let b := cayleyInv (ω*G₁ 0)
  obtain ⟨ha,hb,hab,hTa,hTb⟩:=finite_endpoint_limits hnorm₀ hnorm₁ hsep hω hpole₀ hpole₁ hL₀ hL₁
  have haEq : (a.re:ℂ)=a := Complex.ext rfl (by simpa using ha.symm)
  have hbEq : (b.re:ℂ)=b := Complex.ext rfl (by simpa using hb.symm)
  let w (t:ℝ):=if t=0 then a else if t=1 then b else P (γ t)
  obtain ⟨hw,hwH,hwimg⟩:=finite_crosscut (w:=w) (f:=f) (P:=P) (a:=a.re) (b:=b.re)
    (fun h=>hab (haEq.symm.trans ((congrArg Complex.ofReal h).trans hbEq))) hγi hγU hγc hP hPf
    (fun t ht=>by simp [w,ht.1.ne',ht.2.ne]) (by simp [w,haEq])
    (by simp [w,hbEq]) (by simpa only [haEq] using hTa) (by simpa only [hbEq] using hTb)
  obtain ⟨d₀,hd₀',K₀,hKd₀,hK₀,hKm₀,hKi₀,hKe₀,hKb₀⟩:=
    finite_disk_collar hs₀ hψ hFleft hF.2.mapsTo (hd₀.mono hsub₀) (hi₀.mono hsub₀)
      hms₀ (fun z hz hzr=>hb₀ z (hsub₀ hz) hzr) hPs₀ hJp₀ hGd₀ hGe₀ hGr₀ hω hpole₀
  obtain ⟨d₁,hd₁',K₁,hKd₁,hK₁,hKm₁,hKi₁,hKe₁,hKb₁⟩:=
    finite_disk_collar hs₁ hψ hFleft hF.2.mapsTo (hd₁.mono hsub₁) (hi₁.mono hsub₁)
      hms₁ (fun z hz hzr=>hb₁ z (hsub₁ hz) hzr) hPs₁ hJp₁ hGd₁ hGe₁ hGr₁ hω hpole₁
  let e₀:=min d₀ (dist a b/3)
  let e₁:=min d₁ (dist a b/3)
  have he₀ : 0<e₀:=lt_min hd₀' (div_pos (dist_pos.2 hab) (by norm_num))
  have he₁ : 0<e₁:=lt_min hd₁' (div_pos (dist_pos.2 hab) (by norm_num))
  have hes₀ : ball a e₀⊆ball a d₀:=ball_subset_ball (min_le_left _ _)
  have hes₁ : ball b e₁⊆ball b d₁:=ball_subset_ball (min_le_left _ _)
  have hsepB : Disjoint (ball a e₀) (ball b e₁):=ball_disjoint_ball
    (by dsimp [e₀,e₁];linarith [min_le_right d₀ (dist a b/3),min_le_right d₁ (dist a b/3),dist_nonneg (x:=a) (y:=b)])
  have hKsub₀ : K₀ '' ball a e₀⊆J₀ '' ball 0 r₀ := by
    rintro _ ⟨z,hz,rfl⟩;exact image_mono hsub₀ (hKm₀ (hes₀ hz))
  have hKsub₁ : K₁ '' ball b e₁⊆J₁ '' ball 0 r₁ := by
    rintro _ ⟨z,hz,rfl⟩;exact image_mono hsub₁ (hKm₁ (hes₁ hz))
  have hKdis:=hdis.mono hKsub₀ hKsub₁
  obtain ⟨v,hvc,hvi,hv₀,hv₁,hvo,hvU,hvArc,hvCl,hvJ,hvCol₀,hvCol₁⟩:=
    embedded_slit_tube (a:=a.re) (b:=b.re) he₀ he₁
      (fun h=>hab (haEq.symm.trans ((congrArg Complex.ofReal h).trans hbEq)))
      (by simpa only [haEq,hbEq] using hsepB) (by simpa only [haEq,hbEq] using hKdis) hf
      (by simpa only [haEq] using hKd₀.mono hes₀) (by simpa only [hbEq] using hKd₁.mono hes₁)
      (by simpa only [haEq] using hKi₀.mono hes₀) (by simpa only [hbEq] using hKi₁.mono hes₁)
      (by simpa only [haEq] using hKe₀.mono (inter_subset_inter_left _ hes₀))
      (by simpa only [hbEq] using hKe₁.mono (inter_subset_inter_left _ hes₁))
      (fun z hz hzr=>hKb₀ z (hes₀ (by simpa only [haEq] using hz)) hzr)
      (fun z hz hzr=>hKb₁ z (hes₁ (by simpa only [hbEq] using hz)) hzr) hw hwH
  rw [hwimg] at hvArc
  refine ⟨v,hvc,hvi,by have h := hv₀.trans ((congrArg K₀ haEq).trans hK₀); simpa [hγ₀] using h,
    by have h := hv₁.trans ((congrArg K₁ hbEq).trans hK₁); simpa [hγ₁] using h,
    hvo,hvU,hvArc,hvCl.trans (union_subset_union (union_subset_union subset_rfl
      (by simpa only [haEq] using hKsub₀)) (by simpa only [hbEq] using hKsub₁)),hvJ,?_,?_⟩
  · obtain ⟨d,hd,hCol⟩:=hvCol₀
    have T : ContinuousAt (fun z=>cayleyInv (ω*G₀ z)) 0 :=
      ContinuousAt.comp (g:=cayleyInv) (f:=fun z=>ω*G₀ z) (x:=(0:ℂ)) (differentiableAt_cayleyInv hpole₀).continuousAt
        ((hGd₀.continuousOn.continuousAt (ball_mem_nhds _ hs₀)).const_mul ω)
    obtain ⟨δ,hδ,hδT⟩:=Metric.eventually_nhds_iff.1
      (T.eventually (ball_mem_nhds a (lt_min hd (lt_min he₀ hd₀'))))
    let r:=min δ s₀/2
    have hr : 0<r:=half_pos (lt_min hδ hs₀)
    refine ⟨r,hr,?_⟩
    rintro _ ⟨z,hz,rfl⟩
    have hzs : z∈ball (0:ℂ) s₀:=ball_subset_ball (by dsimp [r];linarith [min_le_right δ s₀]) hz.1
    have hJ:=hms₀ ⟨hzs,hz.2⟩
    have heq : P (J₀ z)=cayleyInv (ω*G₀ z) := by rw [hGe₀ ⟨hzs,hz.2⟩];rfl
    have hnear := hδT (ball_subset_ball (by dsimp [r];linarith [min_le_left δ s₀]) hz.1)
    have hnear' : P (J₀ z)∈ball a (min d (min e₀ d₀)) := heq.symm ▸ hnear
    apply hCol
    refine ⟨P (J₀ z),⟨?_,hP.2.mapsTo hJ⟩,?_⟩
    · rw [haEq];exact ball_subset_ball (min_le_left _ _) hnear'
    · rw [hKe₀ ⟨ball_subset_ball ((min_le_right d (min e₀ d₀)).trans (min_le_right e₀ d₀)) hnear',
        hP.2.mapsTo hJ⟩,hPf _ hJ]
  · obtain ⟨d,hd,hCol⟩:=hvCol₁
    have T : ContinuousAt (fun z=>cayleyInv (ω*G₁ z)) 0 :=
      ContinuousAt.comp (g:=cayleyInv) (f:=fun z=>ω*G₁ z) (x:=(0:ℂ)) (differentiableAt_cayleyInv hpole₁).continuousAt
        ((hGd₁.continuousOn.continuousAt (ball_mem_nhds _ hs₁)).const_mul ω)
    obtain ⟨δ,hδ,hδT⟩:=Metric.eventually_nhds_iff.1
      (T.eventually (ball_mem_nhds b (lt_min hd (lt_min he₁ hd₁'))))
    let r:=min δ s₁/2
    have hr : 0<r:=half_pos (lt_min hδ hs₁)
    refine ⟨r,hr,?_⟩
    rintro _ ⟨z,hz,rfl⟩
    have hzs : z∈ball (0:ℂ) s₁:=ball_subset_ball (by dsimp [r];linarith [min_le_right δ s₁]) hz.1
    have hJ:=hms₁ ⟨hzs,hz.2⟩
    have heq : P (J₁ z)=cayleyInv (ω*G₁ z) := by rw [hGe₁ ⟨hzs,hz.2⟩];rfl
    have hnear := hδT (ball_subset_ball (by dsimp [r];linarith [min_le_left δ s₁]) hz.1)
    have hnear' : P (J₁ z)∈ball b (min d (min e₁ d₁)) := heq.symm ▸ hnear
    apply hCol
    refine ⟨P (J₁ z),⟨?_,hP.2.mapsTo hJ⟩,?_⟩
    · rw [hbEq];exact ball_subset_ball (min_le_left _ _) hnear'
    · rw [hKe₁ ⟨ball_subset_ball ((min_le_right d (min e₁ d₁)).trans (min_le_right e₁ d₁)) hnear',
        hP.2.mapsTo hJ⟩,hPf _ hJ]

end IGBlueprint.Lib.N25_6
