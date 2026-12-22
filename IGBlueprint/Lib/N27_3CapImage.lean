import IGBlueprint.Lib.N25_6SmoothCapImage

/-! Conformal images of caps with a piecewise smooth edge. -/

set_option autoImplicit false
noncomputable section
open Set Topology Complex

namespace IGBlueprint.Lib.N27_3
open IGBlueprint IGBlueprint.Lib.N4_1 IGBlueprint.Lib.N4_6FlaredCap IGBlueprint.Lib.N5_2

/-- An analytic embedding of a piecewise smooth crosscut is a piecewise
smooth crosscut, on the same partition. -/
theorem image_psc_edge {γ : ℝ→ℂ} (hγc : ContinuousOn γ unitInterval)
    (hγi : InjOn γ unitInterval)
    {n : ℕ} {t : ℕ → ℝ} (htm : StrictMono t) (ht0 : t 0 = 0) (htn : t n = 1)
    (hsm : ∀ i < n, ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) γ (Icc (t i) (t (i+1))))
    (hγ0 : (derivWithin γ unitInterval 0).im≠0)
    (hγ1 : (derivWithin γ unitInterval 1).im≠0)
    {g : ℂ→ℂ} {U : Set ℂ} (hU : IsOpen U) (hg : DifferentiableOn ℂ g U)
    (hγ : MapsTo γ unitInterval U)
    (hi : InjOn g (γ '' unitInterval))
    (hH : ∀ s∈Ioo (0:ℝ) 1,0<(g (γ s)).im)
    (h0 : (g (γ 0)).im=0) (h1 : (g (γ 1)).im=0)
    (hd0 : ∃ R:ℝ,0<R ∧ deriv g (γ 0)=R)
    (hd1 : ∃ R:ℝ,0<R ∧ deriv g (γ 1)=R) :
    PieceSmoothCrosscut (Curve.ofFun (pt∘g∘γ)) := by
  let f := g ∘ γ
  have hfc : ContinuousOn f unitInterval := hg.continuousOn.comp hγc hγ
  have hfi : InjOn f unitInterval := fun s hs u hu he=>
    hγi hs hu (hi (mem_image_of_mem _ hs) (mem_image_of_mem _ hu) he)
  let p : RawCurve := ⟨fun u=>pt (f u),
    OnePoint.continuous_coe.comp (continuousOn_iff_continuous_restrict.1 hfc)⟩
  have hp : Function.Injective p := fun s u he=>
    Subtype.ext (hfi s.2 u.2 (OnePoint.coe_injective he))
  have he : Curve.ofFun (pt ∘ f)=Curve.ofRaw p := N1_2.ofFun_eq_ofRaw fun _=>rfl
  have hderiv (s : ℝ) (hs : s∈unitInterval) (hds : ∃ R : ℝ,0<R ∧ deriv g (γ s)=R)
      (hγs : (derivWithin γ unitInterval s).im≠0) : (derivWithin f unitInterval s).im≠0 := by
    obtain ⟨R,hR,hRe⟩ := hds
    have hg' := (hg.differentiableAt (hU.mem_nhds (hγ hs))).hasDerivAt
    have hdγ : DifferentiableWithinAt ℝ γ unitInterval s := by
      by_contra hc
      exact hγs (by rw [derivWithin_zero_of_not_differentiableWithinAt hc,Complex.zero_im])
    have hf' := hg'.scomp_hasDerivWithinAt s hdγ.hasDerivWithinAt
    rw [hf'.derivWithin (uniqueDiffOn_Icc zero_lt_one s hs),hRe]
    change (derivWithin γ unitInterval s*(R:ℂ)).im≠0
    rw [Complex.mul_im,Complex.ofReal_im,Complex.ofReal_re,mul_zero,zero_add]
    exact mul_ne_zero hγs hR.ne'
  have hsub : ∀ i<n, Icc (t i) (t (i+1))⊆unitInterval := by
    intro i hin s hs
    have h₁ : t 0≤t i := htm.monotone (Nat.zero_le i)
    have h₂ : t (i+1)≤t n := htm.monotone (Nat.succ_le_of_lt hin)
    exact ⟨by linarith [hs.1],by linarith [hs.2]⟩
  refine ⟨⟨?_,?_,?_,?_⟩,f,hfc,hfi,rfl,⟨n,t,htm,ht0,htn,?_⟩,?_,?_⟩
  · rw [he]; exact N4_5B.simple_ofRaw hp
  · rw [he,N4_5B.openTrace_ofRaw hp]
    rintro _ ⟨s,hs,rfl⟩
    exact ⟨f s,hH s hs,rfl⟩
  · rw [he,N4_3Rep.start_ofRaw]
    have he0 : f 0=((f 0).re:ℂ) := Complex.ext rfl (by exact h0)
    change pt (f 0)∈frontier half
    rw [he0]
    exact N17_2Far.pt_real_mem _
  · rw [he,N4_3Rep.finish_ofRaw]
    have he1 : f 1=((f 1).re:ℂ) := Complex.ext rfl (by exact h1)
    change pt (f 1)∈frontier half
    rw [he1]
    exact N17_2Far.pt_real_mem _
  · intro i hin
    exact ((hg.contDiffOn hU).restrict_scalars ℝ).comp (hsm i hin)
      (fun s hs=>hγ (hsub i hin hs))
  · exact hderiv 0 ⟨le_rfl,zero_le_one⟩ hd0 hγ0
  · exact hderiv 1 ⟨zero_le_one,le_rfl⟩ hd1 hγ1

/-- A conformal image of an admissible cap, analytic past its closure, is an
admissible cap. -/
theorem image_cap_valid {C : Cap} (hC : C.valid)
    {g : ℂ→ℂ} {U : Set ℂ} (hU : IsOpen U) (hg : DifferentiableOn ℂ g U)
    (hK : closure (points C.inside)⊆U) (hi : InjOn g (closure (points C.inside)))
    (hH : MapsTo g H H) (h0 : g 0=0)
    (hreal : ∀ x∈C.flat,(g x).im=0)
    (hmono : StrictMonoOn (fun x:ℝ=>(g x).re) C.flat)
    (hd : ∀ x∈C.flat,∃ R:ℝ,0<R∧deriv g x=R) :
    ∃ ho : IsOpen (g '' points C.inside),
      let D := imageCap C g ho
      D.valid ∧ ContinuousOn (atInfinity g) (closure (onSphere C.inside)) ∧
      InjOn (atInfinity g) (closure (onSphere C.inside)) ∧
      onSphere D.inside=(atInfinity g) '' onSphere C.inside ∧
      D.edge.trace=(atInfinity g) '' C.edge.trace := by
  let K := closure (points C.inside)
  have hcl : closure (onSphere C.inside)=pt '' K := closed_cap_image hC
  have hCo : IsOpen (points C.inside) := C.inside.isOpen
  have hsub : points C.inside⊆K := subset_closure
  have ho := QuantumZipper.CA.isOpen_image_of_injOn' hCo (hg.mono (hsub.trans hK)) (hi.mono hsub)
  let D := imageCap C g ho
  refine ⟨ho,?_⟩
  dsimp only
  let F := atInfinity g
  have hcont : ContinuousOn F (closure (onSphere C.inside)) := by
    rw [hcl]
    have hV : ContinuousOn value (pt '' K) := fun z hz=>(N4_5.continuousAt_value (by obtain ⟨a,ha,rfl⟩ := hz; exact OnePoint.coe_ne_infty a)).continuousWithinAt
    have hV' : MapsTo value (pt '' K) U := by rintro z ⟨a,ha,rfl⟩; exact hK ha
    exact (OnePoint.continuous_coe.continuousOn.comp (hg.continuousOn.comp hV hV') (mapsTo_univ _ _)).congr (by rintro z ⟨a,ha,rfl⟩; rfl)
  have hFi : InjOn F (closure (onSphere C.inside)) := by
    rw [hcl]
    rintro z ⟨a,ha,rfl⟩ z' ⟨b,hb,rfl⟩ he
    exact congrArg pt (hi ha hb (OnePoint.coe_injective he))
  have hfin : pole∉F '' closure (onSphere C.inside) := by
    rw [hcl]
    rintro ⟨_,⟨a,ha,rfl⟩,he⟩
    exact OnePoint.coe_ne_infty (g a) he
  have hI : onSphere D.inside=F '' onSphere C.inside := by
    change pt '' (g '' points C.inside)=F '' (pt '' points C.inside)
    rw [image_image,image_image]
    rfl
  have hD : onSphere D.inside⊆half := by
    rintro _ ⟨z,⟨a,ha,rfl⟩,rfl⟩
    exact ⟨g a,hH (inside_le_hWin hC ha),rfl⟩
  obtain ⟨hcross,γ,hγc,hγi,hγedge,⟨n,t,htm,ht0,htn,hsm⟩,hγder0,hγder1⟩ := hC.2.2.1
  have hpγc : ContinuousOn (pt ∘ γ) unitInterval :=
    OnePoint.continuous_coe.continuousOn.comp hγc (mapsTo_univ _ _)
  have hγK : MapsTo γ unitInterval K := by
    intro s hs
    have he : pt (γ s)∈C.edge.trace := by
      rw [hγedge,trace_ofFun_closed (γ:=pt∘γ) hpγc]
      exact ⟨s,hs,rfl⟩
    have hc : pt (γ s)∈closure (onSphere C.inside) := by
      apply frontier_subset_closure
      rw [frontier_of_valid hC]
      exact Or.inl he
    rw [hcl] at hc
    obtain ⟨a,ha,he⟩ := hc
    exact (OnePoint.coe_injective he) ▸ ha
  have hγU : MapsTo γ unitInterval U := fun s hs=>hK (hγK hs)
  let q : RawCurve := ⟨fun u=>pt (γ u),continuousOn_iff_continuous_restrict.1 hpγc⟩
  have hq : Function.Injective q := fun s u he=>
    Subtype.ext (hγi s.2 u.2 (OnePoint.coe_injective he))
  have hqe : Curve.ofFun (pt ∘ γ)=Curve.ofRaw q := N1_2.ofFun_eq_ofRaw fun _=>rfl
  have hγ0 : γ 0=(C.l:ℂ) := by
    have h := hC.2.2.2.1
    rw [hγedge,hqe,N4_3Rep.start_ofRaw] at h
    exact OnePoint.coe_injective h
  have hγ1 : γ 1=(C.r:ℂ) := by
    have h := hC.2.2.2.2.1
    rw [hγedge,hqe,N4_3Rep.finish_ofRaw] at h
    exact OnePoint.coe_injective h
  have hγH : ∀ s∈Ioo (0:ℝ) 1,γ s∈H := by
    intro s hs
    have h : pt (γ s)∈C.edge.openTrace := by
      rw [hγedge,hqe,N4_5B.openTrace_ofRaw hq]
      exact ⟨⟨s,hs.1.le,hs.2.le⟩,hs,rfl⟩
    have h' : C.edge.openTrace⊆half := hcross.2.1
    obtain ⟨z,hz,he⟩ := h' h
    exact (OnePoint.coe_injective he) ▸ hz
  have hEdge : D.edge=Curve.ofFun (pt ∘ g ∘ γ) := by
    change C.edge.map F= _
    have hγsphere : MapsTo (pt ∘ γ) unitInterval (closure (onSphere C.inside)) :=
      fun s hs=>hcl.symm ▸ mem_image_of_mem _ (hγK hs)
    rw [hγedge]
    rw [map_ofFun_closed (γ := pt ∘ γ) (isCompact_univ.of_isClosed_subset isClosed_closure (subset_univ _)) hcont
      hpγc hγsphere]
    rfl
  have hEc : D.edge.trace=F '' C.edge.trace := by
    rw [hEdge,trace_ofFun_closed (γ := pt ∘ g ∘ γ) (OnePoint.continuous_coe.continuousOn.comp
      (hg.continuousOn.comp hγc hγU) (mapsTo_univ _ _))]
    rw [hγedge]
    rw [trace_ofFun_closed (γ := pt ∘ γ) hpγc,image_image]
    rfl
  have hbaseL : C.l∈C.flat := ⟨le_rfl,(hC.1.trans hC.2.1).le⟩
  have hbaseR : C.r∈C.flat := ⟨(hC.1.trans hC.2.1).le,le_rfl⟩
  have hbase0 : (0:ℝ)∈C.flat := ⟨hC.1.le,hC.2.1.le⟩
  have hpsc : PieceSmoothCrosscut D.edge := by
    rw [hEdge]
    refine image_psc_edge hγc hγi htm ht0 htn hsm hγder0 hγder1 hU hg hγU
      (hi.mono hγK.image_subset) ?_ ?_ ?_ ?_ ?_
    · intro s hs;exact hH (hγH s hs)
    · rw [hγ0];exact hreal _ hbaseL
    · rw [hγ1];exact hreal _ hbaseR
    · rw [hγ0];exact hd _ hbaseL
    · rw [hγ1];exact hd _ hbaseR
  have hDl : D.l<0 := by
    change (g (C.l:ℂ)).re<0
    simpa [h0] using hmono hbaseL hbase0 hC.1
  have hDr : 0<D.r := by
    change 0<(g (C.r:ℂ)).re
    simpa [h0] using hmono hbase0 hbaseR hC.2.1
  have hBc : realPt '' D.flat=F '' (realPt '' C.flat) := by
    let r := fun x : ℝ=>(g x).re
    have hflatU : MapsTo (fun x : ℝ=>(x:ℂ)) C.flat U := by
      intro x hx
      have he : pt (x:ℂ)∈closure (onSphere C.inside) := realPt_mem_closure hC hx
      rw [hcl] at he
      obtain ⟨a,ha,hae⟩ := he
      change (x:ℂ)∈U
      rw [←OnePoint.coe_injective hae]
      exact hK ha
    have hc : ContinuousOn r C.flat := Complex.continuous_re.continuousOn.comp
      (hg.continuousOn.comp Complex.continuous_ofReal.continuousOn hflatU) (mapsTo_univ _ _)
    have he : r '' C.flat=D.flat := ContinuousOn.image_Icc_of_monotoneOn (hC.1.trans hC.2.1).le hc hmono.monotoneOn
    rw [←he,image_image,image_image]
    apply image_congr
    intro x hx
    change realPt (r x)=pt (g x)
    exact congrArg pt (Complex.ext rfl (by simp [hreal x hx]))
  have hs : D.edge.start=realPt D.l := by
    rw [hEdge]
    let p : RawCurve := ⟨fun u=>pt (g (γ u)),continuousOn_iff_continuous_restrict.1
      (OnePoint.continuous_coe.continuousOn.comp (hg.continuousOn.comp hγc hγU) (mapsTo_univ _ _))⟩
    rw [N1_2.ofFun_eq_ofRaw (q := p) (fun _=>rfl),N4_3Rep.start_ofRaw]
    change pt (g (γ 0))=realPt D.l
    rw [hγ0]
    exact congrArg pt (Complex.ext rfl (by simpa using hreal _ hbaseL))
  have ht : D.edge.finish=realPt D.r := by
    rw [hEdge]
    let p : RawCurve := ⟨fun u=>pt (g (γ u)),continuousOn_iff_continuous_restrict.1
      (OnePoint.continuous_coe.continuousOn.comp (hg.continuousOn.comp hγc hγU) (mapsTo_univ _ _))⟩
    rw [N1_2.ofFun_eq_ofRaw (q := p) (fun _=>rfl),N4_3Rep.finish_ofRaw]
    change pt (g (γ 1))=realPt D.r
    rw [hγ1]
    exact congrArg pt (Complex.ext rfl (by simpa using hreal _ hbaseR))
  exact ⟨mapped_cap_valid hC hcont hFi hfin hD hI hEc hBc hDl hDr hpsc hs ht,hcont,hFi,hI,hEc⟩

end IGBlueprint.Lib.N27_3
