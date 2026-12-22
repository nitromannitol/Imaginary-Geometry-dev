import IGBlueprint.Lib.N5_2MappedCap
import IGBlueprint.Lib.N4_6FlaredCap
import IGBlueprint.Lib.N4_1ClosedCurveMap
import IGBlueprint.Lib.N5_2MapCapGeometry

set_option autoImplicit false
noncomputable section
open Set Topology Complex

namespace IGBlueprint.Lib.N25_6
open IGBlueprint IGBlueprint.Lib.N4_1 IGBlueprint.Lib.N4_6FlaredCap IGBlueprint.Lib.N5_2

/-! The generic smooth-arc forms of the flared-cap transport in Lib.N5_2,
kept separate so that the shared Node 5.2 files stay unchanged. -/

/-- An analytic embedding of a smooth crosscut supplies a smooth
image edge including the transverse real endpoints. -/
theorem mapped_smooth_edge {γ : ℝ→ℂ} (hγd : ContDiff ℝ ⊤ γ)
    (hγi : InjOn γ unitInterval)
    (hγ0 : (derivWithin γ unitInterval 0).im≠0)
    (hγ1 : (derivWithin γ unitInterval 1).im≠0)
    {g : ℂ→ℂ} {U : Set ℂ} (hU : IsOpen U) (hg : DifferentiableOn ℂ g U)
    (hγ : MapsTo γ unitInterval U)
    (hi : InjOn g (γ '' unitInterval))
    (hH : ∀ t∈Ioo (0:ℝ) 1,0<(g (γ t)).im)
    (h0 : (g (γ 0)).im=0) (h1 : (g (γ 1)).im=0)
    (hd0 : ∃ R:ℝ,0<R ∧ deriv g (γ 0)=R)
    (hd1 : ∃ R:ℝ,0<R ∧ deriv g (γ 1)=R) :
    PieceSmoothCrosscut (Curve.ofFun (pt∘g∘γ)) := by
  let f := g ∘ γ
  have hfd : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f unitInterval :=
    ((hg.contDiffOn hU).restrict_scalars ℝ).comp (hγd.of_le le_top).contDiffOn hγ
  have hfi : InjOn f unitInterval := fun s hs t ht he=>hγi hs ht (hi (mem_image_of_mem _ hs) (mem_image_of_mem _ ht) he)
  let p : RawCurve := ⟨fun u=>pt (f u),OnePoint.continuous_coe.comp (continuousOn_iff_continuous_restrict.1 hfd.continuousOn)⟩
  have hp : Function.Injective p := fun s t he=>Subtype.ext (hfi s.2 t.2 (OnePoint.coe_injective he))
  have he : Curve.ofFun (pt ∘ f)=Curve.ofRaw p := N1_2.ofFun_eq_ofRaw fun _=>rfl
  have hderiv (s : ℝ) (hs : s∈unitInterval) (hds : ∃ R : ℝ,0<R ∧ deriv g (γ s)=R)
      (hγs : (derivWithin γ unitInterval s).im≠0) : (derivWithin f unitInterval s).im≠0 := by
    obtain ⟨R,hR,he⟩ := hds
    have hg' := (hg.differentiableAt (hU.mem_nhds (hγ hs))).hasDerivAt
    have hγ' := (hγd.differentiable (by simp) s).hasDerivAt
    have hf' := hg'.scomp s hγ'
    rw [hf'.hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc zero_lt_one s hs),he]
    rw [hγ'.hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc zero_lt_one s hs)] at hγs
    change (deriv γ s*(R:ℂ)).im≠0
    rw [Complex.mul_im,Complex.ofReal_im,Complex.ofReal_re,mul_zero,zero_add]
    exact mul_ne_zero hγs hR.ne'
  refine ⟨⟨?_,?_,?_,?_⟩,f,hfd.continuousOn,hfi,rfl,
    ⟨1,fun i=>(i:ℝ),Nat.strictMono_cast,Nat.cast_zero,Nat.cast_one,?_⟩,?_,?_⟩
  · rw [he]; exact N4_5B.simple_ofRaw hp
  · rw [he,N4_5B.openTrace_ofRaw hp]
    rintro _ ⟨t,ht,rfl⟩
    exact ⟨f t,hH t ht,rfl⟩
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
  · intro i hi
    have hi0 : i=0 := Nat.lt_one_iff.1 hi
    subst i
    simpa using hfd
  · exact hderiv 0 ⟨le_rfl,zero_le_one⟩ hd0 hγ0
  · exact hderiv 1 ⟨zero_le_one,le_rfl⟩ hd1 hγ1

/-- A conformal image of a cap with a smooth edge transverse to its base
is an admissible comparison cap. -/
theorem image_smooth_cap_valid {C : Cap} (hC : C.valid)
    {γ : ℝ→ℂ} (hγedge : C.edge=Curve.ofFun (pt∘γ))
    (hγd : ContDiff ℝ ⊤ γ) (hγi : InjOn γ unitInterval)
    (hγ0 : γ 0=(C.l:ℂ)) (hγ1 : γ 1=(C.r:ℂ))
    (hγH : ∀ t∈Ioo (0:ℝ) 1,γ t∈H)
    (hγder0 : (derivWithin γ unitInterval 0).im≠0)
    (hγder1 : (derivWithin γ unitInterval 1).im≠0)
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
  have hγK : MapsTo γ unitInterval K := by
    intro s hs
    have he : pt (γ s)∈C.edge.trace := by
      rw [hγedge,trace_ofFun_closed (γ:=pt∘γ)
        (OnePoint.continuous_coe.continuousOn.comp hγd.continuous.continuousOn (mapsTo_univ _ _))]
      exact ⟨s,hs,rfl⟩
    have hc : pt (γ s)∈closure (onSphere C.inside) := by
      apply frontier_subset_closure
      rw [frontier_of_valid hC]
      exact Or.inl he
    rw [hcl] at hc
    obtain ⟨a,ha,he⟩ := hc
    exact (OnePoint.coe_injective he) ▸ ha
  have hγU : MapsTo (γ) unitInterval U := fun s hs=>hK (hγK hs)
  have hγc : ContinuousOn (γ) unitInterval := hγd.continuous.continuousOn
  have hγsphere : MapsTo (pt ∘ γ) unitInterval (closure (onSphere C.inside)) := fun s hs=>hcl.symm ▸ mem_image_of_mem _ (hγK hs)
  have hEdge : D.edge=Curve.ofFun (pt ∘ g ∘ γ) := by
    change C.edge.map F= _
    rw [hγedge]
    rw [map_ofFun_closed (γ := pt ∘ γ) (isCompact_univ.of_isClosed_subset isClosed_closure (subset_univ _)) hcont
      (OnePoint.continuous_coe.continuousOn.comp hγc (mapsTo_univ _ _)) hγsphere]
    rfl
  have hEc : D.edge.trace=F '' C.edge.trace := by
    rw [hEdge,trace_ofFun_closed (γ := pt ∘ g ∘ γ) (OnePoint.continuous_coe.continuousOn.comp
      (hg.continuousOn.comp hγc hγU) (mapsTo_univ _ _))]
    rw [hγedge]
    rw [trace_ofFun_closed (γ := pt ∘ γ) (OnePoint.continuous_coe.continuousOn.comp hγc (mapsTo_univ _ _)),image_image]
    rfl
  have hbaseL : C.l∈C.flat := ⟨le_rfl,(hC.1.trans hC.2.1).le⟩
  have hbaseR : C.r∈C.flat := ⟨(hC.1.trans hC.2.1).le,le_rfl⟩
  have hbase0 : (0:ℝ)∈C.flat := ⟨hC.1.le,hC.2.1.le⟩
  have hpsc : PieceSmoothCrosscut D.edge := by
    rw [hEdge]
    refine mapped_smooth_edge hγd hγi hγder0 hγder1 hU hg hγU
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

end IGBlueprint.Lib.N25_6
