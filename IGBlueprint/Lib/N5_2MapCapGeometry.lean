import IGBlueprint.Lib.N5_2MappedFlared
import IGBlueprint.Lib.N4_1FlatL

set_option autoImplicit false
noncomputable section
open Set Topology Complex

namespace IGBlueprint.Lib.N5_2
open IGBlueprint IGBlueprint.Lib.N4_1 IGBlueprint.Lib.N4_6FlaredCap

/-- A cap mapped by a complex coordinate with open image. -/
def imageCap (C : Cap) (g : ℂ → ℂ) (ho : IsOpen (g '' points C.inside)) : Cap :=
  ⟨(g C.l).re,(g C.r).re,C.edge.map (atInfinity g),⟨g '' points C.inside,ho⟩⟩

/-- The closed cap has no pole and in its finite coordinate is exactly
the closure of the complex interior. -/
theorem closed_cap_image {C : Cap} (hC : C.valid) :
    closure (onSphere C.inside)=pt '' closure (points C.inside) := by
  refine subset_antisymm ?_ ?_
  · intro z hz
    have hfin : z≠pole := fun he=>hC.2.2.2.2.2.2.2 (he ▸ hz)
    have hz' : pt (value z)=z := N17_2Chart.pt_value hfin
    refine ⟨value z,?_,hz'⟩
    rw [OnePoint.isOpenEmbedding_coe.isEmbedding.closure_eq_preimage_closure_image]
    change pt (value z)∈closure (onSphere C.inside)
    rw [hz']
    exact hz
  · exact image_closure_subset_closure_image OnePoint.continuous_coe

/-- An analytic image of an ordinary flared cap is again an admissible
physical comparison cap. Its base is an actual interval and its smooth
edge is transverse to that interval. -/
theorem image_flared_valid {c m h ρ : ℝ} (hm : 0 ≤ m) (hh : 0<h)
    (hl : c-ρ<0) (hr : 0<c+ρ) {g : ℂ → ℂ} {U : Set ℂ}
    (hU : IsOpen U) (hg : DifferentiableOn ℂ g U)
    (hK : let C := flaredCap c m h ρ hm hh; closure (points C.inside)⊆U)
    (hi : let C := flaredCap c m h ρ hm hh; InjOn g (closure (points C.inside)))
    (hH : MapsTo g H H) (h0 : g 0=0)
    (hreal : ∀ x∈Icc (c-ρ) (c+ρ),(g x).im=0)
    (hmono : StrictMonoOn (fun x : ℝ=>(g x).re) (Icc (c-ρ) (c+ρ)))
    (hd : ∀ x∈Icc (c-ρ) (c+ρ),∃ R : ℝ,0<R ∧ deriv g x=R) :
    let C := flaredCap c m h ρ hm hh
    ∃ ho : IsOpen (g '' points C.inside),
      let D := imageCap C g ho
      D.valid ∧ ContinuousOn (atInfinity g) (closure (onSphere C.inside)) ∧
      InjOn (atInfinity g) (closure (onSphere C.inside)) ∧
      onSphere D.inside=(atInfinity g) '' onSphere C.inside ∧
      D.edge.trace=(atInfinity g) '' C.edge.trace := by
  intro C
  have hC := flaredCap_valid hm hh hl hr
  have hρ : 0<ρ := by linarith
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
  have hγK : MapsTo (flaredArcF c m h ρ) unitInterval K := by
    intro s hs
    have he : pt (flaredArcF c m h ρ s)∈C.edge.trace := by
      change pt (flaredArcF c m h ρ s)∈(flaredArc c m h ρ).trace
      rw [flaredArc_eq,N4_7Dim.trace_ofRaw]
      exact ⟨⟨s,hs⟩,rfl⟩
    have hc : pt (flaredArcF c m h ρ s)∈closure (onSphere C.inside) := by
      apply frontier_subset_closure
      rw [frontier_of_valid hC]
      exact Or.inl he
    rw [hcl] at hc
    obtain ⟨a,ha,he⟩ := hc
    exact (OnePoint.coe_injective he) ▸ ha
  have hγU : MapsTo (flaredArcF c m h ρ) unitInterval U := fun s hs=>hK (hγK hs)
  have hγc : ContinuousOn (flaredArcF c m h ρ) unitInterval := (contDiff_flaredArcF c m h ρ).continuous.continuousOn
  have hγsphere : MapsTo (pt ∘ flaredArcF c m h ρ) unitInterval (closure (onSphere C.inside)) := fun s hs=>hcl.symm ▸ mem_image_of_mem _ (hγK hs)
  have hEdge : D.edge=Curve.ofFun (pt ∘ g ∘ flaredArcF c m h ρ) := by
    change (flaredArc c m h ρ).map F= _
    unfold flaredArc
    rw [map_ofFun_closed (γ := pt ∘ flaredArcF c m h ρ) (isCompact_univ.of_isClosed_subset isClosed_closure (subset_univ _)) hcont
      (OnePoint.continuous_coe.continuousOn.comp hγc (mapsTo_univ _ _)) hγsphere]
    rfl
  have hEc : D.edge.trace=F '' C.edge.trace := by
    rw [hEdge,trace_ofFun_closed (γ := pt ∘ g ∘ flaredArcF c m h ρ) (OnePoint.continuous_coe.continuousOn.comp
      (hg.continuousOn.comp hγc hγU) (mapsTo_univ _ _))]
    change _=F '' (Curve.ofFun (pt ∘ flaredArcF c m h ρ)).trace
    rw [trace_ofFun_closed (γ := pt ∘ flaredArcF c m h ρ) (OnePoint.continuous_coe.continuousOn.comp hγc (mapsTo_univ _ _)),image_image]
    rfl
  have hγ0 : flaredArcF c m h ρ 0=((c-ρ:ℝ):ℂ) := by
    unfold flaredArcF
    rw [Function.comp_apply,N6_3Nest.arcF_zero,←Complex.ofReal_neg,N4_6Flare.flare_real,sub_eq_add_neg]
  have hγ1 : flaredArcF c m h ρ 1=((c+ρ:ℝ):ℂ) := by
    unfold flaredArcF
    rw [Function.comp_apply,N6_3Nest.arcF_one,N4_6Flare.flare_real]
  have hbaseL : c-ρ∈Icc (c-ρ) (c+ρ) := ⟨le_rfl,by linarith⟩
  have hbaseR : c+ρ∈Icc (c-ρ) (c+ρ) := ⟨by linarith,le_rfl⟩
  have hbase0 : (0:ℝ)∈Icc (c-ρ) (c+ρ) := ⟨hl.le,hr.le⟩
  have hpsc : PieceSmoothCrosscut D.edge := by
    rw [hEdge]
    refine mapped_flared_edge hm hh hρ hU hg hγU (hi.mono hγK.image_subset) ?_ ?_ ?_ ?_ ?_
    · intro s hs
      apply hH
      change 0<(N4_6Flare.flare c m h (N6_3Nest.arcF ρ s)).im
      rw [N4_6Flare.flare_im]
      exact mul_pos hh (N6_3Nest.arcF_im_pos hρ hs)
    · rw [hγ0]; exact hreal _ hbaseL
    · rw [hγ1]; exact hreal _ hbaseR
    · rw [hγ0]; exact hd _ hbaseL
    · rw [hγ1]; exact hd _ hbaseR
  have hDl : D.l<0 := by
    change (g ((c-ρ:ℝ):ℂ)).re<0
    simpa [h0] using hmono hbaseL hbase0 hl
  have hDr : 0<D.r := by
    change 0<(g ((c+ρ:ℝ):ℂ)).re
    simpa [h0] using hmono hbase0 hbaseR hr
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
    have he : r '' C.flat=D.flat := ContinuousOn.image_Icc_of_monotoneOn (by change c-ρ ≤ c+ρ; linarith) hc hmono.monotoneOn
    rw [←he,image_image,image_image]
    apply image_congr
    intro x hx
    change realPt (r x)=pt (g x)
    exact congrArg pt (Complex.ext rfl (by simp [hreal x hx]))
  have hs : D.edge.start=realPt D.l := by
    rw [hEdge]
    let p : RawCurve := ⟨fun u=>pt (g (flaredArcF c m h ρ u)),continuousOn_iff_continuous_restrict.1
      (OnePoint.continuous_coe.continuousOn.comp (hg.continuousOn.comp hγc hγU) (mapsTo_univ _ _))⟩
    rw [N1_2.ofFun_eq_ofRaw (q := p) (fun _=>rfl),N4_3Rep.start_ofRaw]
    change pt (g (flaredArcF c m h ρ 0))=realPt D.l
    rw [hγ0]
    exact congrArg pt (Complex.ext rfl (by simpa using hreal _ hbaseL))
  have ht : D.edge.finish=realPt D.r := by
    rw [hEdge]
    let p : RawCurve := ⟨fun u=>pt (g (flaredArcF c m h ρ u)),continuousOn_iff_continuous_restrict.1
      (OnePoint.continuous_coe.continuousOn.comp (hg.continuousOn.comp hγc hγU) (mapsTo_univ _ _))⟩
    rw [N1_2.ofFun_eq_ofRaw (q := p) (fun _=>rfl),N4_3Rep.finish_ofRaw]
    change pt (g (flaredArcF c m h ρ 1))=realPt D.r
    rw [hγ1]
    exact congrArg pt (Complex.ext rfl (by simpa using hreal _ hbaseR))
  exact ⟨mapped_cap_valid hC hcont hFi hfin hD hI hEc hBc hDl hDr hpsc hs ht,hcont,hFi,hI,hEc⟩

end IGBlueprint.Lib.N5_2
