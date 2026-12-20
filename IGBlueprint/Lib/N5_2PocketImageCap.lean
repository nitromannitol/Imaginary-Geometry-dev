import IGBlueprint.Lib.N5_2MapCapGeometry
import IGBlueprint.Lib.N5_2PocketReflection
import IGBlueprint.Lib.N4_6LaunchGeometry

set_option autoImplicit false
noncomputable section
open Set Filter Topology Complex

namespace IGBlueprint.Lib.N5_2
open IGBlueprint IGBlueprint.Lib.N4_1 IGBlueprint.Lib.N5_2L IGBlueprint.Lib.N4_6FlaredCap
open QuantumZipper.CA IGBlueprint.Lib.N5_3

/-- The forward pocket coordinate, shifted to the second seed in both
coordinates. Its reflected extension is used only near the genuine base. -/
def pocketForward (p : Pocket) (x y : ℝ) (z : ℂ) : ℂ :=
  schwarzReflect (localCoord p.chart) (z+x)-y

/-- On the half-plane and the finite genuine base, the reflected
coordinate is the actual sphere chart with the same two translations. -/
theorem pocketForward_eq {p : Pocket} {c : Curve} (hp : p.ofChord c) (x y : ℝ)
    {z : ℂ} (hz : 0<z.im ∨ z.im=0 ∧ z.re+x∈p.side.ray) :
    pt (pocketForward p x y z)=embedAt p.chart x y (pt z) := by
  have hbar : 0 ≤ (z+x).im := by
    rcases hz with h|⟨h,_⟩
    · simpa using h.le
    · simp [h]
  have hfin : p.chart (pt (z+x))≠pole := by
    rcases hz with hz|⟨hz,hr⟩
    · obtain ⟨w,_,he⟩ := (pocket_chart hp).2.2.1 (show pt (z+x)∈half from ⟨_,add_real_mem hz x,rfl⟩)
      rw [←he]
      exact OnePoint.coe_ne_infty w
    · have he : z+x=((z.re+x:ℝ):ℂ) := Complex.ext (by simp) (by simp [hz])
      rw [he,show pt (((z.re+x:ℝ):ℂ))=realPt (z.re+x) from rfl,(N4_5ZE.base_pt hp hr).1]
      exact OnePoint.coe_ne_infty _
  unfold pocketForward schwarzReflect embedAt
  rw [if_pos hbar]
  change pt (value (p.chart (pt (z+x)))-y)=translate (-(y:ℂ)) (p.chart (pt (z+x)))
  rw [←N17_2Chart.pt_value hfin]
  change pt (value (p.chart (pt (z+x)))-y)=pt (value (p.chart (pt (z+x)))+ -(y:ℂ))
  rw [sub_eq_add_neg]

/-- The forward image of any flared cap whose translated flat stays
on the genuine pocket base is an admissible physical cap. The closed
image lies entirely inside the pocket together with its genuine base. -/
theorem pocket_image_flared_cap {p : Pocket} {cHolder : Curve} (hp : p.ofChord cHolder)
    {x y : ℝ} (h0 : p.chart (realPt x)=realPt y)
    {c m h ρ : ℝ} (hm : 0 ≤ m) (hh : 0<h) (hl : c-ρ<0) (hr : 0<c+ρ)
    (hflat : ∀ t∈Icc (c-ρ) (c+ρ),t+x∈p.side.ray) :
    let C := flaredCap c m h ρ hm hh
    let g := pocketForward p x y
    ∃ ho : IsOpen (g '' points C.inside),
      let D := imageCap C g ho
      D.valid ∧ closure (onSphere D.inside)=embedAt p.chart x y '' closure (onSphere C.inside) ∧
      ContinuousOn (embedAt p.chart x y) (closure (onSphere C.inside)) ∧
      InjOn (embedAt p.chart x y) (closure (onSphere C.inside)) ∧
      onSphere D.inside=embedAt p.chart x y '' onSphere C.inside ∧
      D.edge.trace=embedAt p.chart x y '' C.edge.trace ∧
      MapsTo (translate (y:ℂ)) (closure (onSphere D.inside)) (onSphere p.dom∪p.base) := by
  intro C g
  have hC := flaredCap_valid hm hh hl hr
  obtain ⟨U,hU,hFd,hsub,hder,hEq⟩ := pocket_reflection hp
  let V := (fun z : ℂ=>z+x) ⁻¹' U
  have hV : IsOpen V := hU.preimage (continuous_id.add continuous_const)
  have hgd : DifferentiableOn ℂ g V := (hFd.comp (differentiable_id.add_const _).differentiableOn (mapsTo_preimage _ _)).sub_const _
  have hclosed (z : ℂ) (hz : z∈closure (points C.inside)) : 0<z.im ∨ z.im=0 ∧ z.re+x∈p.side.ray := by
    have hzH : z∈closure H := closure_mono (inside_le_hWin hC) hz
    change z∈closure QuantumZipper.H at hzH
    rw [InteractingSLE.closure_H] at hzH
    rcases (show 0 ≤ z.im from hzH).lt_or_eq with hpos|he
    · exact Or.inl hpos
    · have hzreal : z=(z.re:ℂ) := Complex.ext rfl (by simp [←he])
      have hmem : pt z∈closure (onSphere C.inside) := (closed_cap_image hC).symm ▸ mem_image_of_mem _ hz
      rw [hzreal] at hmem
      exact Or.inr ⟨he.symm,hflat _ (N4_6LaunchGeometry.cap_real_mem_flat hC hmem)⟩
  have hK : closure (points C.inside)⊆V := by
    intro z hz
    rcases hclosed z hz with hpos|⟨he,hray⟩
    · exact hsub (Or.inl (add_real_mem hpos x))
    · have he' : z+x=((z.re+x:ℝ):ℂ) := Complex.ext (by simp) (by simp [he])
      change z+x∈U
      rw [he']
      exact hsub (Or.inr ⟨_,hray,rfl⟩)
  have hgi : InjOn g (closure (points C.inside)) := by
    intro z hz z' hz' he
    have hzcl : pt (z+x)∈closure half := N4_5.pt_mem_closure_half (by
      rcases hclosed z hz with h|⟨h,_⟩
      · simpa using h.le
      · simp [h])
    have hzcl' : pt (z'+x)∈closure half := N4_5.pt_mem_closure_half (by
      rcases hclosed z' hz' with h|⟨h,_⟩
      · simpa using h.le
      · simp [h])
    have he' : embedAt p.chart x y (pt z)=embedAt p.chart x y (pt z') := by
      rw [←pocketForward_eq hp x y (hclosed z hz),←pocketForward_eq hp x y (hclosed z' hz')]
      exact congrArg pt he
    apply add_right_cancel (b := (x:ℂ))
    apply OnePoint.coe_injective
    exact hp.2.2.2.2.1.2 hzcl hzcl' (translate_injective (-(y:ℂ)) he')
  have hgm : MapsTo g H H := by
    intro z hz
    have hz' := add_real_mem hz x
    unfold g pocketForward schwarzReflect
    rw [if_pos hz'.le]
    change localCoord p.chart (z+x)-(y:ℂ)∈QuantumZipper.H
    simpa [sub_eq_add_neg] using add_real_mem ((N4_5J.pocket_facts hp).2.1 hz') (-y)
  have hzero : g 0=0 := by
    apply OnePoint.coe_injective
    change pt (pocketForward p x y 0)=pt 0
    rw [pocketForward_eq hp x y (z := 0) (Or.inr ⟨by simp,by simpa using hflat 0 ⟨hl.le,hr.le⟩⟩),embedAt_zero h0]
  have hreal (t : ℝ) (ht : t∈C.flat) : g t=(p.atReal (t+x)-y:ℝ) := by
    apply OnePoint.coe_injective
    change pt (pocketForward p x y t)=realPt (p.atReal (t+x)-y)
    rw [pocketForward_eq hp x y (z := (t:ℂ)) (Or.inr ⟨by simp,by simpa using hflat t ht⟩)]
    exact embedAt_real (fun y hy=>(N4_5ZE.base_pt hp hy).1) (hflat t ht)
  have hgd' (t : ℝ) (ht : t∈C.flat) : ∃ d : ℝ,0<d ∧ deriv g t=d := by
    obtain ⟨d,hd,he⟩ := hder _ (hflat t ht)
    refine ⟨d,hd,?_⟩
    unfold g pocketForward
    rw [deriv_sub_const,deriv_comp_add_const]
    simpa only [Complex.ofReal_add] using he
  have hmono : StrictMonoOn (fun t : ℝ=>(g t).re) C.flat := by
    intro a ha b hb hab
    change (g a).re<(g b).re
    rw [hreal a ha,hreal b hb,Complex.ofReal_re,Complex.ofReal_re]
    exact sub_lt_sub_right (pocket_atReal_strictMono hp (hflat a ha) (hflat b hb) (by linarith)) _
  obtain ⟨ho,hD,hcont,hFi,hI,hE⟩ := image_flared_valid hm hh hl hr hV hgd hK hgi hgm hzero
    (fun t ht=>by rw [hreal t ht]; simp) hmono hgd'
  let D := imageCap C g ho
  have hcl : closure (onSphere D.inside)=embedAt p.chart x y '' closure (onSphere C.inside) := by
    rw [closed_cap_image hC]
    have hFi : ContinuousOn (fun z=>pt (g z)) (closure (points C.inside)) :=
      OnePoint.continuous_coe.continuousOn.comp (hgd.continuousOn.mono hK) (mapsTo_univ _ _)
    have hcl' : (fun z=>pt (g z)) '' closure (points C.inside)=closure ((fun z=>pt (g z)) '' points C.inside) :=
      (ContinuousWithinAt.image_closure fun z hz=>(hFi z hz).mono subset_closure).antisymm
        (closure_minimal (image_mono subset_closure) ((isCompact_closure_cap hC).image_of_continuousOn hFi).isClosed)
    change closure (pt '' (g '' points C.inside))= _
    rw [image_image,←hcl',image_image]
    exact image_congr fun z hz=>pocketForward_eq hp x y (hclosed z hz)
  have hF : EqOn (atInfinity g) (embedAt p.chart x y) (closure (onSphere C.inside)) := by
    rw [closed_cap_image hC]
    rintro _ ⟨z,hz,rfl⟩
    exact pocketForward_eq hp x y (hclosed z hz)
  have hEdgeC : C.edge.trace⊆closure (onSphere C.inside) := by
    intro z hz
    apply frontier_subset_closure
    rw [frontier_of_valid hC]
    exact Or.inl hz
  refine ⟨ho,hD,hcl,hcont.congr hF.symm,hFi.congr hF,?_,?_,?_⟩
  · rw [hI]
    exact image_congr (hF.mono subset_closure)
  · rw [hE]
    exact image_congr (hF.mono hEdgeC)
  intro w hw
  rw [hcl,closed_cap_image hC] at hw
  obtain ⟨_,⟨z,hz,rfl⟩,rfl⟩ := hw
  have he : translate (y:ℂ) (embedAt p.chart x y (pt z))=p.chart (pt (z+x)) := by
    change translate (y:ℂ) (translate (-(y:ℂ)) (p.chart (pt (z+x))))=p.chart (pt (z+x))
    generalize p.chart (pt (z+x))=a
    induction a using OnePoint.rec with
    | infty => rfl
    | coe z =>
      change pt (z + -(y:ℂ) + y)=pt z
      congr 1
      ring
  rw [he]
  rcases hclosed z hz with hpos|⟨he,hray⟩
  · exact Or.inl (by rw [←N9_8.image_half hp]; exact ⟨pt (z+x),⟨_,add_real_mem hpos x,rfl⟩,rfl⟩)
  · right
    have he' : z+x=((z.re+x:ℝ):ℂ) := Complex.ext (by simp) (by simp [he])
    rw [he']
    exact ⟨realPt (z.re+x),⟨_,hray,rfl⟩,rfl⟩

end IGBlueprint.Lib.N5_2
