import IGBlueprint.Lib.N25_6PostCapLog
import IGBlueprint.Lib.N4_1CapAnchor
import InteractingSLE.Foundations.Loewner.ConformalImageFullClearance

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric Complex Bornology
open scoped Real
namespace IGBlueprint.Lib.N25_6
open IGBlueprint IGBlueprint.Lib InteractingSLE QuantumZipper ConformalImage

/-- Finite planar parametrization of the exact cap edge. -/
theorem cap_edge_param {C : Cap} (hC : C.valid) :
    ∃ γ : ℝ→ℂ,ContinuousOn γ (Icc 0 1)∧InjOn γ (Icc 0 1)∧
      γ 0=(C.l:ℂ)∧γ 1=(C.r:ℂ)∧
      (∀ t∈Ioo 0 1,γ t∈H)∧
      frontier (points C.inside)=γ '' Icc 0 1∪ofReal '' C.flat∧
      (∀ t∈Icc 0 1,pt (γ t)∈C.edge.trace) := by
  let γ := value∘C.edge.run
  have hγpt : ∀ t∈unitInterval,pt (γ t)=C.edge.run t := by
    intro t ht
    have hp : C.edge.run t≠pole := fun he=>N4_1.cap_edge_finite hC ⟨t,ht,he⟩
    rcases he : C.edge.run t with _|z
    · exact absurd he hp
    · change pt (value (C.edge.run t))=OnePoint.some z
      rw [he];rfl
  have hγc : ContinuousOn γ unitInterval := by
    intro t ht
    have hc : ContinuousAt value (C.edge.run t) := by
      rw [←hγpt t ht];exact N1_1.continuousAt_value _
    exact hc.comp_continuousWithinAt (N1_2.continuousOn_run C.edge t ht)
  have hγi : InjOn γ unitInterval := by
    intro s hs t ht he
    exact hC.2.2.1.1.1 hs ht (by rw [←hγpt s hs,←hγpt t ht,he])
  have hγtrace : C.edge.trace=pt '' (γ '' unitInterval) := by
    rw [image_image]
    exact (EqOn.image_eq (fun t ht=>hγpt t ht)).symm
  have hfr : frontier (points C.inside)=γ '' unitInterval∪ofReal '' C.flat := by
    apply (OnePoint.coe_injective (X:=ℂ)).image_injective
    change pt '' frontier (points C.inside)=pt '' (γ '' unitInterval∪ofReal '' C.flat)
    rw [←N30_1Chart.frontier_pt_image (S:=points C.inside) C.inside.isOpen (N4_1.isCompact_closure_cap hC)]
    change frontier (onSphere C.inside)=_
    rw [N4_1.frontier_of_valid hC,hγtrace,image_union,image_image,image_image]
    rfl
  have hγ0 : γ 0=(C.l:ℂ) :=
    OnePoint.coe_injective ((hγpt 0 unitInterval.zero_mem).trans hC.2.2.2.1)
  have hγ1 : γ 1=(C.r:ℂ) :=
    OnePoint.coe_injective ((hγpt 1 unitInterval.one_mem).trans hC.2.2.2.2.1)
  have hγH : ∀ t∈Ioo (0:ℝ) 1,γ t∈H := by
    intro t ht
    apply N1_1.pt_mem_half_iff.1
    exact hC.2.2.1.1.2.1 ⟨t,ht,(hγpt t (Ioo_subset_Icc_self ht)).symm⟩
  exact ⟨γ,hγc,hγi,hγ0,hγ1,hγH,hfr,fun t ht=>⟨t,ht,(hγpt t ht).symm⟩⟩

/-- The arbitrary protected outer arc bounds a Jordan face in the
current map-out coordinate. The moving target is outside its closure,
and the face is exactly the image of the residual outer cap. -/
theorem actual_post_cap {B C : Cap} (hB : B.valid) (hC : C.valid) (hBC : B.within C)
    {W : ℝ→ℝ} (hW : Continuous W) (hW0 : W 0=0) {s : ℝ} (hs : 0≤ s)
    (hHull : fwdHull W s⊆closure (points B.inside))
    {a : ℂ} (ha : a∈H) (haC : a∉closure (points C.inside)) :
    let k (z : ℂ) := fwdMap W s z+W s
    let F (z : ℂ) := fwdMapInv W s (z-W s)
    let G := reflectMapOut k
    ∃ U : Set ℂ,IsOpen U∧IsConnected U∧IsBounded U∧U⊆H∧
      LQGMetric.JordanMap.IsJordanCurve (frontier U)∧
      (∀ w∈H,F w∈points C.inside↔w∈U)∧
      k a∉closure U∧
      ∃ L : ℂ→ℂ,ContinuousOn L (closure U)∧DifferentiableOn ℂ L U∧
        (∀ w∈closure U,Complex.exp (L w)=I*(w-k a))∧
        (∀ x : ℝ,(x:ℂ)∈frontier U→L x=Complex.log (I*((x:ℂ)-k a)))∧
        G C.r∈frontier U := by
  intro k F G
  let E := fwdHull W s
  have hE := isHPHull_fwdHull hW hs
  have hk : IsMapOut E k := InteractingSLE.isMapOut_fwdMap hW hW0 hs
  have hFD : MapsTo F H (H\E) := by
    intro w hw
    have hsub : w-(W s:ℂ)∈H := by change 0<(w-(W s:ℂ)).im;rw [sub_im,ofReal_im,sub_zero];exact hw
    exact ⟨QuantumZipper.RS.fwdMapInv_mem_H hW hW0 hs hsub,
      (QuantumZipper.RS.fwdMapInv_mem_compl_fwdHull hW hW0 hs hsub).2⟩
  have hkF : ∀ w∈H,k (F w)=w := by
    intro w hw
    have hsub : w-(W s:ℂ)∈H := by change 0<(w-(W s:ℂ)).im;rw [sub_im,ofReal_im,sub_zero];exact hw
    dsimp [k,F];rw [QuantumZipper.RS.fwdMap_fwdMapInv hW hW0 hs hsub];ring
  have hFk : ∀ z∈H\E,F (k z)=z := by
    intro z hz
    dsimp [F,k];rw [add_sub_cancel_right];exact QuantumZipper.RS.fwdMapInv_fwdMap hW hW0 hs hz
  have hF : ContinuousOn F H := by
    intro w hw
    have hsub : w-(W s:ℂ)∈H := by change 0<(w-(W s:ℂ)).im;rw [sub_im,ofReal_im,sub_zero];exact hw
    exact (ContinuousAt.comp (g := fwdMapInv W s) (f := fun z:ℂ => z-(W s:ℂ)) (x := w)
      (((QuantumZipper.RS.differentiableOn_fwdMapInv hW hW0 hs _ hsub).differentiableAt
        (isOpen_H.mem_nhds hsub)).continuousAt) (by fun_prop)).continuousWithinAt
  obtain ⟨M,hM⟩ := exists_norm_fwdMapInv_sub_le hW hW0 hs
  have hMove : ∀ w∈H,‖F w-w‖≤M+|W s| := by
    intro w hw
    have hsub : w-(W s:ℂ)∈H := by change 0<(w-(W s:ℂ)).im;rw [sub_im,ofReal_im,sub_zero];exact hw
    calc
      ‖F w-w‖ = ‖(F w-(w-(W s:ℂ)))+(-(W s:ℂ))‖ := by congr 1;ring
      _ ≤ ‖F w-(w-(W s:ℂ))‖+‖-(W s:ℂ)‖ := norm_add_le _ _
      _ ≤ M+|W s| := by rw [norm_neg,Complex.norm_real,Real.norm_eq_abs];exact add_le_add (hM _ hsub) le_rfl
  obtain ⟨γ,hγc,hγi,hγ0,hγ1,hγH,hfr,hγedge⟩ := cap_edge_param hC
  have hBCl : closure (points B.inside)⊆closure (points C.inside) :=
    closure_mono (N4_1.points_subset_of_onSphere hBC.2.2.1)
  have hγD : ∀ t∈Ioo (0:ℝ) 1,γ t∈H\E := by
    intro t ht
    refine ⟨hγH t ht,fun hm=>?_⟩
    have hp : pt (γ t)∈closure (onSphere B.inside) :=
      map_mem_closure (f:=pt) OnePoint.continuous_coe (hHull hm) (mapsTo_image _ _)
    exact Set.disjoint_left.1 hBC.2.2.2 hp (hγedge t (Ioo_subset_Icc_self ht))
  have hProtect : ∀ x : ℝ,x≤C.l∨C.r≤x→∃ ρ>0,Disjoint (ball (x:ℂ) ρ) E := by
    intro x hx
    have hn : (x:ℂ)∉closure (points B.inside) := by
      intro hm
      have hf := N4_1.cap_real_mem_flat_of_closure hB hm
      rcases hx with hx|hx
      · exact (not_le_of_gt (hx.trans_lt hBC.1)) hf.1
      · exact (not_le_of_gt (hBC.2.1.trans_le hx)) hf.2
    obtain ⟨ρ,hρ,hd⟩ := Metric.isOpen_iff.1 isClosed_closure.isOpen_compl _ hn
    exact ⟨ρ,hρ,Set.disjoint_left.2 fun z hz he=>hd hz (hHull he)⟩
  obtain ⟨R,hR⟩ := (N4_1.isCompact_closure_cap hB).isBounded.subset_closedBall (0:ℂ)
  let u := G∘γ
  let l := (G C.l).re
  let r := (G C.r).re
  obtain ⟨hlr,huc,hui,hu0,hu1,huH,huEq⟩ := mapped_protected_arc hE hk hFk
    hγc hγi (hC.1.trans hC.2.1) hγ0 hγ1 hγD hProtect (hHull.trans hR)
  have hEdge : u '' Ioo (0:ℝ) 1=k '' (frontier (points C.inside)∩(H\E)) := by
    rw [huEq]
    congr 1
    ext z
    constructor
    · rintro ⟨t,ht,rfl⟩
      exact ⟨hfr.symm ▸ Or.inl ⟨t,Ioo_subset_Icc_self ht,rfl⟩,hγD t ht⟩
    · rintro ⟨hz,hzD⟩
      rw [hfr] at hz
      rcases hz with ⟨t,ht,rfl⟩|⟨x,hx,rfl⟩
      · refine ⟨t,⟨lt_of_le_of_ne ht.1 ?_,lt_of_le_of_ne ht.2 ?_⟩,rfl⟩
        · intro he;rw [←he,hγ0] at hzD;exact absurd (show (0:ℝ)<((C.l:ℝ):ℂ).im from hzD.1) (by simp)
        · intro he;rw [he,hγ1] at hzD;exact absurd (show (0:ℝ)<((C.r:ℝ):ℂ).im from hzD.1) (by simp)
      · exact absurd (show (0:ℝ)<((x:ℝ):ℂ).im from hzD.1) (by simp)
  have hMeet : (points C.inside∩(H\E)).Nonempty := by
    have hzD := hγD (1/2) (by norm_num)
    have hzfr : γ (1/2)∈frontier (points C.inside) :=
      hfr.symm ▸ Or.inl ⟨1/2,by norm_num,rfl⟩
    obtain ⟨ε,hε,hεD⟩ := Metric.isOpen_iff.1 hE.isOpen _ hzD
    obtain ⟨y,hy,hyC⟩ := mem_closure_iff.1 (frontier_subset_closure hzfr) _ isOpen_ball (mem_ball_self hε)
    exact ⟨y,hyC,hεD hy⟩
  let J := u '' Icc 0 1∪ofReal '' Icc l r
  let U := Sec6.innerSide J
  obtain ⟨hJ,hUo,hUc,hUb,hUH,hfrU,hFace⟩ := post_cap_face C.inside.isOpen
    ((N4_1.isCompact_closure_cap hC).isBounded.subset subset_closure)
    hF hFD hkF hFk hk.1.2.mapsTo hMove huc hui hlr hu0 hu1 huH hEdge hMeet
  have haD : a∈H\E := ⟨ha,fun he=>haC (hBCl (hHull he))⟩
  have hka : k a∈H := hk.1.2.mapsTo haD
  have hFka : F (k a)=a := hFk a haD
  have hkaU : k a∉closure U := by
    intro hm
    have him : F (k a)∈closure (points C.inside) :=
      ((hF (k a) hka).continuousAt (isOpen_H.mem_nhds hka)).continuousWithinAt.mem_closure hm (fun w hw=>(hFace w (hUH hw)).2 hw)
    exact haC (hFka ▸ him)
  have hflat : ∀ x∈Icc l r,(x:ℂ)∈frontier U := by
    intro x hx
    rw [hfrU]
    exact Or.inr ⟨x,hx,rfl⟩
  obtain ⟨L,hLc,hLd,hLe,hLf⟩ := jordan_face_target_log hUo hUc hUb (by rw [hfrU];exact hJ) hlr
    hflat hka hkaU
  have hR : G C.r∈frontier U := by
    rw [hfrU]
    exact Or.inl ⟨1,by norm_num,by show G (γ 1)=G C.r; rw [hγ1]⟩
  refine ⟨U,hUo,hUc,hUb,hUH,by rw [hfrU];exact hJ,hFace,hkaU,L,hLc,hLd,hLe,?_,hR⟩
  intro x hx
  rw [hfrU] at hx
  rcases hx with ⟨t,ht,he⟩|⟨y,hy,he⟩
  · rcases ht.1.eq_or_lt with h|h
    · rw [←h,hu0] at he
      rw [←ofReal_injective he]
      exact hLf _ (left_mem_Icc.2 hlr.le)
    rcases ht.2.eq_or_lt with h'|h'
    · rw [h',hu1] at he
      rw [←ofReal_injective he]
      exact hLf _ (right_mem_Icc.2 hlr.le)
    · have hh := huH t ⟨h,h'⟩
      rw [he] at hh
      exact absurd (show (0:ℝ)<((x:ℝ):ℂ).im from hh) (by simp)
  · exact hLf _ (ofReal_injective he ▸ hy)

end IGBlueprint.Lib.N25_6
