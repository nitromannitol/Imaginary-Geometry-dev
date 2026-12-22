import IGBlueprint.Lib.N25_6HarnackFamily
import IGBlueprint.Lib.N25_6TubeHull
import InteractingSLE.Spec.ZhanGT4.D9Upper
import InteractingSLE.SLE8.ReverseFlow
import InteractingSLE.Foundations.Topology.JaniszewskiHalfPlane

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric Complex
namespace IGBlueprint.Lib.N25_6
open IGBlueprint IGBlueprint.Lib QuantumZipper InteractingSLE

/-- The arbitrary compact cap supplies deterministic uniform bounds
for an exterior target's entire image under all contained hulls.
The upper real bound follows from the mapping-out hull bound; the
strictly positive lower height follows from Harnack propagation in
the connected complement of the already filled compact cap. -/
theorem uniform_tube_target {C : Cap} (hC : C.valid) {a : ℂ}
    (ha : a∈H) (hOut : a∉closure (points C.inside)) :
    ∃ δ M : ℝ,0<δ ∧ 0<M ∧ ∀ (W : ℝ→ℝ) (t : ℝ),Continuous W→W 0=0→0≤t→
      fwdHull W t⊆closure (points C.inside)∩H→
      δ≤(fwdMap W t a).im ∧ ‖fwdMap W t a‖≤M := by
  let K := closure (points C.inside)
  let U := H\K
  have hK : IsCompact K := N4_1.isCompact_closure_cap hC
  have hU : IsOpen U := QuantumZipper.isOpen_H.sdiff hK.isClosed
  have hUc : IsPreconnected U := by
    have he : H\fillH K=U := by rw [show fillH K=K∩H from fill_closed_cap hC];ext z;simp [U] <;> tauto
    rw [←he]
    exact HalfPlaneSep.isPreconnected_H_diff_fillH hK.isClosed hK.isBounded
  obtain ⟨B,hB⟩ := hK.isBounded.exists_norm_le
  let R := |B|+1
  have hR : 0<R := by positivity
  have hKR : K⊆closedBall (0:ℂ) R := by
    intro z hz
    rw [mem_closedBall_zero_iff]
    exact (hB z hz).trans (by dsimp [R];linarith [le_abs_self B])
  let f := fun i : {v : (ℝ→ℝ)×ℝ|Continuous v.1 ∧ v.1 0=0 ∧ 0≤v.2 ∧ fwdHull v.1 v.2⊆K∩H}=>
    fwdMap i.1.1 i.1.2
  have hsurvive (i : {v : (ℝ→ℝ)×ℝ|Continuous v.1 ∧ v.1 0=0 ∧ 0≤v.2 ∧ fwdHull v.1 v.2⊆K∩H}) :
      U⊆H\fwdHull i.1.1 i.1.2 := fun _ hz=>⟨hz.1,fun h=>hz.2 (i.2.2.2.2 h).1⟩
  have hf (i) : DifferentiableOn ℂ (f i) U :=
    (FwdHolo.differentiableOn_fwdMap i.2.1 i.2.2.2.1).mono (hsurvive i)
  have hm (i) (z : ℂ) (hz : z∈U) : 0<(f i z).im :=
    FwdHolo.mapsTo_fwdMap i.2.1 i.2.2.2.1 (hsurvive i hz)
  let z₀ : ℂ := ((2*R+1:ℝ):ℂ)*I
  have hz₀ : z₀∈U := by
    have him : z₀.im=2*R+1 := by simp [z₀,Complex.mul_im]
    refine ⟨by rw [show z₀∈H ↔ 0<z₀.im from Iff.rfl,him];positivity,?_⟩
    intro hz
    have h := mem_closedBall_zero_iff.1 (hKR hz)
    have h' := (Complex.im_le_norm z₀).trans h
    rw [him] at h'
    linarith
  have hfar (i) : 1≤(f i z₀).im := by
    have hcap := TipXE.two_mul_le_sq_of_fwdHull_subset i.2.1 i.2.2.1 i.2.2.2.1 hR
      ((i.2.2.2.2.trans inter_subset_left).trans hKR)
    have hInv := RS.fwdMapInv_fwdMap i.2.1 i.2.2.1 i.2.2.2.1 (hsurvive i hz₀)
    have hpos := hm i z₀ hz₀
    have hRev := TwoPoint.im_revMap_sq_le (SLE8.continuous_revDriver i.2.1 i.1.2) hpos i.2.2.2.1
    change (revMap (SLE8.revDriver i.1.1 i.1.2) i.1.2 (fwdMap i.1.1 i.1.2 z₀)).im^2≤
      (fwdMap i.1.1 i.1.2 z₀).im^2+4*i.1.2 at hRev
    rw [←SLE8.fwdMapInv_eq_revMap_revDriver i.2.1 i.2.2.1 i.2.2.2.1 hpos,hInv] at hRev
    have him : z₀.im=2*R+1 := by simp [z₀,Complex.mul_im]
    rw [him] at hRev
    by_contra! hlt
    nlinarith [sq_nonneg R]
  obtain ⟨δ,hδ,hδall⟩ := uniform_im_lower_of_connected hU hUc hf hm hz₀ zero_lt_one hfar a ⟨ha,hOut⟩
  refine ⟨δ,‖a‖+12*R,hδ,by positivity,?_⟩
  intro W t hW hW0 ht hK'
  let i : {v : (ℝ→ℝ)×ℝ|Continuous v.1 ∧ v.1 0=0 ∧ 0≤v.2 ∧ fwdHull v.1 v.2⊆K∩H} := ⟨(W,t),hW,hW0,ht,hK'⟩
  refine ⟨hδall i,?_⟩
  have hHull : fwdHull W t⊆closedBall (0:ℂ) R := (hK'.trans inter_subset_left).trans hKR
  have hw := ZhanGT4.abs_driver_sub_le hW ht hR hHull (by simp [hW0,hR.le]) (show t∈Icc 0 t from ⟨ht,le_rfl⟩)
  have hg := ZhanGT4.isMapOut_fwdMap_gen hW ht
  have hmap := hg.norm_sub_center_le (isHPHull_fwdHull hW ht) hR hHull
    (show a∈H\fwdHull W t from hsurvive i ⟨ha,hOut⟩)
  simp only [Complex.ofReal_zero,sub_zero] at hmap hw
  calc ‖fwdMap W t a‖=‖(fwdMap W t a+(W t:ℂ))-(W t:ℂ)‖ := by rw [add_sub_cancel_right]
    _≤‖fwdMap W t a+(W t:ℂ)‖+‖(W t:ℂ)‖ := norm_sub_le _ _
    _≤‖a‖+12*R := by rw [Complex.norm_real,Real.norm_eq_abs];linarith

end IGBlueprint.Lib.N25_6
