import IGBlueprint.Lib.N4_5
import IGBlueprint.Lib.N17_2Window
import Mathlib.Topology.Connected.LocallyConnected

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric Complex Function
namespace IGBlueprint.Lib.N59_2

/-- A crosscut inside an open upper-half-plane comparison set selects one
connected component containing the full endpoint half-disk collars. -/
theorem crosscut_component_with_collars {O : Set ℂ} (hO : IsOpen O) (hOH : O⊆H)
    {C : Curve} {x y εx εy : ℝ} (hx : C.start=realPt x) (hy : C.finish=realPt y)
    (hxε : 0<εx) (hyε : 0<εy)
    (hCx : ball (x:ℂ) εx∩H⊆O) (hCy : ball (y:ℂ) εy∩H⊆O)
    (hC : C.openTrace⊆pt '' O) :
    ∃ U : Set ℂ,IsRegion U ∧ U⊆O ∧ C.openTrace⊆pt '' U ∧
      ball (x:ℂ) εx∩H⊆U ∧ ball (y:ℂ) εy∩H⊆U := by
  let w := value ∘ C.run
  let S := w '' Ioo (0:ℝ) 1
  have hSO : S⊆O := by
    rintro _ ⟨t,ht,rfl⟩
    obtain ⟨z,hz,he⟩ := hC ⟨t,ht,rfl⟩
    change value (C.run t)∈O
    rw [←he]
    exact hz
  have hSc : ContinuousOn w (Icc 0 1) := by
    intro t ht
    have hfin : C.run t≠pole := by
      rcases eq_or_lt_of_le ht.1 with h|h
      · rw [←h,show C.run 0=C.start from rfl,hx]
        exact OnePoint.coe_ne_infty _
      rcases eq_or_lt_of_le ht.2 with h'|h'
      · rw [h',show C.run 1=C.finish from rfl,hy]
        exact OnePoint.coe_ne_infty _
      obtain ⟨z,hz,he⟩ := hC ⟨t,⟨h,h'⟩,rfl⟩
      rw [←he]
      exact OnePoint.coe_ne_infty _
    exact ((N4_5.continuousAt_value hfin).comp (N17_2Window.continuous_run C).continuousAt).continuousWithinAt
  have hS : IsPreconnected S := isPreconnected_Ioo.image w (hSc.mono Ioo_subset_Icc_self)
  let p := w (1/2)
  have hpS : p∈S := ⟨1/2,by norm_num,rfl⟩
  have hpO := hSO hpS
  let U := connectedComponentIn O p
  have hUo : IsOpen U := hO.connectedComponentIn
  have hUc : IsConnected U := isConnected_connectedComponentIn_iff.2 hpO
  have hUO : U⊆O := connectedComponentIn_subset _ _
  have hSU : S⊆U := hS.subset_connectedComponentIn hpS hSO
  have hCimage : C.openTrace⊆pt '' U := by
    rintro _ ⟨t,ht,rfl⟩
    obtain ⟨z,hz,he⟩ := hC ⟨t,ht,rfl⟩
    have hfin : C.run t≠pole := by rw [←he]; exact OnePoint.coe_ne_infty z
    exact ⟨w t,hSU ⟨t,ht,rfl⟩,N4_5.pt_value' hfin⟩
  have hcl : closure (Ioo (0:ℝ) 1)=Icc 0 1 := closure_Ioo zero_ne_one
  have hxS : (x:ℂ)∈closure S := by
    have h0 : (0:ℝ)∈closure (Ioo 0 1) := by rw [hcl]; exact unitInterval.zero_mem
    have hw0 : w 0=(x:ℂ) := by change value C.start=(x:ℂ); rw [hx]; rfl
    rw [←hw0]
    exact ((hSc 0 unitInterval.zero_mem).mono Ioo_subset_Icc_self).mem_closure_image h0
  have hyS : (y:ℂ)∈closure S := by
    have h1 : (1:ℝ)∈closure (Ioo 0 1) := by rw [hcl]; exact unitInterval.one_mem
    have hw1 : w 1=(y:ℂ) := by change value C.finish=(y:ℂ); rw [hy]; rfl
    rw [←hw1]
    exact ((hSc 1 unitInterval.one_mem).mono Ioo_subset_Icc_self).mem_closure_image h1
  have hcollar (r ε : ℝ) (hε : 0<ε) (hrS : (r:ℂ)∈closure S) (hrO : ball (r:ℂ) ε∩H⊆O) :
      ball (r:ℂ) ε∩H⊆U := by
    obtain ⟨z,hzB,hzS⟩ := mem_closure_iff.1 hrS _ isOpen_ball (mem_ball_self hε)
    have hz : z∈ball (r:ℂ) ε∩H := ⟨hzB,hOH (hSO hzS)⟩
    have hc : IsPreconnected (ball (r:ℂ) ε∩H) := ((convex_ball _ _).inter (convex_halfSpace_gt Complex.imLm.isLinear 0)).isPreconnected
    have h1 := hc.subset_connectedComponentIn hz hrO
    rw [←connectedComponentIn_eq (hSU hzS)] at h1
    exact h1
  exact ⟨U,⟨hUo,hUc⟩,hUO,hCimage,hcollar x εx hxε hxS hCx,hcollar y εy hyε hyS hCy⟩

end IGBlueprint.Lib.N59_2
