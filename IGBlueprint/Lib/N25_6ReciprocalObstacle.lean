import IGBlueprint.Lib.N4_5
import IGBlueprint.Lib.N25_6ExteriorTail
import IGBlueprint.Lib.N21_3ExtLog
import IGBlueprint.Lib.SphereRiemann

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric Complex
namespace IGBlueprint.Lib.N25_6
open IGBlueprint IGBlueprint.Lib InteractingSLE SupercriticalConformalCovariance N21_3
open IGBlueprint.Lib.SphereTopology

/-- The reciprocal coordinate of a connected compact spherical obstacle
in the exterior is a connected compact subset of the open disk.
In particular the closed physical lower hemisphere becomes an inner
obstacle containing zero, separated from the unit circle. -/
theorem reciprocal_obstacle {e : PlaneRay} {s : ℝ}
    (hf : reciprocalDisk (e.trace s) s (e.inv s))
    {L : Set Sph} (hLc : IsCompact L) (hLn : IsConnected L)
    (hLU : L⊆unboundedComp (e.trace s)) (hLp : pole∈L) :
    ∃ A : Set ℂ,IsCompact A∧IsConnected A∧A⊆ball 0 1∧0∈A∧
      (∀ w∈ball (0:ℂ) 1,w∈A↔e.inv s (pt w)∈L) := by
  let g := recipChart (e.inv s)
  let V := recipDom (e.trace s)
  have h0 := zero_mem_trace e s
  have hg : IsConformalBijection g (ball 0 1) V := by
    refine ⟨differentiableOn_recipChart hf h0,?_⟩
    show BijOn (recipChart (e.inv s)) (ball 0 1) (recipDom (e.trace s))
    rw [←image_recipChart hf h0]
    exact (injOn_recipChart hf h0).bijOn_image
  let inv := Function.invFunOn g (ball (0:ℂ) 1)
  have hi := isConformalBijection_invFunOn isOpen_ball hg
  let h := fun y : Sph=>value (invert y)
  have hn (y : Sph) (hy : y∈L) : y≠pt 0 := fun he=>
    unboundedComp_subset _ (hLU hy) ⟨0,h0,he.symm⟩
  have hh : ContinuousOn h L := by
    intro y hy
    have hfin : invert y≠pole := fun he=>hn y hy (by
      rw [←invert_invert y,he,invert_pole])
    obtain ⟨v,hv⟩:=OnePoint.ne_infty_iff_exists.1 hfin
    have hc : ContinuousAt value (invert y) := by rw [←hv];exact N4_5.continuousAt_value (OnePoint.coe_ne_infty v)
    exact (hc.comp continuous_invert.continuousAt).continuousWithinAt
  have hhV : MapsTo h L V := by
    intro y hy
    change invert (pt (value (invert y)))∈unboundedComp (e.trace s)
    rw [invert_pt_value_invert (hn y hy)]
    exact hLU hy
  let A := (inv∘h) '' L
  have hcont := hi.1.continuousOn.comp hh hhV
  have hA : IsCompact A := hLc.image_of_continuousOn hcont
  have hAc : IsConnected A := hLn.image _ hcont
  have hAs : A⊆ball (0:ℂ) 1 := by
    rintro _ ⟨y,hy,rfl⟩
    exact hi.2.mapsTo (hhV hy)
  have hgp : g 0=0:=recipChart_zero hf
  have hA0 : (0:ℂ)∈A := by
    refine ⟨pole,hLp,?_⟩
    change inv (value (invert pole))=0
    rw [invert_pole]
    change inv 0=0
    conv_lhs => rw [←hgp]
    exact hg.2.injOn.leftInvOn_invFunOn (mem_ball_self one_pos)
  refine ⟨A,hA,hAc,hAs,hA0,?_⟩
  intro w hw
  have hMap : e.inv s (pt w)∈unboundedComp (e.trace s) :=
    hf.1.1.2.2.1.mapsTo ⟨w,hw,rfl⟩
  have hne : e.inv s (pt w)≠pt 0 := fun he=>
    unboundedComp_subset _ hMap ⟨0,h0,he.symm⟩
  constructor
  · rintro ⟨y,hy,he⟩
    have hhg : g w=h y := by
      rw [←he]
      exact Function.invFunOn_eq (hg.2.surjOn (hhV hy))
    change value (invert (e.inv s (pt w)))=value (invert y) at hhg
    have hS := congrArg (fun v:ℂ=>invert (pt v)) hhg
    rw [invert_pt_value_invert hne,invert_pt_value_invert (hn y hy)] at hS
    exact hS.symm ▸ hy
  · intro hL
    refine ⟨e.inv s (pt w),hL,?_⟩
    change inv (g w)=w
    exact hg.2.injOn.leftInvOn_invFunOn hw

end IGBlueprint.Lib.N25_6
