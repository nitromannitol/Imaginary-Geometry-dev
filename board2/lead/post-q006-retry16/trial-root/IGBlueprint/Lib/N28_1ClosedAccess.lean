import IGBlueprint.Lib.N28_1JordanGeom
import IGBlueprint.Lib.N23_1DiskAccess
import IGBlueprint.Lib.N24_5RayCore
import IGBlueprint.Lib.N24_5H

/-! The old Jordan closing point has only one access from its actual
exterior. Thus avoidance of the corresponding disk launch is avoidance
of the old physical closing point. -/

set_option autoImplicit false
noncomputable section
open Set Topology Metric
open scoped NNReal

namespace IGBlueprint.Lib.N28_1ClosedAccess
open N23_1 N30_1RayLoops

/-- The old closing point has a subsingleton source-circle fiber. -/
theorem closing_access_subsingleton {a : PlaneRay} (ha : a.generated) {u s : ℝ}
    (hus : u<s) (he : a.η u=a.η s) (hI : InjOn a.η (Ico u s))
    (hdom : a.domain s=unboundedComp (a.η '' Icc u s)) :
    (accesses (a.inv s) (pt (a.η s))).Subsingleton := by
  let J := a.η '' Icc u s
  let F := pt '' J
  let p := pt (a.η s)
  have hc := N24_5Ray.continuous_eta ha
  have hF : IsClosed F := ((isCompact_Icc.image_of_continuousOn hc.continuousOn).image OnePoint.continuous_coe).isClosed
  have hpart : F \ {p}=(pt∘a.η) '' Ioo u s := by
    ext z
    constructor
    · rintro ⟨⟨_,⟨v,hv,rfl⟩,rfl⟩,hn⟩
      have hu : u<v := lt_of_le_of_ne hv.1 (fun h=>hn (by rw [←h,he];rfl))
      have hs : v<s := lt_of_le_of_ne hv.2 (fun h=>hn (by rw [h];rfl))
      exact ⟨v,⟨hu,hs⟩,rfl⟩
    · rintro ⟨v,hv,rfl⟩
      refine ⟨⟨a.η v,⟨v,⟨hv.1.le,hv.2.le⟩,rfl⟩,rfl⟩,?_⟩
      intro hn
      have hv' := OnePoint.coe_injective (show pt (a.η v)=pt (a.η s) from hn)
      rw [←he] at hv'
      exact hv.1.ne' (hI ⟨hv.1.le,hv.2⟩ ⟨le_rfl,hus⟩ hv')
  have hconn : IsConnected (F\{p}) := by
    rw [hpart]
    exact (isConnected_Ioo hus).image _ (OnePoint.continuous_coe.comp hc).continuousOn
  have hcomp : IsComp Fᶜ (a.domain s) := by
    rw [hdom]
    exact ⟨pole,by rintro ⟨z,hz,heq⟩;exact OnePoint.coe_ne_infty z heq,rfl⟩
  have hf : Extended (a.inv s) disc (a.domain s) := (N24_5Ray.atTip_of_generated ha s).1.1
  have hfin : (componentsOf (F\{p})).Finite := by rw [N15_3Acc.componentsOf_eq hconn];exact finite_singleton _
  have h := SectorSeparation.accesses_le hF hcomp hf p hfin
  rw [N15_3Acc.componentsOf_eq hconn,encard_singleton] at h
  exact Set.encard_le_one_iff_subsingleton.1 h

/-- The radial launch is the unique access to the old terminal point. -/
theorem no_physical_return {a : PlaneRay} (ha : a.generated) {u s : ℝ}
    (hus : u<s) (he : a.η u=a.η s) (hI : InjOn a.η (Ico u s))
    (hdom : a.domain s=unboundedComp (a.η '' Icc u s))
    (hno : ∀ t>0,(a.inward s).tip t≠cis (a.w s)) : ∀ t>s,a.η t≠a.η s := by
  have hsub := closing_access_subsingleton ha hus he hI hdom
  intro t hst heq
  let d : ℝ≥0 := ⟨t-s,sub_nonneg.2 hst.le⟩
  have hd : 0<d := sub_pos.2 hst
  have hdt : s+(d:ℝ)=t := by change s+(t-s)=t;ring
  let r := a.inward s
  have hstep := ((ha t).2.2.2 s hst.le).2.2.2 d hdt.le
  have hread : a.inv s (pt (r.tip d))=pt (a.η s) := by rw [hstep.2.1,hdt,heq]
  have hW : Continuous r.W := continuous_const.sub (((N24_5.continuous_U_of_generated ha).comp (continuous_const.add NNReal.continuous_coe)).sub continuous_const)
  have hcl := RadSew.tip_mem_closure hW hstep.1
  have hnot : r.tip d∉D := by
    intro hD
    have h := N24_5Ray.mem_of_mem_D (N24_5Ray.atTip_of_generated ha s).1 hD
    rw [hread] at h
    exact N21_3.unboundedComp_subset _ h ⟨a.η s,mem_insert_of_mem _ ⟨s,(show s∈Iic s from le_rfl),rfl⟩,rfl⟩
  change r.tip d∈closure D at hcl
  rw [D,closure_ball _ one_ne_zero,mem_closedBall_zero_iff] at hcl
  have hcircle : r.tip d∈circle := mem_sphere_zero_iff_norm.2 (le_antisymm hcl (le_of_not_gt (fun h=>hnot (mem_ball_zero_iff.2 h))))
  have h1 : pt (r.tip d)∈accesses (a.inv s) (pt (a.η s)) := ⟨mem_image_of_mem pt hcircle,hread⟩
  have h2 : cpt (a.w s)∈accesses (a.inv s) (pt (a.η s)) :=
    ⟨SectorSeparation.cpt_mem_unitCircle _, (N24_5Ray.atTip_of_generated ha s).2⟩
  exact hno d hd (OnePoint.coe_injective (hsub h1 h2))

end IGBlueprint.Lib.N28_1ClosedAccess

#print axioms IGBlueprint.Lib.N28_1ClosedAccess.closing_access_subsingleton
#print axioms IGBlueprint.Lib.N28_1ClosedAccess.no_physical_return
