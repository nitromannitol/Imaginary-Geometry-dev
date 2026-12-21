import IGBlueprint.Lib.N28_2AffineBankField
import IGBlueprint.Lib.N29_2ChartPullback
import IGBlueprint.Lib.N4_1Pull
import IGBlueprint.Lib.N21_3Ext
import Mathlib.MeasureTheory.Function.FactorsThrough
import LQGMetric.Field.StandardBorelDistOn

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory
open LQGMetric SupercriticalConformalCovariance SupercriticalConformalCovariance.ZBConformal

namespace IGBlueprint.Lib.N28_2
open IGBlueprint PlaneTurn N4_1 N21_2

/-- A conformal trial zoom whose entire radius-three image lies in
the middle cap can be read from that cap alone. Its field equals
the literal restriction of the full affine half-plane pullback. -/
theorem cap_zoom_read_eq {a y : ℝ} (hy : 0<y) (H : HField)
    (hMap : MapsTo (fun z : ℂ=>(a:ℂ)+(y:ℂ)*z) (points (hCap 3)) (points (hCap (2*1)))) :
    pullAdd (hCap 3) (fun z=>(a:ℂ)+(y:ℂ)*z) (fun _=>0) (restrictField (hCap (2*1)) H)=
      restrictField (hCap 3) (distPullback (bank_zoom_bij a y hy) H) := by
  let W := hCap 3
  let C := hCap (2*1)
  let F := fun z : ℂ=>(a:ℂ)+(y:ℂ)*z
  let B := bank_zoom_bij a y hy
  have hW : W≤hWin := fun z hz=>(mem_of_points_hCap hz).1
  have hC : C≤hWin := fun z hz=>(mem_of_points_hCap hz).1
  have hd := B.1.mono hW
  have hi := B.2.injOn.mono hW
  let V := imgWin W F hd hi
  let B' := bij_imgWin hd hi
  have hVC : V≤C := image_subset_iff.2 hMap
  have hVU : V≤hWin := hVC.trans hC
  have hder (z : ℂ) (hz : z∈points W) : deriv F z≠0 := QuantumZipper.CA.deriv_ne_zero_of_injOn W.isOpen hd hi hz
  rw [pullAdd_eq_pull (Ob:=W) hd hi hVC le_rfl hder locallyIntegrableOn_zero,N21_2.restrictField_self,N25_2.regular_zero,add_zero]
  have hRest : restrictDist V (restrictField C H)=restrictField V H := by
    rw [←restrictField_eq hVC,N5_4.restrict_restrict hVC hC]
  rw [hRest]
  apply DFunLike.ext
  intro φ
  rw [distPullback_apply,N2_3R.restrictField_apply hVU,N2_3R.restrictField_apply hW,distPullback_apply]
  congr 1
  apply DFunLike.ext
  intro z
  rw [asTest_apply_of_le hVU]
  have he := N21_3.coe_confPushTest_restrict B B' hW (asTest hWin φ) φ (funext (asTest_apply_of_le hW φ))
  exact congrFun he z

/-- Measurably read a selected record-dependent affine trial zoom
from the retained middle-cap field, taking a Borel version beyond
the actual containment class. -/
theorem exists_measurable_cap_zoom {X : Type*} [MeasurableSpace X]
    (a y : X→ℝ) (ha : Measurable a) (hy₀ : Measurable y) :
    ∃ R : X×Fld (hCap (2*1))→Fld (hCap 3),Measurable R ∧
      ∀ x (hy : 0<y x),MapsTo (fun z : ℂ=>(a x:ℂ)+(y x:ℂ)*z) (points (hCap 3)) (points (hCap (2*1))) →
      ∀ H : HField,R (x,restrictField (hCap (2*1)) H)=
        restrictField (hCap 3) (distPullback (bank_zoom_bij (a x) (y x) hy) H) := by
  let S := {x : X // 0<y x ∧ MapsTo (fun z : ℂ=>(a x:ℂ)+(y x:ℂ)*z) (points (hCap 3)) (points (hCap (2*1)))}
  let F (x : S) (z : ℂ) := (a x.1:ℂ)+(y x.1:ℂ)*z
  have hW : hCap 3≤hWin := fun z hz=>(mem_of_points_hCap hz).1
  have hFd (x : S) : DifferentiableOn ℂ (F x) (points (hCap 3)) := (bank_zoom_bij (a x.1) (y x.1) x.2.1).1.mono hW
  have hFi (x : S) : InjOn (F x) (points (hCap 3)) := (bank_zoom_bij (a x.1) (y x.1) x.2.1).2.injOn.mono hW
  have hFm (z : ℂ) : Measurable fun x : S=>F x z :=
    ((Complex.continuous_ofReal.measurable.comp (ha.comp measurable_subtype_coe)).add
      ((Complex.continuous_ofReal.measurable.comp (hy₀.comp measurable_subtype_coe)).mul_const z))
  have hPull := N29_2.measurable_pullAdd_chartFamily (U:=hCap (2*1)) (V:=hCap 3) F (fun _ _=>0)
    hFd hFi (fun x=>x.2.2) (fun z _=>hFm z) (fun _=>continuousOn_const) (fun _ _=>measurable_const)
  let A := {u : X×Fld (hCap (2*1)) // u.1.1∈range (Subtype.val : S→X)}
  have hS (u : A) : 0<y u.1.1 ∧ MapsTo (fun z : ℂ=>(a u.1.1:ℂ)+(y u.1.1:ℂ)*z) (points (hCap 3)) (points (hCap (2*1))) := by
    obtain ⟨s,hs⟩ := u.2
    exact hs ▸ s.2
  let G (u : A) := pullAdd (hCap 3) (F ⟨u.1.1,hS u⟩) (fun _=>0) u.1.2
  have hG : Measurable G := hPull.comp ((measurable_snd.comp measurable_subtype_coe).prodMk
    ((measurable_fst.comp measurable_subtype_coe).subtype_mk))
  obtain ⟨R,hR,hEq⟩ := hG.exists_eq_measurable_comp (f:=(Subtype.val : A→X×Fld (hCap (2*1))))
  refine ⟨R,hR,fun x hy hm H=>?_⟩
  let u : A := ⟨(x,restrictField (hCap (2*1)) H),⟨⟨x,hy,hm⟩,rfl⟩⟩
  have he := congrFun hEq u
  change G u=R (x,restrictField (hCap (2*1)) H) at he
  rw [←he]
  exact cap_zoom_read_eq hy H hm

end IGBlueprint.Lib.N28_2
