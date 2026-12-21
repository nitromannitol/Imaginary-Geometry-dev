import IGBlueprint.Lib.N62_4ProbeGraph
import IGBlueprint.Lib.N62_4FieldTransition

set_option autoImplicit false
noncomputable section
open Set Topology Complex
namespace IGBlueprint.Lib.N62_4
open N4_6FieldCompose N4_6FieldRead

/-- Translating both actual physical roots to zero carries their common
physical field into the common centered field, with the same derivative
argument of the exterior transition. -/
theorem probeField_common_shift {k x y : ℝ} {V W : Window}
    (hVH : V≤hWin) (hWH : W≤hWin)
    {T : ℂ→ℂ} {θ : ℂ→ℝ}
    (hTd : DifferentiableOn ℂ T (points V)) (hTi : InjOn T (points V))
    (hTm : MapsTo T (points V) (points hWin)) (hθ : ContinuousOn θ (points V))
    (hX : MapsTo (fun z : ℂ=>z+x) (points W) (points V))
    {h₁ h₂ : HField}
    (hfield : restrictField V h₁=pullAdd V T (fun z=>-chi k*θ z) h₂) :
    restrictField W (probeField x h₁)=
      coordField W (fun z=>T (z+x)-y) (fun z=>θ (z+x)) (chi k) (probeField y h₂) := by
  let X := fun z : ℂ=>z+x
  let Y := fun z : ℂ=>z+y
  let Q := fun z : ℂ=>T (z+x)-y
  have hXd : Differentiable ℂ X := differentiable_id.add_const _
  have hYd : Differentiable ℂ Y := differentiable_id.add_const _
  have hXi : Function.Injective X := fun _ _ he=>add_right_cancel he
  have hYi : Function.Injective Y := fun _ _ he=>add_right_cancel he
  have hXm : MapsTo X (points hWin) (points hWin) := fun z hz=>by
    change 0<(z+(x:ℂ)).im
    simpa using (show 0<z.im from hz)
  have hYm : MapsTo Y (points hWin) (points hWin) := fun z hz=>by
    change 0<(z+(y:ℂ)).im
    simpa using (show 0<z.im from hz)
  have hQd : DifferentiableOn ℂ Q (points W) := (hTd.comp hXd.differentiableOn hX).sub_const _
  have hQi : InjOn Q (points W) := fun z hz v hv he=>
    hXi (hTi (hX hz) (hX hv) (by change T (X z) - (y:ℂ) = T (X v) - (y:ℂ) at he; linear_combination he))
  have hQm : MapsTo Q (points W) (points hWin) := fun z hz=>by
    change 0<(T (z+x)-(y:ℂ)).im
    simpa using (show 0<(T (z+x)).im from hTm (hX hz))
  have hQarg : ContinuousOn (fun z=> -chi k*θ (X z)) (points W) :=
    (hθ.comp hXd.continuous.continuousOn hX).const_mul _
  have he := congrArg (pullAdd W X (fun _=>0)) hfield
  have hLeft : pullAdd W X (fun _=>0) (restrictField V h₁)=pullAdd W X (fun _=>0) h₁ := by
    rw [←N21_2.pullAdd_id_restrict hVH,pullAdd_comp differentiableOn_id (injOn_id _) hVH
      continuousOn_const hXd.differentiableOn hXi.injOn hX continuousOn_const]
    exact pullAdd_congr_on h₁ (fun _ _=>rfl) (fun _ _=>by simp)
  rw [hLeft,pullAdd_comp hTd hTi hTm (hθ.const_mul _) hXd.differentiableOn hXi.injOn hX continuousOn_const] at he
  unfold probeField coordField
  change restrictField W (pullAdd hWin X (fun _=>0) h₁)=
    pullAdd W Q (fun z=>-chi k*θ (X z)) (pullAdd hWin Y (fun _=>0) h₂)
  rw [N21_2.restrictField_pullAdd hWH hXd.differentiableOn hXi.injOn hXm continuousOn_const,
    pullAdd_comp hYd.differentiableOn hYi.injOn hYm continuousOn_const hQd hQi hQm hQarg,he]
  apply pullAdd_congr_on h₂
  · intro z hz
    change T (X z)=Y (Q z)
    dsimp [X,Y,Q]
    rw [sub_add_cancel]
  · intro z hz
    simp

end IGBlueprint.Lib.N62_4
