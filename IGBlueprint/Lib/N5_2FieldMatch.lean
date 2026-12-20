import IGBlueprint.Lib.N4_6PullCongr
import IGBlueprint.Lib.N5_2L

set_option autoImplicit false
noncomputable section
open Set Topology Complex

namespace IGBlueprint.Lib.N5_2
open IGBlueprint IGBlueprint.Lib.N4_6FieldCompose IGBlueprint.Lib.N4_6FieldRead
open IGBlueprint.Lib.N5_2L

/-- On a common fixed physical window, the inverse pocket launch and
the centered ambient identity launch read exactly the same field. The
forward and inverse real argument lifts cancel pointwise. -/
theorem common_pocket_field {k x y : ℝ} {W : Window} (hW : points W⊆H)
    {f g : ℂ → ℂ} {a b : ℂ → ℝ}
    (hf : DifferentiableOn ℂ f H) (hfi : InjOn f H) (hfm : MapsTo f H H) (ha : Lift H f a)
    (hg : DifferentiableOn ℂ g (points W)) (hgi : InjOn g (points W))
    (hgm : MapsTo g (points W) H) (hb : Lift (points W) g b)
    (hfg : ∀ z∈points W,f (g z+x)=z+y) (hab : ∀ z∈points W,a (g z+x)+b z=0)
    (H₀ : HField) :
    coordField W g b (chi k) (pullAdd hWin (fun z=>z+x) (fun _=>0) (coordField hWin f a (chi k) H₀)) =
      coordField W id (fun _=>0) (chi k) (pullAdd hWin (fun z=>z+y) (fun _=>0) H₀) := by
  let t (v : ℝ) (z : ℂ) := z+(v:ℂ)
  have htD (v : ℝ) : DifferentiableOn ℂ (t v) H := (differentiable_id.add_const _).differentiableOn
  have htI (v : ℝ) : InjOn (t v) H := fun _ _ _ _ h=>add_right_cancel h
  have htM (v : ℝ) : MapsTo (t v) H H := fun z hz=>add_real_mem hz v
  let α := fun z=> -chi k*a z
  let β := fun z=> -chi k*b z
  have hα : ContinuousOn α H := continuousOn_const.mul ha.1
  have hβ : ContinuousOn β (points W) := continuousOn_const.mul hb.1
  change pullAdd W g β (pullAdd hWin (t x) (fun _=>0) (pullAdd hWin f α H₀))=
    pullAdd W id (fun z=> -chi k*0) (pullAdd hWin (t y) (fun _=>0) H₀)
  rw [pullAdd_comp (U := hWin) (V := hWin) (W := W) (htD x) (htI x) (htM x) continuousOn_const hg hgi hgm hβ]
  simp only [zero_add]
  rw [pullAdd_comp (U := hWin) (V := hWin) (W := W) hf hfi hfm hα ((htD x).comp hg hgm) ((htI x).comp hgi hgm)
      ((htM x).comp hgm) hβ,
    pullAdd_comp (U := hWin) (V := hWin) (W := W) (htD y) (htI y) (htM y) continuousOn_const differentiableOn_id (injOn_id _)
      (show MapsTo id (points W) H from hW) continuousOn_const]
  apply pullAdd_congr_on H₀
  · exact hfg
  · intro z hz
    dsimp [α,β,t]
    rw [zero_add,←mul_add,hab z hz,mul_zero]

end IGBlueprint.Lib.N5_2
