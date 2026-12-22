import IGBlueprint.Lib.N27_3PanelDefs
import IGBlueprint.Lib.N4_6
import IGBlueprint.Lib.N4_6FieldCompose
import IGBlueprint.Lib.N4_6PullCongr

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

/-! Node 27.3: the two changes of coordinates used when an arm of the gate is read. -/

namespace IGBlueprint.Lib.N27_3

open IGBlueprint IGBlueprint.Lib

/-- The field read by a launch on a window: translating the field to the root and then reading
it on the middle cap is one change of coordinates of the restriction to the window. -/
theorem window_read {N : Nest} (hn : N.valid) {B : Launch} (hv : B.valid N)
    {W : Window} (hw : W ≤ hWin) (k x θ : ℝ)
    (hi : MapsTo (fun z => localCoord B.embed z + (x : ℂ))
        (points N.middle.inside) (points W)) (h : HField) :
    B.localField N k (pullAdd hWin (fun z => z + (x : ℂ)) (fun _ => θ * chi k) h) =
      pullAdd N.middle.inside
        (fun z => localCoord B.embed z + (x : ℂ))
        (fun z => θ * chi k - chi k * B.arg z) (restrictField W h) := by
  have hmo : points N.middle.inside ⊆ points N.outer.inside := fun w hw' => by
    obtain ⟨w', hw'', e⟩ := hn.2.2.2.2.2.2.1 ⟨w, hw', rfl⟩
    exact (OnePoint.coe_injective e) ▸ hw''
  have hhalf : ∀ w ∈ points N.middle.inside,
      B.embed (pt w) = pt (localCoord B.embed w) ∧ localCoord B.embed w ∈ H := by
    intro w hw'
    obtain ⟨u, hu, e⟩ := hv.2.2.2.2.1 ⟨w, hmo hw', rfl⟩
    have hlc : localCoord B.embed w = u := by
      show value (B.embed (pt w)) = u
      rw [← e]
      rfl
    exact ⟨by rw [hlc]; exact e.symm, hlc ▸ hu⟩
  have hgd : DifferentiableOn ℂ (localCoord B.embed) (points N.middle.inside) :=
    hv.2.2.2.2.2.2.1.mono hmo
  have hgi : InjOn (localCoord B.embed) (points N.middle.inside) := by
    intro u hu w hw' e
    have he : B.embed (pt u) = B.embed (pt w) := by rw [(hhalf u hu).1, (hhalf w hw').1, e]
    exact OnePoint.coe_injective (hv.2.2.2.1 (subset_closure ⟨u, hmo hu, rfl⟩)
      (subset_closure ⟨w, hmo hw', rfl⟩) he)
  have hgm : MapsTo (localCoord B.embed) (points N.middle.inside) (points hWin) :=
    fun w hw' => (hhalf w hw').2
  have harg : ContinuousOn B.arg (points N.middle.inside) := hv.2.2.2.2.2.2.2.1.1.mono hmo
  have hfd : DifferentiableOn ℂ (fun z => z + (x : ℂ)) (points hWin) :=
    (differentiable_id.add_const _).differentiableOn
  have hfi : InjOn (fun z => z + (x : ℂ)) (points hWin) := fun a _ b _ e => add_right_cancel e
  have hfm : MapsTo (fun z => z + (x : ℂ)) (points hWin) (points hWin) := fun z hz => by
    show 0 < (z + (x : ℂ)).im
    rw [Complex.add_im, Complex.ofReal_im, add_zero]
    exact hz
  show pullAdd _ (localCoord B.embed) (fun z => -chi k * B.arg z)
    (pullAdd hWin (fun z => z + (x : ℂ)) (fun _ => θ * chi k) h) = _
  rw [N4_6FieldCompose.pullAdd_comp hfd hfi hfm continuousOn_const hgd hgi hgm
    (show ContinuousOn (fun z => -chi k * B.arg z) _ from continuousOn_const.mul harg)]
  rw [← N4_6.pullAdd_id (V := W) hw (fun _ => 0) (fun _ => rfl) h]
  have hWm : MapsTo (fun z : ℂ => z) (points W) (points hWin) := fun z hz => hw hz
  rw [N4_6FieldCompose.pullAdd_comp (U := hWin) (V := W) (f := fun z => z) (a := fun _ => 0)
    differentiableOn_id (injOn_id _) hWm continuousOn_const (hgd.add_const _)
    (fun a ha b hb e => hgi ha hb (add_right_cancel e)) hi
    (show ContinuousOn (fun z => θ * chi k - chi k * B.arg z) _ from
      continuousOn_const.sub (continuousOn_const.mul harg))]
  refine N4_6FieldRead.pullAdd_congr_on h (fun z _ => rfl) (fun z _ => ?_)
  show θ * chi k + -chi k * B.arg z = 0 + (θ * chi k - chi k * B.arg z)
  ring

/-- A field given in the chart `f` and read through `g` is the field read through `f ∘ g`, up to
the branch of the argument. -/
theorem calibrated_read {U W V : Window} {f t g : ℂ → ℂ} {a d l : ℂ → ℝ}
    (hf : DifferentiableOn ℂ f (points W)) (hfi : InjOn f (points W))
    (hfu : MapsTo f (points W) (points U)) (ha : Lift (points W) f a)
    (hg : DifferentiableOn ℂ g (points V)) (hgi : InjOn g (points V))
    (hgw : MapsTo g (points V) (points W)) (hd : Lift (points V) g d)
    (he : EqOn t (f ∘ g) (points V)) (j : ℤ)
    (hj : ∀ z ∈ points V, l z = a (g z) + d z + (j : ℝ)*fullTurn)
    (k θ : ℝ) (h : Fld U) :
    pullAdd V g (fun z => (θ - (j : ℝ)*fullTurn)*chi k - chi k*d z)
        (coordField W f a (chi k) h) =
      pullAdd V t (fun z => θ*chi k - chi k*l z) h := by
  show pullAdd V g _ (pullAdd W f (fun z => -chi k * a z) h) = _
  rw [N4_6FieldCompose.pullAdd_comp hf hfi hfu
    (show ContinuousOn (fun z => -chi k * a z) _ from continuousOn_const.mul ha.1) hg hgi hgw
    (show ContinuousOn (fun z => (θ - (j : ℝ) * fullTurn) * chi k - chi k * d z) _ from
      continuousOn_const.sub (continuousOn_const.mul hd.1))]
  refine N4_6FieldRead.pullAdd_congr_on h he.symm (fun z hz => ?_)
  show -chi k * a (g z) + ((θ - (j : ℝ) * fullTurn) * chi k - chi k * d z) =
    θ * chi k - chi k * l z
  rw [hj z hz]
  ring

end IGBlueprint.Lib.N27_3
