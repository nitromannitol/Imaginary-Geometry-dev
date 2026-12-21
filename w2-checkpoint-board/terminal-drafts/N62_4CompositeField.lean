import IGBlueprint.Lib.N62_4FieldTransition
import IGBlueprint.Lib.N62_4DiskLaunch

set_option autoImplicit false
noncomputable section
open Set Topology
namespace IGBlueprint.Lib.N62_4
open N4_6FieldCompose N4_6FieldRead

/-- Two analytic coordinates with equal actual common-window field
readings still have equal readings after the same analytic refinement.
The argument addition is that of the logarithmic derivative. -/
theorem composite_field_read {k : ℝ} {V W : Window} {L₁ L₂ R : ℂ → ℂ}
    {θ₁ θ₂ a : ℂ → ℝ} {h₁ h₂ : HField}
    (h₁d : DifferentiableOn ℂ L₁ (points V)) (h₁i : InjOn L₁ (points V))
    (h₁m : MapsTo L₁ (points V) (points hWin))
    (h₂d : DifferentiableOn ℂ L₂ (points V)) (h₂i : InjOn L₂ (points V))
    (h₂m : MapsTo L₂ (points V) (points hWin))
    (hRd : DifferentiableOn ℂ R (points W)) (hRi : InjOn R (points W))
    (hRm : MapsTo R (points W) (points V))
    (hθ₁ : ContinuousOn θ₁ (points V)) (hθ₂ : ContinuousOn θ₂ (points V))
    (ha : ContinuousOn a (points W))
    (he : coordField V L₁ θ₁ (chi k) h₁=coordField V L₂ θ₂ (chi k) h₂)
    {F₁ F₂ : ℂ → ℂ} {b₁ b₂ : ℂ → ℝ}
    (hF₁ : EqOn F₁ (L₁ ∘ R) (points W)) (hF₂ : EqOn F₂ (L₂ ∘ R) (points W))
    (hb₁ : EqOn b₁ (fun z=>θ₁ (R z)+a z) (points W))
    (hb₂ : EqOn b₂ (fun z=>θ₂ (R z)+a z) (points W)) :
    coordField W F₁ b₁ (chi k) h₁=coordField W F₂ b₂ (chi k) h₂ := by
  unfold coordField at he ⊢
  have h := pullAdd_common_change h₁d h₁i h₁m h₂d h₂i h₂m hRd hRi hRm
    (hθ₁.const_mul (-chi k)) (hθ₂.const_mul (-chi k)) (ha.const_mul (-chi k)) he
  have harg₁ : EqOn (fun z=>-chi k*b₁ z) (fun z=>-chi k*θ₁ (R z)+ -chi k*a z) (points W) := by
    intro z hz
    change -chi k*b₁ z= -chi k*θ₁ (R z)+ -chi k*a z
    rw [hb₁ hz]
    ring
  have harg₂ : EqOn (fun z=>-chi k*b₂ z) (fun z=>-chi k*θ₂ (R z)+ -chi k*a z) (points W) := by
    intro z hz
    change -chi k*b₂ z= -chi k*θ₂ (R z)+ -chi k*a z
    rw [hb₂ hz]
    ring
  rw [pullAdd_congr_on h₁ hF₁ harg₁,pullAdd_congr_on h₂ hF₂ harg₂]
  exact h

end IGBlueprint.Lib.N62_4
