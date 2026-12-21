import IGBlueprint.Lib.N5_4SubwindowField
import IGBlueprint.Lib.N4_6FieldRead

set_option autoImplicit false
noncomputable section

open Set MeasureTheory

namespace IGBlueprint.Lib.N5_4

theorem common_composed_field {k : ℝ} {O W : Window} {f g : ℂ → ℂ}
    {a b : ℂ → ℝ} (hO : points O ⊆ H)
    (hf : DifferentiableOn ℂ f H) (hfi : InjOn f H) (hfm : MapsTo f H H)
    (ha : Lift H f a)
    (hg : DifferentiableOn ℂ g (points W)) (hgi : InjOn g (points W))
    (hgm : MapsTo g (points W) (points O)) (hb : Lift (points W) g b)
    {h₁ h₂ : HField} (he : restrictField O h₁ = coordField O f a (chi k) h₂) :
    coordField W g b (chi k) h₁ =
      coordField W (f ∘ g) (fun z => a (g z)+b z) (chi k) h₂ := by
  let α := fun z => -chi k*a z
  let β := fun z => -chi k*b z
  have hα : ContinuousOn α (points O) := continuousOn_const.mul (ha.1.mono hO)
  have hβ : ContinuousOn β (points W) := continuousOn_const.mul hb.1
  have h₁c := N4_6FieldCompose.pullAdd_comp (U := hWin) (V := O) (W := W)
    differentiableOn_id (injOn_id _) (show MapsTo id (points O) H from hO)
    (continuousOn_const : ContinuousOn (fun _ : ℂ => (0:ℝ)) (points O))
    hg hgi hgm hβ h₁
  rw [N4_6.pullAdd_id hO _ (fun _ => rfl)] at h₁c
  have h₁e : pullAdd W g β (restrictField O h₁) = pullAdd W g β h₁ := by
    convert h₁c using 1
    congr 1
    · rfl
    · ext z
      simp
  have h₂c := N4_6FieldCompose.pullAdd_comp (U := hWin) (V := O) (W := W)
    (hf.mono hO) (hfi.mono hO) (hfm.mono hO subset_rfl) hα hg hgi hgm hβ h₂
  change pullAdd W g β h₁ = _
  rw [← h₁e,he]
  change pullAdd W g β (pullAdd O f α h₂) = _
  rw [h₂c]
  apply N4_6FieldRead.pullAdd_congr_on
  · exact EqOn.refl _ _
  · intro z hz
    dsimp [α,β]
    ring

end IGBlueprint.Lib.N5_4
