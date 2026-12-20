import IGBlueprint.Lib.N4_1Pull
import IGBlueprint.Lib.N4_1CorrH
import IGBlueprint.Lib.N4_6FieldRead
import IGBlueprint.Lib.N4_6

/-! Reading a smaller observation is compatible with the actual
coordinate field on the larger buffered window. -/

set_option autoImplicit false
noncomputable section

open Set MeasureTheory
open LQGMetric

namespace IGBlueprint.Lib.N5_4

theorem restrict_restrict {U V W : Window} (hWV : W ≤ V) (hVU : V ≤ U)
    (T : Fld U) : restrictField W (restrictField V T) = restrictField W T := by
  rw [N25_2.restrictField_eq hWV,N25_2.restrictField_eq hVU,
    N25_2.restrictDist_restrictDist hWV hVU,← N25_2.restrictField_eq (hWV.trans hVU)]

theorem restrict_coordField {U V W : Window} {f : ℂ → ℂ} {a : ℂ → ℝ} {q : ℝ}
    (hWV : W ≤ V) (hd : DifferentiableOn ℂ f (points V)) (hi : InjOn f (points V))
    (hm : MapsTo f (points V) (points U)) (ha : Lift (points V) f a) (T : Fld U) :
    restrictField W (coordField V f a q T) = coordField W f a q T := by
  let g := fun z => -q * a z
  have hg : ContinuousOn g (points V) := continuousOn_const.mul ha.1
  have hgi : LocallyIntegrableOn g (points V) := hg.locallyIntegrableOn V.isOpen.measurableSet
  have him : N4_1.imgWin V f hd hi ≤ U := image_subset_iff.2 hm
  have hder : ∀ z ∈ points V, deriv f z ≠ 0 := fun z hz => (ha.2 z hz).1
  change restrictField W (pullAdd V f g T) = pullAdd W f g T
  rw [N4_1.pullAdd_eq_pull hd hi him le_rfl hder hgi T,
    N4_1.pullAdd_eq_pull hd hi him hWV hder (hgi.mono_set hWV) T,
    N4_1.restrictField_add hWV,restrict_restrict hWV le_rfl,
    N4_1.restrictField_regular hWV hgi]

/-- The completed fields of a common corridor yield the same
observation on each smaller window. -/
theorem common_subwindow_field {k : ℝ} {O W : Window} {f : ℂ → ℂ} {a : ℂ → ℝ}
    (hO : points O ⊆ H) (hW : W ≤ O)
    (hf : DifferentiableOn ℂ f H) (hi : InjOn f H) (hm : MapsTo f H H)
    (ha : Lift H f a) {h₁ h₂ : HField}
    (he : restrictField O h₁ = coordField O f a (chi k) h₂) :
    restrictField W h₁ = coordField W f a (chi k) h₂ := by
  have he' := congrArg (restrictField W) he
  rw [restrict_restrict hW hO,restrict_coordField hW (hf.mono hO) (hi.mono hO)
    (hm.mono hO subset_rfl) ⟨ha.1.mono hO,fun z hz => ha.2 z (hO hz)⟩] at he'
  exact he'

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
  rw [show pullAdd O id (fun _ => 0) h₁ = restrictField O h₁ from
    N4_6.pullAdd_id hO _ (fun _ => rfl) h₁] at h₁c
  have h₁e : pullAdd W g β (restrictField O h₁) = pullAdd W g β h₁ := by
    simpa only [Function.id_comp,zero_add] using h₁c
  have h₂c := N4_6FieldCompose.pullAdd_comp (U := hWin) (V := O) (W := W)
    (hf.mono hO) (hfi.mono hO) (hfm.mono hO subset_rfl) hα hg hgi hgm hβ h₂
  change pullAdd W g β h₁ = _
  rw [← h₁e,he]
  change pullAdd W g β (pullAdd O f α h₂) = _
  rw [h₂c]
  apply N4_6FieldRead.pullAdd_congr_on
  · exact fun _ _ => rfl
  · intro z hz
    dsimp [α,β]
    ring


end IGBlueprint.Lib.N5_4
