import IGBlueprint.Lib.N4_1Cap

/-! A launch reads its field from the field of a launch with larger image (Node 27.4, card 162). -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric Complex
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_4

open IGBlueprint IGBlueprint.Lib InteractingSLE

theorem within_field {N M : Nest} (hN : N.valid) (hM : M.valid)
    {X Y : Launch} (hX : X.valid N) (hY : Y.valid M)
    (hsub : localCoord Y.embed '' points M.middle.inside ⊆ localCoord X.embed '' points N.middle.inside)
    {k : ℝ} {h h' : HField} (he : X.localField N k h = X.localField N k h') :
    Y.localField M k h = Y.localField M k h' := by
  refine N4_1.localField_eq_of_agree hM hY k fun χ hχ => ?_
  have hsup := hχ.trans hsub
  have hmo := N4_1.middle_subset_outer hN
  have hl := hX.2.2.2.2.2.2.2.1
  have hd1 : DifferentiableOn ℂ (localCoord X.embed) (points N.middle.inside) :=
    hX.2.2.2.2.2.2.1.mono hmo
  obtain ⟨φ, hφ⟩ := N4_1.pullAdd_of_image (g := fun z => -(chi k) * X.arg z) hd1
    ((N4_1.injOn_localCoord hX).mono hmo) (fun z hz => (N4_1.embed_pt hX (hmo hz)).2)
    (fun z hz => (hl.2 z (hmo hz)).1) (continuousOn_const.mul (hl.1.mono hmo)) χ hsup
  have h1 : pullAdd N.middle.inside (localCoord X.embed) (fun z => -(chi k) * X.arg z) h φ =
      pullAdd N.middle.inside (localCoord X.embed) (fun z => -(chi k) * X.arg z) h' φ :=
    congrArg (fun F : Fld N.middle.inside => F φ) he
  rw [hφ, hφ] at h1
  exact add_right_cancel h1

end IGBlueprint.Lib.N27_4
