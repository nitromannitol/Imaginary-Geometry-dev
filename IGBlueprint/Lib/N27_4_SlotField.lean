import IGBlueprint.Lib.N27_4GateReady
import IGBlueprint.Lib.N21_2PullRestrict
import IGBlueprint.Lib.N29_2ChartPullback

/-! The field read in one opening (Node 27.4, card 182). -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric Complex
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_4

open IGBlueprint IGBlueprint.Lib InteractingSLE

def slotField (W : Window) (N : Nest) (x θ k : ℝ) (u : Fld W) : Fld N.middle.inside :=
  pullAdd N.middle.inside (fun z => z + (x : ℂ)) (fun _ => θ * chi k) u

theorem slot_field {W : Window} {N : Nest} (hN : N.valid) (hw : W ≤ hWin)
    (x θ k : ℝ) (hs : (fun z => z + (x : ℂ)) '' points N.middle.inside ⊆ points W) :
    Measurable (slotField W N x θ k) ∧
    ∀ h : HField, slotField W N x θ k (restrictField W h) =
      restrictField N.middle.inside (Exist.flowField x (θ * chi k) h) := by
  have hmid : N.middle.inside ≤ hWin := N37_3.inside_le_hWin hN.2.1
  have hTd : ∀ S : Set ℂ, DifferentiableOn ℂ (fun z : ℂ => z + (x : ℂ)) S := fun S =>
    (differentiable_id.add_const _).differentiableOn
  have hTi : ∀ S : Set ℂ, InjOn (fun z : ℂ => z + (x : ℂ)) S := fun S a _ b _ h =>
    add_right_cancel h
  have hTm : MapsTo (fun z : ℂ => z + (x : ℂ)) (points N.middle.inside) (points W) := fun z hz =>
    hs ⟨z, hz, rfl⟩
  have hTH : MapsTo (fun z : ℂ => z + (x : ℂ)) (points hWin) (points hWin) := by
    intro z hz
    change 0 < (z + (x : ℂ)).im
    rw [Complex.add_im, Complex.ofReal_im, add_zero]
    exact hz
  constructor
  · have h1 := N29_2.measurable_pullAdd_chartFamily (Ω := Unit) (U := W) (V := N.middle.inside)
      (fun _ z => z + (x : ℂ)) (fun _ _ => θ * chi k) (fun _ => hTd _) (fun _ => hTi _)
      (fun _ => hTm) (fun _ _ => measurable_const) (fun _ => continuousOn_const)
      (fun _ _ => measurable_const)
    exact h1.comp (measurable_id.prodMk (measurable_const : Measurable fun _ : Fld W => ()))
  · intro h
    rw [← N42_1Translation.pullAdd_translate,
      N21_2.restrictField_pullAdd hmid (hTd _) (hTi _) hTH continuousOn_const h,
      ← N21_2.pullAdd_id_restrict hw h]
    unfold slotField
    rw [N4_6FieldCompose.pullAdd_comp differentiableOn_id (injOn_id _) (fun z hz => hw hz)
      continuousOn_const (hTd _) (hTi _) hTm continuousOn_const h]
    simp only [zero_add]
    rfl

end IGBlueprint.Lib.N27_4
