import IGBlueprint.Lib.N27_4_SlotField

/-! The slot field of a shifted coordinate field (Node 27.4, card 186). -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric Complex
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_4

open IGBlueprint IGBlueprint.Lib InteractingSLE

theorem slot_shift {W : Window} {N : Nest} (hw : W ≤ hWin)
    {x θ k c d : ℝ} (hs : (fun z => z + (x : ℂ)) '' points N.middle.inside ⊆ points W)
    {f : ℂ → ℂ} {α : ℂ → ℝ} (hd : DifferentiableOn ℂ f H) (hi : InjOn f H)
    (hf : MapsTo f H H) (hl : Lift H f α) (hc : c + θ * chi k = d) (h : HField) :
    slotField W N x θ k (coordField W f α (chi k) (shift h c)) =
      coordField N.middle.inside (fun z => f (z + (x : ℂ))) (fun z => α (z + (x : ℂ)))
        (chi k) (shift h d) := by
  have hu : MapsTo (fun z : ℂ => z + (x : ℂ)) (points N.middle.inside) (points W) :=
    fun z hz => hs ⟨z, hz, rfl⟩
  have hWH : points W ⊆ H := fun z hz => hw hz
  have hud : DifferentiableOn ℂ (fun z : ℂ => z + (x : ℂ)) (points N.middle.inside) :=
    (differentiable_id.add_const _).differentiableOn
  have hui : InjOn (fun z : ℂ => z + (x : ℂ)) (points N.middle.inside) :=
    fun a _ b _ h => add_right_cancel h
  have hd1 := hd.mono hWH
  have hi1 := hi.mono hWH
  have hl1 := hl.1.mono hWH
  have e1 : slotField W N x θ k (coordField W f α (chi k) (shift h c)) =
      pullAdd N.middle.inside (f ∘ fun z : ℂ => z + (x : ℂ))
        (fun z => -(chi k) * α (z + (x : ℂ)) + θ * chi k) (shift h c) :=
    N4_6FieldCompose.pullAdd_comp (U := hWin) (V := W) (W := N.middle.inside)
      (a := fun z => -(chi k) * α z) (b := fun _ => θ * chi k) hd1 hi1
      (fun z hz => hf (hWH hz)) (continuousOn_const.mul hl1) hud hui hu continuousOn_const
      (shift h c)
  have e2 : shift h c = shift (shift h d) (c - d) := by
    rw [N25_2Pin.shift_shift]
    congr 1
    ring
  have e3 := PlaneTurn.pullAdd_shift (U := hWin) (V := N.middle.inside)
    (f := f ∘ fun z : ℂ => z + (x : ℂ)) (g := fun z => -(chi k) * α (z + (x : ℂ)))
    (g' := fun z => -(chi k) * α (z + (x : ℂ)) + θ * chi k)
    (hd1.comp hud hu) (hi1.comp hui hu) (fun z hz => hf (hWH (hu hz)))
    (continuousOn_const.mul (hl1.comp hud.continuousOn hu)) (c - d) (c - d)
    (fun z _ => by
      show -(chi k) * α (z + (x : ℂ)) + θ * chi k = -(chi k) * α (z + (x : ℂ)) - (c - d)
      linarith) (shift h d)
  rw [sub_self, N25_2Pin.shift_zero] at e3
  rw [e1, e2, e3]
  rfl

end IGBlueprint.Lib.N27_4
