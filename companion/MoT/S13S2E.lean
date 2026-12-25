import MoT.SrfChain

/-!
# 13.S2, part E: forgetting the curve is a measurable map of chains of surfaces
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set IGBlueprint

namespace MoT.S13S2

variable {γ : ℝ}

/-- From the surfaces with one curve to the surfaces without it. -/
theorem plain_forget : ∃ g : Chain (DBead γ 1) → Chain (Bead γ), Measurable g ∧ ∀ r, plainBeads γ (forget r) = g (beads γ r) := by
  let f : DBead γ 1 → Bead γ := Quot.lift (fun p => Bead.of γ p.1) (by
    rintro p q ⟨a, ha, rfl⟩
    exact Quot.sound ⟨a, ha, Prod.ext rfl (funext fun i => i.elim0)⟩)
  have hf : Measurable f := by
    refine fun S hS => ?_
    show MeasurableSet (DBead.mk γ ⁻¹' (f ⁻¹' S))
    exact ((Bead.measurable_of γ).comp measurable_fst) hS
  let g : Chain (DBead γ 1) → Chain (Bead γ) := Quotient.lift (fun r => Chain.mk (r.map f)) (by
    rintro r s ⟨e, h1, h2⟩
    have hS : ∀ (r : RawChain (DBead γ 1)) n, (r.map f n).isSome = (r n).isSome := fun r n => by simp [RawChain.map]
    refine Quotient.sound ⟨(Equiv.subtypeEquivRight fun n => by rw [hS]).trans (e.trans (Equiv.subtypeEquivRight fun n => by rw [hS])),
      fun n => ?_, fun n m => ?_⟩
    · have := h1 ⟨n.1, by rw [← hS]; exact n.2⟩
      have := congrArg f this
      simp only [RawChain.map, Option.get_map] at this ⊢
      exact this
    · have := h2 ⟨n.1, by rw [← hS]; exact n.2⟩ ⟨m.1, by rw [← hS]; exact m.2⟩
      simp only [RawChain.map, Option.get_map] at this ⊢
      exact this)
  have hg : Measurable g := by
    refine fun S hS => ?_
    show MeasurableSet (Chain.mk ⁻¹' (g ⁻¹' S))
    exact (Chain.measurable_mk.comp (RawChain.measurable_map hf)) hS
  refine ⟨g, hg, fun r => ?_⟩
  show Chain.mk _ = Chain.mk _
  congr 1
  funext i
  show ((r i).map _).map _ = ((r i).map _).map _
  cases r i <;> rfl

end MoT.S13S2
