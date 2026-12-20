import IGBlueprint.Meetings

/-! At a genuine paired contact, the crossing predicate of the
blueprint excludes both signed opposite-side switches in every
admissible directed flattening. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology

namespace IGBlueprint.Lib.N30_1PassageSwitch

open IGBlueprint

/-- The two frequent imaginary-coordinate switches are precisely the
two side-specific switches used to define a crossing. -/
theorem no_switch_of_not_cross {a b : Passage} {s t : ℝ}
    (hp : a.pairedAt b s t) {f : Flattening} (hf : f.straight a s)
    (hn : ∀ e, ¬ a.crossesAt b s t e) :
    (¬ ((∃ᶠ u in 𝓝[<] t, 0 < (f.F (b.pos u)).im) ∧
          ∃ᶠ u in 𝓝[>] t, (f.F (b.pos u)).im < 0)) ∧
    (¬ ((∃ᶠ u in 𝓝[<] t, (f.F (b.pos u)).im < 0) ∧
          ∃ᶠ u in 𝓝[>] t, 0 < (f.F (b.pos u)).im)) := by
  constructor
  · intro h
    apply hn Side.left
    refine ⟨hp,f,hf,?_⟩
    simpa [Flattening.switched,Flattening.height,Side.sign,Side.opp] using h
  · intro h
    apply hn Side.right
    refine ⟨hp,f,hf,?_⟩
    simpa [Flattening.switched,Flattening.height,Side.sign,Side.opp] using h

end IGBlueprint.Lib.N30_1PassageSwitch
