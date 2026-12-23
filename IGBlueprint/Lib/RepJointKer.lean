import IGBlueprint.Lib.N2_3Graph

/-!
# One jointly measurable graph for a measurable family of laws

Let `M p` be a law on `Z × Y` for each parameter `p`, measurable in `p` and a probability for `p ∈ D`
(`ProbKernelOn D M`). There is one jointly measurable `S : Θ × Y → Z` such that, for every `p ∈ D` for
which the first coordinate is almost surely some measurable function of the second one, `S (p, ·)` is
such a function. This is `N2_3Graph.exists_uniform_graph` (conditional kernel with a parameter) read
on the two coordinates.

* `exists_joint_graph`: `Z` standard Borel.
* `exists_joint_graph_decode`: `Z` coded by a measurable map into a standard Borel space, with a
  measurable decoder that is right almost surely. For path spaces that are not standard Borel.

The set `D` is arbitrary: it need not be measurable.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter

namespace IGBlueprint.Lib.RepJointKer

open IGBlueprint

variable {Θ Y Z : Type} [MeasurableSpace Θ] [MeasurableSpace Y]
  [MeasurableSpace.CountablyGenerated Y] [MeasurableSpace Z]

/-- **One jointly measurable graph**, target coded in a standard Borel space. -/
theorem exists_joint_graph_decode {C : Type} [MeasurableSpace C] [StandardBorelSpace C] [Nonempty C]
    {M : Θ → Measure (Z × Y)} {D : Set Θ} (hM : ProbKernelOn D M) {c : Z → C} (hc : Measurable c)
    {d : C → Z} (hd : Measurable d) (hdc : ∀ p ∈ D, ∀ᵐ x ∂M p, d (c x.1) = x.1) :
    ∃ S : Θ × Y → Z, Measurable S ∧ ∀ p ∈ D,
      (∃ G : Y → Z, Measurable G ∧ ∀ᵐ x ∂M p, G x.2 = x.1) → ∀ᵐ x ∂M p, S (p, x.2) = x.1 := by
  obtain ⟨S, hS, h⟩ := N2_3Graph.exists_uniform_graph_decode (F := fun _ (x : Z × Y) => x.2)
    (G := fun _ (x : Z × Y) => x.1) hM (measurable_snd.comp measurable_snd) hc
    (hc.comp (measurable_fst.comp measurable_snd)) (d := fun q => d q.2) (hd.comp measurable_snd) hdc
  exact ⟨S, hS, fun p hp hG => h p hp ⟨measurable_snd.aemeasurable, hG⟩⟩

/-- **One jointly measurable graph** for a measurable family of laws on `Z × Y`. -/
theorem exists_joint_graph [StandardBorelSpace Z] [Nonempty Z]
    {M : Θ → Measure (Z × Y)} {D : Set Θ} (hM : ProbKernelOn D M) :
    ∃ S : Θ × Y → Z, Measurable S ∧ ∀ p ∈ D,
      (∃ G : Y → Z, Measurable G ∧ ∀ᵐ x ∂M p, G x.2 = x.1) → ∀ᵐ x ∂M p, S (p, x.2) = x.1 :=
  exists_joint_graph_decode hM measurable_id measurable_id fun _ _ => Eventually.of_forall fun _ => rfl

end IGBlueprint.Lib.RepJointKer
