import IGBlueprint.Fields

/-!
# Restriction of fields

The measurable structure of `Fld U` and the restriction of fields to a smaller window
(the same lemmas as in `N37_3`, without its imports, for use below node 2.3).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N2_3R

open IGBlueprint

/-! ### Restriction of fields -/

theorem measurable_fld_iff {U : Window} {α : Type} [MeasurableSpace α] {f : α → Fld U} :
    Measurable f ↔ ∀ φ : Test U, Measurable fun a => f a φ := by
  rw [measurable_iff_comap_le]
  show MeasurableSpace.comap f (MeasurableSpace.comap (fun (h : Fld U) (φ : Test U) => h φ)
    MeasurableSpace.pi) ≤ _ ↔ _
  rw [MeasurableSpace.comap_comp, ← measurable_iff_comap_le, measurable_pi_iff]
  rfl

/-- The inclusion of test functions, `𝓓(V) ⊆ 𝓓(U)`. -/
def incl (V U : Window) : Test V →L[ℝ] Test U :=
  TestFunction.monoCLM ℝ (n₁ := ⊤) (n₂ := ⊤) (Ω₁ := V) (Ω₂ := U)

theorem asTest_eq {U V : Window} (hVU : V ≤ U) (φ : Test V) : asTest U φ = incl V U φ := by
  have hval : ∀ z, (incl V U φ) z = φ z := fun z => by
    simp [incl, TestFunction.monoCLM_apply, hVU]
  have hex : ∃ ψ : Test U, ∀ z, ψ z = φ z := ⟨_, hval⟩
  have hs := Classical.epsilon_spec hex
  ext z
  exact (hs z).trans (hval z).symm

theorem restrictField_apply {U V : Window} (hVU : V ≤ U) (h : Fld U) (φ : Test V) :
    restrictField V h φ = h (asTest U φ) := by
  have hex : ∃ k : Fld V, ∀ φ : Test V, k φ = h (asTest U φ) :=
    ⟨h.comp (incl V U), fun φ => by
      show h (incl V U φ) = h (asTest U φ)
      rw [asTest_eq hVU]⟩
  exact Classical.epsilon_spec hex φ

theorem measurable_restrictField {U V : Window} (hVU : V ≤ U) :
    Measurable (restrictField V : Fld U → Fld V) := by
  refine measurable_fld_iff.2 fun φ => ?_
  have e : (fun h : Fld U => restrictField V h φ) = fun h => h (asTest U φ) :=
    funext fun h => restrictField_apply hVU h φ
  rw [e]
  exact measurable_fld_iff.1 measurable_id _

end IGBlueprint.Lib.N2_3R
