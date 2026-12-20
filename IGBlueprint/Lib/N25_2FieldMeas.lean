import IGBlueprint.Fields

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology
namespace IGBlueprint.Lib.N25_2
open IGBlueprint
variable {U : Window}

theorem measurable_fld_iff {α : Type} [MeasurableSpace α] {f : α → Fld U} :
    Measurable f ↔ ∀ φ : Test U, Measurable fun a => f a φ := by
  rw [measurable_iff_comap_le]
  show MeasurableSpace.comap f (MeasurableSpace.comap (fun (h : Fld U) (φ : Test U) => h φ)
    MeasurableSpace.pi) ≤ _ ↔ _
  rw [MeasurableSpace.comap_comp, ← measurable_iff_comap_le, measurable_pi_iff]
  rfl

theorem measurable_eval (φ : Test U) : Measurable fun h : Fld U => h φ :=
  measurable_fld_iff.1 measurable_id φ


end IGBlueprint.Lib.N25_2
