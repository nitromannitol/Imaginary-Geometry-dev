import IGBlueprint.Laws
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Measure.Typeclasses.SFinite
import IGBlueprint.Lib.N27_1_DecodePrefix

/-! 27.1: measurable selection of a witness, up to a null set. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_1
open IGBlueprint PiNat

theorem SelectRecord {X : Type} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ] [StandardBorelSpace X]
    {Y : Type} [MeasurableSpace Y] [StandardBorelSpace Y] [Nonempty Y]
    {B : Set (X × Y)} (hb : MeasurableSet B) :
    ∃ g : X → Y, Measurable g ∧ ∀ᵐ x ∂μ, (∃ y, (x,y) ∈ B) → (x,g x) ∈ B := by

  letI := upgradeStandardBorel X
  letI := upgradeStandardBorel Y
  have ha : AnalyticSet B := hb.analyticSet
  rw [AnalyticSet_def] at ha
  rcases ha with h | ⟨F, hF, hr⟩
  · obtain ⟨y0⟩ := ‹Nonempty Y›
    refine ⟨fun _ => y0, measurable_const, ae_of_all _ fun x ⟨y, hy⟩ => ?_⟩
    rw [h] at hy
    exact hy.elim
  · obtain ⟨w, hw, hae⟩ := DecodePrefix (μ := μ) (f := fun a => (F a).1) (continuous_fst.comp hF)
    refine ⟨fun x => (F (w x)).2, (continuous_snd.comp hF).measurable.comp hw, ?_⟩
    filter_upwards [hae] with x hx ⟨y, hy⟩
    rw [← hr] at hy
    obtain ⟨a, ha⟩ := hy
    have h1 : (F (w x)).1 = x := hx ⟨a, congrArg Prod.fst ha⟩
    have h2 : (x, (F (w x)).2) = F (w x) := Prod.ext h1.symm rfl
    rw [h2, ← hr]
    exact mem_range_self _

end IGBlueprint.Lib.N27_1
