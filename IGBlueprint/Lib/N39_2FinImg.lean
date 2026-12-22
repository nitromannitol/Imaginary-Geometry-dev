import Mathlib

/-!
# Node 39.2: a measurable part of an image

`exists_meas_image`: a measurable set of positive measure has an image under a measurable map which contains a measurable
set with a preimage of positive measure.
-/

set_option autoImplicit false

open MeasureTheory Set Topology

namespace IGBlueprint.Lib.N39_2Fin

theorem exists_meas_image {X Y : Type} [mX : MeasurableSpace X] [StandardBorelSpace X] [MeasurableSpace Y]
    [StandardBorelSpace Y] {μ : Measure X} [IsFiniteMeasure μ] {φ : X → Y} (hφ : Measurable φ) {A : Set X}
    (hA : MeasurableSet A) (h0 : 0 < μ A) : ∃ G ⊆ φ '' A, MeasurableSet G ∧ 0 < μ (φ ⁻¹' G) := by
  let tY : TopologicalSpace Y := (upgradeStandardBorel Y).toTopologicalSpace
  have pY : PolishSpace Y := (upgradeStandardBorel Y).toPolishSpace
  have bY : BorelSpace Y := (upgradeStandardBorel Y).toBorelSpace
  let tX : TopologicalSpace X := (upgradeStandardBorel X).toTopologicalSpace
  have pX : PolishSpace X := (upgradeStandardBorel X).toPolishSpace
  have bX : BorelSpace X := (upgradeStandardBorel X).toBorelSpace
  obtain ⟨t', hle, hc, pX'⟩ := hφ.exists_continuous
  have hb : mX = @borel X t' := by
    rw [bX.measurable_eq]
    exact (borel_eq_borel_of_le pX' pX hle).symm
  let _ : TopologicalSpace X := t'
  have bX' : @BorelSpace X t' mX := @BorelSpace.mk X t' mX hb
  obtain ⟨K, hKA, hK, hK0⟩ := @MeasurableSet.exists_lt_isCompact_of_ne_top X mX μ t' _ A hA (measure_ne_top _ _) 0 h0
  refine ⟨φ '' K, image_mono hKA, ?_, hK0.trans_le (measure_mono (subset_preimage_image φ K))⟩
  exact (@IsCompact.image X Y t' tY K φ hK hc).isClosed.measurableSet

end IGBlueprint.Lib.N39_2Fin
