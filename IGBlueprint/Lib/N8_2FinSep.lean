import IGBlueprint.Lib.StrongMarkovStage
import IGBlueprint.Lib.N8_2FinOlw
import IGBlueprint.Lib.N8_2FinCutL

/-!
# Node 8.2: at almost every time the driver is away from the images of the marks
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N8_2Fin

open IGBlueprint IGBlueprint.Lib.StrongMarkov
open IGBlueprint.Lib.N7_3Fin (Facts)

/-- The pairs (stage, time) at which the driver sits at the image of the mark `i` on the side `s`. -/
def Hs (s : Side) (i : ℕ) : Set (Stage × ℝ) :=
  {p | 0 ≤ p.2 ∧ ((p.2.toNNReal : ℝ≥0) : ℝ≥0∞) < p.1.life ∧ cW p.1 p.2.toNNReal = cV s i p.1 p.2.toNNReal}

theorem measurableSet_hs (s : Side) (i : ℕ) : MeasurableSet (Hs s i) := by
  have h0 : Measurable fun p : Stage × ℝ => p.2.toNNReal := measurable_real_toNNReal.comp measurable_snd
  have h1 : Measurable fun p : Stage × ℝ => (p.2.toNNReal, p.1) := h0.prodMk measurable_fst
  refine (measurableSet_le measurable_const measurable_snd).inter
    ((measurableSet_lt (h0.coe_nnreal_ennreal) (PathMeasurable.measurable_life.comp measurable_fst)).inter
      (measurableSet_eq_fun (measurable_cW_uncurry.comp h1) ((measurable_cV_uncurry s i).comp h1)))

theorem ae_sep {k : ℝ} (hk : ordinary k) {w : Word} (hw : w.ready) (s : Side) {i : ℕ}
    (hi : i < (w.atSide s).length) :
    ∀ᵐ t ∂(volume : Measure ℝ), 0 ≤ t → ∀ᵐ a ∂stageLaw k w,
      ((t.toNNReal : ℝ≥0) : ℝ≥0∞) < a.life → a.W t.toNNReal ≠ a.V s i t.toNNReal := by
  have : IsProbabilityMeasure (stageLaw k w) := isProb_stage hk.1 hw.1
  have h1 : ∀ᵐ a ∂stageLaw k w, volume (Prod.mk a ⁻¹' Hs s i) = 0 := by
    obtain ⟨e, X, hR, hX, hmap⟩ := Classical.epsilon_spec (StageLaw.exists_isStageLaw hk.1 hw.1)
    have e1 : stageLaw k w = e.law.map X := hmap.symm
    rw [e1]
    refine (ae_map_iff hX (p := fun a => volume (Prod.mk a ⁻¹' Hs s i) = 0)
      ((measurable_measure_prodMk_left (measurableSet_hs s i)) (measurableSet_singleton 0))).2 ?_
    obtain ⟨-, ⟨F, B, hEv⟩, hae⟩ := hR
    filter_upwards [hEv.2.2.2.2.2, hae] with ω hp hf
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hcL, hcR, -⟩ := hp
    have hcs : X ω ∈ ContStage := ⟨hf.1.1, hf.1.2.1⟩
    cases s with
    | left =>
      refine measure_mono_null (fun t ht => ?_) (hcL ⟨i, hi⟩)
      obtain ⟨h1, h2, h3⟩ := ht
      refine ⟨h1, h2, ?_⟩
      simp only [cW, cV, hcs, if_true] at h3
      exact h3
    | right =>
      refine measure_mono_null (fun t ht => ?_) (hcR ⟨i, hi⟩)
      obtain ⟨h1, h2, h3⟩ := ht
      refine ⟨h1, h2, ?_⟩
      simp only [cW, cV, hcs, if_true] at h3
      exact h3
  have h2 : (stageLaw k w).prod volume (Hs s i) = 0 :=
    (Measure.measure_prod_null (measurableSet_hs s i)).2 h1
  have h3 := Measure.ae_ae_comm (μ := stageLaw k w) (ν := (volume : Measure ℝ))
    (p := fun a t => (a, t) ∉ Hs s i) (measurableSet_hs s i).compl
  have h4 := h3.1 (Measure.ae_ae_of_ae_prod (measure_eq_zero_iff_ae_notMem.1 h2))
  filter_upwards [h4] with t ht ht0
  filter_upwards [ht, ae_stage hk hw] with a ha hf hlt he
  refine ha ⟨ht0, hlt, ?_⟩
  have hcs : a ∈ ContStage := ⟨hf.frozen.1, hf.frozen.2.1⟩
  simp only [cW, cV, hcs, if_true]
  exact he

end IGBlueprint.Lib.N8_2Fin
