import IGBlueprint.S33VisitsData
import IGBlueprint.Lib.N21_3Stop

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

/-! Node 33.2, task 27: a kept earlier raw record is read at a fixed time. -/

namespace IGBlueprint.Lib.N33_2

theorem KeptPreimage {Ω Y : Type} [mΩ : MeasurableSpace Ω] [MeasurableSpace Y]
    (U : Window) (P : Measure Ω) [IsProbabilityMeasure P] (e : Visits Ω Y) (he : e.valid U P)
    (F : Filtration ℝ≥0 mΩ) (hf : e.usual P F) (S : Ω → ℝ≥0∞)
    (hs : IsStoppingTime F S) (hl : ∀ᵐ x ∂P, S x < e.T x)
    (hk : ∀ j, ∃ g : ℝ≥0 × Y → Y, Measurable g ∧ ∀ᵐ x ∂P, ∀ t : ℝ≥0, e.cursor j x ≤ (t:ℝ≥0∞) →
      g (t,e.record t x) = e.record (e.cursor j x).toNNReal x) (j : ℕ) (u : ℝ≥0) (D : Set Ω)
    (hD : MeasurableSet[readSigma (P.restrict {x | e.cursor j x < e.T x}) (e.raw (e.cursor j))] D) :
    Known P (observed (e.record u))
      {x | e.cursor j x ≤ (u : ℝ≥0∞) ∧ e.cursor j x < e.T x ∧ x ∈ D} := by
  obtain ⟨hTm, hcm, -, -, -, f, hfm, hfa⟩ := he.1
  obtain ⟨g, hgm, hg⟩ := hk j
  obtain ⟨B, ⟨B', hB', hBB⟩, hDB⟩ := N21_3.known_of_readSigma _ _ hD
  have hDB' := (ae_restrict_iff'₀ (nullMeasurableSet_lt (hcm j) hTm)).1 hDB
  have hfu : Measurable fun y : Y => f (u,y) := hfm.comp measurable_prodMk_left
  have hc : Measurable fun y : Y => (f (u,y)).2.2.2 j :=
    (measurable_pi_apply j).comp (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp hfu)))
  have hv : Measurable fun y : Y => (f (u,y)).2.2.1 :=
    measurable_fst.comp (measurable_snd.comp (measurable_snd.comp hfu))
  have hgu : Measurable fun y : Y => g (u,y) := hgm.comp measurable_prodMk_left
  obtain ⟨G, hG⟩ : ∃ G : Set Y, G = {y | (f (u,y)).2.2.2 j ≤ (u:ℝ≥0∞) ∧
      (f (u,y)).2.2.2 j < (f (u,y)).2.2.1 ∧ ((f (u,y)).2.2.2 j, g (u,y)) ∈ B'} := ⟨_, rfl⟩
  have hGm : MeasurableSet G := by
    rw [hG]
    exact (measurableSet_le hc measurable_const).inter
      ((measurableSet_lt hc hv).inter (hB'.preimage (hc.prodMk hgu)))
  refine ⟨e.record u ⁻¹' G, ⟨G, hGm, rfl⟩, ?_⟩
  filter_upwards [hfa, hg, hDB'] with x h1 h2 h3
  have hc' : (f (u, e.record u x)).2.2.2 j = Visits.revealed (e.cursor j x) u := by rw [h1 u]
  have hv' : (f (u, e.record u x)).2.2.1 = Visits.revealed (e.T x) u := by rw [h1 u]
  rw [mem_preimage, hG]
  simp only [mem_setOf_eq]
  rw [hc', hv']
  by_cases hcu : e.cursor j x ≤ (u:ℝ≥0∞)
  · have hcr : Visits.revealed (e.cursor j x) u = e.cursor j x := if_pos hcu
    have hlt : e.cursor j x < Visits.revealed (e.T x) u ↔ e.cursor j x < e.T x := by
      unfold Visits.revealed
      split_ifs with h
      · exact Iff.rfl
      · exact ⟨fun _ => lt_of_le_of_lt hcu (not_le.1 h),
          fun _ => lt_of_le_of_lt hcu ENNReal.coe_lt_top⟩
    rw [hcr, hlt]
    refine and_congr Iff.rfl (and_congr_right fun hcT => ?_)
    rw [h2 u hcu, h3 hcT, ← hBB]
    exact Iff.rfl
  · have hcr : Visits.revealed (e.cursor j x) u = ⊤ := if_neg hcu
    rw [hcr]
    exact ⟨fun h => (hcu h.1).elim, fun h => absurd h.1 (by simp)⟩

end IGBlueprint.Lib.N33_2
