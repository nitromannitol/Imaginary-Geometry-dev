import IGBlueprint.Lib.N69_1FinWea
import IGBlueprint.Lib.N16_1Fin
import IGBlueprint.Lib.N9_4FinMirA

/-!
# Node 69.1: a chord near its start, all words

`early_ae`: a chord with a legal word has early weak cuts in an initial piece, or it visits the line at arbitrarily small times.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N69_1Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N15_1 (EarlyIn realClosure)

variable {K : ℝ} {w : Word}

theorem real_mem (x : ℝ) : realPt x ∈ realClosure := subset_closure ⟨x, rfl⟩

theorem ae_thin (hK : narrow K) (hw : w.legal) (ha : 0 ≤ w.cum .left 0) (hb : 0 ≤ w.cum .right 0) : ∀ᵐ c ∂chordal K w, Thin c.run := by
  have hK0 : 0 < K := by linarith [hK.1]
  have hc : crit K < 0 := N17_1Fin.crit_lt hK
  have hP := StageLaw.isProbabilityMeasure_chordal hK0 hw.1
  have hP' := N3_2.prob_adj hK0 (w.cum .left 0) (w.cum .right 0)
  have hm := N6_3.measurableSet_of_germ thin_germ
  have h1 : ∀ᵐ c ∂adjLaw K (w.cum .left 0) (w.cum .right 0), c ∈ ThinS := by
    filter_upwards [early_two hK ha (hc.trans_le hb), N16_1Fin.ae_halfChord hK0 (by linarith) (by linarith)] with c h h'
    exact thin_mem h
  have h2 : chordal K w ThinS = 1 := by
    rw [N9_1Fin.init_germ K w hK0 hw ThinS thin_germ]; exact (mem_ae_iff_prob_eq_one hm).1 h1
  have h3 : ∀ᵐ c ∂chordal K w, c ∈ ThinS := (mem_ae_iff_prob_eq_one hm).2 h2
  exact h3.mono fun c hc => thin_of hc

theorem early_ae (hK : narrow K) (hw : w.legal) : ∀ᵐ c ∂chordal K w, Thin c.run ∨ EarlyIn realClosure c := by
  have hK0 : 0 < K := by linarith [hK.1]
  have hr := N5_2.ready_of_legal hw
  have hav : 0 < avoid K := by unfold avoid; linarith [hK.1]
  rcases le_or_gt 0 (w.cum .left 0) with a | a
  · rcases le_or_gt 0 (w.cum .right 0) with b | b
    · exact (ae_thin hK hw a b).mono fun c h => Or.inl h
    · exact (N15_1.ae_early_real hK0 hr (b.trans hav) a).mono fun c h => Or.inr h
  · rcases le_or_gt (avoid K) (w.cum .right 0) with b | b
    · have e : w.swap.swap = w := by rcases w with ⟨l, r⟩; simp [Word.swap, List.map_map, Function.comp_def]
      have hs := N15_3.ordered_swap hw.1
      have hr' : w.swap.ready := N9_4Fin.ready_swap.2 hr
      have hP := StageLaw.isProbabilityMeasure_chordal hK0 hs
      have h1 := N15_1.ae_early_real hK0 hr' (by rw [N5_4.cum_swap]; exact a.trans hav) (by rw [N5_4.cum_swap]; exact hav.le.trans b)
      rw [← e, ← N16_1Fin.chordal_mirror hK0 hs]
      refine AeFactor.ae_map_of_ae (N61_1.measurable_cmap N3_2.continuous_mirror) (h1.mono fun c hc => Or.inr fun ε hε => ?_)
      obtain ⟨t, ht, h2⟩ := hc ε hε
      refine ⟨t, ht, ?_⟩
      have h3 : (c.map mirror).run t = mirror (c.run t) := by rw [N1_1.map_eq_cmap N1_1.iso_mirror]; exact N1_3.run_cmap N1_1.iso_mirror c t
      rw [h3]
      refine closure_mono ?_ (image_closure_subset_closure_image N3_2.continuous_mirror (mem_image_of_mem _ h2))
      rintro _ ⟨_, ⟨x, rfl⟩, rfl⟩; exact ⟨-x, (N5_4.mirror_realPt x).symm⟩
    · filter_upwards [N15_1.chord_clauses_gt4 K hK.1 w hr] with c hc
      obtain ⟨h, -⟩ := hc.2 fun s => by
        cases s
        · exact ⟨hw.2 .left 0 le_rfl, a.trans hav⟩
        · exact ⟨hw.2 .right 0 le_rfl, b⟩
      refine Or.inr fun ε hε => ?_
      obtain ⟨t, ht, x, -, h1⟩ := h .left ε hε
      exact ⟨t, ⟨ht.1, ht.2.trans_le (min_le_left _ _)⟩, h1 ▸ real_mem x⟩

end IGBlueprint.Lib.N69_1Fin
