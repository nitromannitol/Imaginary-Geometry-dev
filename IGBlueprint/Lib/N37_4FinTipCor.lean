import IGBlueprint.Lib.N37_4FinTipAtr
import IGBlueprint.Lib.N10_3FinVal
import IGBlueprint.Lib.N23_1Chordal
import IGBlueprint.Lib.N37_3CapPath
import IGBlueprint.Lib.N10_8FinSep
import IGBlueprint.Lib.N15_6

/-!
# Node 37.4: the chord without forces up to the edge of a cap

`ae_core`: the chord is simple, goes from `0` to the pole and meets the real line only at `0`. `core_set`: the set of its points up to the edge of the
inner cap is compact, connected, contains `0` and lies in the closed cap, off the real line except for `0`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped Real NNReal ENNReal

namespace IGBlueprint.Lib.N37_4Fin

open IGBlueprint IGBlueprint.Lib

/-- Good chords. -/
structure Core (b : Curve) : Prop where
  simple : b.Simple
  chord : halfChord b
  real : b.realTrace = {0}

theorem ae_core {q : ℝ} (hq : flowing q) : ∀ᵐ x ∂paired q Word.bare, Core x.1 := by
  have hk : ordinary q := ⟨hq.1, hq.2.le⟩
  have hw := legal_bare
  have h1 : ∀ᵐ c ∂chordal q Word.bare, Core c := by
    filter_upwards [N10_3Fin.ae_chord hk hw, N23_1.ae_chordal_only_origin_of_admissible hk hw.1
      ⟨fun _ _ ⟨i, _⟩ => Fin.elim0 i, fun _ _ ⟨i, _⟩ => Fin.elim0 i⟩] with c h2 h3
    exact ⟨h2.2, h2.1, h3⟩
  rw [← N4_5ZT.paired_fst hq.1 hw.1] at h1
  exact ae_of_ae_map measurable_fst.aemeasurable h1

/-- **The chord up to the edge.** -/
theorem core_set {b : Curve} (hb : Core b) {N : Nest} (hN : N.valid) :
    IsCompact (value '' (b.through N.inner.edge.trace).trace) ∧ IsPreconnected (value '' (b.through N.inner.edge.trace).trace) ∧
      (0 : ℂ) ∈ value '' (b.through N.inner.edge.trace).trace ∧ value '' (b.through N.inner.edge.trace).trace ⊆ insert 0 H ∧
      value '' (b.through N.inner.edge.trace).trace ⊆ closure (points N.inner.inside) ∧
      ∃ z ∈ H, (b.through N.inner.edge.trace).finish = pt z := by
  have hA := hN.1
  have hsub := N37_3.through_trace_subset hA hb.chord.1 hb.chord.2.2
  have hpole : pole ∉ (b.through N.inner.edge.trace).trace := fun h => hA.2.2.2.2.2.2.2 (hsub h)
  have htr : (b.through N.inner.edge.trace).trace ⊆ b.trace := (N37_3.trace_through_subset b N.inner.edge.trace).trans
    (image_mono (Icc_subset_Icc_right (N37_3.firstTime_mem b _).2))
  have hc : IsCompact (b.through N.inner.edge.trace).trace := isCompact_Icc.image_of_continuousOn (N5_2Fin.continuousOn_run _)
  have hv : ContinuousOn value (b.through N.inner.edge.trace).trace := N10_8Fin.Wc.value_cont hpole
  have key : ∀ y ∈ (b.through N.inner.edge.trace).trace, y = pt (value y) ∧ value y ∈ insert 0 H := fun y hy => by
    have h1 : y = pt (value y) := (N11_1FinGeo.pt_value fun h => hpole (h ▸ hy)).symm
    refine ⟨h1, ?_⟩
    have h2 := hb.chord.2.2 (htr hy)
    rw [h1] at h2
    have h3 : 0 ≤ (value y).im := N10_8Fin.mem_closed.1 h2
    rcases h3.eq_or_lt with h4 | h4
    · left
      have h5 : value y = ((value y).re : ℂ) := Complex.ext rfl (by simp [← h4])
      have h6 : (value y).re ∈ b.realTrace := by
        show pt (((value y).re : ℝ) : ℂ) ∈ b.trace
        rw [← h5, ← h1]; exact htr hy
      rw [hb.real, mem_singleton_iff] at h6
      rw [h5, h6, Complex.ofReal_zero]
    · exact Or.inr h4
  have hstart : pt 0 ∈ (b.through N.inner.edge.trace).trace := by
    refine ⟨0, ⟨le_rfl, zero_le_one⟩, ?_⟩
    show (b.through N.inner.edge.trace).start = pt 0
    rw [← hb.chord.1]
    exact N31_6.start_part b 0 _
  refine ⟨hc.image_of_continuousOn hv, (isPreconnected_Icc.image _ (N5_2Fin.continuousOn_run _)).image _ hv, ⟨_, hstart, rfl⟩, ?_, ?_, ?_⟩
  · rintro _ ⟨y, hy, rfl⟩; exact (key y hy).2
  · rintro _ ⟨y, hy, rfl⟩
    rw [OnePoint.isOpenEmbedding_coe.isInducing.closure_eq_preimage_closure_image]
    show pt (value y) ∈ closure (onSphere N.inner.inside)
    rw [← (key y hy).1]; exact hsub hy
  · have hf : (b.through N.inner.edge.trace).finish ∈ (b.through N.inner.edge.trace).trace := ⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩
    obtain ⟨h1, h2⟩ := key _ hf
    refine ⟨_, h2.resolve_left fun h3 => ?_, h1⟩
    rw [h3] at h1
    have h4 : (b.through N.inner.edge.trace).finish = b.run (b.firstTime N.inner.edge.trace) := N1_1J.part_finish b 0 _
    have hT := N37_3.firstTime_mem b N.inner.edge.trace
    have h5 : b.firstTime N.inner.edge.trace = 0 := hb.simple hT ⟨le_rfl, zero_le_one⟩ (by rw [← h4, h1]; exact hb.chord.1.symm)
    have hcl : IsClosed (insert (1 : ℝ) {t ∈ unitInterval | b.run t ∈ N.inner.edge.trace}) := by
      refine isClosed_singleton.union ?_
      have hA' : IsClosed N.inner.edge.trace := (isCompact_Icc.image_of_continuousOn (N5_2Fin.continuousOn_run _)).isClosed
      exact (N5_2Fin.continuousOn_run b).preimage_isClosed_of_isClosed isClosed_Icc hA'
    have h6 : b.firstTime N.inner.edge.trace ∈ insert (1 : ℝ) {t ∈ unitInterval | b.run t ∈ N.inner.edge.trace} :=
      hcl.csInf_mem (insert_nonempty _ _) (N37_3.firstTime_bdd b _)
    rw [h5] at h6
    rcases h6 with h6 | h6
    · exact zero_ne_one h6
    · have h7 : realPt 0 ∈ N.inner.edge.trace := by
        have : b.run 0 = realPt 0 := by rw [show b.run 0 = pt 0 from hb.chord.1]; rfl
        rw [← this]; exact h6.2
      rcases N4_1Gap.realPt_edge hA h7 with h8 | h8
      · exact hA.1.ne h8.symm
      · exact hA.2.1.ne h8

end IGBlueprint.Lib.N37_4Fin
