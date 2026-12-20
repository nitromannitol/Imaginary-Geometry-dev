import IGBlueprint.Lib.N61_1PastHull
import IGBlueprint.Lib.N61_1Joint
import IGBlueprint.Lib.N61_1W

/-! The section having zero probability is itself an event in the history.
This permits the choice of a countable closed neighborhood of the marks
after the history and the path have been observed. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Classical
namespace IGBlueprint.Lib.N61_1
open IGBlueprint IGBlueprint.Lib.CurveBorel IGBlueprint.Lib.N2_9
attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable
  PathMeasurable.sph_borel

open IGBlueprint.Lib.StageMarkov InteractingSLE.LawUnique IGBlueprint.Lib.N2_1

variable {K : ℝ} {w : Word} {t : ℝ≥0}

theorem markov_avoid_section (hK : 0 < K) (hw : w.ordered) (ht : 0 < t)
    {E : Set (PSt w t × Curve)} (hE : MeasurableSet E) :
    ∀ᵐ a ∂stageLaw K w, (t : ℝ≥0∞) < a.life →
      chordal K (a.reword w t) (Prod.mk (toP w t a) ⁻¹' E) = 0 →
      (toP w t a, rpath w t a) ∉ E := by
  haveI : IsFiniteKernel (kP hK w t) := isFiniteKernel_kP hK w t
  let S := {p : PSt w t | kP hK w t p (Prod.mk p ⁻¹' E) = 0}
  have hm : Measurable fun p : PSt w t => kP hK w t p (Prod.mk p ⁻¹' E) :=
    Kernel.measurable_kernel_prodMk_left hE
  have hS : MeasurableSet S := hm (measurableSet_singleton 0)
  have hk (a : Stage) (hl : (t : ℝ≥0∞) < a.life) (hs : stSt w t a ∈ GoodStart) :
      toP w t a ∈ S ↔ chordal K (a.reword w t) (Prod.mk (toP w t a) ⁻¹' E) = 0 := by
    simp only [S,mem_setOf_eq,kP_apply,pos_kv w t hl,κ0_eq hK hs]
  have h' := ae_markov_null hK hw ht ((measurable_fst hS).inter hE)
    (fun a hl hs => by
      by_cases h : toP w t a ∈ S
      · exact measure_mono_null (preimage_mono inter_subset_right) ((hk a hl hs).mp h)
      · have he : Prod.mk (toP w t a) ⁻¹' (Prod.fst ⁻¹' S ∩ E) = ∅ := by
          ext c
          simp [h]
        rw [he,measure_empty])
  filter_upwards [h',ae_good hK hw ht] with a ha hg hl h0 hmem
  exact ha hl ⟨(hk a hl (hg hl)).mpr h0,hmem⟩

theorem ae_avoid_at_cut (hK : 0 < K) (hw : w.ordered) (ht : 0 < t)
    {N : Set ℝ} (hN : volume N = 0) {U : Set Sph} (hU : IsClosed U) :
    ∀ᵐ a ∂stageLaw K w, (t : ℝ≥0∞) < a.life →
      Continuous a.W → (a.reword w t).legal →
      (∃ δ > 0, nearMarks (a.reword w t) δ ⊆ U) →
      ∀ x ∈ N, x ∈ alive a.toDrive.realDriver t →
      ∀ s r, skips (rpath w t a) s r (bmap a.toDrive.realDriver t x) →
        ¬ r ≤ (rpath w t a).firstTime U := by
  obtain ⟨E,hE,hvol,hmem⟩ := exists_past_null_test w t hN
  filter_upwards [markov_avoid_section hK hw ht (measurable_jump_test hE hU)] with a ha
  intro hl hW hleg hδ x hx hal s r hskip hr
  refine ha hl ?_ ⟨s,r,_,hskip,hr,hmem a hl hW x hx hal⟩
  obtain ⟨δ,hδ,hsub⟩ := hδ
  obtain ⟨d,hd,havoid⟩ := ae_before_radius hK hleg
  have hh := havoid (min d δ) (lt_min hd hδ) (min_le_left _ _) _ (hvol (toP w t a))
  refine measure_mono_null ?_ (ae_iff.mp hh)
  rintro c ⟨s',r',z,hs',hr',hz⟩ h
  refine h s' r' z hs' ?_ hz
  apply le_firstTime_of hs'.1.2
  intro u hu hur hm
  have hcf : u < c.firstTime U := hur.trans_le hr'
  have hnot := rep_not_mem_of_lt c U (u := ⟨u,hu⟩) hcf
  apply hnot
  rw [← run_of_mem hu]
  apply hsub
  obtain ⟨h₁,h₂,m,h₃,h₄,h₅⟩ := hm
  exact ⟨h₁,h₂,m,h₃,h₄,h₅.trans (min_le_right _ _)⟩

end IGBlueprint.Lib.N61_1
