import IGBlueprint.Lib.N62_4HeldFarCarrier
import IGBlueprint.Lib.N62_4SelectFar
import IGBlueprint.Lib.N62_4FarCutoff

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric
open scoped ENNReal
namespace IGBlueprint.Lib.N62_4

/-- For two fixed good held samples, the arbitrary common terminal
sector admits actual far probes in any prescribed pair of relative
exterior neighborhoods. Their full tests and proper holder mergers are
retained. This is the selection used before deterministic continuation. -/
theorem select_terminal_probes {k : ℝ} {E : Set (Word × (Curve × HField))}
    {w₁ w₂ : Word} {a₁ a₂ : Stage} {h₁ h₂ : HField} {xs ys : ℕ→ℝ}
    (hA : FarProbeFamily k E w₁ xs a₁ h₁) (hB : FarProbeFamily k E w₂ ys a₂ h₂)
    (hTop₁ : a₁.life=⊤) (hTop₂ : a₂.life=⊤)
    (hgood₁ : a₁∈PathMeasurable.good) (hgood₂ : a₂∈PathMeasurable.good)
    {s : Side} (hw₁ : w₁.total s∈Ioo (-2) (avoid k)) (hm₁ : -2<w₁.total s.opp)
    (hw₂ : w₂.total s∈Ioo (-2) (avoid k)) (hm₂ : -2<w₂.total s.opp)
    {r : ℝ} (hr : 0<r) {F G : SphereMap}
    (hF : ContinuousOn F (pt '' closure (halfDisk r)))
    (hG : ContinuousOn G (pt '' closure (halfDisk r)))
    (hF0 : F (pt 0)=pole) (hG0 : G (pt 0)=pole)
    (hFs : ∀ t∈Ioo 0 r,F (realPt (s.opp.sign*t))∈s.physicalRay)
    (hGs : ∀ t∈Ioo 0 r,G (realPt (s.opp.sign*t))∈s.physicalRay)
    (hd : Ioo 0 r⊆closure {t : ℝ | t∈Ioo 0 r ∧
      F (realPt (s.opp.sign*t))∈realPt '' range xs ∧ G (realPt (s.opp.sign*t))∈realPt '' range ys})
    {U V : Set Sph} (hU : U∈𝓝[closure half] pole) (hV : V∈𝓝[closure half] pole)
    (M : ℝ) {δ : ℝ} (hδ : 0<δ) :
    ∃ j : ℕ, M<(j:ℝ) ∧
      (∀ y : ℝ,(j:ℝ) < |y| → y∉w₁.marks ∧ ∀ s,Far w₁ s y) ∧
      (∀ y : ℝ,(j:ℝ) < |y| → y∉w₂.marks ∧ ∀ s,Far w₂ s y) ∧
      ∃ t∈Ioo 0 (min r δ),∃ i l : ℕ,
        F (realPt (s.opp.sign*t))=realPt (xs i) ∧
        G (realPt (s.opp.sign*t))=realPt (ys l) ∧
        xs i∈s.ray ∧ ys l∈s.ray ∧ (j:ℝ) < |xs i| ∧ (j:ℝ) < |ys l| ∧
        FarProbeTest k E j w₁ (xs i) a₁.path h₁ ∧ FarProbeTest k E j w₂ (ys l) a₂.path h₂ ∧
        (physicalProbe k w₁ (xs i) h₁).trace⊆U ∧ (physicalProbe k w₂ (ys l) h₂).trace⊆V := by
  obtain ⟨R,hR,hUR⟩ := exists_exterior_collar hU
  obtain ⟨S,hS,hVS⟩ := exists_exterior_collar hV
  obtain ⟨R₁,hR₁,hMarks₁⟩ := exists_marks_cutoff w₁
  obtain ⟨R₂,hR₂,hMarks₂⟩ := exists_marks_cutoff w₂
  obtain ⟨j,hj⟩ := exists_nat_gt (max M (max R (max S (max R₁ R₂))))
  have hMj : M<(j:ℝ) := (le_max_left _ _).trans_lt hj
  have hRj : R<(j:ℝ) := (le_max_left _ _).trans_lt ((le_max_right _ _).trans_lt hj)
  have hSj : S<(j:ℝ) := (le_max_left _ _).trans_lt ((le_max_right _ _).trans_lt ((le_max_right _ _).trans_lt hj))
  have hR₁j : R₁<(j:ℝ) := (le_max_left _ _).trans_lt ((le_max_right _ _).trans_lt ((le_max_right _ _).trans_lt ((le_max_right _ _).trans_lt hj)))
  have hR₂j : R₂<(j:ℝ) := (le_max_right _ _).trans_lt ((le_max_right _ _).trans_lt ((le_max_right _ _).trans_lt ((le_max_right _ _).trans_lt hj)))
  obtain ⟨t,ht,i,l,hFi,hGl,hi,hl,hxi,hyl,hTestA,hTestB⟩ := select_common_far hA hB hTop₁ hTop₂
    hw₁ hm₁ hw₂ hm₂ hr hF hG hF0 hG0 hFs hGs hd j j hδ
  rw [←PathMeasurable.path_eq_raw hgood₁] at hTestA
  rw [←PathMeasurable.path_eq_raw hgood₂] at hTestB
  obtain ⟨ha,haTop,haS,haMap⟩ := far_test_stage hTestA
  obtain ⟨hb,hbTop,hbS,hbMap⟩ := far_test_stage hTestB
  have hTrace₁ : (physicalProbe k w₁ (xs i) h₁).trace⊆closure half := by
    rw [haMap,N4_1.trace_map_compact (N4_1.isCompact_trace _) subset_rfl (N5_2.continuous_translate _).continuousOn]
    rintro _ ⟨z,hz,rfl⟩
    exact N5_2L.translate_closure (by simp) (N4_1.trace_path_subset ha hz)
  have hTrace₂ : (physicalProbe k w₂ (ys l) h₂).trace⊆closure half := by
    rw [hbMap,N4_1.trace_map_compact (N4_1.isCompact_trace _) subset_rfl (N5_2.continuous_translate _).continuousOn]
    rintro _ ⟨z,hz,rfl⟩
    exact N5_2L.translate_closure (by simp) (N4_1.trace_path_subset hb hz)
  refine ⟨j,hMj,fun y hy=>hMarks₁ y (hR₁j.trans hy),fun y hy=>hMarks₂ y (hR₂j.trans hy),
    t,ht,i,l,hFi,hGl,hi,hl,hxi,hyl,hTestA,hTestB,?_,?_⟩
  · intro z hz
    exact hUR ⟨hTrace₁ hz,fun h=>disjoint_left.mp hTestA.2.2.1 hz
      (image_mono (closedBall_subset_closedBall hRj.le) h)⟩
  · intro z hz
    exact hVS ⟨hTrace₂ hz,fun h=>disjoint_left.mp hTestB.2.2.1 hz
      (image_mono (closedBall_subset_closedBall hSj.le) h)⟩

end IGBlueprint.Lib.N62_4
