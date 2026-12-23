import IGBlueprint.Lib.N65_1FinGluR

/-!
# Node 65.1, the glue: the real point

The first line meets the real line at the time `T > t'`, at a point of the side `σ.opp`, and its image in the parent is real. `tip_off`: this image is not on the slit.
`early_off`: the line is not there before. `back`: a point of the closed half-plane behind the cut which goes to the same image is a real point of the side `σ.opp`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N65_1Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N42_1Fin (Reg StrandOK Geo Seen mem_segment)
open IGBlueprint.Lib.N47_3Fin (eta_im mem_cl)
open IGBlueprint.Lib.N59_1Fin (outward_eq)
open IGBlueprint.Lib.N7_3Fin (realPt_not_half)

variable {d : Fusion} {c : Candidate} {T t' : ℝ≥0} {x' : ℝ}

theorem img_trace {A : Curve} {F : SphereMap} (hF : ContinuousOn F A.trace) : (A.map F).trace = F '' A.trace :=
  N4_1.trace_map_compact (N4_1.isCompact_trace A) subset_rfl hF

/-- The outward map of a candidate is a real translation. -/
theorem outward_facts (hF : Fit d c) : Function.Injective c.outward ∧ ∀ p, c.outward p ∈ range realPt → p ∈ range realPt := by
  rw [outward_eq hF.valid.1 hF.valid.2.1]
  set r := N47_2Fin.Pie.root c
  refine ⟨?_, fun p hp => ?_⟩
  · intro p q h
    induction p using OnePoint.rec with
    | infty => induction q using OnePoint.rec with
      | infty => rfl
      | coe z => exact absurd h.symm (OnePoint.coe_ne_infty _)
    | coe y => induction q using OnePoint.rec with
      | infty => exact absurd h (OnePoint.coe_ne_infty _)
      | coe z => exact congrArg pt (add_right_cancel (OnePoint.coe_injective h : y + (r:ℂ) = z + (r:ℂ)))
  · obtain ⟨x, hx⟩ := hp
    induction p using OnePoint.rec with
    | infty => exact absurd hx (OnePoint.coe_ne_infty _)
    | coe y =>
      refine ⟨x - r, ?_⟩
      have h1 : (x:ℂ) = y + (r:ℂ) := OnePoint.coe_injective hx
      show pt _ = pt y
      congr 1; push_cast; rw [h1]; ring

theorem walks_sub (hF : Fit d c) (s : Side) : (c.walks d.K d.w d.g s).trace ⊆ closure half := by
  obtain ⟨r, h⟩ := hF.late
  have h1 := h.comp.2.1
  cases s
  · exact h1.2.2.1.2.2
  · exact h1.2.2.2.1.2.2

/-- **The image is not on the slit.** -/
theorem tip_off (hF : Fit d c) (hT : (T : ℝ≥0∞) < (str d c).life) (hr : place d c (pt ((str d c).η T)) ∈ range realPt) :
    (slt d c).state.chart (pt ((str d c).η T)) ∉ (slt d c).state.past.trace := by
  have hreg := hF.ok.reg
  have hg := hF.slit.geo
  obtain ⟨hinj, hback⟩ := outward_facts hF
  have h1 : place d c (pt ((str d c).η T)) ∈ (c.front d.K d.w d.g (Fusion.side d)).trace := by
    refine N49_3Fin.trace_prefix (hF.pre T hT) ?_
    rw [img_trace ((place_cont hF).mono (N47_3Fin.seg_sub hreg hT.le))]
    exact mem_image_of_mem _ (mem_segment hreg T le_rfl)
  have h2 : (c.front d.K d.w d.g (Fusion.side d)).trace = place d c '' (c.walks d.K d.w d.g (Fusion.side d)).trace :=
    img_trace (A := c.walks d.K d.w d.g (Fusion.side d)) ((place_cont hF).mono (walks_sub hF _))
  rw [h2] at h1
  obtain ⟨q, hq, h3⟩ := h1
  have h4 : (slt d c).state.chart q = (slt d c).state.chart (pt ((str d c).η T)) := hinj h3
  obtain ⟨y, hy⟩ := hback _ hr
  rw [← h4]
  rw [← hy] at h4
  rcases N7_3Fin.closed_cases (walks_sub hF _ hq) with h5 | h5 | ⟨z, rfl⟩
  · exact absurd (h4 ▸ (hg.up h5).1) (realPt_not_half _)
  · rw [h5, hg.inf] at h4; exact absurd h4.symm (N42_1Fin.realPt_ne_pole _)
  · have hz : z ≠ 0 := by
      rintro rfl
      rw [N7_3Fin.realPt_zero, hg.tip] at h4
      exact realPt_not_half _ (h4 ▸ hF.slit.tip)
    exact hF.slit.off _ z hz hq

/-- The point is seen from the slit. -/
theorem tip_seen (hx : x' ∈ (Fusion.side d).opp.ray) (he : (str d c).η T = (x' : ℝ))
    (h : (slt d c).state.chart (pt ((str d c).η T)) ∉ (slt d c).state.past.trace) :
    pt ((str d c).η T) ∈ Seen (slt d c).state.chart (slt d c).state.past := by
  rw [he] at h ⊢
  exact .inr (.inr (.inr ⟨_, x', hx, rfl, h⟩))

/-- A point of the closed half-plane with the same image is the same point. -/
theorem same_point (hF : Fit d c) (hT : (T : ℝ≥0∞) < (str d c).life) (hr : place d c (pt ((str d c).η T)) ∈ range realPt)
    (hx : x' ∈ (Fusion.side d).opp.ray) (he : (str d c).η T = (x' : ℝ)) {q : Sph} (hq : q ∈ closure half)
    (h : place d c q = place d c (pt ((str d c).η T))) : q = realPt x' := by
  have hg := hF.slit.geo
  obtain ⟨hinj, hback⟩ := outward_facts hF
  have h0 := tip_off hF hT hr
  have h4 : (slt d c).state.chart q = (slt d c).state.chart (pt ((str d c).η T)) := hinj h
  have hs : q ∈ Seen (slt d c).state.chart (slt d c).state.past := by
    rcases N7_3Fin.closed_cases hq with h5 | h5 | ⟨z, rfl⟩
    · exact .inl h5
    · exact .inr (.inl h5)
    · rcases lt_trichotomy z 0 with hz | hz | hz
      · exact .inr (.inr (.inr ⟨.left, z, by show 0 < (-1:ℝ) * z; linarith, rfl, by rw [h4]; exact h0⟩))
      · exact .inr (.inr (.inl (by rw [hz]; exact N7_3Fin.realPt_zero)))
      · exact .inr (.inr (.inr ⟨.right, z, by show 0 < (1:ℝ) * z; linarith, rfl, by rw [h4]; exact h0⟩))
  rw [hg.inj_seen hs (tip_seen hx he h0) h4, he]; rfl

/-- **The line is not there before.** -/
theorem early_off (hF : Fit d c) (hT : (T : ℝ≥0∞) < (str d c).life) (hr : place d c (pt ((str d c).η T)) ∈ range realPt)
    (hx : x' ∈ (Fusion.side d).opp.ray) (he : (str d c).η T = (x' : ℝ)) (ht : t' < T) :
    place d c (pt ((str d c).η T)) ∉ (((str d c).segment t').map (place d c)).trace := by
  have hreg := hF.ok.reg
  rw [img_trace ((place_cont hF).mono (N47_3Fin.seg_sub hreg ((ENNReal.coe_le_coe.2 ht.le).trans hT.le)))]
  rintro ⟨q, hq, h⟩
  have h1 := same_point hF hT hr hx he (N47_3Fin.seg_sub hreg ((ENNReal.coe_le_coe.2 ht.le).trans hT.le) hq) h
  obtain ⟨s, hs, rfl⟩ := N42_1Fin.segment_pt hreg t' hq
  have h2 : (str d c).η s = (str d c).η T := by rw [he]; exact OnePoint.coe_injective h1
  have h3 := hreg.inj ((ENNReal.coe_le_coe.2 (hs.trans ht.le)).trans hT.le) hT.le h2
  exact absurd (h3 ▸ hs) (not_le.2 ht)

/-- **Behind the cut.** -/
theorem back (hF : Fit d c) (h0 : 0 < t') (hT : (T : ℝ≥0∞) < (str d c).life) (hr : place d c (pt ((str d c).η T)) ∈ range realPt)
    (hx : x' ∈ (Fusion.side d).opp.ray) (he : (str d c).η T = (x' : ℝ)) (ht : t' < T) {y : Sph} (hy : y ∈ closure half)
    (h : place d c ((str d c).zipChart t' y) = place d c (pt ((str d c).η T))) : ∃ v ∈ (Fusion.side d).opp.ray, y = realPt v := by
  have hreg := hF.ok.reg
  have hz := hreg.geo h0 ((ENNReal.coe_le_coe.2 ht.le).trans hT.le)
  have h1 := same_point hF hT hr hx he (hz.maps hy) h
  have h2 : realPt x' ∉ ((str d c).segment t').trace := fun h2 => by
    obtain ⟨s, hs, h3⟩ := N42_1Fin.segment_pt hreg t' h2
    have h4 : (str d c).η s = (str d c).η T := by rw [he]; exact (OnePoint.coe_injective h3).symm
    have h3 := hreg.inj ((ENNReal.coe_le_coe.2 (hs.trans ht.le)).trans hT.le) hT.le h4
    exact absurd (h3 ▸ hs) (not_le.2 ht)
  rcases N7_3Fin.closed_cases hy with h5 | h5 | ⟨v, rfl⟩
  · exact absurd (h1 ▸ (hz.up h5).1) (realPt_not_half _)
  · rw [h5, hz.inf] at h1; exact absurd h1.symm (N42_1Fin.realPt_ne_pole _)
  · have hv : v ≠ 0 := by
      rintro rfl
      rw [N7_3Fin.realPt_zero, hz.tip] at h1
      exact h2 (h1 ▸ N7_3Fin.finish_mem _)
    obtain ⟨s, hs⟩ : ∃ s : Side, v ∈ s.ray := by
      rcases lt_or_gt_of_ne hv with h6 | h6
      · exact ⟨.left, by show 0 < (-1:ℝ) * v; linarith⟩
      · exact ⟨.right, by show 0 < (1:ℝ) * v; linarith⟩
    refine ⟨v, ?_, rfl⟩
    rcases hz.bd s v hs with h6 | ⟨y', hy', h6⟩
    · rw [h1] at h6; exact absurd h6 h2
    · have h7 : y' = x' := N43_3Fin.realPt_injective (h6.symm.trans h1)
      rw [h7] at hy'
      rwa [N59_1Fin.side_unique hy' hx] at hs

end IGBlueprint.Lib.N65_1Fin
