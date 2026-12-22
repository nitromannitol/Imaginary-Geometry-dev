import IGBlueprint.Lib.N38_1FinCut
import IGBlueprint.Lib.N19_3FinMove

/-!
# Node 38.1: a fixed boundary point has a single visit

`single_mark`: at `-1`, from the cut there: the past reaches the point only at its end, the future leaves it for ever.
`singleStep`: at every boundary point, by scaling and reflection.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology

namespace IGBlueprint.Lib.N38_1Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N17_1Fin (parts Meet Once tn mob_tn tn_mark)
open IGBlueprint.Lib.N19_1Rep (ccl wph fill_wph nonneg_wph)
open IGBlueprint.Lib.N19_3Fin (arcLaw shift_cont shift_maps chord_shift pj_left pj_right pr_val)

attribute [-instance] curveTopology

variable {K : ℝ} {w u : Word} {g : SphereMap} {z : Sph} {p q : Curve}

local notation "cl" => closure (half : Set Sph)

/-- The start and the end are visited once. -/
theorem single_ends (hK : 4 < K) (hu : u.filling K) :
    ∀ᵐ c ∂chordal K u, ¬ Many c 2 (pt 0) ∧ ¬ Many c 2 pole :=
  (N19_1Cor.fill_facts hK hu).mono fun _ h => ⟨not_many_of_unique h.root, not_many_of_unique h.stop⟩

/-- A single visit in a chart. -/
theorem single_chart (hK : 0 < K) (hu : u.ordered) (hg : ContinuousOn g cl) (hi : InjOn g cl) (hz : z ∈ cl)
    (h : ∀ᵐ c ∂chordal K u, ¬ Many c 2 z) : ∀ᵐ c ∂inChart g (chordal K u), ¬ Many c 2 (g z) := by
  have ht := N3_2.ae_trace hK hu
  refine (ae_map_iff (N17_2Chart.aemeasurable_map ccl hg ht) (measurable_many 2 (g z)).compl).2 ?_
  filter_upwards [h, ht] with c h1 h2 h3
  exact h1 ((chartStep g c hg hi h2 z hz 2).1 h3)

theorem prob_in (hK : 0 < K) (hu : u.ordered) (hg : ContinuousOn g cl) :
    IsProbabilityMeasure (inChart g (chordal K u)) := by
  have := StageLaw.isProbabilityMeasure_chordal hK hu
  exact (Measure.isProbabilityMeasure_map_iff (N17_2Chart.aemeasurable_map ccl hg (N3_2.ae_trace hK hu))).2 inferInstance

/-- At the joint the visits are visits of the second path. -/
theorem join_single (hab : p.finish = q.start) (ho : Once p z) (h : Many (p.join q) 2 z) : Many q 2 z := by
  obtain ⟨δ, hδ, h⟩ := h
  rw [WindSwap.join_eq hab, vis_ofRaw] at h
  obtain ⟨t, h1, h2, h3⟩ := h
  have hlow : 1 / 2 ≤ (t 0 : ℝ) := by
    by_contra hn
    push Not at hn
    have hI : 2 * (t 0 : ℝ) ∈ unitInterval := ⟨by linarith [(t 0).2.1], by linarith⟩
    have h4 := pj_left hab ⟨_, hI⟩ (u := t 0) (by show _ = 2 * (t 0 : ℝ) / 2; ring)
    have h5 := ho _ hI ((N17_2Chart.run_coe p ⟨_, hI⟩).trans (h4.symm.trans (h2 0 (by omega))))
    linarith
  have hall : ∀ n, 1 / 2 ≤ (t n : ℝ) := fun n => hlow.trans (Subtype.coe_le_coe.2 (h1 (Nat.zero_le n)))
  have hI : ∀ n, 2 * (t n : ℝ) - 1 ∈ unitInterval := fun n => ⟨by linarith [hall n], by linarith [(t n).2.2]⟩
  have he : ∀ n, WindSwap.pj hab (t n) = q.rep ⟨_, hI n⟩ := fun n =>
    pj_right hab ⟨_, hI n⟩ (by show _ = (1 + (2 * (t n : ℝ) - 1)) / 2; ring)
  refine ⟨δ, hδ, fun n => ⟨_, hI n⟩, fun a b hab => ?_, fun i hi => ?_, fun i hi => ?_⟩
  · have := Subtype.coe_le_coe.2 (h1 hab)
    show 2 * (t a : ℝ) - 1 ≤ 2 * (t b : ℝ) - 1
    linarith
  · exact (he _).symm.trans (h2 i hi)
  · exact (h3 i hi).trans (le_of_eq (congrArg _ (he _)))

/-- **A single visit of the cut point.** -/
theorem single_mark (hK : 8 ≤ K) (hw : w.filling K) (hl : w.nonneg) :
    ∀ᵐ c ∂chordal K w, ¬ Many c 2 (realPt (-1)) := by
  have hK0 : 0 < K := by linarith
  obtain ⟨κ, hκ, hm, h1, h2⟩ := cut_data hK hw hl
  have hM : MeasurableSet {z : Curve × Curve | ¬ Many z.2 2 (pt 0)} :=
    measurable_snd (measurable_many 2 (pt 0)).compl
  have h3 : ∀ᵐ z ∂(chordal K w).map parts, ¬ Many z.2 2 (pt 0) := by
    rw [← h1]
    refine (ae_map_iff measurable_snd.aemeasurable hM).2 ?_
    refine Measure.ae_compProd_of_ae_ae (measurable_snd hM) ?_
    filter_upwards [h2] with a ⟨y, h, h', V, V', u, u', hc, he, _⟩
    have hs := hc.strip'
    have h4 := single_chart hK0 hc.fill'.1.1 hs.1.1.2 hs.2 N17_2Chart.pt_zero_mem
      ((single_ends (by linarith) hc.fill').mono fun _ h => h.1)
    rw [hs.1.2.1] at h4
    have : IsProbabilityMeasure (inChart h (chordal K u)) := prob_in hK0 hc.fill.1.1 hc.strip.1.1.2
    have : IsProbabilityMeasure (inChart h' (chordal K u')) := prob_in hK0 hc.fill'.1.1 hs.1.1.2
    rw [he, chordIn, chordIn]
    exact Measure.quasiMeasurePreserving_snd.ae h4
  filter_upwards [ae_of_ae_map (N19_1Rep.joint_law hK hw).1 h3, N19_1Cor.fill_facts (by linarith) hw] with c h4 h5 h6
  obtain ⟨g1, g2, -⟩ := join_parts h5
  have h7 := (chartStep tn c mob_tn.cont.continuousOn mob_tn.bij.1.injOn h5.half.2.2 _
    (N9_8.realPt_mem_closure_half (-1)) 2).2 h6
  rw [tn_mark, g2] at h7
  exact h4 (join_single (g1.finish.trans g1.start.symm) g1.once h7)

/-- The shift takes `-1` to a given real point. -/
theorem exists_shift {x : ℝ} (hx : x ≠ 0) : ∃ s : Side, ∃ a : ℝ, 0 < a ∧ N19_3Fin.shift s a (realPt (-1)) = realPt x := by
  rcases hx.lt_or_gt with h | h
  · refine ⟨.left, -x, neg_pos.2 h, ?_⟩
    show dilation (-x) (realPt (-1)) = _
    rw [N61_1.dilation_realPt]; congr 1; ring
  · refine ⟨.right, x, h, ?_⟩
    show mirror (dilation x (realPt (-1))) = _
    rw [N61_1.dilation_realPt, N5_4.mirror_realPt]; congr 1; ring

theorem shift_inj (s : Side) {a : ℝ} (ha : 0 < a) : Function.Injective (N19_3Fin.shift s a) := by
  have h := (N16_1Fin.mob_dilation ha).bij.1
  cases s
  · exact h
  · exact fun x y e => h (by
      have e' : mirror (dilation a x) = mirror (dilation a y) := e
      rw [← N1_1.mirror_mirror (dilation a x), e', N1_1.mirror_mirror])

/-- **A fixed boundary point has a single visit.** -/
theorem singleStep : SingleStep := by
  intro K hK w hw hl z hz
  have hK0 : 0 < K := by linarith
  have h0 := single_ends (by linarith : 4 < K) hw
  rcases N17_2Far.frontier_half_cases hz with rfl | ⟨x, hxz⟩
  · exact h0.mono fun _ h => h.2
  · obtain rfl : z = realPt x := hxz
    by_cases hx : x = 0
    · subst hx
      exact h0.mono fun _ h => by rw [← N17_1Fin.pt_zero_real]; exact h.1
    · obtain ⟨s, a, ha, he⟩ := exists_shift hx
      rw [chord_shift s ha hK0 hw.1.1, ← he]
      exact single_chart hK0 (N19_1Rep.ordered_wph ha hw.1.1) (shift_cont s ha).continuousOn (shift_inj s ha).injOn
        (N9_8.realPt_mem_closure_half (-1)) (single_mark hK (fill_wph ha hw) (nonneg_wph ha hl))

end IGBlueprint.Lib.N38_1Fin
