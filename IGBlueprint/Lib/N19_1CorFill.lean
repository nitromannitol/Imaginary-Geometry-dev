import IGBlueprint.Lib.WideChildLaws
import IGBlueprint.Lib.N15_2Fill
import IGBlueprint.Lib.N10_1Word
import IGBlueprint.Lib.N14_1Cum

/-!
# Node 19.1, corrected: a filling chord visits every real point

`visit_word_right`: for `K > 4` and a legal word whose right cumulatives are at most `K/2 - 4`, every fixed point of
the positive ray is visited. `visit_word_left` is the mirror image, `visit_filling` both sides for a filling word.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N19_1Cor

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N15_3

variable {K : ℝ}

/-- The last mark of a group gives the cumulative at its position. -/
theorem group_right {w : Word} (hw : w.ordered) (m : Fin w.right.length)
    (h : ∀ i, m < i → w.xR m < w.xR i) :
    ∑ i ∈ Finset.univ.filter (fun i => i ≤ m), w.ρR i = w.cum .right (w.xR m) := by
  rw [N10_1.cum_right_eq w hw]
  refine Finset.sum_congr (Finset.filter_congr fun i _ => ⟨fun hi => hw.2.2.1 hi, fun hi => ?_⟩) fun _ _ => rfl
  by_contra hn
  exact absurd (h i (not_le.1 hn)) (not_lt.2 hi)

theorem group_left {w : Word} (hw : w.ordered) (m : Fin w.left.length)
    (h : ∀ i, m < i → w.xL i < w.xL m) :
    ∑ i ∈ Finset.univ.filter (fun i => i ≤ m), w.ρL i = w.cum .left (-w.xL m) := by
  rw [N10_1.cum_left_eq w hw]
  refine Finset.sum_congr (Finset.filter_congr fun i _ => ⟨fun hi => neg_le_neg (hw.1 hi), fun hi => ?_⟩) fun _ _ => rfl
  by_contra hn
  exact absurd (h i (not_le.1 hn)) (not_lt.2 (neg_le_neg_iff.1 hi))

/-- **The right shore of a chord with low right cumulatives is visited.** -/
theorem visit_word_right (hK : 4 < K) {w : Word} (hw : w.legal)
    (hc : ∀ r, 0 ≤ r → w.cum .right r ≤ crit K) {x : ℝ} (hx : 0 < x) :
    ∀ᵐ c ∂chordal K w, realPt x ∈ c.trace := by
  have hK0 : 0 < K := by linarith
  obtain ⟨w₁, h1o, h1e, h1c, ⟨i₁, hi₁⟩, -, -⟩ := N10_1.step_R hK0 w hw.1 le_rfl
  obtain ⟨u, huo, hue, huc, ⟨j, hj⟩, h2, -⟩ := N10_1.step_L hK0 w₁ h1o le_rfl
  obtain ⟨i, hi⟩ := h2 0 ⟨i₁, hi₁⟩
  have hcum : ∀ s r, u.cum s r = w.cum s r := fun s r => (huc s r).trans (h1c s r)
  rw [← h1e, ← hue]
  obtain ⟨e, X, hR', -, -⟩ : IsStageLaw K u (stageLaw K u) :=
    Classical.epsilon_spec (StageLaw.exists_isStageLaw hK0 huo)
  have hch := N6_3.chordal_eq_raw hK0 huo hR'
  obtain ⟨hXm, ⟨F, B, hEv⟩, hae⟩ := hR'
  have : IsProbabilityMeasure e.law := hEv.1
  have hη : ∀ᵐ ω ∂e.law, InteractingSLE.IsGeneratingTrace (fun t => (X ω).W t) (X ω).life
      (X ω).η := hae.mono fun ω hω => hω.2.1
  have h1 : InteractingSLE.Theorem14.GW0.LeftGroupEndsAdmissible u.xL u.ρL := fun m hm => by
    rw [group_left huo m hm, hcum]
    exact hw.2 _ _ (neg_nonneg.2 (huo.2.1 m))
  have h2 : InteractingSLE.Theorem14.BR6.RightAdmissibleBefore u.xR u.ρR x := fun m hm _ => by
    rw [group_right huo m hm, hcum]
    exact hw.2 _ _ (huo.2.2.2 m)
  have h3 : InteractingSLE.Theorem14.BR6.RightLowBeyond K u.xR u.ρR x := by
    intro p hp _
    rw [← N10_1.cum_right_eq u huo, hcum]
    refine hc p ?_
    rcases hp with rfl | ⟨i, rfl⟩
    · exact le_rfl
    · exact huo.2.2.2 i
  have hv := InteractingSLE.Theorem14.BR6Proof.ae_visit_of_conditions
    InteractingSLE.Sec5.Aux61Cpt.theorem13Statement_of_cptCover.{0} hK hx huo
    (Fin.pos j) ⟨i, by rw [hi]; exact hx⟩ hEv.2 hη h1 h2 h3
  rw [hch]
  refine (ae_map_iff (PathMeasurable.measurable_path'.comp hXm).aemeasurable
    (measurableSet_mem_trace' (realPt x))).2 ?_
  filter_upwards [hv, hae] with ω hω hg
  obtain ⟨t, -, ht⟩ := hω
  exact N15_2Fill.mem_trace_of_eta hg.2 ht

theorem swap_swap (w : Word) : w.swap.swap = w := by
  cases w; simp [Word.swap, Function.comp_def]

theorem cum_swap_left (w : Word) (r : ℝ) : w.swap.cum .left r = w.cum .right r := by
  rw [← cum_swap_right, swap_swap]

theorem cum_swap (w : Word) (s : Side) (r : ℝ) : w.swap.cum s r = w.cum s.opp r := by
  cases s
  · exact cum_swap_left w r
  · exact cum_swap_right w r

theorem legal_swap {w : Word} (hw : w.legal) : w.swap.legal :=
  ⟨ordered_swap hw.1, fun s r hr => by rw [cum_swap]; exact hw.2 _ r hr⟩

theorem filling_swap {w : Word} (hw : w.filling K) : w.swap.filling K :=
  ⟨legal_swap hw.1, fun s r hr => by rw [cum_swap]; exact hw.2 _ r hr⟩

/-- **The left shore.** -/
theorem visit_word_left (hK : 4 < K) {w : Word} (hw : w.legal)
    (hc : ∀ r, 0 ≤ r → w.cum .left r ≤ crit K) {x : ℝ} (hx : x < 0) :
    ∀ᵐ c ∂chordal K w, realPt x ∈ c.trace := by
  have hK0 : 0 < K := by linarith
  have hr := visit_word_right hK (legal_swap hw) (fun r hr => by rw [cum_swap_right]; exact hc r hr)
    (x := -x) (by linarith)
  have hsw := chordal_swap hK0 (ordered_swap hw.1)
  rw [swap_swap] at hsw
  show ∀ᵐ c ∂chordal K w, x ∈ c.realTrace
  rw [hsw]
  refine (ae_map_iff (N1_1.measurable_cmap N1_1.iso_mirror).aemeasurable
    (measurableSet_mem_trace' (realPt x))).2 ?_
  filter_upwards [hr] with c hc
  have hsub : ({-x} : Set ℝ) ⊆ c.realTrace := Set.singleton_subset_iff.2 hc
  exact realTrace_cmap hsub (show -x ∈ ({-x} : Set ℝ) from rfl)

/-- **A filling chord visits every real point.** -/
theorem visit_filling (hK : 4 < K) {w : Word} (hw : w.filling K) {x : ℝ} (hx : x ≠ 0) :
    ∀ᵐ c ∂chordal K w, realPt x ∈ c.trace := by
  rcases lt_or_gt_of_ne hx with h | h
  · exact visit_word_left hK hw.1 (hw.2 .left) h
  · exact visit_word_right hK hw.1 (hw.2 .right) h

end IGBlueprint.Lib.N19_1Cor
