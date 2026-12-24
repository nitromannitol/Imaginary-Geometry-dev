import IGBlueprint.Lib.N72_11FinDefs
import IGBlueprint.Lib.N19_1CorFill
import IGBlueprint.Lib.N51_3FinBra
import IGBlueprint.Lib.N57_2FinWrd
import IGBlueprint.Lib.N63_3FinSkp
import IGBlueprint.Lib.N72_2FinLegJun
import IGBlueprint.Lib.N9_8D
import IGBlueprint.Lib.N8_1FinBack

/-!
# Node 72.11, TailStep

`visit_right`, `visit_left`: a fixed point of a ray behind which the sums are at most `K/2 - 4` is visited (IG I, Theorem BR6; as
`N19_1Cor.visit_word_right`, but only the sums from the point on count). `tailStep`: **`TailStep`**: with `N51_3Fin.miss_point` at the
rational points and with `N72_2Fin.Leg.junction`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N72_11Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N15_3 IGBlueprint.Lib.N19_1Cor

variable {K : ℝ}

/-- **The right shore behind the last mark is visited.** -/
theorem visit_right (hK : 4 < K) {w : Word} (hw : w.legal) {x : ℝ} (hx : 0 < x) (hc : ∀ r, x ≤ r → w.cum .right r ≤ crit K) :
    ∀ᵐ c ∂chordal K w, realPt x ∈ c.trace := by
  have hK0 : 0 < K := by linarith
  obtain ⟨w₁, h1o, h1e, h1c, ⟨i₁, hi₁⟩, -, -⟩ := N10_1.step_R hK0 w hw.1 le_rfl
  obtain ⟨u, huo, hue, huc, ⟨j, hj⟩, h2, -⟩ := N10_1.step_L hK0 w₁ h1o le_rfl
  obtain ⟨i, hi⟩ := h2 0 ⟨i₁, hi₁⟩
  have hcum : ∀ s r, u.cum s r = w.cum s r := fun s r => (huc s r).trans (h1c s r)
  rw [← h1e, ← hue]
  obtain ⟨e, X, hR', -, -⟩ : IsStageLaw K u (stageLaw K u) := Classical.epsilon_spec (StageLaw.exists_isStageLaw hK0 huo)
  have hch := N6_3.chordal_eq_raw hK0 huo hR'
  obtain ⟨hXm, ⟨F, B, hEv⟩, hae⟩ := hR'
  have : IsProbabilityMeasure e.law := hEv.1
  have hη : ∀ᵐ ω ∂e.law, InteractingSLE.IsGeneratingTrace (fun t => (X ω).W t) (X ω).life (X ω).η := hae.mono fun ω hω => hω.2.1
  have h1 : InteractingSLE.Theorem14.GW0.LeftGroupEndsAdmissible u.xL u.ρL := fun m hm => by
    rw [group_left huo m hm, hcum]
    exact hw.2 _ _ (neg_nonneg.2 (huo.2.1 m))
  have h2 : InteractingSLE.Theorem14.BR6.RightAdmissibleBefore u.xR u.ρR x := fun m hm _ => by
    rw [group_right huo m hm, hcum]
    exact hw.2 _ _ (huo.2.2.2 m)
  have h3 : InteractingSLE.Theorem14.BR6.RightLowBeyond K u.xR u.ρR x := by
    intro p _ hpx
    have h4 : ∑ i ∈ Finset.univ.filter (fun i => u.xR i ≤ p), u.ρR i = u.cum .right (max p x) := by
      rw [N10_1.cum_right_eq u huo]
      refine Finset.sum_congr (Finset.filter_congr fun i _ => ⟨fun h => h.trans (le_max_left _ _), fun h => ?_⟩) fun _ _ => rfl
      rcases le_max_iff.1 h with h | h
      · exact h
      · exact (hpx i).resolve_right (not_lt.2 h)
    exact h4.trans_le (by rw [hcum]; exact hc _ (le_max_right _ _))
  have hv := InteractingSLE.Theorem14.BR6Proof.ae_visit_of_conditions
    InteractingSLE.Sec5.Aux61Cpt.theorem13Statement_of_cptCover.{0} hK hx huo
    (Fin.pos j) ⟨i, by rw [hi]; exact hx⟩ hEv.2 hη h1 h2 h3
  rw [hch]
  refine (ae_map_iff (PathMeasurable.measurable_path'.comp hXm).aemeasurable (measurableSet_mem_trace' (realPt x))).2 ?_
  filter_upwards [hv, hae] with ω hω hg
  obtain ⟨t, -, ht⟩ := hω
  exact N15_2Fill.mem_trace_of_eta hg.2 ht

/-- **The left shore.** -/
theorem visit_left (hK : 4 < K) {w : Word} (hw : w.legal) {x : ℝ} (hx : x < 0) (hc : ∀ r, -x ≤ r → w.cum .left r ≤ crit K) :
    ∀ᵐ c ∂chordal K w, realPt x ∈ c.trace := by
  have hK0 : 0 < K := by linarith
  have hr := visit_right hK (legal_swap hw) (x := -x) (by linarith) fun r hr => by rw [cum_swap_right]; exact hc r hr
  have hsw := chordal_swap hK0 (ordered_swap hw.1)
  rw [swap_swap] at hsw
  show ∀ᵐ c ∂chordal K w, x ∈ c.realTrace
  rw [hsw]
  refine (ae_map_iff (N1_1.measurable_cmap N1_1.iso_mirror).aemeasurable (measurableSet_mem_trace' (realPt x))).2 ?_
  filter_upwards [hr] with c hc
  have hsub : ({-x} : Set ℝ) ⊆ c.realTrace := Set.singleton_subset_iff.2 hc
  exact realTrace_cmap hsub (show -x ∈ ({-x} : Set ℝ) from rfl)

theorem visit_side (hK : 4 < K) {w : Word} (hw : w.legal) {s : Side} {x : ℝ} (hx : x ∈ s.ray) (hc : ∀ r, |x| ≤ r → w.cum s r ≤ crit K) :
    ∀ᵐ c ∂chordal K w, realPt x ∈ c.trace := by
  cases s with
  | left =>
    have h : x < 0 := by simpa [Side.ray, Side.sign] using hx
    exact visit_left hK hw h fun r hr => hc r (by rwa [abs_of_neg h])
  | right =>
    have h : 0 < x := by simpa [Side.ray, Side.sign] using hx
    exact visit_right hK hw h fun r hr => hc r (by rwa [abs_of_pos h])

theorem isOpen_far (s : Side) (q : ℝ) : IsOpen {y : ℝ | y ∈ s.ray ∧ q < |y|} := by
  refine IsOpen.inter ?_ (isOpen_lt continuous_const continuous_abs)
  exact isOpen_lt continuous_const (continuous_const.mul continuous_id)

/-- **`TailStep`.** -/
theorem tailStep : TailStep := by
  intro K w hK hw
  have hk : 0 < K := by linarith
  have h1 : ∀ᵐ g ∂w.field K, ∀ s : Side, ∀ y : ℚ, (y : ℝ) ∈ s.ray → (∀ r, |(y : ℝ)| ≤ r → w.cum s r ≤ crit K) →
      realPt y ∈ (jointGraph ((K,w),g)).trace := by
    refine ae_all_iff.2 fun s => ae_all_iff.2 fun y => ae_all_iff.2 fun hy => ae_all_iff.2 fun hc => ?_
    exact N63_3Fin.graph_ae hk hw (measurableSet_mem_trace' _) (visit_side hK hw hy hc)
  have h2 : ∀ᵐ g ∂w.field K, ∀ s : Side, ∀ y : ℚ, (y : ℝ) ∈ s.ray → crit K < w.cum s |(y : ℝ)| →
      realPt y ∉ (jointGraph ((K,w),g)).trace := by
    refine ae_all_iff.2 fun s => ae_all_iff.2 fun y => ae_all_iff.2 fun hy => ae_all_iff.2 fun hc => ?_
    exact N63_3Fin.graph_ae hk hw (measurableSet_mem_trace' _).compl (N51_3Fin.miss_point hk hw.1 hy (fun r hr _ => hw.2 s r hr) hc)
  have h3 : ∀ᵐ g ∂w.field K, N72_2Fin.Leg.Guard K w (jointGraph ((K,w),g)) := by
    have h := N72_2Fin.Leg.junction K hK w hw
    rw [← N57_2Fin.paired_graph hk hw.1] at h
    exact ae_of_ae_map ((N47_2FinLaw.meas_joint w).prodMk measurable_id).aemeasurable h
  filter_upwards [h1, h2, h3] with g h1 h2 h3 s q c hq hc
  refine ⟨fun hcr => ?_, fun hcr u v huv hs => ?_, fun hav y hy hqy => ?_⟩
  · have hcl : IsClosed (realPt ⁻¹' (jointGraph ((K,w),g)).trace) := (N9_8.isClosed_trace _).preimage N8_1Fin.continuous_realPt
    intro y hy hqy
    refine closure_minimal ?_ hcl ((Rat.denseRange_cast (𝕜 := ℝ)).open_subset_closure_inter (isOpen_far s q) ⟨hy, hqy⟩)
    rintro _ ⟨⟨h4, h5⟩, r, rfl⟩
    exact h1 s r h4 fun d hd => (hc d (h5.trans_le hd)).trans_le hcr
  · obtain ⟨y, h4, h5⟩ := exists_rat_btwn huv
    obtain ⟨h6, h7⟩ := hs y ⟨h4, h5⟩
    exact ⟨y, ⟨h4, h5⟩, h2 s y h6 (by rw [hc _ h7]; exact hcr)⟩
  · rintro ⟨t, ht, e⟩
    rcases ht.2.lt_or_eq with h | h
    · exact h3.2.2.2 s |y| (hq.trans_lt hqy) (fun d hd => by rw [hc d (hqy.trans_le hd)]; exact hav) t ⟨ht.1, h⟩ y hy le_rfl e
    · rw [h] at e
      exact OnePoint.coe_ne_infty _ (e.symm.trans h3.2.1)

end IGBlueprint.Lib.N72_11Fin
