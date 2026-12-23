import IGBlueprint.Lib.N38_3FinDefs
import IGBlueprint.Lib.N20_2Force
import IGBlueprint.Lib.N20_1G
import IGBlueprint.Lib.RMkMarkov
import IGBlueprint.Lib.N8_1FinGiv

/-!
# Node 38.3: no collision after the start

From an interior gap there is no collision for `avoid q ≤ ρ`. From the start `2π` the gap is interior at some rational time
before any given time, and the path is restarted there.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N38_3Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.LbHit IGBlueprint.Lib.OneRad IGBlueprint.Lib.OneLaw IGBlueprint.Lib.LbFin

variable {q ρ μ w x : ℝ}

/-- No collision from an interior gap. -/
theorem noHit_interior (hq : 0 < q) (hρ : -2 < ρ) (ha : avoid q ≤ ρ) (hx : x ∈ Ioo 0 (2 * π)) :
    ∀ᵐ r ∂radial q μ (CircleWord.one w (w + x) ρ), ∀ t, r.oneGap t ∈ Ioo 0 (2 * π) := by
  have hx' : x ∈ Icc 0 (2 * π) := Ioo_subset_Icc_self hx
  obtain ⟨P, hP, hB, hP0⟩ := RadTransfer.exists_wiener
  have := hP
  have hBm := RadTransfer.measurable_canonBM0
  have hBc := RadTransfer.continuous_canonBM0
  have hB0 := RadTransfer.canonBM0_zero
  refine RadTransfer.ae_radial_of_ae hq hρ hx' hB hP0 (p := fun r => ∀ t, r.oneGap t ∈ Ioo 0 (2 * π)) ?_
  have hH := lbHyp (q := q) (μ := μ) hB hBm hBc hB0 hρ hx'
  have hae : ∀ᵐ f ∂P, f ∈ Gd q ρ μ x RadTransfer.canonBM0 P := by
    rw [ae_iff]; exact measure_compl_Gd (q := q) (μ := μ) hB hBm hBc hρ hx'
  have hnc := hH.ae_noCollision (by linarith) (by
    rw [neg_sq, Real.sq_sqrt hq.le]
    unfold avoid at ha
    linarith) hx
  filter_upwards [hae, hnc] with f hf hncf t
  have h := hncf hf t
  rw [Xg_of_mem hf] at h
  rwa [radProc_of_mem hf, LbFin.oneGap_build]

/-- The gap stays away from the ends at all rational times up to each `n`. -/
def Free : Set Radial := {r | ∀ n : ℕ, ∃ k : ℕ, ∀ s : ℚ, 0 ≤ s → (s : ℝ) ≤ n →
  r.oneGap (s : ℝ).toNNReal ∈ Icc (1 / ((k : ℝ) + 1)) (2 * π - 1 / ((k : ℝ) + 1))}

theorem measurableSet_Free : MeasurableSet Free := by
  have e : Free = ⋂ n : ℕ, ⋃ k : ℕ, ⋂ s : ℚ, {r : Radial | 0 ≤ s → (s : ℝ) ≤ n →
      r.oneGap (s : ℝ).toNNReal ∈ Icc (1 / ((k : ℝ) + 1)) (2 * π - 1 / ((k : ℝ) + 1))} := by
    ext r; simp only [Free, mem_ofPred_eq, mem_iInter, mem_iUnion]
  rw [e]
  refine MeasurableSet.iInter fun n => MeasurableSet.iUnion fun k => MeasurableSet.iInter fun s => ?_
  by_cases h : 0 ≤ s ∧ (s : ℝ) ≤ n
  · simp only [h.1, h.2, true_implies]
    exact (LbFin.measurable_oneGap _) measurableSet_Icc
  · have : {r : Radial | 0 ≤ s → (s : ℝ) ≤ n →
        r.oneGap (s : ℝ).toNNReal ∈ Icc (1 / ((k : ℝ) + 1)) (2 * π - 1 / ((k : ℝ) + 1))} = univ := by
      ext r; simp only [mem_ofPred_eq, mem_univ, iff_true]; exact fun h1 h2 => absurd ⟨h1, h2⟩ h
    rw [this]; exact MeasurableSet.univ

theorem mem_Free {r : Radial} (hc : Continuous r.oneGap) (h : ∀ t, r.oneGap t ∈ Ioo 0 (2 * π)) : r ∈ Free := by
  intro n
  obtain ⟨t₀, -, h0⟩ := (isCompact_Icc (a := (0 : ℝ≥0)) (b := n)).exists_isMinOn ⟨0, le_rfl, zero_le⟩
    (hc.min (continuous_const.sub hc) : Continuous fun t => min (r.oneGap t) (2 * π - r.oneGap t)).continuousOn
  have hpos : 0 < min (r.oneGap t₀) (2 * π - r.oneGap t₀) := lt_min (h t₀).1 (sub_pos.2 (h t₀).2)
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt hpos
  refine ⟨k, fun s hs hsn => ?_⟩
  have h1 : min (r.oneGap t₀) (2 * π - r.oneGap t₀) ≤ min (r.oneGap (s : ℝ).toNNReal) (2 * π - r.oneGap (s : ℝ).toNNReal) :=
    h0 ⟨zero_le, Real.toNNReal_le_iff_le_coe.2 (by simpa using hsn)⟩
  have h2 := hk.le.trans h1
  exact ⟨h2.trans (min_le_left _ _), by linarith [h2.trans (min_le_right _ _)]⟩

theorem Free.interior {r : Radial} (hc : Continuous r.oneGap) (h : r ∈ Free) (t : ℝ≥0) :
    r.oneGap t ∈ Ioo 0 (2 * π) := by
  obtain ⟨n, hn⟩ := exists_nat_gt (t : ℝ)
  obtain ⟨k, hk⟩ := h n
  have hk0 : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
  suffices H : r.oneGap t ∈ Icc (1 / ((k : ℝ) + 1)) (2 * π - 1 / ((k : ℝ) + 1)) from
    ⟨hk0.trans_le H.1, H.2.trans_lt (by linarith)⟩
  by_contra hcon
  have hc' : Continuous fun s : ℝ => r.oneGap s.toNNReal := hc.comp continuous_real_toNNReal
  have hU : IsOpen {s : ℝ | r.oneGap s.toNNReal ∉ Icc (1 / ((k : ℝ) + 1)) (2 * π - 1 / ((k : ℝ) + 1))} :=
    (isClosed_Icc.preimage hc').isOpen_compl
  obtain ⟨e, he, hb⟩ := Metric.isOpen_iff.1 hU t (by simpa using hcon)
  obtain ⟨s, hs1, hs2⟩ := exists_rat_btwn (show (t : ℝ) < min (n : ℝ) ((t : ℝ) + e) from lt_min hn (by linarith))
  refine hb (?_ : (s : ℝ) ∈ Metric.ball (t : ℝ) e) (hk s ?_ (hs2.trans_le (min_le_left _ _)).le)
  · rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (sub_pos.2 hs1)]
    linarith [min_le_right (n : ℝ) (t + e)]
  · exact_mod_cast t.coe_nonneg.trans hs1.le

/-- The gap is continuous and does not stay at the ends. -/
theorem ae_gap_good (hq : 0 < q) (hρ : -2 < ρ) (hx : x ∈ Icc 0 (2 * π)) :
    ∀ᵐ r ∂radial q μ (CircleWord.one w (w + x) ρ), Continuous r.oneGap ∧ ∀ t, noCollisionTime r.oneGap t := by
  obtain ⟨P, hP, hB, hP0⟩ := RadTransfer.exists_wiener
  have := hP
  have hBc := RadTransfer.continuous_canonBM0
  refine RadTransfer.ae_radial_of_ae hq hρ hx hB hP0
    (p := fun r => Continuous r.oneGap ∧ ∀ t, noCollisionTime r.oneGap t) ?_
  filter_upwards [ae_iff.2 (measure_compl_Gd (q := q) (μ := μ) hB RadTransfer.measurable_canonBM0 hBc hρ hx)] with f hf
  have hg := goodGap_of_mem (P := P) (μ := μ) hBc hρ hf
  have e : (radProc q ρ μ w x RadTransfer.canonBM0 f).oneGap = gapPath q ρ μ x RadTransfer.canonBM0 f := by
    funext t; rw [radProc_of_mem hf, LbFin.oneGap_build]
  rw [e]
  exact ⟨hg.1, hg.2.2.1⟩

/-- **Restart at a fixed time.** -/
theorem noHit_rest (hq : 0 < q) (hρ : -2 < ρ) (ha : avoid q ≤ ρ) (hx : x ∈ Icc 0 (2 * π)) (s : ℝ≥0) :
    ∀ᵐ r ∂radial q μ (CircleWord.one w (w + x) ρ), r.oneGap s ∈ Ioo 0 (2 * π) → r.rest s ∈ Free := by
  have hτ : RecordStop (radial q μ (CircleWord.one w (w + x) ρ)) Radial.past (fun _ => s) :=
    ⟨aemeasurable_const, fun u => ⟨{_r | s ≤ u}, MeasurableSet.const _, ae_of_all _ fun _ => Iff.rfl⟩⟩
  have hprob : IsProbabilityMeasure (radial q μ (CircleWord.one w (w + x) ρ)) := N20_1G.prob (w := w) (μ := μ) hρ hx
  have hG := RMk.markov_given (w := w) (μ := μ) hq hρ hx _ hτ
  rw [Measure.restrict_eq_self_of_ae_mem] at hG
  swap
  · filter_upwards [N20_1G.good (w := w) (μ := μ) hq hρ hx] with r hr
    show (s : ℝ≥0∞) < r.life
    rw [hr.1]; exact ENNReal.coe_lt_top
  set J : Set N20_1Z.Hist := {h | h.2.1 0 s - h.1 s ∈ Ioo 0 (2 * π)} with hJ
  have hJm : MeasurableSet J := (((measurable_pi_apply s).comp ((measurable_pi_apply 0).comp
    (measurable_fst.comp measurable_snd))).sub ((measurable_pi_apply s).comp measurable_fst)) measurableSet_Ioo
  have hJr : ∀ r : Radial, r.past s ∈ J ↔ r.oneGap s ∈ Ioo 0 (2 * π) := fun r => by
    simp [hJ, Radial.past, Radial.oneGap]
  have h := N8_1Fin.ae_of_given hG (E := {p | p.1.2.1 ∈ J → p.2 ∈ Free}) (by
    refine measurableSet_setOfPred.2 (Measurable.imp ?_ ?_)
    · exact measurableSet_setOfPred.1 ((measurable_fst.comp (measurable_snd.comp measurable_fst)) hJm)
    · exact measurableSet_setOfPred.1 (measurable_snd measurableSet_Free)) (by
    refine ae_of_all _ fun r => ?_
    by_cases hr : r.oneGap s ∈ Ioo 0 (2 * π)
    · have e : (r.record (CircleWord.one w (w + x) ρ) s).2.2 = CircleWord.one (r.W s) (r.W s + r.oneGap s) ρ :=
        N20_1Z.atCut_one ..
      show ∀ᵐ y ∂radial q μ (r.record (CircleWord.one w (w + x) ρ) s).2.2, _
      rw [e]
      filter_upwards [noHit_interior (μ := μ) (w := r.W s) hq hρ ha hr,
        ae_gap_good (μ := μ) (w := r.W s) hq hρ (Ioo_subset_Icc_self hr)] with y h1 h2 _ using mem_Free h2.1 h1
    · exact ae_of_all _ fun y hy => absurd ((hJr r).1 hy) hr)
  filter_upwards [h] with r hr h1 using hr ((hJr r).2 h1)

/-- **No collision after the start.** -/
theorem noHitStep : NoHitStep := by
  intro q ρ μ w hq hρ ha
  have hx : fullTurn ∈ Icc 0 (2 * π) := ⟨by unfold fullTurn; positivity, le_rfl⟩
  have h1 : ∀ᵐ r ∂OneRadial q ρ μ w fullTurn, ∀ s : ℚ, r.oneGap (s : ℝ).toNNReal ∈ Ioo 0 (2 * π) →
      r.rest (s : ℝ).toNNReal ∈ Free := ae_all_iff.2 fun s => noHit_rest hq hρ ha hx _
  filter_upwards [h1, ae_gap_good (w := w) (μ := μ) hq hρ hx] with r hr hg t ht
  suffices H : r.oneGap t ∈ Ioo 0 (2 * π) from ⟨H.1.ne', H.2.ne⟩
  have hc' : Continuous fun s : ℝ => r.oneGap s.toNNReal := hg.1.comp continuous_real_toNNReal
  have ht0 : (0 : ℝ) < t := ht
  have hsub : Ioo (0 : ℝ) t ⊆ Icc 0 t := Ioo_subset_Icc_self
  have h2 : ∀ᵐ u ∂volume.restrict (Ioo (0 : ℝ) t), r.oneGap u.toNNReal ∈ Ioo 0 (2 * π) :=
    ae_restrict_of_ae_restrict_of_subset hsub (hg.2 t).1
  have hne : NeBot (ae (volume.restrict (Ioo (0 : ℝ) t))) := by
    refine ae_neBot.2 fun h => ?_
    have := congrArg (fun m : Measure ℝ => m univ) h
    simp at this
    exact ht.ne' this
  obtain ⟨u, hu, hu0⟩ := (h2.and (ae_restrict_mem measurableSet_Ioo)).exists
  have hO : IsOpen ({v : ℝ | r.oneGap v.toNNReal ∈ Ioo 0 (2 * π)} ∩ Ioo 0 t) :=
    (isOpen_Ioo.preimage hc').inter isOpen_Ioo
  obtain ⟨e, he, hb⟩ := Metric.isOpen_iff.1 hO u ⟨hu, hu0⟩
  obtain ⟨s, hs1, hs2⟩ := exists_rat_btwn (show u < u + e by linarith)
  obtain ⟨h3, h4⟩ := hb (show (s : ℝ) ∈ Metric.ball u e by
    rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (sub_pos.2 hs1)]; linarith)
  have hst : (s : ℝ).toNNReal ≤ t := Real.toNNReal_le_iff_le_coe.2 h4.2.le
  have hcr : Continuous (r.rest (s : ℝ).toNNReal).oneGap := hg.1.comp (continuous_const.add continuous_id)
  have := Free.interior hcr (hr s h3) (t - (s : ℝ).toNNReal)
  have e1 : (r.rest (s : ℝ).toNNReal).oneGap (t - (s : ℝ).toNNReal) = r.oneGap t := by
    simp only [Radial.oneGap, Radial.rest, add_tsub_cancel_of_le hst]
  rwa [e1] at this

end IGBlueprint.Lib.N38_3Fin
