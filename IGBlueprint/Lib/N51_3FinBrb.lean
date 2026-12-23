import IGBlueprint.Lib.N51_3FinBra

/-!
# Node 51.3: the boundary branches

`branchStep`: almost surely the branches to the points of a boundary list form a `BTree`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N51_3Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N35_3 (wt wt_new_left wt_true wt_not wt_down cum_wt mob mob_mono mob_left mob_tail)
open IGBlueprint.Lib.N51_1Fin.Tre (targetMap_inj split_ae)

/-- **The weight beyond the target** is above the critical weight. -/
theorem crit_far {K : ℝ} (hK : 4 < K) {w : Word} (ho : w.ordered) (hw : ∀ s r, 0 ≤ r → w.cum s r < avoid K) {e r : ℝ} (he : 0 < e) (hr : e ≤ r) :
    crit K < (w.positiveTarget K e).cum .left r := by
  rw [cum_wt]
  change crit K < wt (w.positiveTarget K e).left _
  rw [wt_new_left]
  have h1 : |(-e)| ≤ r := by rw [abs_neg, abs_of_pos he]; exact hr
  have h2 : wt w.left (fun x => |mob e x| ≤ r) = w.total .left := by
    rw [N7_1H.total_eq]
    refine wt_true fun m hm => ?_
    have h3 := mob_left he (N14_1.left_nonpos ho hm)
    rw [abs_of_nonpos h3.2]
    linarith [h3.1]
  have h3 := wt_not w.right (fun x => e < x ∧ |mob e x| ≤ r)
  have h4 : (w.right.map Prod.snd).sum = w.total .right := (N7_1H.total_eq w .right).symm
  have h5 : wt w.right (fun x => ¬(e < x ∧ |mob e x| ≤ r)) < avoid K := by
    have hav : 0 < avoid K := by unfold avoid; linarith
    rcases wt_down w .right (fun x => ¬(e < x ∧ |mob e x| ≤ r)) (fun m hm m' hm' hy hxy hx => by
        have a1 := N14_1.right_nonneg ho hm
        have a2 := N14_1.right_nonneg ho hm'
        rw [abs_of_nonneg a1, abs_of_nonneg a2] at hxy
        have h6 : e < m.1 := hx.1.trans_le hxy
        refine hy ⟨h6, ?_⟩
        have h7 := mob_mono hxy (mul_pos_of_neg_of_neg (by linarith [hx.1] : e-m'.1 < 0) (by linarith : e-m.1 < 0))
        have h8 := mob_tail he h6
        have h9 := neg_le_abs (mob e m'.1)
        rw [abs_of_nonpos (by linarith : mob e m.1 ≤ 0)]
        linarith [hx.2]) with h | ⟨r', hr', h⟩
    · exact h.trans_lt hav
    · exact h.trans_lt (hw .right r' hr')
  rw [N35_3.ite_yes h1, h2]
  have h6 : w.balance K = K-6-w.total .left-w.total .right := rfl
  rw [h6]
  unfold crit; unfold avoid at h5
  linarith

/-- **The chord to the target `e`** avoids the points beyond the image of the closing. -/
theorem miss_far {K : ℝ} (hK : narrow K) {w : Word} (hw : w.twoEnded K) {e z : ℝ} (he : e ≠ 0) (hz : z * e ≤ -e ^ 2) :
    ∀ᵐ c ∂chordal K (w.retarget K e), realPt z ∉ c.trace := by
  have hK0 : 0 < K := by linarith [hK.1]
  have hb : w.branching K := ⟨hw.1, fun s r hr => (hw.2 s r hr).trans (by unfold avoid; linarith [hK.1])⟩
  have hl := N35_3.sums35 K w hK.1 hb e he
  rcases lt_or_gt_of_ne he with h | h
  · have hz1 : -e ≤ z := by nlinarith
    have hz0 : 0 < z := by linarith
    refine miss_point hK0 hl.1 (s := .right) (by show 0 < Side.right.sign * z; simpa [Side.sign] using hz0) (fun r hr _ => hl.2 _ r hr) ?_
    have h1 : w.retarget K e = (w.swap.positiveTarget K (-e)).swap := by unfold Word.retarget; rw [ite_eq_right (not_lt.2 h.le)]
    rw [h1, N5_4.cum_swap]
    exact crit_far hK.1 (N15_3.ordered_swap hw.1.1) (fun s r hr => by rw [N5_4.cum_swap]; exact hw.2 _ r hr) (by linarith) (by rwa [abs_of_pos hz0])
  · have hz1 : z ≤ -e := by nlinarith
    have hz0 : z < 0 := by linarith
    refine miss_point hK0 hl.1 (s := .left) (by show 0 < Side.left.sign * z; simpa [Side.sign] using hz0) (fun r hr _ => hl.2 _ r hr) ?_
    have h1 : w.retarget K e = w.positiveTarget K e := by unfold Word.retarget; rw [ite_eq_left h]
    rw [h1]
    exact crit_far hK.1 hw.1.1 hw.2 h (by rw [abs_of_neg hz0]; linarith)

theorem target_pre {e x : ℝ} (hx : x ≠ e) (he : e ≠ 0) : targetMap e (realPt (e * x / (e - x))) = realPt x := by
  have h0 : e - x ≠ 0 := sub_ne_zero.2 (Ne.symm hx)
  have h2 : e + e * x / (e - x) = e ^ 2 / (e - x) := by field_simp; ring
  have h1 : ((e * x / (e - x) : ℝ) : ℂ) ≠ -((e : ℝ) : ℂ) := by
    rw [← Complex.ofReal_neg]
    intro h
    have h3 := Complex.ofReal_injective h
    have h4 : e ^ 2 / (e - x) = 0 := by rw [← h2, h3]; ring
    rw [div_eq_zero_iff] at h4
    rcases h4 with h4 | h4
    · exact he (pow_eq_zero_iff two_ne_zero |>.1 h4)
    · exact h0 h4
  show (if ((e * x / (e - x) : ℝ) : ℂ) = -((e : ℝ) : ℂ) then pole else pt (((e : ℝ) : ℂ) * ((e * x / (e - x) : ℝ) : ℂ) / (((e : ℝ) : ℂ) + ((e * x / (e - x) : ℝ) : ℂ)))) = _
  rw [ite_eq_right h1, ← Complex.ofReal_add, ← Complex.ofReal_mul, ← Complex.ofReal_div, h2]
  show realPt _ = realPt x
  congr 1
  field_simp

theorem target_pole' (e : ℝ) : targetMap e (realPt (-e)) = pole := by
  show (if ((-e : ℝ) : ℂ) = -((e : ℝ) : ℂ) then pole else _) = _
  rw [ite_eq_left (by push_cast; rfl)]

theorem target_zero {e : ℝ} (he : e ≠ 0) : targetMap e (pt 0) = pt 0 := by
  have := target_pre (x := 0) (Ne.symm he) he
  simpa [realPt] using this

theorem sg_real {x : ℝ} (hx : x ≠ 0) : sg (realPt x) = -x⁻¹ := by
  have e : realPt x = bd (-x⁻¹) := by
    unfold bd
    rw [DefectA03.exchange_realPt (neg_ne_zero.2 (inv_ne_zero hx)), inv_neg, neg_neg, inv_inv]
  rw [e, sg_bd]

/-- An almost sure property of the chord is a property of the path read from the field. -/
theorem graph_ae {K : ℝ} (hK : 0 < K) {w : Word} (hw : w.ordered) {p : Curve → Prop} (h1 : ∀ᵐ c ∂chordal K w, p c) :
    ∀ᵐ g ∂w.field K, p (graphPath K w g) := by
  have h := N15_6.fieldGraph_graphPath hK hw
  rw [← N15_6.paired_fst hK hw] at h1
  have h2 : ∀ᵐ q ∂paired K w, p (graphPath K w q.2) := by
    filter_upwards [h.2, ae_of_ae_map measurable_fst.aemeasurable h1] with q h2 h3
    rw [h2]; exact h3
  have hs : (paired K w).map Prod.snd = w.field K := N37_3.paired_snd hK hw
  have hP := N7_1F.isProb_word K w
  have hsb : StandardBorelSpace HField := LQGMetric.standardBorelSpace_distOn hWin
  have hfin : IsFiniteMeasure (paired K w) := by
    refine ⟨?_⟩
    have h3 : (paired K w) univ = (w.field K) univ := by rw [← hs, Measure.map_apply measurable_snd MeasurableSet.univ]; rfl
    rw [h3]; exact measure_lt_top _ _
  rw [← hs]
  exact N22_1Fin.ae_map_of_ae' measurable_snd ⟨Curve × HField, inferInstance, inferInstance, id, id, measurable_id, measurable_id,
    ae_of_all _ fun _ => rfl⟩ ⟨HField, inferInstance, hsb, id, id, measurable_id, measurable_id, ae_of_all _ fun _ => rfl⟩ h2

/-- An almost sure property of the chord to the target `x` gives a property of the branch. -/
theorem branch_ae {K : ℝ} (hK : 4 < K) {w : Word} (hw : w.branching K) {x : ℝ} (hx : x ≠ 0) {p : Curve → Prop}
    (h1 : ∀ᵐ c ∂chordal K (w.retarget K x), p c) :
    ∀ᵐ g ∂w.field K, ∃ c, p c ∧ targetBranch K w (realPt x) g = c.map (targetMap x) := by
  have hK0 : 0 < K := by linarith
  have h0 : pt (x : ℂ) ≠ pt 0 := fun h => hx (by exact_mod_cast OnePoint.coe_injective h)
  have hh : pt (x : ℂ) ∉ half := (N4_5B.realPt_mem_frontier x).2
  have hp : pt (x : ℂ) ≠ pole := OnePoint.coe_ne_infty _
  have h2 := graph_ae hK0 (N35_3.sums35 K w hK hw x hx).1 h1
  rw [← N49_3Fin.target_law hK0 hw.1.1 hx] at h2
  filter_upwards [ae_of_ae_map (N33_1FinBd.measurable_targetField hx).aemeasurable h2] with g hg
  refine ⟨_, hg, ?_⟩
  show targetBranch K w (pt (x : ℂ)) g = _
  unfold targetBranch
  rw [ite_eq_right h0, ite_eq_right hp, ite_eq_right hh]
  rfl

theorem two_branching {K : ℝ} (hK : 4 < K) {w : Word} (hw : w.twoEnded K) : w.branching K :=
  ⟨hw.1, fun s r hr => (hw.2 s r hr).trans (by unfold avoid; linarith)⟩

/-- **One branch.** -/
theorem branch_like {K : ℝ} {w : Word} (hK : narrow K) (hw : w.twoEnded K) {v : Sph} (hv : v ∈ frontier half) (h0 : v ≠ pt 0) :
    ∀ᵐ g ∂w.field K, Chordlike (targetBranch K w v g) v := by
  have hK0 : 0 < K := by linarith [hK.1]
  have hb := two_branching hK.1 hw
  rcases N17_2Far.frontier_half_cases hv with rfl | ⟨x, rfl⟩
  · filter_upwards [graph_ae hK0 hw.1.1 (chord_like hK0 hw.1)] with g hg
    unfold targetBranch
    rwa [ite_eq_right h0, ite_eq_left rfl]
  · have hx : x ≠ 0 := fun h => h0 (by rw [h]; simp)
    have hm := N33_1FinBd.mob_target hx
    filter_upwards [branch_ae hK.1 hb hx (chord_like hK0 (N35_3.sums35 K w hK.1 hb x hx))] with g ⟨c, hc, e⟩
    change Chordlike (targetBranch K w (realPt x) g) _
    rw [e]
    exact hc.map hm.cont (targetMap_inj hx) hm.half.mapsTo (target_zero hx)

/-- **The branch to `x` avoids the points beyond `x`.** -/
theorem branch_miss {K : ℝ} {w : Word} (hK : narrow K) (hw : w.twoEnded K) {x z : ℝ} (hx : x ≠ 0) (hz : z * x ≤ -x ^ 2) :
    ∀ᵐ g ∂w.field K, targetMap x (realPt z) ∉ (targetBranch K w (realPt x) g).trace := by
  have hm := N33_1FinBd.mob_target hx
  filter_upwards [branch_ae hK.1 (two_branching hK.1 hw) hx (miss_far hK hw hx hz)] with g ⟨c, hc, e⟩
  rw [e, trace_map hm.cont]
  rintro ⟨y, hy, h⟩
  exact hc (targetMap_inj hx h ▸ hy)

theorem branch_clause {K : ℝ} {w : Word} (hK : narrow K) (hw : w.twoEnded K) {u v : Sph} (hu : u ∈ frontier half) (hv : v ∈ frontier half)
    (u0 : u ≠ pt 0) (v0 : v ≠ pt 0) (huv : u ≠ v) : ∀ᵐ g ∂w.field K, u ∈ (targetBranch K w v g).trace →
      (sg v < 0 → sg u < sg v ∨ 0 < sg u) ∧ (0 < sg v → sg v < sg u ∨ sg u < 0) := by
  rcases N17_2Far.frontier_half_cases hv with rfl | ⟨x, rfl⟩
  · exact ae_of_all _ fun g _ => by rw [sg_pole]; exact ⟨fun h => absurd h (lt_irrefl _), fun h => absurd h (lt_irrefl _)⟩
  have hx : x ≠ 0 := fun h => v0 (by rw [h]; simp)
  change ∀ᵐ g ∂w.field K, u ∈ (targetBranch K w (realPt x) g).trace →
      (sg (realPt x) < 0 → sg u < sg (realPt x) ∨ 0 < sg u) ∧ (0 < sg (realPt x) → sg (realPt x) < sg u ∨ sg u < 0)
  rw [sg_real hx]
  rcases N17_2Far.frontier_half_cases hu with rfl | ⟨y, rfl⟩
  · filter_upwards [branch_miss hK hw (z := -x) hx (by ring_nf; exact le_rfl)] with g h1 h2
    rw [target_pole'] at h1
    exact absurd h2 h1
  have hy : y ≠ 0 := fun h => u0 (by rw [h]; simp)
  have hyx : y ≠ x := fun h => huv (by rw [h])
  change ∀ᵐ g ∂w.field K, realPt y ∈ (targetBranch K w (realPt x) g).trace →
      (-x⁻¹ < 0 → sg (realPt y) < -x⁻¹ ∨ 0 < sg (realPt y)) ∧ (0 < -x⁻¹ → -x⁻¹ < sg (realPt y) ∨ sg (realPt y) < 0)
  rw [sg_real hy]
  by_cases hf : x ^ 2 < y * x
  · have hz : x * y / (x - y) * x ≤ -x ^ 2 := by
      have h3 : x * y / (x - y) * x + x ^ 2 = x ^ 2 * (x ^ 2) / ((x - y) * x) := by
        have : x - y ≠ 0 := sub_ne_zero.2 (Ne.symm hyx)
        field_simp; ring
      have h4 : x ^ 2 * (x ^ 2) / ((x - y) * x) ≤ 0 := div_nonpos_of_nonneg_of_nonpos (by positivity) (by nlinarith)
      linarith
    filter_upwards [branch_miss hK hw hx hz] with g h1 h2
    rw [target_pre hyx hx] at h1
    exact absurd h2 h1
  · refine ae_of_all _ fun g _ => ⟨fun h1 => ?_, fun h1 => ?_⟩
    · have hx0 : 0 < x := by rw [neg_lt_zero, inv_pos] at h1; exact h1
      rcases lt_or_gt_of_ne hy with h | h
      · right; rw [neg_pos]; exact inv_lt_zero.2 h
      · left; rw [neg_lt_neg_iff]; exact (inv_lt_inv₀ hx0 h).2 (lt_of_le_of_ne (by nlinarith) hyx)
    · have hx0 : x < 0 := by rw [neg_pos, inv_lt_zero] at h1; exact h1
      rcases lt_or_gt_of_ne hy with h | h
      · left; rw [neg_lt_neg_iff]; exact (inv_lt_inv_of_neg h hx0).2 (lt_of_le_of_ne (by nlinarith) (Ne.symm hyx))
      · right; rw [neg_lt_zero]; exact inv_pos.2 h

theorem branchStep : BranchStep := by
  intro hI K w e hK hw he
  have hS : (range e).Countable := countable_range e
  have hsub : range e ⊆ frontier half := he.1
  have hb := two_branching hK.1 hw
  have h1 : ∀ᵐ g ∂w.field K, ∀ v ∈ range e, v ≠ pt 0 → Chordlike (targetBranch K w v g) v :=
    (ae_ball_iff hS).2 fun v hv => by
      by_cases h : v = pt 0
      · exact ae_of_all _ fun _ h' => absurd h h'
      · filter_upwards [branch_like hK hw (hsub hv) h] with g hg _ using hg
  have h2 : ∀ᵐ g ∂w.field K, ∀ u ∈ range e, ∀ v ∈ range e, u ≠ v →
      (targetBranch K w u g).toSplit half u v = (targetBranch K w v g).toSplit half u v :=
    (ae_ball_iff hS).2 fun u hu => (ae_ball_iff hS).2 fun v hv => by
      by_cases h : u = v
      · exact ae_of_all _ fun _ h' => absurd h h'
      · filter_upwards [split_ae hI.1 hK hb (frontier_subset_closure (hsub hu)) (frontier_subset_closure (hsub hv)) h] with g hg _ using hg
  have h3 : ∀ᵐ g ∂w.field K, ∀ u ∈ range e, ∀ v ∈ range e, u ≠ pt 0 → v ≠ pt 0 → u ≠ v → u ∈ (targetBranch K w v g).trace →
      (sg v < 0 → sg u < sg v ∨ 0 < sg u) ∧ (0 < sg v → sg v < sg u ∨ sg u < 0) :=
    (ae_ball_iff hS).2 fun u hu => (ae_ball_iff hS).2 fun v hv => by
      by_cases h : u ≠ pt 0 ∧ v ≠ pt 0 ∧ u ≠ v
      · filter_upwards [branch_clause hK hw (hsub hu) (hsub hv) h.1 h.2.1 h.2.2] with g hg _ _ _ using hg
      · exact ae_of_all _ fun _ a b c => absurd ⟨a, b, c⟩ h
  filter_upwards [h1, h2, h3] with g g1 g2 g3
  exact ⟨hsub, fun v hv h0 => (g1 v hv h0).start, fun v hv h0 => (g1 v hv h0).trace, fun v hv h0 => (g1 v hv h0).runs,
    fun v hv h0 => (g1 v hv h0).fresh, fun u hu v hv _ _ h => g2 u hu v hv h, g3⟩

end IGBlueprint.Lib.N51_3Fin
