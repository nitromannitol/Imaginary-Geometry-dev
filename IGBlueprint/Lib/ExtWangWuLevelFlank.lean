import IGBlueprint.Lib.ExtWangWuLevelTurned
import IGBlueprint.Lib.ExtWangWuLevelKoe
import IGBlueprint.Lib.N5_1Full

/-! # The reversed word of a restarted line

For the restarted word `u = a.reword w' t` of the reverse line, the word `u.check` corresponds to
the word `w` of the forward line on the interval `(α, β)`, `α = -1/AR`, `β = -1/AL`, and its path
does not meet the real line outside this interval. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.ExtWangWuLevel

open IGBlueprint IGBlueprint.Lib.N5_2Fin
open InteractingSLE.WangWu (chartAL chartAR)
open QuantumZipper (fwdMap)

/-! ### Avoidance -/

/-- A word which reads the height of a level line beyond `α < 0 < β`. -/
structure Barrier (v : Word) (α β : ℝ) : Prop where
  ready : v.ready
  neg : α < 0
  pos : 0 < β
  rootL : (0 : ℝ) ∈ v.sites .left
  rootR : (0 : ℝ) ∈ v.sites .right
  edgeL : α ∈ v.sites .left
  edgeR : β ∈ v.sites .right
  cumL : ∀ x, |α| ≤ x → v.cum .left x = 0
  cumR : ∀ x, β ≤ x → v.cum .right x = 0

theorem ordinary_four : ordinary 4 := ⟨by norm_num, le_rfl⟩

/-- A mark behind the root is not met. -/
theorem ae_point {v : Word} {s : Side} {x : ℝ} (hv : v.ordered) (hx : x ∈ v.sites s)
    (hs : x ∈ s.ray) (h0 : (0 : ℝ) ∈ v.sites s) (hc : v.cum s |x| = 0) :
    ∀ᵐ c ∂chordal 4 v, realPt x ∉ c.trace := by
  have hk := ordinary_four
  obtain ⟨e, X, hR, -, -⟩ : IsStageLaw 4 v (stageLaw 4 v) :=
    Classical.epsilon_spec (StageLaw.exists_isStageLaw hk.1 hv)
  have hx0 : x ≠ 0 := by
    rintro rfl
    have : (0 : ℝ) < s.sign * 0 := hs
    rw [mul_zero] at this
    exact lt_irrefl _ this
  rw [N6_3.chordal_eq_raw hk.1 hv hR]
  have hm : MeasurableSet {c : Curve | realPt x ∉ c.trace} := by
    simpa only [disjoint_singleton_right] using
      (N4_1.measurableSet_disjoint_trace (isCompact_singleton (x := realPt x)))
  refine (ae_map_iff (PathMeasurable.measurable_path'.comp hR.1).aemeasurable hm).2 ?_
  have hne := N4_4.ae_ne_of_runs_covered hk hv hx hs
    ⟨0, h0, by rw [abs_zero]; exact abs_pos.2 hx0⟩ (by rw [hc]; unfold crit; norm_num) hR
  filter_upwards [hne, N9_2Flow.ae_driver hR] with ω hω hd
  show realPt x ∉ (Curve.ofRaw (PathMeasurable.raw (X ω))).trace
  rw [← PathMeasurable.path_eq_raw (PathMeasurable.good_of_generated hd.1)]
  intro hx
  obtain ⟨t, ht, hη⟩ := N5_1.hit_time hd.1 (show x ∈ (X ω).path.realTrace from hx)
  exact hω t ht hη

/-- **The path of the word stays in the chart of the interval until the pole.** -/
theorem Barrier.ae_chart {v : Word} {α β : ℝ} (h : Barrier v α β) :
    ∀ᵐ c ∂chordal 4 v, ∀ p ∈ c.trace,
      p = pole ∨ ∃ z ∈ ball (0 : ℂ) 1, p = pt (koeI α β z) := by
  have hav : avoid 4 = 0 := by unfold avoid; norm_num
  have hR := IGBlueprint.Lib.N5_1Full.n5_1_full 4 v .right (Ioi β) 0 ordinary_four h.ready
    ⟨isOpen_Ioi, isConnected_Ioi, fun x hx => by
      show 0 < Side.right.sign * x
      have : β < x := hx
      simpa [Side.sign] using h.pos.trans this, fun x hx => by
      have hx' : β < x := hx
      rw [abs_of_pos (h.pos.trans hx')]
      exact h.cumR x hx'.le⟩ hav.le
  have hL := IGBlueprint.Lib.N5_1Full.n5_1_full 4 v .left (Iio α) 0 ordinary_four h.ready
    ⟨isOpen_Iio, isConnected_Iio, fun x hx => by
      show 0 < Side.left.sign * x
      have hx' : x < α := hx
      have := hx'.trans h.neg
      simpa [Side.sign] using this, fun x hx => by
      have hx' : x < α := hx
      refine h.cumL _ ?_
      rw [abs_of_neg h.neg, abs_of_neg (hx'.trans h.neg)]
      linarith⟩ hav.le
  have hR' := ae_point (s := .right) h.ready.1 h.edgeR (by
    show 0 < Side.right.sign * β
    simpa [Side.sign] using h.pos) h.rootR (by rw [abs_of_pos h.pos]; exact h.cumR β le_rfl)
  have hL' := ae_point (s := .left) h.ready.1 h.edgeL (by
    show 0 < Side.left.sign * α
    simpa [Side.sign] using h.neg) h.rootL (h.cumL _ le_rfl)
  have hgeo : ∀ᵐ c ∂chordal 4 v, c.trace ⊆ closure half := by
    have h4 : (0 : ℝ) < 4 := by norm_num
    rw [← N15_6.paired_fst h4 h.ready.1]
    exact (ae_map_iff measurable_fst.aemeasurable
      (N17_2Chart.isClosed_traceIn isClosed_closure).measurableSet).2
      ((N4_1.ae_paired_geom h4 h.ready.1).mono fun _ hx => hx.2)
  filter_upwards [hR, hL, hR', hL', hgeo] with c c1 c2 c3 c4 c5 p hp
  rcases closure_half_cases (c5 hp) with h1 | ⟨ζ, hζ, rfl⟩
  · exact Or.inl h1
  right
  have hζ' : 0 < ζ.im ∨ ζ.im = 0 ∧ α < ζ.re ∧ ζ.re < β := by
    rcases hζ.lt_or_eq with h0 | h0
    · exact Or.inl h0
    · have e : ζ = ((ζ.re : ℝ) : ℂ) := Complex.ext (by simp) (by simp [← h0])
      have hp' : realPt ζ.re ∈ c.trace := by
        show pt ((ζ.re : ℝ) : ℂ) ∈ c.trace
        rw [← e]
        exact hp
      refine Or.inr ⟨h0.symm, ?_, ?_⟩
      · by_contra hn
        rcases (not_lt.1 hn).lt_or_eq with h1 | h1
        · exact disjoint_left.1 c2 hp' h1
        · exact c4 (h1 ▸ hp')
      · by_contra hn
        rcases (not_lt.1 hn).lt_or_eq with h1 | h1
        · exact disjoint_left.1 c1 hp' h1
        · exact c3 (h1 ▸ hp')
  obtain ⟨z, hz, -, hzζ⟩ := koeI_surj h.neg h.pos hζ'
  exact ⟨z, hz, by rw [hzζ]⟩

/-! ### The totals and the cumulatives at the root -/

theorem cum_of_ready {w : Word} (hw : w.ready) (s : Side) : -2 < w.cum s 0 := by
  have h := hw.2
  unfold InteractingSLE.ForceWord.ThresholdCondition at h
  push Not at h
  obtain ⟨h1, h2⟩ := h
  cases s with
  | left =>
    rw [Finset.sum_filter] at h1
    refine lt_of_lt_of_eq h1 ?_
    refine Finset.sum_congr rfl fun i _ => ?_
    exact if_congr (show w.xL i = 0 ↔ |w.xL i| ≤ 0 from abs_nonpos_iff.symm) rfl rfl
  | right =>
    rw [Finset.sum_filter] at h2
    refine lt_of_lt_of_eq h2 ?_
    refine Finset.sum_congr rfl fun i _ => ?_
    exact if_congr (show w.xR i = 0 ↔ |w.xR i| ≤ 0 from abs_nonpos_iff.symm) rfl rfl

theorem check_cum_zero (u : Word) (s : Side) : u.check.cum s.opp 0 = u.total s := by
  have e : u.check.atSide s.opp = u.checkSide s := by cases s <;> rfl
  rw [N6_3.cum_eq', e, N7_1K.cum_checkSide u s le_rfl, N7_1H.total_eq]
  refine congrArg List.sum (List.map_congr_left fun m _ => if_pos ?_)
  by_cases h : m.1 = 0
  · exact Or.inl h
  · exact Or.inr (inv_pos.2 (abs_pos.2 h))

theorem reword_total (a : Stage) (w : Word) (t : ℝ≥0) (s : Side) :
    (a.reword w t).total s = w.total s := by
  cases s with
  | left =>
    refine Fintype.sum_equiv (finCongr N15_1M.length_left_rw) _ _ fun j => ?_
    have := congrArg Prod.snd
      (List.get_ofFn (fun i => (a.toDrive.left w i t - a.W t, w.ρL i)) j)
    exact this
  | right =>
    refine Fintype.sum_equiv (finCongr N15_1M.length_right_rw) _ _ fun j => ?_
    have := congrArg Prod.snd
      (List.get_ofFn (fun i => (a.toDrive.right w i t - a.W t, w.ρR i)) j)
    exact this

theorem lam_four_pos : 0 < lam 4 := div_pos Real.pi_pos (Real.sqrt_pos.2 (by norm_num))

/-- The total on one side is the cumulative at the root of the turned word on the other side. -/
theorem turned_total {w w' : Word} (hT : Turned w w') (hw : w.ordered) (hw' : w'.ordered)
    (s : Side) : w'.total s = w.cum s.opp 0 := by
  obtain ⟨r, hr0, hr⟩ := exists_far w' s
  have hl := lam_four_pos
  have h1 : ∀ᶠ z in 𝓝[>] (0 : ℝ), w.cum s.opp z = w.cum s.opp 0 := eventually_cum w s.opp 0
  have h2 : ∀ᶠ z in 𝓝[>] (0 : ℝ), r ≤ z⁻¹ := tendsto_inv_nhdsGT_zero.eventually_ge_atTop r
  have h3 : ∀ᶠ z in 𝓝[>] (0 : ℝ), s.opp.sign * z ∉ w.marks := by
    have hc : ((w.marks \ {0})ᶜ : Set ℝ) ∈ 𝓝 (0 : ℝ) :=
      ((N5_2Fin.finite_marks w).subset sdiff_subset).isClosed.isOpen_compl.mem_nhds
        fun h => h.2 rfl
    have ht : Tendsto (fun z : ℝ => s.opp.sign * z) (𝓝[>] 0) (𝓝 0) := by
      have : Tendsto (fun z : ℝ => s.opp.sign * z) (𝓝 0) (𝓝 (s.opp.sign * 0)) :=
        (continuous_const.mul continuous_id).tendsto 0
      rw [mul_zero] at this
      exact this.mono_left nhdsWithin_le_nhds
    filter_upwards [ht.eventually hc, self_mem_nhdsWithin] with z hz hz0 hm
    refine hz ⟨hm, fun h0 => ?_⟩
    have hz0' : 0 < z := hz0
    rcases mul_eq_zero.1 h0 with h | h
    · revert h; cases s <;> simp [Side.opp, Side.sign]
    · exact hz0'.ne' h
  obtain ⟨z, ⟨⟨h1, h2⟩, h3⟩, h0⟩ := (((h1.and h2).and h3).and self_mem_nhdsWithin).exists
  have hz : 0 < z := h0
  have hx : s.opp.sign * z ≠ 0 := by cases s <;> simpa [Side.opp, Side.sign] using hz.ne'
  obtain ⟨t1, t2⟩ := hT _ hx
  have h4 := t2 h3
  have h5 : -(s.opp.sign * z)⁻¹ ∉ w'.marks := fun h => h3 (t1.2 h)
  rw [N14_1.heights_of_unmarked_cum hw 4 h3, N14_1.heights_of_unmarked_cum hw' 4 h5] at h4
  rw [total_eq_cum hr, ← h1]
  have e0 : w'.cum s z⁻¹ = w'.cum s r := by
    rw [← total_eq_cum hr, ← total_eq_cum fun x hx => (hr x hx).trans h2]
  rw [← e0]
  have hz' : 0 < z⁻¹ := inv_pos.2 hz
  cases s with
  | left =>
    have e1 : Side.left.opp.sign * z = z := by simp [Side.opp, Side.sign]
    rw [e1, if_neg (not_lt.2 hz.le), if_pos (neg_neg_of_pos hz'), abs_neg, abs_of_pos hz,
      abs_of_pos hz'] at h4
    have : lam 4 * (w.cum .right z - w'.cum .left z⁻¹) = 0 := by linear_combination h4
    have := (mul_eq_zero.1 this).resolve_left hl.ne'
    show w'.cum .left z⁻¹ = w.cum .right z
    linarith
  | right =>
    have e1 : Side.right.opp.sign * z = -z := by simp [Side.opp, Side.sign]
    rw [e1, inv_neg, neg_neg, if_pos (neg_neg_of_pos hz), if_neg (not_lt.2 hz'.le), abs_neg,
      abs_of_pos hz, abs_of_pos hz'] at h4
    have : lam 4 * (w.cum .left z - w'.cum .right z⁻¹) = 0 := by linear_combination -h4
    have := (mul_eq_zero.1 this).resolve_left hl.ne'
    show w'.cum .right z⁻¹ = w.cum .left z
    linarith

end IGBlueprint.Lib.ExtWangWuLevel
