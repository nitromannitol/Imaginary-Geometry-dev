import IGBlueprint.Lib.N21_2FinMeas

/-! # Node 21.2: the Borel event which carries the representation

The event asks, on every ball of a countable family which misses the ray, that the field is the
limit of the exterior means at rational times. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N21_2Fin

open N21_3

variable {e : PlaneRay}

/-- The ball has a positive distance from the ray, read at rational times. -/
def Far (e : PlaneRay) (t : ℝ) (c : ℂ) (ρ : ℝ) : Prop :=
  ∃ n : ℕ, ∀ q : ℚ, (q : ℝ) ≤ t → ρ + 1 / ((n : ℝ) + 1) ≤ ‖e.η q - c‖

theorem far_iff (he : e.generated) {t : ℝ} {c : ℂ} {ρ : ℝ} (h0 : (0 : ℂ) ∉ closedBall c ρ) :
    Far e t c ρ ↔ Disjoint (closedBall c ρ) (e.trace t) := by
  constructor
  · rintro ⟨n, hn⟩
    refine disjoint_right.2 fun z hz hzB => ?_
    rcases hz with rfl | ⟨s, hs, rfl⟩
    · exact h0 hzB
    · have hc : Continuous fun v : ℝ => ‖e.η v - c‖ :=
        ((N20_0.continuous_of_generated he).2.sub continuous_const).norm
      have h1 : ‖e.η s - c‖ < ρ + 1 / ((n : ℝ) + 1) := by
        rw [mem_closedBall, dist_eq_norm] at hzB
        have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
        linarith
      obtain ⟨δ, hδ, h2⟩ := Metric.eventually_nhds_iff.1 (hc.continuousAt.eventually (Iio_mem_nhds h1))
      obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show s - δ < s by linarith)
      have h3 := h2 (y := (q : ℝ)) (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith)
      exact absurd (hn q (hq2.le.trans hs)) (not_le.2 h3)
  · intro hd
    obtain ⟨y, hy, hyd⟩ := (trace_closed he t).exists_infDist_eq_dist ⟨0, mem_insert _ _⟩ c
    have h1 : ρ < dist c y := by
      by_contra h
      exact disjoint_right.1 hd hy (by rw [mem_closedBall, dist_comm]; exact not_lt.1 h)
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.2 h1)
    refine ⟨n, fun q hq => ?_⟩
    have h2 : infDist c (e.trace t) ≤ dist c (e.η q) := infDist_le_dist_of_mem (Or.inr ⟨q, hq, rfl⟩)
    rw [hyd, dist_comm c (e.η q), dist_eq_norm (e.η q) c] at h2
    linarith

/-- The rational form of `Near`. -/
def NearQ (p : Seed) (e : PlaneRay) (t : ℝ) (m : ℤ) (B : Set ℂ) (ψ : ℂ → ℝ) (x : ℝ) : Prop :=
  ∀ n : ℕ, ∃ q₀ : ℚ, (q₀ : ℝ) < t ∧ B ⊆ e.exterior q₀ ∧ ∀ q : ℚ, q₀ ≤ q → (q : ℝ) < t → B ⊆ e.exterior q →
    |x - ((if B ⊆ e.exterior q then ∫ z, e.extMean p q z * ψ z else 0) - m * p.r * ∫ z, ψ z)| ≤ 1 / ((n : ℝ) + 1)

theorem Near.rat (he : e.generated) {p : Seed} {t : ℝ} {m : ℤ} {B : Set ℂ} (hB : IsCompact B) {ψ : ℂ → ℝ} {x : ℝ}
    (h : Near p e t m B ψ x) : NearQ p e t m B ψ x := fun n => by
  obtain ⟨u₀, hu₀, hB₀, h1⟩ := h (1 / ((n : ℝ) + 1)) (by positivity)
  obtain ⟨u', hu', hB'⟩ := exterior_open_right he hB hB₀
  obtain ⟨q₀, hq1, hq2⟩ := exists_rat_btwn (lt_min hu' hu₀)
  refine ⟨q₀, hq2.trans_le (min_le_right _ _), hB'.trans (exterior_anti e (hq2.le.trans (min_le_left _ _))),
    fun q hq hqt hqB => ?_⟩
  rw [ite_eq_left hqB]
  exact h1 q (hq1.le.trans (by exact_mod_cast hq)) hqt hqB

theorem NearQ.real (he : e.generated) (hX : Continuous e.X) {p : Seed} (hq : 0 < p.q) {t : ℝ} {m : ℤ} {B : Set ℂ}
    (ψ : PlaneTest) (hψ : tsupport (ψ : ℂ → ℝ) ⊆ B) {x : ℝ} (h : NearQ p e t m B ψ x) : Near p e t m B ψ x := by
  intro ε hε
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
  obtain ⟨q₀, hq₀, hB₀, h1⟩ := h n
  refine ⟨q₀, hq₀, hB₀, fun u hu hut huB => ?_⟩
  refine le_trans ?_ hn.le
  rcases hu.eq_or_lt with rfl | hlt
  · have := h1 q₀ le_rfl hut huB
    rwa [ite_eq_left huB] at this
  have hT : (q₀ : ℝ) + ((u - q₀).toNNReal : ℝ) = u := by rw [Real.coe_toNNReal _ (by linarith)]; ring
  have h2 := tested_cont he hX hq (q₀ : ℝ) (u - q₀).toNNReal (W := ⟨e.exterior u, isOpen_exterior he u⟩)
    (by rw [hT]; exact subset_rfl) (toWin ψ (hψ.trans huB))
  rw [hT] at h2
  have h3 : Tendsto (fun v => |x - ((∫ z, e.extMean p v z * ψ z) - m * p.r * ∫ z, ψ z)|) (𝓝[Ioo (q₀ : ℝ) u] u)
      (𝓝 |x - ((∫ z, e.extMean p u z * ψ z) - m * p.r * ∫ z, ψ z)|) :=
    (tendsto_const_nhds.sub (((h2 u (right_mem_Icc.2 hu)).mono_left
      (nhdsWithin_mono _ Ioo_subset_Icc_self)).sub_const _)).abs
  refine le_of_tendsto_of_frequently h3 (frequently_iff.2 fun {U} hU => ?_)
  obtain ⟨δ, hδ, hsub⟩ := Metric.mem_nhdsWithin_iff.1 hU
  obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show max (q₀ : ℝ) (u - δ) < u from max_lt hlt (by linarith))
  have hq3 := (le_max_left _ _).trans_lt hq1
  have hq4 := (le_max_right _ _).trans_lt hq1
  refine ⟨q, hsub ⟨by rw [mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith, hq3, hq2⟩, ?_⟩
  have hqB := huB.trans (exterior_anti e hq2.le)
  have h4 := h1 q (by exact_mod_cast hq3.le) (hq2.trans hut) hqB
  rwa [ite_eq_left hqB] at h4

/-- **The event.** -/
def EvS (p : Seed) (R : PlaneRay → PlaneRay) (T : PlaneRay → ℝ) (W : Window) : Set (PlaneRay × Fld W) :=
  {x | ∃ m : ℤ, ∀ i j : ℕ, closedBall (ctr i) (rad j) ⊆ points W → Far (R x.1) (T x.1) (ctr i) (rad j) →
    ∀ k : TIdx, tsupport (tests k : ℂ → ℝ) ⊆ closedBall (ctr i) (rad j) →
      ∀ hW : tsupport (tests k : ℂ → ℝ) ⊆ points W,
        NearQ p (R x.1) (T x.1) m (closedBall (ctr i) (rad j)) (tests k) (x.2 (toWin (tests k) hW))}

/-- **The event is Borel.** -/
theorem measurableSet_evS (p : Seed) {R : PlaneRay → PlaneRay} (hR : Measurable R) (hg : ∀ e, (R e).generated)
    {T : PlaneRay → ℝ} (hT : Measurable T) (W : Window) : MeasurableSet (EvS p R T W) := by
  have hR' : Measurable fun x : PlaneRay × Fld W => R x.1 := hR.comp measurable_fst
  have hg' : ∀ x : PlaneRay × Fld W, (R x.1).generated := fun x => hg _
  have hT' : Measurable fun x : PlaneRay × Fld W => T x.1 := hT.comp measurable_fst
  refine measurableSet_setOfPred.2 (Measurable.exists fun m => Measurable.forall fun i => Measurable.forall fun j =>
    Measurable.forall fun _ => Measurable.imp ?_ (Measurable.forall fun k => Measurable.forall fun hk =>
      Measurable.forall fun hW => Measurable.forall fun n => Measurable.exists fun q₀ => Measurable.and ?_
        (Measurable.and ?_ (Measurable.forall fun q => Measurable.forall fun _ => Measurable.imp ?_ (Measurable.imp ?_ ?_)))))
  · refine Measurable.exists fun n => Measurable.forall fun q => Measurable.imp ?_ ?_
    · exact measurableSet_setOfPred.1 (measurableSet_le measurable_const hT')
    · exact measurableSet_setOfPred.1 (measurableSet_le measurable_const
        ((((measurable_rayη (q : ℝ)).comp hR').sub measurable_const).norm))
  · exact measurableSet_setOfPred.1 (measurableSet_lt measurable_const hT')
  · exact measurableSet_setOfPred.1 (measurableSet_ball_exterior hR' hg' _ _ (rad_pos j))
  · exact measurableSet_setOfPred.1 (measurableSet_lt measurable_const hT')
  · exact measurableSet_setOfPred.1 (measurableSet_ball_exterior hR' hg' _ _ (rad_pos j))
  · refine measurableSet_setOfPred.1 (measurableSet_le ?_ measurable_const)
    have h1 : Measurable fun x : PlaneRay × Fld W => x.2 (toWin (tests k) hW) :=
      (LQGMetric.measurable_distOn_apply _).comp measurable_snd
    exact (h1.sub ((measurable_tested hR' hg' p q (rad_pos j) (tests k) hk).sub measurable_const)).norm

end IGBlueprint.Lib.N21_2Fin
