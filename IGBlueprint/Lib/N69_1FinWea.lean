import IGBlueprint.Lib.N69_1FinErl
import IGBlueprint.Lib.N6_3Init
import IGBlueprint.Lib.N48_3FinClk
import IGBlueprint.Lib.N77_3FinInner

/-!
# Node 69.1: weak cuts of a curve near its start

`WCut F t`: no point is visited before and after the time `t`. `WEarly c`: there are weak cuts at arbitrarily small times. `meas_early`: this is a Borel
property of the curve. `thin_germ`: so "some initial piece has early weak cuts" is a property of the germ at the start.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N69_1Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N6_3 (Germ stubSeq stubF tower rad rad_pos)

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable
attribute [-instance] curveTopology instEDistOnePoint instWeakPseudoEMetricSpaceOnePoint instWeakEMetricSpaceOnePoint

/-- No point is visited before and after the time `t`. -/
def WCut (F : ℝ → Sph) (t : ℝ) : Prop := t ∈ Ioo (0 : ℝ) 1 ∧ ∀ s ∈ Ico (0 : ℝ) t, ∀ r ∈ Ioc t 1, F s ≠ F r

/-- Weak cuts at arbitrarily small times. -/
def WEarly (F : ℝ → Sph) : Prop := ∀ ε : ℝ, 0 < ε → ∃ t ∈ Ioo (0 : ℝ) ε, WCut F t

/-- The distance of two points of the curve. -/
def edd (c : Curve) (p : ℝ × ℝ) : ℝ≥0∞ := edist (c.run p.1) (c.run p.2)

/-- The countable form. -/
def WQ (c : Curve) : Prop := ∀ n : ℕ, ∃ a : ℕ, ∀ m : ℕ, ∃ q : ℚ, (1 / ((a : ℝ) + 1) ≤ q ∧ (q : ℝ) ≤ 1 / ((n : ℝ) + 2)) ∧ ∃ k : ℕ, ∀ x y : ℚ,
  (0 ≤ (x : ℝ) ∧ (x : ℝ) ≤ q - 1 / ((m : ℝ) + 1)) → (q + 1 / ((m : ℝ) + 1) ≤ (y : ℝ) ∧ (y : ℝ) ≤ 1) → ((k : ℝ≥0∞) + 1)⁻¹ ≤ edd c ((x : ℝ), (y : ℝ))

theorem meas_WQ : MeasurableSet {c : Curve | WQ c} := by
  have hbs : BorelSpace Sph := ⟨rfl⟩
  refine measurableSet_setOfPred.2 (Measurable.forall fun n => Measurable.exists fun a => Measurable.forall fun m => Measurable.exists fun q =>
    Measurable.and measurable_const (Measurable.exists fun k => Measurable.forall fun x => Measurable.forall fun y => Measurable.imp measurable_const
      (Measurable.imp measurable_const (measurableSet_setOfPred.1 ?_))))
  have h : Measurable fun c : Curve => edd c ((x : ℝ), (y : ℝ)) := (N1_1.measurable_run (x : ℝ)).edist (N1_1.measurable_run (y : ℝ))
  exact measurableSet_le measurable_const h

theorem run_cts (c : Curve) : Continuous c.run := N17_2Window.continuous_run c

theorem edd_zero {c : Curve} {s r : ℝ} : edd c (s, r) = 0 ↔ c.run s = c.run r := edist_eq_zero

theorem min_pos {Φ : ℝ × ℝ → ℝ≥0∞} (hΦ : Continuous Φ) {S : Set (ℝ × ℝ)} (hS : IsCompact S) (h : ∀ p ∈ S, Φ p ≠ 0) :
    ∃ k : ℕ, ∀ p ∈ S, ((k : ℝ≥0∞) + 1)⁻¹ ≤ Φ p := by
  rcases S.eq_empty_or_nonempty with he | hne
  · exact ⟨0, fun p hp => absurd hp (he ▸ notMem_empty _)⟩
  · obtain ⟨p, hp, hmin⟩ := hS.exists_isMinOn hne hΦ.continuousOn
    obtain ⟨k, hk⟩ := ENNReal.exists_inv_nat_lt (h p hp)
    exact ⟨k, fun q hq => ((ENNReal.inv_le_inv.2 le_self_add).trans hk.le).trans (hmin hq)⟩

theorem near_rat {Φ : ℝ × ℝ → ℝ≥0∞} (hΦ : Continuous Φ) {s r B B' : ℝ} (h0 : Φ (s, r) = 0) (hs : s < B) (hr : B' < r) (k : ℕ) :
    ∃ x y : ℚ, s < x ∧ (x : ℝ) < B ∧ B' < y ∧ (y : ℝ) < r ∧ Φ (x, y) < ((k : ℝ≥0∞) + 1)⁻¹ := by
  have h4 : ∀ᶠ p in 𝓝 (s, r), Φ p < ((k : ℝ≥0∞) + 1)⁻¹ := hΦ.continuousAt.eventually (gt_mem_nhds (by rw [h0]; exact ENNReal.inv_pos.2 (by finiteness)))
  obtain ⟨U, hU, V, hV, h5⟩ := mem_nhds_prod_iff.1 h4
  obtain ⟨δ, hδ, hb⟩ := Metric.mem_nhds_iff.1 hU
  obtain ⟨δ', hδ', hb'⟩ := Metric.mem_nhds_iff.1 hV
  obtain ⟨x, hx1, hx2⟩ := exists_rat_btwn (lt_min (show s < s + δ by linarith) hs)
  obtain ⟨y, hy1, hy2⟩ := exists_rat_btwn (max_lt (show r - δ' < r by linarith) hr)
  have b1 := hx2.trans_le (min_le_left _ _)
  have b2 := (le_max_left _ _).trans_lt hy1
  have a1 : (x : ℝ) ∈ U := hb (by rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith)
  have a2 : (y : ℝ) ∈ V := hb' (by rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith)
  exact ⟨x, y, hx1, hx2.trans_le (min_le_right _ _), (le_max_right _ _).trans_lt hy1, hy2, h5 (mk_mem_prod a1 a2)⟩

theorem ed_cts (c : Curve) : Continuous (edd c) :=
  ((run_cts c).comp continuous_fst).edist ((run_cts c).comp continuous_snd)

theorem WQ_of {c : Curve} (h : WEarly c.run) : WQ c := by
  intro n
  obtain ⟨t, ht, ⟨h0, h1⟩, h2⟩ := h (1 / ((n : ℝ) + 2)) (by positivity)
  obtain ⟨a, ha⟩ := exists_nat_one_div_lt h0
  refine ⟨a, fun m => ?_⟩
  have hm : (0 : ℝ) < 1 / ((m : ℝ) + 1) := by positivity
  obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (max_lt ha (sub_lt_self t hm))
  have hq3 := (le_max_left _ _).trans_lt hq1
  have hq4 := (le_max_right _ _).trans_lt hq1
  refine ⟨q, ⟨hq3.le, (hq2.trans ht.2).le⟩, ?_⟩
  set S : Set (ℝ × ℝ) := Icc 0 (q - 1 / ((m : ℝ) + 1)) ×ˢ Icc (q + 1 / ((m : ℝ) + 1)) 1 with hS
  obtain ⟨k, hk⟩ := min_pos (ed_cts c) (S := S) (isCompact_Icc.prod isCompact_Icc) fun p hp h0 =>
    h2 p.1 ⟨hp.1.1, by linarith [hp.1.2]⟩ p.2 ⟨by linarith [hp.2.1], hp.2.2⟩ (edd_zero.1 h0)
  exact ⟨k, fun x y hx hy => hk _ ⟨hx, hy⟩⟩

theorem early_of_WQ {c : Curve} (h : WQ c) : WEarly c.run := by
  intro ε hε
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
  obtain ⟨a, ha⟩ := h n
  choose q hq hk using ha
  obtain ⟨t, ht, φ, hφ, hlim⟩ := (isCompact_Icc (a := 1 / ((a : ℝ) + 1)) (b := 1 / ((n : ℝ) + 2))).tendsto_subseq fun m => (hq m : (q m : ℝ) ∈ Icc _ _)
  have hn2 : 1 / ((n : ℝ) + 2) < 1 / ((n : ℝ) + 1) := one_div_lt_one_div_of_lt (by positivity) (by linarith)
  have h12 : 1 / ((n : ℝ) + 2) < 1 := by rw [div_lt_one (by positivity)]; linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  have ht0 : 0 < t := lt_of_lt_of_le (by positivity) ht.1
  refine ⟨t, ⟨ht0, (ht.2.trans_lt hn2).trans hn⟩, ⟨ht0, ht.2.trans_lt h12⟩, fun s hs r hr he => ?_⟩
  have h0 : Tendsto (fun m : ℕ => 1 / ((φ m : ℝ) + 1)) atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ.tendsto_atTop
  have e1 := (hlim.sub h0).eventually (lt_mem_nhds (show s < t - 0 by rw [sub_zero]; exact hs.2))
  have e2 := (hlim.add h0).eventually (gt_mem_nhds (show t + 0 < r by rw [add_zero]; exact hr.1))
  obtain ⟨m, h1, h2⟩ := (e1.and e2).exists
  obtain ⟨k, h3⟩ := hk (φ m)
  obtain ⟨x, y, a1, a2, a3, a4, a5⟩ := near_rat (ed_cts c) (edd_zero.2 he) h1 h2 k
  exact absurd (h3 x y ⟨hs.1.trans a1.le, a2.le⟩ ⟨a3.le, a4.le.trans hr.2⟩) (not_le.2 a5)

/-- Some initial pieces have early weak cuts. -/
def ThinS : Set Curve := {c | ∃ᶠ N in atTop, WQ (stubSeq N c)}

theorem thin_germ : Germ stubSeq ThinS := fun M => by
  refine MeasurableSpace.measurableSet_comap.2 ⟨{d | ∃ᶠ N in atTop, WQ (stubF N M d)}, ?_, ?_⟩
  · exact N6_3.measurableSet_frequently fun N => meas_WQ.preimage (tower.fmeas N M)
  · ext c
    exact frequently_congr ((eventually_ge_atTop M).mono fun N hN => by rw [tower.comp N M hN c])

theorem first_bdd (c : Curve) (U : Set Sph) : BddBelow (insert 1 {t ∈ unitInterval | c.run t ∈ U}) :=
  ⟨0, by rintro x (rfl | hx); exacts [zero_le_one, hx.1.1]⟩

theorem first_mem (c : Curve) (U : Set Sph) : c.firstTime U ∈ unitInterval :=
  ⟨le_csInf (insert_nonempty _ _) (by rintro x (rfl | hx); exacts [zero_le_one, hx.1.1]), csInf_le (first_bdd c U) (mem_insert _ _)⟩

theorem first_pos {c : Curve} {U : Set Sph} (hU : IsClosed U) (h : c.run 0 ∉ U) : 0 < c.firstTime U := by
  obtain ⟨δ, hδ, h1⟩ := Metric.eventually_nhds_iff.1 ((run_cts c).continuousAt.eventually (hU.isOpen_compl.mem_nhds h))
  refine (lt_min hδ one_pos).trans_le (le_csInf (insert_nonempty _ _) ?_)
  rintro x (rfl | hx)
  · exact min_le_right _ _
  · refine (min_le_left _ _).trans (not_lt.1 fun h2 => h1 ?_ hx.2)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hx.1.1]; exact h2

/-- **Some initial piece has early weak cuts.** -/
def Thin (F : ℝ → Sph) : Prop := ∃ σ ∈ Ioc (0 : ℝ) 1, WEarly fun u => F (σ * u)

theorem thin_of {c : Curve} (h : c ∈ ThinS) : Thin c.run := by
  obtain ⟨N, hN⟩ := h.exists
  have h1 := early_of_WQ hN
  set τ := c.firstTime (N6_3.outside c.start (rad N))
  have hτ : τ ∈ unitInterval := first_mem c _
  have e : stubSeq N c = c.part 0 τ := N6_3.stub_eq c _
  have h2 : WEarly fun u => c.run (τ * u) := fun ε hε => by
    obtain ⟨t, ht, h3, h4⟩ := h1 ε hε
    refine ⟨t, ht, h3, fun s hs r hr he => h4 s hs r hr ?_⟩
    rw [e, N48_3Fin.part_run c hτ ⟨hs.1, hs.2.le.trans h3.2.le⟩, N48_3Fin.part_run c hτ ⟨h3.1.le.trans hr.1.le, hr.2⟩]; exact he
  refine ⟨τ, ⟨lt_of_le_of_ne hτ.1 fun h0 => ?_, hτ.2⟩, h2⟩
  obtain ⟨t, -, h3, h4⟩ := h2 1 one_pos
  exact h4 0 ⟨le_rfl, h3.1⟩ 1 ⟨h3.2, le_rfl⟩ (by show c.run (τ * 0) = c.run (τ * 1); rw [← h0, zero_mul, zero_mul])

theorem thin_mem {c : Curve} (h : N57_1Fin.Early c) : c ∈ ThinS := by
  refine Eventually.frequently (Eventually.of_forall fun N => WQ_of fun ε hε => ?_)
  set τ := c.firstTime (N6_3.outside c.start (rad N))
  have hτ : τ ∈ unitInterval := first_mem c _
  have e : stubSeq N c = c.part 0 τ := N6_3.stub_eq c _
  have hτ0 : 0 < τ := by
    refine lt_of_le_of_ne hτ.1 fun h0 => ?_
    have h1 := first_pos (c := c) (U := N6_3.outside c.start (rad N)) (N6_3.isClosed_outside _ _) (fun h => h (show IGBlueprint.sdist (c.run 0) (c.run 0) < _ by rw [CurveBorel.sdist_self]; exact rad_pos N))
    exact h1.ne h0
  obtain ⟨t, ht, h1⟩ := h (min 1 ε * τ) (by positivity)
  obtain ⟨h2, h3⟩ := N57_1Fin.cut_iff.1 h1
  have h4 : t / τ < min 1 ε := (div_lt_iff₀ hτ0).2 ht.2
  refine ⟨t / τ, ⟨div_pos ht.1 hτ0, h4.trans_le (min_le_right _ _)⟩, ⟨div_pos ht.1 hτ0, h4.trans_le (min_le_left _ _)⟩, fun s hs r hr he => ?_⟩
  have hs1 : s ∈ unitInterval := ⟨hs.1, hs.2.le.trans (h4.le.trans (min_le_left _ _))⟩
  have hr1 : r ∈ unitInterval := ⟨(div_pos ht.1 hτ0).le.trans hr.1.le, hr.2⟩
  rw [e, N48_3Fin.part_run c hτ hs1, N48_3Fin.part_run c hτ hr1] at he
  have h5 : τ * s < t := by rw [mul_comm]; exact (lt_div_iff₀ hτ0).1 hs.2
  have h6 : t < τ * r := by rw [mul_comm]; exact (div_lt_iff₀ hτ0).1 hr.1
  exact h5.ne (h3 _ ⟨mul_nonneg hτ.1 hs1.1, h5.le⟩ _ ⟨h6.le, (mul_le_of_le_one_right hτ.1 hr1.2).trans hτ.2⟩ he).1

end IGBlueprint.Lib.N69_1Fin
