import IGBlueprint.Lib.N72_3FinRooDefs
import IGBlueprint.Lib.N28_2P3HlpTail
import IGBlueprint.Lib.RadTransfer

/-!
# Node 72.3, `RootStep`: the foot is a measurable function of the path

`aem_cover`: the lifted tip at a fixed time is measurable (a sum of small logarithms). `null_hit`: the event that a continuous family has a zero.
`Rfo r q`: `q` is the least real value of the lifted path in turns, and `1 + q` is a bound of the real values in `[0, 1]`. `foot_meas`: `q` is measurable.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N72_3Fin.Roo

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N23_1 (radialCoverTip radialCoverTip_exp radialCoverTip_zero)
open IGBlueprint.Lib.N23_1Fin (AllGen continuous_coverTip)

/-- The place of the time in a partition. -/
def pl (t : ℝ≥0) (n i : ℕ) : ℝ≥0 := t * (i / n)

/-- The sum of the small logarithms. -/
def lgs (t : ℝ≥0) (n : ℕ) (r : Radial) : ℂ :=
  r.W 0 + ∑ i ∈ Finset.range n, -Complex.I * Complex.log (r.tip (pl t n (i + 1)) / r.tip (pl t n i))

theorem lgs_eq {r : Radial} (hA : AllGen r.W) (t : ℝ≥0) : ∀ᶠ n in atTop, lgs t n r = radialCoverTip r.W t := by
  have hc := continuous_coverTip hA
  have huc := (isCompact_Icc (a := (0 : ℝ≥0)) (b := t)).uniformContinuousOn_of_continuous hc.continuousOn
  obtain ⟨δ, hδ, h1⟩ := Metric.uniformContinuousOn_iff.1 huc 1 one_pos
  obtain ⟨N, hN⟩ := exists_nat_gt ((t : ℝ) / δ)
  filter_upwards [eventually_ge_atTop (max N 1)] with n hn
  have hn1 : 1 ≤ n := (le_max_right _ _).trans hn
  have hn0 : (0 : ℝ≥0) < n := by exact_mod_cast hn1
  have hn0' : (0 : ℝ) < n := by exact_mod_cast hn1
  have hNn : (N : ℝ) ≤ n := by exact_mod_cast (le_max_left _ _).trans hn
  have hmem : ∀ i ≤ n, pl t n i ∈ Icc (0 : ℝ≥0) t := fun i hi =>
    ⟨bot_le, by unfold pl; exact mul_le_of_le_one_right bot_le ((div_le_one hn0).2 (by exact_mod_cast hi))⟩
  have hstep : ∀ i ∈ Finset.range n, -Complex.I * Complex.log (r.tip (pl t n (i + 1)) / r.tip (pl t n i)) =
      radialCoverTip r.W (pl t n (i + 1)) - radialCoverTip r.W (pl t n i) := fun i hi => by
    have hi' : i < n := Finset.mem_range.1 hi
    have h2 := h1 _ (hmem (i + 1) hi') _ (hmem i hi'.le) (by
      rw [NNReal.dist_eq]
      unfold pl
      push_cast
      rw [show (t : ℝ) * ((i + 1) / n) - t * (i / n) = t / n by field_simp; ring, abs_of_nonneg (by positivity), div_lt_iff₀ hn0']
      rw [div_lt_iff₀ hδ] at hN
      nlinarith)
    rw [Complex.dist_eq] at h2
    have e : r.tip (pl t n (i + 1)) / r.tip (pl t n i) = Complex.exp (Complex.I * (radialCoverTip r.W (pl t n (i + 1)) - radialCoverTip r.W (pl t n i))) := by
      rw [mul_sub, Complex.exp_sub, radialCoverTip_exp hA.cont (hA.gen0 _), radialCoverTip_exp hA.cont (hA.gen0 _)]; rfl
    have h3 : |(radialCoverTip r.W (pl t n (i + 1)) - radialCoverTip r.W (pl t n i)).re| < 1 := (Complex.abs_re_le_norm _).trans_lt h2
    have h4 := abs_lt.1 h3
    have h5 := Real.pi_gt_three
    rw [e, Complex.log_exp (by rw [Complex.I_mul_im]; linarith) (by rw [Complex.I_mul_im]; linarith), ← mul_assoc, neg_mul, Complex.I_mul_I]; ring
  unfold lgs
  rw [Finset.sum_congr rfl hstep, Finset.sum_range_sub (fun i => radialCoverTip r.W (pl t n i))]
  have e0 : pl t n 0 = 0 := by unfold pl; simp
  have e1 : pl t n n = t := by unfold pl; rw [div_self hn0.ne', mul_one]
  rw [e0, e1, radialCoverTip_zero hA.cont (hA.gen0 0)]; ring

/-- **The lifted tip at a fixed time is measurable.** -/
theorem aem_cover {P : Measure Radial} (hP : ∀ᵐ r ∂P, AllGen r.W) (t : ℝ≥0) : AEMeasurable (fun r => radialCoverTip r.W t) P := by
  have h1 : ∀ s : ℝ≥0, AEMeasurable (fun r : Radial => r.tip s) P := fun s =>
    N28_2P3.aemeas_tip (P := P) (R := fun r : Radial => r) aemeasurable_id (t := fun _ => s) aemeasurable_const (by
      filter_upwards [hP] with x hx
      exact ⟨hx.cont, hx.tip0.continuousOn, fun v _ => hx.gen0 v⟩)
  have h0 : AEMeasurable (fun r : Radial => (r.W 0 : ℂ)) P :=
    (Complex.measurable_ofReal.comp (RadTransfer.measurable_W 0)).aemeasurable
  refine aemeasurable_of_tendsto_metrizable_ae atTop (f := fun n => lgs t n) (fun n => ?_) ?_
  · unfold lgs
    refine h0.add (Finset.aemeasurable_fun_sum _ fun i _ => ?_)
    exact ((Complex.measurable_log.comp_aemeasurable ((h1 _).div (h1 _))).const_mul _)
  · filter_upwards [hP] with r hr
    exact tendsto_const_nhds.congr' ((lgs_eq hr t).mono fun n hn => hn.symm)

/-- **The event that a continuous family has a zero.** -/
theorem null_hit {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {f : ℝ≥0 → Ω → ℝ} (h1 : ∀ t, AEMeasurable (f t) P)
    (h2 : ∀ᵐ ω ∂P, Continuous fun t => f t ω) (h3 : ∀ t ω, 0 ≤ f t ω) (n : ℝ≥0) : NullMeasurableSet {ω | ∃ t ≤ n, f t ω = 0} P := by
  have hE : NullMeasurableSet (⋂ m : ℕ, ⋃ i : ℕ, {ω | f (min (TopologicalSpace.denseSeq ℝ≥0 i) n) ω < 1 / ((m : ℝ) + 1)}) P :=
    .iInter fun m => .iUnion fun i => nullMeasurableSet_lt (h1 _) aemeasurable_const
  refine hE.congr ?_
  filter_upwards [h2] with ω hω
  refine propext ⟨fun h => ?_, fun ⟨t, ht, h0⟩ => ?_⟩
  · obtain ⟨t, ht, hmin⟩ := (isCompact_Icc (a := (0 : ℝ≥0)) (b := n)).exists_isMinOn ⟨0, le_rfl, bot_le⟩ hω.continuousOn
    refine ⟨t, ht.2, le_antisymm (le_of_forall_pos_lt_add fun ε hε => ?_) (h3 _ _)⟩
    obtain ⟨m, hm⟩ := exists_nat_one_div_lt hε
    obtain ⟨i, hi⟩ := mem_iUnion.1 (mem_iInter.1 h m)
    have h4 := hmin (show min (TopologicalSpace.denseSeq ℝ≥0 i) n ∈ Icc 0 n from ⟨bot_le, min_le_right _ _⟩)
    rw [zero_add]
    exact (show f t ω ≤ _ from h4).trans_lt (lt_trans hi hm)
  · refine mem_iInter.2 fun m => mem_iUnion.2 ?_
    have hg : Continuous fun s : ℝ≥0 => f (min s n) ω := hω.comp (continuous_id.min continuous_const)
    have h4 : ∀ᶠ s in 𝓝 t, f (min s n) ω < 1 / ((m : ℝ) + 1) := hg.continuousAt.eventually_lt continuousAt_const (by
      simp only [min_eq_left ht, h0]; positivity)
    obtain ⟨i, hi⟩ := (TopologicalSpace.denseRange_denseSeq ℝ≥0).exists_mem_open isOpen_interior ⟨t, mem_interior_iff_mem_nhds.2 h4⟩
    exact ⟨i, (interior_subset hi : TopologicalSpace.denseSeq ℝ≥0 i ∈ {s | f (min s n) ω < 1 / ((m : ℝ) + 1)})⟩

/-- **What the band says about the real values of the lifted path.** -/
def Rfo (r : Radial) (q : ℝ) : Prop := q ∈ Ioo (-1 : ℝ) 0 ∧ (∃ t, cv r t = q) ∧ ∀ (t : ℝ≥0) (y : ℝ), cv r t = y → q ≤ y ∧ (y ∈ Icc (0 : ℝ) 1 → y ≤ 1 + q)

/-- The distance to the real points up to `s`. -/
def gs (s : ℝ) (z : ℂ) : ℝ := |z.im| + max (z.re - s) 0

theorem gs_zero {s : ℝ} {z : ℂ} : gs s z = 0 ↔ z.im = 0 ∧ z.re ≤ s := by
  unfold gs
  rw [add_eq_zero_iff_of_nonneg (abs_nonneg _) (le_max_right _ _), abs_eq_zero, max_eq_right_iff, sub_nonpos]

/-- The event that there is a real value up to `s`. -/
def Ev (s : ℝ) : Set Radial := {r | ∃ t, gs s (cv r t) = 0}

theorem null_Ev {P : Measure Radial} (hP : ∀ᵐ r ∂P, AllGen r.W) (s : ℝ) : NullMeasurableSet (Ev s) P := by
  have hg : Continuous (gs s) := by unfold gs; fun_prop
  have h0 : AEMeasurable (fun r : Radial => (r.W 0 : ℂ)) P :=
    (Complex.measurable_ofReal.comp (RadTransfer.measurable_W 0)).aemeasurable
  have h1 : ∀ n : ℕ, NullMeasurableSet {r : Radial | ∃ t ≤ (n : ℝ≥0), gs s (cv r t) = 0} P := fun n =>
    null_hit (f := fun t r => gs s (cv r t)) (fun t => hg.measurable.comp_aemeasurable (((aem_cover hP t).sub h0).div_const _))
      (hP.mono fun r hr => hg.comp (((continuous_coverTip hr).sub continuous_const).div_const _))
      (fun t r => add_nonneg (abs_nonneg _) (le_max_right _ _)) n
  have e : Ev s = ⋃ n : ℕ, {r : Radial | ∃ t ≤ (n : ℝ≥0), gs s (cv r t) = 0} := by
    ext r
    simp only [mem_iUnion]
    exact ⟨fun ⟨t, ht⟩ => (exists_nat_ge t).imp fun n hn => ⟨t, hn, ht⟩, fun ⟨n, t, _, ht⟩ => ⟨t, ht⟩⟩
  rw [e]; exact .iUnion h1

/-- **The foot is a measurable function of the path.** -/
theorem foot_meas {P : Measure Radial} (hP : ∀ᵐ r ∂P, AllGen r.W) : ∃ Q : Radial → ℝ, Measurable Q ∧ ∀ᵐ r ∂P, ∀ q, Rfo r q → q = Q r := by
  let h : {s : ℚ // -1 < s} → Radial → ℝ≥0∞ := fun s r => (Ev (s.1 : ℝ))ᶜ.indicator (fun _ => ⊤) r + ENNReal.ofReal ((s.1 : ℝ) + 1)
  let Q₀ : Radial → ℝ := fun r => (⨅ s, h s r).toReal - 1
  have hm : AEMeasurable Q₀ P := by
    refine (AEMeasurable.ennreal_toReal (AEMeasurable.iInf fun s => ?_)).sub_const 1
    exact (aemeasurable_const.indicator₀ (null_Ev hP _).compl).add_const _
  refine ⟨hm.mk, hm.measurable_mk, ?_⟩
  filter_upwards [hm.ae_eq_mk] with r hr q ⟨hq, ⟨t, ht⟩, h1⟩
  rw [← hr]
  have hE : ∀ s : ℝ, r ∈ Ev s ↔ q ≤ s := fun s => by
    constructor
    · rintro ⟨u, hu⟩
      obtain ⟨a1, a2⟩ := gs_zero.1 hu
      exact (h1 u (cv r u).re (Complex.ext (by simp) (by simpa using a1))).1.trans a2
    · exact fun hs => ⟨t, gs_zero.2 (by rw [ht]; exact ⟨by simp, by simpa using hs⟩)⟩
  have h2 : ⨅ s, h s r = ENNReal.ofReal (q + 1) := by
    refine le_antisymm (ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_) (le_iInf fun s => ?_)
    · obtain ⟨s, hs1, hs2⟩ := exists_rat_btwn (show q < q + ε by have : (0 : ℝ) < ε := hε; linarith)
      have hs : -1 < s := by have := hq.1.trans hs1; exact_mod_cast this
      refine (iInf_le _ (⟨s, hs⟩ : {s : ℚ // -1 < s})).trans ?_
      show (Ev (s : ℝ))ᶜ.indicator (fun _ => ⊤) r + ENNReal.ofReal ((s : ℝ) + 1) ≤ _
      rw [indicator_of_notMem (notMem_compl_iff.2 ((hE s).2 hs1.le)), zero_add, ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_add (p := q + 1) (q := (ε : ℝ)) (by linarith [hq.1]) ε.2]
      exact ENNReal.ofReal_le_ofReal (by linarith)
    · show _ ≤ (Ev (s.1 : ℝ))ᶜ.indicator (fun _ => ⊤) r + ENNReal.ofReal ((s.1 : ℝ) + 1)
      by_cases hs : r ∈ Ev (s.1 : ℝ)
      · rw [indicator_of_notMem (notMem_compl_iff.2 hs), zero_add]
        exact ENNReal.ofReal_le_ofReal (by linarith [(hE _).1 hs])
      · rw [indicator_of_mem hs, top_add]; exact le_top
  show q = (⨅ s, h s r).toReal - 1
  rw [h2, ENNReal.toReal_ofReal (by linarith [hq.1])]; ring

end IGBlueprint.Lib.N72_3Fin.Roo
