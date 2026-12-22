import IGBlueprint.Lib.N8_4FirstSeq
import IGBlueprint.Lib.N8_4SmallFirst

/-! 8.4: integration over the first stage of the pass of a wall which opens at the bottom. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical
namespace IGBlueprint.Lib.N8_4
open IGBlueprint IGBlueprint.Lib N7_3Base N7_3Geometry N8_2PassPrem N8_1StageAlign
open InteractingSLE LQGMetric N42_1RecordOperations N8_2CodeCont N42_1RootCode

set_option maxHeartbeats 1000000 in
/-- The pass values of the walls with a small bottom step tend to the value of the wall which
opens at the bottom. -/
theorem first_limit {k : ℝ} (hk : ordinary k) {w : Wall} (hw : w.valid) (hb : w.bottom < 0)
    {a : ℕ → ℝ} (ha : ∀ n, 0 < a n ∧ ∀ i, a n < w.pos i)
    (ha0 : Tendsto a atTop (𝓝 0)) (g : ℕ → Curve → ℝ) (f : Curve → ℝ) (hf : Measurable f)
    (hg : ∀ n, Measurable (g n)) {C : ℝ} (hC : 0 ≤ C) (hfb : ∀ x, |f x| ≤ C)
    (hgb : ∀ n x, |g n x| ≤ C)
    (Hend : EndLimit .left w (fun n => w.changeBottom (a n)) g f) :
    Tendsto (fun n => passValue k .left (w.steps.length + 2) (arcTest (g n))
        (start8 (passWord k .left (w.changeBottom (a n))))) atTop
      (𝓝 (passValue k .left (w.steps.length + 1) (arcTest f) (start8 (passWord k .left w)))) := by
  have hk0 : 0 < k := hk.1
  set V : ℕ → Word := fun n => passWord k .left (w.changeBottom (a n)) with hVdef
  set L : ℝ := passValue k .left (w.steps.length + 1) (arcTest f) (start8 (passWord k .left w))
    with hLdef
  have hVv : ∀ n, (w.changeBottom (a n)).valid := fun n => changeBottom_valid hw (ha n).1 (ha n).2
  have hVok : ∀ n, PassWordOK k .left (V n) := fun n => passWord_ok hk .left (hVv n)
  have hfm : ∀ h : Curve → ℝ, Measurable h → Measurable (arcTest h) := by
    intro h hh
    unfold arcTest
    exact hh.comp (measurable_snd.comp (measurable_snd.comp measurable_snd))
  set F : ℕ → Stage → ℝ := fun n c =>
    passValue k .left (w.steps.length + 1) (arcTest (g n)) (afterFire (start8 (V n)) c) with hFdef
  have hPV := fun n => PassValueMeas hk .left (w.steps.length + 1) (hfm _ (hg n)) hC
    (fun _ => hgb _ _)
  have hFm : ∀ n, Measurable (F n) := fun n =>
    (hPV n).2.1.comp (CursorMoves k .left (start8 (V n))).1
  have hFb : ∀ n c, |F n c| ≤ C := fun n c => (hPV n).2.2.1 _
  have hLb : |L| ≤ C :=
    (PassValueMeas hk .left (w.steps.length + 1) (hfm _ hf) hC (fun _ => hfb _)).2.2.1 _
  have hready : ∀ n, (V n).ready := by
    intro n
    rw [← N42_1EventRead.ready_eq (hVok n).1]
    have e : V n = ⟨(0, -2 - w.bottom) :: (-a n, 2 * w.bottom) :: farOf w, [(0, avoid k)]⟩ := by
      show passWord k .left (w.changeBottom (a n)) = _
      rw [passWord_changeBottom k hw (ha n).2, sub_eq_add_neg]
      rfl
    have hz : ((-a n, 2 * w.bottom) :: farOf w).map
        (fun m => m.2 * (if |m.1| ≤ (0 : ℝ) then (1 : ℝ) else 0)) =
        ((-a n, 2 * w.bottom) :: farOf w).map (fun _ => (0 : ℝ)) := by
      refine List.map_congr_left fun m hm => ?_
      have hm0 : m.1 ≠ 0 := by
        rcases List.mem_cons.1 hm with rfl | hm
        · exact neg_ne_zero.2 (ha n).1.ne'
        · obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hm
          obtain ⟨j, rfl⟩ := List.mem_iff_get.1 hx
          exact neg_ne_zero.2 (hw.2 j).ne'
      rw [if_neg (not_le.2 (abs_pos.2 hm0)), mul_zero]
    have eL : (V n).cum .left 0 = -2 - w.bottom := by
      rw [cum_left, e]
      show (∑ i : Fin ((0, -2 - w.bottom) :: (-a n, 2 * w.bottom) :: farOf w).length,
        (((0, -2 - w.bottom) :: (-a n, 2 * w.bottom) :: farOf w).get i).2 *
          (if |(((0, -2 - w.bottom) :: (-a n, 2 * w.bottom) :: farOf w).get i).1| ≤ (0 : ℝ)
            then (1 : ℝ) else 0)) = _
      rw [sum_marks ((0, -2 - w.bottom) :: (-a n, 2 * w.bottom) :: farOf w)
        (fun x => if |x| ≤ (0 : ℝ) then (1 : ℝ) else 0), List.map_cons, List.sum_cons, hz]
      simp
    have eR : (V n).cum .right 0 = avoid k := by
      rw [cum_right, e]
      show (∑ i : Fin ([(0, avoid k)] : Marks).length, (([(0, avoid k)] : Marks).get i).2 *
        (if |(([(0, avoid k)] : Marks).get i).1| ≤ (0 : ℝ) then (1 : ℝ) else 0)) = _
      rw [sum_marks [(0, avoid k)] (fun x => if |x| ≤ (0 : ℝ) then (1 : ℝ) else 0)]
      simp
    refine ⟨?_, ?_⟩
    · rw [eL]
      linarith
    · rw [eR]
      unfold avoid
      linarith
  set small : ℝ → Stage → Prop := fun ε x =>
    x.life < ⊤ ∧ ∀ t : ℝ≥0, (t : ℝ≥0∞) ≤ x.life → ‖x.η t‖ < ε with hsmalldef
  set Good : ℝ → ℕ → Stage → Prop := fun ε n c =>
    FireOK k .left (V n) c ∧ 0 < c.life ∧ small ε c ∧
      Source8 k .left (w.changeBottom (a n)) (start8 (V n)) c ∧
      Realized k .left (w.changeBottom (a n)) (afterFire (start8 (V n)) c) with hGooddef
  -- the values are close to the limit on the good stages
  have hclose : ∀ δ : ℝ, 0 < δ → ∃ ε : ℝ, 0 < ε ∧ ∃ N : ℕ, ∀ n, N ≤ n → ∀ c,
      Good ε n c → |F n c - L| ≤ δ := by
    intro δ hδ
    by_contra hcon
    push Not at hcon
    have h1 : ∀ m : ℕ, ∃ n, m ≤ n ∧ ∃ c, Good (1 / (m + 1)) n c ∧ δ < |F n c - L| :=
      fun m => hcon (1 / (m + 1)) (by positivity) m
    choose nn hnn cc hcc hbad using h1
    have hnt : Tendsto nn atTop atTop := tendsto_atTop_mono hnn tendsto_id
    set ε : ℕ → ℝ := fun m => 1 / (m + 1) with hεdef
    have hε : ∀ m, 0 < ε m := fun m => by positivity
    have hε0 : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
    have hgap : ∀ᶠ m in atTop, (∀ i, a (nn m) + 29 * ε m < w.pos i) ∧
        ∀ i j, i < j → w.pos i + 29 * ε m < w.pos j := by
      have h29 : Tendsto (fun m => 29 * ε m) atTop (𝓝 0) := by simpa using hε0.const_mul 29
      have h2 : Tendsto (fun m => a (nn m) + 29 * ε m) atTop (𝓝 0) := by
        simpa using (ha0.comp hnt).add h29
      refine Filter.Eventually.and ?_ ?_
      · rw [eventually_all]
        intro i
        exact h2.eventually_lt_const (hw.2 i)
      · rw [eventually_all]
        intro i
        rw [eventually_all]
        intro j
        by_cases hij : i < j
        · have h3 : Tendsto (fun m => w.pos i + 29 * ε m) atTop (𝓝 (w.pos i)) := by
            simpa using h29.const_add (w.pos i)
          filter_upwards [h3.eventually_lt_const (hw.1 hij)] with m hm _ using hm
        · exact Eventually.of_forall fun _ h => absurd h hij
    obtain ⟨M, hM⟩ := eventually_atTop.1 hgap
    have hsh : Tendsto (fun m => nn (m + M)) atTop atTop := hnt.comp (tendsto_add_atTop_nat M)
    have hlim : Tendsto (fun m => F (nn (m + M)) (cc (m + M))) atTop (𝓝 L) := by
      by_cases hne : w.steps = []
      · exact first_ray hk hw hb hne (a := fun m => a (nn (m + M))) (fun m => ha _)
          (c := fun m => cc (m + M)) (ε := fun m => ε (m + M)) (fun m => hε _)
          (hε0.comp (tendsto_add_atTop_nat M))
          (fun m => (hcc _).1) (fun m => (hcc _).2.1) (fun m => (hcc _).2.2.1.1)
          (fun m => (hcc _).2.2.1.2) (fun m => (hcc _).2.2.2.1) (fun m => (hcc _).2.2.2.2)
          (fun m => g (nn (m + M))) f hf (fun m => hg _) hC hfb (fun m x => hgb _ x)
          (endLimit_sub Hend hsh)
      exact first_seq hk hw hb hne (a := fun m => a (nn (m + M))) (fun m => ha _)
        (ha0.comp hsh) (c := fun m => cc (m + M)) (ε := fun m => ε (m + M)) (fun m => hε _)
        (hε0.comp (tendsto_add_atTop_nat M)) (fun m => hM (m + M) (Nat.le_add_left _ _))
        (fun m => (hcc _).1) (fun m => (hcc _).2.1) (fun m => (hcc _).2.2.1.1)
        (fun m => (hcc _).2.2.1.2) (fun m => (hcc _).2.2.2.1) (fun m => (hcc _).2.2.2.2)
        (fun m => g (nn (m + M))) f hf (fun m => hg _) hC hfb (fun m x => hgb _ x)
        (endLimit_sub Hend hsh)
    have h3 : ∀ᶠ m in atTop, |F (nn (m + M)) (cc (m + M)) - L| < δ := by
      have h := Metric.tendsto_nhds.1 hlim δ hδ
      simpa only [Real.dist_eq] using h
    obtain ⟨m, hm⟩ := h3.exists
    exact absurd (hbad (m + M)) (not_lt.2 hm.le)
  -- integration over the first stage
  have hFV : ∀ n, passValue k .left (w.steps.length + 2) (arcTest (g n)) (start8 (V n)) =
      ∫ c, F n c ∂stageLaw k (V n) := fun n =>
    FireValue (p := start8 (V n)) hk (hVok n) rfl (hready n) (w.steps.length + 1) (hfm _ (hg n)) hC
      (fun _ => hgb _ _)
  rw [Metric.tendsto_atTop]
  intro δ hδ
  obtain ⟨ε, hε, N, hN⟩ := hclose (δ / 2) (half_pos hδ)
  have hsf := smallFirst hk w a hw hb ha ha0 ε hε
  have hsfr : Tendsto (fun n => (stageLaw k (V n) {x | ¬small ε x}).toReal) atTop (𝓝 0) := by
    have h := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hsf
    rw [ENNReal.toReal_zero] at h
    exact h
  have hC1 : 0 < 2 * C + 1 := by linarith
  obtain ⟨N2, hN2⟩ := eventually_atTop.1
    (hsfr.eventually_lt_const (div_pos (half_pos hδ) hC1))
  refine ⟨max N N2, fun n hn => ?_⟩
  have hnN : N ≤ n := le_trans (le_max_left _ _) hn
  have hnN2 : N2 ≤ n := le_trans (le_max_right _ _) hn
  haveI := StageLaw.isProbabilityMeasure_stageLaw hk0 (hVok n).1
  set μ := stageLaw k (V n) with hμ
  set B : Set Stage := toMeasurable μ {x | ¬small ε x} with hBdef
  have hBm : MeasurableSet B := measurableSet_toMeasurable _ _
  have hae : ∀ᵐ c ∂μ, |F n c - L| ≤ δ / 2 + B.indicator (fun _ => 2 * C) c := by
    have hbegin : Realized k .left (w.changeBottom (a n)) (start8 (V n)) :=
      BeginRealized hk .left (hVv n)
    have h1 := FireRealized (p := start8 (V n)) hk (hVok n) hbegin (hready n)
    filter_upwards [h1] with c hc
    by_cases hs : small ε c
    · have hG : Good ε n c :=
        ⟨hc.1, hc.2.1, hs, hc.2.2.1, hc.2.2.2 hs.1.ne⟩
      exact le_add_of_le_of_nonneg (hN n hnN c hG)
        (indicator_nonneg (fun _ _ => by linarith) _)
    · have hcB : c ∈ B := subset_toMeasurable _ _ hs
      rw [indicator_of_mem hcB]
      have := abs_sub (F n c) L
      have := hFb n c
      linarith
  have hint : Integrable (F n) μ :=
    Integrable.of_bound (hFm n).aestronglyMeasurable C
      (Eventually.of_forall fun c => by rw [Real.norm_eq_abs]; exact hFb n c)
  have hsum : Integrable (fun c => δ / 2 + B.indicator (fun _ => 2 * C) c) μ :=
    (integrable_const _).add ((integrable_const _).indicator hBm)
  have hbound : |∫ c, F n c ∂μ - L| ≤ δ / 2 + (μ B).toReal * (2 * C) := by
    have e : ∫ c, F n c ∂μ - L = ∫ c, (F n c - L) ∂μ := by
      rw [integral_sub hint (integrable_const _), integral_const, probReal_univ, one_smul]
    rw [e]
    refine abs_integral_le_integral_abs.trans ?_
    refine (integral_mono_ae (hint.sub (integrable_const _)).abs hsum hae).trans_eq ?_
    rw [integral_add (integrable_const _) ((integrable_const _).indicator hBm), integral_const,
      probReal_univ, one_smul, integral_indicator_const _ hBm, smul_eq_mul]
    rfl
  have hB : (μ B).toReal < δ / 2 / (2 * C + 1) := by
    rw [hBdef, measure_toMeasurable]
    exact hN2 n hnN2
  have hB2 : (μ B).toReal * (2 * C) < δ / 2 := by
    have h0 : 0 ≤ (μ B).toReal := ENNReal.toReal_nonneg
    have h1 := (lt_div_iff₀ hC1).1 hB
    nlinarith
  rw [Real.dist_eq, hFV n]
  linarith

end IGBlueprint.Lib.N8_4
