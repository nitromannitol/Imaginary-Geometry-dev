import IGBlueprint.Lib.N64_2FinMsA
import IGBlueprint.Lib.N40_2RepPath

/-!
# Node 64.2, the step `MeasStep`: the regular radial paths contain a Borel set of full measure

`RunEv a`: a Borel set of radial paths, `run_of_mem`: which are regular (`Run a`), `runEv_ae`: of full measure for the law of the word `a` of a
target. The word enters only by the number of its marks (`Run.shape`, `full_shape`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N64_2Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N49_3Fin (Run Marks2)
open IGBlueprint.Lib.N21_1Pair (radialValidityEvent measurable_radialValidityEvent measurable_noCollisionTime_at measurable_cotInt_at)
open IGBlueprint.Lib.N21_2Fin (radC radC_of_mem measurable_radC_W measurable_radC_V measurable_radW measurable_radV measurable_radlife)
open IGBlueprint.Lib.N35_2Fin (fz obs_fz fz_eq_zero reachEv mem_reachEv measurableSet_reachEv')

/-- The mark `i` seen from the driver. -/
def mg (i : ℕ) (r : Radial) : Angle := fun s => r.V i s - r.W s

theorem meas_mg (i : ℕ) : Measurable fun x : Radial × ℝ≥0 => mg i (radC x.1) x.2 :=
  ((measurable_radC_V i).comp measurable_swap).sub (measurable_radC_W.comp measurable_swap)

/-- The mark `i` moves by the flow, at the rational times. -/
def MkE (i : ℕ) : Set Radial := (⋂ n : ℕ, {r | noCollisionTime (mg i (radC r)) n}) ∩
  ⋂ s : ℚ, {r | r.V i (s : ℝ).toNNReal = r.V i 0 + cotInt (mg i (radC r)) (s : ℝ).toNNReal}

theorem meas_MkE (i : ℕ) : MeasurableSet (MkE i) := by
  refine (MeasurableSet.iInter fun n => ?_).inter (MeasurableSet.iInter fun s => ?_)
  · exact measurableSet_setOfPred.2 (measurable_noCollisionTime_at (g := fun r => mg i (radC r)) (meas_mg i) measurable_const)
  · exact measurableSet_eq_fun (measurable_radV i _)
      ((measurable_radV i _).add (measurable_cotInt_at (g := fun r => mg i (radC r)) (meas_mg i) measurable_const))

theorem mkE_iff {i : ℕ} {r : Radial} (hc : r ∈ N21_3.Cset) :
    r ∈ MkE i ↔ (∀ t, noCollisionTime (mg i r) t) ∧ ∀ t, r.V i t = r.V i 0 + cotInt (mg i r) t := by
  have hX : Continuous (mg i r) := (hc.2 i).sub hc.1
  constructor
  · rintro ⟨h1, h2⟩
    simp only [mem_iInter, mem_ofPred_eq, radC_of_mem hc] at h1 h2
    have hn : ∀ t, noCollisionTime (mg i r) t := fun t => by
      obtain ⟨n, hn⟩ := exists_nat_ge t
      exact N40_2Rep.noCollision_mono hn (h1 n)
    exact ⟨hn, fun t => N40_2Rep.dense_rat.induction_on (p := fun t => r.V i t = r.V i 0 + cotInt (mg i r) t) t
      (isClosed_eq (hc.2 i) (continuous_const.add (OneRad.continuous_cotInt hX hn))) h2⟩
  · rintro ⟨h1, h2⟩
    refine ⟨mem_iInter.2 fun n => ?_, mem_iInter.2 fun s => ?_⟩
    · show noCollisionTime (mg i (radC r)) n; rw [radC_of_mem hc]; exact h1 n
    · show _ = _ + cotInt (mg i (radC r)) _; rw [radC_of_mem hc]; exact h2 _

/-- Two continuous readings are compared at the rational times. -/
theorem le_iff_rat {f g : Angle} (hf : Continuous f) (hg : Continuous g) : (∀ t, f t ≤ g t) ↔ ∀ s : ℚ, f (s : ℝ).toNNReal ≤ g (s : ℝ).toNNReal :=
  ⟨fun h _ => h _, fun h t => N40_2Rep.dense_rat.induction_on (p := fun t => f t ≤ g t) t (isClosed_le hf hg) h⟩

/-- The inequalities of the marks, at the rational times. -/
def OrE (a : CircleWord) (i j : a.Idx) : Set Radial := ⋂ s : ℚ, ({r | r.V i.val (s : ℝ).toNNReal ≤ r.V j.val (s : ℝ).toNNReal} ∩
  {r | r.W (s : ℝ).toNNReal ≤ r.V i.val (s : ℝ).toNNReal} ∩ {r | r.V j.val (s : ℝ).toNNReal ≤ r.W (s : ℝ).toNNReal + 2 * π}) ∩
  ⋂ k : a.Idx, ({r | r.gap a i (s : ℝ).toNNReal ≤ r.gap a k (s : ℝ).toNNReal} ∩ {r | r.gap a k (s : ℝ).toNNReal ≤ r.gap a j (s : ℝ).toNNReal})

theorem meas_gap (a : CircleWord) (k : a.Idx) (t : ℝ≥0) : Measurable fun r : Radial => r.gap a k t :=
  ((measurable_radV k.val t).add_const _).sub (measurable_radW t)

theorem meas_OrE (a : CircleWord) (i j : a.Idx) : MeasurableSet (OrE a i j) :=
  MeasurableSet.iInter fun _ => (((measurableSet_le (measurable_radV _ _) (measurable_radV _ _)).inter
    (measurableSet_le (measurable_radW _) (measurable_radV _ _))).inter (measurableSet_le (measurable_radV _ _) ((measurable_radW _).add_const _))).inter
    (MeasurableSet.iInter fun k => (measurableSet_le (meas_gap a i _) (meas_gap a k _)).inter (measurableSet_le (meas_gap a k _) (meas_gap a j _)))

/-- The two extreme marks. -/
def TwE (a : CircleWord) (i j : a.Idx) : Set Radial :=
  {_r | a.offset i = 0 ∧ a.offset j = 0} ∩ ({r | r.V i.val 0 = r.W 0} ∩ {r | r.V j.val 0 = r.W 0 + 2 * π}) ∩ (MkE i.val ∩ MkE j.val) ∩ OrE a i j

theorem meas_TwE (a : CircleWord) (i j : a.Idx) : MeasurableSet (TwE a i j) :=
  (((MeasurableSet.const _).inter ((measurableSet_eq_fun (measurable_radV _ _) (measurable_radW _)).inter
    (measurableSet_eq_fun (measurable_radV _ _) ((measurable_radW _).add_const _)))).inter ((meas_MkE _).inter (meas_MkE _))).inter (meas_OrE a i j)

/-- **The Borel set of regular paths.** -/
def RunEv (a : CircleWord) : Set Radial := (N21_3.Cset ∩ {r | r.life = ⊤} ∩ {r | radialValidityEvent a.data.length r} ∩ {r | N50_2Fin.rlim r}) ∩
  ((⋃ i : a.Idx, ⋃ j : a.Idx, TwE a i j) ∩ reachEv (fz a) 0)

theorem meas_RunEv (a : CircleWord) : MeasurableSet (RunEv a) :=
  (((N21_3.measurableSet_Cset.inter (measurable_radlife (measurableSet_singleton ⊤))).inter
    (measurableSet_setOfPred.2 (measurable_radialValidityEvent _))).inter (measurableSet_setOfPred.2 N50_2Fin.meas_rlim)).inter
      ((MeasurableSet.iUnion fun i => MeasurableSet.iUnion fun j => meas_TwE a i j).inter (measurableSet_reachEv' (obs_fz a) 0))

variable {a a' : CircleWord} {r : Radial} {K : ℝ}

theorem gap_cont (hc : r ∈ N21_3.Cset) (k : a.Idx) : Continuous (r.gap a k) := ((hc.2 k.val).add continuous_const).sub hc.1

theorem fz_cont (hc : r ∈ N21_3.Cset) : Continuous (fz a r) := continuous_finsetSum _ fun k _ => (gap_cont hc k).abs

theorem mem_OrE (hc : r ∈ N21_3.Cset) {i j : a.Idx} : r ∈ OrE a i j ↔ ((∀ t, r.V i.val t ≤ r.V j.val t) ∧ (∀ t, r.W t ≤ r.V i.val t) ∧
    ∀ t, r.V j.val t ≤ r.W t + 2 * π) ∧ ∀ t k, r.gap a i t ≤ r.gap a k t ∧ r.gap a k t ≤ r.gap a j t := by
  constructor
  · intro h
    have h' := mem_iInter.1 h
    refine ⟨⟨(le_iff_rat (hc.2 _) (hc.2 _)).2 fun s => (h' s).1.1.1, (le_iff_rat hc.1 (hc.2 _)).2 fun s => (h' s).1.1.2,
      (le_iff_rat (g := fun t => r.W t + 2 * π) (hc.2 _) (hc.1.add continuous_const)).2 fun s => (h' s).1.2⟩, fun t k => ⟨?_, ?_⟩⟩
    · exact (le_iff_rat (gap_cont hc i) (gap_cont hc k)).2 (fun s => (mem_iInter.1 (h' s).2 k).1) t
    · exact (le_iff_rat (gap_cont hc k) (gap_cont hc j)).2 (fun s => (mem_iInter.1 (h' s).2 k).2) t
  · rintro ⟨⟨h1, h2, h3⟩, h4⟩
    exact mem_iInter.2 fun s => ⟨⟨⟨h1 _, h2 _⟩, h3 _⟩, mem_iInter.2 fun k => h4 _ k⟩

/-- The tip goes to the target, from the rational times. -/
theorem lim_of (hA : N23_1Fin.AllGen r.W) (h4 : N50_2Fin.rlim r) : Tendsto r.tip atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
  obtain ⟨N, hN⟩ := h4 n
  refine ⟨N + 1, fun t ht => ?_⟩
  rw [dist_zero_right]
  refine lt_of_le_of_lt ?_ hn
  have hc : ContinuousAt (fun s : ℝ => ‖r.tip s.toNNReal‖) t := ((N50_2Fin.cont_tip hA).comp continuous_real_toNNReal).norm.continuousAt
  by_contra hlt
  push Not at hlt
  have h6 : ∀ᶠ s : ℝ in 𝓝 (t : ℝ), 1 / ((n : ℝ) + 1) < ‖r.tip s.toNNReal‖ :=
    hc.eventually (lt_mem_nhds (by show _ < ‖r.tip (t : ℝ).toNNReal‖; rw [Real.toNNReal_coe]; exact hlt))
  have h7 : ∀ᶠ s : ℝ in 𝓝 (t : ℝ), (N : ℝ) < s := lt_mem_nhds (by
    have : ((N + 1 : ℝ≥0) : ℝ) ≤ t := NNReal.coe_le_coe.2 ht
    push_cast at this; linarith)
  obtain ⟨_, ⟨q, rfl⟩, s1, s2⟩ := (Rat.denseRange_cast (𝕜 := ℝ)).inter_nhds_nonempty (h6.and h7)
  have h8 := hN q s2.le
  rw [N50_2Fin.tip_rat hA] at h8
  exact absurd h8 (not_le.2 s1)

theorem rlim_of (hA : N23_1Fin.AllGen r.W) (h : Tendsto r.tip atTop (𝓝 0)) : N50_2Fin.rlim r := fun n => by
  obtain ⟨T, hT⟩ := (Metric.tendsto_atTop.1 h) (1 / ((n : ℝ) + 1)) (by positivity)
  obtain ⟨N, hN⟩ := exists_nat_ge (T : ℝ)
  refine ⟨N, fun t ht => ?_⟩
  have h4 := hT (t : ℝ).toNNReal (NNReal.coe_le_coe.1 (by rw [Real.coe_toNNReal _ ((Nat.cast_nonneg N).trans ht)]; exact hN.trans ht))
  rw [dist_zero_right] at h4
  rw [N50_2Fin.tip_rat hA]; exact h4.le

/-- **The paths of the set are regular.** -/
theorem run_of_mem (h : r ∈ RunEv a) : Run a r := by
  obtain ⟨⟨⟨⟨hc, hl⟩, hv⟩, hr⟩, hT, hF⟩ := h
  have hA := N40_2Cor.allGen_of_event hl hc hv
  have hval := N21_1Pair.radialValidityEvent_valid hc hv
  obtain ⟨i, hT⟩ := mem_iUnion.1 hT
  obtain ⟨j, ⟨⟨⟨o1, o2⟩, s1, s2⟩, m1, m2⟩, m3⟩ := mem_iUnion.1 hT
  obtain ⟨n1, e1⟩ := (mkE_iff hc).1 m1
  obtain ⟨n2, e2⟩ := (mkE_iff hc).1 m2
  obtain ⟨⟨c1, c2, c3⟩, c4⟩ := (mem_OrE hc).1 m3
  refine ⟨⟨hl, hval, lim_of hA hr, hc.1⟩, hA, ⟨i, j, o1, o2, ⟨hc.2 _, hc.2 _, s1, s2, c1, c2, c3, n1, n2, e1, e2⟩, c4⟩, gap_cont hc, ?_⟩
  obtain ⟨t, ht⟩ := (mem_reachEv (fz_cont hc)).1 hF
  exact ⟨t, fz_eq_zero.1 ht⟩

/-- A regular path with the certificate is in the set. -/
theorem mem_of_run (h : Run a r) (hc : r ∈ N21_3.Cset) (hv : radialValidityEvent a.data.length r) : r ∈ RunEv a := by
  obtain ⟨i, j, o1, o2, hm, c4⟩ := h.marks
  refine ⟨⟨⟨⟨hc, h.whole.life⟩, hv⟩, rlim_of h.gen h.whole.lim⟩, mem_iUnion.2 ⟨i, mem_iUnion.2 ⟨j, ⟨⟨⟨o1, o2⟩, hm.startP, hm.startQ⟩,
    (mkE_iff hc).2 ⟨hm.ncP, hm.eqP⟩, (mkE_iff hc).2 ⟨hm.ncQ, hm.eqQ⟩⟩, (mem_OrE hc).2 ⟨⟨hm.le, hm.low, hm.high⟩, c4⟩⟩⟩, ?_⟩
  obtain ⟨t, ht⟩ := h.fused
  exact (mem_reachEv (fz_cont hc)).2 ⟨t, fz_eq_zero.2 ht⟩

end IGBlueprint.Lib.N64_2Fin
