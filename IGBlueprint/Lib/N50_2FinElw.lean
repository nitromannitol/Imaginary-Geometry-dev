import IGBlueprint.Lib.N49_5FinCtF
import IGBlueprint.Lib.N50_2FinEct

/-!
# Node 50.2, `TailStep`: no return from small sizes, on the clock of the capacity

`Rt κ δ`: at some rational time the lift has size below `κ`, later it has size above `δ`. This is a measurable set of radial paths; for small `κ` the
rooted paths are in it with small probability (`rt_small`). `noret_of`: if the path behind the full fusion is not in `Rt κ δ`, then the lift of the whole
path does not come back from smaller sizes.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N50_2Fin.TailE

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N49_5Fin
open IGBlueprint.Lib.N57_2Fin
open IGBlueprint.Lib.N47_2Fin (Whole)
open IGBlueprint.Lib.N23_1Fin (AllGen)
open IGBlueprint.Lib.N51_1Fin

variable {K κ κ' δ δ' c : ℝ} {r r' : Radial} {T : ℝ≥0}

/-- A return from size `κ` to size `δ`. -/
def Rt (κ δ : ℝ) : Set Radial := {r | ∃ p q : ℚ, qt p ≤ qt q ∧ sz (qt p) r < κ ∧ δ < sz (qt q) r}

theorem meas_Rt (κ δ : ℝ) : MeasurableSet (Rt κ δ) := by
  have e : Rt κ δ = ⋃ p : ℚ, ⋃ q : ℚ, ⋃ _ : qt p ≤ qt q, {r | sz (qt p) r < κ} ∩ {r | δ < sz (qt q) r} := by
    ext r; simp only [Rt, mem_iUnion, mem_inter_iff, mem_ofPred_eq, exists_prop]
  rw [e]
  exact MeasurableSet.iUnion fun p => MeasurableSet.iUnion fun q => MeasurableSet.iUnion fun _ =>
    (measurableSet_lt (meas_sz _) measurable_const).inter (measurableSet_lt measurable_const (meas_sz _))

theorem rt_anti (h : κ' ≤ κ) : Rt κ' δ ⊆ Rt κ δ := fun _ ⟨p, q, a, b, c⟩ => ⟨p, q, a, b.trans_le h, c⟩

/-- Off `Rt` the path does not come back, for all times. -/
theorem rt_use (hA : AllGen r.W) (h : r ∉ Rt κ δ) {s t : ℝ≥0} (hst : s ≤ t) (hs : Real.exp (-(lc r s).im) < κ) : Real.exp (-(lc r t).im) ≤ δ := by
  by_contra hn
  have hc := expc hA
  have h1 : ∀ᶠ x in 𝓝 s, Real.exp (-(lc r x).im) < κ := hc.continuousAt.eventually (gt_mem_nhds hs)
  have h2 : ∀ᶠ x in 𝓝 t, δ < Real.exp (-(lc r x).im) := hc.continuousAt.eventually (lt_mem_nhds (not_le.1 hn))
  obtain ⟨ε₁, e1, b1⟩ := Metric.eventually_nhds_iff.1 h1
  obtain ⟨ε₂, e2, b2⟩ := Metric.eventually_nhds_iff.1 h2
  let e : ℝ≥0 := ⟨min ε₁ ε₂, (lt_min e1 e2).le⟩
  have he : 0 < e := lt_min e1 e2
  obtain ⟨q, q1, q2⟩ := qt_between (lt_add_of_pos_right t he)
  have q2' : (qt q : ℝ) < t + min ε₁ ε₂ := q2
  have q1' : (t : ℝ) < qt q := q1
  obtain ⟨p, p1, p2⟩ := qt_between (show s < min (qt q) (s + e) from lt_min (hst.trans_lt q1) (lt_add_of_pos_right s he))
  have p2' : (qt p : ℝ) < s + min ε₁ ε₂ := p2.trans_le (min_le_right _ _)
  have p1' : (s : ℝ) < qt p := p1
  refine h ⟨p, q, (p2.trans_le (min_le_left _ _)).le, ?_, ?_⟩
  · rw [sz_lc hA]
    exact b1 (by rw [NNReal.dist_eq, abs_of_pos (sub_pos.2 p1')]; linarith [min_le_left ε₁ ε₂])
  · rw [sz_lc hA]
    exact b2 (by rw [NNReal.dist_eq, abs_of_pos (sub_pos.2 q1')]; linarith [min_le_right ε₁ ε₂])

/-- A path which tends to the target is off `Rt κ δ` for some `κ`. -/
theorem rt_ex (h : Whole r) (hA : AllGen r.W) (hδ : 0 < δ) : ∃ m : ℕ, r ∉ Rt (1 / ((m : ℝ) + 1)) δ := by
  obtain ⟨N, hN⟩ := exp_lim h hA hδ
  obtain ⟨t, -, ht⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.2 (bot_le : (0 : ℝ≥0) ≤ N)) (expc hA).continuousOn
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt (Real.exp_pos (-(lc r t).im))
  refine ⟨m, ?_⟩
  rintro ⟨p, q, h1, h2, h3⟩
  rw [sz_lc hA] at h2 h3
  have hq : qt q < N := not_le.1 fun hn => absurd h3 (not_lt.2 (hN _ hn).le)
  have h4 : Real.exp (-(lc r t).im) ≤ Real.exp (-(lc r (qt p)).im) := ht (show qt p ∈ Icc 0 N from ⟨bot_le, h1.trans hq.le⟩)
  linarith

theorem root_fin (hK0 : 0 < K) (s : Side) : IsFiniteMeasure (s.rootLaw K) := by
  have h0 : IsProbabilityMeasure (N49_2Fin.JR K s) := N15_8Fin.isProb_field K _
  have h1 := (N49_2Fin.law_root (s := s) hK0 0).2
  have h2 : (s.rootLaw K).map (rootSigned K 0) univ = 1 := by rw [h1]; exact measure_univ
  rw [Measure.map_apply_of_aemeasurable (N49_2Fin.law_root (s := s) hK0 0).1 MeasurableSet.univ, preimage_univ] at h2
  refine ⟨?_⟩
  rw [h2]; exact ENNReal.one_lt_top

/-- **Returns of the rooted paths have small probability.** -/
theorem rt_small (h35 : Open35_3) (hK : narrow K) (hδ : 0 < δ) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ κ ∈ Ioo (0 : ℝ) 1, ∀ s : Side, s.rootLaw K {h | rI K s h ∈ Rt κ δ} ≤ ε := by
  have hK0 : 0 < K := by linarith [hK.1]
  have one : ∀ s : Side, ∀ᶠ m : ℕ in atTop, s.rootLaw K {h | rI K s h ∈ Rt (1 / ((m : ℝ) + 1)) δ} ≤ ε := fun s => by
    have := root_fin hK0 s
    have hae : ∀ᵐ h ∂s.rootLaw K, Whole (rI K s h) ∧ AllGen (rI K s h).W := by
      have h2 := (good_ae h35 hK s I_mem).mono fun g hg => (⟨hg.1.whole', hg.2⟩ : Whole _ ∧ AllGen _)
      rw [← (N49_2Fin.law_root hK0 0).2] at h2
      exact ae_of_ae_map (N49_2Fin.law_root hK0 0).1 h2
    have hC : ∀ m : ℕ, MeasurableSet {h | rI K s h ∈ Rt (1 / ((m : ℝ) + 1)) δ} := fun m => (meas_rI hK0 s) (meas_Rt _ _)
    have hanti : Antitone fun m : ℕ => {h | rI K s h ∈ Rt (1 / ((m : ℝ) + 1)) δ} := fun a b hab h hh => by
      have h1 : (a:ℝ) ≤ b := by exact_mod_cast hab
      exact rt_anti (one_div_le_one_div_of_le (by positivity) (by linarith)) hh
    have h1 := tendsto_measure_iInter_atTop (μ := s.rootLaw K) (fun m => (hC m).nullMeasurableSet) hanti ⟨0, measure_ne_top _ _⟩
    have h2 : s.rootLaw K (⋂ m : ℕ, {h | rI K s h ∈ Rt (1 / ((m : ℝ) + 1)) δ}) = 0 := by
      refine measure_mono_null (fun h hh => ?_) (ae_iff.1 hae)
      rintro ⟨a, b⟩
      obtain ⟨m, hm⟩ := rt_ex a b hδ
      exact hm (mem_iInter.1 hh m)
    rw [h2] at h1
    exact h1.eventually (ge_mem_nhds hε)
  obtain ⟨m, h1, h2, h3⟩ := ((one .left).and ((one .right).and (eventually_ge_atTop 1))).exists
  have h3' : (1 : ℝ) ≤ m := by exact_mod_cast h3
  refine ⟨1 / ((m : ℝ) + 1), ⟨by positivity, (div_lt_one (by positivity)).2 (by linarith)⟩, fun s => ?_⟩
  cases s; exacts [h1, h2]

/-- The chart of a time makes sizes smaller by a bounded factor, also at the boundary. -/
theorem ph_low (hA : AllGen r.W) (hc : 0 < c) (hb : Metric.ball (0:ℂ) c ⊆ radialDomain r.W T) {z : ℂ} (hz : 0 ≤ z.im) :
    c * Real.exp (-z.im) ≤ Real.exp (-(ph r.W T z).im) := by
  have hin : ∀ y : ℂ, 0 < y.im → c * Real.exp (-y.im) ≤ Real.exp (-(ph r.W T y).im) := fun y hy => by
    rw [ph_size hA hy.le, ← arg_size y (r.W T)]
    exact inv_low hA.cont hc hb (by rw [arg_size]; exact Real.exp_lt_one_iff.2 (by linarith))
  have hcl : z ∈ closure H := by
    rw [show H = {w : ℂ | 0 < w.im} from rfl, Complex.closure_setOfPred_lt_im]; exact hz
  have h1 : ContinuousWithinAt (fun y => Real.exp (-(ph r.W T y).im)) H z :=
    (Real.continuous_exp.continuousAt.comp_continuousWithinAt (Complex.continuous_im.continuousAt.comp_continuousWithinAt
      ((ph_cont hA) z hz)).neg).mono fun y (hy : 0 < y.im) => (show 0 ≤ y.im from hy.le)
  have h2 : ContinuousWithinAt (fun y : ℂ => c * Real.exp (-y.im)) H z := by fun_prop
  have : (𝓝[H] z).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hcl
  exact le_of_tendsto_of_tendsto h2 h1 (eventually_mem_nhdsWithin.mono fun y hy => hin y hy)

/-- **No return for the whole path.** -/
theorem noret_of (hw : Whole r) (hA : AllGen r.W) (hA' : AllGen r'.W) (hL : Later r r' T) (hc : 0 < c)
    (hb : Metric.ball (0:ℂ) c ⊆ radialDomain r.W T) (hr : r' ∉ Rt κ' δ') (hκ' : κ' ≤ 1) (hδ0 : 0 < δ') (hδ : δ' < δ) (hδ1 : δ' < 1) (hκ : κ < c * κ') :
    NoRet κ δ (liftC r) := by
  obtain ⟨k₀, k⟩ := exists_kap hw hA
  have hsw : ∀ z, siz (wp z) = Real.exp (-z.im) := fun z => by rw [wp_up, siz_up]; simp
  have hend : siz ((liftC r).run 1) < δ := by rw [lift_end hA hw, siz_zero]; linarith
  intro a ha b hb' hs
  rcases hb'.2.eq_or_lt with rfl | hb1
  · exact hend
  obtain ⟨s, rfl⟩ := k.surj a ⟨ha.1, hb'.1.trans_lt hb1⟩
  obtain ⟨t, rfl⟩ := k.surj b ⟨ha.1.trans hb'.1, hb1⟩
  have hst : s ≤ t := k.mono.le_iff_le.1 hb'.1
  rw [k.run, hsw] at hs ⊢
  have hcc : κ < c := hκ.trans_le (mul_le_of_le_one_right hc.le hκ')
  have hTs : T ≤ s := by
    by_contra hn
    rw [exp_lc hA] at hs
    have h1 : r.tip s ∈ radialDomain r.W T := hb (mem_ball_zero_iff.2 (hs.trans_lt hcc))
    exact N23_1Fin.traceSet_disjoint (hA.gen0 T) (Or.inr ⟨s, ⟨bot_le, (not_le.1 hn).le⟩, rfl⟩) h1
  obtain ⟨s', rfl⟩ := exists_add_of_le hTs
  obtain ⟨t', rfl⟩ := exists_add_of_le (hTs.trans hst)
  have hst' : s' ≤ t' := le_of_add_le_add_left hst
  rw [N57_2Fin.later hA hA' hL] at hs ⊢
  have h1 := (ph_low hA hc hb (lc_im hA' s')).trans hs
  have h2 : Real.exp (-(lc r' s').im) < κ' := lt_of_mul_lt_mul_left (h1.trans_lt hκ) hc.le
  have h3 := rt_use hA' hr hst' h2
  have h4 : 0 ≤ (lc r' t').im := lc_im hA' t'
  refine lt_of_le_of_lt ?_ hδ
  rw [ph_size hA h4]
  refine le_trans ?_ h3
  rw [← arg_size (lc r' t') (r.W T)]
  exact inv_le hA.cont (by rw [arg_size]; exact h3.trans_lt hδ1)

/-- **No return for the late labels.** -/
theorem noret_ae (h35 : Open35_3) (hK : narrow K) {w : Word} (hw : w.branching K) {u : ℂ} (hu : u ∈ H) {v : ℕ → ℂ} (hv : ∀ n, v n ∈ H)
    (hl : Tendsto v atTop (𝓝 u)) {κ δ : ℕ → ℝ} (hκ : ∀ n, κ n ∈ Ioo (0 : ℝ) 1) (hδ : ∀ n, δ n ∈ Ioo (0 : ℝ) 1)
    (hs : ∀ n, ∀ s : Side, s.rootLaw K {h | rI K s h ∈ Rt (κ n) (δ n)} ≤ (1 / 2) ^ n) :
    ∀ᵐ g ∂w.field K, ∀ᶠ n : ℕ in atTop, NoRet (κ n / ((n : ℝ) + 1)) (2 * δ n) (N56_9Fin.fullLift K w (v n) g) := by
  have hK0 : 0 < K := by linarith [hK.1]
  have hP : IsProbabilityMeasure (w.field K) := N7_1F.isProb_word K w
  let F : Side → ℕ → Set HField := fun s n => {g | Fusion.side (fusedAt K w g (v n)) = s ∧
    Fusion.unsigned (fusedAt K w g (v n)) ∈ {h | rI K s h ∈ Rt (κ n) (δ n)}}
  let E : ℕ → Set HField := fun n => F .left n ∪ F .right n
  have hE : ∀ n, w.field K (E n) ≤ 2 * (1 / 2) ^ n := fun n => by
    have h1 : ∀ s : Side, w.field K (F s n) ≤ (1 / 2) ^ n := fun s => by
      have h2 := law_side h35 hK hw (hv n) s (B := {h | rI K s h ∈ Rt (κ n) (δ n)}) ((meas_rI hK0 s) (meas_Rt _ _))
      exact h2.trans_le ((mul_le_of_le_one_left' prob_le_one).trans (hs n s))
    rw [two_mul]
    exact (measure_union_le _ _).trans (add_le_add (h1 _) (h1 _))
  have hsum : ∑' n, w.field K (E n) ≠ ∞ := by
    refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum hE)
    rw [ENNReal.tsum_mul_left, one_div, ENNReal.tsum_geometric]
    refine ENNReal.mul_ne_top (by norm_num) ?_
    rw [ENNReal.one_sub_inv_two, inv_inv]; norm_num
  have h3 : ∀ᵐ g ∂w.field K, ∀ n, pt (v n) ∈ Fusion.cell (fusedAt K w g u) → Fusion.sameAccess (fusedAt K w g u) (fusedAt K w g (v n)) :=
    ae_all_iff.2 fun n => N51_1Fin.sameStep h35 K w hK hw u hu (v n) (hv n)
  filter_upwards [ae_eventually_notMem hsum, h3, aft_ae h35 hK hw hu, ae_all_iff.2 fun n => aft_ae h35 hK hw (hv n)] with g a1 a3 a4 a5
  have hO : IsOpen (Fusion.cell (fusedAt K w g u)) := Tre.atPoint_open (B := Fusion.past (fusedAt K w g u)) (q := u)
  have hsame : ∀ᶠ n in atTop, Fusion.sameAccess (fusedAt K w g u) (fusedAt K w g (v n)) :=
    (hl.eventually ((hO.preimage OnePoint.continuous_coe).mem_nhds a4.mem)).mono fun n hn => a3 n hn
  obtain ⟨c, hc, hball⟩ := ball_in hO a4.mem
  have hn : ∀ᶠ n : ℕ in atTop, 1 / ((n : ℝ) + 1) < c := tendsto_one_div_add_atTop_nhds_zero_nat.eventually (gt_mem_nhds hc)
  filter_upwards [a1, hsame, hl.eventually hball, hn] with n b1 b2 b3 b4
  have h := a5 n
  have hb := b3 (hv n) _ _ (fun _ hx => RadSew.radialDomain_subset_D hx) (b2.1.trans h.cell)
  have e : N56_9Fin.fullLift K w (v n) g = liftC (N33_1Rep.radialTarget K w (v n) g) := trace_eq h.whole h.gen _ h.start
  rw [e]
  refine noret_of h.whole h.gen h.gen' h.later hc hb (κ' := κ n) (δ' := δ n) (fun hm => b1 (by
      rcases hs' : Fusion.side (fusedAt K w g (v n)) with _ | _
      · exact Or.inl ⟨hs', by unfold rst' at hm; rwa [hs'] at hm⟩
      · exact Or.inr ⟨hs', by unfold rst' at hm; rwa [hs'] at hm⟩)) (hκ n).2.le (hδ n).1
    (by linarith [(hδ n).1]) (hδ n).2 ?_
  rw [div_eq_mul_one_div, mul_comm]
  exact mul_lt_mul_of_pos_right b4 (hκ n).1

end IGBlueprint.Lib.N50_2Fin.TailE
