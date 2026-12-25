import MoT.S04L3B

/-!
# L3, part C: the integral over all levels

Write `L_a` for the last visit to `a`. For a function `Ψ` of a time and the path up to it, and a function `F` of a path,
`∫ da E ∫ dt 1{t < L_a ≤ t + h} Ψ(t, X up to t) F(X after L_a, less a) = c_h(F) ∫ dt E Ψ(t, X up to t)`:
put `a = X_t + b`; then the last visit is that of the increments after `t` to `b`, and these are independent of the past.
Divide by `h` and let `h → 0`: the integral over `a` of `E Ψ(L_a, X up to L_a) F(X after L_a, less a)` splits in the same way.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace MoT.S04L3

open MoT.Lev MoT.S04L1

theorem measurableSet_good : MeasurableSet {x : HalfPath | Good x} := by
  have e : {x : HalfPath | Good x} = {x | x 0 = 0} ∩ ⋂ n : ℕ, ⋃ k : ℕ, {x | ∀ t : ℝ≥0, (n : ℝ) ≤ x (k + t)} := by
    ext x
    simp only [mem_inter_iff, mem_iInter, mem_iUnion]
    constructor
    · intro h
      refine ⟨h.zero, fun n => ?_⟩
      obtain ⟨T, hT⟩ := (h.top.eventually_ge_atTop (n : ℝ)).exists_forall_of_atTop
      obtain ⟨k, hk⟩ := exists_nat_ge T
      exact ⟨k, fun t => hT _ (hk.trans le_self_add)⟩
    · rintro ⟨h0, h⟩
      refine ⟨h0, tendsto_atTop.2 fun c => ?_⟩
      obtain ⟨n, hn⟩ := exists_nat_ge c
      obtain ⟨k, hk⟩ := h n
      filter_upwards [eventually_ge_atTop (k : ℝ≥0)] with t ht
      have := hk (t - k)
      rw [add_tsub_cancel_of_le ht] at this
      exact hn.trans this
  rw [e]
  refine (measurableSet_eq_fun (measurable_eval 0) measurable_const).inter
    (MeasurableSet.iInter fun n => MeasurableSet.iUnion fun k => IsClosed.measurableSet ?_)
  have e2 : {x : HalfPath | ∀ t : ℝ≥0, (n : ℝ) ≤ x (k + t)} = ⋂ t : ℝ≥0, {x | (n : ℝ) ≤ x (k + t)} := by ext x; simp
  rw [e2]
  exact isClosed_iInter fun t => isClosed_le continuous_const (by fun_prop)

theorem ae_good' (v : ℝ) {d : ℝ} (hd : 0 < d) : ∀ᵐ x ∂driftLaw v d 0, Good x := by
  rw [driftLaw_eq]
  exact (ae_map_iff (measurable_lin_right v d 0).aemeasurable measurableSet_good).2 (ae_good v hd)

instance : SFinite leb := by unfold leb; infer_instance

/-- The integral of `Ψ(t, x up to t)` over the times `t < L_a ≤ t + h`. -/
def wInt (Ψ : ℝ≥0 × HalfPath → ℝ≥0∞) (h : ℝ≥0) (p : HalfPath × ℝ) : ℝ≥0∞ :=
  ∫⁻ t in win h (lastVisit p.1 p.2), Ψ (t, stopPath t p.1) ∂leb

/-- The same integrand with the condition as an indicator. -/
def wFun (Ψ : ℝ≥0 × HalfPath → ℝ≥0∞) (h : ℝ≥0) (q : (HalfPath × ℝ) × ℝ≥0) : ℝ≥0∞ :=
  if q.2 < lastVisit q.1.1 q.1.2 ∧ lastVisit q.1.1 q.1.2 ≤ q.2 + h then Ψ (q.2, stopPath q.2 q.1.1) else 0

theorem measurable_lv : Measurable fun p : HalfPath × ℝ => lastVisit p.1 p.2 := measurable_lastVisit.comp measurable_swap

theorem measurable_pst : Measurable fun p : HalfPath × ℝ => post p.2 p.1 := measurable_post.comp measurable_swap

theorem measurable_wFun {Ψ : ℝ≥0 × HalfPath → ℝ≥0∞} (hΨ : Measurable Ψ) (h : ℝ≥0) : Measurable (wFun Ψ h) := by
  have h1 : Measurable fun q : (HalfPath × ℝ) × ℝ≥0 => lastVisit q.1.1 q.1.2 := measurable_lv.comp measurable_fst
  have h2 : MeasurableSet {q : (HalfPath × ℝ) × ℝ≥0 | lastVisit q.1.1 q.1.2 ≤ q.2 + h} :=
    _root_.measurableSet_le h1 (measurable_snd.add_const h)
  refine Measurable.ite ((measurableSet_lt measurable_snd h1).inter h2) ?_ measurable_const
  exact hΨ.comp (measurable_snd.prodMk (continuous_stopPath.measurable.comp (measurable_snd.prodMk measurable_fst.fst)))

theorem wInt_eq (Ψ : ℝ≥0 × HalfPath → ℝ≥0∞) (h : ℝ≥0) (p : HalfPath × ℝ) : wInt Ψ h p = ∫⁻ t, wFun Ψ h (p, t) ∂leb := by
  rw [wInt, ← lintegral_indicator (measurableSet_win _ _)]
  refine lintegral_congr fun t => ?_
  by_cases ht : t ∈ win h (lastVisit p.1 p.2)
  · rw [indicator_of_mem ht]; exact (ite_eq_left ht).symm
  · rw [indicator_of_notMem ht]; exact (ite_eq_right ht).symm

theorem measurable_wInt {Ψ : ℝ≥0 × HalfPath → ℝ≥0∞} (hΨ : Measurable Ψ) (h : ℝ≥0) : Measurable (wInt Ψ h) := by
  rw [show wInt Ψ h = _ from funext (wInt_eq Ψ h)]
  exact (measurable_wFun hΨ h).lintegral_prod_right'

/-- The weight of the levels last visited in `(0,h]`. -/
def lev (F : HalfPath → ℝ≥0∞) (h : ℝ≥0) (y : HalfPath) : ℝ≥0∞ :=
  ∫⁻ b, if 0 < lastVisit y b ∧ lastVisit y b ≤ h then F (post b y) else 0

theorem measurable_levFun {F : HalfPath → ℝ≥0∞} (hF : Measurable F) (h : ℝ≥0) :
    Measurable fun p : HalfPath × ℝ => if 0 < lastVisit p.1 p.2 ∧ lastVisit p.1 p.2 ≤ h then F (post p.2 p.1) else 0 := by
  have h2 : MeasurableSet {p : HalfPath × ℝ | lastVisit p.1 p.2 ≤ h} := _root_.measurableSet_le measurable_lv measurable_const
  exact Measurable.ite ((measurableSet_lt measurable_const measurable_lv).inter h2) (hF.comp measurable_pst) measurable_const

theorem measurable_lev {F : HalfPath → ℝ≥0∞} (hF : Measurable F) (h : ℝ≥0) : Measurable (lev F h) :=
  (measurable_levFun hF h).lintegral_prod_right'

/-- The integral over the time and the past. -/
def past (v d : ℝ) (Ψ : ℝ≥0 × HalfPath → ℝ≥0∞) : ℝ≥0∞ := ∫⁻ t, ∫⁻ x, Ψ (t, stopPath t x) ∂driftLaw v d 0 ∂leb

theorem level_identity (v : ℝ) {d : ℝ} (hd : 0 < d) {Ψ : ℝ≥0 × HalfPath → ℝ≥0∞} (hΨ : Measurable Ψ) {F : HalfPath → ℝ≥0∞}
    (hF : Measurable F) (h : ℝ≥0) :
    ∫⁻ p, wInt Ψ h p * F (post p.2 p.1) ∂(driftLaw v d 0).prod volume =
      past v d Ψ * ∫⁻ x, lev F h x ∂driftLaw v d 0 := by
  have hK : Measurable fun q : (HalfPath × ℝ) × ℝ≥0 => wFun Ψ h q * F (post q.1.2 q.1.1) :=
    (measurable_wFun hΨ h).mul (hF.comp (measurable_pst.comp measurable_fst))
  have hin : ∀ᵐ x ∂driftLaw v d 0, ∀ t : ℝ≥0, ∫⁻ a, wFun Ψ h ((x, a), t) * F (post a x) =
      Ψ (t, stopPath t x) * lev F h (incr t x) := by
    filter_upwards [ae_good' v hd] with x hx t
    have hm : Measurable fun b => if 0 < lastVisit (incr t x) b ∧ lastVisit (incr t x) b ≤ h then F (post b (incr t x)) else 0 :=
      (measurable_levFun hF h).comp measurable_prodMk_left
    rw [← lintegral_add_left_eq_self _ (x t), lev, ← lintegral_const_mul _ hm]
    refine lintegral_congr fun b => ?_
    simp only [wFun, lastVisit_incr hx, tsub_pos_iff_lt, tsub_le_iff_right, add_comm h t]
    split_ifs with hc
    · rw [post_incr hx hc.1.le]
    · simp
  have hst : Measurable fun q : ℝ≥0 × HalfPath => Ψ (q.1, stopPath q.1 q.2) :=
    hΨ.comp (measurable_fst.prodMk continuous_stopPath.measurable)
  calc ∫⁻ p, wInt Ψ h p * F (post p.2 p.1) ∂(driftLaw v d 0).prod volume
      = ∫⁻ p, ∫⁻ t, wFun Ψ h (p, t) * F (post p.2 p.1) ∂leb ∂(driftLaw v d 0).prod volume := by
        refine lintegral_congr fun p => ?_
        have hp : Measurable fun t => wFun Ψ h (p, t) := (measurable_wFun hΨ h).comp measurable_prodMk_left
        rw [wInt_eq, lintegral_mul_const _ hp]
    _ = ∫⁻ t, ∫⁻ p, wFun Ψ h (p, t) * F (post p.2 p.1) ∂(driftLaw v d 0).prod volume ∂leb :=
        lintegral_lintegral_swap hK.aemeasurable
    _ = ∫⁻ t, (∫⁻ x, Ψ (t, stopPath t x) ∂driftLaw v d 0) * ∫⁻ x, lev F h x ∂driftLaw v d 0 ∂leb := by
        refine lintegral_congr fun t => ?_
        have hKt : Measurable fun p : HalfPath × ℝ => wFun Ψ h (p, t) * F (post p.2 p.1) := hK.comp measurable_prodMk_right
        rw [lintegral_prod _ hKt.aemeasurable,
          ← lintegral_stop_incr' v d t (A := fun p => Ψ (t, p)) (hΨ.comp measurable_prodMk_left) (measurable_lev hF h)]
        refine lintegral_congr_ae ?_
        filter_upwards [hin] with x hx using hx t
    _ = _ := lintegral_mul_const _ hst.lintegral_prod_right'

/-! ## The limit `h → 0` -/

/-- The conditions on `Ψ`: continuous, bounded, and zero from the time `T` on. -/
structure Nice (Ψ : ℝ≥0 × HalfPath → ℝ≥0∞) : Prop where
  cont : Continuous Ψ
  bdd : ∃ C : ℝ≥0, ∀ q, Ψ q ≤ C
  supp : ∃ T : ℝ≥0, ∀ q, T ≤ q.1 → Ψ q = 0

/-- The integral over the levels `a` of `Ψ` at the last visit to `a` times `F` of the path afterwards. -/
def atLast (v d : ℝ) (Ψ : ℝ≥0 × HalfPath → ℝ≥0∞) (F : HalfPath → ℝ≥0∞) : ℝ≥0∞ :=
  ∫⁻ p, (if 0 < lastVisit p.1 p.2 then Ψ (lastVisit p.1 p.2, stopPath (lastVisit p.1 p.2) p.1) else 0) * F (post p.2 p.1)
    ∂(driftLaw v d 0).prod volume

theorem lintegral_leb {f : ℝ → ℝ≥0∞} (hf : Measurable f) : ∫⁻ t, f (t : ℝ≥0) ∂leb = ∫⁻ r in Ioi (0 : ℝ), f r := by
  have : Measurable fun t : ℝ≥0 => f t := hf.comp measurable_coe_nnreal_real
  rw [leb, lintegral_map this measurable_real_toNNReal, setLIntegral_congr Ioi_ae_eq_Ici.symm]
  exact setLIntegral_congr_fun measurableSet_Ioi fun r hr => by simp only [Real.coe_toNNReal r (mem_Ioi.1 hr).le]

theorem Nice.past_ne_top {Ψ : ℝ≥0 × HalfPath → ℝ≥0∞} (hΨ : Nice Ψ) (v d : ℝ) : past v d Ψ ≠ ∞ := by
  obtain ⟨C, hC⟩ := hΨ.bdd
  obtain ⟨T, hT⟩ := hΨ.supp
  refine ((lintegral_mono (g := (Ico 0 T).indicator fun _ => (C : ℝ≥0∞)) fun t => ?_).trans_lt ?_).ne
  · by_cases ht : t < T
    · rw [indicator_of_mem (show t ∈ Ico 0 T from ⟨zero_le, ht⟩)]
      refine (lintegral_mono fun x => hC _).trans ?_
      simp
    · have : ∀ x, Ψ (t, stopPath t x) = 0 := fun x => hT _ (not_lt.1 ht)
      simp [this]
  · rw [lintegral_indicator measurableSet_Ico, setLIntegral_const, leb_Ico]
    finiteness

theorem tendsto_levels (v : ℝ) {d : ℝ} (hd : 0 < d) {Ψ : ℝ≥0 × HalfPath → ℝ≥0∞} (hΨ : Nice Ψ) {F : HalfPath → ℝ≥0∞}
    (hF : Measurable F) {C' : ℝ≥0} (hC' : ∀ x, F x ≤ C') :
    Tendsto (fun h : ℝ≥0 => (h : ℝ≥0∞)⁻¹ * ∫⁻ p, wInt Ψ h p * F (post p.2 p.1) ∂(driftLaw v d 0).prod volume) (𝓝[>] 0)
      (𝓝 (atLast v d Ψ F)) := by
  obtain ⟨C, hC⟩ := hΨ.bdd
  obtain ⟨T, hT⟩ := hΨ.supp
  have hg : ∀ᵐ p ∂(driftLaw v d 0).prod (volume : Measure ℝ), Good p.1 := Measure.quasiMeasurePreserving_fst.ae (ae_good' v hd)
  have hFp : Measurable fun p : HalfPath × ℝ => F (post p.2 p.1) := hF.comp measurable_pst
  have hm : ∀ h : ℝ≥0, Measurable fun p => wInt Ψ h p * F (post p.2 p.1) := fun h =>
    (measurable_wInt hΨ.cont.measurable h).mul hFp
  have e : ∀ h : ℝ≥0, (h : ℝ≥0∞)⁻¹ * ∫⁻ p, wInt Ψ h p * F (post p.2 p.1) ∂(driftLaw v d 0).prod volume =
      ∫⁻ p, (h : ℝ≥0∞)⁻¹ * wInt Ψ h p * F (post p.2 p.1) ∂(driftLaw v d 0).prod volume := fun h => by
    rw [← lintegral_const_mul _ (hm h)]; simp only [mul_assoc]
  simp only [e]
  have hS : MeasurableSet {p : HalfPath × ℝ | ‖p.2‖ₑ ≤ supAbs (T + 1) p.1} :=
    _root_.measurableSet_le measurable_snd.enorm ((measurable_supAbs _).comp measurable_fst)
  refine tendsto_lintegral_filter_of_dominated_convergence
    ({p : HalfPath × ℝ | ‖p.2‖ₑ ≤ supAbs (T + 1) p.1}.indicator fun _ => (C * C' : ℝ≥0∞)) ?_ ?_ ?_ ?_
  · exact Eventually.of_forall fun h => ((measurable_wInt hΨ.cont.measurable h).const_mul _).mul hFp
  · filter_upwards [Ioo_mem_nhdsGT (one_pos : (0 : ℝ≥0) < 1)] with h hh
    filter_upwards [hg] with p hp
    by_cases hz : wInt Ψ h p = 0
    · simp [hz]
    · have hpS : p ∈ {p : HalfPath × ℝ | ‖p.2‖ₑ ≤ supAbs (T + 1) p.1} := by
        obtain ⟨t, ht, ht0⟩ : ∃ t ∈ win h (lastVisit p.1 p.2), Ψ (t, stopPath t p.1) ≠ 0 := by
          by_contra hc
          push Not at hc
          exact hz ((setLIntegral_congr_fun (measurableSet_win _ _) hc).trans lintegral_zero)
        have htT : t < T := by
          by_contra hc
          exact ht0 (hT _ (not_lt.1 hc))
        have hL := le_supAbs (T := T + 1) (ht.2.trans (add_le_add htT.le hh.2.le)) p.1
        rwa [hp.apply_of_pos (zero_le.trans_lt ht.1)] at hL
      rw [indicator_of_mem hpS]
      have h1 : wInt Ψ h p ≤ C * h :=
        calc wInt Ψ h p ≤ ∫⁻ _ in win h (lastVisit p.1 p.2), (C : ℝ≥0∞) ∂leb := lintegral_mono fun t => hC _
          _ ≤ C * h := by rw [setLIntegral_const]; gcongr; exact leb_win_le _ _
      have h0 : (h : ℝ≥0∞) ≠ 0 := by exact_mod_cast hh.1.ne'
      calc (h : ℝ≥0∞)⁻¹ * wInt Ψ h p * F (post p.2 p.1) ≤ (h : ℝ≥0∞)⁻¹ * (C * h) * C' := by gcongr; exact hC' _
        _ = C * C' * ((h : ℝ≥0∞)⁻¹ * h) := by ring
        _ = C * C' := by rw [ENNReal.inv_mul_cancel h0 ENNReal.coe_ne_top, mul_one]
  · rw [lintegral_indicator_const hS, Measure.prod_apply hS]
    have h1 : ∀ x, volume (Prod.mk x ⁻¹' {p : HalfPath × ℝ | ‖p.2‖ₑ ≤ supAbs (T + 1) p.1}) = 2 * supAbs (T + 1) x := fun x => by
      rw [← Real.volume_closedEBall 0]
      congr 1; ext a; simp [Metric.mem_closedEBall, edist_zero_right]
    simp only [h1]
    rw [lintegral_const_mul _ (measurable_supAbs _)]
    have := (lintegral_supAbs_lt_top v d (T + 1)).ne
    finiteness
  · filter_upwards [hg] with p hp
    refine ENNReal.Tendsto.mul_const ?_ (Or.inr (ne_top_of_le_ne_top ENNReal.coe_ne_top (hC' _)))
    rcases eq_zero_or_pos (lastVisit p.1 p.2) with h0 | h0
    · have : ∀ h, wInt Ψ h p = 0 := fun h => by
        rw [wInt, h0, show win h 0 = ∅ from by ext t; simp [win]]; simp
      simp [this, h0]
    · rw [ite_eq_left h0]
      have hc : Continuous fun t : ℝ≥0 => Ψ (t, stopPath t p.1) :=
        hΨ.cont.comp (continuous_id.prodMk (continuous_stopPath.comp (continuous_id.prodMk continuous_const)))
      exact tendsto_mean (ψ := fun t => Ψ (t, stopPath t p.1)) hc.continuousAt h0

/-- The integral over the levels is a product of a factor with the past and a factor with the future. -/
theorem atLast_mul (v : ℝ) {d : ℝ} (hd : 0 < d) {Ψ Ψ' : ℝ≥0 × HalfPath → ℝ≥0∞} (hΨ : Nice Ψ) (hΨ' : Nice Ψ')
    {F : HalfPath → ℝ≥0∞} (hF : Measurable F) {C' : ℝ≥0} (hC' : ∀ x, F x ≤ C') :
    atLast v d Ψ F * past v d Ψ' = atLast v d Ψ' F * past v d Ψ := by
  have h1 := ENNReal.Tendsto.mul_const (b := past v d Ψ') (tendsto_levels v hd hΨ hF hC') (Or.inr (hΨ'.past_ne_top v d))
  have h2 := ENNReal.Tendsto.mul_const (b := past v d Ψ) (tendsto_levels v hd hΨ' hF hC') (Or.inr (hΨ.past_ne_top v d))
  refine tendsto_nhds_unique h1 (h2.congr fun h => ?_)
  rw [level_identity v hd hΨ.cont.measurable hF, level_identity v hd hΨ'.cont.measurable hF]
  ring

end MoT.S04L3
