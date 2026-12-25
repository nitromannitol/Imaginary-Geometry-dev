import MoT.LevDriftDef
import MoT.S04L1A

/-!
# L3, part A: last visits of one path

For a path `x` from zero to infinity: the last visit to `a` seen from the time `t`, the right continuity of `a ↦ L_a` at zero, measurability,
and the mean over the short interval before a time.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace MoT.S04L3

open MoT.Lev MoT.S04L1

/-- The path goes from zero to infinity. -/
structure Good (x : HalfPath) : Prop where
  zero : x 0 = 0
  top : Tendsto (fun t => x t) atTop atTop

/-- The path after its last visit to `a`, less `a`. -/
def post (a : ℝ) (x : HalfPath) : HalfPath := ⟨fun u => x (lastVisit x a + u) - a, by fun_prop⟩

variable {x : HalfPath}

theorem Good.bdd (h : Good x) (a : ℝ) : BddAbove {t | x t = a} := by
  obtain ⟨T, hT⟩ := (h.top.eventually_gt_atTop a).exists_forall_of_atTop
  exact ⟨T, fun t ht => by by_contra hc; exact absurd ht (hT t (not_le.1 hc).le).ne'⟩

theorem Good.visit (h : Good x) {s : ℝ≥0} {a : ℝ} (hs : x s ≤ a) : ∃ t, s ≤ t ∧ x t = a := by
  obtain ⟨T, hT⟩ := (h.top.eventually_gt_atTop a).exists_forall_of_atTop
  obtain ⟨t, ht, e⟩ := intermediate_value_Icc (le_max_left s T) x.continuous.continuousOn ⟨hs, (hT _ (le_max_right s T)).le⟩
  exact ⟨t, ht.1, e⟩

theorem Good.apply_lastVisit (h : Good x) {a : ℝ} (ha : {t | x t = a}.Nonempty) : x (lastVisit x a) = a :=
  (isClosed_eq x.continuous continuous_const).csSup_mem ha (h.bdd a)

theorem Good.apply_of_pos (h : Good x) {a : ℝ} (ha : 0 < lastVisit x a) : x (lastVisit x a) = a := by
  refine h.apply_lastVisit (nonempty_iff_ne_empty.2 fun he => ?_)
  rw [lastVisit, he, csSup_empty] at ha
  exact lt_irrefl _ ha

theorem Good.apply_zero (h : Good x) : x (lastVisit x 0) = 0 := h.apply_lastVisit ⟨0, h.zero⟩

theorem lastVisit_incr (h : Good x) (t : ℝ≥0) (b : ℝ) : lastVisit (incr t x) b = lastVisit x (x t + b) - t := by
  have hb := h.bdd (x t + b)
  have hm : ∀ u, incr t x u = b ↔ x (t + u) = x t + b := fun u => by simp [incr, sub_eq_iff_eq_add']
  have hb' : BddAbove {u | incr t x u = b} := by
    obtain ⟨M, hM⟩ := hb
    exact ⟨M, fun u hu => le_trans le_add_self (hM ((hm u).1 hu))⟩
  refine le_antisymm (csSup_le' fun u hu => ?_) ?_
  · exact le_tsub_of_add_le_left (le_csSup hb ((hm u).1 hu))
  · refine tsub_le_iff_right.2 (csSup_le' fun s hs => ?_)
    rcases le_total s t with hst | hst
    · exact hst.trans le_add_self
    · have : s - t ≤ lastVisit (incr t x) b := le_csSup hb' ((hm _).2 (by rw [add_tsub_cancel_of_le hst]; exact hs))
      exact tsub_le_iff_right.1 this

theorem post_incr (h : Good x) {t : ℝ≥0} {b : ℝ} (hL : t ≤ lastVisit x (x t + b)) :
    post b (incr t x) = post (x t + b) x := by
  ext u
  simp only [post, ContinuousMap.coe_mk, lastVisit_incr h]
  simp only [incr, ContinuousMap.coe_mk]
  rw [← add_assoc, add_tsub_cancel_of_le hL]
  ring

theorem Good.pos_after (h : Good x) {s : ℝ≥0} (hs : lastVisit x 0 < s) : 0 < x s := by
  by_contra hc
  obtain ⟨t, ht, e⟩ := h.visit (not_lt.1 hc)
  exact absurd (le_csSup (h.bdd 0) e) (not_le.2 (hs.trans_le ht))

/-- `L_a → L_0` as `a` decreases to zero. -/
theorem Good.tendsto_lastVisit (h : Good x) : Tendsto (fun a => lastVisit x a) (𝓝[>] 0) (𝓝 (lastVisit x 0)) := by
  refine tendsto_order.2 ⟨fun c hc => ?_, fun c hc => ?_⟩
  · filter_upwards [self_mem_nhdsWithin] with a ha
    obtain ⟨t, ht, e⟩ := h.visit (s := lastVisit x 0) (a := a) (by rw [h.apply_zero]; exact (mem_Ioi.1 ha).le)
    exact hc.trans_le (ht.trans (le_csSup (h.bdd a) e))
  · obtain ⟨c', h1, h2⟩ := exists_between hc
    obtain ⟨T, hT⟩ := (h.top.eventually_gt_atTop 1).exists_forall_of_atTop
    obtain ⟨m, hm0, hm⟩ : ∃ m : ℝ, 0 < m ∧ ∀ s, c' ≤ s → m ≤ x s := by
      obtain ⟨s0, hs0, hmin⟩ := (isCompact_Icc (a := c') (b := max c' T)).exists_isMinOn
        (nonempty_Icc.2 (le_max_left _ _)) x.continuous.continuousOn
      refine ⟨min (x s0) 1, lt_min (h.pos_after (h1.trans_le hs0.1)) one_pos, fun s hs => ?_⟩
      rcases le_total s (max c' T) with hs' | hs'
      · exact (min_le_left _ _).trans (hmin ⟨hs, hs'⟩)
      · exact (min_le_right _ _).trans (hT s ((le_max_right _ _).trans hs')).le
    filter_upwards [Ioo_mem_nhdsGT hm0] with a ha
    refine lt_of_le_of_lt (csSup_le' fun s hs => ?_) h2
    by_contra hc
    have := hm s (not_le.1 hc).le
    rw [show x s = a from hs] at this
    exact absurd ha.2 (not_lt.2 this)

/-! ## Continuity and measurability of the operations -/

theorem continuous_shiftSub :
    Continuous fun q : ℝ≥0 × ℝ × HalfPath => (⟨fun u => q.2.2 (q.1 + u) - q.2.1, by fun_prop⟩ : HalfPath) := by
  refine ContinuousMap.continuous_of_continuous_uncurry _ ?_
  show Continuous fun p : (ℝ≥0 × ℝ × HalfPath) × ℝ≥0 => p.1.2.2 (p.1.1 + p.2) - p.1.2.1
  fun_prop

theorem continuous_stopPath : Continuous fun q : ℝ≥0 × HalfPath => stopPath q.1 q.2 := by
  refine ContinuousMap.continuous_of_continuous_uncurry _ ?_
  show Continuous fun p : (ℝ≥0 × HalfPath) × ℝ≥0 => p.1.2 (min p.2 p.1.1)
  fun_prop

theorem measurable_lastVisit : Measurable fun p : ℝ × HalfPath => lastVisit p.2 p.1 := by
  have h := QuantumZipper.Williams.measurable_lastPass (f := fun (p : ℝ × HalfPath) t => p.2 t - p.1)
    (fun p => p.2.continuous.sub continuous_const) (fun t => ((measurable_eval t).comp measurable_snd).sub measurable_fst)
  simpa only [QuantumZipper.Williams.lastPass, sub_eq_zero, Lev.lastVisit] using h

theorem measurable_post : Measurable fun p : ℝ × HalfPath => post p.1 p.2 :=
  continuous_shiftSub.measurable.comp (measurable_lastVisit.prodMk measurable_id)

theorem Good.tendsto_post (h : Good x) : Tendsto (fun a => post a x) (𝓝[>] 0) (𝓝 (post 0 x)) := by
  have h1 : Tendsto (fun a : ℝ => (lastVisit x a, a, x)) (𝓝[>] 0) (𝓝 (lastVisit x 0, 0, x)) :=
    h.tendsto_lastVisit.prodMk_nhds ((tendsto_id.mono_left nhdsWithin_le_nhds).prodMk_nhds tendsto_const_nhds)
  exact (continuous_shiftSub.tendsto _).comp h1

/-! ## The mean over a short interval -/

theorem leb_Ico (a b : ℝ≥0) : leb (Ico a b) = ((b - a : ℝ≥0) : ℝ≥0∞) := by
  have e : Real.toNNReal ⁻¹' Ico a b ∩ Ici 0 = Ico (a : ℝ) b := by
    ext r
    simp only [mem_inter_iff, mem_preimage, mem_Ico, mem_Ici]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩
      rw [← Real.coe_toNNReal r h3]
      exact ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩
    · rintro ⟨h1, h2⟩
      have h3 : 0 ≤ r := a.2.trans h1
      refine ⟨⟨?_, ?_⟩, h3⟩
      · exact NNReal.coe_le_coe.1 (by rwa [Real.coe_toNNReal r h3])
      · exact NNReal.coe_lt_coe.1 (by rwa [Real.coe_toNNReal r h3])
  rw [leb, Measure.map_apply measurable_real_toNNReal measurableSet_Ico,
    Measure.restrict_apply (measurable_real_toNNReal measurableSet_Ico), e, Real.volume_Ico, ← ENNReal.ofReal_coe_nnreal]
  rcases le_total a b with hab | hab
  · rw [NNReal.coe_sub hab]
  · rw [tsub_eq_zero_of_le hab, ENNReal.ofReal_of_nonpos (sub_nonpos.2 (by exact_mod_cast hab))]; simp

/-- The times `t` with `t < L ≤ t + h`. -/
def win (h L : ℝ≥0) : Set ℝ≥0 := {t | t < L ∧ L ≤ t + h}

theorem win_eq (h L : ℝ≥0) : win h L = Ico (L - h) L := by
  ext t; simp only [win, mem_ofPred_eq, mem_Ico, tsub_le_iff_right]; exact and_comm

theorem leb_win_le (h L : ℝ≥0) : leb (win h L) ≤ h := by
  rw [win_eq, leb_Ico]
  exact_mod_cast tsub_tsub_le

theorem leb_win {h L : ℝ≥0} (hL : h ≤ L) : leb (win h L) = h := by
  rw [win_eq, leb_Ico, tsub_tsub_cancel_of_le hL]

theorem measurableSet_win (h L : ℝ≥0) : MeasurableSet (win h L) := by rw [win_eq]; exact measurableSet_Ico

/-- The mean of `ψ` over `(L - h, L)` tends to `ψ L`. -/
theorem tendsto_mean {ψ : ℝ≥0 → ℝ≥0∞} {L : ℝ≥0} (hψ : ContinuousAt ψ L) (hL : 0 < L) :
    Tendsto (fun h : ℝ≥0 => (h : ℝ≥0∞)⁻¹ * ∫⁻ t in win h L, ψ t ∂leb) (𝓝[>] 0) (𝓝 (ψ L)) := by
  have hnear : ∀ U ∈ 𝓝 L, ∀ᶠ h : ℝ≥0 in 𝓝[>] 0, 0 < h ∧ h ≤ L ∧ win h L ⊆ U := by
    intro U hU
    obtain ⟨l, hl, hlU⟩ := exists_Ioc_subset_of_mem_nhds hU ⟨0, hL⟩
    filter_upwards [Ioo_mem_nhdsGT (lt_min hL (tsub_pos_of_lt hl))] with h hh
    refine ⟨hh.1, (hh.2.trans_le (min_le_left _ _)).le, fun t ht => hlU ⟨?_, ht.1.le⟩⟩
    have h1 : h < L - l := hh.2.trans_le (min_le_right _ _)
    have h2 : l + h < L := by rw [add_comm]; exact lt_tsub_iff_right.1 h1
    exact lt_of_add_lt_add_right (h2.trans_le ht.2)
  have hmul : ∀ {h : ℝ≥0} (c : ℝ≥0∞), 0 < h → h ≤ L → (h : ℝ≥0∞)⁻¹ * ∫⁻ _ in win h L, c ∂leb = c := by
    intro h c h0 hl
    have h0' : (h : ℝ≥0∞) ≠ 0 := by exact_mod_cast h0.ne'
    rw [setLIntegral_const, leb_win hl, mul_comm c, ← mul_assoc, ENNReal.inv_mul_cancel h0' ENNReal.coe_ne_top, one_mul]
  refine tendsto_order.2 ⟨fun c hc => ?_, fun c hc => ?_⟩
  · obtain ⟨c', h1, h2⟩ := exists_between hc
    filter_upwards [hnear _ (hψ.eventually (lt_mem_nhds h2))] with h hh
    refine h1.trans_le ?_
    rw [← hmul c' hh.1 hh.2.1]
    gcongr 1
    exact setLIntegral_mono' (measurableSet_win _ _) fun t ht => (hh.2.2 ht).le
  · obtain ⟨c', h1, h2⟩ := exists_between hc
    filter_upwards [hnear _ (hψ.eventually (gt_mem_nhds h1))] with h hh
    refine lt_of_le_of_lt ?_ h2
    conv_rhs => rw [← hmul c' hh.1 hh.2.1]
    gcongr 1
    exact setLIntegral_mono' (measurableSet_win _ _) fun t ht => (hh.2.2 ht).le

end MoT.S04L3
