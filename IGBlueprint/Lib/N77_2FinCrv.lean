import IGBlueprint.Lib.N77_2FinDefs
import IGBlueprint.Lib.N30_1RawClock
import IGBlueprint.Lib.N1_1Lift
import IGBlueprint.Lib.N74_1Ray
import IGBlueprint.Lib.CurvePartClock
import IGBlueprint.Lib.N28_1FinClose

/-! The path of a generated ray in the clock of the curve: the time of the
prefix of capacity `t` is a homeomorphic function of `t`. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric
open scoped NNReal Real

namespace IGBlueprint.Lib.N77_2Fin
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N74_1Ray

variable {e : PlaneRay}

theorem sig_onto {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) : ∃ t, sig t = x := by
  refine ⟨Real.log (x/(1-x)),?_⟩
  have h1 : 0 < 1-x := sub_pos.2 hx.2
  unfold sig
  rw [Real.exp_log (div_pos hx.1 h1)]
  field_simp
  ring

/-- The clock of a transient generated ray on its path. -/
structure Kap (e : PlaneRay) (κ : ℝ → ℝ) : Prop where
  mono : StrictMono κ
  cont : Continuous κ
  mem : ∀ t, κ t ∈ Ioo (0 : ℝ) 1
  onto : ∀ x ∈ Ioo (0 : ℝ) 1, ∃ t, κ t = x
  run : ∀ t, e.path.run (κ t) = pt (e.η t)
  run0 : e.path.run 0 = pt 0
  run1 : e.path.run 1 = pole

theorem exists_kap (hg : e.generated) (ht : Tendsto e.η atTop (Bornology.cobounded ℂ)) : ∃ κ, Kap e κ := by
  obtain ⟨E,h1,h2,h3,h4,h5⟩ := N30_1RawClock.exists_raw_clock (p := rawPath hg ht) fun a b hab => by
    by_contra! hn
    have hab' : (a : ℝ) < b := hab
    obtain ⟨x,hax,hxb⟩ := exists_between hab'
    obtain ⟨y,hxy,hyb⟩ := exists_between hxb
    obtain ⟨u,hu⟩ := sig_onto ⟨a.2.1.trans_lt hax,hxb.trans_le b.2.2⟩
    obtain ⟨v,hv⟩ := sig_onto ⟨a.2.1.trans_lt (hax.trans hxy),hyb.trans_le b.2.2⟩
    have huv : u < v := sig_strictMono.lt_iff_lt.1 (by rw [hu,hv]; exact hxy)
    have key (w : ℝ) (hw : w ∈ Icc u v) : pathFun e (sig w) = pathFun e a := by
      refine hn ⟨sig w,sig_mem w⟩ ⟨?_,?_⟩
      · change (a : ℝ) ≤ sig w
        exact hax.le.trans (hu ▸ sig_strictMono.monotone hw.1)
      · change sig w ≤ (b : ℝ)
        exact (sig_strictMono.monotone hw.2).trans (hv ▸ hyb.le)
    refine not_const_eta hg huv fun w hw => OnePoint.coe_injective (?_ : pt _ = pt _)
    rw [←pathFun_sig,←pathFun_sig,key w hw,key u ⟨le_rfl,huv.le⟩]
  rw [←path_eq_ofRaw hg ht] at h5
  have hsc : Continuous sig := by unfold sig; exact Real.continuous_exp.div (by fun_prop) fun u => by positivity
  refine ⟨fun t => (E ⟨sig t,sig_mem t⟩ : ℝ),⟨fun s t hst => h1 (sig_strictMono hst),?_,fun t => ⟨?_,?_⟩,fun x hx => ?_,
    fun t => ?_,?_,?_⟩⟩
  · exact continuous_subtype_val.comp (E.continuous.comp (hsc.subtype_mk _))
  · have := h1 (show (0 : unitInterval) < ⟨sig t,sig_mem t⟩ from sig_pos t)
    rw [h3] at this; exact this
  · have := h1 (show (⟨sig t,sig_mem t⟩ : unitInterval) < 1 from sig_lt_one t)
    rw [h4] at this; exact this
  · obtain ⟨y,hy⟩ := E.surjective ⟨x,hx.1.le,hx.2.le⟩
    have y0 : 0 < (y : ℝ) := lt_of_le_of_ne y.2.1 fun h => by
      have : y = 0 := Subtype.ext h.symm
      rw [this,h3] at hy; exact hx.1.ne (congrArg Subtype.val hy)
    have y1 : (y : ℝ) < 1 := lt_of_le_of_ne y.2.2 fun h => by
      have : y = 1 := Subtype.ext h
      rw [this,h4] at hy; exact hx.2.ne' (congrArg Subtype.val hy)
    obtain ⟨t,hty⟩ := sig_onto ⟨y0,y1⟩
    refine ⟨t,?_⟩
    have : (⟨sig t,sig_mem t⟩ : unitInterval) = y := Subtype.ext hty
    simp only [this,hy]
  · rw [h5]; exact pathFun_sig e t
  · have := h5 0; rw [h3] at this; exact this.trans (pathFun_zero e)
  · have := h5 1
    rw [h4] at this
    refine this.trans ?_
    change pathFun e 1 = pole
    unfold pathFun
    simp only [show ¬ ((1 : ℝ) ≤ 0) by norm_num,lt_irrefl,↓reduceIte]

namespace Kap
variable {κ : ℝ → ℝ} (h : Kap e κ)
include h

theorem bot : Tendsto κ atBot (𝓝 0) := by
  refine tendsto_order.2 ⟨fun a ha => Eventually.of_forall fun t => ha.trans (h.mem t).1,fun b hb => ?_⟩
  obtain ⟨t,ht⟩ := h.onto (min (b/2) (1/2)) ⟨by positivity,(min_le_right _ _).trans_lt (by norm_num)⟩
  filter_upwards [eventually_le_atBot t] with s hs
  exact (h.mono.monotone hs).trans_lt (ht ▸ (min_le_left _ _).trans_lt (by linarith))

theorem top : Tendsto κ atTop (𝓝 1) := by
  refine tendsto_order.2 ⟨fun a ha => ?_,fun b hb => Eventually.of_forall fun t => (h.mem t).2.trans hb⟩
  obtain ⟨t,ht⟩ := h.onto (max ((a+1)/2) (1/2)) ⟨lt_max_of_lt_right (by norm_num),max_lt (by linarith) (by norm_num)⟩
  filter_upwards [eventually_ge_atTop t] with s hs
  refine lt_of_lt_of_le ?_ (h.mono.monotone hs)
  rw [ht]; exact lt_max_of_lt_left (by linarith)

/-- **The prefix of capacity `t` is the initial piece up to the time `κ t`.** -/
theorem part_eq (t : ℝ) : e.path.part 0 (κ t) = e.prefixTo t := by
  have hκ := (h.mem t).1
  let φ : ℝ → ℝ := fun x => if x ≤ 0 then 0 else κ (t+Real.log x)/κ t
  have hφ (x : ℝ) (hx : 0 < x) : φ x = κ (t+Real.log x)/κ t := by simp only [φ,not_le.2 hx,ite_false]
  have hF : ContinuousOn (fun s => e.path.run (0+(κ t-0)*s)) unitInterval :=
    ((N17_2Window.continuous_run _).comp (by fun_prop)).continuousOn
  have h0 : φ 0 = 0 := by simp [φ]
  have hle (x : ℝ) (hx : x ∈ unitInterval) (hx0 : 0 < x) : t+Real.log x ≤ t := by linarith [Real.log_nonpos hx.1 hx.2]
  have hmem : ∀ x ∈ unitInterval, φ x ∈ unitInterval := fun x hx => by
    rcases hx.1.eq_or_lt with h1 | h1
    · rw [←h1,h0]; exact ⟨le_rfl,zero_le_one⟩
    · rw [hφ x h1]
      exact ⟨div_nonneg (h.mem _).1.le hκ.le,(div_le_one hκ).2 (h.mono.monotone (hle x hx h1))⟩
  have hc : ContinuousOn φ unitInterval := by
    intro x hx
    rcases hx.1.eq_or_lt with h1 | h1
    · subst h1
      have h2 : Tendsto φ (𝓝[>] 0) (𝓝 0) := by
        have h3 : Tendsto (fun x => κ (t+Real.log x)/κ t) (𝓝[>] 0) (𝓝 (0/κ t)) :=
          (h.bot.comp (tendsto_atBot_add_const_left _ t Real.tendsto_log_nhdsGT_zero)).div_const _
        rw [zero_div] at h3
        exact h3.congr' (by filter_upwards [self_mem_nhdsWithin] with x hx using (hφ x hx).symm)
      have h4 : ContinuousWithinAt φ (Ioi 0) 0 := by rw [ContinuousWithinAt,h0]; exact h2
      exact (continuousWithinAt_Ioi_iff_Ici.1 h4).mono fun y hy => hy.1
    · have h2 : ContinuousAt (fun x => κ (t+Real.log x)/κ t) x :=
        (h.cont.continuousAt.comp (continuousAt_const.add (Real.continuousAt_log h1.ne'))).div_const _
      exact (h2.congr (by filter_upwards [lt_mem_nhds h1] with y hy using (hφ y hy).symm)).continuousWithinAt
  have hm : MonotoneOn φ unitInterval := by
    intro x hx y hy hxy
    rcases hx.1.eq_or_lt with h1 | h1
    · rw [←h1,h0]; exact (hmem y hy).1
    · rw [hφ x h1,hφ y (h1.trans_le hxy)]
      exact div_le_div_of_nonneg_right (h.mono.monotone (by linarith [Real.log_le_log h1 hxy])) hκ.le
  have h1 : φ 1 = 1 := by rw [hφ 1 one_pos,Real.log_one,add_zero,div_self hκ.ne']
  unfold Curve.part PlaneRay.prefixTo
  rw [←N5_2.ofFun_comp hF hmem hc hm h0 h1]
  refine N5_2.ofFun_congr fun x hx => ?_
  simp only [Function.comp_apply]
  rcases hx.1.eq_or_lt with h2 | h2
  · rw [←h2,h0]; simp only [mul_zero,add_zero,le_refl,ite_true]; exact h.run0
  · rw [hφ x h2,zero_add,sub_zero,mul_div_cancel₀ _ hκ.ne',h.run,ite_eq_right (not_le.2 h2)]

theorem Lc_pos : 0 < N1_1.Lc e.path := by
  refine N1_1.Lc_pos_of_ne ?_
  change e.path.run 0 ≠ e.path.run 1
  rw [h.run0,h.run1]
  exact OnePoint.coe_ne_infty _

/-- **The clock is the time of the prefix.** -/
theorem capTime_eq (t : ℝ) : capTime' e e.path t = κ t := by
  have hs : {x ∈ unitInterval | e.path.part 0 x = e.prefixTo t} = {κ t} := by
    ext x
    constructor
    · rintro ⟨hx,he⟩
      rw [←h.part_eq t] at he
      have h1 := congrArg N1_1.Lc he
      rw [N1_1.Lc_part _ hx,N1_1.Lc_part _ ⟨(h.mem t).1.le,(h.mem t).2.le⟩] at h1
      exact mul_right_cancel₀ h.Lc_pos.ne' h1
    · rintro rfl
      exact ⟨⟨(h.mem t).1.le,(h.mem t).2.le⟩,h.part_eq t⟩
  unfold capTime'
  rw [hs,csInf_singleton]

end Kap

end IGBlueprint.Lib.N77_2Fin
