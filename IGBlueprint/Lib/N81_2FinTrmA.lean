import IGBlueprint.Lib.N81_2FinRoot
import IGBlueprint.Lib.N77_5RayMeas
import IGBlueprint.Lib.CurveBorel
import IGBlueprint.Lib.N73_1FinSym
import IGBlueprint.Lib.N20_0EntranceLaw
import IGBlueprint.Lib.N1_1Mirror
import IGBlueprint.Lib.N14_1RecordLimit
import IGBlueprint.Lib.N38_6FinAsm
import IGBlueprint.Lib.N26_1FinRead
import IGBlueprint.Lib.N22_1FinPathMeas
import IGBlueprint.Lib.CurveMeasCore
import IGBlueprint.Lib.N1_1Pass
import IGBlueprint.Lib.N1_1Join
import IGBlueprint.Lib.N5_2
import IGBlueprint.Lib.CurvePartClock
import IGBlueprint.Lib.N62_7FinCrv
import IGBlueprint.Lib.N77_4Stubs
import IGBlueprint.Lib.N17_2
import IGBlueprint.Lib.N17_2Rev
import IGBlueprint.Lib.N17_2Window
import IGBlueprint.Lib.N17_2Chart
import IGBlueprint.Lib.N17_2Step
import IGBlueprint.Lib.N24_3CapacityRead
import IGBlueprint.Lib.N26_1GeometricRead
import IGBlueprint.Lib.N27_1HullRead
import IGBlueprint.Lib.N27_1PrefixState
import IGBlueprint.Lib.N27_4LocalRecMeas
import IGBlueprint.Lib.N1_1LiftMeas
import IGBlueprint.Lib.N27_5BankOpen
import IGBlueprint.Lib.N31_6
import IGBlueprint.Lib.N36_3NullAnalytic
import IGBlueprint.Lib.N30_1RawClock
import IGBlueprint.Lib.N1_1Lift
import IGBlueprint.Lib.N74_1Ray
import IGBlueprint.Lib.N28_1FinClose
import IGBlueprint.Lib.N24_5Ray
import IGBlueprint.Lib.N14_1RecordRead
import IGBlueprint.Lib.SphereTopology

/-!
# Node 81.2, `TerminalFromObservation`: curves, the measure step, facts on experiments

Taken over from `81.2/Root81_2Terminal.lean` of the other group (lines 182 to 1612), text and names unchanged; what the library has already is left out.
-/

set_option autoImplicit false
noncomputable section

section Copy_Kap
namespace IGBlueprint.P34
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N74_1Ray Set Filter Topology Metric
open scoped NNReal Real
variable {e : PlaneRay}

theorem sig_onto {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) : ∃ t, sig t = x := by
  refine ⟨Real.log (x/(1-x)),?_⟩
  have h1 : 0 < 1-x := sub_pos.2 hx.2
  unfold sig
  rw [Real.exp_log (div_pos hx.1 h1)]
  field_simp
  ring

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

end Kap

theorem trace_prefix (hg : e.generated) (s : ℝ) : (e.prefixTo s).trace = pt '' e.trace s := by
  have h1 : e.prefixTo s = Curve.ofFun fun x => pt (N24_5Ray.arcFun e s x) := by
    unfold PlaneRay.prefixTo N24_5Ray.arcFun
    congr 1; funext x
    split_ifs <;> rfl
  have h2 : ContinuousOn (fun x => pt (N24_5Ray.arcFun e s x)) unitInterval :=
    OnePoint.continuous_coe.comp_continuousOn (N24_5Ray.continuousOn_arcFun hg s)
  rw [h1,N5_2.trace_ofFun h2,←N24_5Ray.image_arcFun e s,image_image]

end IGBlueprint.P34
end Copy_Kap

/-! ### Initial pieces of curves, reversal, the rays of two curves with a common initial piece -/

section P34_Curves
namespace IGBlueprint.P34
open IGBlueprint IGBlueprint.Lib MeasureTheory Set Filter Topology

/-- An initial piece of `ofFun F` is `F` on `[0, c]`, for any `c`. -/
theorem part_initial {F : ℝ → Sph} (hF : ContinuousOn F unitInterval) {c : ℝ} (hc : c ∈ unitInterval) :
    ∃ u ∈ unitInterval, (Curve.ofFun F).part 0 u = Curve.ofFun fun x => F (c * x) := by
  obtain ⟨φ, hφ⟩ := N62_7Fin.exists_clocked (F := F) hF
  set H := Curve.ofFun F with hH
  have hmul : ∀ x ∈ unitInterval, c * x ∈ unitInterval := fun x hx => unitInterval.mul_mem hc hx
  have hg : ContinuousOn (fun x => F (c * x)) unitInterval :=
    hF.comp (by fun_prop : Continuous fun x : ℝ => c * x).continuousOn hmul
  have hgH : ContinuousOn (fun x => H.run (φ c * x)) unitInterval :=
    ((N17_2Window.continuous_run H).comp (by fun_prop)).continuousOn
  have h1 : H.part 0 (φ c) = Curve.ofFun fun x => H.run (φ c * x) := by
    unfold Curve.part
    congr 1; funext x; congr 1; ring
  refine ⟨φ c, hφ.maps hc, ?_⟩
  rw [h1]
  rcases (hφ.maps hc).1.eq_or_lt with h0 | h0
  · refine N62_7Fin.ofFun_congr hg fun x hx => ?_
    have h2 : φ (c * x) = 0 := by
      refine le_antisymm ?_ (hφ.maps (hmul x hx)).1
      rw [h0]
      exact hφ.mono (hmul x hx) hc (mul_le_of_le_one_right hc.1 hx.2)
    rw [← h0, zero_mul]
    have h3 := hφ.run (c * x) (hmul x hx)
    rw [h2] at h3
    exact h3.symm
  · set ψ : ℝ → ℝ := fun x => φ (c * x) / φ c with hψ
    have hψm : ∀ x ∈ unitInterval, ψ x ∈ unitInterval := fun x hx =>
      ⟨div_nonneg (hφ.maps (hmul x hx)).1 h0.le,
        (div_le_one h0).2 (hφ.mono (hmul x hx) hc (mul_le_of_le_one_right hc.1 hx.2))⟩
    have hψc : ContinuousOn ψ unitInterval :=
      (hφ.cont.comp (by fun_prop : Continuous fun x : ℝ => c * x).continuousOn hmul).div_const _
    have hψmono : MonotoneOn ψ unitInterval := fun x hx y hy hxy =>
      div_le_div_of_nonneg_right
        (hφ.mono (hmul x hx) (hmul y hy) (mul_le_mul_of_nonneg_left hxy hc.1)) h0.le
    have hψ0 : ψ 0 = 0 := by simp only [hψ, mul_zero, hφ.zero, zero_div]
    have hψ1 : ψ 1 = 1 := by simp only [hψ, mul_one]; exact div_self h0.ne'
    rw [← N5_2.ofFun_comp hgH hψm hψc hψmono hψ0 hψ1]
    refine N5_2.ofFun_congr fun x hx => ?_
    simp only [Function.comp_apply, hψ, mul_div_cancel₀ _ h0.ne']
    exact hφ.run (c * x) (hmul x hx)

/-- The function whose curve is the inverted reversal. -/
def revF (f : ℝ → Sph) (y : ℝ) : Sph := invert (f (1 - y))

theorem revF_cont {f : ℝ → Sph} (hf : ContinuousOn f unitInterval) : ContinuousOn (revF f) unitInterval :=
  Lib.SphereTopology.continuous_invert.comp_continuousOn
    (hf.comp (by fun_prop : Continuous fun y : ℝ => 1 - y).continuousOn fun y hy =>
      ⟨by linarith [hy.2], by linarith [hy.1]⟩)

theorem invertedReverse_ofFun {f : ℝ → Sph} (hf : ContinuousOn f unitInterval) :
    invertedReverse (Curve.ofFun f) = Curve.ofFun (revF f) := by
  have h1 : ContinuousOn (fun u => f (1 - u)) unitInterval :=
    hf.comp (by fun_prop : Continuous fun y : ℝ => 1 - y).continuousOn fun y hy =>
      ⟨by linarith [hy.2], by linarith [hy.1]⟩
  unfold invertedReverse
  rw [N77_4Stubs.rev_ofFun hf, N77_4Stubs.map_ofFun h1 Lib.SphereTopology.continuous_invert.continuousOn]
  rfl

theorem run_cont (c : Curve) : ContinuousOn c.run unitInterval := (N17_2Window.continuous_run c).continuousOn

theorem revF_initial {f : ℝ → Sph} (hf : ContinuousOn f unitInterval) {c : ℝ} (hc : c ∈ unitInterval)
    {g : ℝ → Sph} (hg : ContinuousOn g unitInterval) (he : ∀ x ∈ unitInterval, revF f (c * x) = revF g x) :
    ∃ u ∈ unitInterval, (invertedReverse (Curve.ofFun f)).part 0 u = invertedReverse (Curve.ofFun g) := by
  obtain ⟨u, hu, h⟩ := part_initial (revF_cont hf) hc
  refine ⟨u, hu, ?_⟩
  rw [invertedReverse_ofFun hf, invertedReverse_ofFun hg, h]
  exact N5_2.ofFun_congr he

theorem start_ofFun {F : ℝ → Sph} (hF : ContinuousOn F unitInterval) : (Curve.ofFun F).start = F 0 := by
  obtain ⟨φ, hφ⟩ := N62_7Fin.exists_clocked (F := F) hF
  have h := hφ.run 0 ⟨le_rfl, zero_le_one⟩
  rwa [hφ.zero] at h

theorem finish_ofFun {F : ℝ → Sph} (hF : ContinuousOn F unitInterval) : (Curve.ofFun F).finish = F 1 := by
  obtain ⟨φ, hφ⟩ := N62_7Fin.exists_clocked (F := F) hF
  have h := hφ.run 1 ⟨zero_le_one, le_rfl⟩
  rwa [hφ.one] at h

theorem invert_eq_zero_iff (x : Sph) : invert x = pt 0 ↔ x = pole := by
  refine ⟨fun h => ?_, fun h => by rw [h]; rfl⟩
  induction x using OnePoint.rec with
  | infty => rfl
  | coe z =>
    change (if z = 0 then pole else pt z⁻¹) = pt 0 at h
    split_ifs at h with hz
    · exact absurd h.symm (OnePoint.coe_ne_infty _)
    · exact absurd (inv_eq_zero.1 (OnePoint.coe_injective h)) hz

theorem part_zero_pos {H : Curve} {u : ℝ} (hu : u ∈ unitInterval) {E : Curve} (h : H.part 0 u = E)
    (hne : E.start ≠ E.finish) : 0 < u := by
  refine lt_of_le_of_ne hu.1 fun h0 => hne ?_
  rw [← h, N31_6.start_part, N31_6.finish_part, ← h0]

/-- The deterministic step: a curve which ends in a piece of a second curve. -/
theorem share_of_tail {X Y A : Curve} {τa τp t : ℝ} (h0 : 0 ≤ τa) (h1 : τa < τp) (h2 : τp ≤ 1)
    (hp : Y.run τp = pole) (ha : Y.run τa = A.finish) (hne : A.finish ≠ pole) (ht : t ∈ unitInterval)
    (hX : X.part t 1 = A.join (Y.part τa τp)) :
    ∃ u ∈ Ioc (0 : ℝ) 1, ∃ v ∈ Ioc (0 : ℝ) 1,
      (invertedReverse X).part 0 u = (invertedReverse (Y.part 0 τp)).part 0 v := by
  have hτp : 0 < τp := h0.trans_lt h1
  set e : ℝ → Sph := fun x => Y.run (τa + (τp - τa) * x) with he
  set E := Y.part τa τp with hE
  have hEe : E = Curve.ofFun e := rfl
  have hec : ContinuousOn e unitInterval := ((N17_2Window.continuous_run Y).comp (by fun_prop)).continuousOn
  have hXf : ContinuousOn (fun x => X.run (t + (1 - t) * x)) unitInterval :=
    ((N17_2Window.continuous_run X).comp (by fun_prop)).continuousOn
  have hXX : X = Curve.ofFun X.run := (N62_7Fin.ofFun_run X).symm
  -- the last part of `X`
  obtain ⟨u1, hu1, k1⟩ : ∃ u ∈ unitInterval, (invertedReverse X).part 0 u = invertedReverse (X.part t 1) := by
    have h3 : X.part t 1 = Curve.ofFun (fun x => X.run (t + (1 - t) * x)) := rfl
    rw [h3]
    conv in invertedReverse X => rw [hXX]
    refine revF_initial (run_cont X) (c := 1 - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩ hXf
      fun x _ => ?_
    unfold revF
    congr 2; ring
  -- the second half of the join
  have hinc : A.finish = E.start := by
    rw [hE, N31_6.start_part, ha]
  have hj : ContinuousOn (N1_1J.joinF A E) unitInterval := (N1_1J.continuous_joinF hinc).continuousOn
  have hE' : E = Curve.ofFun E.run := (N62_7Fin.ofFun_run E).symm
  obtain ⟨w, hw, k2⟩ : ∃ w ∈ unitInterval, (invertedReverse (A.join E)).part 0 w = invertedReverse E := by
    have h3 : invertedReverse E = invertedReverse (Curve.ofFun E.run) := congrArg _ hE'
    rw [N1_1J.join_eq, h3]
    refine revF_initial hj (c := 1 / 2) ⟨by norm_num, by norm_num⟩ (run_cont E) fun x hx => ?_
    unfold revF N1_1J.joinF
    congr 1
    split_ifs with h
    · have hx1 : x = 1 := le_antisymm hx.2 (by linarith)
      subst hx1
      rw [show (2 : ℝ) * (1 - 1 / 2 * 1) = 1 by norm_num, sub_self]
      exact hinc
    · congr 1; ring
  -- the same curve read on `Y`
  have hGf : ContinuousOn (fun x => Y.run (τp * x)) unitInterval :=
    ((N17_2Window.continuous_run Y).comp (by fun_prop)).continuousOn
  have hG : Y.part 0 τp = Curve.ofFun (fun x => Y.run (τp * x)) := by
    unfold Curve.part
    congr 1; funext x; congr 1; ring
  obtain ⟨v, hv, k3⟩ : ∃ v ∈ unitInterval,
      (invertedReverse (Y.part 0 τp)).part 0 v = invertedReverse E := by
    rw [hG]
    rw [hEe]
    refine revF_initial hGf (c := (τp - τa) / τp)
      ⟨div_nonneg (by linarith) hτp.le, (div_le_one hτp).2 (by linarith)⟩ hec fun x _ => ?_
    unfold revF
    simp only [he]
    congr 2
    field_simp
    ring
  have hEne : (invertedReverse E).start ≠ (invertedReverse E).finish := by
    have h3 : invertedReverse E = Curve.ofFun (revF E.run) :=
      (congrArg _ hE').trans (invertedReverse_ofFun (run_cont E))
    have h4 : E.start = A.finish := hinc.symm
    have h5 : E.finish = pole := by rw [hE, N31_6.finish_part, hp]
    rw [h3, start_ofFun (revF_cont (run_cont E)), finish_ofFun (revF_cont (run_cont E))]
    unfold revF
    rw [sub_zero, sub_self]
    change invert E.finish ≠ invert E.start
    rw [h4, h5]
    exact fun h => hne ((invert_eq_zero_iff _).1 h.symm)
  have k4 : (invertedReverse X).part 0 (u1 * w) = invertedReverse E := by
    rw [← N1_1.part_part _ hu1 hw, k1, hX, k2]
  have huw := unitInterval.mul_mem hu1 hw
  exact ⟨u1 * w, ⟨part_zero_pos huw k4 hEne, huw.2⟩, v, ⟨part_zero_pos hv k3 hEne, hv.2⟩,
    k4.trans k3.symm⟩

/-- Two proper curves with stub geometry and a common initial piece have the same early prefixes. -/
theorem early_prefix {B B' : Curve} (hB : B ∈ properCurves) (hB' : B' ∈ properCurves) (h : stubGeometry B)
    (h' : stubGeometry B') {u u' : ℝ} (hu : u ∈ Ioc (0 : ℝ) 1) (hu' : u' ∈ Ioc (0 : ℝ) 1)
    (heq : B.part 0 u = B'.part 0 u') : ∀ᶠ s in atBot, orderedPrefix B s = orderedPrefix B' s := by
  set e := coordinateRay B with he
  set e' := coordinateRay B' with he'
  have hg : e.generated := h.2.1
  have hg' : e'.generated := h'.2.1
  obtain ⟨κ, hκ⟩ := exists_kap hg (N77_5RayMeas.tendsto_ray hB h)
  obtain ⟨κ', hκ'⟩ := exists_kap hg' (N77_5RayMeas.tendsto_ray hB' h')
  have hpB : e.path = B := h.1
  have hpB' : e'.path = B' := h'.1
  filter_upwards [hκ.bot.eventually (eventually_lt_nhds hu.1)] with t ht
  have hu0 := hu.1
  have hκt := (hκ.mem t).1
  have hx : κ t / u ∈ unitInterval := ⟨div_nonneg hκt.le hu0.le, (div_le_one hu0).2 ht.le⟩
  have hx1 : κ t / u < 1 := (div_lt_one hu0).2 ht
  have hux : u' * (κ t / u) ∈ Ioo (0 : ℝ) 1 := by
    refine ⟨mul_pos hu'.1 (div_pos hκt hu0), ?_⟩
    exact (mul_le_of_le_one_left hx.1 hu'.2).trans_lt hx1
  obtain ⟨t', ht'⟩ := hκ'.onto _ hux
  have h2 : e.prefixTo t = e'.prefixTo t' := by
    rw [← hκ.part_eq t, ← hκ'.part_eq t', ht', hpB, hpB']
    have h3 : B.part 0 (κ t) = (B.part 0 u).part 0 (κ t / u) := by
      rw [N1_1.part_part B ⟨hu0.le, hu.2⟩ hx, mul_div_cancel₀ _ hu0.ne']
    rw [h3, heq, N1_1.part_part B' ⟨hu'.1.le, hu'.2⟩ hx]
  have h3 : e.trace t = e'.trace t' := by
    have := congrArg Curve.trace h2
    rw [trace_prefix hg, trace_prefix hg'] at this
    exact OnePoint.coe_injective.image_injective this
  have h4 := (N24_5Ray.atTip_of_generated hg t).1
  have h5 := (N24_5Ray.atTip_of_generated hg' t').1
  rw [← h3] at h5
  have h0 : (0 : ℂ) ∈ e.trace t := Or.inl rfl
  have h6 := N24_5Ray.exp_le_of_reciprocalDisk h0 h4 h5
  have h7 := N24_5Ray.exp_le_of_reciprocalDisk h0 h5 h4
  have htt : t = t' := by
    have := Real.exp_injective (le_antisymm h6 h7); linarith
  change e.prefixTo t = e'.prefixTo t
  rw [h2, ← htt]

end IGBlueprint.P34
end P34_Curves
/-! ### The measure step: a variable which two independent copies read alike is a function -/

section P34_Measure
namespace IGBlueprint.P34
open IGBlueprint MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal

/-- The point carrying more than half of the law of `F` under `κ a`, read through the reals. -/
theorem exists_atom_reader {α β γ : Type*} [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]
    [StandardBorelSpace γ] [Nonempty γ] (κ : Kernel α β) [IsMarkovKernel κ] {F : β → γ}
    (hF : Measurable F) : ∃ g : α → γ, Measurable g ∧
      ∀ a c, (1 / 2 : ℝ≥0∞) < κ a {y | F y = c} → g a = c := by
  classical
  obtain ⟨j, hj⟩ := exists_measurableEmbedding_real γ
  obtain ⟨i, hi, hij⟩ := hj.exists_measurable_extend (g := id) measurable_id fun _ => ‹Nonempty γ›
  have hm : ∀ q : ℚ, Measurable fun a => κ a {y | j (F y) ≤ q} := fun q =>
    κ.measurable_coe (measurableSet_le (hj.measurable.comp hF) measurable_const)
  set r : α → EReal := fun a =>
    ⨅ q : ℚ, if (1 / 2 : ℝ≥0∞) < κ a {y | j (F y) ≤ q} then ((q : ℝ) : EReal) else ⊤ with hr
  have hrm : Measurable r := by
    refine Measurable.iInf fun q => Measurable.ite ?_ measurable_const measurable_const
    exact measurableSet_lt measurable_const (hm q)
  refine ⟨fun a => i (r a).toReal, hi.comp (measurable_ereal_toReal.comp hrm), fun a c hc => ?_⟩
  have key : r a = (j c : EReal) := by
    refine le_antisymm ?_ (le_iInf fun q => ?_)
    · refine le_of_forall_gt_imp_ge_of_dense fun z hz => ?_
      obtain ⟨q, h1, h2⟩ := EReal.exists_rat_btwn_of_lt hz
      have h3 : j c ≤ (q : ℝ) := (EReal.coe_lt_coe_iff.1 h1).le
      refine (iInf_le _ q).trans ?_
      rw [ite_cond_eq_true]
      · exact h2.le
      · refine eq_true (hc.trans_le (measure_mono fun y hy => ?_))
        change j (F y) ≤ q
        rw [show F y = c from hy]; exact h3
    · split_ifs with h
      · refine EReal.coe_le_coe_iff.2 (le_of_not_gt fun hlt => ?_)
        have hd : Disjoint {y | j (F y) ≤ q} {y | F y = c} := by
          refine disjoint_left.2 fun y h1 h2 => ?_
          change j (F y) ≤ q at h1
          rw [show F y = c from h2] at h1
          exact absurd (h1.trans_lt hlt) (lt_irrefl _)
        have h4 := measure_union (μ := κ a) hd (hF (measurableSet_singleton c))
        have h5 : κ a ({y | j (F y) ≤ q} ∪ {y | F y = c}) ≤ 1 := prob_le_one
        have h6 := ENNReal.add_lt_add h hc
        rw [ENNReal.add_halves] at h6
        rw [h4] at h5
        exact absurd (h6.trans_le h5) (lt_irrefl _)
      · exact le_top
  show i (r a).toReal = c
  rw [key, EReal.toReal_coe]
  exact congrFun hij c

/-- If two independent draws of `y` eventually give the same values, then most draws agree with `y`. -/
theorem eventually_majority {β γ : Type*} [MeasurableSpace β] [MeasurableSpace γ]
    [MeasurableSingletonClass γ] {m : Measure β} [IsProbabilityMeasure m] {F : ℕ → β → γ}
    {y : β} (h : ∀ᵐ y' ∂m, ∀ᶠ l in atTop, F l y' = F l y) :
    ∀ᶠ l in atTop, (1 / 2 : ℝ≥0∞) < m {y' | F l y' = F l y} := by
  set A : ℕ → Set β := fun L => {y' | ∀ l ≥ L, F l y' = F l y} with hA
  have hmono : Monotone A := fun L L' hL y' hy l hl => hy l (hL.trans hl)
  have hU : m (⋃ L, A L) = 1 := by
    have h1 : ∀ᵐ y' ∂m, y' ∈ ⋃ L, A L := by
      filter_upwards [h] with y' hy
      obtain ⟨L, hL⟩ := eventually_atTop.1 hy
      exact mem_iUnion.2 ⟨L, hL⟩
    refine le_antisymm prob_le_one ?_
    rw [← measure_univ (μ := m)]
    exact measure_mono_ae (h1.mono fun y' hy _ => hy)
  have h2 : (1 / 2 : ℝ≥0∞) < m (⋃ L, A L) := by
    rw [hU]; exact ENNReal.half_lt_self one_ne_zero ENNReal.one_ne_top
  rw [hmono.measure_iUnion, lt_iSup_iff] at h2
  obtain ⟨L, hL⟩ := h2
  filter_upwards [eventually_ge_atTop L] with l hl
  exact hL.trans_le (measure_mono fun y' hy => hy l hl)

end IGBlueprint.P34
end P34_Measure

/-! ### Facts on experiments -/

section P34_Final
namespace IGBlueprint.P34
open IGBlueprint IGBlueprint.Lib MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable CurveMeas.sph_borel
attribute [-instance] IGBlueprint.curveTopology

theorem measurable_invertedReverse : Measurable invertedReverse :=
  ((N17_2Chart.continuous_mapCurve Lib.SphereTopology.continuous_invert).comp
    N17_2Rev.continuous_rev).measurable

theorem proper_inv {A : Curve} (hA : A ∈ properCurves) : invertedReverse A ∈ properCurves := by
  have h1 : invertedReverse A = Curve.ofFun (revF A.run) :=
    (congrArg _ (N62_7Fin.ofFun_run A).symm).trans (invertedReverse_ofFun (run_cont A))
  have hc := revF_cont (run_cont A)
  refine ⟨?_, ?_, ?_⟩
  · rw [h1, start_ofFun hc]
    unfold revF
    rw [sub_zero, show A.run 1 = pole from hA.2.1]
    rfl
  · rw [h1, finish_ofFun hc]
    unfold revF
    rw [sub_self, show A.run 0 = pt 0 from hA.1]
    change (if (0 : ℂ) = 0 then pole else pt (0 : ℂ)⁻¹) = pole
    simp only [↓reduceIte]
  · rw [h1]
    refine disjoint_left.2 ?_
    rintro q ⟨u, hu, rfl⟩ hq
    obtain ⟨φ, hφ⟩ := N62_7Fin.exists_clocked (F := revF A.run) hc
    obtain ⟨v, hv, hvu⟩ := hφ.surj (show u ∈ Icc (0 : ℝ) 1 from ⟨hu.1.le, hu.2.le⟩)
    have hv0 : 0 < v := by
      refine lt_of_le_of_ne hv.1 fun h => ?_
      rw [← h, hφ.zero] at hvu
      exact hu.1.ne hvu
    have hv1 : v < 1 := by
      refine lt_of_le_of_ne hv.2 fun h => ?_
      rw [h, hφ.one] at hvu
      exact hu.2.ne' hvu
    have hr : (Curve.ofFun (revF A.run)).run u = invert (A.run (1 - v)) := by
      rw [← hvu]
      exact hφ.run v hv
    have hm : A.run (1 - v) ∈ A.openTrace := ⟨1 - v, ⟨by linarith, by linarith⟩, rfl⟩
    refine disjoint_left.1 hA.2.2 hm ?_
    rcases hq with hq | hq
    · exact Or.inr ((invert_eq_zero_iff _).1 (hr.symm.trans hq))
    · refine Or.inl ?_
      have h2 : invert (A.run (1 - v)) = pole := hr.symm.trans hq
      have h3 := congrArg invert h2
      rwa [Lib.SphereTopology.invert_invert] at h3

theorem firstTime_mem (c : Curve) (A : Set Sph) : c.firstTime A ∈ unitInterval := by
  have hb : BddBelow (insert (1 : ℝ) {t ∈ unitInterval | c.run t ∈ A}) := by
    refine ⟨0, fun x hx => ?_⟩
    rcases hx with rfl | hx
    · exact zero_le_one
    · exact hx.1.1
  refine ⟨le_csInf (insert_nonempty _ _) fun x hx => ?_, csInf_le hb (mem_insert _ _)⟩
  rcases hx with rfl | hx
  · exact zero_le_one
  · exact hx.1.1

theorem run_firstTime (c : Curve) (x : Sph) (h : c.run 1 = x ∨ c.firstTime {x} < 1) :
    c.run (c.firstTime {x}) = x := by
  set S : Set ℝ := insert 1 {t ∈ unitInterval | c.run t ∈ ({x} : Set Sph)} with hS
  have hcl : IsClosed S := by
    refine isClosed_singleton.union (isClosed_Icc.inter
      (isClosed_singleton.preimage (N17_2Window.continuous_run c)))
  have hb : BddBelow S := by
    refine ⟨0, fun y hy => ?_⟩
    rcases hy with rfl | hy
    · exact zero_le_one
    · exact hy.1.1
  have hm : sInf S ∈ S := hcl.csInf_mem (insert_nonempty _ _) hb
  change c.run (sInf S) = x
  rcases hm with h1 | h1
  · rcases h with h | h
    · rw [h1]; exact h
    · exact absurd h1 (ne_of_lt h)
  · exact h1.2

/-- The observed line up to the pole, inverted and reversed. -/
def lineG (M : OuterObservation) : Curve :=
  invertedReverse (M.paths.1.part 0 (M.paths.1.firstTime {pole}))

theorem measurable_paths : Measurable fun M : OuterObservation => M.paths :=
  (comap_measurable fun M : OuterObservation =>
    (M.paths, M.receiverEnds, M.jumps, M.offsets, M.seeds, M.spots)).fst

theorem measurable_tauP : Measurable fun M : OuterObservation => M.paths.1.firstTime {pole} := by
  have h1 : Measurable fun M : OuterObservation => (M.paths.1, pole) :=
    measurable_paths.fst.prodMk measurable_const
  have h := N14_1.measurable_firstTime_point.comp h1
  exact h

theorem measurable_lineG : Measurable lineG := by
  have h1 : Measurable fun M : OuterObservation => M.paths.1 := measurable_paths.fst
  have h3 := CurveMeas.measurable_part.comp
    (h1.prodMk ((measurable_const (a := (0 : ℝ))).prodMk measurable_tauP))
  have h4 := measurable_invertedReverse.comp h3
  exact h4

def trialT (x : OuterTrial) := (x.observation, x.data, x.auxiliary, x.crossing, x.full, x.field, x.test)

theorem measurable_trial_observation : Measurable fun x : OuterTrial => x.observation :=
  (comap_measurable trialT).fst

theorem measurable_trial_full : Measurable fun x : OuterTrial => x.full :=
  (comap_measurable trialT).snd.snd.snd.snd.fst

theorem measurable_trial_test : Measurable fun x : OuterTrial => x.test :=
  (comap_measurable trialT).snd.snd.snd.snd.snd.snd

/-- On success the two inverted curves have a common initial piece. -/
theorem share_of_success {x : OuterTrial} (hs : x.success)
    (hend : x.observation.paths.1.firstTime {(x.crossing.1.map (x.data.logPoint ∘ value)).finish} <
      x.observation.paths.1.firstTime {pole}) :
    ∃ u ∈ Ioc (0 : ℝ) 1, ∃ v ∈ Ioc (0 : ℝ) 1,
      (invertedReverse x.full.1).part 0 u = (lineG x.observation).part 0 v := by
  set A := x.crossing.1.map (x.data.logPoint ∘ value) with hA
  set Y := x.observation.paths.1 with hY
  have hfin : Y.run 1 = pole := by
    have h : x.data.outer.paths.1.finish = pole := hs.2.1.1.1
    rw [← hs.1] at h
    exact h
  have hC : A.join (Y.between A.finish pole) = x.full.1.after (x.full.1.through {A.start}) :=
    hs.2.2.2.2.2.2.2.2.2.2.1
  have hex : ∃ c : Curve, ∃ t ∈ unitInterval, x.full.1.part 0 t = x.full.1.through {A.start} ∧
      x.full.1.part t 1 = c :=
    ⟨_, _, firstTime_mem _ _, rfl, rfl⟩
  have haft : ∃ t ∈ unitInterval, x.full.1.part 0 t = x.full.1.through {A.start} ∧
      x.full.1.part t 1 = x.full.1.after (x.full.1.through {A.start}) := Classical.epsilon_spec hex
  obtain ⟨t, ht, -, h1⟩ := haft
  have hp : Y.run (Y.firstTime {pole}) = pole := run_firstTime Y pole (Or.inl hfin)
  have hτp := (firstTime_mem Y {pole}).2
  have ha : Y.run (Y.firstTime {A.finish}) = A.finish :=
    run_firstTime Y _ (Or.inr (hend.trans_le hτp))
  have hne : A.finish ≠ pole := by
    intro h
    rw [h] at hend
    exact lt_irrefl _ hend
  exact share_of_tail (firstTime_mem Y {A.finish}).1 hend hτp hp ha hne ht (h1.trans hC.symm)

/-- Two curves with a common initial piece with the same third curve have the same early prefixes. -/
theorem early_prefix_of_share {B B' G : Curve} (hB : B ∈ properCurves) (hB' : B' ∈ properCurves)
    (h : stubGeometry B) (h' : stubGeometry B')
    (hs : ∃ u ∈ Ioc (0 : ℝ) 1, ∃ v ∈ Ioc (0 : ℝ) 1, B.part 0 u = G.part 0 v)
    (hs' : ∃ u ∈ Ioc (0 : ℝ) 1, ∃ v ∈ Ioc (0 : ℝ) 1, B'.part 0 u = G.part 0 v) :
    ∀ᶠ s in atBot, orderedPrefix B s = orderedPrefix B' s := by
  obtain ⟨u, hu, v, hv, e⟩ := hs
  obtain ⟨u', hu', v', hv', e'⟩ := hs'
  set w := min v v' with hw
  have hw0 : 0 < w := lt_min hv.1 hv'.1
  have key : ∀ (C : Curve) (a b : ℝ), a ∈ Ioc (0 : ℝ) 1 → b ∈ Ioc (0 : ℝ) 1 → w ≤ b →
      C.part 0 a = G.part 0 b → a * (w / b) ∈ Ioc (0 : ℝ) 1 ∧ C.part 0 (a * (w / b)) = G.part 0 w := by
    intro C a b ha hb hwb he
    have hx : w / b ∈ unitInterval := ⟨(div_pos hw0 hb.1).le, (div_le_one hb.1).2 hwb⟩
    refine ⟨⟨mul_pos ha.1 (div_pos hw0 hb.1), mul_le_one₀ ha.2 hx.1 hx.2⟩, ?_⟩
    rw [← N1_1.part_part C ⟨ha.1.le, ha.2⟩ hx, he, N1_1.part_part G ⟨hb.1.le, hb.2⟩ hx,
      mul_div_cancel₀ _ hb.1.ne']
  obtain ⟨k1, k2⟩ := key B u v hu hv (min_le_left _ _) e
  obtain ⟨k3, k4⟩ := key B' u' v' hu' hv' (min_le_right _ _) e'
  exact early_prefix hB hB' h h' k1 k3 (k2.trans k4.symm)

def shareSet : Set (Curve × Curve) :=
  {q | ∃ u ∈ Ioc (0 : ℝ) 1, ∃ v ∈ Ioc (0 : ℝ) 1, q.2.part 0 u = q.1.part 0 v}

theorem analytic_shareSet : AnalyticSet shareSet := by
  set W : Set ((Curve × Curve) × (ℝ × ℝ)) := {z | z.2.1 ∈ Ioc (0 : ℝ) 1 ∧ z.2.2 ∈ Ioc (0 : ℝ) 1 ∧
    z.1.2.part 0 z.2.1 = z.1.1.part 0 z.2.2} with hW
  have hm : MeasurableSet W := by
    refine (measurable_snd.fst measurableSet_Ioc).inter
      ((measurable_snd.snd measurableSet_Ioc).inter (measurableSet_eq_fun ?_ ?_))
    · exact CurveMeas.measurable_part.comp
        (measurable_fst.snd.prodMk (measurable_const.prodMk measurable_snd.fst))
    · exact CurveMeas.measurable_part.comp
        (measurable_fst.fst.prodMk (measurable_const.prodMk measurable_snd.snd))
  have h : shareSet = Prod.fst '' W := by
    ext q
    constructor
    · rintro ⟨u, hu, v, hv, e⟩
      exact ⟨(q, u, v), ⟨hu, hv, e⟩, rfl⟩
    · rintro ⟨⟨q', u, v⟩, ⟨hu, hv, e⟩, rfl⟩
      exact ⟨u, hu, v, hv, e⟩
  rw [h]
  exact hm.analyticSet.image_of_continuous continuous_fst

end IGBlueprint.P34
end P34_Final
