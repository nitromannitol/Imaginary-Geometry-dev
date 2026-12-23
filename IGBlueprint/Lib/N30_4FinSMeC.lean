import IGBlueprint.Lib.N30_4FinSMeA
import IGBlueprint.Lib.N30_4FinSMeB
import IGBlueprint.Lib.N24_1FinCrv
import IGBlueprint.S73ChangesData

/-!
# Node 30.4, starts: the first piece in the chart of the tip is measurable

`Rr e s`: the ray `e` is regular at the time `s`, and its inward radial chain from the time `s` is
generated at all times.  For such rays the exit time `Opening.time` and the piece `Opening.cut` in the
opening at the tip are measurable functions of the ray and the time (`measurable_time`,
`measurable_cut`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped NNReal Real

namespace IGBlueprint.Lib.N30_4FinSMe

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.PlaneTurn IGBlueprint.Lib.N24_1Fin

/-- Regular rays at the time `s`. -/
structure Rr (e : PlaneRay) (s : ℝ) : Prop where
  cont : e ∈ N20_0.planeCont
  lim : Tendsto e.η atBot (𝓝 0)
  X_mem : e.X s ∈ Icc 0 fullTurn
  tip : e.atTip s
  valid : (e.inward s).valid

/-! ### The opening read at the angle of the inward chain -/

/-- The opening at the tip with the angle normalized as in the inward chain. -/
def ow (e : PlaneRay) (p : Seed) (s R : ℝ) : Opening :=
  before (e.w s) (e.v s) p.ρ (tz e s) R (tx e p s R)

theorem cis_w (e : PlaneRay) (s : ℝ) : cis (e.w s) = cis (-e.U s) := by
  have h : ∀ x : ℝ, cis (-x) = (cis x)⁻¹ := fun x => by
    unfold cis; push_cast; rw [neg_mul, Complex.exp_neg]
  show cis (-fracTurn (e.U s)) = _
  rw [h, h, N24_5Scale.cis_fracTurn]

theorem pole_ow (e : PlaneRay) (p : Seed) (s R : ℝ) : (ow e p s R).poleImage = (e.tipChart p s R).poleImage := by
  show cis (e.w s) * star (tz e s) / tz e s = cis (-e.U s) * star (tz e s) / tz e s
  rw [cis_w]

theorem inv_ow (e : PlaneRay) (p : Seed) (s R : ℝ) : (ow e p s R).inv = (e.tipChart p s R).inv := by
  funext v; unfold Opening.inv; rw [pole_ow]; rfl

theorem time_ow (e : PlaneRay) (p : Seed) (s R : ℝ) (r : Radial) :
    (ow e p s R).time r = (e.tipChart p s R).time r := by
  unfold Opening.time; rw [inv_ow]; rfl

theorem reg_ow {e : PlaneRay} {s : ℝ} (h : Rr e s) (p : Seed) (R : ℝ) : Reg (ow e p s R) (e.inward s) := by
  refine ⟨h.valid, rfl, ?_, ?_⟩
  · exact continuous_const.sub (((h.cont.1.1.comp (continuous_const.add NNReal.continuous_coe))).sub continuous_const)
  · show e.w s - (e.U (s + ((0 : ℝ≥0) : ℝ)) - e.U s) = e.w s
    simp

/-- **The exit from the cap.** -/
theorem exit_tip {e : PlaneRay} {s : ℝ} (h : Rr e s) (p : Seed) {R : ℝ} (hR : 0 < R) (hR' : 8 * R < 1) :
    let o := e.tipChart p s R
    0 < o.time (e.inward s) ∧ (∀ t < o.time (e.inward s), ‖o.inv ((e.inward s).tip t)‖ < R) ∧
      ‖o.inv ((e.inward s).tip (o.time (e.inward s)))‖ = R ∧
      ∀ t ≤ o.time (e.inward s), (e.inward s).tip t ≠ o.poleImage := by
  have h1 := (reg_ow h p R).exit_spec (by show 8 * R < (tz e s).im; rw [tz_im]; exact hR') hR
  rw [time_ow, inv_ow, pole_ow] at h1
  exact h1

/-! ### The level function -/

/-- Negative inside the cap, positive outside and at the pole. -/
def lev (o : Opening) (v : ℂ) : ℝ := ‖v * star o.z - o.poleImage * o.z‖ - o.R * ‖v - o.poleImage‖

theorem lev_neg {o : Opening} {v : ℂ} (hv : v ≠ o.poleImage) : lev o v < 0 ↔ ‖o.inv v‖ < o.R := by
  have h : 0 < ‖v - o.poleImage‖ := norm_pos_iff.2 (sub_ne_zero.2 hv)
  unfold lev Opening.inv
  rw [norm_div, div_lt_iff₀ h, sub_neg]

theorem time_le_iff {e : PlaneRay} {s : ℝ} (h : Rr e s) (p : Seed) {R : ℝ} (hR : 0 < R) (hR' : 8 * R < 1) (a : ℝ≥0) :
    (e.tipChart p s R).time (e.inward s) ≤ a ↔ ∃ t ≤ a, 0 ≤ lev (e.tipChart p s R) ((e.inward s).tip t) := by
  obtain ⟨h1, h2, h3, h4⟩ := exit_tip h p hR hR'
  constructor
  · intro ha
    refine ⟨_, ha, not_lt.1 fun hl => ?_⟩
    rw [lev_neg (h4 _ le_rfl), h3] at hl
    exact lt_irrefl _ hl
  · rintro ⟨t, ht, hl⟩
    by_contra ha
    have hlt := ht.trans_lt (not_le.1 ha)
    exact absurd ((lev_neg (h4 t hlt.le)).2 (h2 t hlt)) (not_lt.2 hl)

/-- A closed condition on a compact interval of times is read from countably many times. -/
theorem exists_le_iff {f : ℝ≥0 → ℝ} (hf : Continuous f) (a : ℝ≥0) :
    (∃ t ≤ a, 0 ≤ f t) ↔ ∀ n : ℕ, ∃ k : ℕ, -(1 / ((n : ℝ) + 1)) < f (min (TopologicalSpace.denseSeq ℝ≥0 k) a) := by
  constructor
  · rintro ⟨t, ht, h⟩ n
    have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    have ho : IsOpen {t | -(1 / ((n : ℝ) + 1)) < f (min t a)} :=
      isOpen_lt continuous_const (hf.comp (continuous_id.min continuous_const))
    obtain ⟨_, h1, ⟨k, rfl⟩⟩ := (TopologicalSpace.denseRange_denseSeq ℝ≥0).inter_open_nonempty _ ho
      ⟨t, by show _ < f (min t a); rw [min_eq_left ht]; linarith⟩
    exact ⟨k, h1⟩
  · intro h
    obtain ⟨t, ht, hm⟩ := (isCompact_Icc (a := (0 : ℝ≥0)) (b := a)).exists_isMaxOn ⟨0, le_rfl, zero_le⟩ hf.continuousOn
    refine ⟨t, ht.2, ?_⟩
    have h1 : ∀ n : ℕ, -(1 / ((n : ℝ) + 1)) ≤ f t := fun n => by
      obtain ⟨k, hk⟩ := h n
      exact hk.le.trans (hm ⟨zero_le, min_le_right _ _⟩)
    have h2 : Tendsto (fun n : ℕ => -(1 / ((n : ℝ) + 1))) atTop (𝓝 (-0)) :=
      tendsto_one_div_add_atTop_nhds_zero_nat.neg
    rw [neg_zero] at h2
    exact le_of_tendsto' h2 h1

theorem continuous_lev (p : Seed) {e : PlaneRay} {s : ℝ} (h : Rr e s) (R : ℝ) :
    Continuous fun t => lev (e.tipChart p s R) ((e.inward s).tip t) := by
  have hc : Continuous (e.inward s).tip := (reg_ow h p 0).tip_cont
  unfold lev
  exact ((hc.mul continuous_const).sub continuous_const).norm.sub ((hc.sub continuous_const).norm.const_mul _)

theorem continuous_piece (p : Seed) {e : PlaneRay} {s : ℝ} (h : Rr e s) {R : ℝ} (hR : 0 < R) (hR' : 8 * R < 1) :
    let o := e.tipChart p s R
    Continuous fun u : unitInterval => pt (o.inv ((e.inward s).tip ((o.time (e.inward s) : ℝ) * u).toNNReal)) := by
  intro o
  refine (OnePoint.continuous_coe (X := ℂ)).comp (continuous_iff_continuousAt.2 fun u => ?_)
  have hc : Continuous fun u : unitInterval => ((o.time (e.inward s) : ℝ) * u).toNNReal :=
    continuous_real_toNNReal.comp (continuous_const.mul continuous_subtype_val)
  have hle : ((o.time (e.inward s) : ℝ) * u).toNNReal ≤ o.time (e.inward s) :=
    Real.toNNReal_le_iff_le_coe.2 (mul_le_of_le_one_right (o.time _).coe_nonneg u.2.2)
  have hne := (exit_tip h p hR hR').2.2.2 _ hle
  have ht : Continuous (e.inward s).tip := (reg_ow h p 0).tip_cont
  have h1 : ContinuousAt (fun t => o.inv ((e.inward s).tip t)) ((o.time (e.inward s) : ℝ) * u).toNNReal := by
    unfold Opening.inv
    exact ((ht.continuousAt.mul continuousAt_const).sub continuousAt_const).div
      (ht.continuousAt.sub continuousAt_const) (sub_ne_zero.2 hne)
  exact ContinuousAt.comp (f := fun u : unitInterval => ((o.time (e.inward s) : ℝ) * u).toNNReal) h1 hc.continuousAt

/-! ### Measurability -/

variable {Ω : Type} [MeasurableSpace Ω] {e : Ω → PlaneRay} {s : Ω → ℝ} (p : Seed)

section Meas

variable (he : Measurable e) (hs : Measurable s) (hr : ∀ ω, Rr (e ω) (s ω))
include he hs hr

omit he hs hr in
theorem measurable_rand {f : ℝ≥0 → Ω → ℂ} (hc : ∀ ω, Continuous fun t => f t ω) (hm : ∀ t, Measurable (f t))
    {T : Ω → ℝ≥0} (hT : Measurable T) : Measurable fun ω => f (T ω) ω :=
  (measurable_uncurry_of_continuous_of_measurable hc hm).comp (hT.prodMk measurable_id)

theorem measurable_tip_at {T : Ω → ℝ≥0} (hT : Measurable T) :
    Measurable fun ω => ((e ω).inward (s ω)).tip (T ω) := by
  have hi := N20_0.measurable_inward_of_cont he (fun ω => (hr ω).cont) hs
  refine measurable_rand (f := fun t ω => ((e ω).inward (s ω)).tip t)
    (fun ω => (reg_ow (hr ω) default 0).tip_cont) (fun t => ?_) hT
  have h2 : (fun ω => ((e ω).inward (s ω)).tip t) = fun ω => N20_1T.tipM t ((e ω).inward (s ω)).W :=
    funext fun ω => ((reg_ow (hr ω) default 0).tipM_eq' t).symm
  rw [h2]
  exact (N20_1T.measurable_tipM t).comp (N20_1T.measurable_W.comp hi)

theorem measurable_angles : Measurable (fun ω => (e ω).U (s ω)) ∧ Measurable fun ω => (e ω).X (s ω) :=
  ⟨(N20_0.measurable_planeEval he (fun ω => (hr ω).cont) hs).1,
    (N20_0.measurable_planeEval he (fun ω => (hr ω).cont) hs).2.1⟩

theorem measurable_lev (R : ℝ) (t : ℝ≥0) :
    Measurable fun ω => lev ((e ω).tipChart p (s ω) R) (((e ω).inward (s ω)).tip t) := by
  obtain ⟨hU, hX⟩ := measurable_angles he hs hr
  have hv := measurable_tip_at he hs hr (T := fun _ => t) measurable_const
  have hP := measurable_pole p R hU hX
  exact (((hv.mul (measurable_of_tz hU hX star)).sub (hP.mul (measurable_of_tz hU hX id))).norm).sub
    ((hv.sub hP).norm.const_mul R)

theorem measurable_time {R : ℝ} (hR : 0 < R) (hR' : 8 * R < 1) :
    Measurable fun ω => ((e ω).tipChart p (s ω) R).time ((e ω).inward (s ω)) := by
  refine measurable_of_Iic fun a => ?_
  have h : (fun ω => ((e ω).tipChart p (s ω) R).time ((e ω).inward (s ω))) ⁻¹' Iic a =
      ⋂ n : ℕ, ⋃ k : ℕ, {ω | -(1 / ((n : ℝ) + 1)) <
        lev ((e ω).tipChart p (s ω) R) (((e ω).inward (s ω)).tip (min (TopologicalSpace.denseSeq ℝ≥0 k) a))} := by
    ext ω
    simp only [mem_preimage, mem_Iic, mem_iInter, mem_iUnion, mem_ofPred_eq]
    rw [time_le_iff (hr ω) p hR hR', exists_le_iff (continuous_lev p (hr ω) R)]
  rw [h]
  exact MeasurableSet.iInter fun n => MeasurableSet.iUnion fun k =>
    measurableSet_lt measurable_const (measurable_lev p he hs hr R _)

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable PathMeasurable.sph_borel

attribute [-instance] curveTopology in
theorem measurable_cut {R : ℝ} (hR : 0 < R) (hR' : 8 * R < 1) :
    Measurable fun ω => ((e ω).tipChart p (s ω) R).cut ((e ω).inward (s ω)) := by
  obtain ⟨hU, hX⟩ := measurable_angles he hs hr
  let Q : Ω → RawCurve := fun ω => ⟨_, continuous_piece p (hr ω) hR hR'⟩
  have hQ : Measurable Q := ContinuousMap.measurable_iff_eval.2 fun u => by
    refine PathMeasurable.measurable_pt.comp (measurable_inv p R hU hX (measurable_tip_at he hs hr ?_))
    exact ((measurable_coe_nnreal_real.comp (measurable_time p he hs hr hR hR')).mul_const _).real_toNNReal
  have h : (fun ω => ((e ω).tipChart p (s ω) R).cut ((e ω).inward (s ω))) = fun ω => Curve.ofRaw (Q ω) :=
    funext fun ω => N1_2.ofFun_eq_ofRaw fun u => rfl
  rw [h]
  exact CurveBorel.continuous_ofRaw.measurable.comp hQ

end Meas

end IGBlueprint.Lib.N30_4FinSMe
