import IGBlueprint.Lib.N72_8FinDrcMea

/-!
# Node 72.8, `PastChart`: the half-plane field against the field of a sheet, modulo the period

`pin_ac`: the half-plane field on `uB`, read modulo the period, is absolutely continuous against the field of a sheet on a disc, read modulo the period.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N72_8Fin.Drc

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N29_1 (sheetWin sheetAt sheetAt_over)
open IGBlueprint.Lib.N72_3Fin (Fit hK0)
open IGBlueprint.Lib.N72_4Fin
open IGBlueprint.Lib.N72_8Fin.Dry
open LQGMetric (ZBAdmissible)

theorem uB_ne : (points (win uB)).Nonempty := by
  rw [show points (win uB) = uB from Rid.ball_pts _ _]; exact ⟨_, mem_ball_self one_pos⟩

/-- The reading modulo the period on `uB`. -/
def pn (p : ConeProfile) : Fld (win uB) → Fld (win uB) := (Gauge.turns (srcP p).r).pin

theorem to_diff (j : Dsc) : Differentiable ℂ j.to := by unfold Dsc.to; fun_prop

theorem to_inj {j : Dsc} (hj : j.ok) : Function.Injective j.to := fun v w h => by rw [← back_to hj v, ← back_to hj w, h]

theorem to_image {j : Dsc} (hj : j.ok) (R : ℝ) : j.to '' ball (2 * Complex.I) R = ball j.2.1 (j.2.2 * R) := by
  have hr0 := hj.1
  have hr0' : (j.2.2 : ℂ) ≠ 0 := by exact_mod_cast hr0.ne'
  ext y; constructor
  · rintro ⟨w, hw, rfl⟩
    unfold Dsc.to
    rw [mem_ball_iff_norm, add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0.le]
    exact mul_lt_mul_of_pos_left (mem_ball_iff_norm.1 hw) hr0
  · intro hy
    refine ⟨j.back y, ?_, by unfold Dsc.to Dsc.back; field_simp; ring⟩
    unfold Dsc.back
    rw [mem_ball_iff_norm, add_sub_cancel_right, norm_div, Complex.norm_real, Real.norm_of_nonneg hr0.le, div_lt_iff₀ hr0, mul_comm]
    exact mem_ball_iff_norm.1 hy

theorem ball_two_H {R : ℝ} (hR : R ≤ 2) : ball (2 * Complex.I) R ⊆ H := fun w hw => by
  have k1 : |(w - 2 * Complex.I).im| < 2 := ((Complex.abs_im_le_norm _).trans_lt (mem_ball_iff_norm.1 hw)).trans_le hR
  have k2 : (w - 2 * Complex.I).im = w.im - 2 := by simp
  rw [k2] at k1; show 0 < w.im; linarith [(abs_lt.1 k1).1]

/-- **The half-plane field against the field of a sheet, modulo the period.** -/
theorem pin_ac {p : ConeProfile} (hp : Fit p) {j : Dsc} (hj : j.ok) {b : Steps} (hb : b.valid) :
    (b.law.map (restrictField (win uB))).map (pn p) ≪ ((wpField (srcP p).r).map (sfl p j)).map (pn p) := by
  obtain ⟨-, -, -, hs, -⟩ := src_facts hp
  have hg : (srcP p).good := hs.2.2.1
  have hr : 0 < (srcP p).r := N21_2.seed_r_pos hg
  obtain ⟨r₁, h1, h1', h2⟩ := exists_bigger hj.1 (sheetWin j.1.1).isOpen hj.2 (R := 2 * j.2.2) (by linarith [hj.1])
  have hr0 := hj.1
  have hq : 1 < r₁ / j.2.2 := (one_lt_div hr0).2 h1
  have hq2 : r₁ / j.2.2 < 2 := (div_lt_iff₀ hr0).2 h1'
  have e1 : j.to '' ball (2 * Complex.I) (r₁ / j.2.2) = ball j.2.1 r₁ := by rw [to_image hj, mul_div_cancel₀ _ hr0.ne']
  have e2 : j.to '' ball (2 * Complex.I) 1 = ball j.2.1 j.2.2 := by rw [to_image hj, mul_one]
  have key := chart_law_rev hb one_pos hq (ball_two_H hq2.le) (f := j.to) (a := fun _ => -chi (dual p.K) * 0) (to_diff j).differentiableOn (to_inj hj).injOn (by rw [e1]; exact isBounded_ball)
    (fun _ _ => InnerProductSpace.harmonicAt_const _)
  rw [e1, e2] at key
  set W := win (ball j.2.1 r₁) with hW
  set V := win (ball j.2.1 j.2.2) with hV
  have p0 : ∀ c r, points (win (ball c r)) = ball c r := Rid.ball_pts
  have hle : W ≤ sheetWin j.1.1 := by show points _ ⊆ points _; rw [p0]; exact h2
  have hle' : V ≤ W := by show points _ ⊆ points _; rw [p0, p0]; exact ball_subset_ball h1.le
  have hcl : closure (points V) = closedBall j.2.1 j.2.2 := by rw [p0]; exact closure_ball _ hr0.ne'
  have hcp : IsCompact (closure (points V)) := by rw [hcl]; exact isCompact_closedBall _ _
  have hin : closure (points V) ⊆ points W := by rw [hcl, p0]; exact closedBall_subset_ball h1
  have hWn : (points W).Nonempty := by rw [p0]; exact ⟨_, mem_ball_self (hr0.trans h1)⟩
  have hVn : (points V).Nonempty := by rw [p0]; exact ⟨_, mem_ball_self hr0⟩
  have hWa : ZBAdmissible W := LQGMetric.zbAdmissible_of_isBounded (by show Bornology.IsBounded (points _); rw [p0]; exact isBounded_ball)
  have mrep : Measurable (ModField.rep (U := ⊤) (r := (srcP p).r)) := N21_2.measurable_rep hr
  have hov := sheetAt_over j.1.1 j.1.2
  have hov' : (sheetAt j.1.1 j.1.2).over W := ⟨hov.1.mono hle, fun w hw => hov.2 w (hle hw)⟩
  have u0 : points (win uB) = uB := p0 _ _
  have tm : MapsTo j.to (points (win uB)) (points V) := by rw [u0, p0]; exact fun w hw => to_mem hj hw
  have dt := (to_diff j).differentiableOn (s := points (win uB))
  have it := (to_inj hj).injOn (s := points (win uB))
  set ins := (sheetAt j.1.1 j.1.2).insertion (srcP p) with hins
  set PP : Fld V → Fld (win uB) := pullAdd (win uB) j.to (fun _ => -chi (dual p.K) * 0) with hPP
  have mPP : Measurable PP := N25_6Fin.measurable_pull dt it tm continuousOn_const
  have mpn : Measurable (pn p) := N25_2Pin.measurable_pin_turns uB_ne hr
  have mV : Measurable ((Gauge.turns (srcP p).r).pin : Fld V → Fld V) := N25_2Pin.measurable_pin_turns hVn hr
  have mA : Measurable fun f : Fld V => f + regular V ins := N25_2.measurable_add_fld _
  set Q : Fld V → Fld (win uB) := fun h => pn p (PP (h + regular V ins)) with hQ
  have mQ : Measurable Q := mpn.comp (mPP.comp mA)
  -- the function does not see the period
  have hsh : ∀ h, Q ((Gauge.turns (srcP p).r).pin h) = Q h := fun h => by
    rw [N25_2Pin.pin_turns hVn hr]
    show pn p (PP (shift h _ + regular V ins)) = _
    have e3 : ∀ c, shift h c + regular V ins = shift (h + regular V ins) c := fun c => by unfold shift; exact add_right_comm _ _ _
    rw [e3, hPP, N21_2.pullAdd_shift_window dt it tm continuousOn_const]
    exact N25_2Pin.pin_turns_shift uB_ne hr _ _
  have a1 := (N28_2Fin.ref_add_equiv hWa hWn hcp hin (N28_2Fin.harmonic_insertion hov' (srcP p))).2
  have a2 : (b.law.map (restrictField (win uB))).map (pn p) ≪ ((gffLaw W 0).map (restrictField V)).map Q := by
    refine (key.map mpn).trans ?_
    have h3 := (a1.map mPP).map mpn
    rw [Measure.map_map mPP mA, Measure.map_map mpn (mPP.comp mA)] at h3
    exact h3
  have mR : Measurable (restrictField (U := W) V) := N25_2.measurable_restrictField hle'
  have mT : Measurable (restrictField (U := ⊤) V) := N25_2.measurable_restrictField le_top
  have a3 : ((gffLaw W 0).map (restrictField V)).map Q = ((Gauge.turns (srcP p).r).properLaw W 0 V).map Q := by
    show _ = ((gffLaw W 0).map fun T => (Gauge.turns (srcP p).r).pin (restrictField V T)).map Q
    have m1 : Measurable fun T : Fld W => (Gauge.turns (srcP p).r).pin (restrictField V T) := mV.comp mR
    rw [Measure.map_map mQ mR, Measure.map_map mQ m1]
    congr 1; funext T; exact (hsh _).symm
  have a4 := (N25_2.clause_one (g := .turns (srcP p).r) (show (Gauge.turns (srcP p).r).plane from hr) (V := V) ⟨hWn, hWa⟩
    (m := 0) (fun x _ => InnerProductSpace.harmonicAt_const 0) ⟨hcp, hin⟩).1.map mQ
  have a5 : ((Gauge.turns (srcP p).r).planeLaw V).map Q = ((wpField (srcP p).r).map (sfl p j)).map (pn p) := by
    show ((wpField (srcP p).r).map fun h => (Gauge.turns (srcP p).r).pin (restrictField V h.rep)).map Q = _
    have e4 : sfl p j = fun x => PP (restrictField V x.rep + regular V ins) := by
      funext x
      show coordField _ _ _ _ _ = pullAdd _ _ _ ((sheetAt j.1.1 j.1.2).field V (srcP p) x.rep)
      rw [← N28_2Fin.restrict_field (hle'.trans hle) le_top hov, N25_6Fin.pullAdd_restr dt it tm (hle'.trans hle) continuousOn_const]
      rfl
    have m1 : Measurable fun h : WPField (srcP p).r => (Gauge.turns (srcP p).r).pin (restrictField V h.rep) := mV.comp (mT.comp mrep)
    have m2 : Measurable fun x : WPField (srcP p).r => PP (restrictField V x.rep + regular V ins) := mPP.comp (mA.comp (mT.comp mrep))
    rw [Measure.map_map mQ m1, e4, Measure.map_map mpn m2]
    congr 1; funext x; exact hsh _
  rw [a3] at a2; rw [← a5]
  exact a2.trans a4

end IGBlueprint.Lib.N72_8Fin.Drc
