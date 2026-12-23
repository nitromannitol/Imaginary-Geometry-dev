import IGBlueprint.Lib.N72_8FinDryAsm
import IGBlueprint.Lib.N9_5FinField
import IGBlueprint.Lib.N25_6FinThe
import IGBlueprint.Lib.N28_2FinAC
import IGBlueprint.Lib.N43_3FinRsmLin
import IGBlueprint.Lib.N72_0FinStp
import IGBlueprint.Lib.N63_3Fin
import IGBlueprint.Lib.N29_12FinGrid

/-!
# Node 72.8, `DiskRay`: the two laws

`chart_law`: the field of a window, read in a chart on a ball, is absolutely continuous on a smaller ball against a half-plane field (conformal invariance and the Markov property).
`sheetAc`, `dflAc`: the two cases.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N72_8Fin.Dry

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N29_1 (sheetWin sheetAt sheetAt_over)
open IGBlueprint.Lib.N72_3Fin (Fit hK0)
open IGBlueprint.Lib.N72_4Fin
open LQGMetric (ZBAdmissible)

/-- A closed ball in an open set, in a larger ball. -/
theorem exists_bigger {c : ℂ} {r : ℝ} (hr : 0 < r) {U : Set ℂ} (hU : IsOpen U) (h : closedBall c r ⊆ U) {R : ℝ} (hR : r < R) : ∃ r₁, r < r₁ ∧ r₁ < R ∧ ball c r₁ ⊆ U := by
  obtain ⟨δ, hδ, h1⟩ := (isCompact_closedBall c r).exists_cthickening_subset_open hU h
  rw [cthickening_closedBall hδ.le hr.le] at h1
  refine ⟨min (δ + r) ((r + R) / 2), lt_min (by linarith) (by linarith), (min_le_right _ _).trans_lt (by linarith), ?_⟩
  exact (ball_subset_ball (min_le_left _ _)).trans (ball_subset_closedBall.trans h1)

/-- **The law in a chart.** -/
theorem chart_law {b : Steps} (hb : b.valid) {c : ℂ} {r r₁ : ℝ} (hr : 0 < r) (h1 : r < r₁) (hH : ball c r₁ ⊆ H) {f : ℂ → ℂ} {a : ℂ → ℝ} (hd : DifferentiableOn ℂ f (ball c r₁))
    (hi : InjOn f (ball c r₁)) (hbd : Bornology.IsBounded (f '' ball c r₁)) (ha : Harmonic (ball c r₁) a) :
    ((gffLaw (win (f '' ball c r₁)) 0).map (restrictField (win (f '' ball c r)))).map (pullAdd (win (ball c r)) f a) ≪ b.law.map (restrictField (win (ball c r))) := by
  have p0 : ∀ r, points (win (ball c r)) = ball c r := Rid.ball_pts c
  have hs : ball c r ⊆ ball c r₁ := ball_subset_ball h1.le
  have o1 : points (win (f '' ball c r₁)) = f '' ball c r₁ := (SmallGammaGeodesics.CC.isOpen_image_conf isOpen_ball hd hi).interior_eq
  have o2 : points (win (f '' ball c r)) = f '' ball c r := (SmallGammaGeodesics.CC.isOpen_image_conf isOpen_ball (hd.mono hs) (hi.mono hs)).interior_eq
  have ca : ContinuousOn a (ball c r₁) := N25_2.continuousOn_of_harmonic ha
  have le1 : win (ball c r) ≤ win (ball c r₁) := by show points _ ⊆ points _; rw [p0, p0]; exact hs
  have le2 : win (f '' ball c r) ≤ win (f '' ball c r₁) := by show points _ ⊆ points _; rw [o1, o2]; exact image_mono hs
  have le3 : win (ball c r₁) ≤ hWin := ball_le hH
  have adm1 : ZBAdmissible (win (ball c r₁)) := LQGMetric.zbAdmissible_of_subset_H le3
  have adm2 : ZBAdmissible (win (f '' ball c r₁)) := LQGMetric.zbAdmissible_of_isBounded (by show Bornology.IsBounded (points _); rw [o1]; exact hbd)
  have hcl : closure (points (win (ball c r))) = closedBall c r := by rw [p0]; exact closure_ball c hr.ne'
  have hcp : IsCompact (closure (points (win (ball c r)))) := by rw [hcl]; exact isCompact_closedBall c r
  have hin : closure (points (win (ball c r))) ⊆ points (win (ball c r₁)) := by rw [hcl, p0]; exact closedBall_subset_ball h1
  have hne : (points (win (ball c r₁))).Nonempty := by rw [p0]; exact ⟨c, mem_ball_self (hr.trans h1)⟩
  have mR := N25_2.measurable_restrictField le2
  have mP : Measurable (pullAdd (win (ball c r)) f a : Fld (win (f '' ball c r)) → _) := N25_6Fin.measurable_pull (by rw [p0]; exact hd.mono hs) (by rw [p0]; exact hi.mono hs)
    (by rw [p0, o2]; exact mapsTo_image _ _) (by rw [p0]; exact ca.mono hs)
  have mQ : Measurable (pullAdd (win (ball c r₁)) f a : Fld (win (f '' ball c r₁)) → _) := N25_6Fin.measurable_pull (by rw [p0]; exact hd) (by rw [p0]; exact hi)
    (by rw [p0, o1]; exact mapsTo_image _ _) (by rw [p0]; exact ca)
  have e : (pullAdd (win (ball c r)) f a : Fld (win (f '' ball c r)) → _) ∘ restrictField (win (f '' ball c r)) =
      restrictField (win (ball c r)) ∘ (pullAdd (win (ball c r₁)) f a : Fld (win (f '' ball c r₁)) → _) := by
    funext T
    refine (N25_6Fin.pullAdd_restr (by rw [p0]; exact hd.mono hs) (by rw [p0]; exact hi.mono hs) (by rw [p0, o2]; exact mapsTo_image _ _) le2 (by rw [p0]; exact ca.mono hs) T).trans ?_
    exact (N21_2.restrictField_pullAdd le1 (by rw [p0]; exact hd) (by rw [p0]; exact hi) (by rw [p0, o1]; exact mapsTo_image _ _) (by rw [p0]; exact ca) T).symm
  have hl : (gffLaw (win (f '' ball c r₁)) 0).map (pullAdd (win (ball c r₁)) f a) = gffLaw (win (ball c r₁)) a := by
    have h := N9_5Fin.pull_law (m := 0) (g := a) adm2 adm1 (f := f) (by show SupercriticalConformalCovariance.IsConformalBijection f (points _) (points _); rw [p0, o1]; exact ⟨hd, hi.bijOn_image⟩) continuousOn_const (by rw [p0]; exact ca)
    rw [h]; congr 1; funext x; simp
  rw [Measure.map_map mP mR, e, ← Measure.map_map (N25_2.measurable_restrictField le1) mQ, hl]
  have q1 := (N25_2.proper_equiv_ref adm1 (m := a) (by rw [p0]; exact ha) le_rfl hcp hin hne).1
  have q2 := (N25_2.proper_equiv_ref N7_1F.hWin_adm (m := b.mean) (by rw [N7_3Fin.points_hWin]; exact (N25_6Fin.mean_spec hb).1) le3 hcp hin hne).2
  exact q1.trans q2

/-- **`SheetAc`.** -/
theorem sheetAc : SheetAc := by
  intro p hp j hj b hb
  obtain ⟨-, -, -, hs, -⟩ := src_facts hp
  have hg : (srcP p).good := hs.2.2.1
  obtain ⟨r₁, h1, h1', h2⟩ := exists_bigger hj.1 (sheetWin j.1.1).isOpen hj.2 (R := 2 * j.2.2) (by linarith [hj.1])
  have hr0 := hj.1
  have hr0' : (j.2.2 : ℂ) ≠ 0 := by exact_mod_cast hr0.ne'
  have hq : 1 < r₁ / j.2.2 := (one_lt_div hr0).2 h1
  have hq2 : r₁ / j.2.2 < 2 := (div_lt_iff₀ hr0).2 h1'
  have dto : Differentiable ℂ j.to := by unfold Dsc.to; fun_prop
  have ito : Function.Injective j.to := fun v w h => by rw [← back_to hj v, ← back_to hj w, h]
  have him : ∀ R : ℝ, j.to '' ball (2 * Complex.I) R = ball j.2.1 (j.2.2 * R) := fun R => by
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
  have hH : ball (2 * Complex.I) (r₁ / j.2.2) ⊆ H := fun w hw => by
    have k1 : |(w - 2 * Complex.I).im| < 2 := ((Complex.abs_im_le_norm _).trans_lt (mem_ball_iff_norm.1 hw)).trans hq2
    have k2 : (w - 2 * Complex.I).im = w.im - 2 := by simp
    rw [k2] at k1; show 0 < w.im; linarith [(abs_lt.1 k1).1]
  have e1 : j.to '' ball (2 * Complex.I) (r₁ / j.2.2) = ball j.2.1 r₁ := by rw [him, mul_div_cancel₀ _ hr0.ne']
  have e2 : j.to '' ball (2 * Complex.I) 1 = ball j.2.1 j.2.2 := by rw [him, mul_one]
  have key := chart_law hb one_pos hq hH (f := j.to) (a := fun _ => -chi (dual p.K) * 0) dto.differentiableOn ito.injOn (by rw [e1]; exact isBounded_ball)
    (fun _ _ => InnerProductSpace.harmonicAt_const _)
  rw [e1, e2] at key
  have p0 : ∀ c r, points (win (ball c r)) = ball c r := Rid.ball_pts
  have hle : win (ball j.2.1 r₁) ≤ sheetWin j.1.1 := by show points _ ⊆ points _; rw [p0]; exact h2
  have hle' : win (ball j.2.1 j.2.2) ≤ win (ball j.2.1 r₁) := by show points _ ⊆ points _; rw [p0, p0]; exact ball_subset_ball h1.le
  have hcl : closure (points (win (ball j.2.1 j.2.2))) = closedBall j.2.1 j.2.2 := by rw [p0]; exact closure_ball _ hr0.ne'
  have hr : 0 < (srcP p).r := N21_2.seed_r_pos hg
  have mrep : Measurable (ModField.rep (U := ⊤) (r := (srcP p).r)) := N21_2.measurable_rep hr
  have hlaw : HasLawOn (wpField (srcP p).r) (fun x => (x.rep : Fld (Background.plane (srcP p).r).U)) (Background.plane (srcP p).r).law :=
    ⟨mrep.aemeasurable, (N28_3.plane_background_law hg).symm⟩
  have hov := sheetAt_over j.1.1 j.1.2
  have hov' : (sheetAt j.1.1 j.1.2).over (win (ball j.2.1 r₁)) := ⟨hov.1.mono hle, fun w hw => hov.2 w (hle hw)⟩
  have ac := N28_2Fin.field_ac hg (N29_12Fin.fits_conic hg) hlaw (W := win (ball j.2.1 r₁)) (V := win (ball j.2.1 j.2.2))
    ⟨by rw [p0]; exact ⟨_, mem_ball_self (hr0.trans h1)⟩, LQGMetric.zbAdmissible_of_isBounded (by show Bornology.IsBounded (points _); rw [p0]; exact isBounded_ball)⟩ le_top
    (by rw [p0]; exact ⟨_, mem_ball_self hr0⟩) (by rw [hcl]; exact isCompact_closedBall _ _) (by rw [hcl, p0]; exact closedBall_subset_ball h1) hov'
  have mS : Measurable fun x : WPField (srcP p).r => (sheetAt j.1.1 j.1.2).field (win (ball j.2.1 j.2.2)) (srcP p) x.rep :=
    (N25_2.measurable_add_fld _).comp ((N25_2.measurable_restrictField le_top).comp mrep)
  have u0 : points (win uB) = uB := p0 _ _
  have tm : MapsTo j.to (points (win uB)) (points (win (ball j.2.1 j.2.2))) := by rw [u0, p0]; exact fun w hw => to_mem hj hw
  have mP : Measurable (pullAdd (win uB) j.to (fun _ => -chi (dual p.K) * 0) : Fld (win (ball j.2.1 j.2.2)) → _) :=
    N25_6Fin.measurable_pull dto.differentiableOn ito.injOn tm continuousOn_const
  have e3 : sfl p j = (pullAdd (win uB) j.to (fun _ => -chi (dual p.K) * 0) : Fld (win (ball j.2.1 j.2.2)) → _) ∘ fun x => (sheetAt j.1.1 j.1.2).field (win (ball j.2.1 j.2.2)) (srcP p) x.rep := by
    funext x
    show coordField _ _ _ _ _ = pullAdd _ _ _ ((sheetAt j.1.1 j.1.2).field (win (ball j.2.1 j.2.2)) (srcP p) x.rep)
    rw [← N28_2Fin.restrict_field (hle'.trans hle) le_top hov, N25_6Fin.pullAdd_restr dto.differentiableOn ito.injOn tm (hle'.trans hle) continuousOn_const]
    rfl
  rw [e3]
  refine ⟨(mP.comp mS).aemeasurable, ?_⟩
  rw [← Measure.map_map mP mS]
  exact (ac.map mP).trans key

/-- **`DflAc`.** -/
theorem dflAc : DflAc := by
  intro p hp s z₀ r hr hr2 hB
  obtain ⟨r₁, h1, h1', h2⟩ := exists_bigger hr QuantumZipper.isOpen_H hB hr2
  have hb : (N63_3Fin.two 0 0).valid := N63_3Fin.two_valid _ _
  have p0 : ∀ r, points (win (ball z₀ r)) = ball z₀ r := Rid.ball_pts z₀
  have hs : ball z₀ r ⊆ ball z₀ r₁ := ball_subset_ball h1.le
  have dc := (crc_diff 0)
  have ic : InjOn (crc 0) (ball z₀ r₁) := Slr.crc_inj_any _ h1'
  have hD : crc 0 '' ball z₀ r₁ ⊆ points dWin := by rintro _ ⟨w, hw, rfl⟩; rw [N46_1Noise.dpts]; exact crc_H (h2 hw)
  have hDb : Bornology.IsBounded (points dWin) := by rw [N46_1Noise.dpts]; exact isBounded_ball
  have o1 : points (win (crc 0 '' ball z₀ r₁)) = crc 0 '' ball z₀ r₁ := (SmallGammaGeodesics.CC.isOpen_image_conf isOpen_ball dc.differentiableOn ic).interior_eq
  have o2 : points (win (crc 0 '' ball z₀ r)) = crc 0 '' ball z₀ r := (SmallGammaGeodesics.CC.isOpen_image_conf isOpen_ball dc.differentiableOn (ic.mono hs)).interior_eq
  have harm : Harmonic (ball z₀ r₁) (aff p 0 s) := fun z _ => by
    have k1 : AnalyticAt ℂ (fun z : ℂ => ((0 : ℝ) : ℂ) + fullTurn * z) z := by fun_prop
    have k2 := ((k1.harmonicAt_re.const_smul (c := -(chi (dual p.K) + p.circular.strength p.K))).add (k1.harmonicAt_im.const_smul (c := -p.b))).add
      (InnerProductSpace.harmonicAt_const (chi (dual p.K) * (s.θ + π) - chi (dual p.K) * (π/2)))
    convert k2 using 1
    funext w
    show chi (dual p.K) * (s.θ + π) - chi (dual p.K) * (π/2 + (((0 : ℝ) : ℂ) + fullTurn * w).re) - p.circular.strength p.K * (((0 : ℝ) : ℂ) + fullTurn * w).re -
      p.b * (((0 : ℝ) : ℂ) + fullTurn * w).im = -(chi (dual p.K) + p.circular.strength p.K) * (((0 : ℝ) : ℂ) + fullTurn * w).re + -p.b * (((0 : ℝ) : ℂ) + fullTurn * w).im +
        (chi (dual p.K) * (s.θ + π) - chi (dual p.K) * (π/2))
    ring
  have key := chart_law hb hr h1 h2 (f := crc 0) (a := aff p 0 s) dc.differentiableOn ic (hDb.subset hD) harm
  -- the law of the field
  set a : CircleWord := .one 0 0 p.c with haw
  have hL := (Classical.epsilon_spec (p := DiskKernels p.K (-p.b) p.C) (N21_1Final.n21_1 p.K (-p.b) p.C (hK0 hp)).2).2 a (one_legal' (N72_3Fin.low hp) 0).1
  have l1 : (one p 0).map Prod.snd = gffLaw dWin (a.harmonic p.K p.C) := hL.1.2
  have hcont : ContinuousOn (a.harmonic p.K p.C) (points dWin) := by rw [N40_2Rep.points_dWin]; exact (N21_1.harmonic_harmonic _ p.K p.C).continuousOn
  have l2 : (one p 0).map (fun x => -x.2) = gffLaw dWin fun z => -a.harmonic p.K p.C z := by
    have h3 : (one p 0).map (fun x => -x.2) = ((one p 0).map Prod.snd).map fun T => -T := (Measure.map_map N72_0Fin.Ltc.meas_neg measurable_snd).symm
    rw [h3, l1, N34_5FinDsk.neg_law N31_1Fin.dwin_adm hcont]
  have hmh : Harmonic (points dWin) fun z => -a.harmonic p.K p.C z := by
    rw [N40_2Rep.points_dWin]
    have h3 := fun z hz => ((N21_1.harmonic_harmonic a p.K p.C) z hz).const_smul (c := (-1 : ℝ))
    refine fun z hz => ?_
    convert h3 z hz using 1
    funext w; simp
  have hle : win (crc 0 '' ball z₀ r₁) ≤ dWin := by show points _ ⊆ _; rw [o1]; exact hD
  have hle' : win (crc 0 '' ball z₀ r) ≤ dWin := by show points _ ⊆ _; rw [o2]; exact (image_mono hs).trans hD
  have hK : IsCompact (crc 0 '' closedBall z₀ r) := (isCompact_closedBall z₀ r).image dc.continuous
  have hclo : closure (points (win (crc 0 '' ball z₀ r))) ⊆ crc 0 '' closedBall z₀ r := by
    rw [o2]; exact closure_minimal (image_mono ball_subset_closedBall) hK.isClosed
  have ac := (N25_2.proper_equiv_ref N31_1Fin.dwin_adm hmh hle (hK.of_isClosed_subset isClosed_closure hclo)
    (hclo.trans (by rw [o1]; exact image_mono (closedBall_subset_ball h1))) (by rw [o1]; exact ⟨_, _, mem_ball_self (hr.trans h1), rfl⟩)).1
  have mR := N25_2.measurable_restrictField hle'
  have tm : MapsTo (crc 0) (points (win (ball z₀ r))) (points (win (crc 0 '' ball z₀ r))) := by rw [p0, o2]; exact mapsTo_image _ _
  have ic' : InjOn (crc 0) (points (win (ball z₀ r))) := by rw [p0]; exact ic.mono hs
  have mP : Measurable (pullAdd (win (ball z₀ r)) (crc 0) (aff p 0 s) : Fld (win (crc 0 '' ball z₀ r)) → _) :=
    N25_6Fin.measurable_pull dc.differentiableOn ic' tm (aff_cont p 0 s).continuousOn
  have mN : Measurable fun x : DiskPair => -x.2 := N72_0Fin.Ltc.meas_neg.comp measurable_snd
  have e3 : (fun u : DiskPair => dfl p 0 u.2 s (win (ball z₀ r))) =
      ((pullAdd (win (ball z₀ r)) (crc 0) (aff p 0 s) : Fld (win (crc 0 '' ball z₀ r)) → _) ∘ restrictField (win (crc 0 '' ball z₀ r))) ∘ fun x : DiskPair => -x.2 := by
    funext u
    exact (N25_6Fin.pullAdd_restr dc.differentiableOn ic' tm hle' (aff_cont p 0 s).continuousOn (-u.2)).symm
  refine ⟨N63_3Fin.two 0 0, hb, ?_, ?_⟩
  · rw [e3]; exact ((mP.comp mR).comp mN).aemeasurable
  · rw [e3, ← Measure.map_map (mP.comp mR) mN, l2, ← Measure.map_map mP mR]
    exact (ac.map mP).trans key

end IGBlueprint.Lib.N72_8Fin.Dry
