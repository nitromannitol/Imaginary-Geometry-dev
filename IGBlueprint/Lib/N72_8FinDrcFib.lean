import IGBlueprint.Lib.N72_8FinDryLaw
import IGBlueprint.Lib.N4_1CorrA

/-!
# Node 72.8, `PastChart`: the law for one chart

`fib_form`: the field `dfl` in a chart, as one pull-back of the field of the disk. `fib_ac`: for a fixed chart its law is absolutely continuous against a half-plane field on `uB`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N72_8Fin.Drc

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N72_3Fin (Fit hK0)
open IGBlueprint.Lib.N72_4Fin
open IGBlueprint.Lib.N72_8Fin.Dry
open LQGMetric (ZBAdmissible)

/-- The larger disc of the half-plane. -/
def uC : Set ℂ := ball (2 * Complex.I) (3/2)

theorem uB_uC : uB ⊆ uC := ball_subset_ball (by norm_num)

theorem pts_uB : points (win uB) = uB := Rid.ball_pts _ _

variable {p : ConeProfile} {s : Side} {θ : ℝ} {z₀ : ℂ} {r : ℝ} {F : ℂ → ℂ} {A : ℂ → ℝ}

/-- The regular part of the field in the chart. -/
def hF (p : ConeProfile) (s : Side) (θ : ℝ) (F : ℂ → ℂ) (A : ℂ → ℝ) (c : ℝ) (w : ℂ) : ℝ := aff p θ s (F w) + c + -chi (dual p.K) * A w

theorem hF_cont {O : Set ℂ} (hd : ContinuousOn F O) (hA : ContinuousOn A O) (c : ℝ) : ContinuousOn (hF p s θ F A c) O :=
  (((aff_cont p θ s).comp_continuousOn hd).add continuousOn_const).add (continuousOn_const.mul hA)

/-- The field `dfl` in a chart. -/
theorem fib_form (hr2 : r < 1/2) (hB : ball z₀ r ⊆ H) (hd : DifferentiableOn ℂ F uB) (hi : InjOn F uB) (hm : MapsTo F uB (ball z₀ r)) (hA : Lift uB F A) (g : DiskField) (c : ℝ) :
    coordField (win uB) F A (chi (dual p.K)) (shift (dfl p θ g s (win (ball z₀ r))) c) = pullAdd (win uB) (fun w => crc θ (F w)) (hF p s θ F A c) (-g) := by
  have hVp : points (win (ball z₀ r)) = ball z₀ r := Rid.ball_pts _ _
  have a1 : InjOn (crc θ) (points (win (ball z₀ r))) := by rw [hVp]; exact Slr.crc_inj_any _ hr2
  have a2 : MapsTo (crc θ) (points (win (ball z₀ r))) (points dWin) := crc_maps (by rw [hVp]; exact hB)
  have hac := (aff_cont p θ s).continuousOn (s := points (win (ball z₀ r)))
  have h1 : shift (dfl p θ g s (win (ball z₀ r))) c = pullAdd (win (ball z₀ r)) (crc θ) (fun y => aff p θ s y + c) (-g) := by
    have := N21_2Fin.pullAdd_shift (crc_diff θ).differentiableOn a1 a2 hac 0 (-c) (g' := fun y => aff p θ s y + c) (fun y _ => (sub_neg_eq_add _ _).symm) (-g)
    rw [N21_2Fin.shift_zero, zero_sub, neg_neg] at this
    exact this.symm
  rw [h1]
  unfold coordField
  exact N4_6FieldCompose.pullAdd_comp (g := F) (a := fun y => aff p θ s y + c) (b := fun w => -chi (dual p.K) * A w) (crc_diff θ).differentiableOn a1 a2 (hac.add continuousOn_const)
    (by rw [pts_uB]; exact hd) (by rw [pts_uB]; exact hi) (by rw [pts_uB, hVp]; exact hm) (by rw [pts_uB]; exact continuousOn_const.mul hA.1) _

/-- **The law for one chart.** -/
theorem fib_ac (hr2 : r < 1/2) (hB : ball z₀ r ⊆ H) (hd : DifferentiableOn ℂ F uC) (hi : InjOn F uC) (hm : MapsTo F uC (ball z₀ r)) (hA : Lift uC F A) (c : ℝ)
    {b : Steps} (hb : b.valid) {m : ℂ → ℝ} (hmh : Harmonic (points dWin) m) :
    (gffLaw dWin m).map (fun g => pullAdd (win uB) (fun w => crc θ (F w)) (hF p s θ F A c) (-g)) ≪ b.law.map (restrictField (win uB)) := by
  set f : ℂ → ℂ := fun w => crc θ (F w) with hf
  have fd : DifferentiableOn ℂ f uC := (crc_diff θ).comp_differentiableOn hd
  have fi : InjOn f uC := fun v hv w hw h => hi hv hw (Slr.crc_inj_any θ hr2 (hm hv) (hm hw) h)
  have hD : f '' uC ⊆ points dWin := by rintro _ ⟨w, hw, rfl⟩; rw [N46_1Noise.dpts]; exact crc_H (hB (hm hw))
  have hDb : Bornology.IsBounded (points dWin) := by rw [N46_1Noise.dpts]; exact isBounded_ball
  have hH : uC ⊆ H := fun w hw => by
    have k1 : |(w - 2 * Complex.I).im| < 3/2 := (Complex.abs_im_le_norm _).trans_lt (mem_ball_iff_norm.1 hw)
    have k2 : (w - 2 * Complex.I).im = w.im - 2 := by simp
    rw [k2] at k1; show 0 < w.im; linarith [(abs_lt.1 k1).1]
  have o1 : points (win (f '' uC)) = f '' uC := (SmallGammaGeodesics.CC.isOpen_image_conf isOpen_ball fd fi).interior_eq
  have o2 : points (win (f '' uB)) = f '' uB := (SmallGammaGeodesics.CC.isOpen_image_conf isOpen_ball (fd.mono uB_uC) (fi.mono uB_uC)).interior_eq
  have harm : Harmonic uC (hF p s θ F A c) := fun z hz => by
    have k0 : AnalyticAt ℂ F z := hd.analyticAt (isOpen_ball.mem_nhds hz)
    have k1 : AnalyticAt ℂ (fun z : ℂ => ((θ : ℝ) : ℂ) + fullTurn * F z) z := analyticAt_const.add (analyticAt_const.mul k0)
    have k2 := (((k1.harmonicAt_re.const_smul (c := -(chi (dual p.K) + p.circular.strength p.K))).add (k1.harmonicAt_im.const_smul (c := -p.b))).add
      (InnerProductSpace.harmonicAt_const (chi (dual p.K) * (s.θ + π) - chi (dual p.K) * (π/2) + c))).add ((N4_1.harmonicOnNhd_lift isOpen_ball hd hA z hz).const_smul (c := -chi (dual p.K)))
    convert k2 using 1
    funext w
    show chi (dual p.K) * (s.θ + π) - chi (dual p.K) * (π/2 + (((θ : ℝ) : ℂ) + fullTurn * F w).re) - p.circular.strength p.K * (((θ : ℝ) : ℂ) + fullTurn * F w).re -
      p.b * (((θ : ℝ) : ℂ) + fullTurn * F w).im + c + -chi (dual p.K) * A w =
        -(chi (dual p.K) + p.circular.strength p.K) * (((θ : ℝ) : ℂ) + fullTurn * F w).re + -p.b * (((θ : ℝ) : ℂ) + fullTurn * F w).im +
        (chi (dual p.K) * (s.θ + π) - chi (dual p.K) * (π/2) + c) + -chi (dual p.K) * A w
    ring
  have key := chart_law hb one_pos (show (1:ℝ) < 3/2 by norm_num) hH (f := f) (a := hF p s θ F A c) fd fi (hDb.subset hD) harm
  have hcont : ContinuousOn m (points dWin) := N25_2.continuousOn_of_harmonic hmh
  have hmn : Harmonic (points dWin) fun z => -m z := by
    have h3 := fun z hz => (hmh z hz).const_smul (c := (-1 : ℝ))
    refine fun z hz => ?_
    convert h3 z hz using 1
    funext w; simp
  have hle : win (f '' uC) ≤ dWin := by show points _ ⊆ _; rw [o1]; exact hD
  have hle' : win (f '' uB) ≤ dWin := by show points _ ⊆ _; rw [o2]; exact (image_mono uB_uC).trans hD
  have hcu : closedBall (2 * Complex.I) 1 ⊆ uC := closedBall_subset_ball (by norm_num)
  have hK : IsCompact (f '' closedBall (2 * Complex.I) 1) := (isCompact_closedBall _ _).image_of_continuousOn (fd.continuousOn.mono hcu)
  have hclo : closure (points (win (f '' uB))) ⊆ f '' closedBall (2 * Complex.I) 1 := by
    rw [o2]; exact closure_minimal (image_mono ball_subset_closedBall) hK.isClosed
  have ac := (N25_2.proper_equiv_ref N31_1Fin.dwin_adm hmn hle (hK.of_isClosed_subset isClosed_closure hclo)
    (hclo.trans (by rw [o1]; exact image_mono hcu)) (by rw [o1]; exact ⟨_, _, mem_ball_self (by norm_num), rfl⟩)).1
  have mR := N25_2.measurable_restrictField hle'
  have tm : MapsTo f (points (win uB)) (points (win (f '' uB))) := by rw [pts_uB, o2]; exact mapsTo_image _ _
  have fi' : InjOn f (points (win uB)) := by rw [pts_uB]; exact fi.mono uB_uC
  have fd' : DifferentiableOn ℂ f (points (win uB)) := by rw [pts_uB]; exact fd.mono uB_uC
  have hc' : ContinuousOn (hF p s θ F A c) (points (win uB)) := by rw [pts_uB]; exact (hF_cont hd.continuousOn hA.1 c).mono uB_uC
  have mP : Measurable (pullAdd (win uB) f (hF p s θ F A c) : Fld (win (f '' uB)) → _) := N25_6Fin.measurable_pull fd' fi' tm hc'
  have mN : Measurable fun g : DiskField => -g := N72_0Fin.Ltc.meas_neg
  have e3 : (fun g : DiskField => pullAdd (win uB) f (hF p s θ F A c) (-g)) =
      ((pullAdd (win uB) f (hF p s θ F A c) : Fld (win (f '' uB)) → _) ∘ restrictField (win (f '' uB))) ∘ fun g : DiskField => -g := by
    funext g
    exact (N25_6Fin.pullAdd_restr fd' fi' tm hle' hc' (-g)).symm
  rw [e3, ← Measure.map_map (mP.comp mR) mN, N34_5FinDsk.neg_law N31_1Fin.dwin_adm hcont, ← Measure.map_map mP mR]
  exact (ac.map mP).trans key

end IGBlueprint.Lib.N72_8Fin.Drc
