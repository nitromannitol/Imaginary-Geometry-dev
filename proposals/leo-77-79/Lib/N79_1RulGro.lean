import IGBlueprint.Lib.N79_1RulGroRng
import IGBlueprint.Lib.N79_1RulGau

/-!
# Node 79.1, `GrowStep`: the mean in a disk of the held line grows at most like a logarithm

`growStep`. The weight of `N79_1RulGroLog` for the ring field has a finite mean under almost every conditional law. In a disk the mean is
`(mean on the ring) ∘ zeta + corr`. The first part grows like the logarithm of the distance to the boundary of the image of `zeta`, hence of `im z`
by Koebe (`N26_2E`). In `corr` the turn `a` and the height of the chart are arguments of derivatives of injective charts (`N43_5FinWnd`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped ENNReal

namespace IGBlueprint.Lib.N79_1Rul.Gro

open IGBlueprint IGBlueprint.AnnularCut
open IGBlueprint.Lib.N43_5Fin (ivt ivt_mem chartBound_add chartBound_smul chartBound_bdd conf_ivt winding_bound winding_bound_inf)
open SupercriticalConformalCovariance (IsConformalBijection)

variable {p : PairParameters} {I : AnnularCut} {A : Curve} {second : Bool} {D : Chamber} {a m : ℂ → ℝ}

/-- `log` growth at 0 and at infinity, in every half disc. -/
def Slow (f : ℂ → ℝ) : Prop := ∀ r : ℝ, chartBound f r ∧ chartBound (f ∘ ivt) r

theorem Slow.add {f g : ℂ → ℝ} (hf : Slow f) (hg : Slow g) : Slow fun z => f z + g z := fun r =>
  ⟨chartBound_add (hf r).1 (hg r).1, chartBound_add (hf r).2 (hg r).2⟩

theorem Slow.smul {f : ℂ → ℝ} (hf : Slow f) (c : ℝ) : Slow fun z => c * f z := fun r =>
  ⟨chartBound_smul (hf r).1 c, chartBound_smul (hf r).2 c⟩

theorem slow_bdd {f : ℂ → ℝ} {C : ℝ} (h : ∀ z ∈ H, |f z| ≤ C) : Slow f := fun _ =>
  ⟨chartBound_bdd h, chartBound_bdd fun _ hz => h _ (ivt_mem hz)⟩

theorem slow_turn {F : ℂ → ℂ} (hd : DifferentiableOn ℂ F H) (hi : InjOn F H) {α : ℂ → ℝ} (h : Lift H F α) : Slow α := fun r =>
  have hF : IsConformalBijection F H (F '' H) := ⟨hd, hi.bijOn_image⟩
  ⟨winding_bound hF h r, winding_bound_inf hF h r⟩

theorem slow_congr {f g : ℂ → ℝ} (hf : Slow f) (h : EqOn g f H) : Slow g := fun r => by
  refine ⟨fun u hu => ?_, fun u hu => ?_⟩
  · obtain ⟨C, hC, h1⟩ := (hf r).1 u hu
    exact ⟨C, hC, fun z hz => by rw [h hz.1]; exact h1 z hz⟩
  · obtain ⟨C, hC, h1⟩ := (hf r).2 u hu
    exact ⟨C, hC, fun z hz => by
      rw [show (g ∘ ivt) z = (f ∘ ivt) z from h (ivt_mem hz.1)]; exact h1 z hz⟩

/-- The chart and the turn: the height of the chart is the turn of `zeta` minus the turn of the chart. -/
theorem corr_slow (hI : I.marked) (hD : D ∈ I.disks A second) (ha : Lift H (localCoord D.chart) a) (hi : InjOn (zeta I D) H) :
    Slow (corr p I second D a) := by
  have hd := (disk_map hD).1
  have h1 : Lift H (zeta I D) fun z => (localCoord D.chart z).im + a z := by
    refine ⟨(Complex.continuous_im.comp_continuousOn hd.continuousOn).add ha.1, fun z hz => ?_⟩
    have h2 : HasDerivAt (localCoord D.chart) (deriv (localCoord D.chart) z) z :=
      (hd.differentiableAt (QuantumZipper.isOpen_H.mem_nhds hz)).hasDerivAt
    rw [show deriv (zeta I D) z = Complex.exp (localCoord D.chart z - (I.modulus : ℂ)) * deriv (localCoord D.chart) z from
      ((h2.sub_const _).cexp).deriv]
    have h3 := N49_1Fin.argOf_exp (localCoord D.chart z - (I.modulus : ℂ))
    rw [Complex.sub_im, Complex.ofReal_im, sub_zero] at h3
    exact N4_1.argOf_mul' h3 (ha.2 z hz)
  have h2 : Slow a := slow_turn hd (disk_inj hD) ha
  have h3 : Slow fun z => (localCoord D.chart z).im := slow_congr ((slow_turn (zeta_diff hD) hi h1).add (h2.smul (-1))) fun z _ => by
    show _ = (localCoord D.chart z).im + a z + -1 * a z
    ring
  obtain ⟨C, hC⟩ := (N79_1PosSta.mean_spec p hI).2.2.1
  have h4 : Slow fun z => I.regularMean p (localCoord D.chart z) := slow_bdd fun z hz => hC _ ((disk_map hD).2 hz)
  exact ((h4.add (h3.smul (-γ p))).add (h2.smul (-chi p.q))).add (slow_bdd (C := |lift p second|) fun _ _ => le_rfl)

/-- **The growth in one disk.** -/
theorem disk_grows (hI : I.marked) (hD : D ∈ I.disks A second) {κ : Measure (Fld I.window)} (hκ : IsProbabilityMeasure κ)
    (hlog : ∀ (V : Window) (n : ℂ → ℝ), V ≤ ringW I → LQGMetric.ZBAdmissible V → Harmonic (points V) n →
      (κ.map (ringField p I)).map (restrictField V) = gffLaw V n → N26_2.logBound n (points V) (points V)ᶜ)
    (hm : IsMean p I second κ D a m) : Slow m := by
  obtain ⟨ha, hmh, hl⟩ := hm
  have hi : InjOn (zeta I D) H := zeta_inj (inj_of_law hκ hmh hl)
  have hzd := zeta_diff hD
  have hHo : IsOpen H := QuantumZipper.isOpen_H
  set V : Window := ⟨zeta I D '' H, SmallGammaGeodesics.CC.isOpen_image_conf hHo hzd hi⟩ with hV
  have hVR : V ≤ ringW I := (zeta_maps hD).image_subset
  have hVb : points V ⊆ ball 0 1 := (zeta_maps hD).image_subset.trans (ringW_sub I)
  have hVa : LQGMetric.ZBAdmissible V := LQGMetric.zbAdmissible_of_isBounded (isBounded_ball.subset hVb)
  have hz : IsConformalBijection (zeta I D) (points hWin) (points V) := ⟨hzd, hi.bijOn_image⟩
  set η : ℂ → ℂ := Function.invFunOn (zeta I D) H with hη
  have hηb : IsConformalBijection η (points V) (points hWin) := InteractingSLE.isConformalBijection_invFunOn hHo hz
  have hr : ∀ y ∈ points V, zeta I D (η y) = y := fun y hy => Function.invFunOn_eq hy
  have hl' : ∀ z ∈ H, η (zeta I D z) = z := fun z hz' => hi.leftInvOn_invFunOn hz'
  have hcc : ContinuousOn (corr p I second D a) H := corr_cont hI hD ha
  have hgη : ContinuousOn (fun y => -corr p I second D a (η y)) (points V) := (hcc.comp hηb.1.continuousOn hηb.2.mapsTo).neg
  have hmc : ContinuousOn m (points hWin) := fun z hz' => (hmh z hz').1.continuousAt.continuousWithinAt
  set n : ℂ → ℝ := fun y => m (η y) + -corr p I second D a (η y) with hn
  have hnh : Harmonic (points V) n := fun y hy => by
    have h1 : AnalyticAt ℂ η y := hηb.1.analyticAt (V.isOpen.mem_nhds hy)
    exact (N4_1.harmonicAt_comp (hmh _ (hηb.2.mapsTo hy)) h1).add (N4_1.harmonicAt_comp (corr_harm (p := p) hI hD ha _ (hηb.2.mapsTo hy)) h1).neg
  have hrm : Measurable (restrictField V : Fld (ringW I) → Fld V) := N2_3R.measurable_restrictField hVR
  have hlaw : (κ.map (ringField p I)).map (restrictField V) = gffLaw V n := by
    have h1 : (gffLaw hWin m).map (pullAdd V η fun y => -corr p I second D a (η y)) = gffLaw V n :=
      N9_5Fin.pull_law (LQGMetric.zbAdmissible_of_subset_H subset_rfl) hVa hηb hmc hgη
    have hpm : Measurable (pullAdd V η (fun y => -corr p I second D a (η y)) : HField → Fld V) := N9_5Fin.meas_pull hηb hgη
    rw [← h1, ← hl.2, AEMeasurable.map_map_of_aemeasurable hpm.aemeasurable hl.1, Measure.map_map hrm (ring_meas p hI)]
    congr 1
    funext h
    show restrictField V (ringField p I h) = pullAdd V η _ (readDisk p I second D a h)
    rw [← read_disk hI hD ha hi h]
    exact (read_back hVR hz hηb hr hcc (ringField p I h)).symm
  have hb := hlog V n hVR hVa hnh hlaw
  have hs : Slow (n ∘ zeta I D) := fun r => by
    have hmp : ∀ z ∈ H, zeta I D z ∈ points V \ (points V)ᶜ := fun z hz' => ⟨mem_image_of_mem _ hz', fun h => h (mem_image_of_mem _ hz')⟩
    refine ⟨N26_2.chartBound_of_logBound' hb (hzd.mono inter_subset_left) (hi.mono inter_subset_left) fun z hz' => hmp z hz'.1, ?_⟩
    have h2 := conf_ivt hz
    exact N26_2.chartBound_of_logBound' (g := zeta I D ∘ ivt) hb (h2.1.mono inter_subset_left) (h2.2.injOn.mono inter_subset_left)
      fun z hz' => hmp _ (ivt_mem hz'.1)
  refine slow_congr (hs.add (corr_slow (p := p) hI hD ha hi)) fun z hz' => ?_
  show m z = m (η (zeta I D z)) + -corr p I second D a (η (zeta I D z)) + corr p I second D a z
  rw [hl' z hz']; ring

end IGBlueprint.Lib.N79_1Rul.Gro

namespace IGBlueprint.Lib.N79_1Rul

open IGBlueprint

/-- **The mean grows at most like a logarithm**, in every disk of the held line, also at infinity of the chart. -/
theorem growStep : GrowStep := by
  intro p hp _ I hI _ _ second K hK
  have hP := gaussStep p I hp hI
  obtain ⟨G, hG, hG1, hG2⟩ := Gro.exists_weight (Gro.ring_green hI) ((Gro.ringW_sub I).trans ball_subset_closedBall)
  have hRm := Gro.ring_meas p hI
  have h1 : ∫⁻ h, G (Gro.ringField p I h) ∂onHeld p I second < ⊤ := by
    refine (lintegral_mono' Measure.restrict_le_self le_rfl).trans_lt ?_
    rw [← lintegral_map hG hRm, Gro.ring_law p hI]
    exact hG1
  have : IsFiniteMeasure (onHeld p I second) := by unfold onHeld; infer_instance
  filter_upwards [Gro.given_fin hK (hG.comp hRm) h1] with A hA D hD a m hm r
  exact Gro.disk_grows hI hD hA.1 (hG2 _ ((Measure.isProbabilityMeasure_map_iff hRm.aemeasurable).2 hA.1) (by rw [lintegral_map hG hRm]; exact hA.2)) hm r

end IGBlueprint.Lib.N79_1Rul
