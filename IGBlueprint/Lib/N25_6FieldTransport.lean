import IGBlueprint.Lib.N25_6OpeningBranches
import IGBlueprint.Lib.N21_2PullRestrict
import IGBlueprint.Lib.N21_2ExteriorRechart

set_option autoImplicit false
noncomputable section
open Set Filter Topology Complex
namespace IGBlueprint.Lib.N25_6
open IGBlueprint IGBlueprint.Lib N21_2 N21_3 LQGMetric SupercriticalConformalCovariance

/-- A pullback on a window whose image lies in a retained subwindow
depends exactly on the retained field. -/
theorem pullAdd_source_restrict {U V W : Window} (hVU : V≤U)
    {f : ℂ→ℂ} {b : ℂ→ℝ}
    (hd : DifferentiableOn ℂ f (points W)) (hi : InjOn f (points W))
    (hm : MapsTo f (points W) (points V)) (hb : ContinuousOn b (points W))
    (g : Fld U) :
    pullAdd W f b g=pullAdd W f b (restrictField V g) := by
  rw [←pullAdd_id_restrict hVU,N4_6FieldCompose.pullAdd_comp differentiableOn_id (injOn_id _)
    (show MapsTo id (points V) (points U) from hVU) continuousOn_const hd hi hm hb]
  apply N4_6FieldRead.pullAdd_congr_on
  · intro z hz;rfl
  · intro z hz;simp

/-- The frozen compact window correction is continuous on the whole
closed outer cap, with its exact tip-based branches. -/
theorem continuousOn_windowTerm (o : Opening) (N : Nest) (hu : o.usable N) (q b : ℝ) :
    ContinuousOn (o.windowTerm N q b) (closure (points N.outer.inside)) := by
  obtain ⟨h₁,h₂⟩ := opening_sameBranch_specs o N hu
  have hz : 0<o.z.im := by linarith [hu.1.2.1,hu.1.2.2.1]
  have hf := (opening_closed_specs o hz).1.mono (cap_closure_Hbar hu.2.1.2.2.1)
  have hfn (z : ℂ) (hz : z∈closure (points N.outer.inside)) : o.f z≠0 :=
    (h₁.2.2 z hz).1
  have hlog : ContinuousOn (fun z=>Real.log ‖o.f z‖)
      (closure (points N.outer.inside)) := by
    intro z hz
    exact ((hf z hz).norm).log (norm_ne_zero_iff.2 (hfn z hz))
  unfold Opening.windowTerm
  exact ((h₁.1.const_mul _).add (hlog.const_mul _)).sub (h₂.1.const_mul _)

/-- Biholomorphic chart and continuous correction on an arbitrary
buffered middle cap. All compact image hypotheses are literal. -/
theorem fromExit_chart_specs (p : Seed) (o : Opening) (N : Nest) (hu : o.usable N)
    {e : PlaneRay} {s : ℝ} (he : e.geometricTo s) :
    let f := localCoord (e.inv s) ∘ o.f
    let b := fun z=>o.windowTerm N p.q p.b z-e.chartTerm p s (f z)
    DifferentiableOn ℂ f (points N.middle.inside) ∧
    InjOn f (points N.middle.inside) ∧
    ContinuousOn b (points N.middle.inside) := by
  intro f b
  have hN := hu.2.1
  have hZ : 0<o.z.im := by linarith [hu.1.2.1,hu.1.2.2.1]
  have hM := N4_1.middle_subset_outer hN
  have hMK : points N.middle.inside⊆closure (points N.outer.inside) := hM.trans subset_closure
  have ho : IsConformalBijection o.f H D := by
    have h : IsConformalBijection o.f (points hWin) (points dWin) :=
      N29_1.opening_full_disk o.a.w 0 0 o.z o.R o.x hZ
    rwa [show points hWin=H from rfl,show points dWin=D from Metric.isOpen_ball.interior_eq] at h
  have hfD : MapsTo o.f (points N.middle.inside) (points punctured) := by
    intro z hz
    rw [points_punctured_disk]
    refine ⟨ho.2.mapsTo (N4_1.inside_le_hWin hN.2.1 hz),?_⟩
    exact ((opening_sameBranch_specs o N hu).1.2.2 z (hMK hz)).1
  have hfd := ho.1.mono (fun _ hz=>N4_1.inside_le_hWin hN.2.1 hz)
  have hfi := ho.2.injOn.mono (fun _ hz=>N4_1.inside_le_hWin hN.2.1 hz)
  have hInv := (he.2.2.2 s le_rfl).2.1.1
  have hConf := isConformalBijection_chart hInv
  have hcd : DifferentiableOn ℂ (localCoord (e.inv s)) (points punctured) := by
    rw [points_punctured_disk];exact hConf.1
  have hci : InjOn (localCoord (e.inv s)) (points punctured) := by
    rw [points_punctured_disk];exact hConf.2.injOn
  have hd := hcd.comp hfd hfD
  have hi := hci.comp hfi hfD
  have hFext : MapsTo f (points N.middle.inside) (e.exterior s) := by
    intro z hz
    exact chart_mem_exterior hInv (points_punctured_disk ▸ hfD hz)
  have hQ := (extLog_Q_spec hInv).1.continuousOn
  have hL := (extLog_L_spec hInv).1.continuousOn
  have hb0 : ContinuousOn (e.chartTerm p s) (e.exterior s) := by
    unfold PlaneRay.chartTerm
    exact ((((Complex.continuous_im.comp_continuousOn hQ).const_mul p.a).sub ((Complex.continuous_im.comp_continuousOn hL).const_mul p.σ)).add
      ((Complex.continuous_re.comp_continuousOn hQ).const_mul p.b)).add_const _ |>.sub continuousOn_const
  exact ⟨hd,hi,((continuousOn_windowTerm o N hu p.q p.b).mono hMK).sub
    (hb0.comp hd.continuousOn hFext)⟩

/-- Under the stopped-chart compact containment, the actual frozen
fromExit observation factors through the retained field window. -/
theorem fromExit_restrict {U A V : Window} (hAU : A≤U) (hVA : V≤A)
    (p : Seed) (o : Opening) (N : Nest) (hu : o.usable N) (s : ℝ)
    (x : ExitPair U) (he : x.1.geometricTo s)
    (hMap : MapsTo (localCoord (x.1.inv s)∘o.f)
      (closure (points N.outer.inside)) (points V)) :
    o.fromExit N p s x=o.fromExit N p s (x.1,restrictField A x.2) := by
  obtain ⟨hd,hi,hb⟩ := fromExit_chart_specs p o N hu he
  have hsub : points N.middle.inside⊆closure (points N.outer.inside) :=
    (N4_1.middle_subset_outer hu.2.1).trans subset_closure
  have hm : MapsTo (localCoord (x.1.inv s)∘o.f) (points N.middle.inside) (points A) :=
    fun z hz=>hVA (hMap (hsub hz))
  exact Prod.ext rfl (pullAdd_source_restrict hAU hd hi hm hb x.2)

end IGBlueprint.Lib.N25_6
