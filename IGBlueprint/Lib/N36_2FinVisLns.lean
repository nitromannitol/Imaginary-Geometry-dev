import IGBlueprint.Lib.N36_2FinVisPol
import IGBlueprint.Lib.N43_1FinCut

/-!
# Node 36.2, step `VisitStep`: a ray in the disk of a fixed lens misses a given point

`polar_conf`: if `T` is a Gaussian field of the half-plane and `s` is a field in the plane which is `T` in the coordinates of a conformal
chart, then a ray of `s` in the image of the chart misses a given point, for almost every `T`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N36_2Fin

open IGBlueprint IGBlueprint.Lib.N28_4Fin IGBlueprint.Lib.N43_1Fin IGBlueprint.Lib.N22_1Fin IGBlueprint.Lib.N25_1Fin
open SupercriticalConformalCovariance (IsConformalBijection)

variable {k : ℝ} {D V : Window} {F G : ℂ → ℂ} {A : ℂ → ℝ}

/-- The image of an admissible window. -/
theorem conf_greenian (C : Conf D V F G A) (hD : Greenian D) : Greenian V := by
  obtain ⟨z, hz⟩ := hD.1
  have h1 : LQGMetric.ZBAdmissible (around D z) := N30_2Around.zbAdmissible_translate (U := D) (V := around D z) z hD.2
    (by ext w; exact mem_around)
  have h2 := N24_3Fin.adm_img (U := around D z) (V := around V (F z)) (ch_at C hz) h1
  refine ⟨⟨F z, C.bij.mapsTo hz⟩, N30_2Around.zbAdmissible_translate (U := around V (F z)) (V := V) (-F z) h2 ?_⟩
  ext w
  show w ∈ points V ↔ w + -F z ∈ points (around V (F z))
  rw [mem_around, neg_add_cancel_right]

/-- The mean in the image window. -/
def mimg (k : ℝ) (G : ℂ → ℂ) (A m : ℂ → ℝ) (v : ℂ) : ℝ := m (G v) + chi k * A (G v)

theorem mimg_harm (C : Conf D V F G A) {m : ℂ → ℝ} (hm : Harmonic (points D) m) : Harmonic (points V) (mimg k G A m) := fun v hv => by
  have h1 := N4_1.harmonicAt_comp (hm _ (C.gmaps hv)) (C.gd.analyticAt (V.isOpen.mem_nhds hv))
  have hc : ContinuousOn (fun v => -A (G v)) (points V) := (C.acont.comp C.gd.continuousOn C.gmaps).neg
  have h2 := N4_1.harmonicOnNhd_lift V.isOpen C.gd (a := fun v => -A (G v)) ⟨hc, fun v hv => C.garg hv⟩ v hv
  have h3 := h1.add (N21_3.harmonicAt_const_mul h2 (-chi k))
  refine (InnerProductSpace.harmonicAt_congr_nhds (Eventually.of_forall fun x => ?_)).2 h3
  show m (G x) + chi k * A (G x) = m (G x) + -chi k * -A (G x)
  ring

/-- **A ray in the image of a chart misses a given point.** -/
theorem polar_conf (hk : flowing k) (C : Conf hWin V F G A) {m : ℂ → ℝ} (hm : Harmonic (points hWin) m) {w : Window × Window}
    (hw : Pair (points V) w) {z x : ℂ} (hz : z ∈ points w.1) (hx : z ≠ x) (θ : ℝ) :
    ∀ᵐ T ∂gffLaw hWin m, ∀ s : PlaneField, T = pullAdd hWin F (fun v => -chi k * A v) s →
      pt x ∉ (cod k θ z w (restrictField w.2 s)).trace := by
  have hH : Greenian hWin := half_greenian.1
  have hV := conf_greenian C hH
  have hwV : w.2 ≤ V := subset_closure.trans hw.sub
  have hGb : IsConformalBijection G (points V) (points hWin) :=
    ⟨C.gd, C.gmaps, C.gi, fun u hu => ⟨F u, C.bij.mapsTo hu, C.inv.1 hu⟩⟩
  have hgc : ContinuousOn (fun v => chi k * A (G v)) (points V) := N27_5KerMove.turn_cont C _
  have h1 := N9_5Fin.pull_law hH.2 hV.2 hGb (fun v hv => (hm v hv).1.continuousAt.continuousWithinAt) hgc
  have h2 := polar_ae hk hV (mimg_harm (k := k) C hm) hw hz hx θ
  have hme : Measurable (pullAdd (U := hWin) V G fun v => chi k * A (G v)) := N27_1Q9.meas_pull C.gd C.gi C.gmaps hgc
  have h3 : ∀ᵐ g ∂(gffLaw hWin m).map (pullAdd V G fun v => chi k * A (G v)),
      pt x ∉ (cod k θ z w (restrictField w.2 g)).trace := by rw [h1]; exact h2
  filter_upwards [ae_of_ae_map hme.aemeasurable h3] with T hT s hs
  have e1 : imW F hWin = V := TopologicalSpace.Opens.ext ((C.homeo.points_imW subset_rfl).trans C.bij.image_eq)
  have e2 : pullAdd V G (fun v => chi k * A (G v)) T = restrictField V s := by
    have h := read_back C (chi k) (O := hWin) subset_rfl (U := ⊤) le_top s
    rw [← hs] at h
    revert h
    rw [e1]
    exact id
  rw [e2] at hT
  have e3 : restrictField w.2 (restrictField V s) = restrictField w.2 s := N28_2Fin.restrict_restrict hwV le_top s
  rwa [e3] at hT

/-- The mean of the plain heights is harmonic. -/
theorem plain_harm (K : ℝ) : Harmonic (points hWin) (plainHeights K).mean := by
  have h0 := (N9_5Fin.two_ext (-lam K) (lam K)).1
  intro v hv
  refine (InnerProductSpace.harmonicAt_congr_nhds ?_).2 (h0 v hv)
  filter_upwards [hWin.isOpen.mem_nhds hv] with y hy using N34_5FinDsk.plain_mean K hy

end IGBlueprint.Lib.N36_2Fin
