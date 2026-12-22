import IGBlueprint.Lib.N21_2FinPush
import IGBlueprint.Lib.N21_2FinShift
import IGBlueprint.Lib.N21_1DiskMeanSew

/-! # Node 21.2: the exterior charts at two times

For a generated ray `e`, the exterior chart at `s + t` is the chart at `s` composed with the inverse
radial map of the inward path at `s` (`chart_step`), and the regular corrections compose exactly
(`chartTerm_step`). So a disk field at `s` and its recharted version at `t` give the same field on
the exterior at `s + t` (`field_step`), the plane chart takes the plane field back to the disk field
(`chart_back`), and the survivor mean gives the exterior mean up to one integer multiple of the
period which depends on `s` only (`mean_step`). -/

set_option autoImplicit false
noncomputable section

open Filter MeasureTheory Metric Set Topology
open scoped NNReal Real Classical

namespace IGBlueprint.Lib.N21_2Fin

open N21_3 RadSew

variable {e : PlaneRay}

theorem rd (he : e.generated) (s : ℝ) : reciprocalDisk (e.trace s) s (e.inv s) :=
  (atTip_of_gen he s).1

theorem cont_inward (he : e.generated) (s : ℝ) : Continuous (e.inward s).W := by
  have hU := (N20_0.continuous_of_generated he).1
  exact continuous_const.sub
    ((hU.comp (continuous_const.add NNReal.continuous_coe)).sub continuous_const)

theorem contOn_inward (he : e.generated) (s : ℝ) (t : ℝ≥0) :
    ContinuousOn (fun u : ℝ => (e.inward s).W u.toNNReal) (Icc 0 (t : ℝ)) :=
  ((cont_inward he s).comp continuous_real_toNNReal).continuousOn

theorem exterior_anti (e : PlaneRay) {s t : ℝ} (hst : s ≤ t) : e.exterior t ⊆ e.exterior s :=
  fun _ hz => unboundedComp_anti (trace_mono e hst) hz

theorem inv_mem_punc (he : e.generated) (s : ℝ) (t : ℝ≥0) {w : ℂ}
    (hw : w ∈ (puncDisc : Set ℂ)) : (e.inward s).inv t w ∈ (puncDisc : Set ℂ) := by
  have hW := contOn_inward he s t
  have h0 : radialInv (e.inward s).W t 0 = 0 := radialInv_zero hW
  have hD : (e.inward s).inv t w ∈ D := radialDomain_subset_D ((RadGen.bijOn_radialInv hW).mapsTo hw.1)
  refine ⟨hD, fun h => hw.2 ?_⟩
  exact RadGen.injOn_radialInv hW hw.1 (Metric.mem_ball_self one_pos) ((show _ = _ from h).trans h0.symm)

theorem chart_step (he : e.generated) (s : ℝ) (t : ℝ≥0) {w : ℂ} (hw : w ∈ (puncDisc : Set ℂ)) :
    chart (e.inv (s + t)) w = chart (e.inv s) ((e.inward s).inv t w) := by
  have h := ((he (s + t)).2.2.2 s (by linarith [t.coe_nonneg])).2.2.2 t le_rfl |>.2.2 w
    (subset_closure hw.1)
  exact congrArg value h

theorem jCoord_step (he : e.generated) (s : ℝ) (t : ℝ≥0) {z : ℂ} (hz : z ∈ e.exterior (s + t)) :
    (e.inward s).inv t (e.jCoord (s + t) z) = e.jCoord s z := by
  have hw := jCoord_mem (rd he (s + t)) hz
  have h := chart_step he s t hw
  rw [chart_jCoord (rd he (s + t)) hz] at h
  have h' := congrArg (e.jCoord s) h
  rw [jCoord_chart (rd he s) (inv_mem_punc he s t hw)] at h'
  exact h'.symm

/-- The correction of the disk rechart. -/
def corr (p : Seed) (r : Radial) (t : ℝ≥0) (w : ℂ) : ℝ :=
  p.a * (logRatio D (r.inv t) (-(t : ℝ)) w).im - p.σ * (logDeriv D (r.inv t) (-(t : ℝ)) w).im +
    p.b * (logRatio D (r.inv t) (-(t : ℝ)) w).re

theorem chartTerm_step (he : e.generated) (p : Seed) (s : ℝ) (t : ℝ≥0) {z : ℂ}
    (hz : z ∈ e.exterior (s + t)) :
    corr p (e.inward s) t (e.jCoord (s + t) z) + e.chartTerm p (s + t) z = e.chartTerm p s z := by
  set w := e.jCoord (s + t) z with hwd
  have hw : w ∈ (puncDisc : Set ℂ) := jCoord_mem (rd he (s + t)) hz
  have hG := inv_mem_punc he s t hw
  have hc : chart (e.inv (s + t)) w = z := chart_jCoord (rd he (s + t)) hz
  have hc' : chart (e.inv s) ((e.inward s).inv t w) = z := by rw [← chart_step he s t hw, hc]
  obtain ⟨h1, h2⟩ := extLogs_step he s t w hw.1
  have hJ : logDeriv D ((e.inward s).inv t) (-(t : ℝ)) w = N29_1.jacobianIntegral (e.inward s).W t w :=
    N29_1.logDeriv_eq_jacobianIntegral (contOn_inward he s t) hw.1
  have hQ : ∀ u : ℝ, ∀ v ∈ (puncDisc : Set ℂ), extQ e u v =
      e.extLog u (fun x => x * e.jCoord u x / Real.exp u) (chart (e.inv u) v) :=
    fun u v hv => extDisc_of_ne _ hv.2
  have hL : ∀ u : ℝ, ∀ v ∈ (puncDisc : Set ℂ), extL e u v =
      e.extLog u (fun x => -x ^ 2 * deriv (e.jCoord u) x / Real.exp u) (chart (e.inv u) v) :=
    fun u v hv => extDisc_of_ne _ hv.2
  rw [show radialInv (e.inward s).W t w = (e.inward s).inv t w from rfl, hQ _ w hw, hQ s _ hG, hc,
    hc'] at h1
  rw [show radialInv (e.inward s).W t w = (e.inward s).inv t w from rfl, hL _ w hw, hL s _ hG, hc,
    hc', ← hJ] at h2
  unfold corr PlaneRay.chartTerm
  simp only [h1, h2, show radialInv (e.inward s).W t = (e.inward s).inv t from rfl, Complex.sub_im,
    Complex.sub_re, Complex.ofReal_im, Complex.ofReal_re]
  ring

theorem contOn_corr (he : e.generated) (p : Seed) (s : ℝ) (t : ℝ≥0) :
    ContinuousOn (corr p (e.inward s) t) D := by
  have hW := contOn_inward he s t
  have h1 : ContinuousOn (logRatio D ((e.inward s).inv t) (-(t : ℝ))) D :=
    (logRatio_radialInv hW).1.continuousOn
  have h2 : ContinuousOn (logDeriv D ((e.inward s).inv t) (-(t : ℝ))) D :=
    (N21_1Pair.radialInv_logDeriv_spec hW).1.continuousOn
  exact ((continuousOn_const.mul (Complex.continuous_im.comp_continuousOn h1)).sub
    (continuousOn_const.mul (Complex.continuous_im.comp_continuousOn h2))).add
      (continuousOn_const.mul (Complex.continuous_re.comp_continuousOn h1))

section Window

variable {W : Window}

theorem jd (he : e.generated) {s : ℝ} (hW : points W ⊆ e.exterior s) :
    DifferentiableOn ℂ (e.jCoord s) (points W) := (differentiableOn_jCoord (rd he s)).mono hW

theorem ji (he : e.generated) {s : ℝ} (hW : points W ⊆ e.exterior s) :
    InjOn (e.jCoord s) (points W) := fun x hx y hy h => by
  rw [← chart_jCoord (rd he s) (hW hx), h, chart_jCoord (rd he s) (hW hy)]

theorem jm (he : e.generated) {s : ℝ} (hW : points W ⊆ e.exterior s) :
    MapsTo (e.jCoord s) (points W) (points dWin) := fun x hx => by
  rw [N21_1Pair.points_diskWin]; exact (jCoord_mem (rd he s) (hW hx)).1

theorem contOn_chartTerm (he : e.generated) (p : Seed) {s : ℝ} (hW : points W ⊆ e.exterior s) :
    ContinuousOn (e.chartTerm p s) (points W) := (continuousOn_chartTerm (rd he s) p).mono hW

/-- The plane field on `W` read from the disk field at the time `s`. -/
def planeField (W : Window) (e : PlaneRay) (p : Seed) (s : ℝ) (k : DiskField) : Fld W :=
  pullAdd W (e.jCoord s) (e.chartTerm p s) k

theorem planeField_shift (he : e.generated) (p : Seed) {s : ℝ} (hW : points W ⊆ e.exterior s)
    (k : DiskField) (c : ℝ) : planeField W e p s (shift k c) = shift (planeField W e p s k) c := by
  have h := pullAdd_shift (jd he hW) (ji he hW) (jm he hW) (contOn_chartTerm he p hW) c 0
    (fun z _ => (sub_zero _).symm) k
  rw [sub_zero] at h
  exact h

/-- The disk field at `s` and its rechart after the time `t` give the same plane field. -/
theorem field_step (he : e.generated) (p : Seed) (s : ℝ) (t : ℝ≥0)
    (hW : points W ⊆ e.exterior (s + t)) (k : DiskField) :
    planeField W e p (s + t) ((e.inward s).rechart p.a p.σ p.b t k) = planeField W e p s k := by
  have hWs := contOn_inward he s t
  have hD : points dWin = D := N21_1Pair.points_diskWin
  unfold planeField
  show pullAdd W (e.jCoord (s + t)) (e.chartTerm p (s + t))
    (pullAdd dWin ((e.inward s).inv t) (corr p (e.inward s) t) k) = _
  rw [N4_6FieldCompose.pullAdd_comp (by rw [hD]; exact radialInv_differentiableOn hWs)
    (by rw [hD]; exact RadGen.injOn_radialInv hWs)
    (by rw [hD]; exact fun w hw => radialDomain_subset_D ((RadGen.bijOn_radialInv hWs).mapsTo hw))
    (by rw [hD]; exact contOn_corr he p s t) (jd he hW) (ji he hW) (jm he hW)
    (contOn_chartTerm he p hW)]
  exact pullAdd_congr_window k (fun z hz => jCoord_step he s t (hW hz))
    (fun z hz => chartTerm_step he p s t (hW hz))

theorem chart_conf (he : e.generated) (s : ℝ) :
    DifferentiableOn ℂ (localCoord (e.inv s)) (points punctured) ∧
    InjOn (localCoord (e.inv s)) (points punctured) ∧
    MapsTo (localCoord (e.inv s)) (points punctured) (e.exterior s) := by
  have hF := isConformalBijection_chart (rd he s)
  rw [points_punctured]
  refine ⟨hF.1, hF.2.injOn, ?_⟩
  rw [← exterior_eq (rd he s)]
  exact fun w hw => ⟨w, hw, rfl⟩

theorem contOn_chart_back (he : e.generated) (p : Seed) (s : ℝ) :
    ContinuousOn (fun z => -e.chartTerm p s (localCoord (e.inv s) z)) (points punctured) :=
  ((continuousOn_chartTerm (rd he s) p).comp (chart_conf he s).1.continuousOn
    (chart_conf he s).2.2).neg

/-- The plane rechart returns the disk field that made the plane field, tested where the pushed
test lies in the window `W`. -/
theorem chart_back (he : e.generated) (p : Seed) {s : ℝ} (hW : points W ⊆ e.exterior s)
    (H : PlaneField) (k : DiskField) (c : ℝ)
    (hH : restrictField W H = shift (planeField W e p s k) c) (ψ : Test punctured)
    (hψ : localCoord (e.inv s) '' tsupport (ψ : ℂ → ℝ) ⊆ points W) :
    pullAdd punctured (localCoord (e.inv s)) (fun z => -e.chartTerm p s (localCoord (e.inv s) z)) H ψ
      = shift (restrictField punctured k) c ψ := by
  obtain ⟨hd, hi, hm⟩ := chart_conf he s
  have hmU : MapsTo (localCoord (e.inv s)) (points punctured) (points (⊤ : Window)) :=
    fun _ _ => trivial
  obtain ⟨φ, hφ, hs⟩ := exists_push (U := ⊤) hd hi hmU ψ
  obtain ⟨φW, hφW⟩ := exists_test_window φ (hs.trans hψ)
  have hsub : punctured ≤ dWin := interior_mono sdiff_subset
  have hzero : ∀ z ∉ points punctured, ψ z = 0 := fun z hz =>
    image_eq_zero_of_notMem_tsupport fun h => hz (ψ.tsupport_subset h)
  obtain ⟨ψD, hψD⟩ := exists_test_window (W := dWin) ψ (ψ.tsupport_subset.trans hsub)
  have hWW : ∀ y, φ y ≠ 0 → y ∈ points W := fun y hy => hψ (hs (subset_tsupport _ hy))
  -- the push of `φ` back into the disk is `ψ`
  have hWsub : points W ⊆ e.exterior s := hW
  have hback : IsPush (e.jCoord s) W φ ψ := by
    refine hφ.inv hd hi hzero hWW ?_ ?_
    · refine hWsub.trans ?_
      rw [points_punctured, ← exterior_eq (rd he s)]
      exact subset_rfl
    · intro z hz
      rw [points_punctured] at hz
      exact jCoord_chart (rd he s) hz
  have hback' : IsPush (e.jCoord s) W φW ψD := by rw [hφW, hψD]; exact hback
  have h1 : H φ = restrictField W H φW := (restrict_eval le_top H φW φ hφW.symm).symm
  have h2 : planeField W e p s k φW = k ψD + ∫ z, e.chartTerm p s z * φW z :=
    hback'.apply (jd he hW) (ji he hW) (jm he hW) (contOn_chartTerm he p hW) k
  have h3 : ∫ z, e.chartTerm p s z * φ z = ∫ z, e.chartTerm p s (localCoord (e.inv s) z) * ψ z :=
    hφ.integral hd hi hmU _
  have h4 : mass φW = mass ψ := by
    rw [← hφ.mass hd hi hmU]; unfold mass; rw [hφW]
  rw [hφ.apply hd hi hmU (contOn_chart_back he p s) H, h1, hH, shift_apply, h2, hφW, h3, h4,
    shift_apply, restrict_eval hsub k ψ ψD hψD]
  simp only [neg_mul, integral_neg]
  ring

end Window

theorem seed_a (p : Seed) (w v : ℝ) : (CircleWord.reciprocal w v p.ρ).strength p.q = p.a := by
  have h : (CircleWord.reciprocal w v p.ρ).total = p.ρ := by
    show ∑ i : Fin 1, _ = _
    simp [CircleWord.ρ, CircleWord.reciprocal]
  unfold CircleWord.strength
  rw [h]
  unfold Seed.a Seed.A Seed.r Seed.σ fullTurn lam InteractingSLE.sleLambda
  have hπ := Real.pi_ne_zero
  by_cases hq : Real.sqrt p.q = 0
  · simp [hq]; ring
  · field_simp
    ring

/-- The exterior mean read from the survivor mean of the inward path. -/
theorem mean_step (he : e.generated) {p : Seed} (hq : 0 < p.q) (s : ℝ) (t : ℝ≥0) {m : ℤ}
    (hm : e.U s - fracTurn (e.U s) = 2 * π * m) {z : ℂ} (hz : z ∈ e.exterior (s + t)) :
    e.extMean p (s + t) z + m * -p.r =
      (e.inward s).survivorMean (e.initial p.ρ s) p.q p.b p.C t (e.jCoord s z) + e.chartTerm p s z := by
  set w := e.jCoord (s + t) z with hwd
  have hw : w ∈ (puncDisc : Set ℂ) := jCoord_mem (rd he (s + t)) hz
  have h1 := N21_1Pair.radial_rechart_mean (cont_inward he s) (e.initial p.ρ s) p.q p.b p.C t hw.1
  rw [show (e.initial p.ρ s).strength p.q = p.a from seed_a p _ _, jCoord_step he s t hz] at h1
  have h2 := chartTerm_step he p s t hz
  have h3 : (e.inward s).atCut (e.initial p.ρ s) t =
      CircleWord.reciprocal (-e.U (s + t) + 2 * π * m) (-e.V (s + t) + 2 * π * m) p.ρ := by
    have hW : (e.inward s).W t = -e.U (s + t) + 2 * π * m := by
      show -fracTurn (e.U s) - (e.U (s + t) - e.U s) = _
      linarith
    have hV : (e.inward s).V 0 t = -e.V (s + t) + 2 * π * m := by
      show (if (0 : ℕ) = 0 then (e.inward s).W t - e.X (s + t) else 0) = _
      rw [hW]; simp only [PlaneRay.V, ite_true]; ring
    show (⟨(e.inward s).W t, [((e.inward s).V 0 t, p.ρ, 1)]⟩ : CircleWord) = _
    rw [hW, hV]; rfl
  rw [h3, harmonic_turn hq] at h1
  unfold PlaneRay.extMean PlaneRay.lifted
  rw [← hwd]
  unfold corr at h2
  unfold Seed.r lam InteractingSLE.sleLambda
  have h4 : (p.ρ + 2) * (π / Real.sqrt p.q) = (p.ρ + 2) * π / Real.sqrt p.q := by ring
  rw [h4]
  unfold Seed.σ at h2
  linarith

end IGBlueprint.Lib.N21_2Fin
