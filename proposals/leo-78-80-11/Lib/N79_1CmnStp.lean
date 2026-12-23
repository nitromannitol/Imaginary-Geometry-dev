import IGBlueprint.Lib.N79_1CmnStpOne
import IGBlueprint.Lib.N79_1CmnInnRel
import IGBlueprint.Lib.N65_1FinPrj
import IGBlueprint.Lib.N51_1FinStp
import IGBlueprint.Lib.N22_1PrefixRead
import IGBlueprint.Lib.N21_2PlaneCode

/-!
# Node 79.1, `InnerEdge`: `StopStep`

The cut of modulus `s` on the path of the reference is taken at a stopping time. The stub at a time is a Borel function of the past of the radial
path (`rayOf_past`, `read_past`). The stubs with a coded ring map of modulus `s` form a Borel set (Lusin-Souslin), so "such a stub has come by
the time `t`" is a projection of a Borel set of the past (`known_hit`). There is at most one such stub (`one_time`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint IGBlueprint.AnnularCut
open IGBlueprint.QMarkov IGBlueprint.QLines
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N79_1CmnStp

open N79_1CmnInn
open IGBlueprint.Lib.N20_1Z (Hist)
open IGBlueprint.Lib.N20_0 (exteriorTipM measurable_exteriorTipM exteriorTipM_of_prefix continuous_of_generated planeCont)
open IGBlueprint.Lib.N21_2 (encodeRealPath decodePlane encodePlane measurable_encodeRealPath measurable_decodePlane decodePlane_encode)
open IGBlueprint.Lib.N22_1 (prefixRead measurable_prefixRead prefixRead_eq prefixRegular_of_cont)
open IGBlueprint.Lib.N79_1Disk IGBlueprint.Lib.N79_1RingCode IGBlueprint.Lib.N79_1Lwc

variable {I : AnnularCut} {r : Radial}

/-! ### The stub read from the past -/

/-- The driver of the glued ray, read from a history of the radial path. -/
def drv (I : AnnularCut) (h : Hist) : ℝ → ℝ := fun v =>
  if v ≤ I.time then (refRay I).U v else (refRay I).U I.time - (h.1 (v - I.time).toNNReal - h.1 0)

theorem measurable_drv : Measurable (drv I) := Measurable.of_eval fun v => by
  unfold drv
  split_ifs
  · exact measurable_const
  · exact measurable_const.sub (((measurable_pi_apply _).comp measurable_fst).sub ((measurable_pi_apply _).comp measurable_fst))

theorem glued_after {v : ℝ} (hv : I.time ≤ v) : glued I r v = (refRay I).U I.time - (r.W (v - I.time).toNNReal - r.W 0) := by
  unfold glued
  split_ifs with h
  · obtain rfl := le_antisymm h hv
    simp
  · rfl

/-- The past up to `t` gives the driver stopped at `t`. -/
theorem drv_past (t : ℝ≥0) : drv I (r.past t) = fun v => glued I r (min v (I.time + t)) := by
  funext v
  have ht := t.coe_nonneg
  unfold drv
  split_ifs with h
  · rw [min_eq_left (by linarith)]
    exact (ite_eq_left h).symm
  · have h1 : I.time ≤ v := (not_le.1 h).le
    rw [glued_after (le_min h1 (by linarith))]
    have h2 : min t (v - I.time).toNNReal = (min v (I.time + t) - I.time).toNNReal := by
      apply NNReal.coe_injective
      rw [NNReal.coe_min, Real.coe_toNNReal _ (by linarith), Real.coe_toNNReal _ (by linarith [le_min h1 (show I.time ≤ I.time + t by linarith)]),
        ← min_sub_sub_right, add_sub_cancel_left, min_comm]
    show _ - (r.W (min t (v - I.time).toNNReal) - r.W (min t 0)) = _
    rw [h2, min_eq_right zero_le]

/-- The glued ray stopped at `t`, read from a history. -/
def rayOf (I : AnnularCut) (t : ℝ≥0) (h : Hist) : PlaneRay :=
  decodePlane (encodeRealPath (drv I h), encodeRealPath (fun _ => 0),
    encodeRealPath (fun v => (exteriorTipM (drv I h) (min v (I.time + t))).re),
    encodeRealPath (fun v => (exteriorTipM (drv I h) (min v (I.time + t))).im))

theorem measurable_rayOf (t : ℝ≥0) : Measurable (rayOf I t) := by
  have h1 : ∀ v : ℝ, Measurable fun h : Hist => exteriorTipM (drv I h) (min v (I.time + t)) := fun v =>
    (measurable_exteriorTipM _).comp measurable_drv
  exact measurable_decodePlane.comp ((measurable_encodeRealPath.comp measurable_drv).prodMk (measurable_const.prodMk
    ((measurable_encodeRealPath.comp (Measurable.of_eval fun v => Complex.measurable_re.comp (h1 v))).prodMk
      (measurable_encodeRealPath.comp (Measurable.of_eval fun v => Complex.measurable_im.comp (h1 v))))))

/-- The glued ray stopped at `t`. -/
def stopRay (I : AnnularCut) (r : Radial) (t : ℝ≥0) : PlaneRay :=
  ⟨fun v => glued I r (min v (I.time + t)), fun _ => 0, fun v => (gluedRay I r).η (min v (I.time + t))⟩

theorem stopRay_cont (hg : (gluedRay I r).generated) (t : ℝ≥0) : stopRay I r t ∈ planeCont := by
  obtain ⟨h1, h2⟩ := continuous_of_generated hg
  have hm : Continuous fun v : ℝ => min v (I.time + t) := continuous_id.min continuous_const
  exact ⟨⟨h1.comp hm, h2.comp hm⟩, continuous_const⟩

theorem rayOf_past (hg : (gluedRay I r).generated) (t : ℝ≥0) : rayOf I t (r.past t) = stopRay I r t := by
  have hc := stopRay_cont hg t
  have h1 : ∀ v : ℝ, exteriorTipM (drv I (r.past t)) (min v (I.time + t)) = (gluedRay I r).η (min v (I.time + t)) := fun v => by
    refine exteriorTipM_of_prefix hg ?_ fun q hq => ?_
    · rw [drv_past]; exact hc.1.1
    · rw [drv_past]
      show cis (glued I r (min q (I.time + t))) = _
      rw [min_eq_left (hq.trans (min_le_right _ _))]
      rfl
  have h2 : (fun v => exteriorTipM (drv I (r.past t)) (min v (I.time + t))) = (stopRay I r t).η := funext h1
  have h3 : drv I (r.past t) = (stopRay I r t).U := drv_past t
  refine Eq.trans ?_ (decodePlane_encode hc)
  have key : ∀ (U : ℝ → ℝ) (η : ℝ → ℂ), U = (stopRay I r t).U → η = (stopRay I r t).η →
      decodePlane (encodeRealPath U, encodeRealPath (fun _ => 0), encodeRealPath (fun v => (η v).re), encodeRealPath (fun v => (η v).im)) =
        decodePlane (encodePlane (stopRay I r t)) := by
    rintro _ _ rfl rfl
    rfl
  exact key _ _ h3 h2

/-- The stub at the time `u ≤ t`, read from the past up to `t`. -/
theorem read_past (hg : (gluedRay I r).generated) {t u : ℝ≥0} (hu : u ≤ t) :
    prefixRead (I.time + u, rayOf I t (r.past t)) = (gluedRay I r).prefixTo (I.time + u) := by
  have h0 : Tendsto (stopRay I r t).η atBot (𝓝 0) := by
    refine Tendsto.congr' ?_ (hg 0).1
    filter_upwards [eventually_le_atBot (I.time + t)] with v hv
    show _ = (gluedRay I r).η (min v (I.time + t))
    rw [min_eq_left hv]
  rw [rayOf_past hg, prefixRead_eq (prefixRegular_of_cont (stopRay_cont hg t) h0)]
  refine N1_2.ofFun_congr fun v hv => ?_
  have h1 : (u : ℝ) ≤ t := hu
  show (if v ≤ 0 then pt 0 else pt ((gluedRay I r).η (min (I.time + u + Real.log v) (I.time + t)))) = _
  rw [min_eq_left (by linarith [Real.log_nonpos hv.1 hv.2])]

/-! ### The stubs of modulus `s` -/

/-- A cut with given stub, time, driver and force. -/
def cutOf (I : AnnularCut) (s : ℝ) (q : Curve × ℝ × ℝ × ℝ) : AnnularCut := ⟨I.outer, q.1, q.2.1, s, q.2.2.1, q.2.2.2⟩

theorem measurable_cutOf (s : ℝ) : Measurable (cutOf I s) := by
  refine measurable_comap_iff.2 ?_
  exact measurable_const.prodMk (measurable_fst.prodMk (measurable_snd.fst.prodMk (measurable_const.prodMk measurable_snd.snd)))

/-- At the time `u` the stub has a coded ring map of modulus `s`. -/
def Hit (I : AnnularCut) (s : ℝ) (r : Radial) (u : ℝ≥0) : Prop :=
  ∃ (d F : ℝ) (f : Maps) (κ : Code), (cutOf I s ((gluedRay I r).prefixTo (I.time + u), I.time + u, d, F), f, κ) ∈ CutGraph

/-- "Such a stub has come by the time `t`" is known at the time `t`. -/
theorem known_hit (s : ℝ) (t : ℝ≥0) {P : Measure Radial} [IsFiniteMeasure P] (hP : ∀ᵐ r ∂P, (gluedRay I r).generated) :
    Known P (observed fun r : Radial => r.past t) {r | ∃ u ≤ t, Hit I s r u} := by
  obtain ⟨D, f₀, κ₀, hD, -, -, h1, h2⟩ := exists_param meas_a meas_b meas_c QMeas.cut_modulus
  have hmem : ∀ J : AnnularCut, J ∈ D ↔ ∃ (f : Maps) (κ : Code), (J, f, κ) ∈ CutGraph := fun J =>
    ⟨fun h => ⟨_, _, h1 J h⟩, fun ⟨f, κ, h⟩ => (h2 J f κ h).1⟩
  have hm := N20_1Z.measurable_past t
  have hu : Measurable fun q : Hist × ℝ≥0 × ℝ × ℝ => I.time + (q.2.1 : ℝ) :=
    measurable_const.add (measurable_coe_nnreal_real.comp measurable_snd.fst)
  set R : Set (Hist × ℝ≥0 × ℝ × ℝ) := {q | q.2.1 ≤ t ∧
    cutOf I s (prefixRead (I.time + q.2.1, rayOf I t q.1), I.time + q.2.1, q.2.2.1, q.2.2.2) ∈ D} with hR
  have hRm : MeasurableSet R := by
    refine (measurableSet_le measurable_snd.fst measurable_const).inter ?_
    refine ((measurable_cutOf s).comp ((measurable_prefixRead.comp (hu.prodMk ((measurable_rayOf t).comp measurable_fst))).prodMk
      (hu.prodMk measurable_snd.snd))) hD
  obtain ⟨B, hB, hBe⟩ := N65_1Fin.proj_any hRm (P.map fun r : Radial => r.past t)
  refine ⟨(fun r : Radial => r.past t) ⁻¹' B, ⟨B, hB, rfl⟩, ?_⟩
  filter_upwards [hP, ae_of_ae_map hm.aemeasurable hBe] with r hg h3
  have h4 : (∃ y, (r.past t, y) ∈ R) ↔ r.past t ∈ B := iff_of_eq h3
  rw [mem_preimage, ← h4]
  constructor
  · rintro ⟨u, hu, d, F, h⟩
    refine ⟨(u, d, F), hu, ?_⟩
    show cutOf I s (prefixRead (I.time + u, rayOf I t (r.past t)), _) ∈ D
    rw [read_past hg hu, hmem]
    exact h
  · rintro ⟨⟨u, d, F⟩, hu, h⟩
    change cutOf I s (prefixRead (I.time + u, rayOf I t (r.past t)), _) ∈ D at h
    rw [read_past hg hu, hmem] at h
    exact ⟨u, hu, d, F, h⟩

/-- Two cuts on the glued ray with one outer observation and one modulus are at one time. -/
theorem time_unique (hg : (gluedRay I r).generated) {u u' : ℝ≥0} {J J' : AnnularCut} (h1 : ∃ (f : Maps) (κ : Code), (J, f, κ) ∈ CutGraph)
    (h2 : ∃ (f : Maps) (κ : Code), (J', f, κ) ∈ CutGraph) (h3 : J'.outer = J.outer) (h4 : J'.modulus = J.modulus)
    (h5 : J.stub = (gluedRay I r).prefixTo (I.time + u)) (h6 : J'.stub = (gluedRay I r).prefixTo (I.time + u')) : u = u' := by
  obtain ⟨f, κ, h1⟩ := h1
  obtain ⟨f', κ', h2⟩ := h2
  have h7 : I.time + (u : ℝ) = I.time + u' := one_time h1 h2 h3 h4 hg h5 h6
  have h8 : (u : ℝ) = u' := by linarith
  exact NNReal.coe_injective h8

theorem hit_unique {s : ℝ} (hg : (gluedRay I r).generated) {u u' : ℝ≥0} (h : Hit I s r u) (h' : Hit I s r u') : u = u' := by
  have hh : ∀ v, Hit I s r v → ∃ J : AnnularCut, (∃ (f : Maps) (κ : Code), (J, f, κ) ∈ CutGraph) ∧ J.outer = I.outer ∧ J.modulus = s ∧
      J.stub = (gluedRay I r).prefixTo (I.time + v) := fun v hv => by
    obtain ⟨d, F, h1⟩ := hv
    exact ⟨_, h1, rfl, rfl, rfl⟩
  obtain ⟨J, h1, h2, h3, h4⟩ := hh u h
  obtain ⟨J', h1', h2', h3', h4'⟩ := hh u' h'
  exact time_unique hg h1 h1' (h2'.trans h2.symm) (h3'.trans h3.symm) h4 h4'

/-- The time of the stub of modulus `s`, not later than `N`. -/
def hitTime (I : AnnularCut) (s : ℝ) (N : ℕ) (r : Radial) : ℝ≥0 :=
  if h : ∃ u : ℝ≥0, u ≤ N ∧ Hit I s r u then Classical.choose h else N

theorem hitTime_eq {s : ℝ} {N : ℕ} (hg : (gluedRay I r).generated) {u : ℝ≥0} (hu : u ≤ N) (h : Hit I s r u) : hitTime I s N r = u := by
  have hex : ∃ u : ℝ≥0, u ≤ N ∧ Hit I s r u := ⟨u, hu, h⟩
  unfold hitTime
  rw [dite_eq_left hex]
  exact hit_unique hg (Classical.choose_spec hex).2 h

theorem stop_hitTime (s : ℝ) (N : ℕ) {P : Measure Radial} [IsFiniteMeasure P] (hP : ∀ᵐ r ∂P, (gluedRay I r).generated) :
    RecordStop P Radial.past (hitTime I s N) := by
  refine N51_1Fin.stop_of_known fun t => ?_
  rcases lt_or_ge t (N : ℝ≥0) with ht | ht
  · obtain ⟨B, hB, he⟩ := known_hit (I := I) s t hP
    refine ⟨B, hB, ?_⟩
    filter_upwards [hP, he] with r hg h1
    rw [← h1]
    constructor
    · intro h
      by_cases hex : ∃ u : ℝ≥0, u ≤ N ∧ Hit I s r u
      · obtain ⟨u, hu, h2⟩ := hex
        have h3 : hitTime I s N r ≤ t := h
        rw [hitTime_eq hg hu h2] at h3
        exact ⟨u, h3, h2⟩
      · have h3 : hitTime I s N r ≤ t := h
        unfold hitTime at h3
        rw [dite_eq_right hex] at h3
        exact absurd h3 (not_le.2 ht)
    · rintro ⟨u, hu, h2⟩
      show hitTime I s N r ≤ t
      rw [hitTime_eq hg (hu.trans ht.le) h2]
      exact hu
  · refine ⟨univ, @MeasurableSet.univ _ (observed fun r : Radial => r.past t), ae_of_all _ fun r => ?_⟩
    refine ⟨fun _ => mem_univ _, fun _ => ?_⟩
    show hitTime I s N r ≤ t
    unfold hitTime
    split_ifs with h
    · exact (Classical.choose_spec h).1.trans ht
    · exact ht

/-- **The cut of modulus `s` on the path is taken at a stopping time.** -/
theorem stopStep : StopStep := by
  intro p I s N hp hI hs _
  have ht : TipRead I := N79_1Cmn.tipRead hI
  have : IsProbabilityMeasure (radial p.q 0 (refWord p I)) :=
    N21_1Parts.isProbabilityMeasure_radial hp.1.1 (ref_ordered p I hp hI hs ht)
  have hg := (ref_glue p I hp hI hs ht).mono fun r hr => hr.1
  refine ⟨hitTime I s N, stop_hitTime s N hg, ?_⟩
  filter_upwards [hg] with r hr
  intro x J _ hJ hJs hJN
  have hlag := lag_time hJ
  obtain ⟨A, -, -, -, -, -, hgr, -, -, hst⟩ := hJ
  obtain ⟨f, κ, hG, -⟩ := cut_graph hgr.2.1
  have hN : lag I J ≤ N := by
    rw [← NNReal.coe_le_coe, NNReal.coe_natCast]
    linarith
  refine (hitTime_eq hr hN ⟨J.driver, J.force, f, κ, ?_⟩).symm
  have e : cutOf I s ((gluedRay I r).prefixTo (I.time + lag I J), I.time + lag I J, J.driver, J.force) = J := by
    rw [← hlag, ← hst, ← hJs]
    unfold cutOf
    rw [← hgr.1]
  rw [e]
  exact hG

end IGBlueprint.Lib.N79_1CmnStp
