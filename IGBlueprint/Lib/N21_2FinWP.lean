import IGBlueprint.Lib.N21_2FinFiber
import IGBlueprint.Lib.N21_2FinFarVar
import IGBlueprint.Lib.N25_2GffLaw
import IGBlueprint.Lib.N21_1DiskKilled
import IGBlueprint.Lib.N21_2FinKnown

/-! # Node 21.2: the plane field read from the disk field has the whole-plane characters

`jt_char`: under the joint law at the time `-n`, the plane field on `farWin n` has the characters
of the whole-plane field modulo `r`. The proof moves the cut to `-N` and lets `N → ∞`. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N21_2Fin

open N20_0 N21_3

/-! ## Characters of the disk field -/

theorem gffLaw_char {m : ℂ → ℝ} (hm : LocallyIntegrableOn m (points dWin)) (ψ : Test dWin) :
    ∫ k, cis (k ψ) ∂gffLaw dWin m = charGaussian (∫ z, m z * ψ z) (greenCov (points dWin) ψ ψ) := by
  obtain ⟨hP, hid, hG⟩ := N25_2.gff_gffLaw N21_1Pair.diskWin_admissible hm
  let X : Fld dWin → ℝ := fun k => k ψ - ∫ z, m z * ψ z
  have hXG : HasGaussianLaw X (gffLaw dWin m) := hG.gaussian.hasGaussianLaw_eval ψ
  have hXm : AEMeasurable X (gffLaw dWin m) := (hG.measurable ψ).aemeasurable
  have hc : ∫ k, X k ∂gffLaw dWin m = 0 := hG.centered ψ
  have hvar : Var[X; gffLaw dWin m] = greenCov (points dWin) ψ ψ := by
    rw [← covariance_self hXm]; exact hG.covariance_eq ψ ψ
  have e1 : ∫ k, cis (X k) ∂gffLaw dWin m = charFun ((gffLaw dWin m).map X) 1 := by
    rw [charFun_apply_real, integral_map hXm (by fun_prop)]
    simp [cis]
  have e2 : ∫ k, cis (X k) ∂gffLaw dWin m = charGaussian 0 (greenCov (points dWin) ψ ψ) := by
    rw [e1, hXG.map_eq_gaussianReal, charFun_gaussianReal, hc,
      Real.coe_toNNReal _ (variance_nonneg _ _)]
    simp only [hvar]
    unfold charGaussian
    push_cast
    ring_nf
  have e3 : ∀ k : Fld dWin, cis (k ψ) = cis (∫ z, m z * ψ z) * cis (X k) := fun k => by
    rw [← N21_2.cis_add]; congr 1; show _ = _ + (k ψ - _); ring
  simp only [e3]
  rw [integral_const_mul, e2]
  unfold charGaussian cis
  rw [← Complex.exp_add]
  congr 1
  push_cast; ring

theorem cis_charGaussian (a m v : ℝ) : cis a * charGaussian m v = charGaussian (m + a) v := by
  unfold charGaussian cis
  rw [← Complex.exp_add]
  congr 1
  push_cast; ring

theorem charGaussian_turn (m v : ℝ) (n : ℤ) : charGaussian (m + 2 * π * n) v = charGaussian m v := by
  rw [← cis_charGaussian, N21_2.cis_int, one_mul]

/-! ## Dependence on the past -/

theorem trace_past {e e' : PlaneRay} {s : ℝ} (h : ∀ t ≤ s, e'.η t = e.η t) : e'.trace s = e.trace s := by
  unfold PlaneRay.trace
  congr 1
  exact image_congr fun t ht => h t ht

theorem inv_past {e e' : PlaneRay} {s : ℝ} (h : e'.trace s = e.trace s) : e'.inv s = e.inv s := by
  unfold PlaneRay.inv; rw [h]

theorem jCoord_past {e e' : PlaneRay} {s : ℝ} (h : e'.trace s = e.trace s) :
    e'.jCoord s = e.jCoord s := by
  unfold PlaneRay.jCoord PlaneRay.j; rw [inv_past h]

theorem exterior_past {e e' : PlaneRay} {s : ℝ} (h : e'.trace s = e.trace s) :
    e'.exterior s = e.exterior s := by
  unfold PlaneRay.exterior PlaneRay.domain; rw [h]

theorem chartTerm_past {e e' : PlaneRay} {s : ℝ} (h : e'.trace s = e.trace s) (p : Seed) :
    e'.chartTerm p s = e.chartTerm p s := by
  funext z
  unfold PlaneRay.chartTerm PlaneRay.extLog
  rw [jCoord_past h, exterior_past h]

theorem planeField_past {e e' : PlaneRay} {s : ℝ} (h : e'.trace s = e.trace s) (W : Window)
    (p : Seed) (k : DiskField) : planeField W e' p s k = planeField W e p s k := by
  unfold planeField
  rw [jCoord_past h, chartTerm_past h]

theorem planeField_moved {e : PlaneRay} (he : e.generated) (p : Seed) {s t : ℝ} (hst : s ≤ t)
    {W : Window} (hW : points W ⊆ e.exterior t) (k : DiskField) :
    planeField W e p t (moved p s t e k) = shift (planeField W e p s k) (-(turnsAt e s t * p.r)) := by
  have h1 : s + ((t - s).toNNReal : ℝ) = t := by
    rw [Real.coe_toNNReal _ (sub_nonneg.2 hst)]; ring
  unfold moved
  rw [planeField_shift he p hW]
  congr 1
  have h2 := field_step he p s (t - s).toNNReal (W := W) (by rw [h1]; exact hW) k
  rwa [h1] at h2

/-! ## The mean over one record -/

/-- The turn between the two normalizations of the exterior mean. -/
theorem harmonic_initial (e : PlaneRay) {p : Seed} (hq : 0 < p.q) (s : ℝ) : ∃ m : ℤ, ∀ w : ℂ,
    (e.initial p.ρ s).harmonic p.q p.C w = (e.lifted p.ρ s).harmonic p.q p.C w - m * p.r := by
  have h := wind_spec (-e.U s)
  rw [neg_neg] at h
  refine ⟨wind (-e.U s), fun w => ?_⟩
  have h1 : e.initial p.ρ s = CircleWord.reciprocal (-e.U s + 2 * π * wind (-e.U s))
      (-e.V s + 2 * π * wind (-e.U s)) p.ρ := by
    unfold PlaneRay.initial PlaneRay.v PlaneRay.w PlaneRay.V
    rw [h]
    congr 1
    linarith
  rw [h1, harmonic_turn hq, seed_r]
  rfl

theorem contOn_extMean {e : PlaneRay} (he : e.generated) (p : Seed) {s : ℝ} {W : Window}
    (hW : points W ⊆ e.exterior s) : ContinuousOn (e.extMean p s) (points W) := by
  refine ContinuousOn.add ?_ (contOn_chartTerm he p hW)
  refine ContinuousOn.comp (g := (e.lifted p.ρ s).harmonic p.q p.C) (f := e.jCoord s)
    (t := Metric.ball 0 1) ?_ (jd he hW).continuousOn fun z hz =>
    (jCoord_mem (rd he s) (hW hz)).1
  exact fun w hw => (harmonicOnNhd_harmonic (e.lifted p.ρ s) p.q p.C w hw).1.continuousAt.continuousWithinAt

theorem integrable_window {W : Window} (φ : Test W) {g : ℂ → ℝ} (hg : ContinuousOn g (points W)) :
    Integrable fun z => g z * φ z := by
  have hzero : ∀ z ∉ tsupport (φ : ℂ → ℝ), φ z = 0 := fun z hz => image_eq_zero_of_notMem_tsupport hz
  have hc : Continuous fun z => g z * φ z := by
    refine continuous_iff_continuousAt.2 fun z => ?_
    by_cases hz : z ∈ points W
    · exact ((hg z hz).continuousAt (W.isOpen.mem_nhds hz)).mul φ.continuous.continuousAt
    · have h1 : (fun z => g z * φ z) =ᶠ[𝓝 z] fun _ => 0 := by
        filter_upwards [(isClosed_tsupport _).isOpen_compl.mem_nhds
          fun h => hz (φ.tsupport_subset h)] with w hw
        rw [hzero w hw, mul_zero]
      exact continuousAt_const.congr h1.symm
  exact hc.integrable_of_hasCompactSupport φ.hasCompactSupport.mul_left

variable {p : Seed} [hg : Fact p.good]
variable {L : CircleWord → Measure DiskPair} (K : Kernel CircleWord DiskPair) [IsMarkovKernel K]

omit [IsMarkovKernel K] in
/-- **The characters of the plane field over one record.** -/
theorem record_char (hL : DiskKernels p.q p.b p.C L) (hK : ∀ a : CircleWord, a.ordered → K a = L a)
    {e : PlaneRay} (he : e.generated) {s : ℝ} {W : Window} (hW : points W ⊆ e.exterior s)
    {φ : Test W} (hφ : resonant p.r φ) :
    ∫ x, cis (planeField W e p s x.2 φ) ∂K (e.initial p.ρ s) =
      charGaussian (∫ z, e.extMean p s z * φ z) (greenCov (e.outside s) φ φ) := by
  have ha := (legal_initial he p.ρ s).ordered
  obtain ⟨ψ, hψ, -⟩ := exists_push (U := dWin) (jd he hW) (ji he hW) (jm he hW) φ
  obtain ⟨m, hm⟩ := harmonic_initial e hg.out.1 s
  have hsnd : (K (e.initial p.ρ s)).map Prod.snd = gffLaw dWin ((e.initial p.ρ s).harmonic p.q p.C) := by
    rw [hK _ ha]; exact (hL.2 _ ha).1.2
  have h1 : ∀ x : DiskPair, cis (planeField W e p s x.2 φ) =
      cis (∫ z, e.chartTerm p s z * φ z) * cis (x.2 ψ) := fun x => by
    rw [← N21_2.cis_add]
    congr 1
    unfold planeField
    rw [hψ.apply (jd he hW) (ji he hW) (jm he hW) (contOn_chartTerm he p hW)]
    ring
  have hcm : Measurable fun k : DiskField => cis (k ψ) :=
    N21_2.continuous_cis.measurable.comp (LQGMetric.measurable_distOn_iff.1 measurable_id ψ)
  have h2 : ∫ x, cis (x.2 ψ) ∂K (e.initial p.ρ s) =
      charGaussian (∫ z, (e.initial p.ρ s).harmonic p.q p.C z * ψ z) (greenCov (points dWin) ψ ψ) := by
    rw [← gffLaw_char (N21_1Pair.locallyIntegrable_diskHarmonic _ _ _), ← hsnd,
      integral_map measurable_snd.aemeasurable hcm.aestronglyMeasurable]
  have h3 : greenCov (e.outside s) φ φ = greenCov (points dWin) ψ ψ := by
    have h := green_step he s 0 hW hψ
    rw [NNReal.coe_zero, add_zero, N21_1Pair.radial_residual_zero ((inward_valid he s).2 0
      (show ((0 : ℝ≥0) : ℝ≥0∞) < ⊤ from ENNReal.coe_lt_top))] at h
    rw [h, N21_1Pair.points_diskWin]
  have i1 := integrable_window φ (contOn_extMean he p hW)
  have i2 := integrable_window φ (contOn_chartTerm he p hW)
  have i3 : Integrable (φ : ℂ → ℝ) := φ.continuous.integrable_of_hasCompactSupport φ.hasCompactSupport
  have h4 : (∫ z, (e.initial p.ρ s).harmonic p.q p.C z * ψ z) + (∫ z, e.chartTerm p s z * φ z) =
      (∫ z, e.extMean p s z * φ z) - m * (p.r * mass φ) := by
    rw [hψ.integral (jd he hW) (ji he hW) (jm he hW)]
    have e1 : (fun z => (e.initial p.ρ s).harmonic p.q p.C (e.jCoord s z) * φ z) = fun z =>
        e.extMean p s z * φ z - e.chartTerm p s z * φ z - m * p.r * φ z := by
      funext z; rw [hm]; unfold PlaneRay.extMean; ring
    have s1 := integral_sub (i1.sub i2) (i3.const_mul (m * p.r))
    have s2 := integral_sub i1 i2
    simp only [Pi.sub_apply] at s1
    rw [e1, s1, s2, integral_const_mul]
    unfold mass; ring
  obtain ⟨n, hn⟩ := hφ
  simp only [h1]
  rw [integral_const_mul, h2, h3, cis_charGaussian, h4, hn,
    show (∫ z, e.extMean p s z * φ z) - m * (2 * π * n) =
      (∫ z, e.extMean p s z * φ z) + 2 * π * ((-(m * n) : ℤ) : ℝ) by push_cast; ring,
    charGaussian_turn]

/-! ## The limit of the characters -/

theorem norm_charGaussian (m v : ℝ) : ‖charGaussian m v‖ = Real.exp (-v / 2) := by
  unfold charGaussian
  rw [Complex.norm_exp]
  congr 1
  simp
  ring

/-- The value of the whole-plane character. -/
def planeChar {W : Window} (φ : Test W) : ℂ :=
  if mass φ = 0 then charGaussian 0 (LQGMetric.logCov φ φ) else 0

/-- **Far from the hull the characters over one record are nearly those of the whole plane.** -/
theorem far_char (p : Seed) {n : ℕ} (φ : Test (farWin n)) {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, n ≤ N ∧ ∀ e : PlaneRay, e.generated →
      ‖charGaussian (∫ z, e.extMean p (-(N : ℝ)) z * φ z)
        (greenCov (e.outside (-(N : ℝ))) φ φ) - planeChar φ‖ ≤ ε := by
  set ρ : ℝ := 4 * Real.exp (-(n : ℝ)) with hρdef
  have hρ : 0 < ρ := by positivity
  have hφρ : ∀ z ∈ tsupport (φ : ℂ → ℝ), ρ ≤ ‖z‖ := fun z hz => le_of_lt (φ.tsupport_subset hz)
  set A := ∫ z, |φ z| with hA
  have hA0 : 0 ≤ A := integral_nonneg fun _ => abs_nonneg _
  have hE : Tendsto (fun N : ℕ => Real.exp (-(N : ℝ))) atTop (𝓝 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero.comp tendsto_natCast_atTop_atTop
  have h161 : ∀ᶠ N : ℕ in atTop, 161 * Real.exp (-(N : ℝ)) ≤ ρ := by
    have := hE.const_mul 161
    rw [mul_zero] at this
    exact ((tendsto_order.1 this).2 ρ hρ).mono fun _ h => h.le
  have hgreen : ∀ N : ℕ, n ≤ N → 161 * Real.exp (-(N : ℝ)) ≤ ρ → ∀ e : PlaneRay, e.generated →
      |greenCov (e.outside (-(N : ℝ))) φ φ - farVar φ (-(N : ℝ))| ≤
        130 * Real.exp (-(N : ℝ)) / ρ * A ^ 2 := fun N hN h e he =>
    far_green φ he hρ (by linarith [Real.exp_pos (-(N : ℝ))])
      (farWin_subset' (neg_le_neg (Nat.cast_le.2 hN)) e he) hφρ
  have hB : Tendsto (fun N : ℕ => 130 * Real.exp (-(N : ℝ)) / ρ * A ^ 2) atTop (𝓝 0) := by
    have := ((hE.const_mul 130).div_const ρ).mul_const (A ^ 2)
    simpa using this
  by_cases hm : mass φ = 0
  · -- mean and variance converge
    have hc := (N21_2FinK.continuous_charGaussian.continuousAt (x := ((0 : ℝ), LQGMetric.logCov φ φ)))
    obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.1 hc ε hε
    have hM : Tendsto (fun N : ℕ => farConst p * (Real.exp (-(N : ℝ)) / ρ) * A) atTop (𝓝 0) := by
      have := ((hE.div_const ρ).const_mul (farConst p)).mul_const A
      simpa using this
    obtain ⟨N, h1, h2, h3, h4⟩ := (h161.and ((eventually_ge_atTop n).and
      (((tendsto_order.1 hB).2 δ hδ).and ((tendsto_order.1 hM).2 δ hδ)))).exists
    refine ⟨N, h2, fun e he => ?_⟩
    have hW := farWin_subset' (neg_le_neg (Nat.cast_le.2 h2)) e he
    have hg1 := hgreen N h2 h1 e he
    have hfv : farVar φ (-(N : ℝ)) = LQGMetric.logCov φ φ := by unfold farVar; rw [hm]; ring
    rw [hfv] at hg1
    have hmean : |∫ z, e.extMean p (-(N : ℝ)) z * φ z| ≤
        farConst p * (Real.exp (-(N : ℝ)) / ρ) * A := by
      have i1 := integrable_window φ (contOn_extMean he p hW)
      have i3 : Integrable (φ : ℂ → ℝ) :=
        φ.continuous.integrable_of_hasCompactSupport φ.hasCompactSupport
      set c := meanDisc e p (-(N : ℝ)) 0
      have e1 : (∫ z, e.extMean p (-(N : ℝ)) z * φ z) =
          ∫ z, (e.extMean p (-(N : ℝ)) z - c) * φ z := by
        have s1 := integral_sub i1 (i3.const_mul c)
        have e2 : (fun z => (e.extMean p (-(N : ℝ)) z - c) * φ z) = fun z =>
            e.extMean p (-(N : ℝ)) z * φ z - c * φ z := by funext z; ring
        rw [e2, s1, integral_const_mul, show (∫ z, φ z) = 0 from hm, mul_zero, sub_zero]
      rw [e1, ← Real.norm_eq_abs, hA, ← integral_const_mul]
      refine norm_integral_le_of_norm_le (i3.abs.const_mul _) (Eventually.of_forall fun z => ?_)
      rw [Real.norm_eq_abs, abs_mul]
      by_cases hz : z ∈ tsupport (φ : ℂ → ℝ)
      · exact mul_le_mul_of_nonneg_right (far_mean he p hρ h1 (hφρ z hz)) (abs_nonneg _)
      · rw [image_eq_zero_of_notMem_tsupport hz, abs_zero, mul_zero, mul_zero]
    have h5 := @hball (∫ z, e.extMean p (-(N : ℝ)) z * φ z, greenCov (e.outside (-(N : ℝ))) φ φ) (by
      rw [Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq, sub_zero]
      exact ⟨hmean.trans_lt h4, hg1.trans_lt h3⟩)
    rw [dist_eq_norm] at h5
    unfold planeChar
    rw [ite_eq_left hm]
    exact h5.le
  · -- the variance diverges
    have hm2 : 0 < mass φ ^ 2 := by positivity
    have hV : Tendsto (fun N : ℕ => farVar φ (-(N : ℝ)) - 1) atTop atTop := by
      have : (fun N : ℕ => farVar φ (-(N : ℝ)) - 1) = fun N : ℕ => (N : ℝ) * mass φ ^ 2 +
          (LQGMetric.logCov φ φ + 2 * mass φ * (∫ z, Real.log ‖z‖ * φ z) - 1) := by
        funext N; unfold farVar; ring
      rw [this]
      exact tendsto_atTop_add_const_right _ _ (tendsto_natCast_atTop_atTop.atTop_mul_const hm2)
    have hX : Tendsto (fun N : ℕ => Real.exp (-(farVar φ (-(N : ℝ)) - 1) / 2)) atTop (𝓝 0) := by
      refine Real.tendsto_exp_atBot.comp ?_
      exact (tendsto_neg_atTop_atBot.comp hV).atBot_div_const two_pos
    obtain ⟨N, h1, h2, h3, h4⟩ := (h161.and ((eventually_ge_atTop n).and
      (((tendsto_order.1 hB).2 1 one_pos).and ((tendsto_order.1 hX).2 ε hε)))).exists
    refine ⟨N, h2, fun e he => ?_⟩
    have hg1 := (hgreen N h2 h1 e he).trans h3.le
    unfold planeChar
    rw [ite_eq_right hm, sub_zero, norm_charGaussian]
    refine le_trans (Real.exp_le_exp.2 ?_) h4.le
    have := (abs_le.1 hg1).1
    linarith

/-- **The plane field read at the time `-n` has the whole-plane characters.** -/
theorem jt_char (hL : DiskKernels p.q p.b p.C L) (hK : ∀ a : CircleWord, a.ordered → K a = L a)
    (n : ℕ) {φ : Test (farWin n)} (hφ : resonant p.r φ) :
    ∫ x, cis (planeField (farWin n) x.1 p (-(n : ℝ)) x.2 φ) ∂jt K p (-(n : ℝ)) = planeChar φ := by
  refine eq_of_forall_dist_le fun ε hε => ?_
  obtain ⟨N, hN, hfar⟩ := far_char p φ hε
  have hsN : -(N : ℝ) ≤ -(n : ℝ) := neg_le_neg (Nat.cast_le.2 hN)
  have hev : Measurable fun g : Fld (farWin n) => cis (g φ) :=
    N21_2.continuous_cis.measurable.comp (LQGMetric.measurable_distOn_iff.1 measurable_id φ)
  have hWn := farWin_subset n
  have hWN : ∀ e : PlaneRay, e.generated → points (farWin n) ⊆ e.exterior (-(N : ℝ)) :=
    farWin_subset' hsN
  have hmove : ∫ x, cis (planeField (farWin n) x.1 p (-(n : ℝ)) x.2 φ) ∂jt K p (-(n : ℝ)) =
      ∫ x, cis (planeField (farWin n) x.1 p (-(N : ℝ)) x.2 φ) ∂jt K p (-(N : ℝ)) := by
    have hm := measurable_fst.aemeasurable.prodMk (aem_moved K hL hK hsN)
    rw [← jt_step K hL hK hsN, integral_map hm]
    · refine integral_congr_ae ((ae_jt K _ (ae_fine hg.out)).mono fun x hx => ?_)
      show cis (planeField (farWin n) x.1 p (-(n : ℝ)) (moved p (-(N : ℝ)) (-(n : ℝ)) x.1 x.2) φ) = _
      rw [planeField_moved hx.1 p hsN (hWn _ hx.1), shift_apply]
      obtain ⟨j, hj⟩ := hφ
      rw [show planeField (farWin n) x.1 p (-(N : ℝ)) x.2 φ +
          -(turnsAt x.1 (-(N : ℝ)) (-(n : ℝ)) * p.r) * mass φ =
          planeField (farWin n) x.1 p (-(N : ℝ)) x.2 φ +
            2 * π * ((-(turnsAt x.1 (-(N : ℝ)) (-(n : ℝ)) * j) : ℤ) : ℝ) by
        rw [neg_mul, mul_assoc, hj]; push_cast; ring, N21_2.cis_add, N21_2.cis_int, mul_one]
    · rw [jt_step K hL hK hsN]
      exact (hev.comp_aemeasurable (aem_planeField K hWn)).aestronglyMeasurable
  rw [hmove, dist_eq_norm]
  refine norm_integral_jt_le K hL hK _
    (hev.comp_aemeasurable (aem_planeField K hWN)).aestronglyMeasurable
    (fun x => (Lib.norm_cis _).le) ((ae_fibre K hL hK (-(N : ℝ))
      (Q := fun _ => True) (Eventually.of_forall fun _ => trivial)).mono fun e₀ he₀ => ?_)
  obtain ⟨hf, hc, hx⟩ := he₀
  have h1 : (∫ x, cis (planeField (farWin n) (glueRay (-(N : ℝ)) (e₀.record p.ρ (-(N : ℝ)), x.1)) p
      (-(N : ℝ)) x.2 φ) ∂K (e₀.initial p.ρ (-(N : ℝ)))) =
      ∫ x, cis (planeField (farWin n) e₀ p (-(N : ℝ)) x.2 φ) ∂K (e₀.initial p.ρ (-(N : ℝ))) :=
    integral_congr_ae (hx.mono fun x hx => by
      show cis (planeField _ _ _ _ _ _) = _
      rw [planeField_past (trace_past hx.2.2.2.1)])
  have h2 := hfar e₀ hf.1
  rw [← record_char K hL hK hf.1 (hWN _ hf.1) hφ, ← h1] at h2
  exact h2

end IGBlueprint.Lib.N21_2Fin
