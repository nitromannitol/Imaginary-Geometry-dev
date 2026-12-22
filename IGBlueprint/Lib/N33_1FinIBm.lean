import IGBlueprint.Lib.N33_1FinIEng
import IGBlueprint.Lib.N24_2FinProj
import InteractingSLE.Spec.ZhanGT4.A1RefCDBrownian
import InteractingSLE.Spec.Coupling.MartMeans2Lemma71

/-!
# Node 33.1: the innovation of the radial path is a Brownian motion

`rad_law`: the law of the radial path seen from `u` is the radial law `radial K 0 (w.circular K u)`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open QuantumZipper (fwdMap fwdHull logDerivFwd)
open InteractingSLE.GFF (bumpFun bumpMass bumpMass_pos bumpTest)
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N33_1Fin

open IGBlueprint IGBlueprint.Lib InteractingSLE

theorem cis_neg_mul (x : ℝ) : cis x * cis (-x) = 1 := by
  rw [← N24_2Fin.cis_add', add_neg_cancel]; simp [cis]

theorem norm_cis1 (x : ℝ) : ‖cis x‖ = 1 := N22_1Fin.norm_cis x

theorem integrable_cisf {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P] {f : Ω → ℝ} (hf : Measurable f) :
    Integrable (fun ω => cis (f ω)) P :=
  Integrable.of_bound (N24_2Fin.measurable_cis'.comp hf).aestronglyMeasurable 1 (ae_of_all _ fun _ => (norm_cis1 _).le)

/-- A real variable whose characters on every event of `G` are Gaussian is Gaussian and independent of `G`. -/
theorem gauss_indep {Ω : Type} {G : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {Y : Ω → ℝ} (hY : Measurable Y) {v : ℝ≥0}
    (h : ∀ (l : ℝ) (E : Set Ω), MeasurableSet[G] E → ∫ ω in E, cis (l * Y ω) ∂P = P.real E * Complex.exp (-(l ^ 2 * v / 2) : ℝ)) :
    HasLaw Y (gaussianReal 0 v) P ∧ Indep (MeasurableSpace.comap Y inferInstance) G P := by
  have key : ∀ E, MeasurableSet[G] E → (P.restrict E).map Y = P E • gaussianReal 0 v := fun E hE => by
    have : IsFiniteMeasure (P E • gaussianReal 0 v) := Measure.smul_finite _ (measure_ne_top P E)
    refine Measure.ext_of_charFun ?_
    funext l
    rw [charFun_apply_real, integral_map hY.aemeasurable (by fun_prop), charFun_apply_real, integral_smul_measure,
      ← charFun_apply_real, charFun_gaussianReal]
    have h1 := h l E hE
    have e : ∀ ω, Complex.exp (l * Y ω * Complex.I) = cis (l * Y ω) := fun ω => by unfold cis; push_cast; rfl
    simp only [e]
    rw [h1]
    show ((P E).toReal : ℂ) * _ = (P E).toReal • _
    rw [Complex.real_smul]
    congr 2
    push_cast; ring
  have h1 : P.map Y = gaussianReal 0 v := by
    have := key univ MeasurableSet.univ
    rwa [Measure.restrict_univ, measure_univ, one_smul] at this
  refine ⟨⟨hY.aemeasurable, h1⟩, ?_⟩
  rw [Indep_iff]
  rintro _ E ⟨B, hB, rfl⟩ hE
  have h2 := congrArg (fun μ => μ B) (key E hE)
  simp only [Measure.smul_apply, smul_eq_mul] at h2
  rw [Measure.map_apply hY hB, Measure.restrict_apply (hY hB)] at h2
  rw [h2, ← h1, Measure.map_apply hY hB, mul_comm]

/-- Integration of a known bounded factor against a conditional expectation. -/
theorem pull_int {Ω : Type} {G : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (hG : G ≤ mΩ) {f Y Y' : Ω → ℂ} (hf : Measurable[G] f) {C : ℝ} (hC : ∀ ω, ‖f ω‖ ≤ C) (hY : Integrable Y P)
    (h : ∀ᵐ ω ∂P, f ω ≠ 0 → P[Y | G] ω = Y' ω) : ∫ ω, f ω * Y ω ∂P = ∫ ω, f ω * Y' ω ∂P := by
  have hi : Integrable (fun ω => f ω * Y ω) P := hY.bdd_mul (hf.mono hG le_rfl).aestronglyMeasurable (ae_of_all _ hC)
  have hpull := condExp_bilin_of_aestronglyMeasurable_left (m := G) (μ := P) (.mul ℝ ℂ)
    hf.stronglyMeasurable.aestronglyMeasurable hi hY
  rw [← integral_condExp hG]
  refine integral_congr_ae ?_
  filter_upwards [hpull, h] with ω h2 h3
  have h2' : P[fun ω => f ω * Y ω | G] ω = f ω * P[Y | G] ω := h2
  rw [h2']
  by_cases h0 : f ω = 0
  · rw [h0, zero_mul, zero_mul]
  · rw [h3 h0]

variable {K : ℝ} {w : Word} {u : ℂ} {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
  {G : Filtration ℝ≥0 mΩ} {a : Ω → Stage} {b : Ω → ℝ≥0 → ℝ} {τ : Ω → ℝ} {h : Ω → HField}

/-- The innovation of the radial path. -/
def innB (K : ℝ) (w : Word) (u : ℂ) (a : Ω → Stage) (t : ℝ≥0) (ω : Ω) : ℝ :=
  (rad (a ω).toDrive w u).innovation (w.circular K u) K 0 t

/-- The mean of the chord at the start. -/
theorem chMean_zero {a : Drive} {b : ℝ≥0 → ℝ} {τ : ℝ} (hc : Chord K w a b) (hw : w.ordered) (h : Blow a.realDriver u τ) :
    chMean K w a 0 u = w.mean K u := by
  rw [chMean, h.fwd_zero, Real.toNNReal_zero, stMean_zero hc hw h.mem]
  simp [logDerivFwd]

namespace Rig

variable (R : Rig K w u P G a b τ h) (hK : 0 < K) (hstr : (w.circular K u).strength K = 0)
include R hK hstr

theorem innB_eq (t : ℝ≥0) (ω : Ω) :
    innB K w u a t ω = chMean K w (a ω).toDrive 0 u - chMean K w (a ω).toDrive (tm (a ω).realDriver u t) u :=
  Blow.innov_eq (R.chord ω) (R.blow ω) hK hstr t

omit hK hstr in
theorem innB_meas (t : ℝ≥0) : Measurable[R.Fil t] (innB K w u a t) := by
  have e : innB K w u a t = fun ω => (rW (a ω).realDriver u t - (w.circular K u).w +
      (∑ i : (w.circular K u).Idx, (w.circular K u).ρ i *
        (radV (a ω).toDrive (N6_3.seeded w).right.length (N6_3.seeded w).left.length u i.val t - (w.circular K u).v i)) / 2) /
          Real.sqrt K := by
    funext ω
    have hV : ∀ i : (w.circular K u).Idx, cotInt ((rad (a ω).toDrive w u).gap (w.circular K u) i) t =
        (rad (a ω).toDrive w u).V i.val t - (w.circular K u).v i := fun i => by
      obtain ⟨he, ho⟩ := rad_entry (R.chord ω) (R.blow ω) i
      have hg : (rad (a ω).toDrive w u).gap (w.circular K u) i =
          fun s => (rad (a ω).toDrive w u).V i.val s - (rad (a ω).toDrive w u).W s := by
        funext s; unfold Radial.gap; rw [ho, add_zero]
      rw [hg, he.eq t]; ring
    unfold innB Radial.innovation
    simp only [hV, zero_mul, sub_zero]
    rfl
  rw [e]
  refine Measurable.div_const (((R.rW_at t).sub_const _).add (Measurable.div_const ?_ _)) _
  exact Finset.measurable_fun_sum _ fun i _ => ((R.rV_at _ _ i.val t).sub_const _).const_mul _

theorem innB_zero (ω : Ω) : innB K w u a 0 ω = 0 := by
  rw [R.innB_eq hK hstr, NNReal.coe_zero, (R.blow ω).tm_zero, sub_self]

omit hstr in
theorem innB_cont (ω : Ω) : Continuous (innB K w u a · ω) := by
  have hc := rad_solves (R.chord ω) (R.blow ω) hK
  unfold innB Radial.innovation
  have hV : ∀ i : (w.circular K u).Idx, (fun t => cotInt ((rad (a ω).toDrive w u).gap (w.circular K u) i) t) =
      fun t => (rad (a ω).toDrive w u).V i.val t - (w.circular K u).v i := fun i => by
    obtain ⟨he, ho⟩ := rad_entry (R.chord ω) (R.blow ω) i
    have hg : (rad (a ω).toDrive w u).gap (w.circular K u) i =
        fun s => (rad (a ω).toDrive w u).V i.val s - (rad (a ω).toDrive w u).W s := by
      funext s; unfold Radial.gap; rw [ho, add_zero]
    funext t
    rw [hg, he.eq t]; ring
  have hs : Continuous fun t => ∑ i : (w.circular K u).Idx, (w.circular K u).ρ i *
      cotInt ((rad (a ω).toDrive w u).gap (w.circular K u) i) t := by
    refine continuous_finsetSum _ fun i _ => continuous_const.mul ?_
    refine Continuous.congr ?_ fun t => (congrFun (hV i) t).symm
    exact (rad_entry (R.chord ω) (R.blow ω) i).1.cont.sub continuous_const
  exact ((((R.blow ω).rW_cont.sub continuous_const).add (hs.div_const 2)).div_const _).sub
    (continuous_const.mul NNReal.continuous_coe)

/-- **The characters of the innovation.** -/
theorem char_incr {s t : ℝ≥0} (hst : s ≤ t) (l : ℝ) {E : Set Ω} (hE : MeasurableSet[R.Fil s] E) :
    ∫ ω in E, cis (l * (innB K w u a t ω - innB K w u a s ω)) ∂P =
      P.real E * Complex.exp (-(l ^ 2 * ((t - s : ℝ≥0) : ℝ) / 2) : ℝ) := by
  have := R.prob
  have hu := R.imu
  set T : ℝ := (t : ℝ) with hT
  have hT0 : 0 ≤ T := t.coe_nonneg
  have hd := bd_pos hu T
  set m := bd u T ^ 2 * bumpMass with hm
  have hm0 : m ≠ 0 := by have := bumpMass_pos; positivity
  -- the test
  have hH : closedBall u (bd u T) ⊆ upperHalfPlaneOpens := fun z hz => by
    obtain ⟨ω⟩ := P.nonempty_of_neZero
    exact ((R.blow ω).ball_live hT0 hz).1
  let φ : HTest := (-l / m) • bumpTest u hd hH
  have hφ : (φ : ℂ → ℝ) = (-l / m) • bumpFun u (bd u T) := rfl
  have hsub : tsupport (φ : ℂ → ℝ) ⊆ closedBall u (bd u T) :=
    (tsupport_smul_subset_right (fun _ => -l / m) _).trans (GFF.tsupport_bumpFun_subset hd)
  set L := loewnerGreenEnergy (fun _ => 0) 0 φ with hL
  -- the conditional characters
  have key : ∀ r : ℝ≥0, r ≤ t → ∀ᵐ ω ∂P, P[fun ω => cis (h ω φ) | R.Fil r] ω =
      cis (l * innB K w u a r ω) * (cis (-l * w.mean K u) * Complex.exp (-(L - l ^ 2 * r) / 2 : ℝ)) := fun r hr => by
    filter_upwards [R.char (sg a u r) (R.sg_stop r) φ] with ω h1
    have hb := R.blow ω
    have hlive : closedBall u (bd u T) ⊆ QuantumZipper.H \ fwdHull (a ω).realDriver (tm (a ω).realDriver u r) :=
      (hb.ball_live hT0).trans fun z hz => ⟨hz.1, fun h' => hz.2 (Blow.hull_mono'
        (hb.tm_mem (S := T) ⟨r.coe_nonneg, by exact_mod_cast hr⟩).2 h')⟩
    rw [R.sg_coe] at h1
    have hdis : Disjoint (tsupport (φ : ℂ → ℝ)) (fwdHull (a ω).realDriver (tm (a ω).realDriver u r)) :=
      disjoint_left.2 fun z hz => (hlive (hsub hz)).2
    have hr0 := hb.tm_nonneg r.coe_nonneg
    have h2 : ∫ z, chMean K w (a ω).toDrive (tm (a ω).realDriver u r) z * φ z =
        -l * chMean K w (a ω).toDrive (tm (a ω).realDriver u r) u := by
      have h3 := GFF.integral_mul_bumpFun_of_harmonic (QuantumZipper.FwdHolo.isOpen_compl_fwdHull hb.cont hr0)
        (InteractingSLE.Coupling.MartMeans.harmonicOnNhd_meanHarmonic_fwdMap K (N6_3.seeded w).ρL (N6_3.seeded w).ρR
          (fun i => (a ω).V .left i (tm (a ω).realDriver u r).toNNReal - (a ω).W (tm (a ω).realDriver u r).toNNReal)
          (fun i => (a ω).V .right i (tm (a ω).realDriver u r).toNNReal - (a ω).W (tm (a ω).realDriver u r).toNNReal)
          hb.cont hr0) hd hlive
      have h4 : ∫ z, chMean K w (a ω).toDrive (tm (a ω).realDriver u r) z * φ z =
          (-l / m) * ∫ z, chMean K w (a ω).toDrive (tm (a ω).realDriver u r) z * bumpFun u (bd u T) z := by
        rw [← integral_const_mul, hφ]
        exact integral_congr_ae (ae_of_all _ fun z => by simp only [Pi.smul_apply, smul_eq_mul]; ring)
      rw [h4]
      refine (congrArg _ h3).trans ?_
      rw [← hm]
      show -l / m * (chMean K w (a ω).toDrive (tm (a ω).realDriver u r) u * m) = _
      field_simp
    have hgr : ∀ x : ℝ≥0, Disjoint (tsupport (φ : ℂ → ℝ)) (fwdHull (a ω).realDriver x) →
        greenCov (H \ fwdHull (a ω).realDriver x) φ φ = loewnerGreenEnergy (a ω).realDriver x φ := fun x hx =>
      (InteractingSLE.WholeField.loewnerGreenEnergy_rpath_eq_zeroGFFTestCov (w := (a ω).W) (ζ := ⊤) (R.cW ω).continuousOn
        (R.nice ω).2.2.2 ENNReal.coe_lt_top φ hx).symm
    have h5 : greenCov (H \ fwdHull (a ω).realDriver (tm (a ω).realDriver u r)) φ φ = L - l ^ 2 * r := by
      have h6 := hgr (sg a u r ω) (by rw [R.sg_coe]; exact hdis)
      rw [R.sg_coe] at h6
      have h7 := hb.bump_energy (T := T) ⟨r.coe_nonneg, by exact_mod_cast hr⟩ (-l / m)
      rw [← hφ, ← hm, div_mul_cancel₀ _ hm0, InteractingSLE.Coupling.MartMeans2.loewnerGreenEnergy_zero_eq hb.zero φ] at h7
      rw [h6, hL]
      linarith
    refine (h1 hdis).trans ?_
    rw [h2, h5, R.innB_eq hK hstr]
    have h8 : chMean K w (a ω).toDrive 0 u = w.mean K u := chMean_zero (R.chord ω) R.ord hb
    rw [h8]
    unfold charGaussian cis
    rw [← Complex.exp_add, ← Complex.exp_add]
    congr 1
    push_cast; ring
  have hBm : ∀ r, Measurable (innB K w u a r) := fun r => (R.innB_meas r).mono (R.Fil.le r) le_rfl
  have hci : Integrable (fun ω => cis (h ω φ)) P := integrable_cisf ((N25_2.measurable_eval φ).comp R.meas)
  set f : Ω → ℂ := E.indicator fun ω => cis (-(l * innB K w u a s ω)) with hf
  have hfm : Measurable[R.Fil s] f :=
    (N24_2Fin.measurable_cis'.comp ((R.innB_meas s).const_mul l).neg).indicator hE
  have hfb : ∀ ω, ‖f ω‖ ≤ 1 := fun ω => (norm_indicator_le_norm_self _ _).trans (norm_cis1 _).le
  have h1 := pull_int (R.Fil.le s) hfm hfb hci ((key s hst).mono fun ω hω _ => hω)
  have h2 := pull_int (R.Fil.le t) (hfm.mono (R.Fil.mono hst) le_rfl) hfb hci ((key t le_rfl).mono fun ω hω _ => hω)
  rw [h1] at h2
  set D := cis (-l * w.mean K u) with hD
  have hEm : MeasurableSet E := R.Fil.le s _ hE
  have e1 : (fun ω => f ω * (cis (l * innB K w u a s ω) * (D * Complex.exp (-(L - l ^ 2 * s) / 2 : ℝ)))) =
      E.indicator fun _ => D * Complex.exp (-(L - l ^ 2 * s) / 2 : ℝ) := by
    funext ω
    by_cases hω : ω ∈ E
    · rw [hf, indicator_of_mem hω, indicator_of_mem hω, ← mul_assoc, mul_comm (cis _), cis_neg_mul, one_mul]
    · rw [hf, indicator_of_notMem hω, indicator_of_notMem hω, zero_mul]
  have e2 : (fun ω => f ω * (cis (l * innB K w u a t ω) * (D * Complex.exp (-(L - l ^ 2 * t) / 2 : ℝ)))) =
      E.indicator fun ω => cis (l * (innB K w u a t ω - innB K w u a s ω)) *
        (D * Complex.exp (-(L - l ^ 2 * t) / 2 : ℝ)) := by
    funext ω
    by_cases hω : ω ∈ E
    · rw [hf, indicator_of_mem hω, indicator_of_mem hω, ← mul_assoc, ← N24_2Fin.cis_add']
      congr 2; ring
    · rw [hf, indicator_of_notMem hω, indicator_of_notMem hω, zero_mul]
  rw [e1, e2, integral_indicator hEm, integral_indicator hEm, setIntegral_const, integral_mul_const] at h2
  have hD0 : D ≠ 0 := fun e => by have := norm_cis1 (-l * w.mean K u); rw [← hD, e, norm_zero] at this; exact zero_ne_one this
  have hne : D * Complex.exp (-(L - l ^ 2 * t) / 2 : ℝ) ≠ 0 := mul_ne_zero hD0 (Complex.exp_ne_zero _)
  refine mul_right_cancel₀ hne (h2.symm.trans ?_)
  rw [Complex.real_smul]
  have h3 : Complex.exp ((-(L - l ^ 2 * s) / 2 : ℝ) : ℂ) =
      Complex.exp ((-(l ^ 2 * ((t - s : ℝ≥0) : ℝ) / 2) : ℝ) : ℂ) * Complex.exp ((-(L - l ^ 2 * t) / 2 : ℝ) : ℂ) := by
    rw [← Complex.exp_add]
    congr 1
    rw [NNReal.coe_sub hst]
    push_cast; ring
  rw [h3]; ring

/-- **The innovation is a Brownian motion for the stopped filtration.** -/
theorem innB_brownian : IsFilteredBrownianReal R.Fil (innB K w u a) P := by
  have := R.prob
  have hBm : ∀ r, Measurable (innB K w u a r) := fun r => (R.innB_meas r).mono (R.Fil.le r) le_rfl
  have hg := fun (s t : ℝ≥0) (hst : s ≤ t) => gauss_indep (P := P) (G := R.Fil s) ((hBm t).sub (hBm s)) (v := t - s)
    fun l E hE => R.char_incr hK hstr hst l hE
  exact ZhanGT4.A1RefCD.isFilteredBrownianReal_of_gaussian_increments R.innB_meas
    (ae_of_all _ (R.innB_zero hK hstr)) (ae_of_all _ (R.innB_cont hK)) (fun s t hst => (hg s t hst).1)
    fun s t hst => (hg s t hst).2

end Rig

end IGBlueprint.Lib.N33_1Fin
