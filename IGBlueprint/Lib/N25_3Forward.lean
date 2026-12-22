import IGBlueprint.Gauges
import IGBlueprint.Lib.N25_3Inclusion
import IGBlueprint.Lib.N25_1MarkovGrid
import IGBlueprint.Lib.N25_2GffLaw
import IGBlueprint.Lib.N30_2ZeroBoundaryIso
import IGBlueprint.Lib.N30_2ContainmentEvent
import IGBlueprint.Lib.N30_2KnownMean
import IGBlueprint.Lib.N22_1MarkovCore
import IGBlueprint.Lib.N2_3Obs
import IGBlueprint.Lib.N42_1MarkedProjection
import IGBlueprint.Lib.N21_1DiskJointStop

/-! 25.3, proper case: a local representation implies containment. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology TopologicalSpace
open LQGMetric QuantumZipper
open scoped NNReal ENNReal Real Classical RealInnerProductSpace

namespace IGBlueprint.Lib.N25_3

variable {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}

/-! ### Characters determine finite measures on distributions -/

theorem fldPort_eq_generateFrom (V : Window) :
    (inferInstance : MeasurableSpace (Fld V)) = MeasurableSpace.generateFrom
      {s | ∃ t ∈ measurableCylinders (fun _ : Test V => ℝ),
        (fun (T : Fld V) (φ : Test V) => T φ) ⁻¹' t = s} := by
  change MeasurableSpace.comap (fun (T : Fld V) (φ : Test V) => T φ) MeasurableSpace.pi = _
  rw [← generateFrom_measurableCylinders, MeasurableSpace.comap_generateFrom]
  rfl

theorem fld_measure_ext {V : Window} {ν μ : Measure (Fld V)} [IsFiniteMeasure ν]
    [IsFiniteMeasure μ]
    (h : ∀ Φ : Test V, ∫ T, Complex.exp (Complex.I * (T Φ : ℂ)) ∂ν =
      ∫ T, Complex.exp (Complex.I * (T Φ : ℂ)) ∂μ) : ν = μ := by
  refine ext_of_generate_finite _ (fldPort_eq_generateFrom V)
    (isPiSystem_measurableCylinders.comap _) ?_ ?_
  · rintro _ ⟨t, ht, rfl⟩
    obtain ⟨I, S, hS, rfl⟩ := (mem_measurableCylinders t).1 ht
    let pr : Fld V → (I → ℝ) := fun T i => T i.1
    have hp : Measurable pr :=
      measurable_pi_iff.2 fun i => measurable_distOn_apply i.1
    have hproj : ν.map pr = μ.map pr := by
      refine Measure.ext_of_charFunDual (funext fun L => ?_)
      have hL : ∀ T : Fld V, L (pr T) =
          T (∑ i : I, L (Pi.single i 1) • (i.1 : Test V)) := by
        intro T
        have hx : pr T = ∑ i : I, (pr T i) • (Pi.single i (1 : ℝ) : I → ℝ) := by
          conv_lhs => rw [← Finset.univ_sum_single (pr T)]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [← Pi.single_smul, smul_eq_mul, mul_one]
        conv_lhs => rw [hx]
        rw [map_sum, map_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [map_smul, map_smul, smul_eq_mul, smul_eq_mul, mul_comm]
      rw [charFunDual_apply, charFunDual_apply, integral_map hp.aemeasurable (by fun_prop),
        integral_map hp.aemeasurable (by fun_prop)]
      simp_rw [hL, mul_comm _ Complex.I]
      exact h _
    have e : ν.map pr S = μ.map pr S := by rw [hproj]
    rw [Measure.map_apply hp hS, Measure.map_apply hp hS] at e
    exact e
  · have e := h 0
    simp only [map_zero, Complex.ofReal_zero, mul_zero, Complex.exp_zero, integral_const,
      Complex.real_smul, mul_one] at e
    have e' : ν.real univ = μ.real univ := by exact_mod_cast e
    rw [measureReal_def, measureReal_def] at e'
    exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).1 e'

theorem norm_cis (r : ℝ) : ‖IGBlueprint.cis r‖ = 1 := by
  unfold IGBlueprint.cis; exact Complex.norm_exp_ofReal_mul_I r

theorem continuous_cis' : Continuous IGBlueprint.cis := by
  unfold IGBlueprint.cis; fun_prop

theorem cis_add' (a b : ℝ) : IGBlueprint.cis (a + b) = IGBlueprint.cis a * IGBlueprint.cis b := by
  unfold IGBlueprint.cis; rw [← Complex.exp_add]; push_cast; ring_nf

theorem setIntegral_zero_of_characters_real {V : Window} [IsFiniteMeasure P] {Z : Ω → Fld V}
    (hZ : Measurable Z) {g : Ω → ℝ} (hgm : Measurable g) (hg : Integrable g P)
    (h : ∀ φ : Test V, ∫ ω, (g ω : ℂ) * IGBlueprint.cis (Z ω φ) ∂P = 0)
    {B : Set (Fld V)} (hB : MeasurableSet B) : ∫ ω in Z ⁻¹' B, g ω ∂P = 0 := by
  let p : Ω → ℝ≥0 := fun ω => (g ω).toNNReal
  let n : Ω → ℝ≥0 := fun ω => (-g ω).toNNReal
  have hpm : Measurable p := hgm.real_toNNReal
  have hnm : Measurable n := hgm.neg.real_toNNReal
  let μp := P.withDensity fun ω => (p ω : ℝ≥0∞)
  let μn := P.withDensity fun ω => (n ω : ℝ≥0∞)
  haveI : IsFiniteMeasure μp := isFiniteMeasure_withDensity_ofReal hg.2
  haveI : IsFiniteMeasure μn := isFiniteMeasure_withDensity_ofReal hg.neg.2
  have hpi : Integrable (fun ω => (p ω : ℝ)) P := hg.pos_part.congr (Eventually.of_forall fun ω => by
    simp [p, Real.coe_toNNReal'])
  have hni : Integrable (fun ω => (n ω : ℝ)) P := hg.neg_part.congr (Eventually.of_forall fun ω => by
    simp [n, Real.coe_toNNReal'])
  have hsplit : ∀ ω, (p ω : ℝ) - (n ω : ℝ) = g ω := fun ω => by
    simp only [p, n, Real.coe_toNNReal']
    exact max_zero_sub_max_neg_zero_eq_self (g ω)
  have hmap : μp.map Z = μn.map Z := by
    refine fld_measure_ext fun φ => ?_
    have hm : Measurable fun ω => Complex.exp (Complex.I * (Z ω φ : ℂ)) :=
      (Complex.measurable_ofReal.comp ((measurable_distOn_apply φ).comp hZ)).const_mul _ |>.cexp
    have hb : ∀ ω, ‖Complex.exp (Complex.I * (Z ω φ : ℂ))‖ = 1 := fun ω => by
      rw [mul_comm]; exact Complex.norm_exp_ofReal_mul_I _
    have hmT : Measurable fun T : Fld V => Complex.exp (Complex.I * (T φ : ℂ)) :=
      (Complex.measurable_ofReal.comp (measurable_distOn_apply φ)).const_mul _ |>.cexp
    rw [integral_map hZ.aemeasurable hmT.aestronglyMeasurable,
      integral_map hZ.aemeasurable hmT.aestronglyMeasurable,
      integral_withDensity_eq_integral_smul hpm, integral_withDensity_eq_integral_smul hnm]
    have i1 : Integrable (fun ω => p ω • Complex.exp (Complex.I * (Z ω φ : ℂ))) P := by
      refine hpi.mono' (hpm.smul hm).aestronglyMeasurable (Eventually.of_forall fun ω => ?_)
      simp [NNReal.smul_def, norm_smul, hb]
    have i2 : Integrable (fun ω => n ω • Complex.exp (Complex.I * (Z ω φ : ℂ))) P := by
      refine hni.mono' (hnm.smul hm).aestronglyMeasurable (Eventually.of_forall fun ω => ?_)
      simp [NNReal.smul_def, norm_smul, hb]
    rw [← sub_eq_zero, ← integral_sub i1 i2, ← h φ]
    refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
    simp only [NNReal.smul_def, Complex.real_smul]
    rw [← sub_mul, ← Complex.ofReal_sub, hsplit]
    unfold IGBlueprint.cis; rw [mul_comm Complex.I]
  have e : μp.map Z B = μn.map Z B := by rw [hmap]
  rw [Measure.map_apply hZ hB, Measure.map_apply hZ hB] at e
  have hS := hZ hB
  have key : ∀ (f : Ω → ℝ≥0), Measurable f → Integrable (fun ω => (f ω : ℝ)) P →
      (P.withDensity fun ω => (f ω : ℝ≥0∞)) (Z ⁻¹' B) =
        ENNReal.ofReal (∫ ω in Z ⁻¹' B, (f ω : ℝ) ∂P) := by
    intro f _ hfi
    rw [withDensity_apply _ hS, ofReal_integral_eq_lintegral_ofReal hfi.integrableOn
      (Eventually.of_forall fun ω => (f ω).2)]
    simp only [ENNReal.ofReal_coe_nnreal]
  rw [key p hpm hpi, key n hnm hni] at e
  have e' := (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg fun ω => (p ω).2)
    (integral_nonneg fun ω => (n ω).2)).1 e
  calc ∫ ω in Z ⁻¹' B, g ω ∂P
      = ∫ ω in Z ⁻¹' B, ((p ω : ℝ) - (n ω : ℝ)) ∂P := by simp_rw [hsplit]
    _ = 0 := by
      first
        | (rw [e', sub_self]; done)
        | rw [integral_sub hpi.integrableOn hni.integrableOn, e', sub_self]

theorem setIntegral_zero_of_characters {V : Window} [IsFiniteMeasure P] {Z : Ω → Fld V}
    (hZ : Measurable Z) {g : Ω → ℂ} (hgm : Measurable g) (hg : Integrable g P)
    (h : ∀ φ : Test V, ∫ ω, g ω * IGBlueprint.cis (Z ω φ) ∂P = 0)
    {B : Set (Fld V)} (hB : MeasurableSet B) : ∫ ω in Z ⁻¹' B, g ω ∂P = 0 := by
  have hcm : ∀ φ : Test V, Measurable fun ω => IGBlueprint.cis (Z ω φ) := fun φ =>
    continuous_cis'.measurable.comp ((measurable_distOn_apply φ).comp hZ)
  have hint : ∀ (k : Ω → ℂ), Integrable k P → ∀ φ : Test V,
      Integrable (fun ω => k ω * IGBlueprint.cis (Z ω φ)) P := fun k hk φ =>
    hk.mul_bdd (c := 1) (hcm φ).aestronglyMeasurable (Eventually.of_forall fun ω => (norm_cis _).le)
  have hgc : Integrable (fun ω => (starRingEnd ℂ) (g ω)) P :=
    Complex.conjCLE.toContinuousLinearMap.integrable_comp hg
  have hconj : ∀ φ : Test V, ∫ ω, (starRingEnd ℂ) (g ω) * IGBlueprint.cis (Z ω φ) ∂P = 0 := by
    intro φ
    have e : (fun ω => (starRingEnd ℂ) (g ω) * IGBlueprint.cis (Z ω φ)) =
        fun ω => (starRingEnd ℂ) (g ω * IGBlueprint.cis (Z ω (-φ))) := by
      funext ω
      rw [map_mul, map_neg]
      congr 1
      unfold IGBlueprint.cis
      rw [← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I]
      push_cast; ring_nf
    rw [e, integral_conj, h (-φ), map_zero]
  have hre : ∫ ω in Z ⁻¹' B, (g ω).re ∂P = 0 := by
    refine setIntegral_zero_of_characters_real hZ (Complex.measurable_re.comp hgm) hg.re
      (fun φ => ?_) hB
    have e : ∀ ω, (((g ω).re : ℝ) : ℂ) * IGBlueprint.cis (Z ω φ) =
        (g ω * IGBlueprint.cis (Z ω φ) +
          (starRingEnd ℂ) (g ω) * IGBlueprint.cis (Z ω φ)) / 2 := fun ω => by
      rw [Complex.re_eq_add_conj]; ring
    change ∫ ω, (((g ω).re : ℝ) : ℂ) * IGBlueprint.cis (Z ω φ) ∂P = 0
    simp_rw [e]
    rw [integral_div, integral_add (hint g hg φ) (hint _ hgc φ), h φ, hconj φ, add_zero, zero_div]
  have him : ∫ ω in Z ⁻¹' B, (g ω).im ∂P = 0 := by
    refine setIntegral_zero_of_characters_real hZ (Complex.measurable_im.comp hgm) hg.im
      (fun φ => ?_) hB
    have e : ∀ ω, (((g ω).im : ℝ) : ℂ) * IGBlueprint.cis (Z ω φ) =
        (g ω * IGBlueprint.cis (Z ω φ) -
          (starRingEnd ℂ) (g ω) * IGBlueprint.cis (Z ω φ)) / (2 * Complex.I) := fun ω => by
      rw [Complex.im_eq_sub_conj]; ring
    change ∫ ω, (((g ω).im : ℝ) : ℂ) * IGBlueprint.cis (Z ω φ) ∂P = 0
    simp_rw [e]
    rw [integral_div, integral_sub (hint g hg φ) (hint _ hgc φ), h φ, hconj φ, sub_zero, zero_div]
  have hr : ∫ ω in Z ⁻¹' B, (g ω).re ∂P = (∫ ω in Z ⁻¹' B, g ω ∂P).re := integral_re hg.integrableOn
  have hi : ∫ ω in Z ⁻¹' B, (g ω).im ∂P = (∫ ω in Z ⁻¹' B, g ω ∂P).im := integral_im hg.integrableOn
  exact Complex.ext (by rw [← hr, hre]; rfl) (by rw [← hi, him]; rfl)

/-! ### Characters of `L²` variables -/

theorem norm_cis_sub_le (a b : ℝ) : ‖IGBlueprint.cis a - IGBlueprint.cis b‖ ≤ |a - b| := by
  have e : IGBlueprint.cis a - IGBlueprint.cis b =
      IGBlueprint.cis b * (IGBlueprint.cis (a - b) - 1) := by
    rw [mul_sub, mul_one, ← cis_add']; congr 2; ring
  rw [e, norm_mul, norm_cis, one_mul]
  unfold IGBlueprint.cis
  rw [mul_comm, ← Real.norm_eq_abs]
  exact Real.norm_exp_I_mul_ofReal_sub_one_le

theorem aesm_cis [IsFiniteMeasure P] (f : Lp ℝ 2 P) :
    AEStronglyMeasurable (fun ω => IGBlueprint.cis (f ω)) P :=
  continuous_cis'.comp_aestronglyMeasurable (Lp.aestronglyMeasurable f)

theorem integrable_mul_cis [IsFiniteMeasure P] {g : Ω → ℂ} (hg : AEStronglyMeasurable g P)
    (hgb : ∀ᵐ ω ∂P, ‖g ω‖ ≤ 1) (f : Lp ℝ 2 P) :
    Integrable (fun ω => g ω * IGBlueprint.cis (f ω)) P := by
  refine (integrable_const (1 : ℝ)).mono' (hg.mul (aesm_cis f)) ?_
  filter_upwards [hgb] with ω hω
  rw [norm_mul, norm_cis, mul_one]; exact hω

theorem lipschitz_cis_int [IsProbabilityMeasure P] {g : Ω → ℂ} (hg : AEStronglyMeasurable g P)
    (hgb : ∀ᵐ ω ∂P, ‖g ω‖ ≤ 1) :
    LipschitzWith 1 (fun f : Lp ℝ 2 P => ∫ ω, g ω * IGBlueprint.cis (f ω) ∂P) := by
  refine LipschitzWith.of_dist_le_mul fun f k => ?_
  rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm,
    ← integral_sub (integrable_mul_cis hg hgb f) (integrable_mul_cis hg hgb k)]
  have hd : Integrable (fun ω => ‖(f - k : Lp ℝ 2 P) ω‖) P :=
    ((Lp.memLp (f - k)).integrable one_le_two).norm
  refine (norm_integral_le_of_norm_le hd ?_).trans ?_
  · filter_upwards [hgb, Lp.coeFn_sub f k] with ω hω hs
    rw [← mul_sub, norm_mul, hs, Pi.sub_apply, Real.norm_eq_abs]
    calc ‖g ω‖ * ‖IGBlueprint.cis (f ω) - IGBlueprint.cis (k ω)‖
        ≤ 1 * |f ω - k ω| := mul_le_mul hω (norm_cis_sub_le _ _) (norm_nonneg _) zero_le_one
      _ = |f ω - k ω| := one_mul _
  · rw [integral_norm_eq_lintegral_enorm (Lp.aestronglyMeasurable _), ← eLpNorm_one_eq_lintegral_enorm,
      Lp.norm_def]
    exact ENNReal.toReal_mono (Lp.eLpNorm_ne_top _)
      (eLpNorm_le_eLpNorm_of_exponent_le one_le_two (Lp.aestronglyMeasurable _))

/-- `L²` bound obtained from a characteristic function bound. -/
theorem lintegral_sq_le_of_cos [IsProbabilityMeasure P] {X : Ω → ℝ} (hX : AEMeasurable X P) {c : ℝ}
    (hc : 0 ≤ c) (h : ∀ t : ℝ, 1 - t ^ 2 * c / 2 ≤ ∫ ω, Real.cos (t * X ω) ∂P) :
    ∫⁻ ω, ENNReal.ofReal (X ω ^ 2) ∂P ≤ ENNReal.ofReal c := by
  let t : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
  have ht : ∀ n, 0 < t n := fun n => by positivity
  let F : ℕ → Ω → ℝ≥0∞ := fun n ω =>
    ENNReal.ofReal (2 * (1 - Real.cos (t n * X ω)) / t n ^ 2)
  have hFm : ∀ n, AEMeasurable (F n) P := fun n =>
    (((Real.continuous_cos.measurable.comp_aemeasurable (hX.const_mul _)).const_sub _).const_mul
      _ |>.div_const _).ennreal_ofReal
  have hF : ∀ n, ∫⁻ ω, F n ω ∂P ≤ ENNReal.ofReal c := by
    intro n
    have hci : Integrable (fun ω => Real.cos (t n * X ω)) P :=
      (integrable_const (1 : ℝ)).mono'
        (Real.continuous_cos.comp_aestronglyMeasurable (hX.const_mul _).aestronglyMeasurable)
        (Eventually.of_forall fun ω => Real.abs_cos_le_one _)
    have hi : Integrable (fun ω => 2 * (1 - Real.cos (t n * X ω)) / t n ^ 2) P :=
      (((integrable_const (1 : ℝ)).sub hci).const_mul _).div_const _
    rw [← ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall fun ω => by
      have := Real.cos_le_one (t n * X ω)
      exact div_nonneg (by linarith) (sq_nonneg _))]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [integral_div, integral_const_mul, integral_sub (integrable_const _) hci,
      integral_const]
    simp only [probReal_univ, one_smul]
    rw [div_le_iff₀ (pow_pos (ht n) 2)]
    have := h (t n)
    nlinarith
  have hlim : ∀ ω, Tendsto (fun n => F n ω) atTop (𝓝 (ENNReal.ofReal (X ω ^ 2))) := by
    intro ω
    refine ENNReal.tendsto_ofReal ?_
    have ht0 : Tendsto t atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
    have hlow : Tendsto (fun n => X ω ^ 2 - t n ^ 2 * (X ω ^ 4 * (5 / 48))) atTop (𝓝 (X ω ^ 2)) := by
      have := ((ht0.pow 2).mul_const (X ω ^ 4 * (5 / 48))).const_sub (X ω ^ 2)
      simpa using this
    have hsmall : ∀ᶠ n in atTop, |t n * X ω| ≤ 1 := by
      have : Tendsto (fun n => |t n * X ω|) atTop (𝓝 0) := by
        simpa using (ht0.mul_const (X ω)).abs
      exact this.eventually (eventually_le_nhds one_pos)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds ?_ ?_
    · filter_upwards [hsmall] with n hn
      have hb := (abs_le.1 (Real.cos_bound hn)).2
      rw [le_div_iff₀ (pow_pos (ht n) 2)]
      have e : |t n * X ω| ^ 4 = (t n * X ω) ^ 4 := by
        rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, pow_mul, sq_abs]
      rw [e] at hb
      nlinarith
    · refine Eventually.of_forall fun n => ?_
      rw [div_le_iff₀ (pow_pos (ht n) 2)]
      have := Real.one_sub_sq_div_two_le_cos (x := t n * X ω)
      nlinarith
  calc ∫⁻ ω, ENNReal.ofReal (X ω ^ 2) ∂P
      = ∫⁻ ω, liminf (fun n => F n ω) atTop ∂P :=
        lintegral_congr fun ω => ((hlim ω).liminf_eq).symm
    _ ≤ liminf (fun n => ∫⁻ ω, F n ω ∂P) atTop := lintegral_liminf_le' hFm
    _ ≤ ENNReal.ofReal c :=
      liminf_le_of_frequently_le' (Eventually.of_forall hF).frequently

/-! ### The split identity -/

/-- A Gaussian coordinate which splits on an event into a part known to the
conditioning and an independent noise of the same variance has no known part. -/
theorem known_part_zero [IsProbabilityMeasure P] {E : Set Ω} {X m r : Ω → ℝ} {σ : ℝ≥0}
    (hXm : Measurable X) (hr : Measurable r) (hX : P.map X = gaussianReal 0 σ)
    {G : MeasurableSpace Ω} (hG : G ≤ mΩ) (hE : MeasurableSet[G] E) (hm : Measurable[G] m)
    (hsum : ∀ᵐ ω ∂P, X ω = m ω + r ω)
    (hchar : ∀ S : Set Ω, MeasurableSet[G] S → ∀ t : ℝ,
      ∫ ω in S ∩ E, IGBlueprint.cis (t * r ω) ∂P =
        (P.real (S ∩ E) : ℂ) * (Real.exp (-(t ^ 2 * σ) / 2) : ℂ)) :
    ∀ᵐ ω ∂P, ω ∈ E → m ω = 0 := by
  letI : MeasurableSpace Ω := mΩ
  have hEm : MeasurableSet E := hG _ hE
  rcases eq_or_ne (P E) 0 with h0 | h0
  · filter_upwards [measure_eq_zero_iff_ae_notMem.1 h0] with ω hω h
    exact absurd h hω
  have hmm : Measurable m := hm.mono hG le_rfl
  set Q : Measure Ω := P[|E] with hQ
  haveI : IsProbabilityMeasure Q := cond_isProbabilityMeasure h0
  have hQint : ∀ (S : Set Ω), MeasurableSet S → ∀ f : Ω → ℂ,
      ∫ ω in S, f ω ∂Q = ((P E)⁻¹).toReal • ∫ ω in S ∩ E, f ω ∂P := by
    intro S hS f
    rw [hQ, ProbabilityTheory.cond, Measure.restrict_smul, integral_smul_measure,
      Measure.restrict_restrict hS]
  have hQS : ∀ S : Set Ω, MeasurableSet S → Q.real S = ((P E)⁻¹).toReal * P.real (S ∩ E) := by
    intro S _
    rw [measureReal_def, measureReal_def, hQ, cond_apply hEm, ENNReal.toReal_mul,
      Set.inter_comm]
  have hQcis : ∀ S : Set Ω, MeasurableSet[G] S → ∀ t : ℝ,
      ∫ ω in S, IGBlueprint.cis (t * r ω) ∂Q =
        (Q.real S : ℂ) * (Real.exp (-(t ^ 2 * σ) / 2) : ℂ) := by
    intro S hS t
    rw [hQint S (hG _ hS), hchar S hS t, hQS S (hG _ hS), Complex.real_smul]
    push_cast; ring
  have hcf : ∀ t : ℝ, charFun (Q.map r) t = (Real.exp (-(t ^ 2 * σ) / 2) : ℂ) := by
    intro t
    rw [charFun_apply_real, integral_map hr.aemeasurable (by fun_prop)]
    have h := hQcis univ MeasurableSet.univ t
    rw [setIntegral_univ, probReal_univ, Complex.ofReal_one, one_mul] at h
    rw [← h]
    refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
    unfold IGBlueprint.cis; push_cast; ring_nf
  have hlaw : Q.map r = gaussianReal 0 σ := by
    haveI : IsProbabilityMeasure (Q.map r) := (Measure.isProbabilityMeasure_map_iff hr.aemeasurable).2 inferInstance
    refine Measure.ext_of_charFun (funext fun t => ?_)
    rw [hcf, charFun_gaussianReal]
    push_cast; congr 1; ring
  have hind : IndepFun m r Q := by
    have h1 : @IndepFun Ω Ω ℝ mΩ G _ (fun ω => ω) r Q := by
      refine @IGBlueprint.Lib.N42_1MarkedProjection.indep_of_character_integrals Ω ℝ Ω mΩ _ _ _ _
        _ _ G Q _ r (fun ω => ω) hr (measurable_id'' hG) fun B hB t => ?_
      change ∫ ω in B, Complex.exp (((⟪r ω, t⟫ : ℝ) : ℂ) * Complex.I) ∂Q =
        ∫ _ω in B, charFun (Q.map r) t ∂Q
      have e : ∀ ω, Complex.exp (((⟪r ω, t⟫ : ℝ) : ℂ) * Complex.I) =
          IGBlueprint.cis (t * r ω) := fun ω => by
        unfold IGBlueprint.cis; rfl
      simp_rw [e]
      rw [hQcis B hB t, setIntegral_const, hcf, Complex.real_smul]
    exact @IndepFun.comp Ω Ω ℝ ℝ ℝ mΩ Q (fun ω => ω) r G _ _ _ m id h1 hm measurable_id
  have hmgf : ∀ (μ : Measure Ω) (Y : Ω → ℝ), Measurable Y → μ.map Y = gaussianReal 0 σ →
      ∀ t : ℝ, ∫⁻ ω, ENNReal.ofReal (Real.exp (t * Y ω)) ∂μ =
        ENNReal.ofReal (Real.exp (σ * t ^ 2 / 2)) := by
    intro μ Y hY hl t
    have e : ∫⁻ ω, ENNReal.ofReal (Real.exp (t * Y ω)) ∂μ =
        ∫⁻ x, ENNReal.ofReal (Real.exp (t * x)) ∂(gaussianReal 0 σ) := by
      rw [← hl, lintegral_map (by fun_prop) hY]
    rw [e, ← ofReal_integral_eq_lintegral_ofReal (integrable_exp_mul_gaussianReal t)
      (Eventually.of_forall fun x => (Real.exp_pos _).le)]
    have h := congrFun (mgf_id_gaussianReal (μ := 0) (v := σ)) t
    simp only [mgf, id_eq, zero_mul, zero_add] at h
    rw [h]
  have hbound : ∀ t : ℝ, ∫⁻ ω, ENNReal.ofReal (Real.exp (t * m ω)) ∂Q ≤ (P E)⁻¹ := by
    intro t
    set c := ENNReal.ofReal (Real.exp (σ * t ^ 2 / 2)) with hc
    have hc0 : c ≠ 0 := by rw [hc]; simp [Real.exp_pos]
    have hmul : (∫⁻ ω, ENNReal.ofReal (Real.exp (t * m ω)) ∂Q) * c ≤ (P E)⁻¹ * c := by
      have h1 : ∫⁻ ω, ENNReal.ofReal (Real.exp (t * X ω)) ∂Q ≤ (P E)⁻¹ * c := by
        rw [hQ, ProbabilityTheory.cond, lintegral_smul_measure, smul_eq_mul]
        exact mul_le_mul_right ((setLIntegral_le_lintegral _ _).trans (hmgf P X hXm hX t).le) _
      have h2 : ∫⁻ ω, ENNReal.ofReal (Real.exp (t * X ω)) ∂Q =
          (∫⁻ ω, ENNReal.ofReal (Real.exp (t * m ω)) ∂Q) * c := by
        have hQP : Q ≪ P := cond_absolutelyContinuous
        have e : ∫⁻ ω, ENNReal.ofReal (Real.exp (t * X ω)) ∂Q =
            ∫⁻ ω, ENNReal.ofReal (Real.exp (t * m ω)) * ENNReal.ofReal (Real.exp (t * r ω)) ∂Q := by
          refine lintegral_congr_ae ?_
          filter_upwards [hQP.ae_le hsum] with ω hω
          rw [hω, mul_add, Real.exp_add, ENNReal.ofReal_mul (Real.exp_pos _).le]
        have hi : IndepFun (fun ω => ENNReal.ofReal (Real.exp (t * m ω)))
            (fun ω => ENNReal.ofReal (Real.exp (t * r ω))) Q :=
          hind.comp (φ := fun x => ENNReal.ofReal (Real.exp (t * x)))
            (ψ := fun x => ENNReal.ofReal (Real.exp (t * x))) (by fun_prop) (by fun_prop)
        rw [e, lintegral_mul_eq_lintegral_mul_lintegral_of_indepFun'' (by fun_prop) (by fun_prop) hi,
          hmgf Q r hr hlaw t]
      exact h2 ▸ h1
    exact (ENNReal.mul_le_mul_iff_left hc0 ENNReal.ofReal_ne_top).1 hmul
  have hfin : (P E)⁻¹ ≠ ∞ := ENNReal.inv_ne_top.2 h0
  have hside : ∀ s : ℝ, (s = 1 ∨ s = -1) → ∀ δ : ℝ, 0 < δ → Q {ω | δ ≤ s * m ω} = 0 := by
    intro s hs δ hδ
    have hle : ∀ t : ℝ, 0 < t → Q {ω | δ ≤ s * m ω} ≤ (P E)⁻¹ * ENNReal.ofReal (Real.exp (-(t * δ))) := by
      intro t ht
      have h1 : ENNReal.ofReal (Real.exp (t * δ)) * Q {ω | δ ≤ s * m ω} ≤ (P E)⁻¹ := by
        rw [← setLIntegral_const]
        refine (setLIntegral_mono (by fun_prop) fun ω hω => ?_).trans
          ((setLIntegral_le_lintegral {ω | δ ≤ s * m ω} _).trans (hbound (t * s)))
        refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
        rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hω ht.le
      have h2 := mul_le_mul_left h1 (ENNReal.ofReal (Real.exp (-(t * δ))))
      rwa [mul_right_comm, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add,
        add_neg_cancel, Real.exp_zero, ENNReal.ofReal_one, one_mul] at h2
    have ht : Tendsto (fun t : ℝ => (P E)⁻¹ * ENNReal.ofReal (Real.exp (-(t * δ)))) atTop (𝓝 0) := by
      have h1 : Tendsto (fun t : ℝ => Real.exp (-(t * δ))) atTop (𝓝 0) :=
        Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.atTop_mul_const hδ)
      have h2 := ENNReal.Tendsto.const_mul (ENNReal.tendsto_ofReal h1) (Or.inr hfin)
      simpa using h2
    exact le_antisymm (ge_of_tendsto ht
      ((eventually_gt_atTop 0).mono fun t ht => hle t ht)) zero_le
  have hQ0 : ∀ᵐ ω ∂Q, m ω = 0 := by
    have h1 : ∀ n : ℕ, ∀ᵐ ω ∂Q, |m ω| < 1 / ((n : ℝ) + 1) := by
      intro n
      have hn : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      have a := measure_eq_zero_iff_ae_notMem.1 (hside 1 (Or.inl rfl) _ hn)
      have b := measure_eq_zero_iff_ae_notMem.1 (hside (-1) (Or.inr rfl) _ hn)
      filter_upwards [a, b] with ω ha hb
      simp only [mem_setOf_eq, one_mul, neg_one_mul, not_le] at ha hb
      exact abs_lt.2 ⟨by linarith, ha⟩
    filter_upwards [ae_all_iff.2 h1] with ω hω
    exact abs_nonpos_iff.1 (ge_of_tendsto' tendsto_one_div_add_atTop_nhds_zero_nat
      fun n => (hω n).le)
  rw [hQ, ProbabilityTheory.cond,
    Measure.ae_ennreal_smul_measure_iff (ENNReal.inv_ne_zero.2 (measure_ne_top _ _))] at hQ0
  exact (ae_restrict_iff' hEm).1 hQ0

end IGBlueprint.Lib.N25_3
