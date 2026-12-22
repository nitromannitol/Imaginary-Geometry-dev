import IGBlueprint.Lib.N29_7Defs
import IGBlueprint.Lib.N25_2Plane
import LQGMetric.Field.HarmLocA
import LQGMetric.Field.CircleAvgAffine
import LQGMetric.Field.CircleAvgRate
import LQGMetric.Field.CircleAvgVar
import LQGMetric.Field.MarkovGermVerPot
import LQGMetric.Field.ExistGFF

/-! Node 29.7, terminal: logarithmic growth of the mean.
A mean-zero pairing of the plane field is a centered Gaussian with the logarithmic
variance, so the kernel means at dyadic scales have exponential moments; a
Borel–Cantelli argument and the mean value property give the bound. -/

open MeasureTheory ProbabilityTheory Set Metric Filter Topology InnerProductSpace
open scoped ENNReal NNReal Real

noncomputable section

namespace IGBlueprint.Lib.N29_7.Growth

open IGBlueprint LQGMetric LQGMetric.CircleAvg LQGMetric.HarmLoc

/-! ### Law of a mean-zero pairing -/

theorem law_zero_mass {p : Seed} (hr : 0 < p.r) {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {h : Ω → PlaneField}
    (hh : HasLawOn P h (Background.plane p.r).law) (ρ : PlaneTest) (h0 : ∫ z, ρ z = 0) :
    P.map (fun x => h x ρ) = gaussianReal 0 (logCov ρ ρ).toNNReal := by
  obtain ⟨Ω0, _, P0, h', hP, hh'⟩ := GFFExist.exists_wholePlaneGFF
  have hg : (Gauge.turns p.r).plane := hr
  have hV : (points (⊤ : Window)).Nonempty := ⟨0, trivial⟩
  have hlaw : (Background.plane p.r).law = (Gauge.turns p.r).planeLaw ⊤ := by
    unfold Background.law
    exact if_pos rfl
  have hev : Measurable fun y : PlaneField => y ρ := measurable_distOn_iff.1 measurable_id ρ
  have e1 : P.map (fun x => h x ρ) = (P.map h).map (fun y : PlaneField => y ρ) :=
    (AEMeasurable.map_map_of_aemeasurable hev.aemeasurable hh.1).symm
  have e2 : P.map h = (Gauge.turns p.r).planeLaw ⊤ := hh.2.trans hlaw
  rw [e1, e2, N25_2.planeLaw_eq hV hg hh']
  haveI : IsProbabilityMeasure (volume.restrict (Icc (0 : ℝ) 1)) :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Icc]; simp⟩
  have hmeas : Measurable fun q : PlaneField × ℝ =>
      (Gauge.turns p.r).pin (shift q.1 (N25_2.period (.turns p.r) * q.2)) :=
    (N25_2Pin.measurable_pin hV hg).comp
      (N25_2.measurable_shiftMap.comp (measurable_fst.prodMk (measurable_snd.const_mul _)))
  rw [Measure.map_map hev hmeas]
  have hfun : ((fun y : PlaneField => y ρ) ∘ fun q : PlaneField × ℝ =>
      (Gauge.turns p.r).pin (shift q.1 (N25_2.period (.turns p.r) * q.2))) =
      (fun y : PlaneField => y ρ) ∘ Prod.fst := by
    funext q
    have hm : mass ρ = 0 := h0
    simp only [Function.comp_apply]
    rw [N25_2Pin.pin_turns hV hr]
    unfold N25_2Pin.canon
    rw [N21_2.shift_apply, N21_2.shift_apply, hm, mul_zero, mul_zero, add_zero, add_zero]
  rw [hfun, ← Measure.map_map hev measurable_fst, Measure.map_fst_prod, measure_univ, one_smul]
  have hres : Measurable fun ω => InteractingSLE.GFF.restrictDist (D := ⊤) (⊤ : Window) (h' ω) :=
    (InteractingSLE.GFF.measurable_restrictDist (⊤ : Window)).comp hh'.measurable
  rw [Measure.map_map hev hres]
  have hfun2 : ((fun y : PlaneField => y ρ) ∘
      fun ω => InteractingSLE.GFF.restrictDist (D := ⊤) (⊤ : Window) (h' ω)) =
      fun ω => h' ω ρ := by
    funext ω
    have hi : InteractingSLE.GFF.testIncl (⊤ : Window) ⊤ ρ = ρ :=
      DFunLike.coe_injective (InteractingSLE.GFF.coe_testIncl le_rfl ρ)
    simp only [Function.comp_apply, InteractingSLE.GFF.restrictDist_apply, hi]
  rw [hfun2]
  set t : TestC0 := ⟨ρ, h0⟩ with ht
  have hG : HasGaussianLaw (fun ω => h' ω ρ) P0 := hh'.gaussian.hasGaussianLaw_eval t
  have haem : AEMeasurable (fun ω => h' ω ρ) P0 := hG.aemeasurable
  haveI := hG.isGaussian_map
  rw [IsGaussian.eq_gaussianReal (P0.map fun ω => h' ω ρ)]
  have hmean : ∫ x, x ∂(P0.map fun ω => h' ω ρ) = 0 := by
    rw [integral_map haem (by fun_prop)]
    exact hh'.centered t
  have hvar : Var[id; P0.map fun ω => h' ω ρ] = logCov ρ ρ := by
    rw [variance_map aemeasurable_id haem]
    have e : (id ∘ fun ω => h' ω ρ) = fun ω => h' ω ρ := rfl
    rw [e, ← covariance_self haem]
    exact hh'.covariance_eq t t
  have hmean' : (P0.map fun ω => h' ω ρ)[id] = 0 := hmean
  rw [hmean', hvar]
  all_goals exact this

/-! ### Scaled radial bumps and their logarithmic energy -/

/-- the unit radial bump at the origin -/
def base : PlaneTest := unitBump 1 one_pos 0

/-- the radial bump of radius `δ` and mass one at `y` -/
def bump (δ : ℝ) (y : ℂ) : PlaneTest := affTest δ y base

theorem bump_apply {δ : ℝ} (hδ : 0 < δ) (y x : ℂ) :
    bump δ y x = (δ ^ 2)⁻¹ * base ((x - y) / δ) := affTest_apply hδ y base x

theorem integral_base : ∫ x, base x = 1 := integral_unitBump 1 one_pos 0

theorem integral_bump {δ : ℝ} (hδ : 0 < δ) (y : ℂ) : ∫ x, bump δ y x = 1 := by
  unfold bump
  rw [integral_affTest hδ, integral_base]

theorem base_eq (w : ℂ) : base w = (∫ z, GM.radProf 1 z)⁻¹ * GM.radProf 1 w := by
  unfold base
  rw [unitBump_apply, sub_zero]

theorem base_nonneg (w : ℂ) : 0 ≤ base w := by
  rw [base_eq]
  exact mul_nonneg (inv_nonneg.2 (GM.integral_radProf_pos one_pos).le) (GM.radProf_nonneg _ _)

theorem base_zero_of {w : ℂ} (hw : 1 ≤ ‖w‖) : base w = 0 := by
  rw [base_eq, GM.radProf_eq_zero zero_le_one hw, mul_zero]

theorem exists_base_le : ∃ M : ℝ, 0 < M ∧ ∀ w, base w ≤ M := by
  obtain ⟨M, hM⟩ := base.continuous.bounded_above_of_compact_support base.hasCompactSupport
  refine ⟨max M 1, by positivity, fun w => ?_⟩
  exact ((le_abs_self _).trans (hM w)).trans (le_max_left _ _)

theorem bump_nonneg {δ : ℝ} (hδ : 0 < δ) (y x : ℂ) : 0 ≤ bump δ y x := by
  rw [bump_apply hδ]
  exact mul_nonneg (by positivity) (base_nonneg _)

theorem bump_zero_of {δ : ℝ} (hδ : 0 < δ) {y x : ℂ} (hx : δ ≤ ‖x - y‖) : bump δ y x = 0 := by
  rw [bump_apply hδ, base_zero_of, mul_zero]
  rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hδ.le, le_div_iff₀ hδ, one_mul]
  exact hx

theorem tsupport_bump {δ : ℝ} (hδ : 0 < δ) (y : ℂ) :
    tsupport (bump δ y : ℂ → ℝ) ⊆ closedBall y δ := by
  refine closure_minimal (fun x hx => ?_) isClosed_closedBall
  by_contra hx'
  rw [mem_closedBall, dist_eq_norm, not_le] at hx'
  exact hx (bump_zero_of hδ hx'.le)

/-- mean value property against a bump -/
theorem integral_mul_bump {V : Set ℂ} (hV : IsOpen V) {g : ℂ → ℝ} (hg : HarmonicOnNhd g V)
    {δ : ℝ} (hδ : 0 < δ) {y : ℂ} (hB : closedBall y δ ⊆ V) :
    ∫ x, g x * bump δ y x = g y := by
  set ψ : ℂ → ℝ := fun z => bump δ y (y + z) with hψ
  have hψc : Continuous ψ := (bump δ y).continuous.comp (by fun_prop)
  have hψs : ∀ z, δ < ‖z‖ → ψ z = 0 := fun z hz =>
    bump_zero_of hδ (by rw [add_sub_cancel_left]; exact hz.le)
  have hrad : ∀ (a : Circle) (z : ℂ), ψ (a * z) = ψ z := by
    intro a z
    simp only [hψ, bump_apply hδ, add_sub_cancel_left, base_eq]
    rw [mul_div_assoc, GM.radProf_rot]
  have h1 := GM.integral_mul_radial_of_harmonic hV hg hB hψc hψs hrad
  have h2 : ∫ z, ψ z = 1 := by
    rw [hψ, integral_add_left_eq_self (fun x => bump δ y x) y, integral_bump hδ]
  rw [h2, mul_one] at h1
  rw [← h1, hψ]
  exact (integral_add_left_eq_self (fun x => g x * bump δ y x) y).symm

theorem integrable_mul_bump {δ : ℝ} (hδ : 0 < δ) {y : ℂ} {g : ℂ → ℝ}
    (hg : ContinuousOn g (closedBall y δ)) : Integrable fun w => g w * bump δ y w := by
  have e : (fun w => g w * bump δ y w) =
      (closedBall y δ).indicator (fun w => g w * bump δ y w) := by
    funext w
    by_cases hw : w ∈ closedBall y δ
    · rw [indicator_of_mem hw]
    · rw [indicator_of_notMem hw]
      rw [mem_closedBall, dist_eq_norm, not_le] at hw
      rw [bump_zero_of hδ hw.le, mul_zero]
  rw [e, integrable_indicator_iff measurableSet_closedBall]
  exact (hg.mul (bump δ y).continuous.continuousOn).integrableOn_compact (isCompact_closedBall y δ)

theorem exists_logPot_le : ∃ B : ℝ, 0 ≤ B ∧ ∀ w : ℂ, ‖w‖ ≤ 1 → logPot base w ≤ B := by
  obtain ⟨B, hB⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_bound_of_continuousOn
    (LQGMetric.MarkovGermVer.contDiff_logPot base).continuous.continuousOn
  refine ⟨max B 0, le_max_right _ _, fun w hw => ?_⟩
  exact ((le_abs_self _).trans (hB w (by simpa using hw))).trans (le_max_left _ _)

theorem neg_logPot_bump_le {δ : ℝ} (hδ : 0 < δ) (y x : ℂ) {L : ℝ} (hL : 1 ≤ L)
    (hx : ‖x - y‖ + δ ≤ L) : -logPot (bump δ y) x ≤ Real.log L := by
  have hi := integrable_log_mul_test (bump δ y) x
  have hb : Integrable fun u => bump δ y u :=
    (bump δ y).continuous.integrable_of_hasCompactSupport (bump δ y).hasCompactSupport
  unfold logPot
  rw [← integral_neg]
  have : ∫ u, -(-Real.log ‖x - u‖ * bump δ y u) ≤ ∫ u, Real.log L * bump δ y u := by
    refine integral_mono hi.neg (hb.const_mul _) fun u => ?_
    simp only [neg_mul, neg_neg]
    by_cases hu : δ ≤ ‖u - y‖
    · rw [bump_zero_of hδ hu, mul_zero, mul_zero]
    refine mul_le_mul_of_nonneg_right ?_ (bump_nonneg hδ _ _)
    have h1 : ‖x - u‖ ≤ L := by
      have := norm_sub_le_norm_sub_add_norm_sub x y u
      rw [norm_sub_rev y u] at this
      linarith [not_le.1 hu]
    rcases (norm_nonneg (x - u)).eq_or_lt with h2 | h2
    · rw [← h2, Real.log_zero]
      exact Real.log_nonneg hL
    · exact Real.log_le_log h2 h1
  rwa [integral_const_mul, integral_bump hδ, mul_one] at this

theorem logPot_bump_le {B : ℝ} (hB : ∀ w : ℂ, ‖w‖ ≤ 1 → logPot base w ≤ B)
    {δ : ℝ} (hδ : 0 < δ) {y x : ℂ} (hx : ‖x - y‖ ≤ δ) :
    logPot (bump δ y) x ≤ -Real.log δ + B := by
  unfold bump
  rw [logPot_affTest hδ, integral_base, mul_one]
  have : ‖(x - y) / (δ : ℂ)‖ ≤ 1 := by
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hδ.le, div_le_one hδ]
    exact hx
  linarith [hB _ this]

theorem logCov_bump_sub {B : ℝ} (hB : ∀ w : ℂ, ‖w‖ ≤ 1 → logPot base w ≤ B)
    {δ δ' : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hδ' : 0 < δ') (hδ1' : δ' ≤ 1) (y y' : ℂ) :
    logCov (bump δ y - bump δ' y' : PlaneTest) (bump δ y - bump δ' y' : PlaneTest) ≤
      -Real.log δ - Real.log δ' + 2 * B + 2 * Real.log (‖y‖ + ‖y'‖ + 2) := by
  set a := bump δ y with ha
  set b := bump δ' y' with hb
  set L := ‖y‖ + ‖y'‖ + 2 with hL
  have hL1 : 1 ≤ L := by
    have := norm_nonneg y
    have := norm_nonneg y'
    linarith
  set K1 := -Real.log δ + B + Real.log L with hK1
  set K2 := -Real.log δ' + B + Real.log L with hK2
  have hcross : ∀ {e e' : ℝ}, 0 < e → 0 < e' → e ≤ 1 → e' ≤ 1 → ∀ z z' x : ℂ,
      ‖z‖ + ‖z'‖ + 2 = L → ‖x - z‖ ≤ e → -logPot (bump e' z') x ≤ Real.log L := by
    intro e e' _ he' h1 h1' z z' x hz hx
    refine neg_logPot_bump_le he' z' x hL1 ?_
    have h2 := norm_sub_le_norm_sub_add_norm_sub x z z'
    have h3 := norm_sub_le z z'
    linarith
  have hpt : ∀ x, (a - b) x * logPot (⇑(a - b)) x ≤ a x * K1 + b x * K2 := by
    intro x
    have hab : (a - b) x = a x - b x := rfl
    rw [hab, logPot_sub]
    have h1 : a x * (logPot a x - logPot b x) ≤ a x * K1 := by
      by_cases hx : δ ≤ ‖x - y‖
      · rw [ha, bump_zero_of hδ hx, zero_mul, zero_mul]
      have hx' : ‖x - y‖ ≤ δ := (not_le.1 hx).le
      refine mul_le_mul_of_nonneg_left ?_ (bump_nonneg hδ _ _)
      have h2 := logPot_bump_le hB hδ hx'
      have h3 := hcross hδ hδ' hδ1 hδ1' y y' x rfl hx'
      linarith
    have h2 : b x * (logPot b x - logPot a x) ≤ b x * K2 := by
      by_cases hx : δ' ≤ ‖x - y'‖
      · rw [hb, bump_zero_of hδ' hx, zero_mul, zero_mul]
      have hx' : ‖x - y'‖ ≤ δ' := (not_le.1 hx).le
      refine mul_le_mul_of_nonneg_left ?_ (bump_nonneg hδ' _ _)
      have h3 := logPot_bump_le hB hδ' hx'
      have h4 := hcross hδ' hδ hδ1' hδ1 y' y x (by rw [hL]; ring) hx'
      linarith
    nlinarith
  have hai : Integrable fun x => a x :=
    a.continuous.integrable_of_hasCompactSupport a.hasCompactSupport
  have hbi : Integrable fun x => b x :=
    b.continuous.integrable_of_hasCompactSupport b.hasCompactSupport
  have hint : Integrable fun x => (a - b) x * logPot (⇑(a - b)) x :=
    ((a - b).continuous.mul (LQGMetric.MarkovGermVer.contDiff_logPot (a - b)).continuous).integrable_of_hasCompactSupport
      (a - b).hasCompactSupport.mul_right
  rw [logCov_eq_integral_logPot]
  refine (integral_mono hint ((hai.mul_const _).add (hbi.mul_const _)) hpt).trans ?_
  simp only [Pi.add_apply]
  rw [integral_add (hai.mul_const _) (hbi.mul_const _), integral_mul_const, integral_mul_const,
    ha, hb, integral_bump hδ, integral_bump hδ', one_mul, one_mul, hK1, hK2]
  linarith

/-! ### Exponential moments -/

theorem lintegral_exp_abs_gaussian (v : ℝ≥0) :
    ∫⁻ x, ENNReal.ofReal (Real.exp |x|) ∂gaussianReal 0 v ≤
      ENNReal.ofReal (2 * Real.exp (v / 2)) := by
  have hi : ∀ s : ℝ, Integrable (fun x => Real.exp (s * x)) (gaussianReal 0 v) := fun s =>
    integrable_exp_mul_gaussianReal s
  have hm : ∀ s : ℝ, ∫ x, Real.exp (s * x) ∂gaussianReal 0 v = Real.exp (v * s ^ 2 / 2) := by
    intro s
    have h := congrFun (mgf_id_gaussianReal (μ := 0) (v := v)) s
    simp only [mgf, id_eq, zero_mul, zero_add] at h
    exact h
  have hsum := (hi 1).add (hi (-1))
  have hle : ∀ x : ℝ, Real.exp |x| ≤ Real.exp (1 * x) + Real.exp (-1 * x) := by
    intro x
    rw [one_mul, neg_one_mul]
    rcases le_total 0 x with h | h
    · rw [abs_of_nonneg h]
      linarith [Real.exp_pos (-x)]
    · rw [abs_of_nonpos h]
      linarith [Real.exp_pos x]
  calc ∫⁻ x, ENNReal.ofReal (Real.exp |x|) ∂gaussianReal 0 v
      ≤ ∫⁻ x, ENNReal.ofReal (Real.exp (1 * x) + Real.exp (-1 * x)) ∂gaussianReal 0 v :=
        lintegral_mono fun x => ENNReal.ofReal_le_ofReal (hle x)
    _ = ENNReal.ofReal (∫ x, (Real.exp (1 * x) + Real.exp (-1 * x)) ∂gaussianReal 0 v) := by
        rw [ofReal_integral_eq_lintegral_ofReal (show Integrable
          (fun x => Real.exp (1 * x) + Real.exp (-1 * x)) (gaussianReal 0 v) from hsum)
          (ae_of_all _ fun x => by positivity)]
    _ = ENNReal.ofReal (2 * Real.exp (v / 2)) := by
        rw [integral_add (hi 1) (hi (-1)), hm, hm]
        congr 1
        rw [two_mul]
        congr 2 <;> ring

/-- Jensen for the exponential of the absolute value of a mean. -/
theorem exp_abs_integral_le {X : Type} [MeasurableSpace X] {μ : Measure X}
    [IsProbabilityMeasure μ] {f : X → ℝ} (hf : AEStronglyMeasurable f μ) :
    ENNReal.ofReal (Real.exp |∫ x, f x ∂μ|) ≤ ∫⁻ x, ENNReal.ofReal (Real.exp |f x|) ∂μ := by
  by_cases hfin : ∫⁻ x, ENNReal.ofReal (Real.exp |f x|) ∂μ = ⊤
  · rw [hfin]
    exact le_top
  have hem : AEStronglyMeasurable (fun x => Real.exp |f x|) μ :=
    Real.continuous_exp.comp_aestronglyMeasurable hf.norm
  have he : Integrable (fun x => Real.exp |f x|) μ :=
    (lintegral_ofReal_ne_top_iff_integrable hem (ae_of_all _ fun x => (Real.exp_pos _).le)).1 hfin
  have hfi : Integrable f μ := by
    refine he.mono' hf (ae_of_all _ fun x => ?_)
    rw [Real.norm_eq_abs]
    linarith [Real.add_one_le_exp |f x|]
  rw [← ofReal_integral_eq_lintegral_ofReal he (ae_of_all _ fun x => (Real.exp_pos _).le)]
  refine ENNReal.ofReal_le_ofReal ?_
  have h1 : |∫ x, f x ∂μ| ≤ ∫ x, |f x| ∂μ := abs_integral_le_integral_abs
  refine (Real.exp_le_exp.2 h1).trans ?_
  exact convexOn_exp.map_integral_le Real.continuous_exp.continuousOn isClosed_univ
    (ae_of_all _ fun x => mem_univ _) hfi.abs he

/-! ### Dyadic rounding -/

def cell (k : ℕ) (y : ℂ) : ℤ × ℤ := (⌊y.re * 2 ^ k⌋, ⌊y.im * 2 ^ k⌋)

def corner (k : ℕ) (j : ℤ × ℤ) : ℂ := ⟨(j.1 : ℝ) / 2 ^ k, (j.2 : ℝ) / 2 ^ k⟩

theorem measurable_cell (k : ℕ) : Measurable (cell k) :=
  ((Complex.measurable_re.mul_const _).floor).prodMk ((Complex.measurable_im.mul_const _).floor)

theorem abs_floor_div_sub_le (k : ℕ) (t : ℝ) : |(⌊t * 2 ^ k⌋ : ℝ) / 2 ^ k - t| ≤ (1 / 2) ^ k := by
  have h2 : (0 : ℝ) < 2 ^ k := by positivity
  have e : (⌊t * 2 ^ k⌋ : ℝ) / 2 ^ k - t = ((⌊t * 2 ^ k⌋ : ℝ) - t * 2 ^ k) / 2 ^ k := by
    field_simp
  rw [e, abs_div, abs_of_pos h2, div_pow, one_pow]
  refine div_le_div_of_nonneg_right ?_ h2.le
  rw [abs_le]
  constructor
  · linarith [Int.lt_floor_add_one (t * 2 ^ k)]
  · linarith [Int.floor_le (t * 2 ^ k)]

theorem tendsto_corner (y : ℂ) : Tendsto (fun k => corner k (cell k y)) atTop (𝓝 y) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have h0 : Tendsto (fun k : ℕ => 2 * (1 / 2 : ℝ) ^ k) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num)).const_mul (2 : ℝ)
  refine squeeze_zero (fun _ => norm_nonneg _) (fun k => ?_) h0
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  rw [two_mul]
  exact add_le_add (abs_floor_div_sub_le k y.re) (abs_floor_div_sub_le k y.im)

/-! ### Growth -/

theorem growth {p : Seed} (hr : 0 < p.r) {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {h : Ω → PlaneField}
    (hh : HasLawOn P h (Background.plane p.r).law) {Γ : Type} [MeasurableSpace Γ]
    {G : Ω → Γ} (hG : Measurable G) {H : Ω → PlaneField} (hH : Measurable H)
    (hzero : ∀ᵐ x ∂P, ∀ ρ : PlaneTest, ∫ z, ρ z = 0 → H x ρ = h x ρ)
    (K : Kernel Γ PlaneField) [IsMarkovKernel K] (hK : Given P G H K) :
    ∀ᵐ x ∂P, ∀ S : Set ℂ, IsOpen S → ∀ m : ℂ → ℝ, HarmonicOnNhd m S →
      (∀ ψ : PlaneTest, tsupport ψ ⊆ S → ∫ u, u ψ ∂K (G x) = ∫ z, m z * ψ z) →
      Growth S m := by
  obtain ⟨B, hB0, hB⟩ := exists_logPot_le
  obtain ⟨M, hM0, hM⟩ := exists_base_le
  have hev : ∀ ψ : PlaneTest, Measurable fun u : PlaneField => u ψ := fun ψ =>
    measurable_distOn_iff.1 measurable_id ψ
  -- the law of `H` is the average of the kernel
  have hbind : P.map H = (P.map G).bind K := by
    ext A hA
    rw [Measure.map_apply hH hA, Measure.bind_apply hA K.aemeasurable,
      lintegral_map (K.measurable_coe hA) hG]
    have := hK.2.2.2.2 univ A MeasurableSet.univ hA
    simpa [Set.preimage] using this
  have htower : ∀ F : PlaneField → ℝ≥0∞, Measurable F →
      ∫⁻ x, ∫⁻ u, F u ∂K (G x) ∂P = ∫⁻ x, F (H x) ∂P := by
    intro F hF
    rw [← lintegral_map (f := fun a => ∫⁻ u, F u ∂K a) hF.lintegral_kernel hG,
      ← Measure.lintegral_bind K.aemeasurable hF.aemeasurable, ← hbind, lintegral_map hF hH]
  -- one reference bump at a time
  have hkey : ∀ (n₀ : ℕ) (y₀ : ℚ × ℚ), ∀ᵐ x ∂P, ∀ S : Set ℂ, IsOpen S → ∀ m : ℂ → ℝ,
      HarmonicOnNhd m S →
      (∀ ψ : PlaneTest, tsupport ψ ⊆ S → ∫ u, u ψ ∂K (G x) = ∫ z, m z * ψ z) →
      closedBall (⟨y₀.1, y₀.2⟩ : ℂ) ((1 / 2) ^ n₀) ⊆ S → Growth S m := by
    intro n₀ y₀
    set y1 : ℂ := ⟨y₀.1, y₀.2⟩ with hy1
    set δ₀ : ℝ := (1 / 2) ^ n₀ with hδ₀
    have hδ₀0 : 0 < δ₀ := by positivity
    have hδ₀1 : δ₀ ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    set ρ : ℕ → ℂ → PlaneTest := fun n y => bump ((1 / 2) ^ n) y - bump δ₀ y1 with hρ
    have hρ0 : ∀ n y, ∫ z, ρ n y z = 0 := by
      intro n y
      have h1 : (0 : ℝ) < (1 / 2) ^ n := by positivity
      have e : ∀ z, ρ n y z = bump ((1 / 2) ^ n) y z - bump δ₀ y1 z := fun _ => rfl
      simp_rw [e]
      rw [integral_sub ((bump _ y).continuous.integrable_of_hasCompactSupport
          (bump _ y).hasCompactSupport)
        ((bump δ₀ y1).continuous.integrable_of_hasCompactSupport (bump δ₀ y1).hasCompactSupport),
        integral_bump h1, integral_bump hδ₀0, sub_self]
    set f : ℕ → Γ → ℂ → ℝ := fun n a y => ∫ u, u (ρ n y) ∂K a with hf
    set W : ℕ → Γ → ℂ → ℝ≥0∞ := fun n a y =>
      liminf (fun k => ENNReal.ofReal (Real.exp |f n a (corner k (cell k y))|)) atTop with hW
    have hWm : ∀ n, Measurable fun q : Γ × ℂ => W n q.1 q.2 := by
      intro n
      refine .liminf fun k => ?_
      have h1 : Measurable fun q : Γ × (ℤ × ℤ) => f n q.1 (corner k q.2) := by
        refine measurable_from_prod_countable_left fun j => ?_
        exact ((hev (ρ n (corner k j))).stronglyMeasurable.integral_kernel (κ := K)).measurable
      have h2 : Measurable fun q : Γ × ℂ => f n q.1 (corner k (cell k q.2)) :=
        h1.comp (measurable_fst.prodMk ((measurable_cell k).comp measurable_snd))
      exact (Real.measurable_exp.comp h2.abs).ennreal_ofReal
    set Z : ℕ → Γ → ℝ≥0∞ := fun n a => ∫⁻ y in closedBall (0 : ℂ) (2 ^ n + 1), W n a y with hZ
    have hZm : ∀ n, Measurable (Z n) := fun n =>
      (hWm n).lintegral_prod_right' (ν := volume.restrict (closedBall (0 : ℂ) (2 ^ n + 1)))
    set C0 : ℝ := -Real.log δ₀ + 2 * B + 2 * Real.log (‖y1‖ + 3) with hC0
    -- expectation of one rounded value
    have hone : ∀ n : ℕ, ∀ y : ℂ, ‖y‖ ≤ 2 ^ n + 2 →
        ∫⁻ x, ENNReal.ofReal (Real.exp |f n (G x) y|) ∂P ≤
          ENNReal.ofReal (2 * Real.exp ((3 * n + C0 + 3) / 2)) := by
      intro n y hy
      have hδn : (0 : ℝ) < (1 / 2) ^ n := by positivity
      have hδn1 : ((1 / 2 : ℝ)) ^ n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      have hF : Measurable fun u : PlaneField => ENNReal.ofReal (Real.exp |u (ρ n y)|) :=
        (Real.measurable_exp.comp (hev _).abs).ennreal_ofReal
      have hvar : logCov (ρ n y) (ρ n y) ≤ 3 * n + C0 + 3 := by
        have h1 := logCov_bump_sub hB hδn hδn1 hδ₀0 hδ₀1 y y1
        have h2 : -Real.log ((1 / 2 : ℝ) ^ n) = n * Real.log 2 := by
          rw [Real.log_pow, one_div, Real.log_inv]
          ring
        have h3 : Real.log (‖y‖ + ‖y1‖ + 2) ≤ (n + 1) * Real.log 2 + Real.log (‖y1‖ + 3) := by
          have h4 : (1 : ℝ) ≤ 2 ^ n := one_le_pow₀ (by norm_num)
          have h5 : ‖y‖ + ‖y1‖ + 2 ≤ 2 ^ (n + 1) * (‖y1‖ + 3) := by
            have := norm_nonneg y1
            rw [pow_succ]
            nlinarith
          refine (Real.log_le_log (by positivity) h5).trans_eq ?_
          rw [Real.log_mul (by positivity) (by positivity), Real.log_pow]
          push_cast
          ring
        have h6 : Real.log 2 ≤ 0.7 := by
          have := Real.log_two_lt_d9
          linarith
        have h7 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
        have h8 : (0 : ℝ) ≤ n := Nat.cast_nonneg _
        have e : ρ n y = bump ((1 / 2) ^ n) y - bump δ₀ y1 := rfl
        rw [e]
        refine h1.trans ?_
        rw [hC0]
        nlinarith
      calc ∫⁻ x, ENNReal.ofReal (Real.exp |f n (G x) y|) ∂P
          ≤ ∫⁻ x, ∫⁻ u, ENNReal.ofReal (Real.exp |u (ρ n y)|) ∂K (G x) ∂P :=
            lintegral_mono fun x => exp_abs_integral_le (hev _).aestronglyMeasurable
        _ = ∫⁻ x, ENNReal.ofReal (Real.exp |H x (ρ n y)|) ∂P := htower _ hF
        _ = ∫⁻ t, ENNReal.ofReal (Real.exp |t|) ∂(P.map fun x => h x (ρ n y)) := by
            have hm : AEMeasurable (fun x => h x (ρ n y)) P := (hev _).comp_aemeasurable hh.1
            rw [lintegral_map' (f := fun t : ℝ => ENNReal.ofReal (Real.exp |t|))
              (by fun_prop) hm]
            exact lintegral_congr_ae (hzero.mono fun x hx => by
              change ENNReal.ofReal (Real.exp |H x (ρ n y)|)
                = ENNReal.ofReal (Real.exp |h x (ρ n y)|)
              rw [hx _ (hρ0 n y)])
        _ ≤ ENNReal.ofReal (2 * Real.exp ((logCov (ρ n y) (ρ n y)).toNNReal / 2)) := by
            rw [law_zero_mass hr hh _ (hρ0 n y)]
            exact lintegral_exp_abs_gaussian _
        _ ≤ _ := by
            refine ENNReal.ofReal_le_ofReal ?_
            refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by norm_num)
            refine div_le_div_of_nonneg_right ?_ (by norm_num)
            rw [Real.coe_toNNReal']
            refine max_le hvar ?_
            have h1 : (0 : ℝ) ≤ Real.log (‖y1‖ + 3) := Real.log_nonneg (by
              have := norm_nonneg y1
              linarith)
            have h2 : 0 ≤ -Real.log δ₀ := neg_nonneg.2 (Real.log_nonpos hδ₀0.le hδ₀1)
            have h3 : (0 : ℝ) ≤ n := Nat.cast_nonneg _
            rw [hC0]
            linarith
    have hEZ : ∀ n : ℕ, ∫⁻ x, Z n (G x) ∂P ≤
        volume (closedBall (0 : ℂ) (2 ^ n + 1)) *
          ENNReal.ofReal (2 * Real.exp ((3 * n + C0 + 3) / 2)) := by
      intro n
      have hsw : ∫⁻ x, Z n (G x) ∂P =
          ∫⁻ y in closedBall (0 : ℂ) (2 ^ n + 1), ∫⁻ x, W n (G x) y ∂P := by
        refine lintegral_lintegral_swap (f := fun x y => W n (G x) y) ?_
        exact ((hWm n).comp ((hG.comp measurable_fst).prodMk measurable_snd)).aemeasurable
      rw [hsw, mul_comm, ← setLIntegral_const]
      refine setLIntegral_mono measurable_const fun y hy => ?_
      have hy' : ‖y‖ ≤ 2 ^ n + 1 := by simpa using hy
      have hFm : ∀ k, Measurable fun x =>
          ENNReal.ofReal (Real.exp |f n (G x) (corner k (cell k y))|) := by
        intro k
        have h1 : Measurable fun a => f n a (corner k (cell k y)) :=
          ((hev _).stronglyMeasurable.integral_kernel (κ := K)).measurable
        exact (Real.measurable_exp.comp (h1.comp hG).abs).ennreal_ofReal
      refine (lintegral_liminf_le hFm).trans ?_
      refine liminf_le_of_frequently_le' (Eventually.frequently ?_)
      have h1 := (tendsto_corner y).norm
      filter_upwards [h1.eventually_le_const (show ‖y‖ < 2 ^ n + 2 by linarith)] with k hk
      exact hone n _ hk
    have hsum : ∫⁻ x, ∑' n : ℕ, Z n (G x) * ENNReal.ofReal (Real.exp (-(4 * n))) ∂P ≠ ⊤ := by
      set C1 : ℝ := π * 4 * (2 * Real.exp ((C0 + 3) / 2)) with hC1
      have hterm : ∀ n : ℕ, ∫⁻ x, Z n (G x) * ENNReal.ofReal (Real.exp (-(4 * n))) ∂P ≤
          ENNReal.ofReal (C1 * Real.exp (-1) ^ n) := by
        intro n
        rw [lintegral_mul_const _ (show Measurable fun x => Z n (G x) from (hZm n).comp hG)]
        refine (mul_le_mul' (hEZ n) le_rfl).trans ?_
        have h4 : (1 : ℝ) ≤ 2 ^ n := one_le_pow₀ (by norm_num)
        have hvol : volume (closedBall (0 : ℂ) (2 ^ n + 1)) ≤
            ENNReal.ofReal (π * 4 * Real.exp (1.4 * n)) := by
          rw [Complex.volume_closedBall, ← ENNReal.ofReal_pow (by positivity),
            ← ENNReal.ofReal_coe_nnreal, NNReal.coe_real_pi,
            ← ENNReal.ofReal_mul (by positivity)]
          refine ENNReal.ofReal_le_ofReal ?_
          have h5 : ((2 : ℝ) ^ n) ^ 2 ≤ Real.exp (1.4 * n) := by
            have h6 : (2 : ℝ) ^ n ≤ Real.exp (0.7 * n) := by
              have h7 : (2 : ℝ) ≤ Real.exp 0.7 := by
                have := Real.log_two_lt_d9
                calc (2 : ℝ) = Real.exp (Real.log 2) := (Real.exp_log two_pos).symm
                  _ ≤ Real.exp 0.7 := Real.exp_le_exp.2 (by linarith)
              rw [mul_comm, Real.exp_nat_mul]
              exact pow_le_pow_left₀ (by norm_num) h7 n
            refine (pow_le_pow_left₀ (by positivity) h6 2).trans_eq ?_
            rw [← Real.exp_nat_mul]
            congr 1
            push_cast
            ring
          have h8 : ((2 : ℝ) ^ n + 1) ^ 2 ≤ 4 * Real.exp (1.4 * n) := by nlinarith
          have := Real.pi_pos
          nlinarith
        refine (mul_le_mul' (mul_le_mul' hvol le_rfl) le_rfl).trans ?_
        rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
        refine ENNReal.ofReal_le_ofReal ?_
        have e : π * 4 * Real.exp (1.4 * n) * (2 * Real.exp ((3 * n + C0 + 3) / 2)) *
            Real.exp (-(4 * n)) = C1 * Real.exp (-(1.1 * n)) := by
          have h9 : Real.exp (1.4 * n) * Real.exp ((3 * n + C0 + 3) / 2) * Real.exp (-(4 * n)) =
              Real.exp ((C0 + 3) / 2) * Real.exp (-(1.1 * n)) := by
            rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
            congr 1
            ring
          rw [hC1]
          linear_combination (π * 4 * 2) * h9
        rw [e]
        refine mul_le_mul_of_nonneg_left ?_ (by rw [hC1]; positivity)
        rw [← Real.exp_nat_mul]
        refine Real.exp_le_exp.2 ?_
        have : (0 : ℝ) ≤ n := Nat.cast_nonneg _
        nlinarith
      rw [lintegral_tsum (f := fun n x => Z n (G x) * ENNReal.ofReal (Real.exp (-(4 * n))))
        (fun n => (((hZm n).comp hG).mul_const _).aemeasurable)]
      refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum hterm)
      have hs : Summable fun n : ℕ => C1 * Real.exp (-1) ^ n :=
        (summable_geometric_of_lt_one (Real.exp_pos _).le
          (Real.exp_lt_one_iff.2 (by norm_num))).mul_left _
      exact hs.tsum_ofReal_ne_top
    have hae := ae_lt_top (Measurable.ennreal_tsum fun n => ((hZm n).comp hG).mul_const _) hsum
    filter_upwards [hae] with x hx
    intro S hS m hm hmean hsub
    set T : ℝ := (∑' n : ℕ, Z n (G x) * ENNReal.ofReal (Real.exp (-(4 * n)))).toReal with hT
    have hT0 : 0 ≤ T := ENNReal.toReal_nonneg
    have hZle : ∀ n : ℕ, Z n (G x) ≤ ENNReal.ofReal (T * Real.exp (4 * n)) := by
      intro n
      have h1 : Z n (G x) * ENNReal.ofReal (Real.exp (-(4 * n))) ≤ ENNReal.ofReal T := by
        rw [hT]
        exact le_trans (ENNReal.le_tsum
          (f := fun i : ℕ => Z i (G x) * ENNReal.ofReal (Real.exp (-(4 * (i : ℝ))))) n)
          (le_of_eq (ENNReal.ofReal_toReal hx.ne).symm)
      have h2 : ENNReal.ofReal (Real.exp (-(4 * n))) * ENNReal.ofReal (Real.exp (4 * n)) = 1 := by
        rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, neg_add_cancel,
          Real.exp_zero, ENNReal.ofReal_one]
      rw [ENNReal.ofReal_mul hT0]
      refine le_trans ?_ (mul_le_mul' h1 le_rfl)
      rw [mul_assoc, h2, mul_one]
    set c : ℝ := m y1 with hc
    set C : ℝ := |c| + |Real.log (M * (T + 1))| + 6 with hC
    have hC0' : 0 < C := by positivity
    refine ⟨C, hC0', fun n z hz hzn hzd => ?_⟩
    set r : ℝ := (1 / 2) ^ n with hrn
    have hr0 : 0 < r := by positivity
    have hr1 : r ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    have h4r : 4 / (2 : ℝ) ^ n = 4 * r := by rw [hrn, div_pow, one_pow]; ring
    rw [h4r] at hzd
    have hball : ∀ (y : ℂ) (s : ℝ), dist y z + s < 4 * r → closedBall y s ⊆ S := by
      intro y s hs w hw
      by_contra hwS
      have h1 : infDist z Sᶜ ≤ dist z w := infDist_le_dist_of_mem hwS
      have h2 := dist_triangle z y w
      rw [mem_closedBall, dist_comm] at hw
      rw [dist_comm y z] at hs
      linarith
    have hzS : closedBall z r ⊆ S := hball z r (by rw [dist_self]; linarith)
    -- the liminf is the true value near `z`
    have hWval : ∀ y, dist y z ≤ r → W n (G x) y = ENNReal.ofReal (Real.exp |m y - c|) := by
      intro y hy
      have hyS : closedBall y (2 * r) ⊆ S := hball y _ (by linarith)
      have hyin : y ∈ S := hyS (mem_closedBall_self (by positivity))
      refine Tendsto.liminf_eq ?_
      refine (ENNReal.continuous_ofReal.tendsto _).comp
        ((Real.continuous_exp.tendsto _).comp (Tendsto.abs ?_))
      have h1 : Tendsto (fun k => m (corner k (cell k y)) - c) atTop (𝓝 (m y - c)) :=
        ((hm y hyin).1.continuousAt.tendsto.comp (tendsto_corner y)).sub_const c
      refine h1.congr' ?_
      have h2 := (tendsto_iff_dist_tendsto_zero.1 (tendsto_corner y)).eventually_le_const hr0
      filter_upwards [h2] with k hk
      have h3 : closedBall (corner k (cell k y)) r ⊆ S := by
        intro w hw
        apply hyS
        rw [mem_closedBall] at hw ⊢
        have := dist_triangle w (corner k (cell k y)) y
        linarith
      set v : ℂ := corner k (cell k y) with hv
      have ht : tsupport (ρ n v : ℂ → ℝ) ⊆ S := by
        have h4 : tsupport (ρ n v : ℂ → ℝ) ⊆ closedBall v r ∪ closedBall y1 δ₀ := by
          refine closure_minimal (fun w hw => ?_) (isClosed_closedBall.union isClosed_closedBall)
          by_contra hc'
          rw [mem_union, not_or] at hc'
          have e1 : bump r v w = 0 :=
            image_eq_zero_of_notMem_tsupport fun h' => hc'.1 (tsupport_bump hr0 v h')
          have e2 : bump δ₀ y1 w = 0 :=
            image_eq_zero_of_notMem_tsupport fun h' => hc'.2 (tsupport_bump hδ₀0 y1 h')
          exact hw (show bump r v w - bump δ₀ y1 w = 0 by rw [e1, e2, sub_zero])
        exact h4.trans (union_subset h3 hsub)
      have hv1 : ∫ w, m w * bump r v w = m v := integral_mul_bump hS hm hr0 h3
      have hv2 : ∫ w, m w * bump δ₀ y1 w = c := integral_mul_bump hS hm hδ₀0 hsub
      have i1 := integrable_mul_bump hr0 (y := v) (g := m) fun w hw =>
        (hm w (h3 hw)).1.continuousAt.continuousWithinAt
      have i2 := integrable_mul_bump hδ₀0 (y := y1) (g := m) fun w hw =>
        (hm w (hsub hw)).1.continuousAt.continuousWithinAt
      show m v - c = ∫ u, u (ρ n v) ∂K (G x)
      rw [hmean _ ht]
      have e : ∀ w, m w * ρ n v w = m w * bump r v w - m w * bump δ₀ y1 w := fun w => by
        rw [← mul_sub]; rfl
      simp_rw [e]
      rw [integral_sub i1 i2, hv1, hv2]
    have hint : Integrable (fun y => Real.exp |m y - c| * bump r z y) ∧
        ∫ y, Real.exp |m y - c| * bump r z y ≤ M * (r ^ 2)⁻¹ * (T * Real.exp (4 * n)) := by
      have hmcc : ContinuousOn m (closedBall z r) := fun y hy =>
        (hm y (hzS hy)).1.continuousAt.continuousWithinAt
      have hmc : ContinuousOn (fun y => Real.exp |m y - c|) (closedBall z r) :=
        Real.continuous_exp.comp_continuousOn (hmcc.sub continuousOn_const).abs
      have hI : Integrable (fun y => Real.exp |m y - c| * bump r z y) :=
        integrable_mul_bump hr0 hmc
      refine ⟨hI, ?_⟩
      have h1 : ENNReal.ofReal (∫ y, Real.exp |m y - c| * bump r z y) ≤
          ENNReal.ofReal (M * (r ^ 2)⁻¹ * (T * Real.exp (4 * n))) := by
        rw [ofReal_integral_eq_lintegral_ofReal hI
          (ae_of_all _ fun y => mul_nonneg (Real.exp_pos _).le (bump_nonneg hr0 _ _))]
        have h2 : ∀ y, ENNReal.ofReal (Real.exp |m y - c| * bump r z y) ≤
            (closedBall z r).indicator
              (fun y => ENNReal.ofReal (M * (r ^ 2)⁻¹) * W n (G x) y) y := by
          intro y
          by_cases hy : y ∈ closedBall z r
          · rw [indicator_of_mem hy, hWval y (mem_closedBall.1 hy),
              ← ENNReal.ofReal_mul (by positivity)]
            refine ENNReal.ofReal_le_ofReal ?_
            rw [mul_comm (M * _)]
            refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
            rw [bump_apply hr0, mul_comm M]
            exact mul_le_mul_of_nonneg_left (hM _) (by positivity)
          · rw [indicator_of_notMem hy]
            rw [mem_closedBall, dist_eq_norm, not_le] at hy
            rw [bump_zero_of hr0 hy.le, mul_zero, ENNReal.ofReal_zero]
        refine (lintegral_mono h2).trans ?_
        rw [lintegral_indicator measurableSet_closedBall,
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
          ENNReal.ofReal_mul (show (0 : ℝ) ≤ M * (r ^ 2)⁻¹ by positivity)]
        refine mul_le_mul' le_rfl ?_
        refine le_trans (lintegral_mono_set fun y hy => ?_) (hZle n)
        rw [mem_closedBall, dist_zero_right]
        rw [mem_closedBall, dist_eq_norm] at hy
        have := norm_le_norm_add_norm_sub' y z
        linarith
      exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 h1
    have hjen : Real.exp |m z - c| ≤ ∫ y, Real.exp |m y - c| * bump r z y := by
      have hbi : Integrable fun y => bump r z y :=
        (bump r z).continuous.integrable_of_hasCompactSupport (bump r z).hasCompactSupport
      have hmcont : ContinuousOn m (closedBall z r) := fun y hy =>
        (hm y (hzS hy)).1.continuousAt.continuousWithinAt
      have hgi : ∀ g : ℂ → ℝ, ContinuousOn g (closedBall z r) →
          Integrable fun y => g y * bump r z y := fun g hg => integrable_mul_bump hr0 hg
      have hmean_z : ∫ y, (m y - c) * bump r z y = m z - c := by
        simp_rw [sub_mul]
        rw [integral_sub (hgi m hmcont) (hbi.const_mul c), integral_const_mul, integral_bump hr0,
          mul_one, integral_mul_bump hS hm hr0 hzS]
      set t : ℝ := ∫ y, |m y - c| * bump r z y with ht
      have habs : ContinuousOn (fun y => |m y - c|) (closedBall z r) :=
        (hmcont.sub continuousOn_const).abs
      have h1 : |m z - c| ≤ t := by
        rw [← hmean_z]
        refine abs_integral_le_integral_abs.trans_eq (integral_congr_ae (ae_of_all _ fun y => ?_))
        simp only
        rw [abs_mul, abs_of_nonneg (bump_nonneg hr0 _ _)]
      refine (Real.exp_le_exp.2 h1).trans ?_
      have h2 : ∫ y, (Real.exp t * (1 - t) * bump r z y +
          Real.exp t * (|m y - c| * bump r z y)) = Real.exp t := by
        rw [integral_add (hbi.const_mul _) ((hgi _ habs).const_mul _), integral_const_mul,
          integral_const_mul, integral_bump hr0, ← ht]
        ring
      rw [← h2]
      refine integral_mono ((hbi.const_mul _).add ((hgi _ habs).const_mul _)) hint.1 fun y => ?_
      have h3 : Real.exp t * (1 - t + |m y - c|) ≤ Real.exp |m y - c| := by
        have h4 := Real.add_one_le_exp (|m y - c| - t)
        have h5 := mul_le_mul_of_nonneg_left h4 (Real.exp_pos t).le
        rw [← Real.exp_add, add_sub_cancel] at h5
        linarith
      have h6 := mul_le_mul_of_nonneg_right h3 (bump_nonneg hr0 z y)
      nlinarith
    have hfin : Real.exp |m z - c| ≤ M * (T + 1) * Real.exp (6 * n) := by
      refine hjen.trans (hint.2.trans ?_)
      have h1 : (r ^ 2)⁻¹ ≤ Real.exp (2 * n) := by
        have h7 : (4 : ℝ) ≤ Real.exp 2 := by
          have h8 := Real.add_one_le_exp (1 : ℝ)
          have h9 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by
            rw [← Real.exp_add]
            norm_num
          nlinarith
        have e : (r ^ 2)⁻¹ = (4 : ℝ) ^ n := by
          rw [hrn, ← pow_mul, mul_comm n 2, pow_mul, ← inv_pow]
          norm_num
        rw [e, mul_comm, Real.exp_nat_mul]
        exact pow_le_pow_left₀ (by norm_num) h7 n
      have h2 : Real.exp (2 * n) * Real.exp (4 * n) = Real.exp (6 * n) := by
        rw [← Real.exp_add]
        congr 1
        ring
      have h3 : M * (r ^ 2)⁻¹ * (T * Real.exp (4 * n)) ≤
          M * Real.exp (2 * n) * ((T + 1) * Real.exp (4 * n)) := by
        refine mul_le_mul (mul_le_mul_of_nonneg_left h1 hM0.le)
          (mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le)
          (by positivity) (by positivity)
      refine h3.trans_eq ?_
      rw [← h2]
      ring
    have h1 : |m z - c| ≤ Real.log (M * (T + 1)) + 6 * n := by
      have h2 := Real.log_le_log (Real.exp_pos _) hfin
      rwa [Real.log_exp, Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_exp] at h2
    have h3 := abs_sub_abs_le_abs_sub (m z) c
    have h4 := le_abs_self (Real.log (M * (T + 1)))
    have h5 : (0 : ℝ) ≤ n := Nat.cast_nonneg _
    have h6 := abs_nonneg c
    have h7 := abs_nonneg (Real.log (M * (T + 1)))
    rw [hC]
    nlinarith
  have hall : ∀ᵐ x ∂P, ∀ (n₀ : ℕ) (y₀ : ℚ × ℚ), ∀ S : Set ℂ, IsOpen S → ∀ m : ℂ → ℝ,
      HarmonicOnNhd m S →
      (∀ ψ : PlaneTest, tsupport ψ ⊆ S → ∫ u, u ψ ∂K (G x) = ∫ z, m z * ψ z) →
      closedBall (⟨y₀.1, y₀.2⟩ : ℂ) ((1 / 2) ^ n₀) ⊆ S → Growth S m := by
    rw [ae_all_iff]
    intro n₀
    rw [ae_all_iff]
    exact hkey n₀
  filter_upwards [hall] with x hx
  intro S hS m hm hmean
  by_cases hne : S.Nonempty
  swap
  · refine ⟨1, one_pos, fun n z hz => absurd ⟨z, hz⟩ hne⟩
  obtain ⟨w, hw⟩ := hne
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hS w hw
  obtain ⟨n₀, hn₀⟩ := exists_pow_lt_of_lt_one (show 0 < ε / 2 by positivity)
    (show (1 / 2 : ℝ) < 1 by norm_num)
  have h1 := tendsto_corner w
  obtain ⟨k, hk⟩ := (Metric.tendsto_nhds.1 h1 (ε / 2) (by positivity)).exists
  set y₀ : ℚ × ℚ := (((cell k w).1 : ℚ) / 2 ^ k, ((cell k w).2 : ℚ) / 2 ^ k) with hy₀
  have he : (⟨y₀.1, y₀.2⟩ : ℂ) = corner k (cell k w) := by
    apply Complex.ext <;> simp [hy₀, corner]
  refine hx n₀ y₀ S hS m hm hmean fun v hv => hball ?_
  rw [he, mem_closedBall] at hv
  rw [mem_ball]
  have := dist_triangle v (corner k (cell k w)) w
  linarith

end IGBlueprint.Lib.N29_7.Growth
