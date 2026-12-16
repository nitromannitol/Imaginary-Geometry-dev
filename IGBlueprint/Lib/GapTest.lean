import IGBlueprint.Lib.GapPath
import InteractingSLE.Stochastic.Bessel.Estimate

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal Real

/-! # The two-ended test function of the radial gap occupation estimate

For the regularized gap drift `b = gDrift a m ε` and noise `e`, the test function
`Φ y = F y + F (2π - y)` with Leo's `F = testFun p ε` satisfies, uniformly in `ε ≤ η`,
`LΦ ≥ (p/24) (2η)^{p-1} (cut η y + cut η (2π - y)) |b y| - C` (`le_gen`), where
`LΦ = Φ' b + (e²/2) Φ''` and `32 e² (1 - p) ≤ a`. Near each end the drift is a Bessel drift
`≥ a / max y ε` up to a bounded term, as in Leo's `Bessel.le_testFun_generator`. -/

namespace IGBlueprint.Lib.GapTest

open InteractingSLE.Bessel IGBlueprint.Lib.GapPath

variable {p ε : ℝ}

/-! ### The test function and its derivatives -/

def phi (p ε y : ℝ) : ℝ := testFun p ε y + testFun p ε (2 * π - y)
def phi1 (p ε y : ℝ) : ℝ := testFunDeriv p ε y - testFunDeriv p ε (2 * π - y)
def phi2 (p ε y : ℝ) : ℝ := testFunDeriv2 p ε y + testFunDeriv2 p ε (2 * π - y)
def phi3 (p ε y : ℝ) : ℝ := testFunDeriv3 p ε y - testFunDeriv3 p ε (2 * π - y)

theorem hasDerivAt_reflect {f : ℝ → ℝ} {f' : ℝ} {y : ℝ} (h : HasDerivAt f f' (2 * π - y)) :
    HasDerivAt (fun z => f (2 * π - z)) (-f') y := by
  have := h.comp y ((hasDerivAt_id y).const_sub (2 * π))
  simpa [Function.comp_def] using this

theorem hasDerivAt_phi (hε : 0 < ε) (y : ℝ) : HasDerivAt (phi p ε) (phi1 p ε y) y := by
  have := (hasDerivAt_testFun (p := p) hε y).add (hasDerivAt_reflect (hasDerivAt_testFun (p := p) hε _))
  exact this.congr_deriv (by rw [phi1]; ring)

theorem hasDerivAt_phi1 (hε : 0 < ε) (y : ℝ) : HasDerivAt (phi1 p ε) (phi2 p ε y) y := by
  have := (hasDerivAt_testFunDeriv (p := p) hε y).sub
    (hasDerivAt_reflect (hasDerivAt_testFunDeriv (p := p) hε _))
  exact this.congr_deriv (by rw [phi2]; ring)

theorem hasDerivAt_phi2 (hε : 0 < ε) (y : ℝ) : HasDerivAt (phi2 p ε) (phi3 p ε y) y := by
  have := (hasDerivAt_testFunDeriv2 (p := p) hε y).add
    (hasDerivAt_reflect (hasDerivAt_testFunDeriv2 (p := p) hε _))
  exact this.congr_deriv (by rw [phi3]; ring)

theorem contDiff_phi (hε : 0 < ε) : ContDiff ℝ 3 (phi p ε) :=
  (contDiff_testFun hε).add ((contDiff_testFun hε).comp (contDiff_const.sub contDiff_id))

theorem deriv_phi (hε : 0 < ε) : deriv (phi p ε) = phi1 p ε :=
  funext fun y => (hasDerivAt_phi hε y).deriv

theorem iteratedDeriv_two_phi (hε : 0 < ε) : iteratedDeriv 2 (phi p ε) = phi2 p ε := by
  rw [iteratedDeriv_succ, iteratedDeriv_one, deriv_phi hε]
  exact funext fun y => (hasDerivAt_phi1 hε y).deriv

theorem iteratedDeriv_three_phi (hε : 0 < ε) : iteratedDeriv 3 (phi p ε) = phi3 p ε := by
  rw [iteratedDeriv_succ, iteratedDeriv_two_phi hε]
  exact funext fun y => (hasDerivAt_phi2 hε y).deriv

theorem norm_derivs_phi_le (hp0 : 0 < p) (hp1 : p ≤ 1) (hε : 0 < ε) (y : ℝ) :
    ‖fderiv ℝ (phi p ε) y‖ ≤ 2 * testFunBound p ε ∧
      ‖iteratedFDeriv ℝ 2 (phi p ε) y‖ ≤ 2 * testFunBound p ε ∧
      ‖iteratedFDeriv ℝ 3 (phi p ε) y‖ ≤ 2 * testFunBound p ε := by
  obtain ⟨-, -, -⟩ := norm_derivs_testFun_le hp0 hp1 hε y
  have h1 := abs_testFunDeriv_le hp0 hp1 hε y
  have h1' := abs_testFunDeriv_le hp0 hp1 hε (2 * π - y)
  have h2 := abs_testFunDeriv2_le hp0 hp1 hε y
  have h2' := abs_testFunDeriv2_le hp0 hp1 hε (2 * π - y)
  have h3 := abs_testFunDeriv3_le hp0 hp1 hε y
  have h3' := abs_testFunDeriv3_le hp0 hp1 hε (2 * π - y)
  have a1 : 0 ≤ p * (ε / 2) ^ (p - 1) := by positivity
  have a2 : 0 ≤ p * (1 - p) * (ε / 2) ^ (p - 2) :=
    mul_nonneg (mul_nonneg hp0.le (by linarith)) (by positivity)
  have a3 : 0 ≤ p * (1 - p) * ((2 - p) * (ε / 2) ^ (p - 3) + (ε / 2) ^ (p - 2) * (1 / (2 * ε))) :=
    mul_nonneg (mul_nonneg hp0.le (by linarith))
      (add_nonneg (mul_nonneg (by linarith) (by positivity)) (by positivity))
  unfold testFunBound
  refine ⟨?_, ?_, ?_⟩
  · rw [← norm_deriv_eq_norm_fderiv, deriv_phi hε, Real.norm_eq_abs, phi1]
    have := abs_sub (testFunDeriv p ε y) (testFunDeriv p ε (2 * π - y))
    linarith
  · rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, iteratedDeriv_two_phi hε, Real.norm_eq_abs, phi2]
    have := abs_add_le (testFunDeriv2 p ε y) (testFunDeriv2 p ε (2 * π - y))
    linarith
  · rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, iteratedDeriv_three_phi hε, Real.norm_eq_abs,
      phi3]
    have := abs_sub (testFunDeriv3 p ε y) (testFunDeriv3 p ε (2 * π - y))
    linarith

theorem dynkinGen_phi_eq (hε : 0 < ε) (b : ℝ → ℝ) (e y : ℝ) :
    QuantumZipper.dynkinGen b e (phi p ε) y = phi1 p ε y * b y + e ^ 2 / 2 * phi2 p ε y := by
  unfold QuantumZipper.dynkinGen
  rw [fderiv_eq_smul_deriv, deriv_phi hε, iteratedFDeriv_apply_eq_iteratedDeriv_mul_prod,
    iteratedDeriv_two_phi hε]
  simp [smul_eq_mul, Fin.prod_univ_two]
  ring

theorem phi_nonneg (hp0 : 0 < p) (hε : 0 < ε) {y : ℝ} (hy : y ∈ Icc 0 (2 * π)) :
    0 ≤ phi p ε y :=
  add_nonneg (testFun_nonneg hp0 hε hy.1) (testFun_nonneg hp0 hε (by linarith [hy.2]))

theorem phi_le (hp0 : 0 < p) (hp1 : p ≤ 1) (hε : 0 < ε) (y : ℝ) :
    phi p ε y ≤ 2 + 2 * π + 2 * |y| := by
  have h1 := (testFun_le hp0 hp1 hε y).trans (rpow_le_one_add (le_max_right _ _) hp0.le hp1)
  have h2 := (testFun_le hp0 hp1 hε (2 * π - y)).trans
    (rpow_le_one_add (le_max_right _ _) hp0.le hp1)
  have h3 : max y 0 ≤ |y| := max_le (le_abs_self y) (abs_nonneg y)
  have h4 : max (2 * π - y) 0 ≤ 2 * π + |y| :=
    max_le (by linarith [neg_abs_le y]) (by positivity)
  unfold phi; linarith

/-! ### Elementary bounds -/

theorem monotone_softMax (hε : 0 < ε) : Monotone (softMax ε) :=
  monotone_of_deriv_nonneg (fun x => (hasDerivAt_softMax hε x).differentiableAt)
    fun x => by rw [(hasDerivAt_softMax hε x).deriv]; exact softMaxDeriv_nonneg hε x

theorem testFunDeriv_anti (hp1 : p ≤ 1) (hp0 : 0 ≤ p) (hε : 0 < ε) {x y : ℝ} (h : x ≤ y) :
    testFunDeriv p ε y ≤ testFunDeriv p ε x :=
  mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos (softMax_pos hε x)
    (monotone_softMax hε h) (by linarith)) hp0

/-- `g y ≤ p (max y ε / 2)^{p-1}`. -/
theorem testFunDeriv_le_max (hp1 : p ≤ 1) (hp0 : 0 ≤ p) (hε : 0 < ε) (y : ℝ) :
    testFunDeriv p ε y ≤ p * (max y ε / 2) ^ (p - 1) :=
  mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos
    (half_pos (hε.trans_le (le_max_right _ _))) (half_max_le_softMax hε y) (by linarith)) hp0

/-- `g y ≤ p` once `max y ε ≥ 2`. -/
theorem testFunDeriv_le_p (hp1 : p ≤ 1) (hp0 : 0 ≤ p) (hε : 0 < ε) {y : ℝ} (hy : 2 ≤ max y ε) :
    testFunDeriv p ε y ≤ p := by
  refine (testFunDeriv_le_max hp1 hp0 hε y).trans ?_
  have : (max y ε / 2) ^ (p - 1) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by linarith)
    (by linarith)
  nlinarith

theorem testFunDeriv2_ge_one (hp0 : 0 < p) (hp1 : p ≤ 1) (hε : 0 < ε) {y : ℝ}
    (hy : 1 ≤ max y ε) : -4 ≤ testFunDeriv2 p ε y := by
  have h := testFunDeriv2_ge hp0 hp1 hε y
  have h1 : max y ε ^ (p - 2) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hy (by linarith)
  have h2 : 0 ≤ max y ε ^ (p - 2) := Real.rpow_nonneg (by linarith) _
  have h3 : p * (1 - p) ≤ 1 := by nlinarith
  have h4 : 0 ≤ p * (1 - p) := mul_nonneg hp0.le (by linarith)
  nlinarith

theorem pi_gt_two : (2 : ℝ) < π := by linarith [Real.pi_gt_three]

/-- `cot (M/2) ≥ 1/M` for `0 < M ≤ π/2`. -/
theorem inv_le_cot_half {M : ℝ} (hM : 0 < M) (hM2 : M ≤ π / 2) : 1 / M ≤ Real.cot (M / 2) := by
  have hs : 0 < Real.sin (M / 2) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hsl : Real.sin (M / 2) ≤ M / 2 := Real.sin_le (by linarith)
  have hc : 1 / 2 ≤ Real.cos (M / 2) := by
    rw [← Real.cos_pi_div_three]
    exact Real.cos_le_cos_of_nonneg_of_le_pi (by linarith) (by linarith [Real.pi_pos])
      (by linarith)
  rw [Real.cot_eq_cos_div_sin, div_le_div_iff₀ hM hs]
  nlinarith

theorem cot_half_nonneg {M : ℝ} (hM : 0 < M) (hMπ : M ≤ π) : 0 ≤ Real.cot (M / 2) := by
  rw [Real.cot_eq_cos_div_sin]
  exact div_nonneg (Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], by linarith⟩)
    (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [Real.pi_pos])).le

/-! ### The level and the constant -/

/-- The level below which the Bessel part dominates. -/
def lvl (a m p : ℝ) : ℝ := min (π / 2) (min (a / (2 * |m| + 1)) (8 ^ (1 / (p - 1))))

theorem lvl_pos {a m p : ℝ} (ha : 0 < a) : 0 < lvl a m p :=
  lt_min (by positivity) (lt_min (by positivity) (by positivity))

theorem lvl_le_pi_div_two (a m p : ℝ) : lvl a m p ≤ π / 2 := min_le_left _ _

theorem rpow_ge_eight {a m : ℝ} (hp1 : p < 1) {M : ℝ} (hM : 0 < M) (hML : M ≤ lvl a m p) :
    8 ≤ M ^ (p - 1) := by
  have hL : M ≤ 8 ^ (1 / (p - 1)) := hML.trans ((min_le_right _ _).trans (min_le_right _ _))
  have := Real.rpow_le_rpow_of_nonpos hM hL (by linarith : p - 1 ≤ 0)
  rwa [← Real.rpow_mul (by norm_num), one_div_mul_cancel (by linarith : p - 1 ≠ 0),
    Real.rpow_one] at this

theorem two_abs_lt {a m : ℝ} (ha : 0 < a) {M : ℝ} (hM : 0 < M) (hML : M ≤ lvl a m p) :
    2 * |m| + 1 ≤ a / M := by
  have hL : M ≤ a / (2 * |m| + 1) := hML.trans ((min_le_right _ _).trans (min_le_left _ _))
  rw [le_div_iff₀ hM]
  rw [le_div_iff₀ (by positivity)] at hL
  linarith

/-- The constant of the generator bound. -/
def cgen (a m e p : ℝ) : ℝ :=
  |m| * ((lvl a m p / 2) ^ (p - 1) + 1) + 2 * e ^ 2 * (lvl a m p ^ (p - 2) + 1) + 2 * e ^ 2

def cut2 (η y : ℝ) : ℝ := cut η y + cut η (2 * π - y)

theorem cut2_nonneg (η y : ℝ) : 0 ≤ cut2 η y := add_nonneg (cut_nonneg _ _) (cut_nonneg _ _)

theorem continuous_cut2 (η : ℝ) : Continuous (cut2 η) :=
  (continuous_cut η).add ((continuous_cut η).comp (continuous_const.sub continuous_id))

/-! ### The generator inequality on the lower half -/

theorem clampE_of_le_pi {ε y : ℝ} (hε : ε ≤ π) (hy : y ≤ π) : clampE ε y = max y ε := by
  unfold clampE
  rw [min_eq_left (by linarith), max_comm]

theorem le_gen_low {a m e η : ℝ} (ha : 0 < a) (hp0 : 0 < p) (hp1 : p < 1)
    (hpa : 32 * e ^ 2 * (1 - p) ≤ a) (hε : 0 < ε) (hεη : ε ≤ η) (hη : 2 * η ≤ lvl a m p)
    {y : ℝ} (hy : y ≤ π) :
    p / 24 * (2 * η) ^ (p - 1) * (cut η y * |gDrift a m ε y|) - cgen a m e p
      ≤ phi1 p ε y * gDrift a m ε y + e ^ 2 / 2 * phi2 p ε y := by
  set L := lvl a m p with hLdef
  have hL := lvl_pos (m := m) (p := p) ha
  have hLπ := lvl_le_pi_div_two a m p
  have hpi := pi_gt_two
  have hη0 : 0 < η := hε.trans_le hεη
  set M := max y ε with hMdef
  have hM0 : 0 < M := hε.trans_le (le_max_right _ _)
  have hMπ : M ≤ π := max_le hy (by linarith)
  have hb : gDrift a m ε y = a * Real.cot (M / 2) - m := by
    rw [gDrift, clampE_of_le_pi (by linarith) hy]
  set k := Real.cot (M / 2) with hk
  have hk0 : 0 ≤ k := cot_half_nonneg hM0 hMπ
  set g := testFunDeriv p ε y
  set g' := testFunDeriv p ε (2 * π - y)
  have hmax2 : 2 ≤ max (2 * π - y) ε := le_max_of_le_left (by linarith)
  have hg'p : g' ≤ p := testFunDeriv_le_p hp1.le hp0.le hε hmax2
  have hg'0 : 0 < g' := testFunDeriv_pos hp0 hε _
  have hgg : g' ≤ g := testFunDeriv_anti hp1.le hp0.le hε (by linarith)
  have hgM := testFunDeriv_ge hp0 hp1.le hε y
  have hgle := testFunDeriv_le_max hp1.le hp0.le hε y
  have hH1 := testFunDeriv2_ge hp0 hp1.le hε y
  have hH2 := testFunDeriv2_ge_one hp0 hp1.le hε (y := 2 * π - y) (by linarith)
  have hpp : p * (1 - p) ≤ 1 := by nlinarith
  have hpp0 : 0 ≤ p * (1 - p) := mul_nonneg hp0.le (by linarith)
  have he2 : 0 ≤ e ^ 2 := sq_nonneg e
  have hMp2 : 0 ≤ M ^ (p - 2) := Real.rpow_nonneg hM0.le _
  have hMp1 : 0 < M ^ (p - 1) := Real.rpow_pos_of_pos hM0 _
  have hη2 : 0 < (2 * η) ^ (p - 1) := Real.rpow_pos_of_pos (by linarith) _
  have hc0 : 0 ≤ cgen a m e p := by
    unfold cgen
    have : 0 ≤ (L / 2) ^ (p - 1) := Real.rpow_nonneg (by linarith) _
    have : 0 ≤ L ^ (p - 2) := Real.rpow_nonneg hL.le _
    positivity
  rw [hb]
  unfold phi1 phi2
  rcases le_total M L with hML | hLM
  · -- the Bessel region
    have hk1 : 1 / M ≤ k := inv_le_cot_half hM0 (hML.trans hLπ)
    have hak : 2 * |m| + 1 ≤ a * k := by
      have := two_abs_lt (p := p) ha hM0 hML
      have h2 : a / M ≤ a * k := by
        rw [div_eq_mul_one_div]; exact mul_le_mul_of_nonneg_left hk1 ha.le
      linarith
    have h8 := rpow_ge_eight hp1 hM0 hML
    have hg4 : 4 * p ≤ g := by
      have := mul_le_mul_of_nonneg_left h8 (by positivity : (0 : ℝ) ≤ p / 2)
      linarith
    have hG : g / 2 ≤ g - g' := by linarith
    have hbm : a * k / 2 ≤ a * k - m := by linarith [le_abs_self m]
    have hbabs : |a * k - m| ≤ 3 / 2 * (a * k) := by
      rw [abs_le]; constructor <;> linarith [le_abs_self m, neg_abs_le m]
    have hGb : a * k * g / 4 ≤ (g - g') * (a * k - m) := by
      have hg0 : 0 ≤ g := by linarith
      have := mul_le_mul hG hbm (by positivity : 0 ≤ a * k / 2) (by linarith : 0 ≤ g - g')
      linarith
    -- the absorbing half
    have hMM : M ^ (p - 1) / M = M ^ (p - 2) := by
      rw [← Real.rpow_sub_one hM0.ne']; ring_nf
    have habs1 : a * p / 16 * M ^ (p - 2) ≤ a * k * g / 8 := by
      have : a * p / 16 * M ^ (p - 2) = a / 8 * (1 / M) * (p / 2 * M ^ (p - 1)) := by
        rw [← hMM]; ring
      rw [this]
      have h1 : 0 ≤ a / 8 * (1 / M) := by positivity
      calc a / 8 * (1 / M) * (p / 2 * M ^ (p - 1)) ≤ a / 8 * k * g := by
            apply mul_le_mul (mul_le_mul_of_nonneg_left hk1 (by positivity)) hgM (by positivity)
              (by positivity)
        _ = a * k * g / 8 := by ring
    have hsec : 2 * e ^ 2 * (p * (1 - p)) * M ^ (p - 2) ≤ a * p / 16 * M ^ (p - 2) := by
      apply mul_le_mul_of_nonneg_right _ hMp2
      have := mul_le_mul_of_nonneg_left hpa (by positivity : (0 : ℝ) ≤ p / 16)
      linarith
    -- the occupation half
    have hocc : p / 24 * (2 * η) ^ (p - 1) * (cut η y * |a * k - m|) ≤ a * k * g / 8 := by
      rcases le_total y (2 * η) with hy2 | hy2
      · have hM2 : M ≤ 2 * η := max_le hy2 (by linarith)
        have hpow : (2 * η) ^ (p - 1) ≤ M ^ (p - 1) :=
          Real.rpow_le_rpow_of_nonpos hM0 hM2 (by linarith)
        have hc1 := cut_le_one η y
        have hc0 := cut_nonneg η y
        have hcb : cut η y * |a * k - m| ≤ 3 / 2 * (a * k) :=
          calc cut η y * |a * k - m| ≤ 1 * |a * k - m| :=
                mul_le_mul_of_nonneg_right hc1 (abs_nonneg _)
            _ ≤ 3 / 2 * (a * k) := by rw [one_mul]; exact hbabs
        calc p / 24 * (2 * η) ^ (p - 1) * (cut η y * |a * k - m|)
            ≤ p / 24 * M ^ (p - 1) * (3 / 2 * (a * k)) := by
              apply mul_le_mul (mul_le_mul_of_nonneg_left hpow (by positivity)) hcb
                (mul_nonneg hc0 (abs_nonneg _)) (by positivity)
          _ = a * k * (p / 2 * M ^ (p - 1)) / 8 := by ring
          _ ≤ a * k * g / 8 := by
              have : 0 ≤ a * k := mul_nonneg ha.le hk0
              have := mul_le_mul_of_nonneg_left hgM this
              linarith
      · rw [cut_eq_zero hη0 hy2, zero_mul, mul_zero]
        have : 0 ≤ g := by linarith
        exact div_nonneg (mul_nonneg (mul_nonneg ha.le hk0) this) (by norm_num)
    have hH : -(2 * e ^ 2 * (p * (1 - p)) * M ^ (p - 2)) - 2 * e ^ 2
        ≤ e ^ 2 / 2 * (testFunDeriv2 p ε y + testFunDeriv2 p ε (2 * π - y)) := by
      have : -(4 * p * (1 - p) * M ^ (p - 2)) - 4 ≤
          testFunDeriv2 p ε y + testFunDeriv2 p ε (2 * π - y) := by linarith
      have := mul_le_mul_of_nonneg_left this (by positivity : (0 : ℝ) ≤ e ^ 2 / 2)
      linarith
    have hga : 0 ≤ a * k * g := by
      have : 0 ≤ g := by linarith
      exact mul_nonneg (mul_nonneg ha.le hk0) this
    have eg : g = testFunDeriv p ε y := rfl
    have eg' : g' = testFunDeriv p ε (2 * π - y) := rfl
    have hcg : 2 * e ^ 2 ≤ cgen a m e p := by
      unfold cgen
      have : 0 ≤ (L / 2) ^ (p - 1) := Real.rpow_nonneg (by linarith) _
      have : 0 ≤ L ^ (p - 2) := Real.rpow_nonneg hL.le _
      have : 0 ≤ |m| * ((L / 2) ^ (p - 1) + 1) := by positivity
      have : 0 ≤ 2 * e ^ 2 * (L ^ (p - 2) + 1) := by positivity
      linarith
    linarith
  · -- the interior region: here `cut η y = 0`
    have hyL : L ≤ y := by
      rcases le_total y ε with h | h
      · exfalso
        have : M = ε := max_eq_right h
        linarith
      · have : M = y := max_eq_left h
        linarith
    rw [cut_eq_zero hη0 (by linarith), zero_mul, mul_zero, zero_sub]
    have hGabs : |g - g'| ≤ (L / 2) ^ (p - 1) + 1 := by
      have h1 : g ≤ p * (L / 2) ^ (p - 1) := hgle.trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_nonpos (by linarith) (by linarith) (by linarith)) hp0.le)
      have h2 : 0 ≤ (L / 2) ^ (p - 1) := Real.rpow_nonneg (by linarith) _
      rw [abs_le]; constructor <;> nlinarith
    have hGk : 0 ≤ (g - g') * (a * k) := mul_nonneg (by linarith) (mul_nonneg ha.le hk0)
    have hGm : -(|m| * ((L / 2) ^ (p - 1) + 1)) ≤ -((g - g') * m) := by
      rw [neg_le_neg_iff]
      calc (g - g') * m ≤ |(g - g') * m| := le_abs_self _
        _ = |g - g'| * |m| := abs_mul _ _
        _ ≤ ((L / 2) ^ (p - 1) + 1) * |m| := mul_le_mul_of_nonneg_right hGabs (abs_nonneg _)
        _ = |m| * ((L / 2) ^ (p - 1) + 1) := mul_comm _ _
    have hML2 : M ^ (p - 2) ≤ L ^ (p - 2) :=
      Real.rpow_le_rpow_of_nonpos hL hLM (by linarith)
    have hH : -(2 * e ^ 2 * (L ^ (p - 2) + 1))
        ≤ e ^ 2 / 2 * (testFunDeriv2 p ε y + testFunDeriv2 p ε (2 * π - y)) := by
      have h5 : p * (1 - p) * M ^ (p - 2) ≤ 1 * L ^ (p - 2) := mul_le_mul hpp hML2 hMp2 zero_le_one
      have : -(4 * (L ^ (p - 2) + 1)) ≤
          testFunDeriv2 p ε y + testFunDeriv2 p ε (2 * π - y) := by linarith
      have := mul_le_mul_of_nonneg_left this (by positivity : (0 : ℝ) ≤ e ^ 2 / 2)
      linarith
    have : (g - g') * (a * k - m) = (g - g') * (a * k) - (g - g') * m := by ring
    have eg : g = testFunDeriv p ε y := rfl
    have eg' : g' = testFunDeriv p ε (2 * π - y) := rfl
    unfold cgen
    linarith

/-! ### Reflection and the full inequality -/

theorem clampE_reflect {ε : ℝ} (hε : ε ≤ π) (y : ℝ) :
    clampE ε (2 * π - y) = 2 * π - clampE ε y := by
  unfold clampE
  simp only [min_def, max_def]
  split_ifs <;> linarith

theorem gDrift_reflect {a m ε : ℝ} (hε : ε ≤ π) (y : ℝ) :
    gDrift a m ε (2 * π - y) = -gDrift a (-m) ε y := by
  rw [gDrift, gDrift, clampE_reflect hε, cot_half_two_pi_sub]
  ring

theorem le_gen {a m e η : ℝ} (ha : 0 < a) (hp0 : 0 < p) (hp1 : p < 1)
    (hpa : 32 * e ^ 2 * (1 - p) ≤ a) (hε : 0 < ε) (hεη : ε ≤ η) (hη : 2 * η ≤ lvl a m p)
    (y : ℝ) :
    p / 24 * (2 * η) ^ (p - 1) * (cut2 η y * |gDrift a m ε y|) - cgen a m e p
      ≤ phi1 p ε y * gDrift a m ε y + e ^ 2 / 2 * phi2 p ε y := by
  have hLπ := lvl_le_pi_div_two a m p
  have hη0 : 0 < η := hε.trans_le hεη
  rcases le_total y π with hy | hy
  · have h0 : cut η (2 * π - y) = 0 := cut_eq_zero hη0 (by linarith)
    rw [cut2, h0, add_zero]
    exact le_gen_low ha hp0 hp1 hpa hε hεη hη hy
  · have hlvl : lvl a (-m) p = lvl a m p := by simp [lvl, abs_neg]
    have hc : cgen a (-m) e p = cgen a m e p := by simp [cgen, lvl, abs_neg]
    have hr : gDrift a (-m) ε (2 * π - y) = -gDrift a m ε y := by
      rw [gDrift_reflect (by linarith), neg_neg]
    have h1 : phi1 p ε (2 * π - y) = -phi1 p ε y := by
      unfold phi1; rw [show 2 * π - (2 * π - y) = y by ring]; ring
    have h2 : phi2 p ε (2 * π - y) = phi2 p ε y := by
      unfold phi2; rw [show 2 * π - (2 * π - y) = y by ring]; ring
    have h := le_gen_low (m := -m) (e := e) ha hp0 hp1 hpa hε hεη (hlvl ▸ hη)
      (y := 2 * π - y) (by linarith)
    rw [hc, hr, h1, h2, abs_neg] at h
    have h0 : cut η y = 0 := cut_eq_zero hη0 (by linarith)
    rw [cut2, h0, zero_add]
    linarith

end IGBlueprint.Lib.GapTest
