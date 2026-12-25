import IGBlueprint.Lib.N22_1StationaryGapKernel
import MoT.S07FA

/-! # S07F, file C: the generator identity for tests which do not vanish near the endpoints, and the mean of
an eigenvector along the gap started from a point -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory InteractingSLE IGBlueprint IGBlueprint.Lib
open scoped NNReal Real ENNReal

namespace MoT.S07F

open LbHit LbMean

/-- `IGBlueprint.Lib.N20_0.integral_gap_generator` when the generator is known only inside the interval
(the library asks for it at the endpoints too, where `cot` is zero by convention). The gap is inside for almost
every time, so the values at the endpoints only have to be bounded. -/
theorem integral_gap_generator' {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {𝓗 : Filtration ℝ≥0 mΩ} {κ m e x : ℝ} {X B : ℝ≥0 → Ω → ℝ} {E : Set Ω}
    (hH : LbHyp 𝓗 P κ m e x X B E) (hEa : ∀ᵐ ω ∂P, ω ∈ E)
    {f f1 f2 g : ℝ → ℝ} (hf : ContDiff ℝ 3 f) (hf1 : ∀ y, HasDerivAt f (f1 y) y)
    (hf2 : ∀ y, HasDerivAt f1 (f2 y) y) (hg : Continuous g)
    (heq : ∀ y ∈ Ioo 0 (2 * π), e ^ 2 / 2 * f2 y + (κ * Real.cot (y / 2) - m) * f1 y = g y)
    {C : ℝ} (hbd : ∀ y ∈ Icc 0 (2 * π), |e ^ 2 / 2 * f2 y + (κ * Real.cot (y / 2) - m) * f1 y| ≤ C)
    (T : ℝ≥0) : (∫ ω, (f (X T ω) - ∫ u in (0 : ℝ)..(T : ℝ), g (X u.toNNReal ω)) ∂P) = f x := by
  let b := 2 * π + 1
  obtain ⟨Cf, hCf⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc (0 : ℝ) (2 * π)) hf.continuous.continuousOn
  obtain ⟨Cg', hCg'⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc (0 : ℝ) (2 * π)) hg.continuousOn
  let Cg := max Cg' C
  have hCg : ∀ y ∈ Icc (0 : ℝ) (2 * π), ‖g y‖ ≤ Cg := fun y hy => (hCg' y hy).trans (le_max_left _ _)
  have hCg0 : 0 ≤ Cg := (norm_nonneg (g 0)).trans (hCg 0 ⟨le_rfl, by linarith [Real.pi_pos]⟩)
  have hL : LyD (e ^ 2) κ m f f1 f2 univ 0 (2 * π) (-Cg) (2 * Cf) := by
    refine ⟨isOpen_univ, subset_univ _, hf.contDiffOn, fun y _ => hf1 y, fun y _ => hf2 y, ?_, ?_⟩
    · intro y hy
      rw [neg_neg]
      exact (le_abs_self _).trans ((hbd y hy).trans (le_max_right _ _))
    · intro y hy z hz
      linarith [le_abs_self (f y), neg_abs_le (f z), show |f y| ≤ Cf from hCf y hy,
        show |f z| ≤ Cf from hCf z hz]
  have hside : ∀ y ∈ Icc (0 : ℝ) (2 * π), (1 : ℝ) * (y - b) ≤ 0 → y ∈ Icc 0 (2 * π) := fun y hy _ => hy
  have hxs : (1 : ℝ) * (x - b) ≤ 0 := by dsimp [b]; linarith [hH.hx.2]
  let M (n : ℕ) := MH κ m e x X B E f 1 b n T T
  have hM (n : ℕ) : Martingale (MH κ m e x X B E f 1 b n T) 𝓗 P :=
    hH.martingale_MH hL hside hxs (Nat.cast_nonneg _) T
  have hmean (n : ℕ) : ∫ ω, M n ω ∂P = f x := by
    have hi := (hM n).setIntegral_eq (zero_le : (0 : ℝ≥0) ≤ T) MeasurableSet.univ
    simp only [setIntegral_univ] at hi
    have he : (MH κ m e x X B E f 1 b n T 0) = fun _ => f x := funext fun ω => hH.MH_zero f 1 b n T ω
    rw [he, integral_const, probReal_univ, one_smul] at hi
    exact hi.symm
  have hrep (n : ℕ) (ω : Ω) (hw : ω ∈ E) : M n ω =
      f (X (sigL X B E 1 b n T ω) ω) - ∫ u in (0 : ℝ)..(sigL X B E 1 b n T ω : ℝ≥0), g (X u.toNNReal ω) := by
    let σ := sigL X B E 1 b n T ω
    have hσle : σ ≤ T := hH.sigL_le _ _ _ _ _
    have hm : min T (sigL X B E 1 b n T ω) = sigL X B E 1 b n T ω := min_eq_right hσle
    simp only [M, MH, hm, ΛL, hw, ite_true, Φ, sub_add_cancel]
    congr 1
    apply intervalIntegral.integral_congr_ae
    have hin : ∀ᵐ u ∂volume.restrict (Icc (0 : ℝ) (σ : ℝ)), X u.toNNReal ω ∈ Ioo 0 (2 * π) := (hH.hnc ω hw σ).1
    filter_upwards [(ae_restrict_iff' measurableSet_Icc).1 hin] with u hu hu'
    have hu2 : u ∈ Icc (0 : ℝ) (σ : ℝ) := by
      have hu3 : u ∈ uIoc (0 : ℝ) (σ : ℝ) := hu'
      rw [uIoc_of_le (NNReal.coe_nonneg σ)] at hu3
      exact Ioc_subset_Icc_self hu3
    simp only [lamL, hw, ite_true]
    rw [itoGen_Φ isOpen_univ hf.contDiffOn (fun y _ => hf1 y) (fun y _ => hf2 y) (by trivial), sub_add_cancel]
    rw [← heq (X u.toNNReal ω) (hu hu2)]
    ring
  have hbound (n : ℕ) : ∀ᵐ ω ∂P, ‖M n ω‖ ≤ Cf + Cg * (T : ℝ) := by
    filter_upwards [hEa] with ω hw
    rw [hrep n ω hw]
    let σ := sigL X B E 1 b n T ω
    have hσT : (σ : ℝ) ≤ T := NNReal.coe_le_coe.2 (hH.sigL_le _ _ _ _ _)
    have hi : ‖∫ u in (0 : ℝ)..(σ : ℝ), g (X u.toNNReal ω)‖ ≤ Cg * (σ : ℝ) := by
      have h := intervalIntegral.norm_integral_le_of_norm_le_const
        (a := (0 : ℝ)) (b := (σ : ℝ)) (C := Cg) (f := fun u => g (X u.toNNReal ω))
        (fun u _ => hCg _ (hH.hXI ω _))
      simpa [abs_of_nonneg σ.2] using h
    exact (norm_sub_le _ _).trans (add_le_add (hCf _ (hH.hXI ω _))
      (hi.trans (mul_le_mul_of_nonneg_left hσT hCg0)))
  have hlim : ∀ᵐ ω ∂P, Tendsto (fun n => M n ω) atTop
      (𝓝 (f (X T ω) - ∫ u in (0 : ℝ)..(T : ℝ), g (X u.toNNReal ω))) := by
    filter_upwards [hEa] with ω hw
    obtain ⟨R, hR⟩ := (isCompact_Icc (a := (0 : ℝ≥0)) (b := T)).exists_bound_of_continuousOn (hH.hBc ω).continuousOn
    obtain ⟨N, hN⟩ := exists_nat_gt (max R (Ic X T ω))
    refine tendsto_const_nhds.congr' (eventually_atTop.2 ⟨N, fun n hn => ?_⟩)
    have hσ : sigL X B E 1 b n T ω = T := by
      simp only [sigL, hw, ite_true]
      rw [hittingBtwn, ite_eq_right]
      rintro ⟨j, hj, hh⟩
      have hjB := hR j hj
      have hjX := (hH.hXI ω j).2
      have hjI : Ic X j ω ≤ Ic X T ω :=
        intervalIntegral.integral_mono_interval le_rfl j.2 (NNReal.coe_le_coe.2 hj.2)
          (ae_of_all _ fun _ => abs_nonneg _) (hH.intervalIntegrable_cot hw T T.2).abs
      rw [Real.norm_eq_abs] at hjB
      simp only [phiL, hw, ite_true, mem_Ici, le_max_iff, one_mul] at hh
      have hn' : (N : ℝ) ≤ n := Nat.cast_le.2 hn
      dsimp [b] at hh
      rcases hh with h | h | h <;> linarith [le_max_left R (Ic X T ω), le_max_right R (Ic X T ω)]
    change _ = M n ω
    rw [hrep n ω hw, hσ]
  have hdom := tendsto_integral_of_dominated_convergence (μ := P) (fun _ => Cf + Cg * (T : ℝ))
    (fun n => ((hM n).integrable T).aestronglyMeasurable) (integrable_const _) hbound hlim
  change Tendsto (fun n => ∫ ω, M n ω ∂P) atTop _ at hdom
  rw [show (fun n => ∫ ω, M n ω ∂P) = fun _ => f x from funext hmean] at hdom
  exact tendsto_nhds_unique hdom tendsto_const_nhds

/-- The test function of a polynomial: the polynomial at `-cos (y/2) = cos ((2π - y)/2)`. -/
def tst (p : Polynomial ℝ) (y : ℝ) : ℝ := p.eval (-Real.cos (y / 2))

theorem tst_eq (p : Polynomial ℝ) (y : ℝ) : tst p y = p.eval (Real.cos ((2 * π - y) / 2)) := by
  rw [tst, show (2 * π - y) / 2 = π - y / 2 by ring, Real.cos_pi_sub]

theorem continuous_tst (p : Polynomial ℝ) : Continuous (tst p) := by unfold tst; fun_prop

theorem hasDerivAt_tst (p : Polynomial ℝ) (y : ℝ) :
    HasDerivAt (tst p) (p.derivative.eval (-Real.cos (y / 2)) * (Real.sin (y / 2) / 2)) y := by
  have h1 : HasDerivAt (fun y : ℝ => -Real.cos (y / 2)) (Real.sin (y / 2) / 2) y :=
    ((((hasDerivAt_id y).div_const 2).cos).neg).congr_deriv (by simp only [id]; ring)
  exact (p.hasDerivAt _).comp y h1

/-- The generator of the gap on the test functions. -/
theorem gen_tst {k w : ℝ} (p : Polynomial ℝ) {y : ℝ} (hy : Real.sin (y / 2) ≠ 0) :
    k / 2 * (p.derivative.derivative.eval (-Real.cos (y / 2)) * (Real.sin (y / 2) / 2) * (Real.sin (y / 2) / 2) +
      p.derivative.eval (-Real.cos (y / 2)) * (Real.cos (y / 2) / 4)) +
      (w / 2 * Real.cot (y / 2)) * (p.derivative.eval (-Real.cos (y / 2)) * (Real.sin (y / 2) / 2)) = tst (gen k w p) y := by
  have h := Real.sin_sq_add_cos_sq (y / 2)
  have h1 : Real.cot (y / 2) * Real.sin (y / 2) = Real.cos (y / 2) := by
    rw [Real.cot_eq_cos_div_sin]; field_simp
  simp only [tst, gen_apply, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_pow,
    Polynomial.eval_one]
  linear_combination (w / 4 * p.derivative.eval (-Real.cos (y / 2))) * h1 +
    (k / 8 * p.derivative.derivative.eval (-Real.cos (y / 2))) * h

/-- A solution of the integrated linear equation. -/
theorem exp_of_integral {H : ℝ → ℝ} (hH : Continuous H) {a l : ℝ}
    (h : ∀ t : ℝ, 0 ≤ t → H t = a + l * ∫ u in (0 : ℝ)..t, H u) {T : ℝ} (hT : 0 ≤ T) : H T = Real.exp (l * T) * a := by
  let u (t : ℝ) := Real.exp (-(l * t)) * (a + l * ∫ u in (0 : ℝ)..t, H u)
  have hd (t : ℝ) : HasDerivAt u (Real.exp (-(l * t)) * (l * (H t - (a + l * ∫ u in (0 : ℝ)..t, H u)))) t := by
    have h1 : HasDerivAt (fun t => ∫ u in (0 : ℝ)..t, H u) (H t) t := intervalIntegral.integral_hasDerivAt_right
      (hH.intervalIntegrable _ _) (hH.stronglyMeasurableAtFilter _ _) hH.continuousAt
    have h2 : HasDerivAt (fun t : ℝ => Real.exp (-(l * t))) (Real.exp (-(l * t)) * -l) t :=
      (((hasDerivAt_id t).const_mul l).neg.exp).congr_deriv (by simp)
    exact (h2.mul ((h1.const_mul l).const_add a)).congr_deriv (by ring)
  have hc : u T = u 0 := constant_of_has_deriv_right_zero (a := 0) (b := T)
    (fun t _ => (hd t).continuousAt.continuousWithinAt)
    (fun t ht => ((hd t).congr_deriv (by rw [← h t ht.1]; ring)).hasDerivWithinAt) T ⟨hT, le_rfl⟩
  have h0 : u 0 = a := by simp [u]
  have hc' : Real.exp (-(l * T)) * (a + l * ∫ u in (0 : ℝ)..T, H u) = a := hc.trans h0
  calc H T = Real.exp (l * T) * (Real.exp (-(l * T)) * (a + l * ∫ u in (0 : ℝ)..T, H u)) := by
        rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul, h T hT]
    _ = _ := by rw [hc']

open OneRad OneLaw RadTransfer LbFin QuantumZipper.RS

/-- **The mean of an eigenvector along the gap started at a point** decays exponentially. -/
theorem integral_tst_gapPath {k w : ℝ} (hk : 0 < k) (hw : 0 < w) {W : Measure CPath} [IsProbabilityMeasure W]
    (hW : IsBrownianReal canonBM0 W) {p : Polynomial ℝ} {l : ℝ} (hp : gen k w p = -l • p) {x : ℝ} (hx : x ∈ Icc 0 (2 * π)) (t : ℝ≥0) :
    ∫ f, tst p (gapPath k (w - 2) 0 x canonBM0 f t) ∂W = Real.exp (-l * t) * tst p x := by
  have hρ : -2 < w - 2 := by linarith
  have hH := lbHyp (q := k) (μ := 0) hW measurable_canonBM0 continuous_canonBM0 canonBM0_zero hρ hx
  have hae : ∀ᵐ f ∂W, f ∈ Gd k (w - 2) 0 x canonBM0 W := by
    rw [ae_iff]; exact measure_compl_Gd (q := k) (μ := 0) hW measurable_canonBM0 continuous_canonBM0 hρ hx
  set Y := Xg k (w - 2) 0 x canonBM0 W with hY
  have hcs : (-Real.sqrt k) ^ 2 = k := by rw [neg_sq, Real.sq_sqrt hk.le]
  let f2 (y : ℝ) := p.derivative.derivative.eval (-Real.cos (y / 2)) * (Real.sin (y / 2) / 2) * (Real.sin (y / 2) / 2) +
      p.derivative.eval (-Real.cos (y / 2)) * (Real.cos (y / 2) / 4)
  have hd2 (y : ℝ) : HasDerivAt (fun y => p.derivative.eval (-Real.cos (y / 2)) * (Real.sin (y / 2) / 2)) (f2 y) y :=
    ((hasDerivAt_tst p.derivative y).mul (((((hasDerivAt_id y).div_const 2).sin).div_const 2))).congr_deriv
      (by simp only [f2, id, tst]; ring)
  have hsin (y : ℝ) (hy : y ∈ Ioo 0 (2 * π)) : Real.sin (y / 2) ≠ 0 :=
    (Real.sin_pos_of_pos_of_lt_pi (by linarith [hy.1]) (by linarith [hy.2])).ne'
  have hgc : Continuous (fun y => -l * tst p y) := continuous_const.mul (continuous_tst p)
  have hgen (y : ℝ) (hy : Real.sin (y / 2) ≠ 0) : (-Real.sqrt k) ^ 2 / 2 * f2 y + ((w - 2 + 2) / 2 * Real.cot (y / 2) - k * 0) *
      (p.derivative.eval (-Real.cos (y / 2)) * (Real.sin (y / 2) / 2)) = -l * tst p y := by
    have h := gen_tst (k := k) (w := w) p hy
    rw [hp] at h
    rw [hcs, show (w - 2 + 2) / 2 * Real.cot (y / 2) - k * 0 = w / 2 * Real.cot (y / 2) by ring]
    refine h.trans ?_
    simp [tst]
  have hf2c : Continuous f2 := by fun_prop
  obtain ⟨C1, hC1⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc (0 : ℝ) (2 * π)) hgc.continuousOn
  obtain ⟨C2, hC2⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc (0 : ℝ) (2 * π))
    ((continuous_const.mul hf2c : Continuous fun y => (-Real.sqrt k) ^ 2 / 2 * f2 y).continuousOn)
  have hIt (T : ℝ≥0) := integral_gap_generator' hH hae (f := tst p) (g := fun y => -l * tst p y) (C := max C1 C2)
    (by unfold tst; exact (show ContDiff ℝ 3 (fun z => p.eval z) by simpa using p.contDiff_aeval (𝕜 := ℝ) 3).comp (Real.contDiff_cos.comp (contDiff_id.div_const 2)).neg)
    (hasDerivAt_tst p) hd2 hgc (fun y hy => hgen y (hsin y hy)) (fun y hy => by
      by_cases h : Real.sin (y / 2) = 0
      · have e : (Polynomial.derivative p).eval (-Real.cos (y / 2)) * (Real.sin (y / 2) / 2) = 0 := by rw [h]; ring
        rw [e]
        simp only [mul_zero, add_zero]
        rw [← Real.norm_eq_abs]
        exact (hC2 y hy).trans (le_max_right _ _)
      · rw [hgen y h]
        exact (hC1 y hy).trans (le_max_left _ _)) T
  obtain ⟨Cf, hCf⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc (0 : ℝ) (2 * π)) (continuous_tst p).continuousOn
  have hYm (t : ℝ≥0) : Measurable (Y t) := (hH.hXm t).mono
    ((usualAugmentation (Bessel.natFilt measurable_canonBM0) W).le t) le_rfl
  let Z (u : ℝ) (f : CPath) := tst p (Y u.toNNReal f)
  have hZc (f : CPath) : Continuous (Z · f) := (continuous_tst p).comp ((hH.hXc f).comp continuous_real_toNNReal)
  have hZm (u : ℝ) : Measurable (Z u) := (continuous_tst p).measurable.comp (hYm _)
  have hZb (u : ℝ) (f : CPath) : ‖Z u f‖ ≤ Cf := hCf _ (hH.hXI f _)
  have hZu : Measurable (Function.uncurry Z) := measurable_uncurry_of_continuous_of_measurable hZc hZm
  let H (u : ℝ) := ∫ f, Z u f ∂W
  have hHc : Continuous H := continuous_of_dominated (bound := fun _ => Cf) (fun u => (hZm u).aestronglyMeasurable)
    (fun u => ae_of_all _ (hZb u)) (integrable_const _) (ae_of_all _ hZc)
  have hHe (T : ℝ) (hT : 0 ≤ T) : H T = tst p x + -l * ∫ u in (0 : ℝ)..T, H u := by
    have h := hIt T.toNNReal
    rw [Real.coe_toNNReal T hT] at h
    let J := volume.restrict (Ioc (0 : ℝ) T)
    have hZI : Integrable (Function.uncurry Z) (J.prod W) :=
      Integrable.of_bound hZu.aestronglyMeasurable Cf (ae_of_all _ fun z => hZb _ _)
    have hZI' : Integrable (fun f => ∫ u, Z u f ∂J) W := hZI.integral_prod_right
    simp_rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_of_le hT] at h ⊢
    rw [integral_sub (Integrable.of_bound (hZm T).aestronglyMeasurable Cf (ae_of_all _ (hZb T))) (hZI'.const_mul _),
      integral_const_mul, ← integral_integral_swap hZI] at h
    exact sub_eq_iff_eq_add.1 h
  have h := exp_of_integral hHc hHe (NNReal.coe_nonneg t)
  have e : (t : ℝ).toNNReal = t := Real.toNNReal_coe
  simp only [H, Z, e] at h
  rw [← h]
  refine integral_congr_ae ?_
  filter_upwards [hae] with f hf
  rw [hY, Xg_of_mem hf]

end MoT.S07F
