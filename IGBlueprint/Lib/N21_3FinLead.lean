import IGBlueprint.Lib.N21_3FinVar

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric MeasureTheory ProbabilityTheory Function
open scoped NNReal Real

/-! # Node 21.3: the first two moments of the leading coefficient

`sg` is the leading coefficient `c cis U + u cis V` of the mean and
`lead S t = 2 eᵗ sg t + (A + i b) ∫_S^t 2 eᵛ cis U` its martingale part from the cut `S`. -/

namespace IGBlueprint.Lib.N21_3Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N21_3 QuantumZipper.CA.Koebe

/-- The coefficient `1/√q`. -/
def cco (p : Seed) : ℝ := 1 / Real.sqrt p.q

/-- The leading coefficient of the mean on good rays. -/
def sg (p : Seed) (t : ℝ) (e : PlaneRay) : ℂ :=
  (cco p : ℂ) * cis (rU t e) + (uco p : ℂ) * cis (rU t e + rX t e)

/-- The drift constant. -/
def Kco (p : Seed) : ℂ := (p.A : ℂ) + Complex.I * p.b

/-- The martingale part of `2 eᵗ sg t` from the cut `S`. -/
def lead (p : Seed) (S t : ℝ) (e : PlaneRay) : ℂ :=
  2 * (Real.exp t : ℂ) * sg p t e +
    Kco p * ∫ v in S..t, 2 * (Real.exp v : ℂ) * cis (rU v e)

theorem continuous_sg (p : Seed) (e : PlaneRay) : Continuous fun t => sg p t e := by
  have h1 := continuous_cis.comp (continuous_rU e)
  have h2 := continuous_cis.comp ((continuous_rU e).add (continuous_rX e))
  exact (continuous_const.mul h1).add (continuous_const.mul h2)

theorem continuous_kInt (e : PlaneRay) :
    Continuous fun v => 2 * (Real.exp v : ℂ) * cis (rU v e) :=
  (continuous_const.mul (Complex.continuous_ofReal.comp Real.continuous_exp)).mul
    (continuous_cis.comp (continuous_rU e))

theorem continuous_lead (p : Seed) (S : ℝ) (e : PlaneRay) : Continuous fun t => lead p S t e :=
  ((continuous_const.mul (Complex.continuous_ofReal.comp Real.continuous_exp)).mul
    (continuous_sg p e)).add (continuous_const.mul
      (intervalIntegral.continuous_primitive
        (fun _ _ => (continuous_kInt e).intervalIntegrable _ _) S))

theorem norm_sg_le (p : Seed) (t : ℝ) (e : PlaneRay) : ‖sg p t e‖ ≤ |cco p| + |uco p| := by
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_) <;>
    rw [norm_mul, norm_cis, mul_one, Complex.norm_real, Real.norm_eq_abs]

theorem norm_kInt_le (v : ℝ) (e : PlaneRay) :
    ‖2 * (Real.exp v : ℂ) * cis (rU v e)‖ = 2 * Real.exp v := by
  rw [norm_mul, norm_mul, norm_cis, mul_one, Complex.norm_two, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos (Real.exp_pos v)]

/-- The bound of `lead` on `[S, T]`. -/
def leadB (p : Seed) (S T : ℝ) : ℝ :=
  2 * Real.exp T * (|cco p| + |uco p|) + ‖Kco p‖ * (2 * Real.exp T * (T - S))

theorem norm_lead_le (p : Seed) {S t T : ℝ} (hSt : S ≤ t) (htT : t ≤ T) (e : PlaneRay) :
    ‖lead p S t e‖ ≤ leadB p S T := by
  have hE := Real.exp_le_exp.2 htT
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_mul, norm_mul, Complex.norm_two, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (Real.exp_pos t)]
    exact mul_le_mul (mul_le_mul_of_nonneg_left hE two_pos.le) (norm_sg_le p t e) (norm_nonneg _)
      (by positivity)
  · rw [norm_mul]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := 2 * Real.exp T)
      fun v hv => ?_).trans ?_
    · rw [uIoc_of_le hSt] at hv
      rw [norm_kInt_le]
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (hv.2.trans htT)) two_pos.le
    · rw [abs_of_nonneg (sub_nonneg.2 hSt)]
      exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)

theorem lead_sub (p : Seed) (S s t : ℝ) (e : PlaneRay) :
    lead p S t e - lead p S s e = 2 * (Real.exp t : ℂ) * sg p t e -
      2 * (Real.exp s : ℂ) * sg p s e + Kco p * ∫ v in s..t, 2 * (Real.exp v : ℂ) * cis (rU v e) := by
  have h := intervalIntegral.integral_interval_sub_left (a := S) (b := t) (c := s)
    (f := fun v => 2 * (Real.exp v : ℂ) * cis (rU v e)) (μ := volume)
    ((continuous_kInt e).intervalIntegrable _ _) ((continuous_kInt e).intervalIntegrable _ _)
  rw [← h]; unfold lead; ring

/-- The moving part of the linear modes. -/
theorem modeLin_sub {p : Seed} {x : PlanePair p} (he : x.1.admissible) (a : ℂ → ℝ) (α β S : ℝ)
    {s t : ℝ} (hst : s ≤ t) : modeLin p a α β t x - modeLin p a α β s x =
      (α * (lead p S t x.1).im + β * (lead p S t x.1).re) * ((∫ z, a z * ‖z‖ ^ 2) / 2) -
        (α * (lead p S s x.1).im + β * (lead p S s x.1).re) * ((∫ z, a z * ‖z‖ ^ 2) / 2) := by
  have hg := goodRay_of_admissible he
  have ht := first_eq (reciprocalDisk_inv he t) p
  have hs := first_eq (reciprocalDisk_inv he s) p
  have hk := kCoef_sub_eq_integral (he.2 t).1 hst le_rfl
  have hl := lead_sub p S s t x.1
  set jt := deriv (firstH x.1 p t) 0 * deriv (cInv x.1 t) 0 with hjt
  set js := deriv (firstH x.1 p s) 0 * deriv (cInv x.1 s) 0 with hjs
  have e1 : lead p S t x.1 - lead p S s x.1 = Complex.I * (jt - js) := by
    rw [hl, mul_sub, ht, hs, hk]
    simp only [sg, rU_eq hg, rX_eq hg, cco, uco, Kco, PlaneRay.V]
    ring
  have h1 := congrArg Complex.re e1
  have h2 := congrArg Complex.im e1
  simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.I_re,
    Complex.I_im, zero_mul, one_mul, zero_sub, zero_add] at h1 h2
  unfold modeLin modeRe modeIm
  rw [← hjt, ← hjs]
  linear_combination -(α * (∫ z, a z * ‖z‖ ^ 2) / 2) * h2 - (β * (∫ z, a z * ‖z‖ ^ 2) / 2) * h1

/-- The bracket density of `α Im lead + β Re lead`. -/
def leadD (α β v : ℝ) (e : PlaneRay) : ℝ :=
  (2 * Real.exp v * (α * Real.cos (rU v e) - β * Real.sin (rU v e))) ^ 2

theorem continuous_leadD (α β : ℝ) (e : PlaneRay) : Continuous fun v => leadD α β v e := by
  have := continuous_rU e
  unfold leadD; fun_prop

/-- `α Im lead + β Re lead`. -/
def leadL (p : Seed) (α β S t : ℝ) (e : PlaneRay) : ℝ :=
  α * (lead p S t e).im + β * (lead p S t e).re

theorem abs_leadL_le (p : Seed) (α β : ℝ) {S t T : ℝ} (hSt : S ≤ t) (htT : t ≤ T) (e : PlaneRay) :
    |leadL p α β S t e| ≤ (|α| + |β|) * leadB p S T := by
  have h := norm_lead_le p hSt htT e
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul, add_mul]
  exact add_le_add
    (mul_le_mul_of_nonneg_left ((Complex.abs_im_le_norm _).trans h) (abs_nonneg _))
    (mul_le_mul_of_nonneg_left ((Complex.abs_re_le_norm _).trans h) (abs_nonneg _))

theorem abs_leadD_le (α β : ℝ) {v T : ℝ} (hv : v ≤ T) (e : PlaneRay) :
    |leadD α β v e| ≤ (2 * Real.exp T * (|α| + |β|)) ^ 2 := by
  unfold leadD
  rw [abs_pow]
  refine pow_le_pow_left₀ (abs_nonneg _) ?_ 2
  rw [abs_mul, abs_mul, abs_two, abs_of_pos (Real.exp_pos v)]
  refine mul_le_mul (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 hv) two_pos.le) ?_
    (abs_nonneg _) (by positivity)
  refine (abs_sub _ _).trans ?_
  rw [abs_mul, abs_mul]
  exact add_le_add (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _))
    (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one _))

section Moments

variable {p : Seed} {J : Measure (PlanePair p)} (hJ : PlanePrescription p J)
include hJ

/-- Time integrals of adapted continuous functions of the driver phase are adapted. -/
theorem measurable_timeInt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {g : ℝ × ℂ × ℝ → E} (hg : Continuous g) (s t : ℝ) (hst : s ≤ t) :
    Measurable[recFilt J p.ρ t] fun x : PlanePair p =>
      ∫ v in s..t, g (v, cis (rU v x.1), rX v x.1) := by
  let m : MeasurableSpace (PlanePair p) := recFilt J p.ρ t
  have h1 : ∀ v, Measurable[recFilt J p.ρ t] fun x : PlanePair p =>
      g (min v t, cis (rU (min v t) x.1), rX (min v t) x.1) := fun v =>
    hg.measurable.comp (measurable_const.prodMk (measurable_read hJ (min_le_right v t)))
  have h2 : ∀ x : PlanePair p, Continuous fun v =>
      g (min v t, cis (rU (min v t) x.1), rX (min v t) x.1) := fun x => by
    have hm : Continuous fun v : ℝ => min v t := continuous_id.min continuous_const
    exact hg.comp (hm.prodMk ((continuous_cis.comp ((continuous_rU x.1).comp hm)).prodMk
      ((continuous_rX x.1).comp hm)))
  have h3 : StronglyMeasurable (uncurry fun (v : ℝ) (x : PlanePair p) =>
      g (min v t, cis (rU (min v t) x.1), rX (min v t) x.1)) :=
    stronglyMeasurable_uncurry_of_continuous_of_stronglyMeasurable h2
      fun v => (h1 v).stronglyMeasurable
  have h4 := (h3.integral_prod_left' (μ := volume.restrict (Ioc s t))).measurable
  have e : (fun x : PlanePair p => ∫ v in s..t, g (v, cis (rU v x.1), rX v x.1)) =
      fun x => ∫ v, uncurry (fun (v : ℝ) (x : PlanePair p) =>
        g (min v t, cis (rU (min v t) x.1), rX (min v t) x.1)) (v, x)
          ∂(volume.restrict (Ioc s t)) := by
    funext x
    rw [intervalIntegral.integral_of_le hst]
    refine setIntegral_congr_fun measurableSet_Ioc fun v hv => ?_
    simp only [uncurry, min_eq_left hv.2]
  rw [e]; exact h4

theorem measurable_sg {t T : ℝ} (htT : t ≤ T) :
    Measurable[recFilt J p.ρ T] fun x : PlanePair p => sg p t x.1 := by
  have h := measurable_read hJ htT
  have hc : Continuous fun y : ℂ × ℝ => (cco p : ℂ) * y.1 + (uco p : ℂ) * (y.1 * cis y.2) := by
    have := continuous_cis
    fun_prop
  have h2 := hc.measurable.comp h
  refine (congrArg (fun f => Measurable[recFilt J p.ρ T] f) (funext fun x => ?_)).mp h2
  simp only [comp, sg, cis_mul_cis]

theorem measurable_lead {S t T : ℝ} (hSt : S ≤ t) (htT : t ≤ T) :
    Measurable[recFilt J p.ρ T] fun x : PlanePair p => lead p S t x.1 := by
  have hc : Continuous fun y : ℝ × ℂ × ℝ => 2 * (Real.exp y.1 : ℂ) * y.2.1 := by fun_prop
  have h1 := (measurable_timeInt hJ hc S t hSt).mono ((recFilt J p.ρ).mono htT) le_rfl
  exact (measurable_const.mul (measurable_sg hJ htT)).add (measurable_const.mul h1)

theorem measurable_leadL (α β : ℝ) {S t T : ℝ} (hSt : S ≤ t) (htT : t ≤ T) :
    Measurable[recFilt J p.ρ T] fun x : PlanePair p => leadL p α β S t x.1 := by
  have h := measurable_lead hJ hSt htT
  exact (measurable_const.mul (Complex.measurable_im.comp h)).add
    (measurable_const.mul (Complex.measurable_re.comp h))

theorem measurable_leadD_int (α β : ℝ) {s t : ℝ} (hst : s ≤ t) :
    Measurable[recFilt J p.ρ t] fun x : PlanePair p => ∫ v in s..t, leadD α β v x.1 := by
  have hc : Continuous fun y : ℝ × ℂ × ℝ =>
      (2 * Real.exp y.1 * (α * y.2.1.re - β * y.2.1.im)) ^ 2 := by fun_prop
  have h1 := measurable_timeInt hJ hc s t hst
  have hr : ∀ w : ℝ, (cis w).re = Real.cos w ∧ (cis w).im = Real.sin w := fun w => by
    unfold cis; exact ⟨Complex.exp_ofReal_mul_I_re w, Complex.exp_ofReal_mul_I_im w⟩
  simpa only [hr, leadD] using h1

/-- **The first two moments of `lead` between two cuts.** -/
theorem lead_moments (α β : ℝ) {S s t : ℝ} (hSs : S ≤ s) (hst : s ≤ t) {A : Set (PlanePair p)}
    (hA : MeasurableSet[recFilt J p.ρ s] A) :
    ∫ x in A, (leadL p α β S t x.1 - leadL p α β S s x.1) ∂J = 0 ∧
      ∫ x in A, (leadL p α β S t x.1 ^ 2 - leadL p α β S s x.1 ^ 2 -
        ∫ v in s..t, leadD α β v x.1) ∂J = 0 := by
  obtain ⟨ψ, δ, hψ0, hψ1, hδ0, hδ, hsupp, hrad⟩ := exists_annulus_test t
  have hψc : Continuous ψ := ψ.contDiff.continuous
  set c : ℝ := ∫ z, ψ z * ‖z‖ ^ 2 with hcdef
  have hc : 0 < c := by
    obtain ⟨z0, hz0⟩ : ∃ z0, ψ z0 ≠ 0 := by
      by_contra h
      push Not at h
      simp [h] at hψ1
    have hz0' : z0 ≠ 0 := ψ.tsupport_subset (subset_tsupport _ hz0)
    exact (hψc.mul (continuous_norm.pow 2)).integral_pos_of_hasCompactSupport_nonneg_nonzero
      (ψ.hasCompactSupport.mul_right) (fun z => mul_nonneg (hψ0 z) (by positivity)) (x := z0)
      (mul_ne_zero hz0 (pow_ne_zero 2 (norm_ne_zero_iff.2 hz0')))
  let bR : LQGMetric.TestOn puncPlane := ⟨fun z => ψ z * z.re,
    ψ.contDiff.mul Complex.reCLM.contDiff, ψ.hasCompactSupport.mul_right,
    tsupport_mul_subset_left.trans ψ.tsupport_subset⟩
  let bI : LQGMetric.TestOn puncPlane := ⟨fun z => ψ z * z.im,
    ψ.contDiff.mul Complex.imCLM.contDiff, ψ.hasCompactSupport.mul_right,
    tsupport_mul_subset_left.trans ψ.tsupport_subset⟩
  have hSt := hSs.trans hst
  have hle := (recFilt J p.ρ).le
  set C := max ((|α| + |β|) * leadB p S t * (c / 2))
    ((2 * Real.exp t * (|α| + |β|)) ^ 2 * |t - s| * (c / 2) ^ 2) with hC
  have hc2 : 0 ≤ c / 2 := by positivity
  have hi : ∀ x : PlanePair p, |∫ v in s..t, leadD α β v x.1| ≤
      (2 * Real.exp t * (|α| + |β|)) ^ 2 * |t - s| := fun x => by
    rw [← Real.norm_eq_abs]
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun v hv => ?_
    rw [uIoc_of_le hst] at hv
    exact abs_leadD_le α β hv.2 x.1
  have key := moments_of_char hJ (φ := planeTest (linTest bR bI α β))
    (mass_linTest hrad (fun z => rfl) (fun z => rfl) α β) (m := modeLin p ψ α β)
    (V := fun u x => planeVar x.1 u (linTest bR bI α β)) hst
    (fun ξ u hu => condExp_char_lin hJ hδ0 hδ hψc hsupp hrad (fun z => rfl) (fun z => rfl)
      α β ξ hu)
    (Ps := fun x => leadL p α β S s x.1 * (c / 2)) (Pt := fun x => leadL p α β S t x.1 * (c / 2))
    (D := fun x => (∫ v in s..t, leadD α β v x.1) * (c / 2) ^ 2) (B := C)
    ((measurable_leadL hJ α β hSs le_rfl).mul_const _)
    (((measurable_leadL hJ α β hSt le_rfl).mono (hle _) le_rfl).mul_const _)
    (((measurable_leadD_int hJ α β hst).mono (hle _) le_rfl).mul_const _)
    (fun x => by
      rw [abs_mul, abs_of_nonneg hc2]
      exact (mul_le_mul_of_nonneg_right (abs_leadL_le p α β hSs hst x.1) hc2).trans
        (le_max_left _ _))
    (fun x => by
      rw [abs_mul, abs_of_nonneg hc2]
      exact (mul_le_mul_of_nonneg_right (abs_leadL_le p α β hSt le_rfl x.1) hc2).trans
        (le_max_left _ _))
    (fun x => by
      rw [abs_mul, abs_of_nonneg (sq_nonneg (c / 2))]
      exact (mul_le_mul_of_nonneg_right (hi x) (sq_nonneg _)).trans (le_max_right _ _))
    (by filter_upwards [hJ.2.2.1] with x he using modeLin_sub he ψ α β S hst)
    (by
      filter_upwards [hJ.2.2.1] with x he
      have h := planeVar_sub_lin he hst le_rfl hδ0 hδ hψc hsupp hrad (bRe := bR) (bIm := bI)
        (fun z => rfl) (fun z => rfl) α β
      show planeVar x.1 s _ - planeVar x.1 t _ = _
      rw [h, ← intervalIntegral.integral_mul_const]
      refine intervalIntegral.integral_congr fun v _ => ?_
      simp only [leadD, rU_eq (goodRay_of_admissible he), ← hcdef]
      ring) hA
  have hc0 : c / 2 ≠ 0 := by positivity
  constructor
  · have h := key.1
    simp_rw [← sub_mul] at h
    rw [integral_mul_const] at h
    exact (mul_eq_zero.1 h).resolve_right hc0
  · have h := key.2
    simp_rw [mul_pow, ← sub_mul] at h
    rw [integral_mul_const] at h
    exact (mul_eq_zero.1 h).resolve_right (pow_ne_zero 2 hc0)

end Moments

end IGBlueprint.Lib.N21_3Fin
