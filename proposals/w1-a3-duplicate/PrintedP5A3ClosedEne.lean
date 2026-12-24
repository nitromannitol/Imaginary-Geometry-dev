import IGBlueprint.Lib.N30_4FinEne
import IGBlueprint.Lib.N26_1Capacity
import IGBlueprint.Lib.N30_2BoundaryGaussian
import IGBlueprint.Lib.N30_2EnergyLocalRep
import Mathlib.MeasureTheory.Covering.DensityTheorem

/-!
# Energy orthogonal to the energy near a set, up to the boundary of the window

`U` is any Greenian window and `S` is the energy of the tests supported in `U ∩ O`, `O` open. Elements of `Sᗮ` are
harmonic near `O`, but `O` may meet the boundary of `U`, and there they only vanish in the energy sense. We show:

* for `b` in `Sᗮ` the square of `b` is subharmonic on `O`, also across the boundary of `U`;
* so `b` is bounded on compact subsets of `O` by its energy;
* so for a cutoff `c` supported in `O` the multiplier `c` followed by the projection onto `Sᗮ` is Hilbert-Schmidt.

No estimate for Green functions is used.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric TopologicalSpace
open scoped Real RealInnerProductSpace ENNReal

namespace IGBlueprint.PrintedP5.Ene

open IGBlueprint QuantumZipper QuantumZipper.K3 LQGMetric LQGMetric.MarkovZB LQGMetric.MarkovHarm
open IGBlueprint.Lib IGBlueprint.Lib.N30_2MultiplierRiesz IGBlueprint.Lib.N30_2CompletedMultiplier
open IGBlueprint.Lib.N30_4FinEne IGBlueprint.Lib.N30_2LocalEnergySpace IGBlueprint.Lib.N30_2PlanarSquare
open IGBlueprint.Lib.N30_2EnergyLocalRep IGBlueprint.Lib.N30_2BoundaryGaussian

/-! ## Calculus -/

def lap (f : ℂ → ℝ) (z : ℂ) : ℝ := d2 f 1 z + d2 f Complex.I z

def gam (f g : ℂ → ℝ) (z : ℂ) : ℝ :=
  fderiv ℝ f z 1 * fderiv ℝ g z 1 + fderiv ℝ f z Complex.I * fderiv ℝ g z Complex.I

theorem sm_dir {f : ℂ → ℝ} (hf : Sm f) (v : ℂ) : Sm fun w => fderiv ℝ f w v :=
  (hf.fderiv_right (by simp)).clm_apply contDiff_const

theorem diff_sm {f : ℂ → ℝ} (hf : Sm f) : Differentiable ℝ f := hf.differentiable (by simp)

theorem cont_d2 {f : ℂ → ℝ} (hf : Sm f) (v : ℂ) : Continuous (d2 f v) := (sm_dir (sm_dir hf v) v).continuous

theorem cont_lap {f : ℂ → ℝ} (hf : Sm f) : Continuous (lap f) := (cont_d2 hf _).add (cont_d2 hf _)

theorem cont_gam {f g : ℂ → ℝ} (hf : Sm f) (hg : Sm g) : Continuous (gam f g) :=
  ((sm_dir hf _).continuous.mul (sm_dir hg _).continuous).add
    ((sm_dir hf _).continuous.mul (sm_dir hg _).continuous)

theorem cpt_dir {f : ℂ → ℝ} (hf : HasCompactSupport f) (v : ℂ) : HasCompactSupport fun w => fderiv ℝ f w v :=
  (hf.fderiv (𝕜 := ℝ)).comp_left (g := fun L : ℂ →L[ℝ] ℝ => L v) (by simp)

theorem cpt_d2 {f : ℂ → ℝ} (hf : HasCompactSupport f) (v : ℂ) : HasCompactSupport (d2 f v) :=
  cpt_dir (cpt_dir hf v) v

theorem cpt_lap {f : ℂ → ℝ} (hf : HasCompactSupport f) : HasCompactSupport (lap f) :=
  (cpt_d2 hf _).add (cpt_d2 hf _)

theorem tsupport_dir (f : ℂ → ℝ) (v : ℂ) : (tsupport fun w => fderiv ℝ f w v) ⊆ tsupport f :=
  closure_minimal (fun _ hz => support_fderiv_subset ℝ fun h => hz (by simp [h])) (isClosed_tsupport f)

theorem d2_eq_zero {f : ℂ → ℝ} {v z : ℂ} (hz : z ∉ tsupport f) : d2 f v z = 0 := by
  have h : z ∉ tsupport fun w => fderiv ℝ f w v := fun h => hz (tsupport_dir f v h)
  show fderiv ℝ (fun w => fderiv ℝ f w v) z v = 0
  rw [fderiv_of_notMem_tsupport ℝ h]
  rfl

theorem lap_eq_zero {f : ℂ → ℝ} {z : ℂ} (hz : z ∉ tsupport f) : lap f z = 0 := by
  simp [lap, d2_eq_zero hz]

theorem d2_mul {f g : ℂ → ℝ} (hf : Sm f) (hg : Sm g) (v z : ℂ) :
    d2 (fun w => f w * g w) v z = f z * d2 g v z + g z * d2 f v z + 2 * (fderiv ℝ f z v * fderiv ℝ g z v) := by
  have h1 : (fun w => fderiv ℝ (fun w => f w * g w) w v)
      = fun w => f w * fderiv ℝ g w v + g w * fderiv ℝ f w v := by
    funext w
    rw [fderiv_fun_mul (diff_sm hf w) (diff_sm hg w)]
    rfl
  have hf' := diff_sm (sm_dir hf v) z
  have hg' := diff_sm (sm_dir hg v) z
  show fderiv ℝ (fun w => fderiv ℝ (fun w => f w * g w) w v) z v = _
  have a1 : DifferentiableAt ℝ (fun w => f w * fderiv ℝ g w v) z := (diff_sm hf z).mul hg'
  have a2 : DifferentiableAt ℝ (fun w => g w * fderiv ℝ f w v) z := (diff_sm hg z).mul hf'
  rw [h1, fderiv_fun_add a1 a2,
    fderiv_fun_mul (diff_sm hf z) hg', fderiv_fun_mul (diff_sm hg z) hf']
  simp only [add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul]
  unfold d2
  ring

theorem lap_mul {f g : ℂ → ℝ} (hf : Sm f) (hg : Sm g) (z : ℂ) :
    lap (fun w => f w * g w) z = f z * lap g z + g z * lap f z + 2 * gam f g z := by
  unfold lap gam
  rw [d2_mul hf hg, d2_mul hf hg]
  ring

theorem int_cc {f g : ℂ → ℝ} (hf : Continuous f) (hg : Continuous g) (h : HasCompactSupport f) :
    Integrable fun z => f z * g z :=
  (hf.mul hg).integrable_of_hasCompactSupport h.mul_right

theorem ibp_d2 {a b : ℂ → ℝ} (ha : Sm a) (hb : Sm b) (hc : HasCompactSupport b) (v : ℂ) :
    ∫ z, a z * d2 b v z = ∫ z, b z * d2 a v z := by
  have ha' := sm_dir ha v
  have hb' := sm_dir hb v
  have hc' := cpt_dir hc v
  have h1 := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := volume) (f := a)
    (g := fun w => fderiv ℝ b w v) (v := v)
    (((int_cc hb'.continuous ha'.continuous hc')).congr (ae_of_all _ fun z => mul_comm _ _))
    (((int_cc (sm_dir hb' v).continuous ha.continuous (cpt_dir hc' v))).congr (ae_of_all _ fun z => mul_comm _ _))
    (((int_cc hb'.continuous ha.continuous hc')).congr (ae_of_all _ fun z => mul_comm _ _))
    (fun z _ => diff_sm ha z) (fun z _ => diff_sm hb' z)
  have h2 := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := volume) (f := b)
    (g := fun w => fderiv ℝ a w v) (v := v)
    ((int_cc hb'.continuous ha'.continuous hc'))
    ((int_cc hb.continuous (sm_dir ha' v).continuous hc))
    ((int_cc hb.continuous ha'.continuous hc))
    (fun z _ => diff_sm hb z) (fun z _ => diff_sm ha' z)
  have e : ∫ z, fderiv ℝ a z v * fderiv ℝ b z v = ∫ z, fderiv ℝ b z v * fderiv ℝ a z v :=
    integral_congr_ae (ae_of_all _ fun z => mul_comm _ _)
  exact h1.trans ((congrArg Neg.neg e).trans h2.symm)

theorem ibp_lap {a b : ℂ → ℝ} (ha : Sm a) (hb : Sm b) (hc : HasCompactSupport b) :
    ∫ z, a z * lap b z = ∫ z, b z * lap a z := by
  have i1 (v : ℂ) : Integrable fun z => a z * d2 b v z :=
    (int_cc (cont_d2 hb v) ha.continuous (cpt_d2 hc v)).congr (ae_of_all _ fun z => mul_comm _ _)
  have i2 (v : ℂ) : Integrable fun z => b z * d2 a v z := int_cc hb.continuous (cont_d2 ha v) hc
  have e1 : (fun z => a z * lap b z) = fun z => a z * d2 b 1 z + a z * d2 b Complex.I z :=
    funext fun z => mul_add _ _ _
  have e2 : (fun z => b z * lap a z) = fun z => b z * d2 a 1 z + b z * d2 a Complex.I z :=
    funext fun z => mul_add _ _ _
  rw [e1, e2, integral_add (i1 _) (i1 _), integral_add (i2 _) (i2 _), ibp_d2 ha hb hc, ibp_d2 ha hb hc]

/-- `∫ w f Δf = ∫ f² Δw / 2 - ∫ w |∇f|²`. -/
theorem weighted_energy {w f : ℂ → ℝ} (hw : Sm w) (hf : Sm f) (hc : HasCompactSupport f) :
    ∫ z, w z * (f z * lap f z) = (∫ z, f z * f z * lap w z) / 2 - ∫ z, w z * gam f f z := by
  have h := ibp_lap (a := w) (b := fun z => f z * f z) hw (hf.mul hf) hc.mul_right
  have i1 : Integrable fun z => w z * (f z * lap f z) :=
    (int_cc (hf.continuous.mul (cont_lap hf)) hw.continuous hc.mul_right).congr (ae_of_all _ fun z => mul_comm _ _)
  have i2 : Integrable fun z => w z * gam f f z :=
    (int_cc (cont_gam hf hf) hw.continuous (by
      refine HasCompactSupport.add ?_ ?_ <;> exact (cpt_dir hc _).mul_right)).congr
      (ae_of_all _ fun z => mul_comm _ _)
  have e : (fun z => w z * lap (fun y => f y * f y) z)
      = fun z => 2 * (w z * (f z * lap f z)) + 2 * (w z * gam f f z) := by
    funext z
    rw [lap_mul hf hf]
    ring
  rw [e, integral_add (i1.const_mul 2) (i2.const_mul 2), integral_const_mul, integral_const_mul] at h
  linarith

/-- The change of `∫ f Δf` under a multiplier. -/
theorem cut_energy {c f : ℂ → ℝ} (hc : Sm c) (hf : Sm f) (hs : HasCompactSupport f) :
    ∫ z, c z * f z * lap (fun y => c y * f y) z
      = (∫ z, c z * c z * f z * lap f z) - ∫ z, f z * f z * gam c c z := by
  have hcc : Sm fun z => c z * c z := hc.mul hc
  have hff : Sm fun z => f z * f z := hf.mul hf
  have hsff : HasCompactSupport fun z => f z * f z := hs.mul_right
  have h1 := ibp_lap (a := fun z => c z * c z) (b := fun z => f z * f z) hcc hff hsff
  have h0 : ∫ z, lap (fun y => (c y * c y) * (f y * f y)) z = 0 := by
    have h := ibp_lap (a := fun _ => (1 : ℝ)) (b := fun y => (c y * c y) * (f y * f y)) contDiff_const
      (hcc.mul hff) hsff.mul_left
    have z0 : lap (fun _ : ℂ => (1 : ℝ)) = fun _ => 0 := by
      funext z
      simp [lap, d2]
    rw [z0] at h
    simpa using h
  have cg : Continuous fun z => c z * (f z * gam c f z) :=
    hc.continuous.mul (hf.continuous.mul (cont_gam hc hf))
  have ig : Integrable fun z => c z * (f z * gam c f z) :=
    cg.integrable_of_hasCompactSupport (hs.mul_right.mul_left)
  have i1 : Integrable fun z => c z * c z * lap (fun y => f y * f y) z :=
    (int_cc (cont_lap hff) hcc.continuous (cpt_lap hsff)).congr (ae_of_all _ fun z => mul_comm _ _)
  have i2 : Integrable fun z => f z * f z * lap (fun y => c y * c y) z := int_cc hff.continuous (cont_lap hcc) hsff
  have e0 : (fun z => lap (fun y => (c y * c y) * (f y * f y)) z)
      = fun z => c z * c z * lap (fun y => f y * f y) z + f z * f z * lap (fun y => c y * c y) z
        + 8 * (c z * (f z * gam c f z)) := by
    funext z
    have g : gam (fun y => c y * c y) (fun y => f y * f y) z = 4 * (c z * (f z * gam c f z)) := by
      unfold gam
      rw [fderiv_fun_mul (diff_sm hc z) (diff_sm hc z), fderiv_fun_mul (diff_sm hf z) (diff_sm hf z)]
      simp only [add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul]
      ring
    rw [lap_mul hcc hff, g]
    ring
  have i12 : Integrable fun z => c z * c z * lap (fun y => f y * f y) z + f z * f z * lap (fun y => c y * c y) z :=
    i1.add i2
  rw [e0, integral_add i12 (ig.const_mul 8), integral_add i1 i2, integral_const_mul] at h0
  have i3 : Integrable fun z => c z * c z * f z * lap f z :=
    ((hcc.continuous.mul hf.continuous).mul (cont_lap hf)).integrable_of_hasCompactSupport
      (hs.mul_left.mul_right)
  have i4 : Integrable fun z => f z * f z * (c z * lap c z) :=
    int_cc hff.continuous (hc.continuous.mul (cont_lap hc)) hsff
  have i5 : Integrable fun z => f z * f z * gam c c z := int_cc hff.continuous (cont_gam hc hc) hsff
  have e1 : (fun z => c z * f z * lap (fun y => c y * f y) z)
      = fun z => c z * c z * f z * lap f z + f z * f z * (c z * lap c z) + 2 * (c z * (f z * gam c f z)) := by
    funext z
    rw [lap_mul hc hf]
    ring
  have e2 : (fun z => f z * f z * lap (fun y => c y * c y) z)
      = fun z => 2 * (f z * f z * (c z * lap c z)) + 2 * (f z * f z * gam c c z) := by
    funext z
    rw [lap_mul hc hc]
    ring
  have i34 : Integrable fun z => c z * c z * f z * lap f z + f z * f z * (c z * lap c z) := i3.add i4
  rw [e1, integral_add i34 (ig.const_mul 2), integral_add i3 i4, integral_const_mul]
  have h2 : ∫ z, f z * f z * lap (fun y => c y * c y) z
      = 2 * (∫ z, f z * f z * (c z * lap c z)) + 2 * ∫ z, f z * f z * gam c c z := by
    rw [e2, integral_add (i4.const_mul 2) (i5.const_mul 2), integral_const_mul, integral_const_mul]
  linarith

/-! ## The inner product of the Dirichlet space -/

variable {U : Window}

abbrev H (U : Window) := gradClosure (U : Set ℂ) (zeroSpace U)

theorem sm_zs (f : zsSub (U : Set ℂ)) : Sm f.1 := f.2.1

theorem cpt_zs (f : zsSub (U : Set ℂ)) : HasCompactSupport f.1 := f.2.2.1

theorem inner_grad (hne : (U : Set ℂ).Nonempty) (hU : ZBAdmissible U) (f g : zsSub (U : Set ℂ)) :
    ⟪gradLin U f, gradLin U g⟫ = -(2 * π)⁻¹ * ∫ z, g.1 z * lap f.1 z := by
  rw [← tv_lap hU f, tv_inner hne hU, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  show g.1 z * cmTestOn f z = -(2 * π)⁻¹ * (g.1 z * lap f.1 z)
  rw [N26_1.cmTestOn_eq_negLap, negLap, lap]
  ring

theorem inner_mul (hne : (U : Set ℂ).Nonempty) (hU : ZBAdmissible U) {w : ℂ → ℝ} (hw : Sm w)
    (hwg : HasCompactSupport (fderiv ℝ w)) (hw1 : ∀ z, |w z| ≤ 1) (f : zsSub (U : Set ℂ)) :
    ⟪mulGrad U w hw (gradLin U f), gradLin U f⟫
      = (2 * π)⁻¹ * ((∫ z, w z * gam f.1 f.1 z) - (∫ z, f.1 z * f.1 z * lap w z) / 2) := by
  rw [actual_mulGrad_test hne hU hw hwg zero_le_one hw1, real_inner_comm, inner_grad hne hU]
  have e : ∫ z, (testMul U w hw f).1 z * lap f.1 z = ∫ z, w z * (f.1 z * lap f.1 z) :=
    integral_congr_ae (ae_of_all _ fun z => mul_assoc _ _ _)
  rw [e, weighted_energy hw (sm_zs f) (cpt_zs f)]
  ring

/-! ## Squares of the restriction to a mesh square -/

theorem tendsto_weighted_sq {α : Type*} [MeasurableSpace α] {μ : Measure α} {u : ℕ → Lp ℝ 2 μ}
    {v : Lp ℝ 2 μ} (hu : Tendsto u atTop (𝓝 v)) {h : α → ℝ} (hh : AEStronglyMeasurable h μ) {M : ℝ}
    (hM0 : 0 ≤ M) (hM : ∀ x, |h x| ≤ M) :
    Tendsto (fun n => ∫ x, h x * (u n x) ^ 2 ∂μ) atTop (𝓝 (∫ x, h x * (v x) ^ 2 ∂μ)) := by
  have isq (w : Lp ℝ 2 μ) : Integrable (fun x => h x * (w x) ^ 2) μ :=
    ((Lp.memLp w).integrable_sq).bdd_mul hh (ae_of_all _ fun x => hM x)
  have habs (a b : Lp ℝ 2 μ) : ∫ x, |a x| * |b x| ∂μ ≤ ‖a‖ * ‖b‖ := by
    have i : ⟪|a|, |b|⟫ = ∫ x, |a x| * |b x| ∂μ := by
      rw [L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_abs a, Lp.coeFn_abs b] with x h1 h2
      rw [h1, h2, RCLike.inner_apply, conj_trivial, mul_comm]
    rw [← i, ← norm_abs_eq_norm a, ← norm_abs_eq_norm b]
    exact real_inner_le_norm _ _
  have key (n : ℕ) : ‖(∫ x, h x * (u n x) ^ 2 ∂μ) - ∫ x, h x * (v x) ^ 2 ∂μ‖
      ≤ M * (‖u n - v‖ * ‖u n + v‖) := by
    have iab : Integrable (fun x => |(u n - v : Lp ℝ 2 μ) x| * |(u n + v : Lp ℝ 2 μ) x|) μ :=
      (Lp.memLp (u n - v)).abs.integrable_mul (Lp.memLp (u n + v)).abs
    rw [← integral_sub (isq _) (isq _)]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (habs _ _) hM0)
    rw [← integral_const_mul]
    refine norm_integral_le_of_norm_le (iab.const_mul M) ?_
    filter_upwards [Lp.coeFn_sub (u n) v, Lp.coeFn_add (u n) v] with x h1 h2
    rw [h1, h2, Pi.sub_apply, Pi.add_apply, ← mul_sub, Real.norm_eq_abs, abs_mul, sq_sub_sq, abs_mul,
      mul_comm |u n x + v x|]
    exact mul_le_mul_of_nonneg_right (hM x) (by positivity)
  refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun _ => norm_nonneg _) key ?_)
  have h1 : Tendsto (fun n => ‖u n - v‖) atTop (𝓝 0) := tendsto_iff_norm_sub_tendsto_zero.1 hu
  have h2 : Tendsto (fun n => ‖u n + v‖) atTop (𝓝 ‖v + v‖) := (hu.add_const v).norm
  simpa using (h1.mul h2).const_mul M

/-! ## A radial test with a given Laplacian -/

def bmp : ContDiffBump (5 / 8 : ℝ) := ⟨1 / 8, 3 / 8, by norm_num, by norm_num⟩

theorem bmp_zero {t : ℝ} (ht : t ≤ 1 / 4 ∨ 1 ≤ t) : bmp t = 0 := by
  refine bmp.zero_of_le_dist ?_
  show (3 / 8 : ℝ) ≤ dist t (5 / 8)
  rw [Real.dist_eq]
  rcases ht with h | h
  · rw [abs_of_nonpos (by linarith)]; linarith
  · rw [abs_of_nonneg (by linarith)]; linarith

def Phi (u : ℝ) : ℝ := ∫ t in (0 : ℝ)..u, bmp t

theorem hasDeriv_Phi (u : ℝ) : HasDerivAt Phi (bmp u) u :=
  (bmp.continuous.integral_hasStrictDerivAt 0 u).hasDerivAt

theorem sm_Phi : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) Phi := by
  refine contDiff_infty_iff_deriv.2 ⟨fun u => (hasDeriv_Phi u).differentiableAt, ?_⟩
  rw [show deriv Phi = fun u => bmp u from funext fun u => (hasDeriv_Phi u).deriv]
  exact bmp.contDiff

theorem Phi_mono : Monotone Phi :=
  monotone_of_hasDerivAt_nonneg hasDeriv_Phi fun _ => bmp.nonneg

theorem Phi_zero {u : ℝ} (hu : u ≤ 1 / 4) : Phi u = 0 := by
  unfold Phi
  refine intervalIntegral.integral_zero_ae (ae_of_all _ fun t ht => bmp_zero (Or.inl ?_))
  rcases le_total 0 u with h | h
  · rw [uIoc_of_le h] at ht; exact ht.2.trans hu
  · rw [uIoc_of_ge h] at ht; linarith [ht.2]

theorem Phi_one {u : ℝ} (hu : 1 ≤ u) : Phi u = Phi 1 := by
  have h : ∫ t in (1 : ℝ)..u, bmp t = 0 := by
    refine intervalIntegral.integral_zero_ae (ae_of_all _ fun t ht => bmp_zero (Or.inr ?_))
    rw [uIoc_of_le hu] at ht; exact ht.1.le
  have e := intervalIntegral.integral_add_adjacent_intervals (bmp.continuous.intervalIntegrable (μ := volume) 0 1)
    (bmp.continuous.intervalIntegrable 1 u)
  unfold Phi
  rw [← e, h, add_zero]

/-- There is a nonnegative radial test whose Laplacian is the difference of two annular kernels. -/
theorem exists_radial {ε R : ℝ} (hε : 0 < ε) (hεR : ε ≤ R) :
    ∃ ψ : ℂ → ℝ, Sm ψ ∧ (∀ z, 0 ≤ ψ z) ∧ tsupport ψ ⊆ closedBall 0 R ∧
      ∀ z, lap ψ z = bmp (Complex.normSq z / R ^ 2) / R ^ 2 - bmp (Complex.normSq z / ε ^ 2) / ε ^ 2 := by
  have hR : 0 < R := hε.trans_le hεR
  set h : ℝ → ℝ := fun t => (Phi (t / R ^ 2) - Phi (t / ε ^ 2)) / (4 * t) with hh
  have hzero : ∀ t < ε ^ 2 / 4, h t = 0 := by
    intro t ht
    have h1 : t / ε ^ 2 ≤ 1 / 4 := by
      rw [div_le_iff₀ (by positivity)]; linarith
    have h2 : t / R ^ 2 ≤ 1 / 4 := by
      rcases le_total 0 t with h0 | h0
      · exact (div_le_div_of_nonneg_left h0 (by positivity) (by gcongr)).trans h1
      · exact (div_nonpos_of_nonpos_of_nonneg h0 (by positivity)).trans (by norm_num)
    simp only [hh, Phi_zero h1, Phi_zero h2, sub_self, zero_div]
  have hfar : ∀ t, R ^ 2 ≤ t → h t = 0 := by
    intro t ht
    have h1 : 1 ≤ t / R ^ 2 := by
      rw [le_div_iff₀ (by positivity)]; linarith
    have h2 : 1 ≤ t / ε ^ 2 := by
      rw [le_div_iff₀ (by positivity), one_mul]; exact (by gcongr : ε ^ 2 ≤ R ^ 2).trans ht
    simp only [hh, Phi_one h1, Phi_one h2, sub_self, zero_div]
  have hsm : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) h := by
    refine contDiff_iff_contDiffAt.2 fun t => ?_
    by_cases ht : t < ε ^ 2 / 4
    · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [Iio_mem_nhds ht] with s hs using hzero s hs
    · have t0 : 4 * t ≠ 0 := by
        have : 0 < ε ^ 2 := by positivity
        exact (by linarith : (0 : ℝ) < 4 * t).ne'
      exact ((sm_Phi.comp (contDiff_id.div_const _)).sub (sm_Phi.comp (contDiff_id.div_const _))).contDiffAt.div
        (contDiff_const.mul contDiff_id).contDiffAt t0
  set G : ℝ → ℝ := fun t => ∫ s in (R ^ 2)..t, h s with hG
  have hGd (t : ℝ) : HasDerivAt G (h t) t := (hsm.continuous.integral_hasStrictDerivAt _ t).hasDerivAt
  have hGs : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) G := by
    refine contDiff_infty_iff_deriv.2 ⟨fun u => (hGd u).differentiableAt, ?_⟩
    rw [show deriv G = h from funext fun u => (hGd u).deriv]
    exact hsm
  have hGfar : ∀ t, R ^ 2 ≤ t → G t = 0 := by
    intro t ht
    refine intervalIntegral.integral_zero_ae (ae_of_all _ fun s hs => hfar s ?_)
    rw [uIoc_of_le ht] at hs; exact hs.1.le
  have hn : Sm fun z : ℂ => Complex.normSq z := by
    have e : (fun z : ℂ => Complex.normSq z) = fun z => Complex.reCLM z * Complex.reCLM z
        + Complex.imCLM z * Complex.imCLM z := funext fun z => Complex.normSq_apply z
    rw [e]
    exact (Complex.reCLM.contDiff.mul Complex.reCLM.contDiff).add (Complex.imCLM.contDiff.mul Complex.imCLM.contDiff)
  refine ⟨fun z => G (Complex.normSq z), hGs.comp hn, ?_, ?_, ?_⟩
  · intro z
    have h0 := Complex.normSq_nonneg z
    show 0 ≤ G (Complex.normSq z)
    rcases le_total (R ^ 2) (Complex.normSq z) with h1 | h1
    · rw [hGfar _ h1]
    · simp only [hG]
      rw [intervalIntegral.integral_symm, ← intervalIntegral.integral_neg]
      refine intervalIntegral.integral_nonneg h1 fun s hs => ?_
      have s0 : 0 ≤ s := h0.trans hs.1
      have : h s ≤ 0 := by
        refine div_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 (Phi_mono ?_)) (by positivity)
        exact div_le_div_of_nonneg_left s0 (by positivity) (by gcongr)
      linarith
  · refine closure_minimal (fun z hz => ?_) isClosed_closedBall
    by_contra hzR
    rw [mem_closedBall, dist_zero_right, not_le] at hzR
    refine hz (hGfar _ ?_)
    rw [Complex.normSq_eq_norm_sq]
    gcongr
  · intro z
    have hre (w : ℂ) : HasFDerivAt (fun y : ℂ => Complex.normSq y)
        ((2 * w.re) • Complex.reCLM + (2 * w.im) • Complex.imCLM) w := by
      have e : (fun y : ℂ => Complex.normSq y) = fun y => Complex.reCLM y * Complex.reCLM y
          + Complex.imCLM y * Complex.imCLM y := funext fun y => Complex.normSq_apply y
      rw [e]
      refine ((Complex.reCLM.hasFDerivAt.mul Complex.reCLM.hasFDerivAt).add
        (Complex.imCLM.hasFDerivAt.mul Complex.imCLM.hasFDerivAt)).congr_fderiv ?_
      ext <;> simp <;> ring
    have d1 (v : ℂ) : (fun w => fderiv ℝ (fun y => G (Complex.normSq y)) w v)
        = fun w => h (Complex.normSq w) * (2 * w.re * v.re + 2 * w.im * v.im) := by
      funext w
      have e : HasFDerivAt (fun y => G (Complex.normSq y))
          (h (Complex.normSq w) • ((2 * w.re) • Complex.reCLM + (2 * w.im) • Complex.imCLM)) w :=
        (hGd _).comp_hasFDerivAt w (hre w)
      rw [e.fderiv]
      simp
      ring
    have d22 (v : ℂ) : d2 (fun y => G (Complex.normSq y)) v z
        = h (Complex.normSq z) * (2 * v.re * v.re + 2 * v.im * v.im)
          + deriv h (Complex.normSq z) * (2 * z.re * v.re + 2 * z.im * v.im) ^ 2 := by
      have a : HasFDerivAt (fun w => h (Complex.normSq w))
          (deriv h (Complex.normSq z) • ((2 * z.re) • Complex.reCLM + (2 * z.im) • Complex.imCLM)) z :=
        ((hsm.differentiable (by simp)) _).hasDerivAt.comp_hasFDerivAt z (hre z)
      have b : HasFDerivAt (fun w : ℂ => 2 * w.re * v.re + 2 * w.im * v.im)
          ((2 * v.re) • Complex.reCLM + (2 * v.im) • Complex.imCLM) z := by
        have e : (fun w : ℂ => 2 * w.re * v.re + 2 * w.im * v.im)
            = fun w => ((2 * v.re) • Complex.reCLM + (2 * v.im) • Complex.imCLM) w := by
          funext w; simp; ring
        rw [e]
        exact ContinuousLinearMap.hasFDerivAt _
      show fderiv ℝ (fun w => fderiv ℝ (fun y => G (Complex.normSq y)) w v) z v = _
      have ab : HasFDerivAt (fun w => h (Complex.normSq w) * (2 * w.re * v.re + 2 * w.im * v.im)) _ z := a.mul b
      rw [d1 v, ab.fderiv]
      simp
      ring
    have eprod : ∀ t, t * h t = (Phi (t / R ^ 2) - Phi (t / ε ^ 2)) / 4 := by
      intro t
      rcases eq_or_ne t 0 with rfl | ht
      · simp
      · simp only [hh]; field_simp
    have dprod : ∀ t, h t + t * deriv h t = (bmp (t / R ^ 2) / R ^ 2 - bmp (t / ε ^ 2) / ε ^ 2) / 4 := by
      intro t
      have l : HasDerivAt (fun s => s * h s) (1 * h t + t * deriv h t) t :=
        (hasDerivAt_id t).mul ((hsm.differentiable (by simp)) t).hasDerivAt
      have r : HasDerivAt (fun s => (Phi (s / R ^ 2) - Phi (s / ε ^ 2)) / 4)
          ((bmp (t / R ^ 2) * (1 / R ^ 2) - bmp (t / ε ^ 2) * (1 / ε ^ 2)) / 4) t :=
        (((hasDeriv_Phi _).comp t ((hasDerivAt_id t).div_const _)).sub
          ((hasDeriv_Phi _).comp t ((hasDerivAt_id t).div_const _))).div_const 4
      rw [funext eprod] at l
      have := l.unique r
      rw [one_mul] at this
      rw [this]
      ring
    unfold lap
    rw [d22, d22]
    simp only [Complex.one_re, Complex.one_im, Complex.I_re, Complex.I_im]
    have q : Complex.normSq z = z.re * z.re + z.im * z.im := Complex.normSq_apply z
    have := dprod (Complex.normSq z)
    linear_combination 4 * this - 4 * deriv h (Complex.normSq z) * q

/-! ## Orthogonal elements -/

instance (B : Set ℂ) : CompleteSpace (supportedEnergy U B) :=
  (Submodule.isClosed_topologicalClosure _).completeSpace_coe

/-- For `b` orthogonal to the energy near `O`, the square of `b` is subharmonic on `O`, across `∂U` too. -/
theorem sub_of_orth (hne : (U : Set ℂ).Nonempty) (hU : ZBAdmissible U) {O : Opens ℂ} {a c l : ℝ} (hl : 0 < l)
    (φ : TestOn U) (hφK : tsupport (φ : ℂ → ℝ) ⊆ meshSquare a c l) (hφ1 : ∫ z, φ z = 1) {b : H U}
    (hb : b ∈ (supportedEnergy U O)ᗮ) {ψ : ℂ → ℝ} (hψ : Sm ψ) (hψc : HasCompactSupport ψ) (hψ0 : ∀ z, 0 ≤ ψ z)
    (hψO : tsupport ψ ⊆ O) (hψQ : tsupport ψ ⊆ meshSquare a c l) :
    0 ≤ ∫ z in meshSquare a c l, lap ψ z * (localSquareL2 U a c l b z) ^ 2 := by
  obtain ⟨P, hP⟩ := hψ.continuous.bounded_above_of_compact_support hψc
  set ψ1 : ℂ → ℝ := fun z => (P + 1)⁻¹ * ψ z with hψ1
  have hP0 : 0 ≤ P := (norm_nonneg _).trans (hP 0)
  have s1 : Sm ψ1 := contDiff_const.mul hψ
  have c1 : HasCompactSupport ψ1 := hψc.mul_left
  have g1 : HasCompactSupport (fderiv ℝ ψ1) := c1.fderiv (𝕜 := ℝ)
  have b1 : ∀ z, |ψ1 z| ≤ 1 := fun z => by
    have h := hP z
    rw [Real.norm_eq_abs] at h
    rw [hψ1]
    show |(P + 1)⁻¹ * ψ z| ≤ 1
    rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (P + 1)⁻¹), inv_mul_le_iff₀ (by positivity)]
    linarith
  have t1 : tsupport ψ1 ⊆ tsupport ψ := tsupport_mul_subset_right
  have hmem : mulGrad U ψ1 s1 b ∈ supportedEnergy U O :=
    cutoff_range_supported (B := O) hne hU s1 (t1.trans hψO) g1 zero_le_one b1 b
  have h0 : ⟪mulGrad U ψ1 s1 b, b⟫ = 0 := Submodule.inner_right_of_mem_orthogonal hmem hb
  obtain ⟨f, hf⟩ : ∃ f : ℕ → zsSub (U : Set ℂ), Tendsto (fun n => gradLin U (f n)) atTop (𝓝 b) := by
    have h : b ∈ closure (range (gradLin U)) := by
      rw [(denseRange_gradLin U).closure_range]; trivial
    obtain ⟨x, hx, hxt⟩ := mem_closure_iff_seq_limit.1 h
    choose f hf using hx
    exact ⟨f, by simpa only [hf] using hxt⟩
  have h1 : Tendsto (fun n => ⟪mulGrad U ψ1 s1 (gradLin U (f n)), gradLin U (f n)⟫) atTop (𝓝 0) := by
    rw [← h0]
    exact (((mulGrad U ψ1 s1).continuous.tendsto b).comp hf).inner hf
  have h2 := ((localSquareL2 U a c l).continuous.tendsto b).comp hf
  obtain ⟨M, hM⟩ := (cont_lap s1).bounded_above_of_compact_support (cpt_lap c1)
  have h3 := tendsto_weighted_sq h2 (cont_lap s1).aestronglyMeasurable.restrict ((norm_nonneg _).trans (hM 0)) (fun x => hM x)
  have h4 : ∀ n, -(4 * π) * ⟪mulGrad U ψ1 s1 (gradLin U (f n)), gradLin U (f n)⟫
      ≤ ∫ x in meshSquare a c l, lap ψ1 x * ((localSquareL2 U a c l) (gradLin U (f n)) x) ^ 2 := by
    intro n
    have e : ∫ x in meshSquare a c l, lap ψ1 x * ((localSquareL2 U a c l) (gradLin U (f n)) x) ^ 2
        = ∫ x, (f n).1 x * (f n).1 x * lap ψ1 x := by
      rw [localSquareL2_gradLin hU hl φ hφK hφ1]
      have ae : ∫ x in meshSquare a c l, lap ψ1 x * (testSquareLin U a c l (f n) x) ^ 2
          = ∫ x in meshSquare a c l, (f n).1 x * (f n).1 x * lap ψ1 x := by
        refine integral_congr_ae ?_
        filter_upwards [(test_memLp_square (f n) a c l).coeFn_toLp] with x hx
        change lap ψ1 x * ((test_memLp_square (f n) a c l).toLp _ x) ^ 2 = _
        rw [hx]; ring
      rw [ae]
      refine setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => ?_
      rw [lap_eq_zero fun h => hx (hψQ (t1 h)), mul_zero]
    rw [e, inner_mul hne hU s1 g1 b1]
    have pos : 0 ≤ ∫ z, ψ1 z * gam (f n).1 (f n).1 z :=
      integral_nonneg fun z => mul_nonneg (mul_nonneg (by positivity) (hψ0 z))
        (add_nonneg (mul_self_nonneg _) (mul_self_nonneg _))
    have : -(4 * π) * ((2 * π)⁻¹ * ((∫ z, ψ1 z * gam (f n).1 (f n).1 z)
        - (∫ z, (f n).1 z * (f n).1 z * lap ψ1 z) / 2))
        = -2 * (∫ z, ψ1 z * gam (f n).1 (f n).1 z) + ∫ z, (f n).1 z * (f n).1 z * lap ψ1 z := by
      field_simp
      ring
    rw [this]
    linarith
  have h5 : 0 ≤ ∫ x in meshSquare a c l, lap ψ1 x * (localSquareL2 U a c l b x) ^ 2 := by
    have := le_of_tendsto_of_tendsto' (h1.const_mul (-(4 * π))) h3 h4
    simpa using this
  have el : ∀ x, lap ψ1 x = (P + 1)⁻¹ * lap ψ x := by
    intro x
    rw [hψ1, lap_mul contDiff_const hψ]
    have z0 : lap (fun _ : ℂ => (P + 1)⁻¹) x = 0 := by simp [lap, d2]
    have g0 : gam (fun _ : ℂ => (P + 1)⁻¹) ψ x = 0 := by simp [gam]
    rw [z0, g0]
    ring
  simp only [el, mul_assoc] at h5
  rw [integral_const_mul] at h5
  exact nonneg_of_mul_nonneg_right h5 (by positivity) |> fun h => h

end IGBlueprint.PrintedP5.Ene
