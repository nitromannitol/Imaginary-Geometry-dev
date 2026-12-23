import IGBlueprint.Lib.N39_4FinRgn

/-!
# Node 39.4: the deviation from the mean in a ring

`dev_sq`: the square of the deviation from the weighted mean, over the ring, is at most `c r²` times the energy in the ring.
`dev_energy`: the energy of `χ (u - mn u)` is at most `c` times the energy in the ring. The constants depend on the cut function only.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped ENNReal Real

namespace IGBlueprint.Lib.N39_4Fin

open IGBlueprint IGBlueprint.Lib LQGMetric LQGMetric.MarkovZB QuantumZipper QuantumZipper.K3
open IGBlueprint.Lib.N39_3Fin

namespace Cut

variable {V A : RingDomain} (C : Cut V A) {x : ℂ} {r : ℝ}

/-- The constant of the square mean. -/
def c₁ : ℝ := (2 * (2 * π) ^ 3 * C.b ^ 4 + 4 * π * C.b ^ 5 / C.a) / ∫ z, C.χ z

/-- The constant of the energy. -/
def c₂ : ℝ := 2 + 2 * C.B ^ 2 * C.c₁

theorem hb0 : 0 < C.b := C.ha0.trans C.hab

theorem c₁_nonneg : 0 ≤ C.c₁ := by
  have := C.ha0; have := C.hb0; have := C.pos
  unfold c₁; positivity

theorem c₂_nonneg : 0 ≤ C.c₂ := by have := C.c₁_nonneg; unfold c₂; positivity

theorem ring_meas : MeasurableSet (C.ring x r) := measurableSet_Ioo.preimage (by fun_prop : Continuous fun z : ℂ => ‖z - x‖).measurable

theorem ring_sub : C.ring x r ⊆ closedBall x (r * C.b) := fun z hz => by
  rw [mem_closedBall, dist_eq_norm]; exact hz.2.le

theorem ring_int {f : ℂ → ℝ} (hf : Continuous f) : IntegrableOn f (C.ring x r) :=
  (hf.continuousOn.integrableOn_compact (isCompact_closedBall x (r * C.b))).mono_set C.ring_sub

theorem at_mul_int (hr : 0 < r) {f : ℂ → ℝ} (hf : Continuous f) : Integrable fun z => f z * C.at' x r z :=
  (hf.mul (C.at_smooth x r).continuous).integrable_of_hasCompactSupport (C.at_compact hr).mul_left

theorem mn_spec (hr : 0 < r) (u : ℂ → ℝ) : ∫ z, u z * C.at' x r z = C.mn x r u * ∫ z, C.at' x r z := by
  rw [C.at_int hr, mn, div_mul_cancel₀]
  have := C.pos; positivity

/-- The deviation at one point. -/
theorem dev_pt (hr : 0 < r) {u : ℂ → ℝ} (hu : Continuous u) (t : ℝ) :
    (t - C.mn x r u) ^ 2 * (r ^ 2 * ∫ z, C.χ z) ≤ ∫ w in C.ring x r, (t - u w) ^ 2 := by
  have hχ := (C.at_smooth x r).continuous
  have i0 : Integrable (C.at' x r) := hχ.integrable_of_hasCompactSupport (C.at_compact hr)
  have i1 := C.at_mul_int (x := x) hr hu
  have i2 : Integrable fun w => (t - u w) ^ 2 * C.at' x r w := C.at_mul_int hr (by fun_prop)
  have i3 : Integrable fun w => C.mn x r u * C.at' x r w - u w * C.at' x r w := (i0.const_mul _).sub i1
  have h1 : ∫ w, ((t - C.mn x r u) ^ 2 * C.at' x r w + 2 * (t - C.mn x r u) * (C.mn x r u * C.at' x r w - u w * C.at' x r w)) =
      (t - C.mn x r u) ^ 2 * (r ^ 2 * ∫ z, C.χ z) := by
    rw [integral_add (i0.const_mul _) (i3.const_mul _), integral_const_mul, integral_const_mul,
      integral_sub (i0.const_mul _) i1, integral_const_mul, C.mn_spec hr, sub_self, mul_zero, add_zero, C.at_int hr]
  rw [← h1]
  have h2 : ∫ w, (t - u w) ^ 2 * C.at' x r w = ∫ w in C.ring x r, (t - u w) ^ 2 * C.at' x r w := by
    refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun w hw => ?_).symm
    by_contra h
    exact hw (C.at_ring hr (right_ne_zero_of_mul h))
  calc _ ≤ ∫ w, (t - u w) ^ 2 * C.at' x r w := by
        refine integral_mono ((i0.const_mul _).add (i3.const_mul _)) i2 fun w => ?_
        have := mul_nonneg (sq_nonneg (C.mn x r u - u w)) (C.at_nonneg x r w)
        change _ + 2 * (t - C.mn x r u) * _ ≤ _
        nlinarith
    _ ≤ _ := by
        rw [h2]
        refine setIntegral_mono i2.integrableOn (C.ring_int (by fun_prop)) fun w => ?_
        exact mul_le_of_le_one_right (sq_nonneg _) (C.at_le x r w)

/-- **The mean value inequality of Poincaré in a ring.** -/
theorem dev_sq (hr : 0 < r) {u : ℂ → ℝ} (hu : smooth u) :
    ∫ z in C.ring x r, (u z - C.mn x r u) ^ 2 ≤ C.c₁ * r ^ 2 * ∫ z in C.ring x r, ‖fderiv ℝ u z‖ ^ 2 := by
  have ha := C.ha0; have hb := C.hb0; have hI := C.pos
  have hc := hu.continuous
  have hD : Continuous (fderiv ℝ u) := hu.continuous_fderiv (by simp)
  have hk : 0 < r ^ 2 * ∫ z, C.χ z := by positivity
  have h1 := ring_pair (hu.of_le (by simp)) x (a := r * C.a) (b := r * C.b) (by positivity) (mul_lt_mul_of_pos_left C.hab hr)
  have h2 : ∀ z, ENNReal.ofReal ((u z - C.mn x r u) ^ 2) * ENNReal.ofReal (r ^ 2 * ∫ z, C.χ z) ≤
      ∫⁻ w in C.ring x r, ENNReal.ofReal ((u z - u w) ^ 2) := by
    intro z
    rw [← ENNReal.ofReal_mul (sq_nonneg _), ← ofReal_integral_eq_lintegral_ofReal (C.ring_int (by fun_prop)) (.of_forall fun _ => sq_nonneg _)]
    exact ENNReal.ofReal_le_ofReal (C.dev_pt hr hc _)
  have h3 := (lintegral_mono (μ := volume.restrict (C.ring x r)) h2).trans h1
  rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top] at h3
  change _ ≤ _ * ∫⁻ z in C.ring x r, _ at h3
  rw [← ofReal_integral_eq_lintegral_ofReal (C.ring_int (by fun_prop)) (.of_forall fun _ => sq_nonneg _),
    ← ofReal_integral_eq_lintegral_ofReal (C.ring_int (by fun_prop)) (.of_forall fun _ => sq_nonneg _),
    ← ENNReal.ofReal_mul (integral_nonneg fun _ => sq_nonneg _), ← ENNReal.ofReal_mul (by positivity)] at h3
  have hE : 0 ≤ ∫ z in C.ring x r, ‖fderiv ℝ u z‖ ^ 2 := integral_nonneg fun _ => sq_nonneg _
  have h4 := (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 h3
  rw [← mul_le_mul_iff_left₀ hk]
  refine h4.trans (le_of_eq ?_)
  unfold c₁
  field_simp

theorem dev_smooth {u : ℂ → ℝ} (hu : smooth u) : smooth (C.dev x r u) := (C.at_smooth x r).mul (hu.sub contDiff_const)

theorem dev_compact (hr : 0 < r) (u : ℂ → ℝ) : HasCompactSupport (C.dev x r u) := (C.at_compact hr).mul_right

theorem dev_zs (hr : 0 < r) {u : ℂ → ℝ} (hu : smooth u) : C.dev x r u ∈ zeroSpace (A.atScale x r : Set ℂ) :=
  ⟨C.dev_smooth hu, C.dev_compact hr u, (tsupport_mul_subset_left (f := C.at' x r)).trans (C.at_tsupport hr)⟩

/-- **The energy of the deviation.** -/
theorem dev_energy (hr : 0 < r) {u : ℂ → ℝ} (hu : smooth u) :
    ∫ z, ‖fderiv ℝ (C.dev x r u) z‖ ^ 2 ≤ C.c₂ * ∫ z in C.ring x r, ‖fderiv ℝ u z‖ ^ 2 := by
  have hc := hu.continuous
  have hD : Continuous (fderiv ℝ u) := hu.continuous_fderiv (by simp)
  have hS := C.dev_smooth (x := x) (r := r) hu
  have hDS : Continuous (fderiv ℝ (C.dev x r u)) := hS.continuous_fderiv (by simp)
  set m := C.mn x r u with hm
  have e : ∀ z, fderiv ℝ (C.dev x r u) z = C.at' x r z • fderiv ℝ u z + (u z - m) • fderiv ℝ (C.at' x r) z := by
    intro z
    have h1 : HasFDerivAt (fun z => u z - m) (fderiv ℝ u z) z := (hu.differentiable (by simp) z).hasFDerivAt.sub_const m
    exact (((C.at_smooth x r).differentiable (by simp) z).hasFDerivAt.mul h1).fderiv
  have h0 : ∀ z ∉ C.ring x r, ‖fderiv ℝ (C.dev x r u) z‖ ^ 2 = 0 := by
    intro z hz
    have h1 : C.at' x r z = 0 := by by_contra h; exact hz (C.at_ring hr h)
    rw [e, C.at_grad_ring hr hz, h1]; simp
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero h0]
  have h1 : ∀ z, ‖fderiv ℝ (C.dev x r u) z‖ ^ 2 ≤ 2 * ‖fderiv ℝ u z‖ ^ 2 + 2 * (r⁻¹ * C.B) ^ 2 * (u z - m) ^ 2 := by
    intro z
    have h2 : ‖fderiv ℝ (C.dev x r u) z‖ ≤ ‖fderiv ℝ u z‖ + (r⁻¹ * C.B) * |u z - m| := by
      rw [e]
      refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [norm_smul, Real.norm_of_nonneg (C.at_nonneg x r z)]; exact mul_le_of_le_one_left (norm_nonneg _) (C.at_le x r z)
      · rw [norm_smul, mul_comm, Real.norm_eq_abs]; exact mul_le_mul_of_nonneg_right (C.at_grad hr z) (abs_nonneg _)
    refine (pow_le_pow_left₀ (norm_nonneg _) h2 2).trans ?_
    rw [← sq_abs (u z - m)]
    nlinarith [sq_nonneg (‖fderiv ℝ u z‖ - r⁻¹ * C.B * |u z - m|)]
  have i1 : IntegrableOn (fun z => ‖fderiv ℝ u z‖ ^ 2) (C.ring x r) := C.ring_int (by fun_prop)
  have i2 : IntegrableOn (fun z => (u z - m) ^ 2) (C.ring x r) := C.ring_int (by fun_prop)
  have i3 : IntegrableOn (fun z => 2 * ‖fderiv ℝ u z‖ ^ 2 + 2 * (r⁻¹ * C.B) ^ 2 * (u z - m) ^ 2) (C.ring x r) := C.ring_int (by fun_prop)
  calc _ ≤ ∫ z in C.ring x r, (2 * ‖fderiv ℝ u z‖ ^ 2 + 2 * (r⁻¹ * C.B) ^ 2 * (u z - m) ^ 2) :=
        setIntegral_mono (C.ring_int (by fun_prop)) i3 h1
    _ = 2 * (∫ z in C.ring x r, ‖fderiv ℝ u z‖ ^ 2) + 2 * (r⁻¹ * C.B) ^ 2 * ∫ z in C.ring x r, (u z - m) ^ 2 := by
        rw [integral_add (i1.const_mul 2) (i2.const_mul _), integral_const_mul, integral_const_mul]
    _ ≤ _ := by
        refine (add_le_add le_rfl (mul_le_mul_of_nonneg_left (C.dev_sq hr hu) (by positivity))).trans (le_of_eq ?_)
        unfold c₂; field_simp

/-- The energy of the cut function itself. -/
theorem at_energy (hr : 0 < r) : ∫ z, ‖fderiv ℝ (C.at' x r) z‖ ^ 2 ≤ C.B ^ 2 * (π * C.b ^ 2) := by
  have hb := C.hb0
  have hD : Continuous (fderiv ℝ (C.at' x r)) := (C.at_smooth x r).continuous_fderiv (by simp)
  have h0 : ∀ z ∉ closedBall x (r * C.b), ‖fderiv ℝ (C.at' x r) z‖ ^ 2 = 0 := fun z hz => by
    rw [C.at_grad_ring hr fun h => hz (C.ring_sub h)]; simp
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero h0]
  have hv : volume.real (closedBall x (r * C.b)) = π * (r * C.b) ^ 2 := by
    rw [Measure.real, Complex.volume_closedBall, ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal (by positivity)]
    simp [mul_comm]
  have h1 := setIntegral_mono_on (μ := volume) (s := closedBall x (r * C.b)) (f := fun z => ‖fderiv ℝ (C.at' x r) z‖ ^ 2) (g := fun _ => (r⁻¹ * C.B) ^ 2)
    ((by fun_prop : Continuous fun z => ‖fderiv ℝ (C.at' x r) z‖ ^ 2).continuousOn.integrableOn_compact (isCompact_closedBall _ _))
    (integrableOn_const (measure_closedBall_lt_top).ne) measurableSet_closedBall fun z _ => pow_le_pow_left₀ (norm_nonneg _) (C.at_grad hr z) 2
  refine h1.trans (le_of_eq ?_)
  rw [setIntegral_const, hv, smul_eq_mul]
  field_simp

end Cut

end IGBlueprint.Lib.N39_4Fin
