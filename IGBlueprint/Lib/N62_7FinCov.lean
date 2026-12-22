import IGBlueprint.Lib.N59_2FinCovA
import IGBlueprint.Lib.N59_2FinCurve

/-!
# Node 62.7: the cover in the logarithmic coordinate

`up T` is the point of the closed half-plane whose image under the cover from `z` has the Möbius coordinate `exp T`
(`cover_up`). The deck acts by `T ↦ T + 2πi n` (`up_shift`). `bb_inj`, `bb_cont`, `bb_norm_lt`: the Möbius coordinate `bb z`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real NNReal

namespace IGBlueprint.Lib.N62_7Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N59_2Fin

/-- The half-plane seen from `z`: the Möbius map to the disk with `z ↦ 0` and `∞ ↦ 1`. -/
def bb (z : ℂ) (x : Sph) : ℂ := x.elim 1 fun w => (w-z)/(w-star z)

/-- The point of the cover with logarithmic coordinate `T`. -/
def up (T : ℂ) : Sph := exchange (pt (-Complex.I * T))

theorem up_cont : Continuous up :=
  N17_2Rev.continuous_exchange.comp (OnePoint.continuous_coe.comp (continuous_const.mul continuous_id))

theorem exchange_up (T : ℂ) : exchange (up T) = pt (-Complex.I * T) := N3_2.exchange_exchange _

theorem up_ne (T : ℂ) : up T ≠ pt 0 := fun h => by
  have h1 := exchange_up T
  rw [h, exchange_zero] at h1
  exact OnePoint.coe_ne_infty _ h1.symm

theorem up_inj : Function.Injective up := fun T T' h => by
  have h1 := exchange_up T
  rw [h, exchange_up] at h1
  exact (mul_left_cancel₀ (neg_ne_zero.2 Complex.I_ne_zero) (pt_inj h1)).symm

theorem up_shift (n : ℤ) (T : ℂ) : coverShift n (up T) = up (T + n * (2 * π * Complex.I)) := by
  show exchange (translate (fullTurn*n) (exchange (up T))) = _
  rw [exchange_up, translate_pt]
  unfold up fullTurn
  congr 2
  push_cast
  linear_combination (2 * π * n : ℂ) * Complex.I_sq

theorem up_half {T : ℂ} (h : T.re < 0) : up T ∈ half := by
  have h1 : -Complex.I * T ∈ H := by
    show 0 < (-Complex.I * T).im
    simp; exact h
  have h2 : -Complex.I * T ≠ 0 := fun h0 => by
    have h3 : 0 < (-Complex.I * T).im := h1
    rw [h0] at h3; simp at h3
  unfold up
  rw [exchange_of_ne h2]
  exact ⟨_, N7_1F.J_mem h1, rfl⟩

theorem ex_up (T : ℂ) : ex (up T) = Complex.exp T := by
  unfold ex wc
  rw [exchange_up, value_pt]
  congr 1
  linear_combination -T * Complex.I_sq

/-- As `T → ∞` the point `up T` tends to `0`. -/
theorem up_tendsto {ι : Type} {l : Filter ι} {T : ι → ℂ} (h : Tendsto (fun i => ‖T i‖) l atTop) :
    Tendsto (fun i => up (T i)) l (𝓝 (pt 0)) := by
  rw [← exchange_pole]
  refine (N17_2Rev.continuous_exchange.tendsto pole).comp ?_
  have h1 : Tendsto (fun i => -Complex.I * T i) l (Filter.coclosedCompact ℂ) := by
    rw [Filter.coclosedCompact_eq_cocompact, ← Metric.cobounded_eq_cocompact, ← tendsto_norm_atTop_iff_cobounded]
    simpa using h
  exact (OnePoint.tendsto_coe_infty (X := ℂ)).comp h1

section BB

variable {z : ℂ}

theorem bb_pt (z w : ℂ) : bb z (pt w) = (w - z)/(w - star z) := rfl
theorem bb_pole (z : ℂ) : bb z pole = 1 := rfl

theorem sub_star_ne (hz : z ∈ H) {w : ℂ} (hw : 0 ≤ w.im) : w - star z ≠ 0 := fun h => by
  have h1 := congrArg Complex.im h
  have h2 : (0:ℝ) < z.im := hz
  simp at h1; linarith

theorem star_sub_ne (hz : z ∈ H) : star z - z ≠ 0 := fun h => by
  have h1 := congrArg Complex.im h
  have h2 : (0:ℝ) < z.im := hz
  simp at h1; linarith

theorem bb_eq (hz : z ∈ H) {q : Sph} (hq : q ∈ closure half) :
    bb z q = 1 + (star z - z) * value (invert (translate (-star z) q)) ∧ invert (translate (-star z) q) ≠ pole := by
  induction q using OnePoint.rec with
  | infty =>
    have e : invert (translate (-star z) pole) = pt 0 := by rw [translate_pole]; rfl
    show bb z pole = 1 + _ * value (invert (translate (-star z) pole)) ∧ invert (translate (-star z) pole) ≠ pole
    rw [e]
    exact ⟨by rw [value_pt, bb_pole]; ring, OnePoint.coe_ne_infty _⟩
  | coe w =>
    have hw := sub_star_ne hz (closure_half_im hq)
    have e : invert (translate (-star z) (pt w)) = pt (w - star z)⁻¹ := by
      rw [translate_pt, ← sub_eq_add_neg]
      exact ite_eq_right hw
    show bb z (pt w) = 1 + _ * value (invert (translate (-star z) (pt w))) ∧ invert (translate (-star z) (pt w)) ≠ pole
    rw [e]
    refine ⟨?_, OnePoint.coe_ne_infty _⟩
    rw [value_pt, bb_pt]
    field_simp
    ring

theorem bb_cont (hz : z ∈ H) : ContinuousOn (bb z) (closure half) := by
  intro q hq
  have h1 : ContinuousAt (fun q => 1 + (star z - z) * value (invert (translate (-star z) q))) q := by
    refine continuousAt_const.add (continuousAt_const.mul ?_)
    exact ContinuousAt.comp (g := value) (continuousAt_value' (bb_eq hz hq).2)
      (SphereTopology.continuous_invert.comp (N5_2.continuous_translate _)).continuousAt
  exact h1.continuousWithinAt.congr (fun q hq => (bb_eq hz hq).1) (bb_eq hz hq).1

theorem bb_ne_one (hz : z ∈ H) {w : ℂ} (hw : 0 ≤ w.im) : bb z (pt w) ≠ 1 := fun h => by
  rw [bb_pt, div_eq_one_iff_eq (sub_star_ne hz hw)] at h
  exact star_sub_ne hz (by linear_combination h)

theorem bb_inj (hz : z ∈ H) : InjOn (bb z) (closure half) := by
  intro q hq q' hq' h
  induction q using OnePoint.rec with
  | infty =>
    induction q' using OnePoint.rec with
    | infty => rfl
    | coe w => exact absurd h.symm (bb_ne_one hz (closure_half_im hq'))
  | coe w =>
    induction q' using OnePoint.rec with
    | infty => exact absurd h (bb_ne_one hz (closure_half_im hq))
    | coe w' =>
      have h1 := sub_star_ne hz (closure_half_im hq)
      have h2 := sub_star_ne hz (closure_half_im hq')
      have h3 : (w - z)/(w - star z) = (w' - z)/(w' - star z) := h
      rw [div_eq_div_iff h1 h2] at h3
      have h4 : (star z - z) * (w - w') = 0 := by linear_combination -h3
      have h5 := (mul_eq_zero.1 h4).resolve_left (star_sub_ne hz)
      exact congrArg pt (sub_eq_zero.1 h5)

theorem bb_seed (z : ℂ) : bb z (pt z) = 0 := by rw [bb_pt, sub_self, zero_div]

theorem seed_mem_closure (hz : z ∈ H) : pt z ∈ closure half := subset_closure ⟨z, hz, rfl⟩

theorem bb_eq_zero (hz : z ∈ H) {q : Sph} (hq : q ∈ closure half) (h : bb z q = 0) : q = pt z :=
  bb_inj hz hq (seed_mem_closure hz) (h.trans (bb_seed z).symm)

theorem normSq_sub (z w : ℂ) : Complex.normSq (w - star z) = Complex.normSq (w - z) + 4 * w.im * z.im := by
  simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im]
  have h1 : (star z).re = z.re := rfl
  have h2 : (star z).im = -z.im := rfl
  rw [h1, h2]; ring

theorem bb_norm_real (hz : z ∈ H) (y : ℝ) : ‖bb z (realPt y)‖ = 1 := by
  have h1 := sub_star_ne hz (w := y) (by simp)
  have h2 := normSq_sub z y
  simp only [Complex.ofReal_im, mul_zero, zero_mul, add_zero] at h2
  show ‖((y : ℂ) - z)/((y : ℂ) - star z)‖ = 1
  rw [norm_div, div_eq_one_iff_eq (norm_ne_zero_iff.2 h1)]
  rw [← Real.sqrt_sq (norm_nonneg ((y:ℂ) - z)), ← Real.sqrt_sq (norm_nonneg ((y:ℂ) - star z)),
    ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, h2]

theorem bb_norm_lt (hz : z ∈ H) {w : ℂ} (hw : 0 < w.im) : ‖bb z (pt w)‖ < 1 := by
  have h1 := sub_star_ne hz hw.le
  have h2 := normSq_sub z w
  have h3 : 0 < w.im * z.im := mul_pos hw hz
  rw [bb_pt, norm_div, div_lt_one (norm_pos_iff.2 h1)]
  refine lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) ?_
  rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, h2]
  linarith

theorem dual_seed (hz : z ∈ H) : -z⁻¹ ∈ H ∧ -(-z⁻¹)⁻¹ = z := ⟨N7_1F.J_mem hz, by rw [inv_neg, inv_inv, neg_neg]⟩

/-- **The cover in the logarithmic coordinate.** -/
theorem cover_up (hz : z ∈ H) {T w : ℂ} (hw : 0 ≤ w.im) (h : Complex.exp T = bb z (pt w)) :
    coverOut (-z⁻¹) (up T) = pt w := by
  obtain ⟨hu, hzu⟩ := dual_seed hz
  have hE : ex (up T) ≠ 1 := by rw [ex_up, h]; exact bb_ne_one hz hw
  rw [coverOut_of_ne hu (up_ne T) hE, ex_up, h, bb_pt]
  congr 1
  unfold mob
  rw [hzu]
  have hk : (kap (-z⁻¹) : ℂ) * Complex.I = z - star z := by
    have h3 : (-(-z⁻¹)⁻¹).im = kap (-z⁻¹) / 2 := by
      unfold kap; rw [Complex.neg_im, Complex.inv_im]; ring
    rw [hzu] at h3
    have h4 : kap (-z⁻¹) = 2 * z.im := by linarith
    rw [h4]
    refine Complex.ext ?_ ?_
    · simp
    · simp; ring
  rw [hk]
  have h1 := sub_star_ne hz hw
  have h2 : (1 : ℂ) - (w - z)/(w - star z) = (z - star z)/(w - star z) := by field_simp; ring
  have h3 : z - star z ≠ 0 := fun h => star_sub_ne hz (by linear_combination -h)
  rw [h2]
  field_simp
  ring

theorem cover_zero (hz : z ∈ H) : coverOut (-z⁻¹) (pt 0) = pt z := by
  obtain ⟨hu, hzu⟩ := dual_seed hz
  show exchange (diskToHalf (-z⁻¹) (coverDisk (-z⁻¹) (pt 0))) = _
  have h1 : coverDisk (-z⁻¹) (pt 0) = pt 0 := ite_eq_left rfl
  have h2 : diskToHalf (-z⁻¹) (pt 0) = pt (-z⁻¹) := by simp [diskToHalf, pt]
  rw [h1, h2, exchange_of_ne (ne_zero_of_H hu), hzu]

end BB

end IGBlueprint.Lib.N62_7Fin
