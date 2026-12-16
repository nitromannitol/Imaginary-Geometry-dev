import IGBlueprint.ForceMeans
import IGBlueprint.Lib.N76_1

/-!
# Node 29.4: the first sine coefficient at infinity

IG.tex 12340-12360. In the force mean subtract `b - c (2 + Σ r_j) arg z`. Then the coefficient of
`|z|⁻¹ sin arg z` is `-2 c A`, where `A = W + ½ Σ r_j V_j + ½ e (R - L)`. Here it is read off along
the imaginary axis: `ρ (mean(iρ) - (b - c T π/2)) → -2 c A`.

Consequences (`forceMean_readout_unique`, `driver_of_mean`, `shift_of_mean`): the mean function
determines `A`. So with the marks known, it determines the driver `W`; and, with `W` known and
`L < R`, it determines the extra mass `e = n p`.
-/

noncomputable section

open Complex Set Filter Topology
open scoped Real NNReal ENNReal
open MeasureTheory

namespace IGBlueprint.Lib.N29_4

/-! ### Arguments near infinity -/

theorem arg_one_add_im {δ : ℂ} (h : ‖δ‖ ≤ 1 / 2) : |arg (1 + δ) - δ.im| ≤ ‖δ‖ ^ 2 := by
  have h1 : ‖δ‖ < 1 := by linarith
  have hb := norm_log_one_add_sub_self_le h1
  have hinv : (1 - ‖δ‖)⁻¹ ≤ 2 := by
    rw [inv_le_comm₀ (by linarith) two_pos]
    linarith
  rw [← log_im, ← sub_im]
  refine (abs_im_le_norm _).trans (hb.trans ?_)
  have h0 : 0 ≤ ‖δ‖ ^ 2 := sq_nonneg _
  nlinarith

theorem abs_arg_one_add {δ : ℂ} (h : ‖δ‖ ≤ 1 / 2) : |arg (1 + δ)| ≤ 2 * ‖δ‖ := by
  have h1 := arg_one_add_im h
  have h2 : |δ.im| ≤ ‖δ‖ := abs_im_le_norm δ
  have h3 : ‖δ‖ ^ 2 ≤ ‖δ‖ := by nlinarith [norm_nonneg δ]
  have := abs_sub_abs_le_abs_sub (arg (1 + δ)) δ.im
  linarith

theorem arg_mem_of_im_pos {x : ℂ} (hx : 0 < x.im) : 0 ≤ arg x ∧ arg x < π :=
  ⟨arg_nonneg_iff.2 hx.le, arg_lt_pi_iff.2 (Or.inr hx.ne')⟩

theorem arg_sub_arg {x y : ℂ} (hx : 0 < x.im) (hy : 0 < y.im) : arg x - arg y = arg (x / y) := by
  have hx0 : x ≠ 0 := fun h => by simp [h] at hx
  have hy0 : y ≠ 0 := fun h => by simp [h] at hy
  obtain ⟨a1, a2⟩ := arg_mem_of_im_pos hx
  obtain ⟨b1, b2⟩ := arg_mem_of_im_pos hy
  have e1 : arg (x / y) = ((arg (x / y) : Real.Angle)).toReal :=
    (Real.Angle.toReal_coe_eq_self_iff.2 ⟨neg_pi_lt_arg _, arg_le_pi _⟩).symm
  rw [e1, arg_div_coe_angle hx0 hy0, ← Real.Angle.coe_sub,
    Real.Angle.toReal_coe_eq_self_iff.2 ⟨by linarith, by linarith⟩]

/-- `arg (y - u) = arg y - u Im (1/y) + O(u²/|y|²)`. -/
theorem arg_sub_expand {y : ℂ} (hy : 0 < y.im) (u : ℝ) (hu : 2 * |u| ≤ ‖y‖) :
    |arg (y - u) - arg y + u * (y⁻¹).im| ≤ u ^ 2 / ‖y‖ ^ 2 := by
  have hy0 : y ≠ 0 := fun h => by simp [h] at hy
  have hyn : 0 < ‖y‖ := norm_pos_iff.2 hy0
  have hyu : 0 < (y - u).im := by simpa using hy
  set δ : ℂ := -(u : ℂ) * y⁻¹ with hδ
  have hq : (y - u) / y = 1 + δ := by
    rw [hδ]
    field_simp
    ring
  have hδn : ‖δ‖ = |u| / ‖y‖ := by
    rw [hδ, norm_mul, norm_neg, norm_inv, Complex.norm_real, Real.norm_eq_abs, div_eq_mul_inv]
  have hδh : ‖δ‖ ≤ 1 / 2 := by
    rw [hδn, div_le_iff₀ hyn]
    linarith
  have hδi : δ.im = -u * (y⁻¹).im := by
    rw [hδ, neg_mul, neg_im, mul_im, ofReal_re, ofReal_im, zero_mul, add_zero, neg_mul]
  have h := arg_one_add_im hδh
  rw [← hq, ← arg_sub_arg hyu hy, hδi, hδn, div_pow, sq_abs] at h
  have e : arg (y - ↑u) - arg y - -u * (y⁻¹).im = arg (y - ↑u) - arg y + u * (y⁻¹).im := by ring
  rwa [e] at h

/-! ### Reading the coefficient along the imaginary axis -/

theorem tendsto_zero_of_le_div {f : ℝ → ℝ} {K : ℝ} (h : ∀ᶠ ρ in atTop, |f ρ| ≤ K / ρ) :
    Tendsto f atTop (𝓝 0) :=
  squeeze_zero_norm' (by simpa [Real.norm_eq_abs] using h)
    (tendsto_const_nhds.div_atTop tendsto_id)

/-- **The coefficient of one argument.** If `g(iρ) ∈ H` and `|g(iρ) - iρ| ≤ C/ρ` for large `ρ`,
then `ρ (arg(g(iρ) - u) - π/2) → u`. -/
theorem tendsto_arg_sub (g : ℂ → ℂ) {C R : ℝ} (hR : 0 < R) (hC : 0 ≤ C)
    (hg : ∀ ρ : ℝ, R ≤ ρ → 0 < (g (ρ * I)).im ∧ ‖g (ρ * I) - ρ * I‖ ≤ C / ρ) (u : ℝ) :
    Tendsto (fun ρ : ℝ => ρ * (arg (g (ρ * I) - u) - π / 2)) atTop (𝓝 u) := by
  -- the three errors
  set e1 : ℝ → ℝ := fun ρ => arg (g (ρ * I) - u) - arg (g (ρ * I)) + u * ((g (ρ * I))⁻¹).im
  set e2 : ℝ → ℝ := fun ρ => arg (g (ρ * I)) - π / 2
  set e3 : ℝ → ℝ := fun ρ => ((g (ρ * I))⁻¹).im + 1 / ρ
  have hsplit : ∀ ρ : ℝ, 0 < ρ → ρ * (arg (g (ρ * I) - u) - π / 2) =
      u + (ρ * e1 ρ + ρ * e2 ρ - u * (ρ * e3 ρ)) := by
    intro ρ hρ
    simp only [e1, e2, e3]
    field_simp
    ring
  -- large `ρ`
  set R' := max R (max (2 * C) (4 * |u| + 1)) with hR'
  have hR'R : R ≤ R' := le_max_left _ _
  have hR'pos : 0 < R' := hR.trans_le hR'R
  have hbig : ∀ ρ : ℝ, R' ≤ ρ → 0 < ρ ∧ 0 < (g (ρ * I)).im ∧ ‖g (ρ * I) - ρ * I‖ ≤ C / ρ ∧
      C / ρ ≤ ρ / 2 ∧ ρ / 2 ≤ ‖g (ρ * I)‖ ∧ 2 * |u| ≤ ‖g (ρ * I)‖ := by
    intro ρ hρ
    have hρ0 : 0 < ρ := hR'pos.trans_le hρ
    obtain ⟨h1, h2⟩ := hg ρ (hR'R.trans hρ)
    have hC2 : 2 * C ≤ ρ := (le_max_left _ _).trans ((le_max_right _ _).trans hρ)
    have hu4 : 4 * |u| + 1 ≤ ρ := (le_max_right _ _).trans ((le_max_right _ _).trans hρ)
    have h3 : C / ρ ≤ ρ / 2 := by
      rw [div_le_iff₀ hρ0]
      have h1ρ : 1 ≤ ρ := by linarith [abs_nonneg u]
      nlinarith [mul_le_mul_of_nonneg_left h1ρ (by linarith : (0 : ℝ) ≤ ρ / 2)]
    have hnI : ‖(ρ : ℂ) * I‖ = ρ := by
      rw [norm_mul, Complex.norm_real, norm_I, mul_one, Real.norm_of_nonneg hρ0.le]
    have h4 : ρ / 2 ≤ ‖g (ρ * I)‖ := by
      have := norm_sub_norm_le ((ρ : ℂ) * I) (g (ρ * I))
      rw [hnI, norm_sub_rev] at this
      linarith
    refine ⟨hρ0, h1, h2, h3, h4, ?_⟩
    linarith
  have hI : ∀ ρ : ℝ, 0 < ρ → 0 < ((ρ : ℂ) * I).im := fun ρ hρ => by simpa using hρ
  have hargI : ∀ ρ : ℝ, 0 < ρ → arg ((ρ : ℂ) * I) = π / 2 := fun ρ hρ => by
    rw [mul_comm, arg_mul_real hρ, arg_I]
  have hnI : ∀ ρ : ℝ, 0 < ρ → ‖(ρ : ℂ) * I‖ = ρ := fun ρ hρ => by
    rw [norm_mul, Complex.norm_real, norm_I, mul_one, Real.norm_of_nonneg hρ.le]
  have h1ρ : ∀ ρ : ℝ, R' ≤ ρ → 1 ≤ ρ := fun ρ hρ => by
    have : 4 * |u| + 1 ≤ ρ := (le_max_right _ _).trans ((le_max_right _ _).trans hρ)
    linarith [abs_nonneg u]
  -- bound on `e1`
  have b1 : ∀ᶠ ρ in atTop, |ρ * e1 ρ| ≤ 4 * u ^ 2 / ρ := by
    filter_upwards [eventually_ge_atTop R'] with ρ hρ
    obtain ⟨hρ0, hgi, -, -, h4, h5⟩ := hbig ρ hρ
    have h := arg_sub_expand hgi u h5
    have hgn : 0 < ‖g (ρ * I)‖ := by linarith
    rw [abs_mul, abs_of_pos hρ0]
    calc ρ * |e1 ρ| ≤ ρ * (u ^ 2 / ‖g (ρ * I)‖ ^ 2) := mul_le_mul_of_nonneg_left h hρ0.le
      _ ≤ ρ * (u ^ 2 / (ρ / 2) ^ 2) := by
          refine mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left (sq_nonneg u)
            (by positivity) (pow_le_pow_left₀ (by positivity) h4 2)) hρ0.le
      _ = 4 * u ^ 2 / ρ := by field_simp; ring
  -- bound on `e2`
  have b2 : ∀ᶠ ρ in atTop, |ρ * e2 ρ| ≤ 2 * C / ρ := by
    filter_upwards [eventually_ge_atTop R'] with ρ hρ
    obtain ⟨hρ0, hgi, h2, h3, -, -⟩ := hbig ρ hρ
    have hρI0 : (ρ : ℂ) * I ≠ 0 := mul_ne_zero (ofReal_ne_zero.2 hρ0.ne') I_ne_zero
    set δ : ℂ := (g (ρ * I) - ρ * I) / (ρ * I) with hδ
    have hq : g (ρ * I) / (ρ * I) = 1 + δ := by
      rw [hδ, sub_div, div_self hρI0]
      ring
    have hδn : ‖δ‖ ≤ C / ρ ^ 2 := by
      rw [hδ, norm_div, hnI ρ hρ0, div_le_iff₀ hρ0]
      calc ‖g (ρ * I) - ρ * I‖ ≤ C / ρ := h2
        _ = C / ρ ^ 2 * ρ := by field_simp
    have hδh : ‖δ‖ ≤ 1 / 2 := by
      refine hδn.trans ?_
      rw [div_le_iff₀ (by positivity)]
      have := h1ρ ρ hρ
      rw [div_le_iff₀ hρ0] at h3
      nlinarith
    have h := abs_arg_one_add hδh
    rw [← hq, ← arg_sub_arg hgi (hI ρ hρ0), hargI ρ hρ0] at h
    rw [abs_mul, abs_of_pos hρ0]
    calc ρ * |e2 ρ| ≤ ρ * (2 * (C / ρ ^ 2)) :=
          mul_le_mul_of_nonneg_left (h.trans (by linarith)) hρ0.le
      _ = 2 * C / ρ := by field_simp
  -- bound on `e3`
  have b3 : ∀ᶠ ρ in atTop, |ρ * e3 ρ| ≤ 2 * C / ρ := by
    filter_upwards [eventually_ge_atTop R'] with ρ hρ
    obtain ⟨hρ0, hgi, h2, -, h4, -⟩ := hbig ρ hρ
    have hgn : 0 < ‖g (ρ * I)‖ := by linarith
    have hg0 : g (ρ * I) ≠ 0 := norm_pos_iff.1 hgn
    have hρI0 : (ρ : ℂ) * I ≠ 0 := mul_ne_zero (ofReal_ne_zero.2 hρ0.ne') I_ne_zero
    have he3 : e3 ρ = ((g (ρ * I))⁻¹ - ((ρ : ℂ) * I)⁻¹).im := by
      simp only [e3, sub_im]
      have : (((ρ : ℂ) * I)⁻¹).im = -1 / ρ := by
        rw [inv_im]
        simp [normSq_apply]
        field_simp
      rw [this]
      ring
    have hn : ‖(g (ρ * I))⁻¹ - ((ρ : ℂ) * I)⁻¹‖ ≤ 2 * C / ρ ^ 3 := by
      rw [inv_sub_inv hg0 hρI0, norm_div, norm_mul, hnI ρ hρ0, norm_sub_rev,
        div_le_iff₀ (by positivity)]
      calc ‖g (ρ * I) - ρ * I‖ ≤ C / ρ := h2
        _ = 2 * C / ρ ^ 3 * (ρ / 2 * ρ) := by field_simp
        _ ≤ 2 * C / ρ ^ 3 * (‖g (ρ * I)‖ * ρ) := by
            refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h4 hρ0.le) ?_
            positivity
    rw [abs_mul, abs_of_pos hρ0, he3]
    calc ρ * |((g (ρ * I))⁻¹ - ((ρ : ℂ) * I)⁻¹).im| ≤ ρ * (2 * C / ρ ^ 3) :=
          mul_le_mul_of_nonneg_left ((abs_im_le_norm _).trans hn) hρ0.le
      _ = 2 * C / ρ ^ 2 := by field_simp
      _ ≤ 2 * C / ρ := by
          refine div_le_div_of_nonneg_left (by positivity) hρ0 ?_
          nlinarith [h1ρ ρ hρ]
  have t1 := tendsto_zero_of_le_div b1
  have t2 := tendsto_zero_of_le_div b2
  have t3 := tendsto_zero_of_le_div b3
  have hsum := tendsto_const_nhds (x := u) |>.add ((t1.add t2).sub (t3.const_mul u))
  simp only [add_zero, sub_zero, mul_zero] at hsum
  refine hsum.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with ρ hρ
  exact (hsplit ρ hρ).symm

/-! ### The force mean -/

/-- Total weight on one side. -/
def tot (w : Word) (s : Side) : ℝ :=
  ∑ i : Fin (w.atSide s).length, ((w.atSide s).get i).2

/-- Weighted sum of the mark images on one side. -/
def moment (a : HalfPath) (w : Word) (s : Side) (t : ℝ≥0) : ℝ :=
  ∑ i : Fin (w.atSide s).length, ((w.atSide s).get i).2 * a.mark s ((w.atSide s).get i).1 t

/-- `A = W + ½ Σ r_j V_j + ½ e (R - L)`. -/
def readA (a : HalfPath) (w : Word) (t : ℝ≥0) (W e : ℝ) : ℝ :=
  W + (moment a w .left t + moment a w .right t) / 2 +
    e * (a.edge .right t - a.edge .left t) / 2

theorem weightedArgs_split (a : HalfPath) (w : Word) (s : Side) (t : ℝ≥0) (y : ℂ) (ρ : ℝ) :
    ρ * (a.weightedArgs w s t y - tot w s * (π / 2)) =
      ∑ i : Fin (w.atSide s).length, ((w.atSide s).get i).2 *
        (ρ * ((y - a.mark s ((w.atSide s).get i).1 t).arg - π / 2)) := by
  unfold HalfPath.weightedArgs tot
  rw [Finset.sum_mul, ← Finset.sum_sub_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

/-- **The first sine coefficient of the force mean** (IG.tex 12340-12360): along the imaginary
axis, `ρ (mean(iρ) - (b - c T π/2)) → -2 c A`, with `c = 1/√q` and `T = 2 + Σ r_j`. -/
theorem forceMean_readout (a : HalfPath) (q : ℝ) (w : Word) (b : ℝ) (t : ℝ≥0) (W e : ℝ)
    {C R : ℝ} (hR : 0 < R) (hC : 0 ≤ C)
    (hg : ∀ ρ : ℝ, R ≤ ρ → 0 < (a.g t (ρ * I)).im ∧ ‖a.g t (ρ * I) - ρ * I‖ ≤ C / ρ)
    (hD : Tendsto (fun ρ : ℝ => ρ * a.argDeriv t (ρ * I)) atTop (𝓝 0)) :
    Tendsto (fun ρ : ℝ => ρ * (a.forceMean q w b t W e (ρ * I) -
        (b - (Real.sqrt q)⁻¹ * (2 + tot w .left + tot w .right) * (π / 2))))
      atTop (𝓝 (-(Real.sqrt q)⁻¹ * (2 * readA a w t W e))) := by
  have K := tendsto_arg_sub (a.g t) hR hC hg
  have hside : ∀ s : Side, Tendsto (fun ρ : ℝ => ρ * (a.weightedArgs w s t (a.g t (ρ * I)) -
      tot w s * (π / 2))) atTop (𝓝 (moment a w s t)) := by
    intro s
    simp_rw [weightedArgs_split]
    exact tendsto_finset_sum _ fun i _ => (K _).const_mul _
  have hlim := ((((K W).const_mul 2).add ((hside .left).add (hside .right))).add
    (((K (a.edge .right t)).sub (K (a.edge .left t))).const_mul e)).const_mul
    (-(Real.sqrt q)⁻¹) |>.sub (hD.const_mul (chi q))
  have hval : -(Real.sqrt q)⁻¹ * (2 * W + (moment a w .left t + moment a w .right t) +
      e * (a.edge .right t - a.edge .left t)) - chi q * 0 =
      -(Real.sqrt q)⁻¹ * (2 * readA a w t W e) := by
    unfold readA
    ring
  rw [hval] at hlim
  refine hlim.congr fun ρ => ?_
  unfold HalfPath.forceMean
  simp only
  ring

/-- **The mean function determines `A`.** -/
theorem readA_unique (a : HalfPath) {q : ℝ} (hq : 0 < q) (w : Word) (b : ℝ) (t : ℝ≥0)
    {W e W' e' : ℝ} {C R : ℝ} (hR : 0 < R) (hC : 0 ≤ C)
    (hg : ∀ ρ : ℝ, R ≤ ρ → 0 < (a.g t (ρ * I)).im ∧ ‖a.g t (ρ * I) - ρ * I‖ ≤ C / ρ)
    (hD : Tendsto (fun ρ : ℝ => ρ * a.argDeriv t (ρ * I)) atTop (𝓝 0))
    (heq : ∀ᶠ ρ : ℝ in atTop,
      a.forceMean q w b t W e (ρ * I) = a.forceMean q w b t W' e' (ρ * I)) :
    readA a w t W e = readA a w t W' e' := by
  have h1 := forceMean_readout a q w b t W e hR hC hg hD
  have h2 := forceMean_readout a q w b t W' e' hR hC hg hD
  have h1' : Tendsto (fun ρ : ℝ => ρ * (a.forceMean q w b t W' e' (ρ * I) -
      (b - (Real.sqrt q)⁻¹ * (2 + tot w .left + tot w .right) * (π / 2))))
      atTop (𝓝 (-(Real.sqrt q)⁻¹ * (2 * readA a w t W e))) := by
    refine h1.congr' ?_
    filter_upwards [heq] with ρ hρ
    rw [hρ]
  have := tendsto_nhds_unique h1' h2
  have hc : (Real.sqrt q)⁻¹ ≠ 0 := inv_ne_zero (Real.sqrt_pos.2 hq).ne'
  have : (Real.sqrt q)⁻¹ * (2 * readA a w t W e) = (Real.sqrt q)⁻¹ * (2 * readA a w t W' e') := by
    linarith
  have := mul_left_cancel₀ hc this
  linarith

/-- **The mean function recovers the driver** ("subtraction recovers `W`"), for a fixed shift. -/
theorem driver_of_mean (a : HalfPath) {q : ℝ} (hq : 0 < q) (w : Word) (b : ℝ) (t : ℝ≥0)
    {W W' e : ℝ} {C R : ℝ} (hR : 0 < R) (hC : 0 ≤ C)
    (hg : ∀ ρ : ℝ, R ≤ ρ → 0 < (a.g t (ρ * I)).im ∧ ‖a.g t (ρ * I) - ρ * I‖ ≤ C / ρ)
    (hD : Tendsto (fun ρ : ℝ => ρ * a.argDeriv t (ρ * I)) atTop (𝓝 0))
    (heq : ∀ᶠ ρ : ℝ in atTop,
      a.forceMean q w b t W e (ρ * I) = a.forceMean q w b t W' e (ρ * I)) : W = W' := by
  have := readA_unique a hq w b t hR hC hg hD heq
  unfold readA at this
  linarith

/-- **The mean function recovers the shift** ("with `W` supplied recovers `n` on positive
capacities since `L < R`"). -/
theorem shift_of_mean (a : HalfPath) {q : ℝ} (hq : 0 < q) (w : Word) (b : ℝ) (t : ℝ≥0)
    {W e e' : ℝ} {C R : ℝ} (hR : 0 < R) (hC : 0 ≤ C)
    (hg : ∀ ρ : ℝ, R ≤ ρ → 0 < (a.g t (ρ * I)).im ∧ ‖a.g t (ρ * I) - ρ * I‖ ≤ C / ρ)
    (hD : Tendsto (fun ρ : ℝ => ρ * a.argDeriv t (ρ * I)) atTop (𝓝 0))
    (hLR : a.edge .left t < a.edge .right t)
    (heq : ∀ᶠ ρ : ℝ in atTop,
      a.forceMean q w b t W e (ρ * I) = a.forceMean q w b t W e' (ρ * I)) : e = e' := by
  have := readA_unique a hq w b t hR hC hg hD heq
  unfold readA at this
  have h : e * (a.edge .right t - a.edge .left t) = e' * (a.edge .right t - a.edge .left t) := by
    linarith
  exact mul_right_cancel₀ (sub_pos.2 hLR).ne' h

/-! ### Removing the integer: the Jacobi drift and Fatou (IG.tex 12400-12425) -/

/-- **The Jacobi drift is uniformly negative on `n ≥ 1`**: with `0 ≤ X ≤ 1`,
`0 < 2 + v ≤ p/2` at both launch weights and `|b| (R - L) ≤ p`, the drift
`(2+v_L-np) - (4+v_L+v_R) X + b (R-L) X (1-X)` is at most `-p/4`. -/
theorem jacobi_drift_neg {p vL vR b D X : ℝ} {n : ℤ} (hn : 1 ≤ n) (hp : 0 < p)
    (hL : 0 < 2 + vL ∧ 2 + vL ≤ p / 2) (hR : 0 < 2 + vR ∧ 2 + vR ≤ p / 2)
    (hX : 0 ≤ X ∧ X ≤ 1) (hD : 0 ≤ D) (hb : |b| * D ≤ p) :
    (2 + vL - n * p) - (4 + vL + vR) * X + b * D * X * (1 - X) ≤ -(p / 4) := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have h1 : (n : ℝ) * p ≥ p := by nlinarith
  have h2 : 0 ≤ (4 + vL + vR) * X := mul_nonneg (by linarith) hX.1
  have hXX : 0 ≤ X * (1 - X) ∧ X * (1 - X) ≤ 1 / 4 :=
    ⟨mul_nonneg hX.1 (by linarith), by nlinarith [sq_nonneg (X - 1 / 2)]⟩
  have h3 : b * D * X * (1 - X) ≤ p / 4 := by
    have hbD : b * D ≤ |b| * D := mul_le_mul_of_nonneg_right (le_abs_self b) hD
    have : b * D * X * (1 - X) = b * D * (X * (1 - X)) := by ring
    rw [this]
    calc b * D * (X * (1 - X)) ≤ |b| * D * (X * (1 - X)) :=
          mul_le_mul_of_nonneg_right hbD hXX.1
      _ ≤ p * (1 / 4) := mul_le_mul hb hXX.2 hXX.1 hp.le
      _ = p / 4 := by ring
  linarith

/-- **The reflected bound on `n ≤ -1`**: the drift is at least `p/4`. -/
theorem jacobi_drift_pos {p vL vR b D X : ℝ} {n : ℤ} (hn : n ≤ -1) (hp : 0 < p)
    (hL : 0 < 2 + vL ∧ 2 + vL ≤ p / 2) (hR : 0 < 2 + vR ∧ 2 + vR ≤ p / 2)
    (hX : 0 ≤ X ∧ X ≤ 1) (hD : 0 ≤ D) (hb : |b| * D ≤ p) :
    p / 4 ≤ (2 + vL - n * p) - (4 + vL + vR) * X + b * D * X * (1 - X) := by
  have hn' : (n : ℝ) ≤ -1 := by exact_mod_cast hn
  have h1 : -((n : ℝ) * p) ≥ p := by nlinarith
  have hXX : 0 ≤ X * (1 - X) ∧ X * (1 - X) ≤ 1 / 4 :=
    ⟨mul_nonneg hX.1 (by linarith), by nlinarith [sq_nonneg (X - 1 / 2)]⟩
  have h3 : -(p / 4) ≤ b * D * X * (1 - X) := by
    have hbD : -(|b| * D) ≤ b * D := by
      have := neg_abs_le b
      nlinarith
    have : b * D * X * (1 - X) = b * D * (X * (1 - X)) := by ring
    rw [this]
    have h4 : |b| * D * (X * (1 - X)) ≤ p / 4 := by
      calc |b| * D * (X * (1 - X)) ≤ p * (1 / 4) := mul_le_mul hb hXX.2 hXX.1 hp.le
        _ = p / 4 := by ring
    nlinarith [mul_le_mul_of_nonneg_right hbD hXX.1]
  -- `(2+vL-np)(1-X) - (2+vR+np) X ≥ p (1 - X) + (p/2) X ≥ p/2`
  have e : (2 + vL - n * p) - (4 + vL + vR) * X =
      (2 + vL - n * p) * (1 - X) + (-(2 + vR) - n * p) * X := by ring
  have h5 : p * (1 - X) ≤ (2 + vL - n * p) * (1 - X) :=
    mul_le_mul_of_nonneg_right (by linarith) (by linarith)
  have h6 : p / 2 * X ≤ (-(2 + vR) - n * p) * X :=
    mul_le_mul_of_nonneg_right (by linarith) hX.1
  nlinarith

/-- **Fatou excludes the event** ("Fatou excludes `n ≥ 1`"): if `∫_{A_k} Y_k ≤ K < ∞` for every
`k`, and on `A` eventually `ω ∈ A_k` with `Y_k(ω) → ∞`, then `A` is null. -/
theorem fatou_null {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) {A : Set Ω}
    (hAm : MeasurableSet A) {Ak : ℕ → Set Ω} (hAkm : ∀ k, MeasurableSet (Ak k))
    {Y : ℕ → Ω → ℝ≥0∞} (hY : ∀ k, Measurable (Y k)) {K : ℝ≥0∞} (hK : K < ⊤)
    (hint : ∀ k, ∫⁻ ω in Ak k, Y k ω ∂P ≤ K)
    (hev : ∀ᵐ ω ∂P, ω ∈ A → (∀ᶠ k in atTop, ω ∈ Ak k) ∧
      Tendsto (fun k => Y k ω) atTop (𝓝 ⊤)) : P A = 0 := by
  set f : ℕ → Ω → ℝ≥0∞ := fun k => (Ak k).indicator (Y k) with hf
  have hfm : ∀ k, Measurable (f k) := fun k => (hY k).indicator (hAkm k)
  have hfat := lintegral_liminf_le (μ := P) (u := atTop) hfm
  have hle : ∫⁻ ω, liminf (fun k => f k ω) atTop ∂P ≤ K := by
    refine hfat.trans (liminf_le_of_frequently_le' (Frequently.of_forall fun k => ?_))
    rw [hf, lintegral_indicator (hAkm k)]
    exact hint k
  have htop : ∀ᵐ ω ∂P, A.indicator (fun _ => (⊤ : ℝ≥0∞)) ω ≤ liminf (fun k => f k ω) atTop := by
    filter_upwards [hev] with ω hω
    by_cases hA : ω ∈ A
    · rw [indicator_of_mem hA]
      obtain ⟨h1, h2⟩ := hω hA
      have hfe : (fun k => f k ω) =ᶠ[atTop] fun k => Y k ω := by
        filter_upwards [h1] with k hk
        simp only [hf, indicator_of_mem hk]
      rw [liminf_congr hfe, h2.liminf_eq]
    · rw [indicator_of_notMem hA]
      exact zero_le
  have h3 : ⊤ * P A ≤ K := by
    calc ⊤ * P A = ∫⁻ ω, A.indicator (fun _ => (⊤ : ℝ≥0∞)) ω ∂P := by
          rw [lintegral_indicator_const hAm]
      _ ≤ ∫⁻ ω, liminf (fun k => f k ω) atTop ∂P := lintegral_mono_ae htop
      _ ≤ K := hle
  by_contra h
  rw [ENNReal.top_mul h] at h3
  exact absurd (lt_of_le_of_lt h3 hK) (lt_irrefl _)

/-! ### From the formula on tests to the mean function -/

/-- A test on `H` from a smooth bump whose closed ball lies in `H`. -/
def bumpTest {z : ℂ} (bm : ContDiffBump z) (h : Metric.closedBall z bm.rOut ⊆ H) : HTest where
  toFun := bm
  contDiff' := bm.contDiff
  hasCompactSupport' := bm.hasCompactSupport
  tsupport_subset' := by rw [bm.tsupport_eq]; exact h

theorem bumpTest_apply {z : ℂ} (bm : ContDiffBump z) (h : Metric.closedBall z bm.rOut ⊆ H)
    (y : ℂ) : bumpTest bm h y = bm y := rfl

theorem sep_aux {O : Set ℂ} (hO : IsOpen O) (hOH : O ⊆ H) {D1 D2 : ℂ → ℝ}
    (h1 : ContinuousOn D1 O) (h2 : ContinuousOn D2 O)
    (h : ∀ φ : HTest, tsupport φ ⊆ O → ∫ z, D1 z * φ z = ∫ z, D2 z * φ z)
    {z0 : ℂ} (hz0 : z0 ∈ O) : ¬ D2 z0 < D1 z0 := by
  intro hlt
  have hd : ContinuousOn (fun z => D1 z - D2 z) O := h1.sub h2
  have hev : ∀ᶠ z in 𝓝 z0, z ∈ O ∧ 0 < D1 z - D2 z :=
    Filter.Eventually.and (hO.mem_nhds hz0) ((hd.continuousAt (hO.mem_nhds hz0)).eventually
      (lt_mem_nhds (sub_pos.2 hlt)))
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.1 hev
  let bm : ContDiffBump z0 := ⟨r / 4, r / 2, by positivity, by linarith⟩
  have hcb : Metric.closedBall z0 bm.rOut ⊆ Metric.ball z0 r :=
    Metric.closedBall_subset_ball (by show r / 2 < r; linarith)
  have hsO : Metric.closedBall z0 bm.rOut ⊆ O := fun y hy => (hball y (hcb hy)).1
  set φ := bumpTest bm (hsO.trans hOH) with hφ
  have hts : tsupport φ ⊆ O := by
    show tsupport (bm : ℂ → ℝ) ⊆ O
    rw [bm.tsupport_eq]
    exact hsO
  have hcm : ∀ D : ℂ → ℝ, ContinuousOn D O → Continuous fun z => D z * φ z := fun D hD =>
    by
      have := IGBlueprint.Lib.N76_1.continuous_mul_of_tsupport hO (φ.contDiff.continuous) hD hts
      simpa [mul_comm] using this
  have hcs : ∀ D : ℂ → ℝ, HasCompactSupport fun z => D z * φ z := fun D =>
    φ.hasCompactSupport.mul_left
  have hpos : 0 < ∫ z, (D1 z - D2 z) * φ z := by
    refine Continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero (x := z0) ?_ ?_ ?_ ?_
    · have := (hcm _ hd)
      exact this
    · exact φ.hasCompactSupport.mul_left
    · intro y
      by_cases hy : y ∈ Metric.ball z0 r
      · exact mul_nonneg (hball y hy).2.le (by rw [hφ, bumpTest_apply]; exact bm.nonneg)
      · have : φ y = 0 := by
          rw [hφ, bumpTest_apply]
          refine bm.zero_of_le_dist ?_
          rw [Metric.mem_ball, not_lt] at hy
          show r / 2 ≤ dist y z0
          linarith
        simp [this]
    · rw [hφ, bumpTest_apply, bm.one_of_mem_closedBall (Metric.mem_closedBall_self
        (by show (0 : ℝ) ≤ r / 4; positivity)), mul_one]
      exact (sub_pos.2 hlt).ne'
  have hi1 := (hcm D1 h1).integrable_of_hasCompactSupport (μ := volume) (hcs D1)
  have hi2 := (hcm D2 h2).integrable_of_hasCompactSupport (μ := volume) (hcs D2)
  have hsub := integral_sub hi1 hi2
  simp only [← sub_mul] at hsub
  have heq := h φ hts
  have : ∫ z, (D1 z - D2 z) * φ z = 0 := by
    refine hsub.trans ?_
    simp only [sub_eq_zero]
    exact heq
  rw [this] at hpos
  exact lt_irrefl _ hpos

/-- **Tests separate continuous densities** on an open subset of `H`. -/
theorem eqOn_of_tests {O : Set ℂ} (hO : IsOpen O) (hOH : O ⊆ H) {D1 D2 : ℂ → ℝ}
    (h1 : ContinuousOn D1 O) (h2 : ContinuousOn D2 O)
    (h : ∀ φ : HTest, tsupport φ ⊆ O → ∫ z, D1 z * φ z = ∫ z, D2 z * φ z) : EqOn D1 D2 O :=
  fun z hz => le_antisymm (not_lt.1 (sep_aux hO hOH h1 h2 h hz))
    (not_lt.1 (sep_aux hO hOH h2 h1 (fun φ hφ => (h φ hφ).symm) hz))

/-- Two formulas for the same mean give the same mean function on an open part of the
exterior where both are continuous. -/
theorem forceMean_eq_of_formula (a : HalfPath) (q : ℝ) (w : Word) (b : ℝ) (t : ℝ≥0)
    {W e W' e' : ℝ} {m : HTest → ℝ} (hf1 : a.formula q w b t W e m)
    (hf2 : a.formula q w b t W' e' m) {O : Set ℂ} (hO : IsOpen O) (hOE : O ⊆ a.exterior t)
    (hc1 : ContinuousOn (a.forceMean q w b t W e) O)
    (hc2 : ContinuousOn (a.forceMean q w b t W' e') O) :
    EqOn (a.forceMean q w b t W e) (a.forceMean q w b t W' e') O :=
  eqOn_of_tests hO (hOE.trans diff_subset) hc1 hc2 fun φ hφ => by
    have hs : a.survives φ t := hφ.trans hOE
    rw [← hf1.2 φ hs, ← hf2.2 φ hs]

/-- **The formula recovers the driver.** -/
theorem driver_of_formula (a : HalfPath) {q : ℝ} (hq : 0 < q) (w : Word) (b : ℝ) (t : ℝ≥0)
    {W W' e : ℝ} {m : HTest → ℝ} (hf1 : a.formula q w b t W e m)
    (hf2 : a.formula q w b t W' e m) {O : Set ℂ} (hO : IsOpen O) (hOE : O ⊆ a.exterior t)
    (hc1 : ContinuousOn (a.forceMean q w b t W e) O)
    (hc2 : ContinuousOn (a.forceMean q w b t W' e) O)
    (hIO : ∀ᶠ ρ : ℝ in atTop, (ρ : ℂ) * I ∈ O) {C R : ℝ} (hR : 0 < R) (hC : 0 ≤ C)
    (hg : ∀ ρ : ℝ, R ≤ ρ → 0 < (a.g t (ρ * I)).im ∧ ‖a.g t (ρ * I) - ρ * I‖ ≤ C / ρ)
    (hD : Tendsto (fun ρ : ℝ => ρ * a.argDeriv t (ρ * I)) atTop (𝓝 0)) : W = W' := by
  have hE := forceMean_eq_of_formula a q w b t hf1 hf2 hO hOE hc1 hc2
  refine driver_of_mean (e := e) a hq w b t hR hC hg hD ?_
  filter_upwards [hIO] with ρ hρ
  exact hE hρ

/-- **The formula recovers the shift** where `L < R`. -/
theorem shift_of_formula (a : HalfPath) {q : ℝ} (hq : 0 < q) (w : Word) (b : ℝ) (t : ℝ≥0)
    {W e e' : ℝ} {m : HTest → ℝ} (hf1 : a.formula q w b t W e m)
    (hf2 : a.formula q w b t W e' m) {O : Set ℂ} (hO : IsOpen O) (hOE : O ⊆ a.exterior t)
    (hc1 : ContinuousOn (a.forceMean q w b t W e) O)
    (hc2 : ContinuousOn (a.forceMean q w b t W e') O)
    (hIO : ∀ᶠ ρ : ℝ in atTop, (ρ : ℂ) * I ∈ O) {C R : ℝ} (hR : 0 < R) (hC : 0 ≤ C)
    (hg : ∀ ρ : ℝ, R ≤ ρ → 0 < (a.g t (ρ * I)).im ∧ ‖a.g t (ρ * I) - ρ * I‖ ≤ C / ρ)
    (hD : Tendsto (fun ρ : ℝ => ρ * a.argDeriv t (ρ * I)) atTop (𝓝 0))
    (hLR : a.edge .left t < a.edge .right t) : e = e' := by
  have hE := forceMean_eq_of_formula a q w b t hf1 hf2 hO hOE hc1 hc2
  refine shift_of_mean (W := W) a hq w b t hR hC hg hD hLR ?_
  filter_upwards [hIO] with ρ hρ
  exact hE hρ

end IGBlueprint.Lib.N29_4
