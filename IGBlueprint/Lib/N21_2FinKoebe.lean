import IGBlueprint.Lib.N21_2FinChart
import IGBlueprint.Lib.N21_2FinRestart
import IGBlueprint.Lib.KoebeScaling

/-! # Node 21.2: the exterior mean varies slowly, uniformly in time

On a ball inside the exterior domain the exterior mean is the real part of a holomorphic function
whose derivative on the half ball is bounded by a constant of the seed over the radius. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N21_2Fin

/-- A univalent function which omits a value has a small derivative. -/
theorem omit_bound {f : ℂ → ℂ} {a v : ℂ} {d : ℝ} (hd : 0 < d) (hf : DifferentiableOn ℂ f (ball a d))
    (hi : InjOn f (ball a d)) (hv : v ∉ f '' ball a d) : ‖deriv f a‖ ≤ 4 / d * ‖f a - v‖ := by
  have h1 := KoebeScaling.ball_subset_image_quarter_disk hd hf hi
  have h2 : v ∉ ball (f a) (d * ‖deriv f a‖ / 4) := fun h => hv (h1 h)
  rw [mem_ball, not_lt, dist_comm, dist_eq_norm] at h2
  rw [div_mul_eq_mul_div, le_div_iff₀ hd]
  linarith

/-- The second derivative of a univalent function is bounded by the first. -/
theorem second_bound {f : ℂ → ℂ} {a : ℂ} {d : ℝ} (hd : 0 < d) (hf : DifferentiableOn ℂ f (ball a d))
    (hi : InjOn f (ball a d)) : ‖deriv (deriv f) a‖ ≤ 4 / d * ‖deriv f a‖ := by
  have hd' : (d : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hd.ne'
  have hfa : deriv f a ≠ 0 := QuantumZipper.CA.deriv_ne_zero_of_injOn isOpen_ball hf hi (mem_ball_self hd)
  have hm : ∀ w ∈ ball (0 : ℂ) 1, a + d * w ∈ ball a d := fun w hw => by
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_of_nonneg hd.le]
    have := mem_ball_zero_iff.1 hw
    nlinarith
  let g : ℂ → ℂ := fun w => (f (a + d * w) - f a) / (d * deriv f a)
  have hgd : ∀ w ∈ ball (0 : ℂ) 1, HasDerivAt g (deriv f (a + d * w) / deriv f a) w := fun w hw => by
    have h1 : HasDerivAt f (deriv f (a + d * w)) (a + d * w) :=
      (hf.differentiableAt (isOpen_ball.mem_nhds (hm w hw))).hasDerivAt
    have h2 : HasDerivAt (fun w : ℂ => a + d * w) d w := by
      simpa using ((hasDerivAt_id w).const_mul (d : ℂ)).const_add a
    have h3 := ((h1.comp w h2).sub_const (f a)).div_const (d * deriv f a)
    convert! h3 using 1
    field_simp
  have hgi : InjOn g (ball 0 1) := fun w hw w' hw' h => by
    have h1 : f (a + d * w) - f a = f (a + d * w') - f a := div_left_injective₀ (mul_ne_zero hd' hfa) h
    exact mul_left_cancel₀ hd' (add_left_cancel (hi (hm w hw) (hm w' hw') (sub_left_injective h1)))
  have hs := KoebeBieberbach.secondCoeffBound_of_exterior KoebeAreaBound.norm_first_exterior_coefficient_le_one g
    (fun w hw => (hgd w hw).differentiableAt.differentiableWithinAt) hgi (by simp [g])
    (by rw [(hgd 0 (mem_ball_self one_pos)).deriv, mul_zero, add_zero, div_self hfa])
  have h4 : deriv (deriv g) 0 = d * deriv (deriv f) a / deriv f a := by
    have h5 : deriv g =ᶠ[𝓝 0] fun w => deriv f (a + d * w) / deriv f a := by
      filter_upwards [isOpen_ball.mem_nhds (mem_ball_self (one_pos : (0 : ℝ) < 1))] with w hw
      exact (hgd w hw).deriv
    rw [h5.deriv_eq]
    have h6 : HasDerivAt (deriv f) (deriv (deriv f) a) (a + d * 0) := by
      rw [mul_zero, add_zero]
      exact ((hf.deriv isOpen_ball).differentiableAt (isOpen_ball.mem_nhds (mem_ball_self hd))).hasDerivAt
    have h2 : HasDerivAt (fun w : ℂ => a + d * w) d 0 := by
      simpa using ((hasDerivAt_id (0 : ℂ)).const_mul (d : ℂ)).const_add a
    have h7 : HasDerivAt (fun w : ℂ => deriv f (a + d * w) / deriv f a) (deriv (deriv f) a * d / deriv f a) 0 :=
      HasDerivAt.div_const (HasDerivAt.comp (h₂ := deriv f) (h := fun w : ℂ => a + d * w) 0 h6 h2) (deriv f a)
    rw [h7.deriv, mul_comm]
  rw [h4, norm_div, norm_mul, Complex.norm_real, Real.norm_of_nonneg hd.le, div_le_iff₀ (norm_pos_iff.2 hfa)] at hs
  rw [div_mul_eq_mul_div, le_div_iff₀ hd]
  linarith

/-- The derivative of a logarithm. -/
theorem log_deriv {G g : ℂ → ℂ} {w g' : ℂ} (hG : DifferentiableAt ℂ G w) (he : ∀ᶠ x in 𝓝 w, Complex.exp (G x) = g x)
    (hg : HasDerivAt g g' w) : HasDerivAt G (g' / g w) w := by
  have h1 : HasDerivAt (fun x => Complex.exp (G x)) (Complex.exp (G w) * deriv G w) w := hG.hasDerivAt.cexp
  have h2 := (hg.congr_of_eventuallyEq he).unique h1
  have h3 : g w = Complex.exp (G w) := he.self_of_nhds.symm
  rw [h2, h3, mul_div_cancel_left₀ _ (Complex.exp_ne_zero _)]
  exact hG.hasDerivAt

theorem injOn_jCoord {e : PlaneRay} (he : e.generated) (s : ℝ) : InjOn (e.jCoord s) (e.exterior s) :=
  fun x hx y hy h => by rw [← N21_3.chart_jCoord (rd he s) hx, h, N21_3.chart_jCoord (rd he s) hy]

theorem zero_notMem_exterior (e : PlaneRay) (s : ℝ) : (0 : ℂ) ∉ e.exterior s :=
  fun h => (connectedComponentIn_subset _ _ h) (mem_image_of_mem pt (mem_insert 0 _))

/-- The harmonic mean of a reciprocal word. -/
theorem harmonic_recip (w v ρ q C : ℝ) (z : ℂ) : (CircleWord.reciprocal w v ρ).harmonic q C z =
    C - (w + ρ * v / 2) / Real.sqrt q - 2 / Real.sqrt q * (1 - z * cis (-w)).arg -
      ρ / Real.sqrt q * (1 - z * cis (-v)).arg := by
  show C - (w + (∑ i : (N20_1R.a1 w v ρ 1).Idx, _) / 2) / Real.sqrt q - 2 / Real.sqrt q * (1 - z * cis (-w)).arg -
    ∑ i : (N20_1R.a1 w v ρ 1).Idx, _ = _
  rw [N20_1R.sum_eq, N20_1R.sum_eq]
  rfl

/-- The logarithm of the distance to a boundary point. -/
theorem arg_deriv {f : ℂ → ℂ} {w f' : ℂ} (hf : HasDerivAt f f' w) (h1 : ‖f w‖ < 1) (x : ℝ) :
    HasDerivAt (fun z => Complex.log (1 - f z * cis x)) (-(f' * cis x) / (1 - f w * cis x)) w := by
  refine ((hf.mul_const (cis x)).const_sub 1).clog ?_
  refine Or.inl ?_
  have h2 : ‖f w * cis x‖ < 1 := by rw [norm_mul, show ‖cis x‖ = 1 from Complex.norm_exp_ofReal_mul_I x, mul_one]; exact h1
  have h3 := (abs_le.1 (Complex.abs_re_le_norm (f w * cis x))).2
  rw [Complex.sub_re, Complex.one_re]
  linarith

theorem arg_bound {f : ℂ → ℂ} {a : ℂ} {d : ℝ} (hd : 0 < d) (hf : DifferentiableOn ℂ f (ball a d))
    (hi : InjOn f (ball a d)) (h1 : ∀ z ∈ ball a d, ‖f z‖ < 1) (x : ℝ) :
    ‖-(deriv f a * cis x) / (1 - f a * cis x)‖ ≤ 4 / d := by
  have hc : ‖cis x‖ = 1 := Complex.norm_exp_ofReal_mul_I x
  have hc' : cis x * cis (-x) = 1 := by unfold cis; rw [← Complex.exp_add]; simp
  have h2 := omit_bound hd hf hi (v := cis (-x)) (by
    rintro ⟨z, hz, h⟩
    have := h1 z hz
    rw [h, show ‖cis (-x)‖ = 1 from Complex.norm_exp_ofReal_mul_I _] at this
    exact lt_irrefl _ this)
  have h3 : ‖1 - f a * cis x‖ = ‖f a - cis (-x)‖ := by
    have : 1 - f a * cis x = -(cis x * (f a - cis (-x))) := by rw [mul_sub, hc']; ring
    rw [this, norm_neg, norm_mul, hc, one_mul]
  have h4 : 0 < ‖f a - cis (-x)‖ := by
    refine norm_pos_iff.2 fun h => ?_
    have := h1 a (mem_ball_self hd)
    rw [sub_eq_zero.1 h, show ‖cis (-x)‖ = 1 from Complex.norm_exp_ofReal_mul_I _] at this
    exact lt_irrefl _ this
  rw [norm_div, norm_neg, norm_mul, hc, mul_one, h3, div_le_iff₀ h4]
  exact h2

/-- The constant of the seed. -/
def lipA (p : Seed) : ℝ := (2 / Real.sqrt p.q) * 8 + |p.ρ / Real.sqrt p.q| * 8 + (|p.a| + |p.b|) * 10 + |p.σ| * 12

theorem lipA_nonneg (p : Seed) : 0 ≤ lipA p := by unfold lipA; positivity

/-- **The exterior mean is the real part of a holomorphic function with a uniform derivative bound.** -/
theorem extMean_ball {e : PlaneRay} (he : e.generated) (p : Seed) {u : ℝ} {z : ℂ} {d : ℝ} (hd : 0 < d)
    (hB : ball z d ⊆ e.exterior u) : ∃ Φ Φ' : ℂ → ℂ, (∀ w ∈ ball z d, HasDerivAt Φ (Φ' w) w) ∧
      (∀ w ∈ ball z d, e.extMean p u w = (Φ w).re) ∧ ∀ w ∈ ball z (d / 2), ‖Φ' w‖ ≤ lipA p / d := by
  have hO : IsOpen (e.exterior u) := isOpen_exterior he u
  have hexp : (Real.exp u : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (Real.exp_pos u).ne'
  set jc := e.jCoord u with hjc
  have hJd : DifferentiableOn ℂ jc (e.exterior u) := N21_3.differentiableOn_jCoord (rd he u)
  have hJi : InjOn jc (e.exterior u) := injOn_jCoord he u
  have hJm : ∀ w ∈ e.exterior u, ‖jc w‖ < 1 ∧ jc w ≠ 0 := fun w hw =>
    ⟨mem_ball_zero_iff.1 (N21_3.jCoord_mem (rd he u) hw).1, (N21_3.jCoord_mem (rd he u) hw).2⟩
  have hJ' : ∀ w ∈ e.exterior u, HasDerivAt jc (deriv jc w) w := fun w hw =>
    (hJd.differentiableAt (hO.mem_nhds hw)).hasDerivAt
  have hJ'' : ∀ w ∈ e.exterior u, HasDerivAt (deriv jc) (deriv (deriv jc) w) w := fun w hw =>
    ((hJd.deriv hO).differentiableAt (hO.mem_nhds hw)).hasDerivAt
  have hJ0 : ∀ w ∈ e.exterior u, deriv jc w ≠ 0 := fun w hw =>
    QuantumZipper.CA.deriv_ne_zero_of_injOn hO hJd hJi hw
  have hne : ∀ w ∈ e.exterior u, w ≠ 0 := fun w hw h => zero_notMem_exterior e u (h ▸ hw)
  obtain ⟨hQd, -, hQe⟩ := N21_3.extLog_Q_spec (rd he u)
  obtain ⟨hLd, -, hLe⟩ := N21_3.extLog_L_spec (rd he u)
  replace hQe : ∀ z ∈ e.exterior u, Complex.exp (e.extLog u (fun x => x * e.jCoord u x / Real.exp u) z) =
    z * jc z / Real.exp u := hQe
  replace hLe : ∀ z ∈ e.exterior u, Complex.exp (e.extLog u (fun x => -x ^ 2 * deriv (e.jCoord u) x / Real.exp u) z) =
    -z ^ 2 * deriv jc z / Real.exp u := hLe
  set Q := e.extLog u (fun x => x * e.jCoord u x / Real.exp u) with hQ
  set L := e.extLog u (fun x => -x ^ 2 * deriv (e.jCoord u) x / Real.exp u) with hL
  have hQ' : ∀ w ∈ e.exterior u, HasDerivAt Q (1 / w + deriv jc w / jc w) w := fun w hw => by
    have h1 : HasDerivAt (fun x => x * jc x / Real.exp u) ((1 * jc w + w * deriv jc w) / Real.exp u) w :=
      ((hasDerivAt_id w).mul (hJ' w hw)).div_const _
    have h2 := log_deriv (hQd.differentiableAt (hO.mem_nhds hw)) (eventually_of_mem (hO.mem_nhds hw) hQe) h1
    convert! h2 using 1
    have := hne w hw; have := (hJm w hw).2
    field_simp
  have hL' : ∀ w ∈ e.exterior u, HasDerivAt L (2 / w + deriv (deriv jc) w / deriv jc w) w := fun w hw => by
    have h0 : HasDerivAt (fun x : ℂ => -x ^ 2) (-(2 * w)) w := by
      have h := (hasDerivAt_pow 2 w).neg
      simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one] at h
      exact h
    have h1 : HasDerivAt (fun x => -x ^ 2 * deriv jc x / Real.exp u)
        ((-(2 * w) * deriv jc w + -w ^ 2 * deriv (deriv jc) w) / Real.exp u) w :=
      (h0.mul (hJ'' w hw)).div_const _
    have h2 := log_deriv (hLd.differentiableAt (hO.mem_nhds hw)) (eventually_of_mem (hO.mem_nhds hw) hLe) h1
    convert! h2 using 1
    have := hne w hw; have := hJ0 w hw
    field_simp
    ring
  let α := -(-e.U u)
  let β := -(-e.V u)
  let c₁ : ℝ := 2 / Real.sqrt p.q
  let c₂ : ℝ := p.ρ / Real.sqrt p.q
  let c₀ : ℝ := p.C - (-e.U u + p.ρ * (-e.V u) / 2) / Real.sqrt p.q + p.b * u - π * p.σ
  refine ⟨fun w => c₀ + c₁ * Complex.I * Complex.log (1 - jc w * cis α) + c₂ * Complex.I * Complex.log (1 - jc w * cis β)
      - p.a * Complex.I * Q w + p.σ * Complex.I * L w + p.b * Q w,
    fun w => c₁ * Complex.I * (-(deriv jc w * cis α) / (1 - jc w * cis α)) + c₂ * Complex.I * (-(deriv jc w * cis β) / (1 - jc w * cis β))
      - p.a * Complex.I * (1 / w + deriv jc w / jc w) + p.σ * Complex.I * (2 / w + deriv (deriv jc) w / deriv jc w)
      + p.b * (1 / w + deriv jc w / jc w), fun w hw => ?_, fun w hw => ?_, fun w hw => ?_⟩
  · have h1 := hB hw
    exact (((((arg_deriv (hJ' w h1) (hJm w h1).1 α).const_mul (c₁ * Complex.I)).const_add (c₀ : ℂ)).add
      ((arg_deriv (hJ' w h1) (hJm w h1).1 β).const_mul (c₂ * Complex.I))).sub ((hQ' w h1).const_mul (p.a * Complex.I))).add
      ((hL' w h1).const_mul (p.σ * Complex.I)) |>.add ((hQ' w h1).const_mul (p.b : ℂ))
  · show (CircleWord.reciprocal (-e.U u) (-e.V u) p.ρ).harmonic p.q p.C (jc w) +
      (p.a * (Q w).im - p.σ * (L w).im + p.b * (Q w).re + p.b * u - π * p.σ) = _
    rw [harmonic_recip, ← Complex.log_im, ← Complex.log_im]
    simp only [Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, Complex.mul_im, α, β, c₀, c₁, c₂]
    ring
  · have hw' : w ∈ ball z d := ball_subset_ball (by linarith) hw
    have h1 := hB hw'
    have hd2 : 0 < d / 2 := by linarith
    have hsub : ball w (d / 2) ⊆ ball z d := fun x hx => by
      rw [mem_ball] at hx hw ⊢
      linarith [dist_triangle x w z]
    have hBw := hsub.trans hB
    have hwn : d / 2 ≤ ‖w‖ := by
      by_contra h
      push Not at h
      exact zero_notMem_exterior e u (hBw (by rwa [mem_ball, dist_comm, dist_zero_right]))
    have hwp : 0 < ‖w‖ := hd2.trans_le hwn
    have b1 : ∀ x : ℝ, ‖-(deriv jc w * cis x) / (1 - jc w * cis x)‖ ≤ 8 / d := fun x => by
      refine (arg_bound hd2 (hJd.mono hBw) (hJi.mono hBw) (fun y hy => (hJm y (hBw hy)).1) x).trans (le_of_eq ?_)
      field_simp; ring
    have b2 : ‖deriv jc w / jc w‖ ≤ 8 / d := by
      have h2 := omit_bound hd2 (hJd.mono hBw) (hJi.mono hBw) (v := 0) (by
        rintro ⟨y, hy, h⟩; exact (hJm y (hBw hy)).2 h)
      rw [sub_zero] at h2
      rw [norm_div, div_le_iff₀ (norm_pos_iff.2 (hJm w h1).2)]
      refine h2.trans (le_of_eq ?_)
      field_simp; ring
    have b3 : ‖deriv (deriv jc) w / deriv jc w‖ ≤ 8 / d := by
      have h2 := second_bound hd2 (hJd.mono hBw) (hJi.mono hBw)
      rw [norm_div, div_le_iff₀ (norm_pos_iff.2 (hJ0 w h1))]
      refine h2.trans (le_of_eq ?_)
      field_simp; ring
    have b4 : ‖1 / w‖ ≤ 2 / d := by
      rw [norm_div, norm_one, div_le_div_iff₀ hwp hd]; linarith
    have b5 : ‖2 / w‖ ≤ 4 / d := by
      rw [norm_div, show ‖(2 : ℂ)‖ = 2 by norm_num, div_le_div_iff₀ hwp hd]; linarith
    have b6 : ‖1 / w + deriv jc w / jc w‖ ≤ 10 / d :=
      (norm_add_le _ _).trans ((add_le_add b4 b2).trans (le_of_eq (by ring)))
    have b7 : ‖2 / w + deriv (deriv jc) w / deriv jc w‖ ≤ 12 / d :=
      (norm_add_le _ _).trans ((add_le_add b5 b3).trans (le_of_eq (by ring)))
    have nI : ∀ (x : ℝ) (y : ℂ), ‖(x : ℂ) * Complex.I * y‖ = |x| * ‖y‖ := fun x y => by
      rw [norm_mul, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
    have nR : ∀ (x : ℝ) (y : ℂ), ‖(x : ℂ) * y‖ = |x| * ‖y‖ := fun x y => by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    refine (norm_add_le _ _).trans ?_
    refine (add_le_add (norm_add_le _ _) le_rfl).trans ?_
    refine (add_le_add (add_le_add (norm_sub_le _ _) le_rfl) le_rfl).trans ?_
    refine (add_le_add (add_le_add (add_le_add (norm_add_le _ _) le_rfl) le_rfl) le_rfl).trans ?_
    rw [nI, nI, nI, nI, nR]
    have hc₁ : |c₁| = 2 / Real.sqrt p.q := abs_of_nonneg (by positivity)
    have t1 := mul_le_mul_of_nonneg_left (b1 α) (abs_nonneg c₁)
    have t2 := mul_le_mul_of_nonneg_left (b1 β) (abs_nonneg c₂)
    have t3 := mul_le_mul_of_nonneg_left b6 (abs_nonneg p.a)
    have t4 := mul_le_mul_of_nonneg_left b7 (abs_nonneg p.σ)
    have t5 := mul_le_mul_of_nonneg_left b6 (abs_nonneg p.b)
    refine (add_le_add (add_le_add (add_le_add (add_le_add t1 t2) t3) t4) t5).trans (le_of_eq ?_)
    rw [hc₁]
    show _ = ((2 / Real.sqrt p.q) * 8 + |c₂| * 8 + (|p.a| + |p.b|) * 10 + |p.σ| * 12) / d
    ring

/-- **The exterior mean is Lipschitz on half balls, uniformly in time.** -/
theorem extMean_lip {e : PlaneRay} (he : e.generated) (p : Seed) {u : ℝ} {z : ℂ} {d : ℝ} (hd : 0 < d)
    (hB : ball z d ⊆ e.exterior u) {w w' : ℂ} (hw : w ∈ ball z (d / 2)) (hw' : w' ∈ ball z (d / 2)) :
    |e.extMean p u w - e.extMean p u w'| ≤ lipA p / d * ‖w - w'‖ := by
  obtain ⟨Φ, Φ', h1, h2, h3⟩ := extMean_ball he p hd hB
  have hs : ball z (d / 2) ⊆ ball z d := ball_subset_ball (by linarith)
  have h4 := (convex_ball z (d / 2)).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun x hx => (h1 x (hs hx)).hasDerivWithinAt) h3 hw' hw
  rw [h2 w (hs hw), h2 w' (hs hw'), ← Complex.sub_re]
  exact (Complex.abs_re_le_norm _).trans h4

/-- The exterior mean is harmonic. -/
theorem extMean_harmonic {e : PlaneRay} (he : e.generated) (p : Seed) (u : ℝ) : Harmonic (e.exterior u) (e.extMean p u) := by
  intro z hz
  obtain ⟨d, hd, hB⟩ := Metric.isOpen_iff.1 (isOpen_exterior he u) z hz
  obtain ⟨Φ, Φ', h1, h2, -⟩ := extMean_ball he p hd hB
  have h3 : AnalyticAt ℂ Φ z := DifferentiableOn.analyticAt (s := ball z d)
    (fun x hx => (h1 x hx).differentiableAt.differentiableWithinAt) (ball_mem_nhds z hd)
  have h4 : e.extMean p u =ᶠ[𝓝 z] fun w => (Φ w).re := eventually_of_mem (ball_mem_nhds z hd) h2
  exact (InnerProductSpace.harmonicAt_congr_nhds h4).2 h3.harmonicAt_re

end IGBlueprint.Lib.N21_2Fin
