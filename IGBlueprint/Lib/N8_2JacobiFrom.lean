import InteractingSLE.Spec.Supplement.Aux4EntranceMoments

/-!
# Node 8.2, D1: Jacobi diffusions started ever earlier forget their start

A mark that tends to the launch makes the angle of the two nearest marks a Jacobi diffusion started
at a logarithmic time tending to `-∞`. `IsJacobiFrom w₀` is the polynomial martingale problem of
Leo's `Sec2.Jacobi.IsJacobiMP` asked only after the time `w₀`, with an arbitrary start.

* `IsJacobiFrom.momF_sub`: the moment system after `w₀` (Leo's `IsJacobiMP.momF_sub`, whose proof
  uses the martingale property only at the two times involved);
* `tendsto_moment`: the one-time moments tend to the beta moments when `w₀ → -∞`;
* `tendsto_prodPow`: every mixed moment tends to that of the stationary solution.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology Real
open InteractingSLE.Sec2.Jacobi InteractingSLE.Supp12.Aux4

namespace IGBlueprint.Lib.N8_2JacobiFrom

variable {Ω : Type*} [MeasurableSpace Ω]

/-- The Jacobi martingale problem after the time `w₀`. -/
structure IsJacobiFrom (κ a b : ℝ) (P : Measure Ω) (U : ℝ → Ω → ℝ) (w₀ : ℝ) : Prop where
  mem_Icc : ∀ u ω, U u ω ∈ Icc (0 : ℝ) 1
  continuous : ∀ ω, Continuous fun u => U u ω
  measurable : ∀ u, Measurable (U u)
  mart : ∀ (m : ℕ) (s : Fin m → ℝ) (k : Fin m → ℕ) (n : ℕ) (w v : ℝ), w₀ ≤ w →
    (∀ i, w₀ ≤ s i ∧ s i ≤ w) → w ≤ v →
      ∫ ω, prodPow U s k ω *
        (U v ω ^ n - U w ω ^ n - ∫ x in w..v, gen κ a b (fun y => y ^ n) (U x ω)) ∂P = 0

/-- A solution on the whole line is a solution after every time. -/
theorem of_isJacobiMP {κ a b : ℝ} {P : Measure Ω} {U : ℝ → Ω → ℝ} (h : IsJacobiMP κ a b P U)
    (w₀ : ℝ) : IsJacobiFrom κ a b P U w₀ :=
  ⟨h.1, h.2.1, h.2.2.1, fun m s k n w v _ hs hv => h.2.2.2 m s k n w v (fun i => (hs i).2) hv⟩

variable {κ a b w₀ : ℝ} {P : Measure Ω} {U : ℝ → Ω → ℝ}

theorem IsJacobiFrom.pow_mem (hU : IsJacobiFrom κ a b P U w₀) (u : ℝ) (ω : Ω) (n : ℕ) :
    U u ω ^ n ∈ Icc (0 : ℝ) 1 :=
  ⟨pow_nonneg (hU.mem_Icc u ω).1 n, pow_le_one₀ (hU.mem_Icc u ω).1 (hU.mem_Icc u ω).2⟩

theorem IsJacobiFrom.prod_mem (hU : IsJacobiFrom κ a b P U w₀) {m : ℕ} (s : Fin m → ℝ)
    (k : Fin m → ℕ) (ω : Ω) : prodPow U s k ω ∈ Icc (0 : ℝ) 1 :=
  ⟨Finset.prod_nonneg fun _ _ => (hU.pow_mem _ _ _).1,
    Finset.prod_le_one₀ (fun _ _ => (hU.pow_mem _ _ _).1) fun _ _ => (hU.pow_mem _ _ _).2⟩

theorem IsJacobiFrom.measurable_prod (hU : IsJacobiFrom κ a b P U w₀) {m : ℕ} (s : Fin m → ℝ)
    (k : Fin m → ℕ) : Measurable (prodPow U s k) :=
  Finset.measurable_prod _ fun i _ => (hU.measurable (s i)).pow_const _

theorem IsJacobiFrom.measurable_uncurry (hU : IsJacobiFrom κ a b P U w₀) :
    Measurable fun p : Ω × ℝ => U p.2 p.1 :=
  (measurable_uncurry_of_continuous_of_measurable hU.continuous hU.measurable).comp measurable_swap

variable [IsProbabilityMeasure P]

theorem IsJacobiFrom.integrable (hU : IsJacobiFrom κ a b P U w₀) {m : ℕ} (s : Fin m → ℝ)
    (k : Fin m → ℕ) (n : ℕ) (x : ℝ) : Integrable (fun ω => prodPow U s k ω * U x ω ^ n) P := by
  refine Integrable.of_bound (((hU.measurable_prod s k).mul
    ((hU.measurable x).pow_const n)).aestronglyMeasurable) 1 (ae_of_all _ fun ω => ?_)
  rw [Real.norm_eq_abs, abs_mul]
  exact abs_mul_abs_le_one (abs_le_one_of_mem_Icc (hU.prod_mem s k ω))
    (abs_le_one_of_mem_Icc (hU.pow_mem x ω n))

theorem IsJacobiFrom.abs_momF_le (hU : IsJacobiFrom κ a b P U w₀) {m : ℕ} (s : Fin m → ℝ)
    (k : Fin m → ℕ) (n : ℕ) (x : ℝ) : |momF P U s k n x| ≤ 1 := by
  refine abs_integral_le_integral_abs.trans ?_
  calc ∫ ω, |prodPow U s k ω * U x ω ^ n| ∂P ≤ ∫ _ω, (1 : ℝ) ∂P := by
        refine integral_mono (hU.integrable s k n x).abs (integrable_const _) fun ω => ?_
        rw [abs_mul]
        exact abs_mul_abs_le_one (abs_le_one_of_mem_Icc (hU.prod_mem s k ω))
          (abs_le_one_of_mem_Icc (hU.pow_mem x ω n))
    _ = 1 := by simp

theorem IsJacobiFrom.continuous_momF (hU : IsJacobiFrom κ a b P U w₀) {m : ℕ} (s : Fin m → ℝ)
    (k : Fin m → ℕ) (n : ℕ) : Continuous (momF P U s k n) := by
  refine continuous_of_dominated (bound := fun _ => 1)
    (fun x => (hU.integrable s k n x).aestronglyMeasurable)
    (fun x => ae_of_all _ fun ω => ?_) (integrable_const _)
    (ae_of_all _ fun ω => continuous_const.mul ((hU.continuous ω).pow n))
  rw [Real.norm_eq_abs, abs_mul]
  exact abs_mul_abs_le_one (abs_le_one_of_mem_Icc (hU.prod_mem s k ω))
    (abs_le_one_of_mem_Icc (hU.pow_mem x ω n))

/-- **The moment system after `w₀`.** -/
theorem IsJacobiFrom.momF_sub (hU : IsJacobiFrom κ a b P U w₀) {m : ℕ} (s : Fin m → ℝ)
    (k : Fin m → ℕ) (n : ℕ) {w x : ℝ} (hw : w₀ ≤ w) (hs : ∀ i, w₀ ≤ s i ∧ s i ≤ w) (hwx : w ≤ x) :
    momF P U s k n x - momF P U s k n w =
      ∫ y in w..x, (ccoef κ a b n * momF P U s k n y + dcoef κ a n * momF P U s k (n - 1) y) := by
  have hmp := hU.mart m s k n w x hw hs hwx
  set g : Ω → ℝ → ℝ := fun ω y => prodPow U s k ω * gen κ a b (fun z => z ^ n) (U y ω)
  have hgm : Measurable (Function.uncurry g) := by
    have h1 : Measurable fun p : Ω × ℝ => prodPow U s k p.1 :=
      (hU.measurable_prod s k).comp measurable_fst
    have h2 : Measurable fun p : Ω × ℝ => U p.2 p.1 := hU.measurable_uncurry
    simp only [g, gen_pow]
    exact h1.mul (((h2.pow_const _).const_mul _).add ((h2.pow_const _).const_mul _))
  have hgb : ∀ ω y, |g ω y| ≤ |dcoef κ a n| + |ccoef κ a b n| := fun ω y => by
    simp only [g, gen_pow, abs_mul]
    have h1 := abs_le_one_of_mem_Icc (hU.prod_mem s k ω)
    have h2 := abs_le_one_of_mem_Icc (hU.pow_mem y ω (n - 1))
    have h3 := abs_le_one_of_mem_Icc (hU.pow_mem y ω n)
    calc |prodPow U s k ω| * |dcoef κ a n * U y ω ^ (n - 1) + ccoef κ a b n * U y ω ^ n|
        ≤ 1 * (|dcoef κ a n| * 1 + |ccoef κ a b n| * 1) := by
          gcongr
          refine (abs_add_le _ _).trans ?_
          rw [abs_mul, abs_mul]
          gcongr
      _ = _ := by ring
  have hint : Integrable (Function.uncurry g) (P.prod (volume.restrict (Ioc w x))) :=
    Integrable.of_bound hgm.aestronglyMeasurable _ (ae_of_all _ fun p => by
      rw [Real.norm_eq_abs]; exact hgb p.1 p.2)
  have hswap := integral_integral_swap hint
  have hZint : Integrable (fun ω => prodPow U s k ω * ∫ y in w..x,
      gen κ a b (fun z => z ^ n) (U y ω)) P := by
    have : (fun ω => prodPow U s k ω * ∫ y in w..x, gen κ a b (fun z => z ^ n) (U y ω)) =
        fun ω => ∫ y in Ioc w x, g ω y := by
      funext ω
      simp only [g, intervalIntegral.integral_of_le hwx, integral_const_mul]
    rw [this]
    exact hint.integral_prod_left
  have h1 := hU.integrable s k n x
  have h2 := hU.integrable s k n w
  have h12 : Integrable (fun ω => prodPow U s k ω * U x ω ^ n - prodPow U s k ω * U w ω ^ n) P :=
    h1.sub h2
  simp only [mul_sub] at hmp
  rw [integral_sub h12 hZint, integral_sub h1 h2, sub_eq_zero] at hmp
  rw [momF, momF, hmp]
  have hR : ∫ ω, prodPow U s k ω * (∫ y in w..x, gen κ a b (fun z => z ^ n) (U y ω)) ∂P =
      ∫ y in Ioc w x, ∫ ω, g ω y ∂P := by
    rw [← hswap]
    refine integral_congr_ae (ae_of_all _ fun ω => ?_)
    simp only [g, intervalIntegral.integral_of_le hwx, integral_const_mul]
  rw [hR, intervalIntegral.integral_of_le hwx]
  refine setIntegral_congr_fun measurableSet_Ioc fun y _ => ?_
  have e1 : ∫ ω, prodPow U s k ω * (dcoef κ a n * U y ω ^ (n - 1)) ∂P =
      dcoef κ a n * ∫ ω, prodPow U s k ω * U y ω ^ (n - 1) ∂P := by
    rw [← integral_const_mul]; congr 1; funext ω; ring
  have e2 : ∫ ω, prodPow U s k ω * (ccoef κ a b n * U y ω ^ n) ∂P =
      ccoef κ a b n * ∫ ω, prodPow U s k ω * U y ω ^ n ∂P := by
    rw [← integral_const_mul]; congr 1; funext ω; ring
  have i1 : Integrable (fun ω => prodPow U s k ω * (dcoef κ a n * U y ω ^ (n - 1))) P :=
    ((hU.integrable s k (n - 1) y).const_mul (dcoef κ a n)).congr (ae_of_all _ fun ω => by ring)
  have i2 : Integrable (fun ω => prodPow U s k ω * (ccoef κ a b n * U y ω ^ n)) P :=
    ((hU.integrable s k n y).const_mul (ccoef κ a b n)).congr (ae_of_all _ fun ω => by ring)
  simp only [g, gen_pow, momF, mul_add]
  rw [integral_add i1 i2, e1, e2]
  ring

theorem IsJacobiFrom.momF_vc (hU : IsJacobiFrom κ a b P U w₀) {m : ℕ} (s : Fin m → ℝ)
    (k : Fin m → ℕ) (n : ℕ) {w x : ℝ} (hw : w₀ ≤ w) (hs : ∀ i, w₀ ≤ s i ∧ s i ≤ w) (hx : w ≤ x) :
    momF P U s k (n + 1) x = exp (ccoef κ a b (n + 1) * (x - w)) * momF P U s k (n + 1) w +
      ∫ y in w..x, exp (ccoef κ a b (n + 1) * (x - y)) * (dcoef κ a (n + 1) * momF P U s k n y) := by
  refine eq_variation_of_constants (hU.continuous_momF s k (n + 1))
    ((hU.continuous_momF s k n).const_mul _) (fun x' hx' => ?_) hx
  rw [hU.momF_sub s k (n + 1) hw hs hx']
  simp only [Nat.add_sub_cancel]

/-! ### Starts tending to `-∞` -/

variable {Ωs : ℕ → Type*} [∀ m, MeasurableSpace (Ωs m)] {Ps : ∀ m, Measure (Ωs m)}
  [∀ m, IsProbabilityMeasure (Ps m)] {Us : ∀ m, ℝ → Ωs m → ℝ} {ws : ℕ → ℝ}

/-- One step of the moment system in the limit: if the lower moment and the value at `w` converge,
so does the value at `x`. -/
theorem tendsto_vc {κ a b w x : ℝ} (hw : w ≤ x) (n : ℕ) {M N : ℕ → ℝ → ℝ} {M₀ N₀ : ℝ → ℝ}
    (hNc : ∀ m, Continuous (N m)) (hNb : ∀ m y, |N m y| ≤ 1)
    (hM : ∀ᶠ m in atTop, M m x = exp (ccoef κ a b (n + 1) * (x - w)) * M m w +
      ∫ y in w..x, exp (ccoef κ a b (n + 1) * (x - y)) * (dcoef κ a (n + 1) * N m y))
    (hM₀ : M₀ x = exp (ccoef κ a b (n + 1) * (x - w)) * M₀ w +
      ∫ y in w..x, exp (ccoef κ a b (n + 1) * (x - y)) * (dcoef κ a (n + 1) * N₀ y))
    (h1 : Tendsto (fun m => M m w) atTop (𝓝 (M₀ w)))
    (h2 : ∀ y, w ≤ y → Tendsto (fun m => N m y) atTop (𝓝 (N₀ y))) :
    Tendsto (fun m => M m x) atTop (𝓝 (M₀ x)) := by
  rw [hM₀]
  refine Tendsto.congr' (hM.mono fun m h => h.symm) ((h1.const_mul _).add ?_)
  refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
    (fun _ => exp (|ccoef κ a b (n + 1)| * (x - w)) * |dcoef κ a (n + 1)|) ?_ ?_
    intervalIntegrable_const ?_
  · exact Eventually.of_forall fun m => (((continuous_const.mul
      (continuous_const.sub continuous_id)).rexp).mul ((hNc m).const_mul _)).aestronglyMeasurable
  · refine Eventually.of_forall fun m => ae_of_all _ fun y hy => ?_
    rw [uIoc_of_le hw] at hy
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (exp_pos _)]
    refine mul_le_mul ?_ ?_ (by positivity) (exp_pos _).le
    · refine exp_le_exp.2 ?_
      calc ccoef κ a b (n + 1) * (x - y) ≤ |ccoef κ a b (n + 1)| * (x - y) :=
            mul_le_mul_of_nonneg_right (le_abs_self _) (by linarith [hy.2])
        _ ≤ |ccoef κ a b (n + 1)| * (x - w) :=
            mul_le_mul_of_nonneg_left (by linarith [hy.1]) (abs_nonneg _)
    · exact mul_le_of_le_one_right (abs_nonneg _) (hNb m y)
  · refine ae_of_all _ fun y hy => ?_
    rw [uIoc_of_le hw] at hy
    exact ((h2 y hy.1.le).const_mul _).const_mul _

/-- **The one-time moments tend to the beta moments** when the starts tend to `-∞`. -/
theorem tendsto_moment {κ a b : ℝ} (hκ : 0 ≤ κ) (hab : 0 < a + b) (hws : Tendsto ws atTop atBot)
    (hUs : ∀ m, IsJacobiFrom κ a b (Ps m) (Us m) (ws m)) (n : ℕ) :
    ∀ x : ℝ, Tendsto (fun m => ∫ ω, Us m x ω ^ n ∂(Ps m)) atTop (𝓝 (jacobiMoment κ a b n)) := by
  induction n with
  | zero => intro x; simp [jacobiMoment]
  | succ n ih =>
    intro x
    have hc := ccoef_neg hκ hab (Nat.le_add_left 1 n)
    set c := ccoef κ a b (n + 1)
    set d := dcoef κ a (n + 1)
    set M : ℕ → ℝ → ℝ := fun m => momF (Ps m) (Us m) (Fin.elim0 : Fin 0 → ℝ) Fin.elim0 (n + 1)
    set N : ℕ → ℝ → ℝ := fun m => momF (Ps m) (Us m) (Fin.elim0 : Fin 0 → ℝ) Fin.elim0 n
    have hMx : ∀ m, ∫ ω, Us m x ω ^ (n + 1) ∂(Ps m) = M m x := fun m => (momF_elim0 _ _).symm
    simp only [hMx]
    have hN : ∀ y, Tendsto (fun m => N m y) atTop (𝓝 (jacobiMoment κ a b n)) := fun y => by
      simpa only [N, momF_elim0] using ih y
    have hNb : ∀ m y, |N m y| ≤ 1 := fun m y => (hUs m).abs_momF_le _ _ _ _
    have hMb : ∀ m y, |M m y| ≤ 1 := fun m y => (hUs m).abs_momF_le _ _ _ _
    have hNc : ∀ m, Continuous (N m) := fun m => (hUs m).continuous_momF _ _ _
    -- the equilibrium solves the same system
    have heq := ccoef_mul_jacobiMoment_add hκ hab n
    have hvc₀ : ∀ w, w ≤ x → jacobiMoment κ a b (n + 1) =
        exp (c * (x - w)) * jacobiMoment κ a b (n + 1) +
          ∫ y in w..x, exp (c * (x - y)) * (d * jacobiMoment κ a b n) := fun w hw => by
      refine eq_variation_of_constants (M := fun _ => jacobiMoment κ a b (n + 1))
        (f := fun _ => d * jacobiMoment κ a b n) continuous_const continuous_const
        (fun x' _ => ?_) hw
      have h0 : ∀ y : ℝ, c * jacobiMoment κ a b (n + 1) + d * jacobiMoment κ a b n = 0 := fun _ => heq
      simp [heq, c, d]
    rw [Metric.tendsto_atTop]
    intro ε hε
    have hm₀ : |jacobiMoment κ a b (n + 1)| < |jacobiMoment κ a b (n + 1)| + 1 := lt_add_one _
    set B := |jacobiMoment κ a b (n + 1)| + 1
    have hB : 0 < B := by positivity
    have hlim : Tendsto (fun w => B * exp (c * (x - w))) atBot (𝓝 0) := by
      have h1 : Tendsto (fun w : ℝ => x - w) atBot atTop :=
        tendsto_atBot_atTop.2 fun b => ⟨x - b, fun w hw => by linarith⟩
      simpa using (tendsto_exp_atBot.comp (h1.const_mul_atTop_of_neg hc)).const_mul B
    obtain ⟨w, hwε, hwx⟩ := ((hlim.eventually (gt_mem_nhds (half_pos hε))).and
      (eventually_le_atBot x)).exists
    -- the inhomogeneous part converges
    have hpart : Tendsto (fun m => M m x - exp (c * (x - w)) * M m w) atTop
        (𝓝 (jacobiMoment κ a b (n + 1) - exp (c * (x - w)) * jacobiMoment κ a b (n + 1))) := by
      have h := tendsto_vc (κ := κ) (a := a) (b := b) hwx n
        (M := fun m y => if y = w then 0 else M m x - exp (c * (x - w)) * M m w)
        (M₀ := fun y => if y = w then 0 else
          jacobiMoment κ a b (n + 1) - exp (c * (x - w)) * jacobiMoment κ a b (n + 1))
        (N₀ := fun _ => jacobiMoment κ a b n) hNc hNb
      by_cases hxw : x = w
      · subst hxw; simp
      · simp only [hxw, if_false, if_true, mul_zero, zero_add] at h
        refine h ?_ ?_ tendsto_const_nhds fun y _ => hN y
        · filter_upwards [hws.eventually (eventually_le_atBot w)] with m hm
          have := (hUs m).momF_vc (Fin.elim0 : Fin 0 → ℝ) Fin.elim0 n hm (fun i => i.elim0) hwx
          simp only [M, N, c, d]
          linarith
        · have := hvc₀ w hwx
          simp only [c, d] at this ⊢
          linarith
    obtain ⟨m₀, hm₀'⟩ := Metric.tendsto_atTop.1 hpart (ε / 2) (half_pos hε)
    refine ⟨m₀, fun m hm => ?_⟩
    have h1 := hm₀' m hm
    rw [Real.dist_eq] at h1 ⊢
    have h2 : |exp (c * (x - w)) * (M m w - jacobiMoment κ a b (n + 1))| < ε / 2 := by
      rw [abs_mul, abs_of_pos (exp_pos _)]
      refine lt_of_le_of_lt ?_ hwε
      rw [mul_comm]
      refine mul_le_mul_of_nonneg_right ?_ (exp_pos _).le
      exact (abs_sub _ _).trans (by linarith [hMb m w])
    calc |M m x - jacobiMoment κ a b (n + 1)|
        = |(M m x - exp (c * (x - w)) * M m w -
            (jacobiMoment κ a b (n + 1) - exp (c * (x - w)) * jacobiMoment κ a b (n + 1))) +
            exp (c * (x - w)) * (M m w - jacobiMoment κ a b (n + 1))| := by congr 1; ring
      _ ≤ _ := abs_add_le _ _
      _ < ε := by linarith

/-- **Every mixed moment tends to that of the stationary solution** when the starts tend to
`-∞`. -/
theorem tendsto_prodPow {κ a b : ℝ} (hκ : 0 ≤ κ) (hab : 0 < a + b) (hws : Tendsto ws atTop atBot)
    (hUs : ∀ m, IsJacobiFrom κ a b (Ps m) (Us m) (ws m)) (hU : IsJacobiMP κ a b P U) :
    ∀ (k : ℕ) (s : Fin k → ℝ) (e : Fin k → ℕ),
      Tendsto (fun m => ∫ ω, prodPow (Us m) s e ω ∂(Ps m)) atTop (𝓝 (∫ ω, prodPow U s e ω ∂P)) := by
  intro k
  induction k with
  | zero =>
    intro s e
    have h1 : ∀ m, ∫ ω, prodPow (Us m) s e ω ∂(Ps m) = 1 := fun m => by simp [prodPow]
    have h1' : ∫ ω, prodPow U s e ω ∂P = 1 := by simp [prodPow]
    simp only [h1, h1']
    exact tendsto_const_nhds
  | succ k ih =>
    intro s e
    obtain ⟨j, -, hj⟩ := Finset.exists_max_image Finset.univ s Finset.univ_nonempty
    have hsplit : ∀ m ω, prodPow (Us m) s e ω =
        prodPow (Us m) (s ∘ j.succAbove) (e ∘ j.succAbove) ω * Us m (s j) ω ^ e j := fun m ω => by
      simp only [prodPow, Fin.prod_univ_succAbove _ j, Function.comp_apply]; ring
    have hsplit' : ∀ ω, prodPow U s e ω =
        prodPow U (s ∘ j.succAbove) (e ∘ j.succAbove) ω * U (s j) ω ^ e j := fun ω => by
      simp only [prodPow, Fin.prod_univ_succAbove _ j, Function.comp_apply]; ring
    simp only [hsplit, hsplit']
    set s' := s ∘ j.succAbove
    set e' := e ∘ j.succAbove
    have hs'v : ∀ i, s' i ≤ s j := fun i => hj _ (Finset.mem_univ _)
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · have e0 : ∀ m ω, prodPow (Us m) s' e' ω = 1 := fun m ω => by simp [prodPow]
      have e0' : ∀ ω, prodPow U s' e' ω = 1 := fun ω => by simp [prodPow]
      simp only [e0, e0', one_mul, hU.moment_eq hκ hab]
      exact tendsto_moment hκ hab hws hUs _ _
    haveI : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
    obtain ⟨i₀, -, hi₀⟩ := Finset.exists_max_image Finset.univ s' Finset.univ_nonempty
    obtain ⟨i₁, -, hi₁⟩ := Finset.exists_min_image Finset.univ s' Finset.univ_nonempty
    have hs'w : ∀ i, s' i ≤ s' i₀ := fun i => hi₀ _ (Finset.mem_univ _)
    have hev : ∀ᶠ m in atTop, ∀ i, ws m ≤ s' i ∧ s' i ≤ s' i₀ := by
      filter_upwards [hws.eventually (eventually_le_atBot (s' i₁))] with m hm i
      exact ⟨hm.trans (hi₁ _ (Finset.mem_univ _)), hs'w i⟩
    have key : ∀ n x, s' i₀ ≤ x →
        Tendsto (fun m => momF (Ps m) (Us m) s' e' n x) atTop (𝓝 (momF P U s' e' n x)) := by
      intro n
      induction n with
      | zero =>
        intro x _
        simp only [momF, pow_zero, mul_one]
        exact ih s' e'
      | succ n ihn =>
        intro x hx
        refine tendsto_vc (κ := κ) (a := a) (b := b) hx n
          (M := fun m => momF (Ps m) (Us m) s' e' (n + 1)) (M₀ := momF P U s' e' (n + 1))
          (N := fun m => momF (Ps m) (Us m) s' e' n) (N₀ := momF P U s' e' n)
          (fun m => (hUs m).continuous_momF _ _ _) (fun m y => (hUs m).abs_momF_le _ _ _ _)
          (hev.mono fun m hm => (hUs m).momF_vc s' e' n (hm i₀).1 hm hx)
          (momF_eq_vc hU s' e' n hs'w hx) ?_ ihn
        have h1 := ih s' (fun i => e' i + if i = i₀ then n + 1 else 0)
        simp only [prodPow_add_single] at h1
        exact h1
    exact key (e j) (s j) (hs'v i₀)

end IGBlueprint.Lib.N8_2JacobiFrom
