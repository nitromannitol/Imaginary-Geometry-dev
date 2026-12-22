import IGBlueprint.Lib.N40_1FinNear

/-!
# Node 40.1: convergence of the tested laws

`meanD_tendsto`: the tested mean of `wd δ ρ y` is continuous in the marks `y`.
`lam_tendsto`: the tested laws on a history event off an open set of marks converge.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N40_1Fin

open IGBlueprint IGBlueprint.Lib.N6_1 InteractingSLE.Impl
open IGBlueprint.Lib.N2_2Integrand (meanD meanD_apply)

variable {δ : ℝ} {ρ : Side → List ℝ} {x : Side → ℕ → ℝ}

theorem abs_jumpExt_le (b : ℝ) (z : ℂ) : |jumpExt b z| ≤ 2 := by
  rw [jumpExt_eq]
  have h1 := Complex.neg_pi_lt_arg (z - b)
  have h2 := Complex.arg_le_pi (z - b)
  have h3 : |Complex.arg (z - b) / Real.pi| ≤ 1 := by
    rw [abs_div, abs_of_pos Real.pi_pos, div_le_one Real.pi_pos]
    exact abs_le.2 ⟨h1.le, h2⟩
  obtain ⟨h4, h5⟩ := abs_le.1 h3
  exact abs_le.2 ⟨by linarith, by linarith⟩

theorem tendsto_jumpExt {b : ℕ → ℝ} {c : ℝ} (h : Tendsto b atTop (𝓝 c)) {z : ℂ} (hz : 0 < z.im) :
    Tendsto (fun n => jumpExt (b n) z) atTop (𝓝 (jumpExt c z)) := by
  simp only [jumpExt_eq]
  refine Tendsto.const_sub _ (Tendsto.div_const ?_ _)
  have h1 : Tendsto (fun n => z - (b n : ℂ)) atTop (𝓝 (z - (c : ℂ))) :=
    tendsto_const_nhds.sub ((Complex.continuous_ofReal.tendsto _).comp h)
  refine (Complex.continuousAt_arg (Or.inr ?_)).tendsto.comp h1
  simp only [Complex.sub_im, Complex.ofReal_im, sub_zero]
  exact hz.ne'

/-- The explicit mean of the word of a turn. -/
theorem wm_wd (k : ℝ) (z : ℂ) : N42_1Fin.wm k (wd δ ρ x) z = Real.pi / Real.sqrt k *
    (-1 + 2 * jumpExt 0 z - (-δ * (1 - jumpExt 0 z) +
      ∑ i : Fin (ρ .left).length, (ρ .left).get i * (1 - jumpExt (min 0 (x .left i)) z)) +
      (δ * jumpExt 0 z + ∑ i : Fin (ρ .right).length,
        (ρ .right).get i * jumpExt (max 0 (x .right i)) z)) := by
  unfold N42_1Fin.wm wd
  simp only [List.map_cons, List.sum_cons, sum_mk1, min_self, max_self]

theorem wm_tendsto (k : ℝ) {y : ℕ → Side → ℕ → ℝ}
    (hy : ∀ s, ∀ i : Fin (ρ s).length, Tendsto (fun n => y n s i) atTop (𝓝 (x s i))) {z : ℂ}
    (hz : 0 < z.im) : Tendsto (fun n => N42_1Fin.wm k (wd δ ρ (y n)) z) atTop
      (𝓝 (N42_1Fin.wm k (wd δ ρ x) z)) := by
  simp only [wm_wd]
  refine Tendsto.const_mul _ (Tendsto.add (Tendsto.const_sub _ (Tendsto.const_add _
    (tendsto_finset_sum _ fun i _ => Tendsto.const_mul _ (Tendsto.const_sub _
      (tendsto_jumpExt (tendsto_const_nhds.min (hy _ i)) hz)))))
    (Tendsto.const_add _ (tendsto_finset_sum _ fun i _ => Tendsto.const_mul _
      (tendsto_jumpExt (tendsto_const_nhds.max (hy _ i)) hz))))

/-- A bound of the mean which only depends on the weights. -/
theorem exists_wm_bound (k δ : ℝ) (ρ : Side → List ℝ) : ∃ C : ℝ, ∀ (x : Side → ℕ → ℝ) (z : ℂ),
    |N42_1Fin.wm k (wd δ ρ x) z| ≤ C := by
  refine ⟨|Real.pi / Real.sqrt k| * (1 + 2 * 2 + (|δ| * 3 +
    ∑ i : Fin (ρ .left).length, |(ρ .left).get i| * 3) +
      (|δ| * 2 + ∑ i : Fin (ρ .right).length, |(ρ .right).get i| * 2)), fun x z => ?_⟩
  rw [wm_wd, abs_mul]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  have h1 : ∀ b, |1 - jumpExt b z| ≤ 3 := fun b => by
    have := abs_jumpExt_le b z
    calc _ ≤ |(1 : ℝ)| + |jumpExt b z| := abs_sub _ _
      _ ≤ 3 := by rw [abs_one]; linarith
  refine (abs_add_le _ _).trans (add_le_add ((abs_sub _ _).trans (add_le_add ?_ ?_)) ?_)
  · refine (abs_add_le _ _).trans (add_le_add (by simp) ?_)
    rw [abs_mul, abs_two]
    exact mul_le_mul_of_nonneg_left (abs_jumpExt_le _ _) zero_le_two
  · refine (abs_add_le _ _).trans (add_le_add ?_ ((Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum fun i _ => ?_)))
    · rw [abs_mul, abs_neg]
      exact mul_le_mul_of_nonneg_left (h1 _) (abs_nonneg _)
    · rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (h1 _) (abs_nonneg _)
  · refine (abs_add_le _ _).trans (add_le_add ?_ ((Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum fun i _ => ?_)))
    · rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (abs_jumpExt_le _ _) (abs_nonneg _)
    · rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (abs_jumpExt_le _ _) (abs_nonneg _)

theorem meanD_wm (k : ℝ) (w : Word) (φ : HTest) :
    meanD w k φ = ∫ z, N42_1Fin.wm k w z * φ z := by
  rw [meanD_apply]
  exact N37_3K0.integral_eq_of_eqOn (N42_1Fin.mean_eq_wm k w) φ

theorem integrable_test (φ : HTest) : Integrable fun z => φ z :=
  φ.continuous.integrable_of_hasCompactSupport φ.hasCompactSupport

/-- **The tested means converge.** -/
theorem meanD_tendsto (k : ℝ) {y : ℕ → Side → ℕ → ℝ}
    (hy : ∀ s, ∀ i : Fin (ρ s).length, Tendsto (fun n => y n s i) atTop (𝓝 (x s i))) (φ : HTest) :
    Tendsto (fun n => meanD (wd δ ρ (y n)) k φ) atTop (𝓝 (meanD (wd δ ρ x) k φ)) := by
  simp only [meanD_wm]
  obtain ⟨C, hC⟩ := exists_wm_bound k δ ρ
  refine tendsto_integral_of_dominated_convergence (fun z => C * |φ z|) (fun n => ?_)
    ((integrable_test φ).abs.const_mul C) (fun n => ae_of_all _ fun z => ?_)
    (ae_of_all _ fun z => ?_)
  · exact (((N42_1Fin.measurable_wm k).comp (measurable_const.prodMk measurable_id)).mul
      φ.continuous.measurable).aestronglyMeasurable
  · rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul_of_nonneg_right (hC _ _) (abs_nonneg _)
  · by_cases hz : 0 < z.im
    · exact (wm_tendsto k hy hz).mul_const _
    · have h0 : φ z = 0 := φ.zero_on_compl hz
      simp only [h0, mul_zero]
      exact tendsto_const_nhds

theorem absMass_eq (l : Marks) : absMass l = (l.map fun m => |m.2|).sum :=
  Fin.sum_univ_fun_getElem l fun m : ℝ × ℝ => |m.2|

theorem massTot_wd (y z : Side → ℕ → ℝ) :
    massTot (wd δ ρ y) (wd δ ρ z) = massTot (wd δ ρ x) (wd δ ρ x) := by
  simp only [massTot, absMass_eq, wd, List.map_cons, List.sum_cons, sum_mk1]

/-- **The tested laws of a history event converge.** -/
theorem lam_tendsto {q : ℝ} (hq : 0 < q) (hδ : |δ| < 2) {y : ℕ → Side → ℕ → ℝ}
    (hx : ∀ s, ∀ i : Fin (ρ s).length, x s i ≠ 0) (ho : (wd δ ρ x).ordered)
    (hoy : ∀ n, (wd δ ρ (y n)).ordered)
    (hy : ∀ s, ∀ i : Fin (ρ s).length, Tendsto (fun n => y n s i) atTop (𝓝 (x s i))) {U : Set ℂ}
    (hU : IsOpen U) (hxU : ∀ s, ∀ i : Fin (ρ s).length, ((x s i : ℝ) : ℂ) ∈ U) {t : ℝ≥0}
    {E : Set Hst} (hEm : MeasurableSet E) (hE : E ⊆ Avd U) (φ : HTest) :
    Tendsto (fun n => Lam q (wd δ ρ (y n)) t E φ) atTop (𝓝 (Lam q (wd δ ρ x) t E φ)) := by
  have hfin : {z : ℝ | ∃ s, ∃ i : Fin (ρ s).length, x s i = z}.Finite := by
    have e : {z : ℝ | ∃ s, ∃ i : Fin (ρ s).length, x s i = z} =
        range (fun i : Fin (ρ .left).length => x .left i) ∪
          range (fun i : Fin (ρ .right).length => x .right i) := by
      ext z
      constructor
      · rintro ⟨s, i, h⟩
        cases s
        · exact Or.inl ⟨i, h⟩
        · exact Or.inr ⟨i, h⟩
      · rintro (⟨i, h⟩ | ⟨i, h⟩)
        · exact ⟨_, i, h⟩
        · exact ⟨_, i, h⟩
    rw [e]
    exact (finite_range _).union (finite_range _)
  set M := hfin.toFinset with hMdef
  have hxM : ∀ s, ∀ i : Fin (ρ s).length, x s i ∈ M := fun s i => hfin.mem_toFinset.2 ⟨s, i, rfl⟩
  obtain ⟨r, hr, hM⟩ := exists_common M (fun m hm => by
    obtain ⟨s, i, rfl⟩ := hfin.mem_toFinset.1 hm; exact hx s i) hU (fun m hm => by
    obtain ⟨s, i, rfl⟩ := hfin.mem_toFinset.1 hm; exact hxU s i)
  -- the distance of the marks
  set d : ℕ → ℝ := fun n => ((∑ i : Fin (ρ .left).length, |y n .left i - x .left i|) +
    ∑ i : Fin (ρ .right).length, |y n .right i - x .right i|) / r with hd
  have hd0 : ∀ n, 0 ≤ d n := fun n => by positivity
  have hdt : Tendsto d atTop (𝓝 0) := by
    have h1 : ∀ s, Tendsto (fun n => ∑ i : Fin (ρ s).length, |y n s i - x s i|) atTop (𝓝 0) := by
      intro s
      have h2 := tendsto_finset_sum (Finset.univ : Finset (Fin (ρ s).length)) fun i _ =>
        ((hy s i).sub_const (x s i)).abs
      simpa using h2
    have h3 := ((h1 .left).add (h1 .right)).div_const r
    simpa using h3
  have hxy : ∀ n s, ∀ i : Fin (ρ s).length, |y n s i - x s i| ≤ d n * r := fun n s i => by
    rw [hd]
    simp only
    rw [div_mul_cancel₀ _ hr.ne']
    have h4 := Finset.single_le_sum (f := fun i : Fin (ρ s).length => |y n s i - x s i|)
      (fun i _ => abs_nonneg _) (Finset.mem_univ i)
    have h5 : ∀ s', 0 ≤ ∑ i : Fin (ρ s').length, |y n s' i - x s' i| := fun s' =>
      Finset.sum_nonneg fun i _ => abs_nonneg _
    cases s
    · linarith [h5 .right]
    · linarith [h5 .left]
  have hoff : KeepsOff (bxs M r) t E := fun c hc _ hcE s hs h => by
    obtain ⟨m, hm, h1⟩ := mem_bxs_union h
    exact (mem_Avd hU hc).1 (hE hcE) s hs ((hM m hm).2.1 (by
      rw [Metric.mem_closedBall, dist_eq_norm]; exact h1))
  set e : ℕ → ℝ := fun n => eng q (wd δ ρ x) (wd δ ρ (y n)) (d n) with he
  have het : Tendsto e atTop (𝓝 0) := by
    have h1 : e = fun n => 4 * distC * massTot (wd δ ρ x) (wd δ ρ x) ^ 2 * d n ^ 2 / q := by
      funext n
      rw [he]
      simp only [eng]
      rw [massTot_wd (x := x) x (y n)]
    rw [h1]
    have h2 := ((hdt.pow 2).const_mul (4 * distC * massTot (wd δ ρ x) (wd δ ρ x) ^ 2)).div_const q
    simpa using h2
  have hb : ∀ᶠ n in atTop, ‖Lam q (wd δ ρ (y n)) t E φ - Lam q (wd δ ρ x) t E φ‖ ≤
      √(Real.exp (e n) - 1) + (|meanD (wd δ ρ x) q φ - meanD (wd δ ρ (y n)) q φ| +
        √(greenCov (points hWin) φ φ) * √(e n)) := by
    filter_upwards [hdt.eventually (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4))] with n hn
    rw [← norm_neg, neg_sub]
    exact lam_sub_le hq (comparison_wd hr hδ (fun m hm => ⟨(hM m hm).1, (hM m hm).2.2⟩) hxM ho
      (hoy n) (hd0 n) hn (hxy n)) hEm hoff φ
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun n => norm_nonneg _) hb ?_
  have h1 : Tendsto (fun n => √(Real.exp (e n) - 1)) atTop (𝓝 0) := by
    have := (((Real.continuous_exp.tendsto 0).comp het).sub_const 1).sqrt
    simpa using this
  have h2 : Tendsto (fun n => |meanD (wd δ ρ x) q φ - meanD (wd δ ρ (y n)) q φ|) atTop (𝓝 0) := by
    have := ((meanD_tendsto q hy φ).const_sub (meanD (wd δ ρ x) q φ) (f := fun n =>
      meanD (wd δ ρ (y n)) q φ)).abs
    simpa using this
  have h3 : Tendsto (fun n => √(greenCov (points hWin) φ φ) * √(e n)) atTop (𝓝 0) := by
    have := het.sqrt.const_mul (√(greenCov (points hWin) φ φ))
    simpa using this
  simpa using h1.add (h2.add h3)

end IGBlueprint.Lib.N40_1Fin
