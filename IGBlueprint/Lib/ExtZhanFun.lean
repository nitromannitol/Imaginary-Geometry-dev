import IGBlueprint.Lib.ExtZhanVal

/-! # The function `f(x) = E exp (-Λ(x))` -/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric ProbabilityTheory
open scoped NNReal ENNReal
open QuantumZipper

namespace IGBlueprint.Lib.ExtZhan

variable {κ : ℝ} {ι : Type} [Fintype ι]

/-- The expected product of two-point invariants. -/
def FF {Ω : Type*} {mΩ : MeasurableSpace Ω} (κ : ℝ) (P : Measure Ω) (B : ℝ≥0 → Ω → ℝ)
    (m : ι → ι → ℝ) (x : ι → ℝ) : ℝ := ∫ ω, Real.exp (-Lam (drive κ B ω) m x) ∂P

theorem measurable_Lam {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ}
    {B : ℝ≥0 → Ω → ℝ} (tf : TFrame κ P 𝓕 B) (m : ι → ι → ℝ) {a b : ι} {x : ι → ℝ} (hx : x ∈ Cfg a b) :
    Measurable fun ω => Lam (drive κ B ω) m x := by
  refine measurable_of_tendsto_metrizable
    (f := fun (n : ℕ) ω => acc (drive κ B ω) x (lamR m) n) (fun n => ?_) ?_
  · exact (tf.toFrame.measurable_acc (Cfg.pos hx) (contOn_lamR m) (n : ℝ≥0)).mono (𝓕.le _) le_rfl
  · exact tendsto_pi_nhds.2 fun ω =>
      (tendsto_acc (tf.alive ω) (tf.tame ω) m hx).comp tendsto_natCast_atTop_atTop

/-- **Smoothness and bounds of the expectation.** -/
theorem FF_props (hκ : 0 < κ) (hκ4 : κ < 4) (N : ℕ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∃ J : ℕ, ∃ β : ℝ, 1 < β ∧ β < 2 ∧ β < 8 / κ - 1 ∧ ∀ (a b : ι) (m : ι → ι → ℝ), (∀ i j, 0 ≤ m i j) →
      M ≤ m a b → ∃ C : ℝ, 0 ≤ C ∧ ∀ {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
        {𝓕 : Filtration ℝ≥0 mΩ} {B : ℝ≥0 → Ω → ℝ}, TFrame κ P 𝓕 B →
        ContDiffOn ℝ N (FF κ P B m) (Cfg a b) ∧
        (∀ x ∈ Cfg a b, 0 ≤ FF κ P B m x ∧ FF κ P B m x ≤ 1 ∧
          1 - FF κ P B m x ≤ C * rb β J (x a) (x b)) ∧
        ∀ x ∈ Cfg a b, ∀ n, 1 ≤ n → n ≤ N →
          (x b - x a) ^ n * ‖iteratedFDeriv ℝ n (FF κ P B m) x‖ ≤ C * rb β J (x a) (x b) := by
  set J := 3 * N + 3 with hJ
  obtain ⟨M, hM, η, hη, β, hβ, hβ2, hβ8, C0, hC0, H⟩ := moments hκ hκ4 J (by omega)
  refine ⟨M, hM, J, β, hβ, hβ2, hβ8, fun a b m hm hMab => ?_⟩
  set c1 := 2 * wt m * c2 0 / (4 * η) + 1 with hc1
  set c : ℝ := c1 + ∑ p ∈ Finset.range (N + 1), (cE m η p + 1) with hc
  have hw := wt_nonneg m
  have hc20 := c2_nonneg 0
  have hc10 : 0 ≤ c1 := by positivity
  have hs0 : ∀ p ∈ Finset.range (N + 1), 0 ≤ cE m η p + 1 := fun p _ => by
    have := cE_nonneg m hη p; linarith
  have hcs := Finset.sum_nonneg hs0
  have hc0 : 0 ≤ c := by rw [hc]; linarith
  refine ⟨c * C0, by positivity, fun {Ω mΩ P 𝓕 B} tf => ?_⟩
  have hP := tf.bm.isProbabilityMeasure'
  let g : Ω → (ι → ℝ) → ℝ := fun ω x => Real.exp (-Lam (drive κ B ω) m x)
  have hgm : ∀ x ∈ Cfg a b, Measurable fun ω => g ω x := fun x hx =>
    Real.measurable_exp.comp (measurable_Lam tf m hx).neg
  have hgc : ∀ (k : ℕ) ω, ContDiffOn ℝ k (g ω) (Cfg a b) := fun k ω =>
    (contDiffOn_Lam (tf.alive ω) (tf.tame ω) m a b k).neg.exp
  have hg0 : ∀ ω x, 0 ≤ g ω x := fun ω x => (Real.exp_pos _).le
  have hg1 : ∀ ω x, g ω x ≤ 1 := fun ω x => Real.exp_le_one_iff.2 (neg_nonpos.2 (Lam_nonneg hm x))
  have hrb : ∀ x ∈ Cfg a b, 0 ≤ rb β J (x a) (x b) := fun x hx => rb_nonneg hx.1 hx.2.1
  -- integrated derivative bounds
  have hD : ∀ x ∈ Cfg a b, ∀ p ≤ N, ENNReal.ofReal ((x b - x a) ^ (p + 1)) *
      ∫⁻ ω, ‖iteratedFDeriv ℝ (p + 1) (g ω) x‖ₑ ∂P ≤ ENNReal.ofReal (c * C0 * rb β J (x a) (x b)) := by
    intro x hx p hp
    have h1 : ∀ ω, _ := fun ω => exp_dom (tf.alive ω) (tf.tame ω) hm hx hη hMab p (J := J) (by omega)
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine (lintegral_mono h1).trans ?_
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine (mul_le_mul_right (H tf.toFrame hx.1 hx.2.1) _).trans ?_
    rw [← ENNReal.ofReal_mul (by have := cE_nonneg m hη p; linarith)]
    refine ENNReal.ofReal_le_ofReal ?_
    have h2 : cE m η p + 1 ≤ c := by
      have := Finset.single_le_sum hs0 (Finset.mem_range.2 (by omega : p < N + 1))
      rw [hc]; linarith
    have := hrb x hx
    calc (cE m η p + 1) * (C0 * rb β J (x a) (x b)) ≤ c * (C0 * rb β J (x a) (x b)) := by gcongr
      _ = _ := by ring
  have hloc : LocL1 P (Cfg a b) g (N + 1) := by
    intro x hx
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 (isOpen_Cfg a b) x hx
    have hcb : closedBall x (ε / 2) ⊆ Cfg a b := (closedBall_subset_ball (by linarith)).trans hball
    let G : ℕ → (ι → ℝ) → ℝ := fun p y => c * C0 * rb β J (y a) (y b) / (y b - y a) ^ (p + 1)
    have hGc : ∀ p, ContinuousOn (G p) (Cfg a b) := fun p => by
      have e1 : ∀ y ∈ Cfg a b, y a ≠ 0 := fun y hy => hy.1.ne'
      have e2 : ∀ y ∈ Cfg a b, y b ≠ 0 := fun y hy => (Cfg.pos hy b).ne'
      have e3 : ∀ y ∈ Cfg a b, (y b - y a) ^ (p + 1) ≠ 0 := fun y hy =>
        pow_ne_zero _ (sub_pos.2 hy.2.1).ne'
      have e4 : ContinuousOn (fun y : ι → ℝ => (y b - y a) / y b) (Cfg a b) :=
        ContinuousOn.div (by fun_prop) (by fun_prop) e2
      have e5 : ContinuousOn (fun y : ι → ℝ => y b / y a) (Cfg a b) :=
        ContinuousOn.div (by fun_prop) (by fun_prop) e1
      refine ContinuousOn.div (continuousOn_const.mul ((e5.pow J).mul (e4.rpow_const fun y hy => ?_)))
        (by fun_prop) e3
      exact Or.inl (div_pos (sub_pos.2 hy.2.1) (Cfg.pos hy b)).ne'
    have hb : ∀ p, ∃ A, ∀ y ∈ closedBall x (ε / 2), ‖G p y‖ ≤ A := fun p =>
      (isCompact_closedBall x (ε / 2)).exists_bound_of_continuousOn ((hGc p).mono hcb)
    choose A hA using hb
    refine ⟨ε / 2, by linarith, ball_subset_closedBall.trans hcb,
      1 + ∑ p ∈ Finset.range (N + 1), ENNReal.ofReal (A p), ?_, fun y hy j hj => ?_⟩
    · exact ENNReal.add_ne_top.2 ⟨ENNReal.one_ne_top,
        (ENNReal.sum_lt_top.2 fun _ _ => ENNReal.ofReal_lt_top).ne⟩
    have hyc := ball_subset_closedBall hy
    have hyC := hcb hyc
    rcases j with _ | p
    · simp only [enorm_iteratedFDeriv_zero']
      refine le_add_right ?_
      calc ∫⁻ ω, ‖g ω y‖ₑ ∂P ≤ ∫⁻ _, 1 ∂P := lintegral_mono fun ω => by
            rw [← ofReal_norm, Real.norm_of_nonneg (hg0 ω y), ← ENNReal.ofReal_one]
            exact ENNReal.ofReal_le_ofReal (hg1 ω y)
        _ = 1 := by simp
    · have hp : p ≤ N := by omega
      refine le_add_left (le_trans ?_ (Finset.single_le_sum (f := fun p => ENNReal.ofReal (A p))
        (fun _ _ => zero_le) (Finset.mem_range.2 (by omega : p < N + 1))))
      have h1 := hD y hyC p hp
      have hdp : 0 < (y b - y a) ^ (p + 1) := pow_pos (sub_pos.2 hyC.2.1) _
      rw [mul_comm, ← ENNReal.le_div_iff_mul_le (Or.inl (ENNReal.ofReal_pos.2 hdp).ne')
        (Or.inl ENNReal.ofReal_ne_top), ← ENNReal.ofReal_div_of_pos hdp] at h1
      exact h1.trans (ENNReal.ofReal_le_ofReal ((le_abs_self _).trans (hA p y hyc)))
  have hgi : ∀ x ∈ Cfg a b, Integrable (fun ω => g ω x) P := fun x hx => hloc.integrable hgm hx
  refine ⟨contDiffOn_integral (isOpen_Cfg a b) N (hgc (N + 1)) hgm hloc, fun x hx => ⟨?_, ?_, ?_⟩,
    fun x hx n hn1 hnN => ?_⟩
  · exact integral_nonneg fun ω => hg0 ω x
  · refine (integral_mono (hgi x hx) (integrable_const 1) fun ω => hg1 ω x).trans (by simp)
  · have e : 1 - FF κ P B m x = ∫ ω, (1 - g ω x) ∂P := by
      rw [integral_sub (integrable_const _) (hgi x hx)]; simp [FF, g]
    have hr := hrb x hx
    rw [e, integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun ω => sub_nonneg.2 (hg1 ω x))
      ((measurable_const.sub (hgm x hx)).aestronglyMeasurable)]
    refine ENNReal.toReal_le_of_le_ofReal (by positivity) ?_
    refine (lintegral_mono fun ω => (one_sub_dom (tf.alive ω) (tf.tame ω) hm hx hη hMab).trans
      (mul_le_mul_right (le_self_add (b := ZZ (drive κ B ω) (x a) (x b) M η J)) _)).trans ?_
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine (mul_le_mul_right (H tf.toFrame hx.1 hx.2.1) _).trans ?_
    rw [← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    calc c1 * (C0 * rb β J (x a) (x b)) ≤ c * (C0 * rb β J (x a) (x b)) := by
          gcongr; rw [hc]; linarith
      _ = _ := by ring
  · obtain ⟨p, rfl⟩ : ∃ p, n = p + 1 := ⟨n - 1, by omega⟩
    have hdp : 0 ≤ (x b - x a) ^ (p + 1) := pow_nonneg (sub_pos.2 hx.2.1).le _
    have h1 := enorm_iteratedFDeriv_integral_le (isOpen_Cfg a b) (p + 1) (hgc (p + 1 + 1)) hgm
      (hloc.mono (by omega)) x hx
    have h2 := (mul_le_mul_right h1 (ENNReal.ofReal ((x b - x a) ^ (p + 1)))).trans (hD x hx p (by omega))
    have hr := hrb x hx
    rw [← ofReal_norm, ← ENNReal.ofReal_mul hdp, ENNReal.ofReal_le_ofReal_iff (by positivity)] at h2
    exact h2

end IGBlueprint.Lib.ExtZhan
