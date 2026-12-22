import MathFin.Probability.Brownian.QuadraticVariationL2
import Mathlib.Topology.EMetricSpace.BoundedVariation
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Function.L2Space

/-! Deterministic and second moment facts for dyadic sums, used by card 34.2/23. -/

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N34_2

/-- The n-th dyadic time grid of [0,T]. -/
noncomputable def dyT (T : ℝ) (n k : ℕ) : ℝ := T*k/2^n

theorem dyT_zero (T : ℝ) (n : ℕ) : dyT T n 0 = 0 := by simp [dyT]

theorem dyT_last (T : ℝ) (n : ℕ) : dyT T n (2^n) = T := by
  unfold dyT; push_cast
  exact mul_div_cancel_right₀ T (pow_ne_zero n two_ne_zero)

theorem dyT_mono {T : ℝ} (hT : 0 ≤ T) (n : ℕ) : Monotone (dyT T n) := fun i j h => by
  unfold dyT
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (Nat.cast_le.2 h) hT) (by positivity)

theorem dyT_succ_sub (T : ℝ) (n k : ℕ) : dyT T n (k+1) - dyT T n k = T/2^n := by
  unfold dyT; push_cast; ring

theorem dyT_mem {T : ℝ} (hT : 0 ≤ T) {n k : ℕ} (hk : k ≤ 2^n) : dyT T n k ∈ Icc 0 T :=
  ⟨by have := dyT_mono hT n (Nat.zero_le k); rwa [dyT_zero] at this,
    by have := dyT_mono hT n hk; rwa [dyT_last] at this⟩

theorem dyT_step_small (T : ℝ) {δ : ℝ} (hδ : 0 < δ) : ∀ᶠ n : ℕ in atTop, T/2^n < δ := by
  have h : Tendsto (fun n : ℕ => T/2^n) atTop (𝓝 0) :=
    (tendsto_pow_atTop_atTop_of_one_lt (one_lt_two (α := ℝ))).const_div_atTop T
  exact h.eventually (gt_mem_nhds hδ)

/-- A coarse point lies below the fine point of the same block, within one coarse step. -/
theorem dyT_block {T : ℝ} (hT : 0 ≤ T) {n m : ℕ} (hnm : n ≤ m) (j : ℕ) :
    dyT T n (j/2^(m-n)) ≤ dyT T m j ∧ dyT T m j - dyT T n (j/2^(m-n)) ≤ T/2^n := by
  set r := 2^(m-n) with hr
  have h2 : (2:ℝ)^m = 2^n*(r:ℝ) := by
    rw [hr]; push_cast; rw [← pow_add, Nat.add_sub_cancel' hnm]
  have hr0 : 0 < r := by positivity
  have hrR : (0:ℝ) < r := by exact_mod_cast hr0
  have hj : (j:ℝ) = (r:ℝ)*((j/r : ℕ):ℝ) + ((j%r : ℕ):ℝ) := by
    exact_mod_cast (Nat.div_add_mod j r).symm
  have hmod : ((j%r : ℕ):ℝ) ≤ (r:ℝ) := by exact_mod_cast (Nat.mod_lt j hr0).le
  have hd : dyT T m j - dyT T n (j/r) = T*((j%r : ℕ):ℝ)/(2^n*(r:ℝ)) := by
    unfold dyT
    rw [h2]
    field_simp
    linear_combination T * hj
  have h0 : 0 ≤ T*((j%r : ℕ):ℝ)/(2^n*(r:ℝ)) := by positivity
  have h1 : T*((j%r : ℕ):ℝ)/(2^n*(r:ℝ)) ≤ T/2^n := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have := mul_le_mul_of_nonneg_left hmod (mul_nonneg hT (pow_nonneg (by norm_num : (0:ℝ) ≤ 2) n))
    nlinarith
  exact ⟨by linarith, by linarith⟩

theorem dyT_block_lt {n m : ℕ} (hnm : n ≤ m) {j : ℕ} (hj : j < 2^m) : j/2^(m-n) < 2^n := by
  refine Nat.div_lt_of_lt_mul ?_
  rwa [← pow_add, Nat.sub_add_cancel hnm]

/-- Regrouping a fine sum of increments against block constant weights. -/
theorem sum_block (a G : ℕ → ℝ) {r : ℕ} (hr : 0 < r) (N : ℕ) :
    ∑ j ∈ Finset.range (N*r), a (j/r)*(G (j+1) - G j) =
      ∑ k ∈ Finset.range N, a k*(G ((k+1)*r) - G (k*r)) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, ← ih, Nat.succ_mul, Finset.sum_range_add]
    congr 1
    have h : ∀ i ∈ Finset.range r, a ((N*r+i)/r)*(G (N*r+i+1) - G (N*r+i)) =
        a N*(G (N*r+(i+1)) - G (N*r+i)) := by
      intro i hi
      have : (N*r+i)/r = N := by
        rw [add_comm, Nat.add_mul_div_right _ _ hr, Nat.div_eq_of_lt (Finset.mem_range.1 hi),
          zero_add]
      rw [this, Nat.add_assoc]
    rw [Finset.sum_congr rfl h, ← Finset.mul_sum,
      Finset.sum_range_sub (fun i => G (N*r+i)), Nat.add_zero]
    try rw [add_mul, one_mul]

theorem dyT_block_sum (a : ℕ → ℝ) (H : ℝ → ℝ) (T : ℝ) {n m : ℕ} (hnm : n ≤ m) :
    ∑ k ∈ Finset.range (2^n), a k*(H (dyT T n (k+1)) - H (dyT T n k)) =
      ∑ j ∈ Finset.range (2^m), a (j/2^(m-n))*(H (dyT T m (j+1)) - H (dyT T m j)) := by
  have hm : 2^m = 2^n * 2^(m-n) := by rw [← pow_add, Nat.add_sub_cancel' hnm]
  have h := sum_block a (fun j => H (dyT T m j)) (r := 2^(m-n)) (by positivity) (2^n)
  rw [← hm] at h
  rw [h]
  have e : ∀ k, dyT T m (k*2^(m-n)) = dyT T n k := by
    intro k
    unfold dyT
    have h2 : (2:ℝ)^m = 2^n*2^(m-n) := by rw [← pow_add, Nat.add_sub_cancel' hnm]
    rw [h2]; push_cast; field_simp
  exact Finset.sum_congr rfl fun k _ => by rw [e, e]

/-- Uniform continuity along the dyadic grids. -/
theorem dyT_osc {T : ℝ} {h : ℝ → ℝ} (hh : ContinuousOn h (Icc 0 T)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ s ∈ Icc 0 T, ∀ s' ∈ Icc 0 T, |s - s'| ≤ T/2^n → |h s - h s'| ≤ ε := by
  have hu := isCompact_Icc.uniformContinuousOn_of_continuous hh
  obtain ⟨δ, hδ, hd⟩ := Metric.uniformContinuousOn_iff_le.1 hu ε hε
  filter_upwards [dyT_step_small T hδ] with n hn s hs s' hs' hss
  have := hd s hs s' hs' (by rw [Real.dist_eq]; exact hss.trans hn.le)
  rwa [Real.dist_eq] at this

/-- Left Riemann sums on dyadic grids. -/
theorem dyT_riemann {T : ℝ} (hT : 0 ≤ T) {h : ℝ → ℝ} (hh : ContinuousOn h (Icc 0 T)) :
    Tendsto (fun n => ∑ k ∈ Finset.range (2^n), h (dyT T n k)*(T/2^n)) atTop
      (𝓝 (∫ u in (0:ℝ)..T, h u)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hε' : 0 < ε/(T+1) := div_pos hε (by linarith)
  obtain ⟨N, hN⟩ := eventually_atTop.1 (dyT_osc hh hε')
  refine ⟨N, fun n hn => ?_⟩
  have hint : ∀ k < 2^n, IntervalIntegrable h volume (dyT T n k) (dyT T n (k+1)) := by
    intro k hk
    refine ContinuousOn.intervalIntegrable (hh.mono ?_)
    rw [uIcc_of_le (dyT_mono hT n k.le_succ)]
    exact Icc_subset_Icc (dyT_mem hT hk.le).1 (dyT_mem hT (Nat.succ_le_of_lt hk)).2
  have hsum := intervalIntegral.sum_integral_adjacent_intervals (μ := volume) hint
  rw [dyT_zero, dyT_last] at hsum
  have hterm : ∀ k ∈ Finset.range (2^n),
      |h (dyT T n k)*(T/2^n) - ∫ u in dyT T n k..dyT T n (k+1), h u| ≤ ε/(T+1)*(T/2^n) := by
    intro k hk
    have hk' := Finset.mem_range.1 hk
    have hle := dyT_mono hT n k.le_succ
    have hc : h (dyT T n k)*(T/2^n) = ∫ _ in dyT T n k..dyT T n (k+1), h (dyT T n k) := by
      rw [intervalIntegral.integral_const, dyT_succ_sub, smul_eq_mul, mul_comm]
    rw [hc, ← intervalIntegral.integral_sub intervalIntegrable_const (hint k hk')]
    have hb := intervalIntegral.norm_integral_le_of_norm_le_const (a := dyT T n k)
      (b := dyT T n (k+1)) (C := ε/(T+1)) (f := fun u => h (dyT T n k) - h u) (by
        intro u hu
        rw [uIoc_of_le hle] at hu
        rw [Real.norm_eq_abs]
        refine hN n hn _ (dyT_mem hT hk'.le) u ⟨(dyT_mem hT hk'.le).1.trans hu.1.le,
          hu.2.trans (dyT_mem hT (Nat.succ_le_of_lt hk')).2⟩ ?_
        rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 hu.1.le), ← dyT_succ_sub T n k]
        exact sub_le_sub_right hu.2 _)
    rwa [Real.norm_eq_abs, dyT_succ_sub, abs_of_nonneg (div_nonneg hT (by positivity))] at hb
  rw [Real.dist_eq, ← hsum, ← Finset.sum_sub_distrib]
  calc |∑ k ∈ Finset.range (2^n),
          (h (dyT T n k)*(T/2^n) - ∫ u in dyT T n k..dyT T n (k+1), h u)|
      ≤ ∑ k ∈ Finset.range (2^n), ε/(T+1)*(T/2^n) :=
        (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum hterm)
    _ = ε/(T+1)*T := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        push_cast
        have : (2:ℝ)^n ≠ 0 := pow_ne_zero n two_ne_zero
        field_simp
    _ < ε := by
        rw [div_mul_eq_mul_div, div_lt_iff₀ (by linarith)]
        nlinarith

/-- The total variation bounds every dyadic absolute increment sum. -/
theorem dyT_variation {T : ℝ} (hT : 0 ≤ T) {v : ℝ → ℝ} (hv : BoundedVariationOn v (Icc 0 T))
    (n : ℕ) : ∑ k ∈ Finset.range (2^n), |v (dyT T n (k+1)) - v (dyT T n k)| ≤
      (eVariationOn v (Icc 0 T)).toReal := by
  have h := eVariationOn.sum_le (f := v) (s := Icc 0 T) (n := 2^n)
    (u := fun i => dyT T n (min i (2^n)))
    (fun a b hab => dyT_mono hT n (min_le_min_right _ hab))
    (fun i => dyT_mem hT (min_le_right _ _))
  have e : ∑ k ∈ Finset.range (2^n),
      edist (v (dyT T n (min (k+1) (2^n)))) (v (dyT T n (min k (2^n)))) =
      ENNReal.ofReal (∑ k ∈ Finset.range (2^n), |v (dyT T n (k+1)) - v (dyT T n k)|) := by
    rw [ENNReal.ofReal_sum_of_nonneg fun _ _ => abs_nonneg _]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk' := Finset.mem_range.1 hk
    rw [min_eq_left (Nat.succ_le_of_lt hk'), min_eq_left hk'.le, edist_dist, Real.dist_eq]
  rw [e] at h
  exact (ENNReal.ofReal_le_iff_le_toReal hv).1 h

/-- Left sums of a continuous weight against a bounded variation integrator converge. -/
theorem dyT_stieltjes {T : ℝ} (hT : 0 ≤ T) {h v : ℝ → ℝ} (hh : ContinuousOn h (Icc 0 T))
    (hv : BoundedVariationOn v (Icc 0 T)) : ∃ L, Tendsto (fun n =>
      ∑ k ∈ Finset.range (2^n), h (dyT T n k)*(v (dyT T n (k+1)) - v (dyT T n k)))
      atTop (𝓝 L) := by
  refine cauchySeq_tendsto_of_complete (Metric.cauchySeq_iff'.2 fun ε hε => ?_)
  set K := (eVariationOn v (Icc 0 T)).toReal with hK
  have hK0 : 0 ≤ K := ENNReal.toReal_nonneg
  have hε' : 0 < ε/(K+1) := div_pos hε (by linarith)
  obtain ⟨N, hN⟩ := eventually_atTop.1 (dyT_osc hh hε')
  refine ⟨N, fun m hm => ?_⟩
  rw [Real.dist_eq, dyT_block_sum (fun k => h (dyT T N k)) v T hm, ← Finset.sum_sub_distrib]
  have hterm : ∀ j ∈ Finset.range (2^m),
      |h (dyT T m j)*(v (dyT T m (j+1)) - v (dyT T m j)) -
        h (dyT T N (j/2^(m-N)))*(v (dyT T m (j+1)) - v (dyT T m j))| ≤
      ε/(K+1)*|v (dyT T m (j+1)) - v (dyT T m j)| := by
    intro j hj
    have hj' := Finset.mem_range.1 hj
    rw [← sub_mul, abs_mul]
    refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
    have hb := dyT_block hT hm j
    refine hN N le_rfl _ (dyT_mem hT hj'.le) _ (dyT_mem hT (dyT_block_lt hm hj').le) ?_
    rw [abs_of_nonneg (sub_nonneg.2 hb.1)]
    exact hb.2
  refine ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum hterm)).trans_lt ?_
  rw [← Finset.mul_sum]
  refine (mul_le_mul_of_nonneg_left (dyT_variation hT hv m) hε'.le).trans_lt ?_
  rw [div_mul_eq_mul_div, div_lt_iff₀ (by linarith)]
  nlinarith

/-- Weighted compensated squares are orthogonal. -/
theorem weighted_qv {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ}
    {B : ℝ≥0 → Ω → ℝ} (hF : IsFilteredPreBrownian B 𝓕 μ) {s : ℕ → ℝ≥0} (hs : Monotone s)
    {w : ℕ → Ω → ℝ} (hw : ∀ k, Measurable[𝓕 (s k)] (w k)) {C : ℝ} (hC : ∀ k x, |w k x| ≤ C)
    (N : ℕ) :
    Integrable (fun x => (∑ k ∈ Finset.range N,
      w k x*((B (s (k+1)) x - B (s k) x)^2 - ((s (k+1) : ℝ) - s k)))^2) μ ∧
    ∫ x, (∑ k ∈ Finset.range N,
      w k x*((B (s (k+1)) x - B (s k) x)^2 - ((s (k+1) : ℝ) - s k)))^2 ∂μ ≤
      C^2*∑ k ∈ Finset.range N, 2*((s (k+1) : ℝ) - s k)^2 := by
  have hP : IsProbabilityMeasure μ := hF.isGaussianProcess.isProbabilityMeasure
  have hpre := hF.toIsPreBrownianReal
  set Y : ℕ → Ω → ℝ := fun k x => (B (s (k+1)) x - B (s k) x)^2 - ((s (k+1) : ℝ) - s k) with hY
  have hwm : ∀ k, Measurable (w k) := fun k => (hw k).mono (𝓕.le _) le_rfl
  have hwb : ∀ k x, ‖w k x‖ ≤ C := fun k x => by rw [Real.norm_eq_abs]; exact hC k x
  have hYL2 : ∀ k, MemLp (Y k) 2 μ := fun k =>
    MathFin.QuadraticVariationL2.memLp_increment_sq_centered_two hpre _ _ _
  have hZ : ∀ k, MemLp (fun x => w k x*Y k x) 2 μ := fun k => by
    refine MemLp.of_le_mul (c := C) (hYL2 k)
      ((hwm k).aestronglyMeasurable.mul (hYL2 k).1) (Eventually.of_forall fun x => ?_)
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (hwb k x) (norm_nonneg _)
  have hint : ∀ k l, Integrable (fun x => (w k x*Y k x)*(w l x*Y l x)) μ := fun k l =>
    (hZ k).integrable_mul (hZ l)
  have hsum : MemLp (fun x => ∑ k ∈ Finset.range N, w k x*Y k x) 2 μ :=
    memLp_finsetSum _ fun k _ => hZ k
  refine ⟨hsum.integrable_sq, ?_⟩
  have hsm : ∀ k, s k ≤ s (k+1) := fun k => hs k.le_succ
  have hind : ∀ (k : ℕ) (g : Ω → ℝ), Measurable[𝓕 (s k)] g → ∀ φ : ℝ → ℝ, Measurable φ →
      ∫ x, g x*φ (B (s (k+1)) x - B (s k) x) ∂μ =
        (∫ x, g x ∂μ)*∫ x, φ (B (s (k+1)) x - B (s k) x) ∂μ := by
    intro k g hg φ hφ
    have hi := MathFin.ItoIsometryAdapted.adapted_indepFun_increment hF (hsm k) hg
    have hΔ : AEMeasurable (fun x => B (s (k+1)) x - B (s k) x) μ :=
      (hpre.hasLaw_sub (s (k+1)) (s k)).aemeasurable
    exact hi.integral_comp_mul_comp (f := fun y => y) (g := φ)
      (hg.mono (𝓕.le _) le_rfl).aemeasurable hΔ measurable_id.aestronglyMeasurable
      hφ.aestronglyMeasurable
  have hcross : ∀ k l, k < l → ∫ x, (w k x*Y k x)*(w l x*Y l x) ∂μ = 0 := by
    intro k l hkl
    have hg : Measurable[𝓕 (s l)] (fun x => (w k x*Y k x)*w l x) := by
      refine (((hw k).mono (𝓕.mono (hs hkl.le)) le_rfl).mul ?_).mul (hw l)
      exact MathFin.QuadraticVariationL2.measurable_increment_sq_sub hF (hs hkl.le)
        (hs (Nat.succ_le_of_lt hkl)) _
    have h := hind l _ hg (fun y => y^2 - ((s (l+1) : ℝ) - s l)) (by fun_prop)
    have h0 := MathFin.QuadraticVariationL2.integral_increment_centered_mean hpre (hsm l)
    rw [h0, mul_zero] at h
    rw [← h]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only [hY]; ring
  have hdiag : ∀ k, ∫ x, (w k x*Y k x)*(w k x*Y k x) ∂μ ≤ C^2*(2*((s (k+1) : ℝ) - s k)^2) := by
    intro k
    have hg : Measurable[𝓕 (s k)] (fun x => (w k x)^2) := (hw k).pow_const 2
    have h := hind k _ hg (fun y => (y^2 - ((s (k+1) : ℝ) - s k))^2) (by fun_prop)
    rw [MathFin.QuadraticVariationL2.integral_increment_sq_centered hpre (hsm k)] at h
    have e : (fun x => (w k x*Y k x)*(w k x*Y k x)) = fun x =>
        (w k x)^2*((B (s (k+1)) x - B (s k) x)^2 - ((s (k+1) : ℝ) - s k))^2 := by
      funext x; simp only [hY]; ring
    rw [e, h]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    have hb : ∀ x, (w k x)^2 ≤ C^2 := fun x => by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (hC k x) 2
    have hi : Integrable (fun x => (w k x)^2) μ :=
      (integrable_const (C^2)).mono' ((hwm k).pow_const 2).aestronglyMeasurable
        (Eventually.of_forall fun x => by
          rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact hb x)
    have := integral_mono hi (integrable_const (C^2)) hb
    simpa using this
  have hrow : ∀ k ∈ Finset.range N, ∫ x, ∑ l ∈ Finset.range N, (w k x*Y k x)*(w l x*Y l x) ∂μ ≤
      C^2*(2*((s (k+1) : ℝ) - s k)^2) := by
    intro k hk
    rw [integral_finsetSum _ fun l _ => hint k l, Finset.sum_eq_single k]
    · exact hdiag k
    · intro l _ hlk
      rcases lt_or_gt_of_ne hlk with h | h
      · rw [← hcross l k h]
        exact integral_congr_ae (Eventually.of_forall fun x => mul_comm _ _)
      · exact hcross k l h
    · exact fun h => absurd hk h
  have e : (fun x => (∑ k ∈ Finset.range N, w k x*Y k x)^2) = fun x =>
      ∑ k ∈ Finset.range N, ∑ l ∈ Finset.range N, (w k x*Y k x)*(w l x*Y l x) := by
    funext x; rw [sq, Finset.sum_mul_sum]
  change ∫ x, (∑ k ∈ Finset.range N, w k x*Y k x)^2 ∂μ ≤ _
  rw [e, integral_finsetSum _ fun k _ => integrable_finsetSum _ fun l _ => hint k l,
    Finset.mul_sum]
  exact Finset.sum_le_sum hrow

end IGBlueprint.Lib.N34_2
