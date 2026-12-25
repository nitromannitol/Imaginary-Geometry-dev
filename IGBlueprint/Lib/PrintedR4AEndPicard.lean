import InteractingSLE.Spec.Sec2.GirsanovDensity

/-!
# An adapted solution of an integral equation whose drift starts at a stopping time
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.PrintedIV.EndPicard

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {𝓕 : Filtration ℝ≥0 mΩ} {X : ℝ≥0 → Ω → ℝ}
  {τ : Ω → ℝ≥0} {f : ℝ → ℝ} {L : ℝ≥0} {M : ℝ}

/-- The drift, switched on after `τ`. -/
def gate (τ : Ω → ℝ≥0) (f : ℝ → ℝ) (Y : ℝ≥0 → Ω → ℝ) (ω : Ω) (r : ℝ) : ℝ :=
  if (τ ω : ℝ) < r then f (Y r.toNNReal ω) else 0

def iter (X : ℝ≥0 → Ω → ℝ) (τ : Ω → ℝ≥0) (f : ℝ → ℝ) : ℕ → ℝ≥0 → Ω → ℝ
  | 0 => X
  | k + 1 => fun t ω => X t ω + ∫ r in (0 : ℝ)..t, gate τ f (iter X τ f k) ω r

theorem abs_gate_le (hM : ∀ x, |f x| ≤ M) (Y : ℝ≥0 → Ω → ℝ) (ω : Ω) (r : ℝ) :
    |gate τ f Y ω r| ≤ M := by
  unfold gate
  split_ifs
  · exact hM _
  · rw [abs_zero]
    exact (abs_nonneg _).trans (hM 0)

theorem intervalIntegrable_gate (hf : Continuous f) (hM : ∀ x, |f x| ≤ M) {Y : ℝ≥0 → Ω → ℝ}
    (ω : Ω) (hY : Continuous fun t => Y t ω) (a b : ℝ) :
    IntervalIntegrable (gate τ f Y ω) volume a b := by
  have hm : Measurable (gate τ f Y ω) :=
    Measurable.ite (measurableSet_Ioi (a := (τ ω : ℝ)))
      (hf.comp (hY.comp continuous_real_toNNReal)).measurable measurable_const
  refine (intervalIntegrable_const (c := M)).mono_fun' hm.aestronglyMeasurable ?_
  exact ae_of_all _ fun r => abs_gate_le hM Y ω r

theorem continuous_iter (hXc : ∀ ω, Continuous fun t => X t ω) (hf : Continuous f)
    (hM : ∀ x, |f x| ≤ M) (k : ℕ) (ω : Ω) : Continuous fun t => iter X τ f k t ω := by
  induction k with
  | zero => exact hXc ω
  | succ k ih =>
    exact (hXc ω).add ((intervalIntegral.continuous_primitive
      (fun a b => intervalIntegrable_gate hf hM ω ih a b) 0).comp NNReal.continuous_coe)

theorem measurable_min_stop (hτ : IsStoppingTime 𝓕 fun ω => (τ ω : WithTop ℝ≥0)) (t : ℝ≥0) :
    Measurable[𝓕 t] fun ω => min (τ ω) t := by
  have hτ' := hτ
  letI : MeasurableSpace Ω := 𝓕 t
  refine measurable_of_Iic fun i => ?_
  by_cases hi : t ≤ i
  · have e : (fun ω => min (τ ω) t) ⁻¹' Iic i = univ :=
      eq_univ_of_forall fun ω => mem_Iic.2 ((min_le_right _ _).trans hi)
    rw [e]
    exact MeasurableSet.univ
  · have e : (fun ω => min (τ ω) t) ⁻¹' Iic i = {ω | (τ ω : WithTop ℝ≥0) ≤ (i : WithTop ℝ≥0)} := by
      ext ω
      simp only [mem_preimage, mem_Iic, mem_setOf_eq, WithTop.coe_le_coe, min_le_iff, hi, or_false]
    rw [e]
    exact 𝓕.mono (le_of_not_ge hi) _ (hτ' i)

theorem measurable_iter (hXa : ∀ t, Measurable[𝓕 t] (X t)) (hXc : ∀ ω, Continuous fun t => X t ω)
    (hτ : IsStoppingTime 𝓕 fun ω => (τ ω : WithTop ℝ≥0)) (hf : Continuous f)
    (hM : ∀ x, |f x| ≤ M) (k : ℕ) (t : ℝ≥0) : Measurable[𝓕 t] (iter X τ f k t) := by
  induction k generalizing t with
  | zero => exact hXa t
  | succ k ih =>
    have hY : Measurable[(inferInstance : MeasurableSpace ℝ).prod (𝓕 t)]
        fun p : ℝ × Ω => iter X τ f k (min p.1.toNNReal t) p.2 := by
      letI : MeasurableSpace Ω := 𝓕 t
      have h := stronglyMeasurable_uncurry_of_continuous_of_stronglyMeasurable
        (u := fun (r : ℝ) (ω : Ω) => iter X τ f k (min r.toNNReal t) ω)
        (fun ω => (continuous_iter hXc hf hM k ω).comp
          (continuous_real_toNNReal.min continuous_const))
        (fun r => ((ih (min r.toNNReal t)).mono (𝓕.mono (min_le_right _ _)) le_rfl).stronglyMeasurable)
      exact h.measurable
    have hg : Measurable[(inferInstance : MeasurableSpace ℝ).prod (𝓕 t)]
        fun p : ℝ × Ω => if ((min (τ p.2) t : ℝ≥0) : ℝ) < p.1
          then f (iter X τ f k (min p.1.toNNReal t) p.2) else 0 := by
      letI : MeasurableSpace Ω := 𝓕 t
      exact Measurable.ite (measurableSet_lt
        ((measurable_min_stop hτ t).coe_nnreal_real.comp measurable_snd) measurable_fst)
        (hf.measurable.comp hY) measurable_const
    have hI : Measurable[𝓕 t] fun ω => ∫ r in Ioc (0 : ℝ) t,
        (if ((min (τ ω) t : ℝ≥0) : ℝ) < r then f (iter X τ f k (min r.toNNReal t) ω) else 0) := by
      letI : MeasurableSpace Ω := 𝓕 t
      exact (hg.stronglyMeasurable.integral_prod_left' (μ := volume.restrict (Ioc (0 : ℝ) t))).measurable
    have e : iter X τ f (k + 1) t = fun ω => X t ω + ∫ r in Ioc (0 : ℝ) t,
        (if ((min (τ ω) t : ℝ≥0) : ℝ) < r then f (iter X τ f k (min r.toNNReal t) ω) else 0) := by
      funext ω
      show X t ω + _ = _
      rw [intervalIntegral.integral_of_le t.coe_nonneg]
      congr 1
      refine setIntegral_congr_fun measurableSet_Ioc fun r hr => ?_
      have h1 : min r.toNNReal t = r.toNNReal :=
        min_eq_left (Real.toNNReal_le_iff_le_coe.2 hr.2)
      have h2 : (((min (τ ω) t : ℝ≥0) : ℝ) < r) ↔ ((τ ω : ℝ) < r) := by
        rw [NNReal.coe_min, min_lt_iff]
        exact or_iff_left (not_lt.2 hr.2)
      simp only [gate, h1, h2]
    rw [e]
    exact (hXa t).add hI

theorem dist_iter_le (hXc : ∀ ω, Continuous fun t => X t ω) (hf : LipschitzWith L f)
    (hM : ∀ x, |f x| ≤ M) (ω : Ω) (k : ℕ) (t : ℝ≥0) :
    |iter X τ f (k + 1) t ω - iter X τ f k t ω|
      ≤ M * (L : ℝ) ^ k * (t : ℝ) ^ (k + 1) / (k + 1).factorial := by
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0)
  induction k generalizing t with
  | zero =>
    have e : iter X τ f 1 t ω - iter X τ f 0 t ω = ∫ r in (0 : ℝ)..t, gate τ f X ω r := by
      simp only [iter, add_sub_cancel_left]
    rw [e, ← Real.norm_eq_abs]
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := M)
      fun r _ => abs_gate_le hM X ω r).trans_eq ?_
    rw [sub_zero, abs_of_nonneg t.coe_nonneg]
    simp
  | succ k ih =>
    have hc := fun j => continuous_iter (τ := τ) hXc hf.continuous hM j ω
    have hi := fun j => intervalIntegrable_gate (τ := τ) hf.continuous hM ω (hc j) 0 (t : ℝ)
    have e : iter X τ f (k + 2) t ω - iter X τ f (k + 1) t ω
        = ∫ r in (0 : ℝ)..t, (gate τ f (iter X τ f (k + 1)) ω r - gate τ f (iter X τ f k) ω r) := by
      rw [intervalIntegral.integral_sub (hi _) (hi _)]
      show (X t ω + _) - (X t ω + _) = _
      ring
    rw [e, ← Real.norm_eq_abs]
    set C : ℝ := M * (L : ℝ) ^ (k + 1) / (k + 1).factorial with hC
    have hb : ∀ᵐ r ∂volume, r ∈ Ioc (0 : ℝ) t →
        ‖gate τ f (iter X τ f (k + 1)) ω r - gate τ f (iter X τ f k) ω r‖ ≤ C * r ^ (k + 1) := by
      refine ae_of_all _ fun r hr => ?_
      have hC0 : 0 ≤ C * r ^ (k + 1) := by
        have := hr.1.le
        rw [hC]
        positivity
      unfold gate
      split_ifs
      · rw [← dist_eq_norm]
        refine (hf.dist_le_mul _ _).trans ?_
        rw [Real.dist_eq]
        refine (mul_le_mul_of_nonneg_left (ih r.toNNReal) L.coe_nonneg).trans_eq ?_
        rw [Real.coe_toNNReal _ hr.1.le, hC]
        ring
      · rw [sub_self, norm_zero]
        exact hC0
    refine (intervalIntegral.norm_integral_le_of_norm_le t.coe_nonneg hb
      (Continuous.intervalIntegrable (by fun_prop) _ _)).trans_eq ?_
    rw [intervalIntegral.integral_const_mul, integral_pow, hC, zero_pow (by omega), sub_zero,
      Nat.factorial_succ (k + 1)]
    push_cast
    field_simp

/-- **An adapted, continuous solution**, with the drift switched on after the stopping time. -/
theorem exists_solution (hXa : ∀ t, Measurable[𝓕 t] (X t)) (hXc : ∀ ω, Continuous fun t => X t ω)
    (hτ : IsStoppingTime 𝓕 fun ω => (τ ω : WithTop ℝ≥0)) (hf : LipschitzWith L f)
    (hM : ∀ x, |f x| ≤ M) :
    ∃ U : ℝ≥0 → Ω → ℝ, (∀ t, Measurable[𝓕 t] (U t)) ∧ (∀ ω, Continuous fun t => U t ω) ∧
      ∀ t ω, U t ω = X t ω + ∫ r in (0 : ℝ)..t, gate τ f U ω r := by
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0)
  set u : ℝ≥0 → ℕ → ℝ := fun T k => M * (L : ℝ) ^ k * (T : ℝ) ^ (k + 1) / (k + 1).factorial with hu
  have hsum : ∀ T, Summable (u T) := fun T => by
    refine Summable.of_nonneg_of_le (fun k => by rw [hu]; positivity) (fun k => ?_)
      ((Real.summable_pow_div_factorial ((L : ℝ) * T)).mul_left (M * T))
    have h1 : (k.factorial : ℝ) ≤ ((k + 1).factorial : ℝ) := by
      exact_mod_cast Nat.factorial_le k.le_succ
    have h2 : M * (L : ℝ) ^ k * (T : ℝ) ^ (k + 1) = M * T * ((L : ℝ) * T) ^ k := by
      rw [mul_pow, pow_succ]
      ring
    simp only [hu, h2, mul_div_assoc']
    exact div_le_div_of_nonneg_left (by positivity) (by positivity) h1
  set d : ℕ → ℝ≥0 → Ω → ℝ := fun k t ω => iter X τ f (k + 1) t ω - iter X τ f k t ω with hd
  set U : ℝ≥0 → Ω → ℝ := fun t ω => X t ω + ∑' k, d k t ω with hU
  have hdle : ∀ ω T k t, t ≤ T → ‖d k t ω‖ ≤ u T k := fun ω T k t ht => by
    refine (dist_iter_le hXc hf hM ω k t).trans ?_
    have : (t : ℝ) ≤ T := NNReal.coe_le_coe.2 ht
    simp only [hu]
    gcongr
  have hlim : ∀ t ω, Tendsto (fun k => iter X τ f k t ω) atTop (𝓝 (U t ω)) := fun t ω => by
    have hs : Summable fun k => d k t ω := Summable.of_norm_bounded (hsum t) fun k =>
      hdle ω t k t le_rfl
    have h := (hs.hasSum.tendsto_sum_nat).const_add (X t ω)
    refine h.congr fun n => ?_
    have e : ∑ k ∈ Finset.range n, d k t ω = iter X τ f n t ω - iter X τ f 0 t ω :=
      Finset.sum_range_sub (fun k => iter X τ f k t ω) n
    rw [e]
    show X t ω + (iter X τ f n t ω - X t ω) = _
    ring
  have hUc : ∀ ω, Continuous fun t => U t ω := fun ω => by
    refine (hXc ω).add (continuous_iff_continuousAt.2 fun t0 => ?_)
    have h : ContinuousOn (fun t => ∑' k, d k t ω) (Iic (t0 + 1)) :=
      continuousOn_tsum (fun k => ((continuous_iter hXc hf.continuous hM (k + 1) ω).sub
        (continuous_iter hXc hf.continuous hM k ω)).continuousOn) (hsum (t0 + 1))
        fun k t ht => hdle ω (t0 + 1) k t ht
    exact h.continuousAt (Iic_mem_nhds (lt_add_of_pos_right t0 one_pos))
  refine ⟨U, fun t => ?_, hUc, fun t ω => ?_⟩
  · letI : MeasurableSpace Ω := 𝓕 t
    exact measurable_of_tendsto_metrizable
      (fun k => measurable_iter hXa hXc hτ hf.continuous hM k t)
      (tendsto_pi_nhds.2 fun ω => hlim t ω)
  · refine tendsto_nhds_unique ((tendsto_add_atTop_iff_nat 1).2 (hlim t ω)) ?_
    refine Tendsto.const_add (X t ω) ?_
    refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ => M)
      (Eventually.of_forall fun k => (intervalIntegrable_gate hf.continuous hM ω
        (continuous_iter hXc hf.continuous hM k ω) _ _).def'.aestronglyMeasurable)
      (Eventually.of_forall fun k => ae_of_all _ fun r _ => abs_gate_le hM _ ω r)
      intervalIntegrable_const (ae_of_all _ fun r _ => ?_)
    unfold gate
    split_ifs
    · exact (hf.continuous.tendsto _).comp (hlim r.toNNReal ω)
    · exact tendsto_const_nhds

end IGBlueprint.PrintedIV.EndPicard
