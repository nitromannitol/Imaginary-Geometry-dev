import IGBlueprint.Lib.ExtZhanGood

/-! # The clock of every point is infinite, and ratios tend to one -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open QuantumZipper (IsForwardSol fwdMap drive)
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.ExtZhan

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
  {𝓕 : Filtration ℝ≥0 mΩ} {B : ℝ≥0 → Ω → ℝ} {κ : ℝ} {W : ℝ → ℝ}

theorem Alive.In_mono (h : Alive W) {x : ℝ} (hx : 0 < x) : MonotoneOn (In W x) (Ici 0) := by
  intro s hs t ht hst
  have hc := h.contOn_div hx 2 2
  have e : In W x t = In W x s + ∫ r in s..t, 2 / X W x r ^ 2 :=
    (intervalIntegral.integral_add_adjacent_intervals (intervalIntegrable_of_Ici hc le_rfl hs)
      (intervalIntegrable_of_Ici hc hs ht)).symm
  have : 0 ≤ ∫ r in s..t, 2 / X W x r ^ 2 :=
    intervalIntegral.integral_nonneg hst fun r _ => by positivity
  linarith

/-- A bound on `D * X` forces the clock to be infinite. -/
theorem Alive.In_top (h : Alive W) {x S : ℝ} (hx : 0 < x)
    (hS : ∀ t : ℝ, 0 ≤ t → Real.exp (-In W x t) * X W x t ≤ S) : Tendsto (In W x) atTop atTop := by
  by_contra hcon
  have hb : ∃ K, ∀ t : ℝ, 0 ≤ t → In W x t ≤ K := by
    by_contra hK
    push Not at hK
    refine hcon (tendsto_atTop.2 fun K => ?_)
    obtain ⟨t, ht, hKt⟩ := hK K
    filter_upwards [eventually_ge_atTop t] with s hs
    exact hKt.le.trans (h.In_mono hx ht (ht.trans hs) hs)
  obtain ⟨K, hK⟩ := hb
  have hXb : ∀ t : ℝ, 0 ≤ t → X W x t ≤ S * Real.exp K := fun t ht => by
    have h1 := hS t ht
    have h2 : X W x t = Real.exp (-In W x t) * X W x t * Real.exp (In W x t) := by
      rw [mul_right_comm, ← Real.exp_add]; simp
    have h3 := h.X_pos hx ht
    rw [h2]
    exact mul_le_mul h1 (Real.exp_le_exp.2 (hK t ht)) (Real.exp_pos _).le
      ((mul_pos (Real.exp_pos _) h3).le.trans h1)
  set A := S * Real.exp K with hA
  have hA0 : 0 < A := (h.X_pos hx le_rfl).trans_le (hXb 0 le_rfl)
  have hlow : ∀ t : ℝ, 0 ≤ t → 2 / A ^ 2 * t ≤ In W x t := fun t ht => by
    have h1 : ∫ _ in (0 : ℝ)..t, 2 / A ^ 2 ≤ In W x t :=
      intervalIntegral.integral_mono_on ht intervalIntegrable_const
        (intervalIntegrable_of_Ici (h.contOn_div hx 2 2) le_rfl ht) fun s hs => by
          have := h.X_pos hx hs.1
          exact div_le_div_of_nonneg_left (by norm_num) (by positivity)
            (pow_le_pow_left₀ this.le (hXb s hs.1) 2)
    rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at h1
    linarith
  have hK0 : 0 ≤ K := (h.In_nonneg hx le_rfl).trans (hK 0 le_rfl)
  have h2 := (hlow ((K + 1) * A ^ 2 / 2) (by positivity)).trans (hK _ (by positivity))
  have e : 2 / A ^ 2 * ((K + 1) * A ^ 2 / 2) = K + 1 := by field_simp
  linarith

theorem Frame.ae_top_one (fr : Frame κ P 𝓕 B) (hκ : 0 < κ) {x : ℝ} (hx : 0 < x) :
    ∀ᵐ ω ∂P, Tendsto (In (drive κ B ω) x) atTop atTop := by
  have hP := fr.bm.isProbabilityMeasure'
  let y : Unit → ℝ := fun _ => x
  let R : (Unit → ℝ) → ℝ := fun y => 2 / y () ^ 2
  let r : Unit → ℝ := fun _ => 1
  have hy : ∀ i, 0 < y i := fun _ => hx
  have hR : ContinuousOn R {y | ∀ i, 0 < y i} :=
    continuousOn_const.div (by fun_prop) fun y hy => (pow_pos (hy ()) 2).ne'
  have hOp : Ord y ⊆ {y | ∀ i, 0 < y i} := fun z hz => hz.1
  have hF : ContDiffOn ℝ 3 (mono r) (Ord y) := (contDiffOn_mono r (n := 3)).mono hOp
  have hSM : SM P 𝓕 (fun (t : ℝ≥0) ω => disc (drive κ B ω) y R (mono r) t) (mono r y) :=
    fun T τ hτ hτT => le_self_add.trans (fr.super hκ hy (F := mono r) (R := R) (G := fun _ => 0) hF hR
      (fun z _ => (mono_pos _ _).le) continuousOn_const (fun _ _ => le_rfl) (fun z hz => by
        rw [gen_mono r hz.1]
        have := hz.1 ()
        simp [r, R]
        have e : mono (fun _ : Unit => (1 : ℝ)) z * ((2 - κ / 2) / z () ^ 2 + κ / 2 / z () ^ 2) =
          2 / z () ^ 2 * mono (fun _ : Unit => (1 : ℝ)) z := by field_simp; ring
        simp only [div_eq_mul_inv] at e ⊢
        linarith) hτ hτT)
  have hm1 : ∀ t : ℝ≥0, Measurable[𝓕 t] fun ω => disc (drive κ B ω) y R (mono r) t :=
    fun t => fr.measurable_disc hy hR hF.continuousOn t
  have hm2 : ∀ ω, Continuous fun t : ℝ≥0 => disc (drive κ B ω) y R (mono r) t :=
    fun ω => continuous_nn ((fr.alive ω).contOn_disc hy hR hF.continuousOn)
  have hmax := max_rpow hm1 hm2 (fun t ω => mul_nonneg (Real.exp_pos _).le (mono_pos _ _).le)
    (mono_pos _ _) hSM (θ := 1 / 2) (by norm_num)
  have hfin : ∀ᵐ ω ∂P, supr (fun (t : ℝ≥0) ω => disc (drive κ B ω) y R (mono r) t) ω ^ (1 / 2 : ℝ) < ⊤ :=
    ae_lt_top ((measurable_supr (fun t => (hm1 t).mono (𝓕.le t) le_rfl) hm2).pow_const _)
      (hmax.trans_lt (ENNReal.mul_lt_top (maxC_ne_top (by norm_num)).lt_top ENNReal.ofReal_lt_top)).ne
  filter_upwards [hfin] with ω hω
  have h := fr.alive ω
  have h1 : supr (fun (t : ℝ≥0) ω => disc (drive κ B ω) y R (mono r) t) ω ≠ ⊤ := fun e => by
    rw [e, ENNReal.top_rpow_of_pos (by norm_num)] at hω; exact absurd hω (lt_irrefl _)
  refine h.In_top hx (S := (supr (fun (t : ℝ≥0) ω => disc (drive κ B ω) y R (mono r) t) ω).toReal)
    fun t ht => ?_
  have h2 := (ENNReal.ofReal_le_iff_le_toReal h1).1
    (le_iSup (fun s : ℝ≥0 => ENNReal.ofReal (disc (drive κ B ω) y R (mono r) s)) ⟨t, ht⟩)
  refine le_trans (le_of_eq ?_) h2
  have e := Real.exp_log (h.X_pos hx ht)
  simp only [disc, mono, r, acc, In, R, Xv, y, Finset.univ_unique, Finset.sum_singleton, one_mul]
  change _ = Real.exp (-∫ s in (0 : ℝ)..t, 2 / X (drive κ B ω) x s ^ 2) *
    Real.exp (Real.log (X (drive κ B ω) x t))
  rw [e]

/-- Infinite clocks at every point. -/
theorem Frame.ae_top (fr : Frame κ P 𝓕 B) (hκ : 0 < κ) :
    ∀ᵐ ω ∂P, ∀ x : ℝ, 0 < x → Tendsto (In (drive κ B ω) x) atTop atTop := by
  have h1 : ∀ᵐ ω ∂P, ∀ n : ℕ, Tendsto (In (drive κ B ω) (n + 1 : ℝ)) atTop atTop :=
    ae_all_iff.2 fun n => fr.ae_top_one hκ (by positivity)
  filter_upwards [h1] with ω hω x hx
  obtain ⟨n, hn⟩ := exists_nat_ge x
  refine tendsto_atTop_mono' _ ?_ (hω n)
  filter_upwards [eventually_ge_atTop 0] with t ht
  exact (fr.alive ω).In_anti hx (by linarith) ht

/-- Ratios tend to one. -/
theorem Alive.ratio_tendsto (h : Alive W) (hT : Tame W) {u v : ℝ} (hu : 0 < u) (huv : u < v)
    (hI : Tendsto (In W u) atTop atTop) :
    Tendsto (fun t => X W u t / X W v t) atTop (𝓝 1) := by
  obtain ⟨S, η, hS, hη, hb⟩ := hT u v hu huv
  have hv := hu.trans huv
  have h1 : Tendsto (fun t => (v - u) * (S * Real.exp (-(η * In W u t)))) atTop (𝓝 0) := by
    have := (Real.tendsto_exp_neg_atTop_nhds_zero.comp (hI.const_mul_atTop hη))
    simpa using (this.const_mul S).const_mul (v - u)
  have h2 : Tendsto (fun t => 1 - X W u t / X W v t) atTop (𝓝 0) := by
    refine squeeze_zero' ?_ ?_ h1
    · filter_upwards [eventually_ge_atTop 0] with t ht
      rw [sub_nonneg, div_le_one (h.X_pos hv ht)]
      exact h.X_le hu huv.le ht
    · filter_upwards [eventually_ge_atTop 0] with t ht
      have a1 := h.X_pos hu ht
      have a2 := h.X_pos hv ht
      have a3 := h.X_le hu huv.le ht
      have e := h.X_sub hu hv ht
      have hJ : In W v t ≤ ∫ s in (0 : ℝ)..t, 2 / (X W v s * X W u s) :=
        intervalIntegral.integral_mono_on ht (intervalIntegrable_of_Ici (h.contOn_div hv 2 2) le_rfl ht)
          (intervalIntegrable_of_Ici (h.contOn_div_mul hv hu 2) le_rfl ht) fun s hs => by
            have b1 := h.X_pos hu hs.1
            have b2 := h.X_pos hv hs.1
            have b3 := h.X_le hu huv.le hs.1
            exact div_le_div_of_nonneg_left (by norm_num) (by positivity) (by nlinarith)
      have e2 : 1 - X W u t / X W v t = (X W v t - X W u t) / X W v t := by field_simp
      rw [e2, e]
      calc _ ≤ (v - u) * D W v t / X W u t := by
            refine div_le_div₀ (mul_nonneg (by linarith) D_pos.le) ?_ a1 a3
            exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (neg_le_neg hJ)) (by linarith)
        _ = (v - u) * (D W v t / X W u t) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (hb t ht).1 (by linarith)
  simpa using h2.const_sub 1

end IGBlueprint.Lib.ExtZhan
