import IGBlueprint.Lib.ExtZhanMaster

/-! # Almost surely the flow is controlled on the whole time axis -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open QuantumZipper (IsForwardSol fwdMap drive)
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.ExtZhan

variable {W : ℝ → ℝ} {u v t κ : ℝ}

/-- Control on the whole time axis. -/
def Tame (W : ℝ → ℝ) : Prop := ∀ u v : ℝ, 0 < u → u < v → ∃ S η : ℝ, 0 < S ∧ 0 < η ∧ ∀ t : ℝ, 0 ≤ t →
  D W v t / X W u t ≤ S * Real.exp (-(η * In W u t)) ∧ L2 W u v t ≤ S

theorem Alive.hasDerivAt_In (h : Alive W) {x : ℝ} (hx : 0 < x) (ht : 0 < t) :
    HasDerivAt (In W x) (2 / X W x t ^ 2) t := by
  have hc := h.contOn_div hx 2 2
  exact intervalIntegral.integral_hasDerivAt_right (intervalIntegrable_of_Ici hc le_rfl ht.le)
    ((hc.mono Ioi_subset_Ici_self).stronglyMeasurableAtFilter isOpen_Ioi _ ht)
    (hc.continuousAt (Ici_mem_nhds ht))

theorem Alive.contOn_In (h : Alive W) {x : ℝ} (hx : 0 < x) : ContinuousOn (In W x) (Ici 0) :=
  Alive.contOn_primitive (h.contOn_div hx 2 2)

/-- `∫ g_t'(x)^η dt / X_t² ≤ 1 / (2 η)`. -/
theorem Alive.integral_exp_In (h : Alive W) {x : ℝ} (hx : 0 < x) {η : ℝ} (hη : 0 < η) (ht : 0 ≤ t) :
    ∫ s in (0 : ℝ)..t, Real.exp (-(η * In W x s)) * (1 / X W x s ^ 2) ≤ 1 / (2 * η) := by
  have hc : ContinuousOn (fun s => Real.exp (-(η * In W x s)) * (1 / X W x s ^ 2)) (Ici 0) :=
    (Real.continuous_exp.comp_continuousOn (continuousOn_const.mul (h.contOn_In hx)).neg).mul
      (h.contOn_div hx 1 2)
  have h1 := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht
    (f := fun s => -(1 / (2 * η)) * Real.exp (-(η * In W x s)))
    (f' := fun s => Real.exp (-(η * In W x s)) * (1 / X W x s ^ 2))
    ((continuousOn_const.mul (Real.continuous_exp.comp_continuousOn
      (continuousOn_const.mul (h.contOn_In hx)).neg)).mono Icc_subset_Ici_self)
    (fun s hs => by
      have h2 := (((h.hasDerivAt_In hx hs.1).const_mul η).neg.exp).const_mul (-(1 / (2 * η)))
      refine h2.congr_deriv ?_
      have := (h.X_pos hx hs.1.le).ne'
      field_simp
      rfl)
    (intervalIntegrable_of_Ici hc le_rfl ht)
  rw [h1]
  have h0 : In W x 0 = 0 := by simp [In]
  simp only [h0, mul_zero, neg_zero, Real.exp_zero]
  have h3 : 0 ≤ 1 / (2 * η) * Real.exp (-(η * In W x t)) := by positivity
  linarith

theorem Alive.In_anti (h : Alive W) (hu : 0 < u) (huv : u ≤ v) (ht : 0 ≤ t) : In W v t ≤ In W u t := by
  have hv := hu.trans_le huv
  refine intervalIntegral.integral_mono_on ht (intervalIntegrable_of_Ici (h.contOn_div hv 2 2) le_rfl ht)
    (intervalIntegrable_of_Ici (h.contOn_div hu 2 2) le_rfl ht) fun s hs => ?_
  have h1 := h.X_pos hu hs.1
  have h2 := h.X_le hu huv hs.1
  gcongr

theorem Alive.D_mono (h : Alive W) (hu : 0 < u) (huv : u ≤ v) (ht : 0 ≤ t) : D W u t ≤ D W v t :=
  Real.exp_le_exp.2 (neg_le_neg (h.In_anti hu huv ht))

theorem Alive.L2_mono (h : Alive W) {u' v' : ℝ} (hu' : 0 < u') (huu : u' ≤ u) (huv : u ≤ v)
    (hvv : v ≤ v') (ht : 0 ≤ t) : L2 W u v t ≤ L2 W u' v' t := by
  have hu := hu'.trans_le huu
  have hv := hu.trans_le huv
  have hv' := hv.trans_le hvv
  refine intervalIntegral.integral_mono_on ht (intervalIntegrable_of_Ici (h.contOn_l2 hu hv) le_rfl ht)
    (intervalIntegrable_of_Ici (h.contOn_l2 hu' hv') le_rfl ht) fun s hs => ?_
  have a1 := one_div_le_one_div_of_le (h.X_pos hu' hs.1) (h.X_le hu' huu hs.1)
  have a2 := one_div_le_one_div_of_le (h.X_pos hu hs.1) (h.X_le hu huv hs.1)
  have a3 := one_div_le_one_div_of_le (h.X_pos hv hs.1) (h.X_le hv hvv hs.1)
  refine mul_le_mul_of_nonneg_left ?_ zero_le_two
  exact pow_le_pow_left₀ (by linarith) (by linarith) 2

/-- The global control of all points between `u` and `v`. -/
theorem Alive.ctl_of_bound (h : Alive W) (hu : 0 < u) {S η : ℝ} (hS : 0 ≤ S) (hη : 0 < η)
    (hb : ∀ t : ℝ, 0 ≤ t → D W v t / X W u t ≤ S * Real.exp (-(η * In W u t))) {y : ℝ}
    (huy : u ≤ y) (hyv : y ≤ v) (T : ℝ) : Ctl W y T (S * (1 + 1 / (2 * η))) := by
  have hy := hu.trans_le huy
  have hYb : ∀ s : ℝ, 0 ≤ s → D W y s / X W y s ≤ S * Real.exp (-(η * In W u s)) := fun s hs =>
    (div_le_div₀ D_pos.le (h.D_mono hy hyv hs) (h.X_pos hu hs) (h.X_le hu huy hs)).trans (hb s hs)
  intro t ht
  have hη' : 0 ≤ S * (1 / (2 * η)) := by positivity
  constructor
  · refine (hYb t ht.1).trans ?_
    have : Real.exp (-(η * In W u t)) ≤ 1 :=
      Real.exp_le_one_iff.2 (neg_nonpos.2 (mul_nonneg hη.le (h.In_nonneg hu ht.1)))
    nlinarith
  · have h1 : (∫ s in (0 : ℝ)..t, D W y s / X W y s ^ 3) ≤
        ∫ s in (0 : ℝ)..t, S * (Real.exp (-(η * In W u s)) * (1 / X W u s ^ 2)) := by
      have hc : ContinuousOn (fun s => Real.exp (-(η * In W u s)) * (1 / X W u s ^ 2)) (Ici 0) :=
        (Real.continuous_exp.comp_continuousOn (continuousOn_const.mul (h.contOn_In hu)).neg).mul
          (h.contOn_div hu 1 2)
      refine intervalIntegral.integral_mono_on ht.1
        (intervalIntegrable_of_Ici (h.contOn_Y3 hy) le_rfl ht.1)
        ((intervalIntegrable_of_Ici hc le_rfl ht.1).const_mul S) fun s hs => ?_
      have hXy := h.X_pos hy hs.1
      have hXu := h.X_pos hu hs.1
      have e : D W y s / X W y s ^ 3 = D W y s / X W y s * (1 / X W y s ^ 2) := by
        field_simp
      rw [e, ← mul_assoc]
      refine mul_le_mul (hYb s hs.1) ?_ (by positivity) (by positivity)
      exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ hXu.le (h.X_le hu huy hs.1) 2)
    rw [intervalIntegral.integral_const_mul] at h1
    refine h1.trans ?_
    have := mul_le_mul_of_nonneg_left (h.integral_exp_In hu hη ht.1) hS
    linarith

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
  {𝓕 : Filtration ℝ≥0 mΩ} {B : ℝ≥0 → Ω → ℝ}

theorem L2_mono_time (h : Alive W) (hu : 0 < u) (hv : 0 < v) {s : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    L2 W u v s ≤ L2 W u v t :=
  intervalIntegral.integral_mono_interval le_rfl hs hst
    (Eventually.of_forall fun _ => by positivity)
    (intervalIntegrable_of_Ici (h.contOn_l2 hu hv) le_rfl (hs.trans hst))

/-- **The two-point energy is integrable** (`κ < 4`). -/
theorem energy (hκ : 0 < κ) (hκ4 : κ < 4) : ∃ C : ℝ, 0 < C ∧ ∃ ε : ℝ, 0 < ε ∧ ∀ {Ω : Type*}
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ} {B : ℝ≥0 → Ω → ℝ},
    Frame κ P 𝓕 B → ∀ {u v : ℝ}, 0 < u → u < v → ∀ T : ℝ≥0,
    ∫⁻ ω, ENNReal.ofReal (L2 (drive κ B ω) u v T) ∂P ≤ ENNReal.ofReal (C * (v / u) ^ ε) := by
  set ε := (4 - κ) / (2 * κ) with hε
  have hε0 : 0 < ε := div_pos (by linarith) (by linarith)
  set c := ε * ((4 - κ) / 4) with hc
  have hc0 : 0 < c := mul_pos hε0 (by linarith)
  refine ⟨2 / c, by positivity, ε, hε0, fun {Ω mΩ P 𝓕 B} fr {u v} hu huv T => ?_⟩
  have hv := hu.trans huv
  have hx := pair_pos hu hv
  have hO : Ord ![u, v] ⊆ {y | ∀ i, 0 < y i} := fun y hy => hy.1
  have hq : ∀ i, ContinuousOn (fun y : Fin 2 → ℝ => 1 / y i) (Ord ![u, v]) := fun i =>
    continuousOn_const.div (continuous_apply i).continuousOn fun y hy => (hy.1 i).ne'
  have hlt : ∀ y ∈ Ord ![u, v], y 0 < y 1 := fun y hy => hy.2 0 1 (by simpa using huv)
  have hone : ∀ y ∈ Ord ![u, v], 1 ≤ mono ![-ε, ε] y := fun y hy => by
    unfold mono
    rw [Real.one_le_exp_iff]
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    have := Real.log_le_log (hy.1 0) (hlt y hy).le
    nlinarith
  have h1 := fr.super hκ hx (F := mono ![-ε, ε]) (R := fun _ => 0)
    (G := fun y => c * (1 / y 0 - 1 / y 1) ^ 2) ((contDiffOn_mono _ (n := 3)).mono hO)
    continuousOn_const (fun y _ => (mono_pos _ y).le)
    (continuousOn_const.mul (((hq 0).sub (hq 1)).pow 2)) (fun y _ => by positivity) (fun y hy => by
      rw [gen_mono _ hy.1]
      simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, zero_mul, sub_zero]
      have e0 : -ε / y 0 ^ 2 = -ε * (1 / y 0) ^ 2 := by ring
      have e1 : ε / y 1 ^ 2 = ε * (1 / y 1) ^ 2 := by ring
      have e2 : -ε / y 0 = -ε * (1 / y 0) := by ring
      have e3 : ε / y 1 = ε * (1 / y 1) := by ring
      rw [e0, e1, e2, e3]
      have hp : 1 / y 1 < 1 / y 0 := one_div_lt_one_div_of_lt (hy.1 0) (hlt y hy)
      have hq0 : 0 < 1 / y 1 := one_div_pos.2 (hy.1 1)
      have hF := hone y hy
      generalize 1 / y 0 = p at *
      generalize 1 / y 1 = q at *
      have hκε : κ * ε = (4 - κ) / 2 := by rw [hε]; field_simp
      have key : (2 - κ / 2) * (-ε * p ^ 2 + ε * q ^ 2) + κ / 2 * (-ε * p + ε * q) ^ 2 ≤
          -(c * (p - q) ^ 2) := by
        have e4 : κ / 2 * (-ε * p + ε * q) ^ 2 = ε * ((4 - κ) / 4) * (p - q) ^ 2 := by
          linear_combination (ε * (p - q) ^ 2 / 2) * hκε
        have e5 : (2 - κ / 2) * (-ε * p ^ 2 + ε * q ^ 2) =
            -(2 * (ε * ((4 - κ) / 4) * (p - q) ^ 2)) - ε * (4 - κ) * q * (p - q) := by ring
        rw [e4, e5, hc]
        have : 0 ≤ ε * (4 - κ) * q * (p - q) :=
          mul_nonneg (mul_nonneg (mul_nonneg hε0.le (by linarith)) hq0.le) (by linarith)
        linarith
      have hn : 0 ≤ c * (p - q) ^ 2 := by positivity
      nlinarith)
    (T := T) (τ := fun _ => T) (isStoppingTime_const 𝓕 T) (fun _ => le_rfl)
  have h2 := le_add_self.trans h1
  have h3 : ∀ ω, L2 (drive κ B ω) u v T = 2 / c * ∫ s in (0 : ℝ)..T,
      disc (drive κ B ω) ![u, v] (fun _ => 0) (fun y => c * (1 / y 0 - 1 / y 1) ^ 2) s := by
    intro ω
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun s _ => ?_
    simp only [disc, acc, intervalIntegral.integral_zero, neg_zero, Real.exp_zero, one_mul, Xv,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    field_simp
  simp only [h3]
  have hc2 : 0 ≤ 2 / c := by positivity
  simp only [ENNReal.ofReal_mul hc2]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine (mul_le_mul_right h2 _).trans (le_of_eq ?_)
  rw [mono_pair hu hv, Real.rpow_def_of_pos (div_pos hv hu), Real.log_div hv.ne' hu.ne']
  congr 3; ring

end IGBlueprint.Lib.ExtZhan
