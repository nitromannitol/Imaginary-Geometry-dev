import IGBlueprint.Lib.ExtZhanMax

/-! # The master moment estimate -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open QuantumZipper (IsForwardSol fwdMap drive)
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.ExtZhan

variable {W : ℝ → ℝ} {u v t κ : ℝ}

/-- `-log g_t'(x)`. -/
def In (W : ℝ → ℝ) (x t : ℝ) : ℝ := ∫ s in (0 : ℝ)..t, 2 / X W x s ^ 2

/-- `-log ((X_v - X_u) / (v - u))`. -/
def Jn (W : ℝ → ℝ) (u v t : ℝ) : ℝ := ∫ s in (0 : ℝ)..t, 2 / (X W v s * X W u s)

/-- `-log` of the two-point conformal invariant at time `t`. -/
def L2 (W : ℝ → ℝ) (u v t : ℝ) : ℝ := ∫ s in (0 : ℝ)..t, 2 * (1 / X W u s - 1 / X W v s) ^ 2

theorem D_eq (x : ℝ) : D W x t = Real.exp (-In W x t) := rfl

theorem Alive.contOn_q (h : Alive W) {x : ℝ} (hx : 0 < x) :
    ContinuousOn (fun s => 1 / X W x s) (Ici 0) :=
  continuousOn_const.div (h.contOn hx) fun _ hs => (h.X_pos hx hs).ne'

theorem Alive.contOn_l2 (h : Alive W) (hu : 0 < u) (hv : 0 < v) :
    ContinuousOn (fun s => 2 * (1 / X W u s - 1 / X W v s) ^ 2) (Ici 0) :=
  continuousOn_const.mul (((h.contOn_q hu).sub (h.contOn_q hv)).pow 2)

theorem Alive.acc_rate2 (h : Alive W) (hu : 0 < u) (hv : 0 < v) (ht : 0 ≤ t) (m e e' s : ℝ) :
    acc W ![u, v] (rate2 m e e' s) t =
      m * L2 W u v t + e * In W u t + e' * In W v t + s * Jn W u v t := by
  have i1 := (intervalIntegrable_of_Ici (h.contOn_l2 hu hv) le_rfl ht).const_mul m
  have i2 := (intervalIntegrable_of_Ici (h.contOn_div hu 2 2) le_rfl ht).const_mul e
  have i3 := (intervalIntegrable_of_Ici (h.contOn_div hv 2 2) le_rfl ht).const_mul e'
  have i4 := (intervalIntegrable_of_Ici (h.contOn_div_mul hv hu 2) le_rfl ht).const_mul s
  unfold acc L2 In Jn
  rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_add i1 i2, ← intervalIntegral.integral_add (i1.add i2) i3,
    ← intervalIntegral.integral_add ((i1.add i2).add i3) i4]
  refine intervalIntegral.integral_congr fun r _ => ?_
  simp only [rate2, Xv, Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [one_div_mul_one_div, mul_comm (X W u r) (X W v r)]
  ring

/-- The two-point observable in exponential form. -/
theorem Alive.V2_eq (h : Alive W) (hu : 0 < u) (hv : 0 < v) (ht : 0 ≤ t) (m r r' e e' s : ℝ) :
    V2 W u v m r r' e e' s t = Real.exp (-(m * L2 W u v t + e * In W u t + e' * In W v t +
      s * Jn W u v t) + (r * Real.log (X W u t) + r' * Real.log (X W v t))) := by
  unfold V2 disc mono
  rw [h.acc_rate2 hu hv ht, ← Real.exp_add]
  simp [Fin.sum_univ_two, Xv]

theorem Alive.Jn_eq (h : Alive W) (hu : 0 < u) (huv : u < v) (ht : 0 ≤ t) :
    Real.log (X W v t - X W u t) = Real.log (v - u) - Jn W u v t := by
  rw [h.X_sub hu (hu.trans huv) ht, Real.log_mul (by linarith) (Real.exp_pos _).ne', Real.log_exp]
  rfl

theorem Alive.log_gap_le (h : Alive W) (hu : 0 < u) (huv : u < v) (ht : 0 ≤ t) :
    Real.log (v - u) - Jn W u v t ≤ Real.log (X W v t) := by
  rw [← h.Jn_eq hu huv ht]
  exact Real.log_le_log (by linarith [h.X_lt hu huv ht]) (by linarith [h.X_pos hu ht])

/-- The controlling observable: `e^{-m L2} ((v - u) g'(v) / X_u) ^ j g'(u) ^ {-η}`. -/
def Zm (W : ℝ → ℝ) (u v m j η t : ℝ) : ℝ :=
  Real.exp (-(m * L2 W u v t) + j * (Real.log (v - u) - In W v t - Real.log (X W u t)) +
    η * In W u t)

theorem Alive.In_nonneg (h : Alive W) {x : ℝ} (hx : 0 < x) (ht : 0 ≤ t) : 0 ≤ In W x t :=
  intervalIntegral.integral_nonneg ht fun s hs =>
    div_nonneg zero_le_two (pow_nonneg (h.X_pos hx hs.1).le _)

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
  {𝓕 : Filtration ℝ≥0 mΩ} {B : ℝ≥0 → Ω → ℝ}

theorem pair_pos (hu : 0 < u) (hv : 0 < v) : ∀ i, 0 < (![u, v] : Fin 2 → ℝ) i := fun i => by
  fin_cases i <;> simpa

/-- Adaptedness and continuity of the two-point observables. -/
theorem Frame.V2_props (fr : Frame κ P 𝓕 B) (hu : 0 < u) (hv : 0 < v) (m r r' e e' s : ℝ) :
    (∀ t : ℝ≥0, Measurable[𝓕 t] fun ω => V2 (drive κ B ω) u v m r r' e e' s t) ∧
    (∀ ω, Continuous fun t : ℝ≥0 => V2 (drive κ B ω) u v m r r' e e' s t) ∧
    ∀ (t : ℝ≥0) ω, 0 ≤ V2 (drive κ B ω) u v m r r' e e' s t := by
  have hx := pair_pos hu hv
  have hmc : ContinuousOn (mono ![r, r']) (Ord ![u, v]) :=
    (contDiffOn_mono _ (n := 3)).continuousOn.mono fun y hy => hy.1
  exact ⟨fun t => fr.measurable_disc hx (contOn_rate2 _ _ _ _) hmc t,
    fun ω => continuous_nn ((fr.alive ω).contOn_disc hx (contOn_rate2 _ _ _ _) hmc),
    fun t ω => mul_nonneg (Real.exp_pos _).le (mono_pos _ _).le⟩

theorem mono_pair (hu : 0 < u) (hv : 0 < v) (r r' : ℝ) :
    mono ![r, r'] ![u, v] = Real.exp (r * Real.log u + r' * Real.log v) := by
  simp [mono, Fin.sum_univ_two]

/-- **Master estimate.** -/
theorem master (hκ : 0 < κ) {j β : ℝ} (hβ0 : 0 < β) (hβ : β < 8 / κ - 1) (hj : β ≤ j) :
    ∃ M : ℝ, 0 ≤ M ∧ ∃ η : ℝ, 0 < η ∧ ∃ C : ℝ, 0 ≤ C ∧ ∀ m ≥ M, ∀ {Ω : Type*}
      {mΩ : MeasurableSpace Ω} {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ} {B : ℝ≥0 → Ω → ℝ},
      Frame κ P 𝓕 B → ∀ {u v : ℝ}, 0 < u → u < v →
      ∫⁻ ω, supr (fun t ω => Zm (drive κ B ω) u v m j η t) ω ∂P ≤
        ENNReal.ofReal (C * ((v / u) ^ j * ((v - u) / v) ^ β)) := by
  set b := 8 / κ - 1 with hb
  have hb0 : 0 < b := hβ0.trans hβ
  obtain ⟨θ, hθ1, hθ2⟩ := exists_between ((div_lt_one hb0).2 hβ)
  have hθ0 : 0 < θ := (div_pos hβ0 hb0).trans hθ1
  set β' := β / θ with hβ'
  have hβ'0 : 0 < β' := div_pos hβ0 hθ0
  have hβ'b : β' < b := by rw [hβ', div_lt_iff₀ hθ0]; rwa [div_lt_iff₀ hb0, mul_comm] at hθ1
  set k := j / θ with hk
  have hneg0 : β' * (κ / 2 * β' + κ / 2 - 4) < 0 := by
    refine mul_neg_of_pos_of_neg hβ'0 ?_
    have : κ * β' < κ * b := mul_lt_mul_of_pos_left hβ'b hκ
    have e : κ * b = 8 - κ := by rw [hb]; field_simp
    linarith
  set η := θ * (-(β' * (κ / 2 * β' + κ / 2 - 4)) / 4) with hη
  have hη0 : 0 < η := mul_pos hθ0 (by linarith)
  obtain ⟨M, hM, c, hc, hsl⟩ := sl (κ := κ) (r := -k) (r' := k - β') (e := -(η / θ)) (e' := k)
    (s := -(k - β')) hκ (by
      have e1 : η / θ = -(β' * (κ / 2 * β' + κ / 2 - 4)) / 4 := by
        rw [hη]; field_simp
      rw [e1]
      nlinarith)
  refine ⟨θ * M, by positivity, η, hη0, (maxC θ).toReal, ENNReal.toReal_nonneg,
    fun m hm Ω mΩ P 𝓕 B fr u v hu huv => ?_⟩
  have hP := fr.bm.isProbabilityMeasure'
  have hv := hu.trans huv
  have hmθ : m / θ ≥ M := by rw [ge_iff_le, le_div_iff₀ hθ0]; linarith
  obtain ⟨p1, p2, p3⟩ := fr.V2_props hu hv (m / θ) (-k) (k - β') (-(η / θ)) k (-(k - β'))
  have hSM : SM P 𝓕 (fun (t : ℝ≥0) ω => V2 (drive κ B ω) u v (m / θ) (-k) (k - β') (-(η / θ)) k
      (-(k - β')) t) (mono ![-k, k - β'] ![u, v]) := fun T τ hτ hτT =>
    le_self_add.trans (hsl (m / θ) hmθ fr hu hv hτ hτT)
  have hmax := max_rpow p1 p2 p3 (mono_pos _ _) hSM hθ0
  have hpt : ∀ ω, supr (fun (t : ℝ≥0) ω => Zm (drive κ B ω) u v m j η t) ω ≤
      ENNReal.ofReal (Real.exp (β * Real.log (v - u))) *
        supr (fun (t : ℝ≥0) ω => V2 (drive κ B ω) u v (m / θ) (-k) (k - β') (-(η / θ)) k
          (-(k - β')) t) ω ^ θ := by
    intro ω
    refine iSup_le fun t => ?_
    have h1 : ENNReal.ofReal (V2 (drive κ B ω) u v (m / θ) (-k) (k - β') (-(η / θ)) k
        (-(k - β')) t) ≤ supr (fun (t : ℝ≥0) ω => V2 (drive κ B ω) u v (m / θ) (-k) (k - β')
          (-(η / θ)) k (-(k - β')) t) ω :=
      le_iSup (fun t : ℝ≥0 => ENNReal.ofReal (V2 (drive κ B ω) u v (m / θ) (-k) (k - β')
        (-(η / θ)) k (-(k - β')) t)) t
    refine le_trans ?_ (mul_le_mul_right (ENNReal.rpow_le_rpow h1 hθ0.le) _)
    rw [ENNReal.ofReal_rpow_of_nonneg (p3 t ω) hθ0.le, ← ENNReal.ofReal_mul (Real.exp_pos _).le,
      (fr.alive ω).V2_eq hu hv t.coe_nonneg, ← Real.exp_mul, ← Real.exp_add]
    refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
    have h2 := (fr.alive ω).log_gap_le hu huv t.coe_nonneg
    have hjβ : 0 ≤ j - β := sub_nonneg.2 hj
    have e1 : m / θ * θ = m := by field_simp
    have e2 : k * θ = j := by rw [hk]; field_simp
    have e3 : β' * θ = β := by rw [hβ']; field_simp
    have e4 : η / θ * θ = η := by field_simp
    generalize L2 (drive κ B ω) u v t = l at *
    generalize In (drive κ B ω) u t = iu at *
    generalize In (drive κ B ω) v t = iv at *
    generalize Jn (drive κ B ω) u v t = jj at *
    generalize Real.log (X (drive κ B ω) u t) = xu at *
    generalize Real.log (X (drive κ B ω) v t) = xv at *
    generalize Real.log (v - u) = d at *
    have e5 : (-(m / θ * l + -(η / θ) * iu + k * iv + -(k - β') * jj) + (-k * xu + (k - β') * xv)) * θ
        = -(m * l) + η * iu - j * iv + (j - β) * jj - j * xu + (j - β) * xv := by
      linear_combination (-l) * e1 + iu * e4 + (-iv + jj - xu + xv) * e2 + (-jj - xv) * e3
    rw [e5]
    nlinarith [mul_le_mul_of_nonneg_left h2 hjβ]
  calc ∫⁻ ω, supr (fun (t : ℝ≥0) ω => Zm (drive κ B ω) u v m j η t) ω ∂P
      ≤ ∫⁻ ω, ENNReal.ofReal (Real.exp (β * Real.log (v - u))) *
        supr (fun (t : ℝ≥0) ω => V2 (drive κ B ω) u v (m / θ) (-k) (k - β') (-(η / θ)) k
          (-(k - β')) t) ω ^ θ ∂P := lintegral_mono hpt
    _ ≤ ENNReal.ofReal (Real.exp (β * Real.log (v - u))) *
        (maxC θ * ENNReal.ofReal (mono ![-k, k - β'] ![u, v] ^ θ)) := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        exact mul_le_mul_right hmax _
    _ = ENNReal.ofReal ((maxC θ).toReal * ((v / u) ^ j * ((v - u) / v) ^ β)) := by
        rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal (maxC_ne_top hθ2),
          mul_left_comm, ← ENNReal.ofReal_mul (Real.exp_pos _).le, mono_pair hu hv, ← Real.exp_mul,
          ← Real.exp_add]
        congr 2
        rw [Real.rpow_def_of_pos (div_pos hv hu), Real.rpow_def_of_pos (div_pos (by linarith) hv),
          Real.log_div hv.ne' hu.ne', Real.log_div (by linarith) hv.ne', ← Real.exp_add]
        congr 1
        have e2 : k * θ = j := by rw [hk]; field_simp
        have e3 : β' * θ = β := by rw [hβ']; field_simp
        linear_combination (Real.log v - Real.log u) * e2 - Real.log v * e3

end IGBlueprint.Lib.ExtZhan
