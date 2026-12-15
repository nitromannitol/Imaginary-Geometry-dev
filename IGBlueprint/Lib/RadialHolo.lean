import IGBlueprint.Lib.RadialFlow
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Complex.RemovableSingularity

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped NNReal Real

namespace IGBlueprint.Lib

/-! Holomorphy of the inverse radial map.

The flow of an ODE whose field is holomorphic in space, with a quadratic
remainder bound, is complex differentiable in the initial point: the
linearized solution `J` (with `J' = v' J`, `J 0 = 1`) approximates the
difference of two solutions up to `O(|δ|²)` by Grönwall. Applied to the
time-reversed radial equation this makes `radialInv W T` holomorphic on
the disk, with derivative `exp (-T)` at zero. -/

/-- Quadratic remainder of the radial field `ζ ↦ ζ (1+ζc)/(1-ζc)`, whose
derivative is `2/(1-ζc)² - 1`. -/
theorem radQ_field_rem (c : ℂ) (hc : ‖c‖ = 1) {ρ : ℝ} (hρ : ρ < 1) {a b : ℂ}
    (ha : a ∈ closedBall (0 : ℂ) ρ) (hb : b ∈ closedBall (0 : ℂ) ρ) :
    ‖b * radQ (b * c) - a * radQ (a * c) - (2 / (1 - a * c) ^ 2 - 1) * (b - a)‖ ≤
      2 / ((1 - ρ) ^ 2 * (1 - ρ)) * ‖b - a‖ ^ 2 := by
  rw [mem_closedBall_zero_iff] at ha hb
  have hpos : 0 < 1 - ρ := by linarith
  have hp : 1 - ρ ≤ ‖1 - a * c‖ := by
    have := norm_sub_norm_le (1 : ℂ) (a * c)
    rw [norm_one, norm_mul, hc, mul_one] at this
    linarith
  have hq : 1 - ρ ≤ ‖1 - b * c‖ := by
    have := norm_sub_norm_le (1 : ℂ) (b * c)
    rw [norm_one, norm_mul, hc, mul_one] at this
    linarith
  have hp0 : (1 : ℂ) - a * c ≠ 0 := by
    intro h
    rw [h, norm_zero] at hp
    linarith
  have hq0 : (1 : ℂ) - b * c ≠ 0 := by
    intro h
    rw [h, norm_zero] at hq
    linarith
  have key : b * radQ (b * c) - a * radQ (a * c) - (2 / (1 - a * c) ^ 2 - 1) * (b - a) =
      2 * c * (b - a) ^ 2 / ((1 - a * c) ^ 2 * (1 - b * c)) := by
    unfold radQ
    rw [mul_div_assoc', mul_div_assoc', div_sub_div _ _ hq0 hp0,
      div_sub_one (pow_ne_zero 2 hp0), div_mul_eq_mul_div,
      div_sub_div _ _ (mul_ne_zero hq0 hp0) (pow_ne_zero 2 hp0),
      div_eq_div_iff (mul_ne_zero (mul_ne_zero hq0 hp0) (pow_ne_zero 2 hp0))
        (mul_ne_zero (pow_ne_zero 2 hp0) hq0)]
    ring
  have hden : (1 - ρ) ^ 2 * (1 - ρ) ≤ ‖1 - a * c‖ ^ 2 * ‖1 - b * c‖ :=
    mul_le_mul (pow_le_pow_left₀ hpos.le hp 2) hq hpos.le (by positivity)
  rw [key]
  simp only [norm_div, norm_mul, norm_pow, hc, mul_one, Complex.norm_two]
  calc 2 * ‖b - a‖ ^ 2 / (‖1 - a * c‖ ^ 2 * ‖1 - b * c‖)
      ≤ 2 * ‖b - a‖ ^ 2 / ((1 - ρ) ^ 2 * (1 - ρ)) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) hden
    _ = 2 / ((1 - ρ) ^ 2 * (1 - ρ)) * ‖b - a‖ ^ 2 := by ring

theorem gronwallBound_zero_mul (K ε x : ℝ) :
    gronwallBound 0 K ε x = ε * gronwallBound 0 K 1 x := by
  unfold gronwallBound
  split_ifs <;> ring

/-- Linearization along a trajectory: the solution `y` is approximated by
`y₀ + J (y 0 - y₀ 0)` up to a quadratic error. -/
theorem flow_linearization {v v' : ℝ → ℂ → ℂ} {S : Set ℂ} {T M B : ℝ} {K : ℝ≥0}
    {y₀ y J : ℝ → ℂ} (hT : 0 ≤ T) (hM : 0 ≤ M)
    (hlip : ∀ r, LipschitzOnWith K (v r) S)
    (hrem : ∀ r ∈ Icc 0 T, ∀ a ∈ S, ∀ b ∈ S,
      ‖v r b - v r a - v' r a * (b - a)‖ ≤ M * ‖b - a‖ ^ 2)
    (hy₀ : ∀ r ∈ Icc 0 T, HasDerivWithinAt y₀ (v r (y₀ r)) (Icc 0 T) r)
    (hy : ∀ r ∈ Icc 0 T, HasDerivWithinAt y (v r (y r)) (Icc 0 T) r)
    (hJ : ∀ r ∈ Icc 0 T, HasDerivWithinAt J (v' r (y₀ r) * J r) (Icc 0 T) r)
    (hJ0 : J 0 = 1) (hB : ∀ r ∈ Icc 0 T, ‖J r‖ ≤ B)
    (hy₀s : ∀ r ∈ Icc 0 T, y₀ r ∈ S) (hys : ∀ r ∈ Icc 0 T, y r ∈ S)
    (hgs : ∀ r ∈ Icc 0 T, y₀ r + J r * (y 0 - y₀ 0) ∈ S) :
    ‖y T - (y₀ T + J T * (y 0 - y₀ 0))‖ ≤
      M * (B * ‖y 0 - y₀ 0‖) ^ 2 * gronwallBound 0 K 1 T := by
  obtain ⟨δ, hδ⟩ : ∃ δ : ℂ, δ = y 0 - y₀ 0 := ⟨_, rfl⟩
  rw [← hδ] at hgs ⊢
  have hico : ∀ r ∈ Ico 0 T, Icc 0 T ∈ 𝓝[Ici r] r := fun r hr => Icc_mem_nhdsGE_of_mem hr
  have hg : ∀ r ∈ Icc 0 T, HasDerivWithinAt (fun r => y₀ r + J r * δ)
      (v r (y₀ r) + v' r (y₀ r) * J r * δ) (Icc 0 T) r :=
    fun r hr => (hy₀ r hr).add ((hJ r hr).mul_const δ)
  have hgb : ∀ r ∈ Ico 0 T, dist (v r (y₀ r) + v' r (y₀ r) * J r * δ)
      (v r (y₀ r + J r * δ)) ≤ M * (B * ‖δ‖) ^ 2 := by
    intro r hr
    have hr' := Ico_subset_Icc_self hr
    rw [dist_eq_norm]
    have h1 := hrem r hr' (y₀ r) (hy₀s r hr') (y₀ r + J r * δ) (hgs r hr')
    have h2 : ‖J r * δ‖ ≤ B * ‖δ‖ := by
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (hB r hr') (norm_nonneg _)
    have e : v r (y₀ r) + v' r (y₀ r) * J r * δ - v r (y₀ r + J r * δ) =
        -(v r (y₀ r + J r * δ) - v r (y₀ r) - v' r (y₀ r) * (y₀ r + J r * δ - y₀ r)) := by
      ring
    rw [e, norm_neg]
    calc _ ≤ M * ‖y₀ r + J r * δ - y₀ r‖ ^ 2 := h1
      _ ≤ M * (B * ‖δ‖) ^ 2 := by
          have e2 : y₀ r + J r * δ - y₀ r = J r * δ := by ring
          rw [e2]
          exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) h2 2) hM
  have key := dist_le_of_approx_trajectories_ODE_of_mem (v := v) (s := fun _ => S)
    (K := K) (εf := 0) (εg := M * (B * ‖δ‖) ^ 2) (δ := 0)
    (fun r _ => hlip r)
    (fun r hr => (hy r hr).continuousWithinAt)
    (fun r hr => (hy r (Ico_subset_Icc_self hr)).mono_of_mem_nhdsWithin (hico r hr))
    (fun r _ => by simp)
    (fun r hr => hys r (Ico_subset_Icc_self hr))
    (fun r hr => (hg r hr).continuousWithinAt)
    (fun r hr => (hg r (Ico_subset_Icc_self hr)).mono_of_mem_nhdsWithin (hico r hr))
    hgb
    (fun r hr => hgs r (Ico_subset_Icc_self hr))
    (by simp [hJ0, hδ]) T ⟨hT, le_rfl⟩
  rw [zero_add, sub_zero, gronwallBound_zero_mul, dist_eq_norm] at key
  exact key

/-- A quadratic bound gives a complex derivative. -/
theorem hasDerivAt_of_sq_bound {f : ℂ → ℂ} {z₀ d : ℂ} {η C : ℝ} (hη : 0 < η)
    (h : ∀ δ : ℂ, ‖δ‖ ≤ η → ‖f (z₀ + δ) - (f z₀ + d * δ)‖ ≤ C * ‖δ‖ ^ 2) :
    HasDerivAt f d z₀ := by
  rw [hasDerivAt_iff_isLittleO_nhds_zero]
  have h1 : (fun δ : ℂ => f (z₀ + δ) - f z₀ - δ • d) =O[𝓝 0] (fun δ : ℂ => ‖δ‖ ^ 2) := by
    apply Asymptotics.IsBigO.of_bound C
    filter_upwards [closedBall_mem_nhds (0 : ℂ) hη] with δ hδ
    rw [norm_pow, norm_norm, smul_eq_mul, mul_comm δ d, sub_sub]
    exact h δ (mem_closedBall_zero_iff.1 hδ)
  exact h1.trans_isLittleO (Asymptotics.isLittleO_norm_pow_id one_lt_two)

/-- Solutions of a linear equation `J' = a J` with continuous coefficient. -/
theorem linear_exists {T : ℝ} (hT : 0 ≤ T) {a : ℝ → ℂ} (ha : ContinuousOn a (Icc 0 T)) :
    ∃ J : ℝ → ℂ, J 0 = 1 ∧ ∀ r ∈ Icc 0 T, HasDerivWithinAt J (a r * J r) (Icc 0 T) r := by
  obtain ⟨A, hAe⟩ : ∃ A : ℝ → ℂ, A = a ∘ fun u => (projIcc 0 T hT u : ℝ) := ⟨_, rfl⟩
  have hA : Continuous A := by
    rw [hAe]
    exact ha.comp_continuous (continuous_subtype_val.comp continuous_projIcc)
      (fun u => (projIcc 0 T hT u).2)
  refine ⟨fun r => Complex.exp (∫ u in (0 : ℝ)..r, A u), by simp, fun r hr => ?_⟩
  have h1 := ((hA.integral_hasStrictDerivAt 0 r).hasDerivAt).cexp
  have h2 : A r = a r := by
    rw [hAe, Function.comp_apply, projIcc_of_mem hT hr]
  rw [← h2, mul_comm]
  exact h1.hasDerivWithinAt

/-! ### The time-reversed radial equation -/

/-- The radial field run backward from time `T`. -/
def revField (W : Angle) (T r : ℝ) (ζ : ℂ) : ℂ := -radField W (T - r) ζ

/-- Its space derivative. -/
def revDer (W : Angle) (T r : ℝ) (ζ : ℂ) : ℂ :=
  -(2 / (1 - ζ * cis (-W (T - r).toNNReal)) ^ 2 - 1)

theorem revField_lipschitz (W : Angle) (T r : ℝ) {ρ : ℝ} (hρ : ρ < 1) :
    LipschitzOnWith (Real.toNNReal (1 + 2 / ((1 - ρ) * (1 - ρ)))) (revField W T r)
      (closedBall 0 ρ) := by
  have hl := radQ_field_lipschitz (cis (-W (T - r).toNNReal)) (norm_cis _) hρ
  apply LipschitzOnWith.of_dist_le_mul
  intro a ha b hb
  show dist (-radField W (T - r) a) (-radField W (T - r) b) ≤ _
  rw [dist_neg_neg]
  exact hl.dist_le_mul a ha b hb

theorem revField_rem (W : Angle) (T r : ℝ) {ρ : ℝ} (hρ : ρ < 1) {a b : ℂ}
    (ha : a ∈ closedBall (0 : ℂ) ρ) (hb : b ∈ closedBall (0 : ℂ) ρ) :
    ‖revField W T r b - revField W T r a - revDer W T r a * (b - a)‖ ≤
      2 / ((1 - ρ) ^ 2 * (1 - ρ)) * ‖b - a‖ ^ 2 := by
  have h := radQ_field_rem (cis (-W (T - r).toNNReal)) (norm_cis _) hρ ha hb
  have e : revField W T r b - revField W T r a - revDer W T r a * (b - a) =
      -(b * radQ (b * cis (-W (T - r).toNNReal)) - a * radQ (a * cis (-W (T - r).toNNReal)) -
        (2 / (1 - a * cis (-W (T - r).toNNReal)) ^ 2 - 1) * (b - a)) := by
    unfold revField revDer radField
    ring
  rw [e, norm_neg]
  exact h

variable {W : Angle} {T : ℝ≥0}

theorem solOn_rev {T : ℝ} {y : ℝ → ℂ} (h : SolOn W 0 T y) :
    ∀ r ∈ Icc 0 T, HasDerivWithinAt (fun r => y (T - r)) (revField W T r (y (T - r)))
      (Icc 0 T) r := by
  intro r hr
  have hmaps : MapsTo (fun r : ℝ => T - r) (Icc 0 T) (Icc 0 T) :=
    fun r hr => ⟨by linarith [hr.2], by linarith [hr.1]⟩
  have hh : HasDerivWithinAt (fun r : ℝ => T - r) (-1) (Icc 0 T) r :=
    ((hasDerivAt_id r).const_sub T).hasDerivWithinAt
  have h1 := ((h _ (hmaps hr)).2).scomp r hh hmaps
  have h2 := h1.congr_deriv (neg_one_smul ℝ _)
  exact h2

/-- The center is a stationary point. -/
theorem solOn_zero (a b : ℝ) : SolOn W a b (fun _ => 0) := by
  intro r _
  refine ⟨?_, ?_⟩
  · show (0 : ℂ) ∈ Metric.ball (0 : ℂ) 1
    exact Metric.mem_ball_self one_pos
  · have e : radField W r 0 = 0 := by
      unfold radField
      simp
    show HasDerivWithinAt (fun _ : ℝ => (0 : ℂ)) (radField W r 0) (Icc a b) r
    rw [e]
    exact hasDerivWithinAt_const r _ 0

/-- `radialInv` is the starting point of any backward solution. -/
theorem radialInv_eq_of_solOn (hW : ContinuousOn (fun r : ℝ => W r.toNNReal) (Icc 0 (T : ℝ)))
    {z : ℂ} (hz : z ∈ D) {y : ℝ → ℂ} (hy : SolOn W 0 T y) (hyT : y T = z) :
    radialInv W T z = y 0 := by
  obtain ⟨⟨y', hy'⟩, hmap⟩ := radialInv_spec hW hz
  have h1 := radialMap_eq hy'
  have := diskSol_inj hy' (diskSol_of_solOn hy) (by rw [← h1, hmap, hyT])
    (left_mem_Icc.2 T.coe_nonneg)
  rw [← hy'.1]
  exact this

/-- `radialInv` has a complex derivative at every point of the disk: the
value at time `T` of the linearized backward equation. -/
theorem radialInv_hasDerivAt (hW : ContinuousOn (fun r : ℝ => W r.toNNReal) (Icc 0 (T : ℝ)))
    {y₀ J : ℝ → ℂ} (h₀ : SolOn W 0 T y₀) (hJ0 : J 0 = 1)
    (hJ : ∀ r ∈ Icc (0 : ℝ) T,
      HasDerivWithinAt J (revDer W T r (y₀ ((T : ℝ) - r)) * J r) (Icc 0 (T : ℝ)) r) :
    HasDerivAt (radialInv W T) (J T) (y₀ T) := by
  have hT : (0 : ℝ) ≤ T := T.coe_nonneg
  have hTm : (T : ℝ) ∈ Icc (0 : ℝ) T := ⟨hT, le_rfl⟩
  have hmaps : MapsTo (fun r : ℝ => (T : ℝ) - r) (Icc 0 (T : ℝ)) (Icc 0 (T : ℝ)) :=
    fun r hr => ⟨by linarith [hr.2], by linarith [hr.1]⟩
  have hz₀ : y₀ T ∈ D := (h₀ T hTm).1
  have hn₀ : ‖y₀ T‖ < 1 := mem_ball_zero_iff.1 (show y₀ T ∈ Metric.ball (0 : ℂ) 1 from hz₀)
  have hy₀n : ∀ r ∈ Icc (0 : ℝ) T, ‖y₀ r‖ ≤ ‖y₀ T‖ := fun r hr => h₀.norm_mono hr hTm hr.2
  have hJc : ContinuousOn J (Icc 0 (T : ℝ)) := fun r hr => (hJ r hr).continuousWithinAt
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn hJc
  have hB1 : 1 ≤ B := by
    have := hB 0 ⟨le_rfl, hT⟩
    rwa [hJ0, norm_one] at this
  obtain ⟨ρ, hρe⟩ : ∃ ρ : ℝ, ρ = (‖y₀ T‖ + 1) / 2 := ⟨_, rfl⟩
  have hρ1 : ρ < 1 := by rw [hρe]; linarith
  have hρ0 : ‖y₀ T‖ < ρ := by rw [hρe]; linarith
  obtain ⟨η, hηe⟩ : ∃ η : ℝ, η = (ρ - ‖y₀ T‖) / (B + 1) := ⟨_, rfl⟩
  have hη : 0 < η := by rw [hηe]; exact div_pos (by linarith) (by linarith)
  have hηB : B * η ≤ ρ - ‖y₀ T‖ := by
    rw [hηe, mul_div_assoc', div_le_iff₀ (by linarith)]
    nlinarith
  have hηle : η ≤ ρ - ‖y₀ T‖ := by
    have := mul_le_mul_of_nonneg_right hB1 hη.le
    linarith
  have hM : (0 : ℝ) ≤ 2 / ((1 - ρ) ^ 2 * (1 - ρ)) :=
    div_nonneg zero_le_two (mul_nonneg (sq_nonneg _) (by linarith))
  apply hasDerivAt_of_sq_bound (C := 2 / ((1 - ρ) ^ 2 * (1 - ρ)) * B ^ 2 *
    gronwallBound 0 ((Real.toNNReal (1 + 2 / ((1 - ρ) * (1 - ρ))) : ℝ≥0) : ℝ) 1 T) hη
  intro δ hδ
  have hzn : ‖y₀ T + δ‖ ≤ ρ := by
    have := norm_add_le (y₀ T) δ
    linarith
  have hz : y₀ T + δ ∈ D := by
    show y₀ T + δ ∈ Metric.ball (0 : ℂ) 1
    exact mem_ball_zero_iff.2 (by linarith)
  obtain ⟨y, hyT, hy⟩ := backward_exists hW hz
  rw [radialInv_eq_of_solOn hW hz hy hyT, radialInv_eq_of_solOn hW hz₀ h₀ rfl]
  have hyn : ∀ r ∈ Icc (0 : ℝ) T, ‖y r‖ ≤ ρ := fun r hr => by
    have : ‖y r‖ ≤ ‖y T‖ := hy.norm_mono hr hTm hr.2
    rw [hyT] at this
    linarith
  have hdiff : y ((T : ℝ) - 0) - y₀ ((T : ℝ) - 0) = δ := by
    rw [sub_zero, hyT]
    ring
  have lin := flow_linearization (v := revField W T) (v' := revDer W T)
    (S := closedBall 0 ρ) (M := 2 / ((1 - ρ) ^ 2 * (1 - ρ))) (B := B)
    (y₀ := fun r => y₀ ((T : ℝ) - r)) (y := fun r => y ((T : ℝ) - r)) (J := J) hT hM
    (fun r => revField_lipschitz W T r hρ1)
    (fun r _ a ha b hb => revField_rem W T r hρ1 ha hb)
    (solOn_rev h₀) (solOn_rev hy) hJ hJ0 hB
    (fun r hr => mem_closedBall_zero_iff.2 ((hy₀n _ (hmaps hr)).trans hρ0.le))
    (fun r hr => mem_closedBall_zero_iff.2 (hyn _ (hmaps hr)))
    (fun r hr => by
      show y₀ ((T : ℝ) - r) + J r * (y ((T : ℝ) - 0) - y₀ ((T : ℝ) - 0)) ∈ closedBall (0 : ℂ) ρ
      rw [hdiff, mem_closedBall_zero_iff]
      calc ‖y₀ ((T : ℝ) - r) + J r * δ‖ ≤ ‖y₀ ((T : ℝ) - r)‖ + ‖J r‖ * ‖δ‖ := by
            rw [← norm_mul]
            exact norm_add_le _ _
        _ ≤ ‖y₀ T‖ + B * η :=
            add_le_add (hy₀n _ (hmaps hr))
              (mul_le_mul (hB r hr) hδ (norm_nonneg _) (by linarith))
        _ ≤ ρ := by linarith)
  have hd2 : y ((T : ℝ) - 0) - y₀ ((T : ℝ) - 0) = δ := hdiff
  simp only [sub_self] at lin
  rw [hd2] at lin
  calc _ ≤ _ := lin
    _ = _ := by ring

theorem radialInv_differentiableOn
    (hW : ContinuousOn (fun r : ℝ => W r.toNNReal) (Icc 0 (T : ℝ))) :
    DifferentiableOn ℂ (radialInv W T) D := by
  intro z hz
  obtain ⟨y, hyT, hy⟩ := backward_exists hW hz
  have hT : (0 : ℝ) ≤ T := T.coe_nonneg
  have hc : ContinuousOn (fun r : ℝ => cis (-W ((T : ℝ) - r).toNNReal)) (Icc 0 (T : ℝ)) := by
    have hmaps : MapsTo (fun r : ℝ => (T : ℝ) - r) (Icc 0 (T : ℝ)) (Icc 0 (T : ℝ)) :=
      fun r hr => ⟨by linarith [hr.2], by linarith [hr.1]⟩
    unfold cis
    exact Complex.continuous_exp.comp_continuousOn
      ((Complex.continuous_ofReal.comp_continuousOn
        (hW.comp (continuousOn_const.sub continuousOn_id) hmaps).neg).mul continuousOn_const)
  have hyc : ContinuousOn (fun r => y ((T : ℝ) - r)) (Icc 0 (T : ℝ)) :=
    fun r hr => (solOn_rev hy r hr).continuousWithinAt
  have hne : ∀ r ∈ Icc (0 : ℝ) T, (1 : ℂ) - y ((T : ℝ) - r) * cis (-W ((T : ℝ) - r).toNNReal) ≠ 0 := by
    intro r hr h
    have hD : y ((T : ℝ) - r) ∈ Metric.ball (0 : ℂ) 1 :=
      (hy _ ⟨by linarith [hr.2], by linarith [hr.1]⟩).1
    have := congrArg norm (sub_eq_zero.1 h)
    rw [norm_one, norm_mul, norm_cis, mul_one] at this
    rw [mem_ball_zero_iff] at hD
    linarith
  have ha : ContinuousOn (fun r => revDer W T r (y ((T : ℝ) - r))) (Icc 0 (T : ℝ)) := by
    unfold revDer
    exact ((continuousOn_const.div ((continuousOn_const.sub (hyc.mul hc)).pow 2)
      (fun r hr => pow_ne_zero 2 (hne r hr))).sub continuousOn_const).neg
  obtain ⟨J, hJ0, hJ⟩ := linear_exists hT ha
  have := radialInv_hasDerivAt hW hy hJ0 hJ
  rw [hyT] at this
  exact this.differentiableAt.differentiableWithinAt

/-- At the center the derivative of `radialInv W T` is `exp (-T)`. -/
theorem radialInv_hasDerivAt_zero
    (hW : ContinuousOn (fun r : ℝ => W r.toNNReal) (Icc 0 (T : ℝ))) :
    HasDerivAt (radialInv W T) (Complex.exp (-(((T : ℝ) : ℂ)))) 0 := by
  have h0 : SolOn W 0 T (fun _ => 0) := solOn_zero 0 T
  have hJ : ∀ r ∈ Icc (0 : ℝ) T, HasDerivWithinAt (fun r : ℝ => Complex.exp (-(r : ℂ)))
      (revDer W T r ((fun _ : ℝ => (0 : ℂ)) ((T : ℝ) - r)) * Complex.exp (-(r : ℂ)))
      (Icc 0 (T : ℝ)) r := by
    intro r _
    have e : revDer W T r ((fun _ : ℝ => (0 : ℂ)) ((T : ℝ) - r)) = -1 := by
      unfold revDer
      norm_num
    rw [e]
    have h1 := (((hasDerivAt_id r).ofReal_comp).neg).cexp
    have h2 : HasDerivAt (fun r : ℝ => Complex.exp (-(r : ℂ))) (-1 * Complex.exp (-(r : ℂ))) r := by
      simpa using h1
    exact h2.hasDerivWithinAt
  have := radialInv_hasDerivAt hW h0 (by simp) hJ
  simpa using this

theorem radialInv_zero (hW : ContinuousOn (fun r : ℝ => W r.toNNReal) (Icc 0 (T : ℝ))) :
    radialInv W T 0 = 0 := by
  have h0 : SolOn W 0 T (fun _ : ℝ => (0 : ℂ)) := solOn_zero 0 T
  have hD : (0 : ℂ) ∈ D := by
    show (0 : ℂ) ∈ Metric.ball (0 : ℂ) 1
    exact Metric.mem_ball_self one_pos
  have := radialInv_eq_of_solOn (y := fun _ : ℝ => (0 : ℂ)) hW hD h0 rfl
  exact this

theorem radialInv_ne_zero (hW : ContinuousOn (fun r : ℝ => W r.toNNReal) (Icc 0 (T : ℝ)))
    {z : ℂ} (hz : z ∈ D) (hz0 : z ≠ 0) : radialInv W T z ≠ 0 := by
  obtain ⟨y, hyT, hy⟩ := backward_exists hW hz
  rw [radialInv_eq_of_solOn hW hz hy hyT]
  intro h
  have h1 : DiskSol W T 0 y := by
    have := diskSol_of_solOn hy
    rwa [h] at this
  have h2 : DiskSol W T 0 (fun _ => 0) := diskSol_of_solOn (solOn_zero 0 T)
  have := diskSol_unique h1 h2 ⟨T.coe_nonneg, le_rfl⟩
  rw [hyT] at this
  exact hz0 this

/-- The quotient `F(z)/z` of `F = radialInv W T`, completed by `F'(0)` at
zero (the function whose branch `logRatio` chooses), is holomorphic and
zero-free on the disk. -/
theorem radialInv_quot (hW : ContinuousOn (fun r : ℝ => W r.toNNReal) (Icc 0 (T : ℝ))) :
    DifferentiableOn ℂ
      (fun z => if z = 0 then deriv (radialInv W T) 0 else radialInv W T z / z) D ∧
    ∀ z ∈ D, (if z = 0 then deriv (radialInv W T) 0 else radialInv W T z / z) ≠ 0 := by
  have he : (fun z => if z = 0 then deriv (radialInv W T) 0 else radialInv W T z / z) =
      dslope (radialInv W T) 0 := by
    funext z
    by_cases hz : z = 0
    · rw [if_pos hz, hz, dslope_same]
    · rw [if_neg hz, dslope_of_ne _ hz, slope_def_field, radialInv_zero hW, sub_zero, sub_zero]
  constructor
  · rw [he]
    exact (Complex.differentiableOn_dslope (isOpen_ball.mem_nhds (Metric.mem_ball_self one_pos))).2
      (radialInv_differentiableOn hW)
  · intro z hz
    by_cases h : z = 0
    · rw [if_pos h, (radialInv_hasDerivAt_zero hW).deriv]
      exact Complex.exp_ne_zero _
    · rw [if_neg h]
      exact div_ne_zero (radialInv_ne_zero hW hz h) h

end IGBlueprint.Lib
