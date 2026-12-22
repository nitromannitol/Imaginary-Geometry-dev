import IGBlueprint.Lib.N39_3FinHit
import IGBlueprint.Lib.N39_3FinAsm
import IGBlueprint.Lib.N39_2FinMeas
import IGBlueprint.Lib.N39_2FinTest

/-!
# Node 39.3: the mean cost of a good fork

`energyStep : EnergyStep`, by Fubini and the one-point bound at the scales `2⁻ᵏ`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric TopologicalSpace
open scoped ENNReal Real

namespace IGBlueprint.Lib.N39_3Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N39_2Fin (nearR meas_nearR meas_none)

theorem meas_joint (t : ℝ) : MeasurableSet {p : TrialRecord × ℂ | p.1 ∈ nearR p.2 t} := by
  have e : {p : TrialRecord × ℂ | p.1 ∈ nearR p.2 t} =
      ⋃ i : ℕ, ⋃ n : ℕ, nearR (denseSeq ℂ i) (1 / (n + 1)) ×ˢ ball (denseSeq ℂ i) (t - 1 / (n + 1)) := by
    ext ⟨x, w⟩
    simp only [mem_iUnion, mem_prod, mem_ball, dist_eq_norm]
    constructor
    · rintro ⟨Y, hY, v, hv, h⟩
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt (half_pos (sub_pos.2 h))
      have hn0 : (0 : ℝ) < 1 / (n + 1) := by positivity
      obtain ⟨i, hi⟩ := (denseRange_denseSeq ℂ).exists_dist_lt v hn0
      rw [dist_comm, dist_eq_norm] at hi
      refine ⟨i, n, ⟨Y, hY, v, hv, hi⟩, ?_⟩
      have h1 := norm_sub_le_norm_sub_add_norm_sub w v (denseSeq ℂ i)
      rw [norm_sub_rev v] at h1
      change ‖w - v‖ < t at h
      linarith
    · rintro ⟨i, n, ⟨Y, hY, v, hv, h⟩, h2⟩
      refine ⟨Y, hY, v, hv, ?_⟩
      have h1 := norm_sub_le_norm_sub_add_norm_sub w (denseSeq ℂ i) v
      change ‖w - v‖ < t
      linarith
  rw [e]
  exact .iUnion fun i => .iUnion fun n => (meas_nearR _ _).prod measurableSet_ball

/-- The weight of a record. -/
def rl (x : TrialRecord) (w : ℂ) : ℝ≥0∞ := x.2.elim 0 fun a => lam a.union w

theorem rl_eq (x : TrialRecord) (w : ℂ) : rl x w = ({x : TrialRecord | x.2 = none}ᶜ).indicator (fun _ => 1) x +
    ∑' k : ℕ, {x : TrialRecord | x ∈ nearR w ((1 / 2 : ℝ) ^ (k + 1))}.indicator (fun _ => (2 * k + 3 : ℝ≥0∞)) x := by
  classical
  obtain ⟨z, _ | a⟩ := x
  · have h : ∀ k : ℕ, ((z, none) : TrialRecord) ∉ {x : TrialRecord | x ∈ nearR w ((1 / 2 : ℝ) ^ (k + 1))} := by
      rintro k ⟨Y, hY, -⟩
      exact Option.some_ne_none _ hY.symm
    simp only [indicator_of_notMem (h _), tsum_zero]
    simp [rl]
  · have h : ∀ k : ℕ, ((z, some a) : TrialRecord) ∈ {x : TrialRecord | x ∈ nearR w ((1 / 2 : ℝ) ^ (k + 1))} ↔
        ∃ v ∈ a.union, ‖w - v‖ < (1 / 2 : ℝ) ^ (k + 1) := fun k => by
      constructor
      · rintro ⟨Y, hY, h⟩
        obtain rfl : a = Y := Option.some.inj hY
        exact h
      · exact fun h => ⟨a, rfl, h⟩
    rw [indicator_of_mem (by simp)]
    change lam a.union w = _
    unfold lam
    congr 1
    refine tsum_congr fun k => ?_
    by_cases hk : ∃ v ∈ a.union, ‖w - v‖ < (1 / 2 : ℝ) ^ (k + 1)
    · rw [ite_eq_left hk, indicator_of_mem ((h k).2 hk)]
    · rw [ite_eq_right hk, indicator_of_notMem (mt (h k).1 hk)]

theorem meas_live : MeasurableSet ({x : TrialRecord | x.2 = none}ᶜ) :=
  (show MeasurableSet {x : TrialRecord | x.2 = none} from measurable_snd meas_none).compl

theorem meas_rl : Measurable fun p : TrialRecord × ℂ => rl p.1 p.2 := by
  simp only [rl_eq]
  refine ((measurable_const.indicator meas_live).comp measurable_fst).add (Measurable.tsum fun k => ?_)
  exact (measurable_const (a := (2 * k + 3 : ℝ≥0∞))).indicator (meas_joint ((1 / 2 : ℝ) ^ (k + 1)))

theorem rcost_eq (g : ℂ → ℝ) (x : TrialRecord) : rcost g x = ∫⁻ w, ‖fderiv ℝ g w‖ₑ ^ 2 * rl x w := by
  obtain ⟨z, _ | a⟩ := x
  · simp [rcost, rl]
  · rfl

theorem sum_fin' {C : ℝ} (_ : 0 < C) :
    ∑' k : ℕ, (2 * k + 3 : ℝ≥0∞) * ENNReal.ofReal (C * ((1 / 2 : ℝ) ^ (k + 1)) ^ (3 / 4 : ℝ)) ≠ ∞ := by
  set q : ℝ := (1 / 2 : ℝ) ^ (3 / 4 : ℝ) with hq
  have hq0 : 0 < q := by positivity
  have hq1 : q < 1 := Real.rpow_lt_one (by norm_num) (by norm_num) (by norm_num)
  have e : ∀ k : ℕ, (2 * k + 3 : ℝ≥0∞) * ENNReal.ofReal (C * ((1 / 2 : ℝ) ^ (k + 1)) ^ (3 / 4 : ℝ)) =
      ENNReal.ofReal (2 * C * q * ((k : ℝ) ^ 1 * q ^ k) + 3 * C * q * q ^ k) := fun k => by
    have h1 : ((1 / 2 : ℝ) ^ (k + 1)) ^ (3 / 4 : ℝ) = q ^ (k + 1) := by
      rw [hq, ← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), ← Real.rpow_mul (by norm_num), mul_comm]
    have h2 : (2 * k + 3 : ℝ≥0∞) = ENNReal.ofReal (2 * k + 3) := by
      rw [ENNReal.ofReal_add (by positivity) (by norm_num), ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_natCast]
      norm_num
    rw [h1, h2, ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    ring
  simp only [e]
  have s1 : Summable fun k : ℕ => (k : ℝ) ^ 1 * q ^ k := summable_pow_mul_geometric_of_norm_lt_one 1 (by rwa [Real.norm_of_nonneg hq0.le])
  have s2 : Summable fun k : ℕ => q ^ k := summable_geometric_of_lt_one hq0.le hq1
  exact ((s1.mul_left _).add (s2.mul_left _)).tsum_ofReal_ne_top

theorem trial_fin (d : AnnularTrial) : IsFiniteMeasure (d.trial ∅ 0) := by
  have p1 := prob_zero (adm_bdd (bdd_base d.A))
  have p2 : IsFiniteMeasure (N39_2Fin.sig d.center d.radius) := by
    refine ⟨lt_of_le_of_lt ?_ ENNReal.one_lt_top⟩
    unfold N39_2Fin.sig normalize
    rw [Measure.smul_apply, smul_eq_mul]
    exact ENNReal.inv_mul_le_one _
  rw [trial_zero]
  unfold N39_2Fin.tlaw
  exact Measure.isFiniteMeasure_map _ _

/-- **The mean cost of a good fork.** -/
theorem energyStep : EnergyStep := by
  rintro d ⟨-, C, hC, hone⟩
  have hP : IsFiniteMeasure (d.trial ∅ 0) := trial_fin d
  set S : ℝ≥0∞ := d.trial ∅ 0 univ + ∑' k : ℕ, (2 * k + 3 : ℝ≥0∞) * ENNReal.ofReal (C * ((1 / 2 : ℝ) ^ (k + 1)) ^ (3 / 4 : ℝ)) with hS
  have hSf : S ≠ ∞ := ENNReal.add_ne_top.2 ⟨measure_ne_top _ _, sum_fin' hC⟩
  have key : ∀ w, ∫⁻ x in d.good, rl x w ∂d.trial ∅ 0 ≤ S := by
    intro w
    simp only [rl_eq]
    have hk : ∀ k : ℕ, Measurable fun x => {x : TrialRecord | x ∈ nearR w ((1 / 2 : ℝ) ^ (k + 1))}.indicator (fun _ => (2 * k + 3 : ℝ≥0∞)) x :=
      fun k => measurable_const.indicator (meas_nearR w _)
    rw [lintegral_add_left (measurable_const.indicator meas_live), lintegral_tsum fun k => (hk k).aemeasurable]
    refine add_le_add ?_ (ENNReal.tsum_le_tsum fun k => ?_)
    · rw [lintegral_indicator_const meas_live, one_mul]
      exact (Measure.restrict_apply_le _ _).trans (measure_mono (subset_univ _))
    · rw [show {x : TrialRecord | x ∈ nearR w ((1 / 2 : ℝ) ^ (k + 1))} = nearR w ((1 / 2 : ℝ) ^ (k + 1)) from rfl,
        lintegral_indicator_const (meas_nearR _ _), Measure.restrict_apply (meas_nearR _ _)]
      gcongr
      refine le_trans (measure_mono fun x hx => ?_) (hone w _ ⟨by positivity, pow_lt_one₀ (by norm_num) (by norm_num) (by omega)⟩)
      exact ⟨hx.2, hx.1⟩
  refine ⟨S.toReal + 1, by positivity, fun g hg _ => ?_⟩
  have hD : Measurable fun w => ‖fderiv ℝ g w‖ₑ ^ 2 := (hg.continuous_fderiv (by simp)).enorm.measurable.pow_const 2
  have hm : Measurable fun p : TrialRecord × ℂ => ‖fderiv ℝ g p.2‖ₑ ^ 2 * rl p.1 p.2 := (hD.comp measurable_snd).mul meas_rl
  have e : rcost g = fun x => ∫⁻ w, ‖fderiv ℝ g w‖ₑ ^ 2 * rl x w := funext (rcost_eq g)
  refine ⟨e ▸ hm.lintegral_prod_right', ?_⟩
  rw [e, lintegral_lintegral_swap hm.aemeasurable]
  calc _ ≤ ∫⁻ w, S * ‖fderiv ℝ g w‖ₑ ^ 2 := by
        refine lintegral_mono fun w => ?_
        have hr : Measurable fun x : TrialRecord => rl x w := meas_rl.comp measurable_prodMk_right
        rw [lintegral_const_mul _ hr, mul_comm]
        gcongr
        exact key w
    _ = S * ∫⁻ w, ‖fderiv ℝ g w‖ₑ ^ 2 := lintegral_const_mul _ hD
    _ ≤ _ := by
        gcongr
        exact ENNReal.le_ofReal_iff_toReal_le hSf (by positivity) |>.2 (by linarith)

end IGBlueprint.Lib.N39_3Fin
