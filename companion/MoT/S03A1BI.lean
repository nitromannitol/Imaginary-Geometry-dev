import MoT.S03A1BG

/-!
# A1b, part I: `∬ e^{(d-η) q} ≤ M`, uniformly in the scale
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real

namespace MoT.S03A1B

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X] [Nontrivial X] [MeasurableSpace X] [BorelSpace X]
  {ν : Measure X} [ν.IsAddHaarMeasure]

theorem int_pow {η : ℝ} (hη : 0 < η) (R : ℝ) :
    Integrable (fun x : X => (Iic R).indicator (fun y : ℝ => y ^ (-((Module.finrank ℝ X : ℝ) - η))) ‖x‖) ν := by
  have hd : 0 < Module.finrank ℝ X := Module.finrank_pos
  rw [integrable_fun_norm_addHaar ν (f := (Iic R).indicator fun y : ℝ => y ^ (-((Module.finrank ℝ X : ℝ) - η)))]
  have h1 : IntegrableOn (fun y : ℝ => y ^ (η - 1)) (Ioc 0 (max R 0)) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le (le_max_right _ _)).1 (intervalIntegral.intervalIntegrable_rpow' (by linarith))
  have h2 : IntegrableOn ((Ioc 0 (max R 0)).indicator fun y : ℝ => y ^ (η - 1)) (Ioi 0) :=
    (h1.integrable_indicator measurableSet_Ioc).integrableOn
  refine h2.congr_fun (fun y hy => ?_) measurableSet_Ioi
  have hy0 : 0 < y := hy
  by_cases h : y ≤ R
  · rw [indicator_of_mem (show y ∈ Ioc 0 (max R 0) from ⟨hy0, h.trans (le_max_left _ _)⟩), indicator_of_mem (show y ∈ Iic R from h),
      smul_eq_mul, ← Real.rpow_natCast, ← Real.rpow_add hy0]
    congr 1
    rw [Nat.cast_sub hd]; push_cast; ring
  · have h' : y ∉ Ioc 0 (max R 0) := fun hh => h (by
      rcases le_max_iff.1 hh.2 with h3 | h3
      · exact h3
      · linarith)
    rw [indicator_of_notMem h', indicator_of_notMem (show y ∉ Iic R from h), smul_zero]

theorem int_qd {ι : X → ℂ} (hι : Isometry ι) {K : Set X} (hK : IsCompact K) {η : ℝ} (h0 : 0 < η) (h1 : η < Module.finrank ℝ X) :
    ∃ M, 0 ≤ M ∧ ν K ≤ ENNReal.ofReal M ∧ ∀ s, ∫⁻ t in K, ∫⁻ u in K,
      ENNReal.ofReal (Real.exp (((Module.finrank ℝ X : ℝ) - η) * qd ι s t u)) ∂ν ∂ν ≤ ENNReal.ofReal M := by
  set p := (Module.finrank ℝ X : ℝ) - η with hp
  have hp0 : 0 < p := by linarith
  obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall 0
  set F : X → ℝ := fun x => (Iic (2 * R)).indicator (fun y : ℝ => y ^ (-p)) ‖x‖ with hF
  have hFi : Integrable F ν := int_pow h0 _
  set A : ℝ≥0∞ := ν K + ∫⁻ x, ENNReal.ofReal (F x) ∂ν with hA
  have hKf : ν K < ⊤ := hK.measure_lt_top
  have hAf : A < ⊤ := ENNReal.add_lt_top.2 ⟨hKf, hFi.lintegral_lt_top⟩
  have key : ∀ s, ∀ t ∈ K, ∫⁻ u in K, ENNReal.ofReal (Real.exp (p * qd ι s t u)) ∂ν ≤ A := fun s t ht => by
    have hpt : ∀ u ∈ K, ENNReal.ofReal (Real.exp (p * qd ι s t u)) ≤ 1 + ENNReal.ofReal (F (t - u)) := fun u hu => by
      have hn : ‖t - u‖ ≤ 2 * R := by
        have h2 := mem_closedBall_zero_iff.1 (hR ht)
        have h3 := mem_closedBall_zero_iff.1 (hR hu)
        linarith [norm_sub_le t u]
      have e : F (t - u) = ‖t - u‖ ^ (-p) := by rw [hF]; exact indicator_of_mem (show ‖t - u‖ ∈ Iic (2 * R) from hn) _
      have hd : ‖ι t - ι u‖ = ‖t - u‖ := by rw [← dist_eq_norm, ← dist_eq_norm, hι.dist_eq]
      have hx := Real.rpow_nonneg (norm_nonneg (t - u)) (-p)
      rw [e, ← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one hx]
      refine ENNReal.ofReal_le_ofReal ?_
      have hq : qd ι s t u ≤ max 0 (-Real.log ‖t - u‖) := by rw [← hd]; exact min_le_right _ _
      refine (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hq hp0.le)).trans ?_
      rcases le_total (-Real.log ‖t - u‖) 0 with h4 | h4
      · rw [max_eq_left h4, mul_zero, Real.exp_zero]; linarith
      · rw [max_eq_right h4]
        rcases (norm_nonneg (t - u)).eq_or_lt with h5 | h5
        · rw [← h5]; simp only [Real.log_zero, neg_zero, mul_zero, Real.exp_zero]
          linarith [Real.rpow_nonneg (le_refl (0 : ℝ)) (-p)]
        · rw [Real.rpow_def_of_pos h5]
          have : p * -Real.log ‖t - u‖ = Real.log ‖t - u‖ * -p := by ring
          rw [this]; linarith
    calc ∫⁻ u in K, ENNReal.ofReal (Real.exp (p * qd ι s t u)) ∂ν ≤ ∫⁻ u in K, (1 + ENNReal.ofReal (F (t - u))) ∂ν :=
          setLIntegral_mono' hK.measurableSet hpt
      _ = ν K + ∫⁻ u in K, ENNReal.ofReal (F (t - u)) ∂ν := by
          rw [lintegral_add_left measurable_const, setLIntegral_const, one_mul]
      _ ≤ A := by
          refine add_le_add le_rfl ((setLIntegral_le_lintegral _ _).trans (le_of_eq ?_))
          exact lintegral_sub_left_eq_self (fun x => ENNReal.ofReal (F x)) t
  refine ⟨(ν K).toReal + (A * ν K).toReal, by positivity, ?_, fun s => ?_⟩
  · rw [ENNReal.ofReal_add ENNReal.toReal_nonneg ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hKf.ne]; exact le_self_add
  · refine (setLIntegral_mono' hK.measurableSet (key s)).trans ?_
    rw [setLIntegral_const, ENNReal.ofReal_add ENNReal.toReal_nonneg ENNReal.toReal_nonneg,
      ENNReal.ofReal_toReal (ENNReal.mul_lt_top hAf hKf).ne]
    exact le_add_self

end MoT.S03A1B
