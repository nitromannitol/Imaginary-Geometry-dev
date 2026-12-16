import IGBlueprint.Lib.ChartPathSLE

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory InteractingSLE
open scoped NNReal Real ENNReal

/-! # One clock path is `IsSLEPathUpTo` for the one-point word

The right word (`sin bb > 0` at time `0`) and the left word (`sin bb < 0`). -/

namespace IGBlueprint.Lib.ChartPath

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.GapPath IGBlueprint.Lib.WinDet

variable {q ρ ε y0 A0 T : ℝ} {w g τ : ℝ → ℝ} {b : ℝ≥0 → ℝ}

theorem integral_toNNReal {F : ℝ → ℝ} {t : ℝ} (ht : 0 ≤ t) :
    ∫ s in (0 : ℝ)..t, F (s.toNNReal : ℝ) = ∫ s in (0 : ℝ)..t, F s :=
  intervalIntegral.integral_congr fun s hs => by
    rw [uIcc_of_le ht] at hs
    simp only [Real.coe_toNNReal s hs.1]

theorem intervalIntegrable_toNNReal {F : ℝ → ℝ} {t : ℝ} (ht : 0 ≤ t)
    (hF : IntervalIntegrable F volume 0 t) :
    IntervalIntegrable (fun s => F (s.toNNReal : ℝ)) volume 0 t :=
  (intervalIntegrable_congr fun s hs => by
    rw [uIoc_of_le ht] at hs
    simp only [Real.coe_toNNReal s hs.1.le]).2 hF

theorem not_threshold_one {ρ : ℝ} (hρ : -2 < ρ) (w : ℝ) (vL : Fin 0 → ℝ) (vR : Fin 1 → ℝ) :
    ¬ ForceWord.ThresholdCondition (![] : Fin 0 → ℝ) ![ρ] w vL vR := by
  unfold ForceWord.ThresholdCondition
  rw [not_or, Finset.sum_filter, Finset.sum_filter]
  simp only [Finset.univ_eq_empty, Finset.sum_empty, Fin.sum_univ_one, Matrix.cons_val_fin_one]
  refine ⟨by norm_num, ?_⟩
  split_ifs <;> linarith

theorem not_threshold_one' {ρ : ℝ} (hρ : -2 < ρ) (w : ℝ) (vL : Fin 1 → ℝ) (vR : Fin 0 → ℝ) :
    ¬ ForceWord.ThresholdCondition ![ρ] (![] : Fin 0 → ℝ) w vL vR := by
  unfold ForceWord.ThresholdCondition
  rw [not_or, Finset.sum_filter, Finset.sum_filter]
  simp only [Finset.univ_eq_empty, Finset.sum_empty, Fin.sum_univ_one, Matrix.cons_val_fin_one]
  refine ⟨?_, by norm_num⟩
  split_ifs <;> linarith

namespace ClockPath

variable (h : ClockPath q ρ ε y0 A0 w g T τ b)
include h

theorem mem_of_lt {t : ℝ≥0} (ht : (t : ℝ≥0∞) < ENNReal.ofReal (up A0 ε y0 w T)) :
    (t : ℝ) ≤ up A0 ε y0 w T := (lt_of_coe_lt_ofReal ht).le

theorem mem_Icc_of_lt {t : ℝ≥0} (ht : (t : ℝ≥0∞) < ENNReal.ofReal (up A0 ε y0 w T)) :
    τ t ∈ Icc 0 T := h.tau_mem ⟨t.coe_nonneg, h.mem_of_lt ht⟩

theorem collision_sub :
    {s : ℝ | 0 ≤ s ∧ (s.toNNReal : ℝ≥0∞) < ENNReal.ofReal (up A0 ε y0 w T) ∧
      Wh A0 ε y0 w (τ (s.toNNReal : ℝ)) = Vh A0 ε y0 w g (τ (s.toNNReal : ℝ))} ⊆
    {s : ℝ | 0 ≤ s ∧ s ≤ up A0 ε y0 w T ∧ Wh A0 ε y0 w (τ s) = Vh A0 ε y0 w g (τ s)} := by
  rintro s ⟨hs0, hs, he⟩
  have hl := h.mem_of_lt hs
  rw [Real.coe_toNNReal s hs0] at hl he
  exact ⟨hs0, hl, he⟩

/-- **The right word.** -/
theorem isSLEPathUpTo_right (hρ : -2 < ρ) (hpos : 0 < Real.sin (bb ε y0 w g 0)) :
    Sec2.IsSLEPathUpTo q (![] : Fin 0 → ℝ) ![Vh A0 ε y0 w g 0] ![] ![ρ]
      (fun t => Wh A0 ε y0 w (τ t)) ![] (fun _ t => Vh A0 ε y0 w g (τ t)) b
      (ENNReal.ofReal (up A0 ε y0 w T)) where
  w_zero := by simp [h.tau_zero, Wh_zero]
  vL_zero := fun i => i.elim0
  vR_zero := fun i => by simp [h.tau_zero]
  continuousOn_w := h.continuousOn_clock h.continuousOn_Wh
  continuousOn_vL := fun i => i.elim0
  continuousOn_vR := fun _ => h.continuousOn_clock h.continuousOn_Vh
  antitone_vL := fun _ i => i.elim0
  vL_le_w := fun _ i => i.elim0
  w_le_vR := fun ht _ => h.Wh_le_Vh hpos (h.mem_Icc_of_lt ht)
  monotone_vR := fun _ i j _ => le_rfl
  integrable_gapL := fun _ i => i.elim0
  integrable_gapR := fun {t} ht _ => intervalIntegrable_toNNReal
    (F := fun r => (Wh A0 ε y0 w (τ r) - Vh A0 ε y0 w g (τ r))⁻¹) t.coe_nonneg
    (h.integrable_gap (h.mem_of_lt ht))
  w_eq := fun {t} ht => by
    simp only [Finset.univ_eq_empty, Finset.sum_empty, Fin.sum_univ_one, Matrix.cons_val_fin_one,
      add_zero]
    rw [integral_toNNReal (F := fun r => ρ / (Wh A0 ε y0 w (τ r) - Vh A0 ε y0 w g (τ r)))
      t.coe_nonneg]
    exact h.W_eq (h.mem_of_lt ht)
  vL_eq := fun _ i => i.elim0
  vR_eq := fun {t} ht _ => by
    simp only [Matrix.cons_val_fin_one]
    rw [integral_toNNReal (F := fun r => 2 / (Vh A0 ε y0 w g (τ r) - Wh A0 ε y0 w (τ r)))
      t.coe_nonneg]
    exact h.V_eq (h.mem_of_lt ht)
  volume_collisionL := fun i => i.elim0
  volume_collisionR := fun _ => measure_mono_null h.collision_sub h.volume_collision
  not_threshold := fun _ => by
    exact not_threshold_one hρ _ _ _

/-- **The left word.** -/
theorem isSLEPathUpTo_left (hρ : -2 < ρ) (hneg : Real.sin (bb ε y0 w g 0) < 0) :
    Sec2.IsSLEPathUpTo q ![Vh A0 ε y0 w g 0] (![] : Fin 0 → ℝ) ![ρ] ![]
      (fun t => Wh A0 ε y0 w (τ t)) (fun _ t => Vh A0 ε y0 w g (τ t)) ![] b
      (ENNReal.ofReal (up A0 ε y0 w T)) where
  w_zero := by simp [h.tau_zero, Wh_zero]
  vL_zero := fun i => by simp [h.tau_zero]
  vR_zero := fun i => i.elim0
  continuousOn_w := h.continuousOn_clock h.continuousOn_Wh
  continuousOn_vL := fun _ => h.continuousOn_clock h.continuousOn_Vh
  continuousOn_vR := fun i => i.elim0
  antitone_vL := fun _ i j _ => le_rfl
  vL_le_w := fun ht _ => h.Vh_le_Wh hneg (h.mem_Icc_of_lt ht)
  w_le_vR := fun _ i => i.elim0
  monotone_vR := fun _ i => i.elim0
  integrable_gapL := fun {t} ht _ => intervalIntegrable_toNNReal
    (F := fun r => (Wh A0 ε y0 w (τ r) - Vh A0 ε y0 w g (τ r))⁻¹) t.coe_nonneg
    (h.integrable_gap (h.mem_of_lt ht))
  integrable_gapR := fun _ i => i.elim0
  w_eq := fun {t} ht => by
    simp only [Finset.univ_eq_empty, Finset.sum_empty, Fin.sum_univ_one, Matrix.cons_val_fin_one,
      add_zero]
    rw [integral_toNNReal (F := fun r => ρ / (Wh A0 ε y0 w (τ r) - Vh A0 ε y0 w g (τ r)))
      t.coe_nonneg]
    exact h.W_eq (h.mem_of_lt ht)
  vL_eq := fun {t} ht _ => by
    simp only [Matrix.cons_val_fin_one]
    rw [integral_toNNReal (F := fun r => 2 / (Vh A0 ε y0 w g (τ r) - Wh A0 ε y0 w (τ r)))
      t.coe_nonneg]
    exact h.V_eq (h.mem_of_lt ht)
  vR_eq := fun _ i => i.elim0
  volume_collisionL := fun _ => measure_mono_null h.collision_sub h.volume_collision
  volume_collisionR := fun i => i.elim0
  not_threshold := fun _ => by
    exact not_threshold_one' hρ _ _ _

end ClockPath

end IGBlueprint.Lib.ChartPath
