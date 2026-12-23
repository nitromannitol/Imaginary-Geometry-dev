import IGBlueprint.Lib.Stm56_13
import IGBlueprint.Lib.N56_13FinPla
import IGBlueprint.Lib.N56_13FinGir
import IGBlueprint.Lib.N56_13FinRst
import IGBlueprint.Lib.N56_6Fin
import IGBlueprint.Lib.N55_1FinMss
import IGBlueprint.Lib.N55_1FinCts
import IGBlueprint.Lib.N55_1FinCnt
import IGBlueprint.Lib.N56_1FinMir

/-!
# Node 56.13: impossible angles and two different second levels

`n56_13`: the frozen statement, without hypotheses. The steps are in `N56_13FinDefs`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N56_13Fin

open IGBlueprint IGBlueprint.Lib

theorem lam_eq (k : ℝ) : lam k = π / Real.sqrt k := rfl

theorem chi_eq (k : ℝ) : chi k = 2 / Real.sqrt k - Real.sqrt k / 2 := rfl

theorem lam_two : lam 2 = π * chi 2 := by
  have hs : 0 < Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  rw [lam_eq, chi_eq]
  field_simp
  linarith

theorem chi_two_pos : 0 < chi 2 := by
  have hs : 0 < Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  rw [chi_eq, show 2 / Real.sqrt 2 - Real.sqrt 2 / 2 = Real.sqrt 2 / 2 by field_simp; linarith]
  positivity

theorem lam_eight : lam 8 = lam 2 / 2 := by
  rw [lam_eq, lam_eq, show (8 : ℝ) = 2 ^ 2 * 2 by norm_num, Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
  field_simp

/-- The angle `π` is as far as possible from the turns. -/
theorem dist_pi : lam 2 ≤ twoDistance π := by
  unfold twoDistance
  refine le_csInf (range_nonempty _) ?_
  rintro _ ⟨n, rfl⟩
  have hc := chi_two_pos
  have e : π * chi 2 - n * period 2 = lam 2 * ((1 - 2 * n : ℤ) : ℝ) := by
    rw [lam_two]; unfold period; push_cast; ring
  have hl : 0 < lam 2 := by rw [lam_two]; positivity
  have h1 : (1 : ℝ) ≤ |((1 - 2 * n : ℤ) : ℝ)| := by
    rw [← Int.cast_abs]
    exact_mod_cast Int.one_le_abs (show (1 - 2 * n : ℤ) ≠ 0 by omega)
  show lam 2 ≤ |π * chi 2 - n * period 2|
  rw [e, abs_mul, abs_of_pos hl]
  exact le_mul_of_one_le_right hl.le h1

theorem numStep : NumStep := by
  have hc := chi_two_pos
  refine ⟨ite_eq_right (not_lt.2 dist_pi), ?_, ?_⟩
  · rw [lam_two, mul_div_cancel_right₀ _ hc.ne']
  · rw [div_eq_iff hc.ne', lam_eight, lam_two]
    unfold period
    ring

theorem planeStep : PlaneStep := by
  intro μ
  have hk : flowing 2 := by unfold flowing; norm_num
  have hr : (-2 : ℝ) < -1 := by norm_num
  have hM : ¬ 1 < N56_6Fin.Mx 2 (-1) := fun h => by
    have := (N56_6Fin.lt_M hk hr).1 h
    norm_num at this
  filter_upwards [(N56_6Fin.n56_6 2 (-1) μ hk hr).1] with a ha
  refine eq_empty_iff_forall_notMem.2 fun z ⟨hz, h2⟩ => ?_
  have h1 := ha.1.1 (pt z) (by
    rintro (h | h)
    · exact hz (OnePoint.coe_injective h)
    · exact OnePoint.coe_ne_infty z h)
  have h3 : ((N56_6Fin.Mx 2 (-1) : ℕ) : ℕ∞) ≤ 1 := by exact_mod_cast not_lt.1 hM
  have h4 := h1.trans h3
  rw [h2] at h4
  exact absurd h4 (by norm_num)

theorem bankStep : BankStep := by
  intro μ
  have hK : (4 : ℝ) < 8 := by norm_num
  have hr : crit 8 < 2 := by unfold crit; norm_num
  have hp : (counterSource 8 2 μ).sector 8 := N55_1Fin.par_sector hK hr
  have hpr : (counterSource 8 2 μ).r = (2 + 2) * lam 8 := N55_1Fin.par_r hK
  have hlow : period (counterSource 8 2 μ).q / 2 < (counterSource 8 2 μ).r := by rw [hpr]; exact N55_1Fin.par_low hK hr
  have hJ : bankJ 8 2 = 1 := by unfold bankJ; norm_num
  filter_upwards [N55_1Fin.viewStep 8 _ hp, N55_1Fin.contactStep 8 _ hp hlow, N55_1Fin.miss_ae hp hlow] with x a1 a2 a3
  exact (N55_1Fin.countStep 8 2 _ _ _ _ hK hr rfl hpr a1.1 a2 a3).1.2.1 hJ

theorem firstStep : FirstStep := by
  intro μ w v hv
  have hx : v ∈ Icc (0 : ℝ) (2 * π) := by
    rcases hv with rfl | rfl
    · exact ⟨by unfold fullTurn; positivity, le_rfl⟩
    · exact ⟨le_rfl, by positivity⟩
  have h8 : (0 : ℝ) < 8 := by norm_num
  have hρ : (-2 : ℝ) < 2 := by norm_num
  filter_upwards [N56_1Fin.mirStep 8 2 μ w v le_rfl (by unfold crit; norm_num) hv, N23_1Fin.ae_allGen (w := w) (μ := μ) h8 hρ hx,
    (N20_1.n20_1_from_planeLaw 8 2 μ h8 hρ (N20_0.exists_planeLaw h8 hρ)).1 w v hx] with r a1 a2 a3
  exact ⟨a2, a3.1, a1.1 (by unfold avoid; norm_num), a1.2.2.2⟩

theorem readStep : ReadStep := by
  intro r hA hl z hz h
  have hz0 : z ≠ 0 := fun h0 => by
    have := mem_sphere_zero_iff_norm.1 hz
    rw [h0, norm_zero] at this
    exact zero_ne_one this
  exact (N38_6Fin.le_visits_disk hA hl hz0 3).1 (by exact_mod_cast h)

/-- **Node 56.13.** -/
theorem n56_13 : IGBlueprint.Lib.Stm.n56_13 :=
  frozen (assembly numStep planeStep bankStep plainStep gapStep startStep backStep firstStep readStep)

end IGBlueprint.Lib.N56_13Fin
