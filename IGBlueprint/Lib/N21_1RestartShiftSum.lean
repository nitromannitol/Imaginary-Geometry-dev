import IGBlueprint.Lib.N21_1RestartIntervalBound
import IGBlueprint.Lib.N21_1RestartShiftEnergy
import InteractingSLE.Spec.Sec2.RestartMarkov

set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N21_1Pair

open IGBlueprint.Lib.N2_2Ito IGBlueprint.Lib.N2_2Avg
open InteractingSLE.Sec2.Restart

/-- The terminal original-clock sum after a finite stopping time has the
same limit as the relative-clock sum on the shifted stopped noise. -/
theorem tendsto_restart_predSum_diff {Ω : Type} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ}
    {Y : ℝ≥0 → Ω → ℝ} {τ : Ω → ℝ≥0∞} (hY : IsSqMart F P Y (clockA τ)) (hτ : Measurable τ)
    (hYc : ∀ ω,Continuous (Y · ω)) {T : Ω → ℝ≥0} (hT : IsStoppingTime F (fun ω => (T ω:WithTop ℝ≥0)))
    {g k : Ω → ℝ → ℝ} {Kg Kk : ℝ}
    (hgm : ∀ ω,MemLp (g ω) 2 (volume.restrict (Ioi 0)))
    (hgb : ∀ ω,∫ u in Ioi 0,g ω u^2 ≤ Kg)
    (hga : ∀ n j,Measurable[(hT.max (isStoppingTime_const F (gridT n j))).measurableSpace] (coef g n j))
    (hk : IsIntegrand (restartFiltration F T hT) k Kk)
    (he : ∀ᵐ ω ∂P,∀ u>0,k ω u=g ω ((T ω:ℝ)+u)) :
    TendstoInMeasure P (fun n ω => predSum Y g n ω-
      predSum (fun t ω => Y (min t (T ω)) ω) g n ω-
      predSum (fun t ω => Y (T ω+t) ω-Y (T ω) ω) k n ω) atTop 0 := by
  let I (n : ℕ) := Sum (Fin ((n+1)^2)) (Fin ((n+1)^2))
  let s (n : ℕ) (i : I n) (ω : Ω) := Sum.elim (fun j : Fin ((n+1)^2) => max (T ω) (gridT n j)) (fun j : Fin ((n+1)^2) => T ω+gridT n j) i
  let t (n : ℕ) (i : I n) (ω : Ω) := Sum.elim (fun j : Fin ((n+1)^2) => max (T ω) (gridT n (j+1))) (fun j : Fin ((n+1)^2) => T ω+gridT n (j+1)) i
  let c (n : ℕ) (i : I n) (ω : Ω) := Sum.elim (fun j : Fin ((n+1)^2) => coef g n j ω) (fun j : Fin ((n+1)^2) => -coef k n j ω) i
  have hs (n : ℕ) (i : I n) : IsStoppingTime F (fun ω => (s n i ω:WithTop ℝ≥0)) := by
    cases i with
    | inl j => simpa only [s,Sum.elim_inl,WithTop.coe_max] using hT.max (isStoppingTime_const F (gridT n j))
    | inr j => exact isStoppingTime_add_const hT _
  have ht (n : ℕ) (i : I n) : IsStoppingTime F (fun ω => (t n i ω:WithTop ℝ≥0)) := by
    cases i with
    | inl j => simpa only [t,Sum.elim_inl,WithTop.coe_max] using hT.max (isStoppingTime_const F (gridT n (j+1)))
    | inr j => exact isStoppingTime_add_const hT _
  have hc (n : ℕ) (i : I n) : Measurable[(hs n i).measurableSpace] (c n i) := by
    cases i with
    | inl j => exact hga n j
    | inr j => exact (hk.adapted n j).measurable.neg
  have hst (n : ℕ) (i : I n) (ω : Ω) : s n i ω ≤ t n i ω := by
    cases i with
    | inl j => exact max_le_max_left _ (gridT_mono n (Nat.le_succ _))
    | inr j => exact add_le_add_right (gridT_mono n (Nat.le_succ _)) _
  have hw (n : ℕ) (i : I n) (ω : Ω) : (t n i ω:ℝ)-(s n i ω:ℝ) ≤ 1 := by
    cases i with
    | inl j =>
      simp only [s,t,Sum.elim_inl,NNReal.coe_max,coe_gridT,grid_succ]
      have h := restartGrid_mesh_le_one n
      rcases le_total (T ω:ℝ) (grid n j) with hh | hh
      · rw [max_eq_right hh,max_eq_right (hh.trans (le_add_of_nonneg_right (mesh_pos n).le))];linarith
      · rw [max_eq_left hh]
        rcases le_total (T ω:ℝ) (grid n j+mesh n) with hhh | hhh <;> simp [max_eq_right hhh,max_eq_left hhh] <;> linarith
    | inr j =>
      simp only [s,t,Sum.elim_inr,NNReal.coe_add,coe_gridT,grid_succ]
      linarith [restartGrid_mesh_le_one n]
  let C (n : ℕ) := max |1+Kg*((n:ℝ)+1)| |1+Kk*((n:ℝ)+1)|
  have hcb (n : ℕ) (i : I n) (ω : Ω) : |c n i ω| ≤ C n := by
    cases i with
    | inl j => exact (abs_avgB_le n j (hgm ω) (hgb ω)).trans ((le_abs_self _).trans (le_max_left _ _))
    | inr j => simpa only [c,Sum.elim_inr,abs_neg] using (hk.abs_coef_le n j ω).trans ((le_abs_self _).trans (le_max_right _ _))
  have hB (n : ℕ) := restartIntervalSum_energy_le hY hτ hYc (hs n) (ht n) (hc n) (hst n)
    (W := 1) (C := C n) zero_le_one ((abs_nonneg _).trans (le_max_left _ _)) (hw n) (hcb n)
  let E (n : ℕ) (ω : Ω) := ∫ u in below τ ω,(restartIntervalStep (s n) (t n) (c n) ω u)^2
  have hEm (n : ℕ) : Measurable (E n) := measurable_restartIntervalStep_energy hτ
    (fun i => measurable_coe_nnreal_ennreal_iff.1 (hs n i).measurable') (fun i => measurable_coe_nnreal_ennreal_iff.1 (ht n i).measurable')
    (fun i => (hc n i).mono (hs n i).measurableSpace_le le_rfl)
  have hEqStep (n : ℕ) (ω : Ω) (u : ℝ) : restartIntervalStep (s n) (t n) (c n) ω u=
      (Ioi (T ω:ℝ)).indicator (fun v => stepF n (g ω) v-stepF n (k ω) (v-(T ω:ℝ))) u := by
    unfold restartIntervalStep
    rw [Fintype.sum_sum_type]
    have he₁ : (∑ i : Fin ((n+1)^2),(Ioc (s n (.inl i) ω:ℝ) (t n (.inl i) ω:ℝ)).indicator (fun _ => c n (.inl i) ω) u) = (Ioi (T ω:ℝ)).indicator (stepF n (g ω)) u := by
      simpa only [s,t,c,Sum.elim_inl,NNReal.coe_max,coe_gridT,coef] using restart_oldStep n (g ω) (T ω) u
    have he₂ : (∑ i : Fin ((n+1)^2),(Ioc (s n (.inr i) ω:ℝ) (t n (.inr i) ω:ℝ)).indicator (fun _ => c n (.inr i) ω) u) = -(Ioi (T ω:ℝ)).indicator (fun v => stepF n (k ω) (v-(T ω:ℝ))) u := by
      rw [← restart_newStep n (k ω) (T ω) u,← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro i hi
      simp only [s,t,c,Sum.elim_inr,NNReal.coe_add,coe_gridT,coef]
      by_cases hh : u∈Ioc ((T ω:ℝ)+grid n i) ((T ω:ℝ)+grid n (i+1)) <;> simp [hh]
    rw [he₁,he₂]
    by_cases h : u∈Ioi (T ω:ℝ) <;> simp [h,sub_eq_add_neg]
  have hE (ω : Ω) (hw : ∀ u>0,k ω u=g ω ((T ω:ℝ)+u)) (n : ℕ) : E n ω ≤ 
      2*(∫ u in Ioi 0,(stepF n (g ω) u-g ω u)^2)+2*∫ u in Ioi 0,(stepF n (k ω) u-k ω u)^2 := by
    simp only [E,hEqStep]
    exact restart_step_error (hgm ω) (hk.memLp ω) (T ω) hw n (below τ ω) (measurableSet_below τ ω)
  have hE0 (n : ℕ) (ω : Ω) : 0 ≤ E n ω := integral_nonneg fun _ => sq_nonneg _
  have hEL : ∀ᵐ ω ∂P,Tendsto (fun n => E n ω) atTop (𝓝 0) := by
    filter_upwards [he] with ω hω
    have hl := ((tendsto_stepF (hgm ω)).const_mul 2).add ((tendsto_stepF (hk.memLp ω)).const_mul 2)
    simp only [mul_zero,add_zero] at hl
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hl (fun n => hE0 n ω) (hE ω hω)
  have hEL' : Tendsto (fun n => ∫ ω,E n ω ∂P) atTop (𝓝 0) := by
    have hd (n : ℕ) : ∀ᵐ ω ∂P,‖E n ω‖ ≤ 8*(Kg+Kk) := by
      filter_upwards [he] with ω hω
      rw [Real.norm_eq_abs,abs_of_nonneg (hE0 n ω)]
      have h1 := setIntegral_sq_stepF_sub_self_le (hgm ω) (hgb ω) n
      have h2 := setIntegral_sq_stepF_sub_self_le (hk.memLp ω) (hk.bound ω) n
      linarith [hE ω hω n]
    simpa using tendsto_integral_of_dominated_convergence (fun _ : Ω => 8*(Kg+Kk)) (fun n => (hEm n).aestronglyMeasurable) (integrable_const _) hd hEL
  have hZL : Tendsto (fun n => ∫ ω,(restartIntervalSum Y (s n) (t n) (c n) ω)^2 ∂P) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hEL' (fun _ => integral_nonneg fun _ => sq_nonneg _) (fun n => (hB n).2)
  have hZn : Tendsto (fun n => eLpNorm (restartIntervalSum Y (s n) (t n) (c n)) 2 P) atTop (𝓝 0) := by
    simp_rw [eLpNorm_two_eq_sqrt (hB _).1]
    simpa only [Function.comp_def,Real.sqrt_zero,ENNReal.ofReal_zero] using (ENNReal.continuous_ofReal.tendsto _).comp hZL.sqrt
  have hZM : TendstoInMeasure P (fun n => restartIntervalSum Y (s n) (t n) (c n)) atTop 0 :=
    tendstoInMeasure_of_tendsto_eLpNorm two_ne_zero (fun n => (hB n).1.aestronglyMeasurable) aestronglyMeasurable_zero (by simpa using hZn)
  apply hZM.congr_left
  intro n
  exact ae_of_all _ fun ω => by
    unfold restartIntervalSum
    rw [Fintype.sum_sum_type]
    simp only [s,t,c,Sum.elim_inl,Sum.elim_inr,neg_mul,Finset.sum_neg_distrib]
    have hOld : (∑ j : Fin ((n+1)^2),coef g n j ω*(Y (max (T ω) (gridT n (j+1))) ω-Y (max (T ω) (gridT n j)) ω)) =
      predSum Y g n ω-predSum (fun t ω => Y (min t (T ω)) ω) g n ω := by
      rw [Fin.sum_univ_eq_sum_range (fun j : ℕ => coef g n j ω*(Y (max (T ω) (gridT n (j+1))) ω-Y (max (T ω) (gridT n j)) ω))]
      unfold predSum elemSum
      rw [← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro i hi
      have he' (r : ℝ≥0) : Y (max (T ω) r) ω=Y r ω+Y (T ω) ω-Y (min r (T ω)) ω := by
        rcases le_total r (T ω) with h|h
        · rw [max_eq_left h,min_eq_left h];ring
        · rw [max_eq_right h,min_eq_right h];ring
      rw [he',he']
      ring
    have hNew : (∑ j : Fin ((n+1)^2),coef k n j ω*(Y (T ω+gridT n (j+1)) ω-Y (T ω+gridT n j) ω)) =
      predSum (fun t ω => Y (T ω+t) ω-Y (T ω) ω) k n ω := by
      rw [Fin.sum_univ_eq_sum_range (fun j : ℕ => coef k n j ω*(Y (T ω+gridT n (j+1)) ω-Y (T ω+gridT n j) ω))]
      unfold predSum elemSum
      apply Finset.sum_congr rfl
      intro i hi
      ring
    rw [hOld,hNew];ring

end IGBlueprint.Lib.N21_1Pair
