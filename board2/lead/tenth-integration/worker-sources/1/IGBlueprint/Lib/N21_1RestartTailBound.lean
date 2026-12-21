import IGBlueprint.Lib.N21_1RestartIntervalBound
import IGBlueprint.Lib.N21_1RestartShiftEnergy

set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N21_1Pair

open IGBlueprint.Lib.N2_2Ito IGBlueprint.Lib.N2_2Avg

/-- The original-clock difference of terminal and stopped sums is
exactly a finite sum over the retained parts of the original intervals. -/
theorem restartTailSum_eq {Ω : Type} (Y : ℝ≥0 → Ω → ℝ) (T : Ω → ℝ≥0) (g : Ω → ℝ → ℝ)
    (n : ℕ) (ω : Ω) :
    restartIntervalSum (ι := Fin ((n+1)^2)) Y (fun i ω => max (T ω) (gridT n i))
      (fun i ω => max (T ω) (gridT n (i+1))) (fun i ω => coef g n i ω) ω =
      predSum Y g n ω-predSum (fun t ω => Y (min t (T ω)) ω) g n ω := by
  unfold restartIntervalSum
  rw [Fin.sum_univ_eq_sum_range (fun j : ℕ => coef g n j ω*(Y (max (T ω) (gridT n (j+1))) ω-Y (max (T ω) (gridT n j)) ω))]
  unfold predSum elemSum
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  have he (r : ℝ≥0) : Y (max (T ω) r) ω=Y r ω+Y (T ω) ω-Y (min r (T ω)) ω := by
    rcases le_total r (T ω) with h|h
    · rw [max_eq_left h,min_eq_left h];ring
    · rw [max_eq_right h,min_eq_right h];ring
  rw [he,he]
  ring

/-- The tail sum is controlled by the entire energy of the original
integrand, even when the test or integrand is first chosen at the stop. -/
theorem restartTailSum_energy_le {Ω : Type} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ}
    {Y : ℝ≥0 → Ω → ℝ} {τ : Ω → ℝ≥0∞} (hY : IsSqMart F P Y (clockA τ)) (hτ : Measurable τ)
    (hYc : ∀ ω,Continuous (Y · ω)) {T : Ω → ℝ≥0} (hT : IsStoppingTime F (fun ω => (T ω:WithTop ℝ≥0)))
    {g : Ω → ℝ → ℝ} {K : ℝ} {H : Ω → ℝ} (hH : Integrable H P)
    (hgm : ∀ ω,MemLp (g ω) 2 (volume.restrict (Ioi 0))) (hgb : ∀ ω,∫ u in Ioi 0,g ω u^2 ≤ K)
    (hga : ∀ n j,Measurable[(hT.max (isStoppingTime_const F (gridT n j))).measurableSpace] (coef g n j))
    (hge : ∀ᵐ ω ∂P,∫ u in Ioi 0,g ω u^2 ≤ H ω) (n : ℕ) :
    MemLp (fun ω => predSum Y g n ω-predSum (fun t ω => Y (min t (T ω)) ω) g n ω) 2 P ∧
      (∫ ω,(predSum Y g n ω-predSum (fun t ω => Y (min t (T ω)) ω) g n ω)^2 ∂P) ≤ ∫ ω,H ω ∂P := by
  let s (i : Fin ((n+1)^2)) (ω : Ω) := max (T ω) (gridT n i)
  let t (i : Fin ((n+1)^2)) (ω : Ω) := max (T ω) (gridT n (i+1))
  let c (i : Fin ((n+1)^2)) := coef g n i
  have hs (i : Fin ((n+1)^2)) : IsStoppingTime F (fun ω => (s i ω:WithTop ℝ≥0)) := by
    simpa only [s,WithTop.coe_max] using hT.max (isStoppingTime_const F (gridT n i))
  have ht (i : Fin ((n+1)^2)) : IsStoppingTime F (fun ω => (t i ω:WithTop ℝ≥0)) := by
    simpa only [t,WithTop.coe_max] using hT.max (isStoppingTime_const F (gridT n (i+1)))
  have hc (i : Fin ((n+1)^2)) : Measurable[(hs i).measurableSpace] (c i) := hga n i
  have hst (i : Fin ((n+1)^2)) (ω : Ω) : s i ω ≤ t i ω := max_le_max_left _ (gridT_mono n (Nat.le_succ _))
  have hw (i : Fin ((n+1)^2)) (ω : Ω) : (t i ω:ℝ)-(s i ω:ℝ) ≤ 1 := by
    simp only [s,t,NNReal.coe_max,coe_gridT,grid_succ]
    have h := restartGrid_mesh_le_one n
    rcases le_total (T ω:ℝ) (grid n i) with hh | hh
    · rw [max_eq_right hh,max_eq_right (hh.trans (le_add_of_nonneg_right (mesh_pos n).le))];linarith
    · rw [max_eq_left hh]
      rcases le_total (T ω:ℝ) (grid n i+mesh n) with hhh | hhh <;> simp [max_eq_right hhh,max_eq_left hhh] <;> linarith
  have hcb (i : Fin ((n+1)^2)) (ω : Ω) : |c i ω| ≤ |1+K*((n:ℝ)+1)| := (abs_avgB_le n i (hgm ω) (hgb ω)).trans (le_abs_self _)
  have h := restartIntervalSum_energy_le hY hτ hYc hs ht hc hst zero_le_one (abs_nonneg _) hw hcb
  have heq : restartIntervalSum Y s t c=fun ω => predSum Y g n ω-predSum (fun t ω => Y (min t (T ω)) ω) g n ω :=
    funext (restartTailSum_eq Y T g n)
  rw [heq] at h
  refine ⟨h.1,h.2.trans ?_⟩
  apply integral_mono_of_nonneg (ae_of_all _ fun ω => integral_nonneg fun _ => sq_nonneg _) hH
  filter_upwards [hge] with ω hh
  have he (u : ℝ) : restartIntervalStep s t c ω u=(Ioi (T ω:ℝ)).indicator (stepF n (g ω)) u := by
    unfold restartIntervalStep
    simpa only [s,t,c,NNReal.coe_max,coe_gridT,coef] using restart_oldStep n (g ω) (T ω) u
  simp only [he]
  have hi : Integrable (fun u => ((Ioi (T ω:ℝ)).indicator (stepF n (g ω)) u)^2) := by
    have hI : IntegrableOn (fun u => (stepF n (g ω) u)^2) (Ioi (T ω:ℝ)) := (integrable_stepF_sq n _).integrableOn
    have he' : (fun u => ((Ioi (T ω:ℝ)).indicator (stepF n (g ω)) u)^2) = (Ioi (T ω:ℝ)).indicator (fun u => (stepF n (g ω) u)^2) := by
      funext u; by_cases hu : u∈Ioi (T ω:ℝ) <;> simp [hu]
    rw [he'];exact hI.integrable_indicator measurableSet_Ioi
  calc _  ≤  ∫ u, ((Ioi (T ω:ℝ)).indicator (stepF n (g ω)) u)^2 := setIntegral_le_integral hi (ae_of_all _ fun _ => sq_nonneg _)
    _  ≤  ∫ u,(stepF n (g ω) u)^2 := by
      apply integral_mono hi (integrable_stepF_sq n _)
      intro u
      by_cases hu : u∈Ioi (T ω:ℝ) <;> simp [hu,sq_nonneg]
    _  ≤  ∫ u in Ioi 0,g ω u^2 := integral_stepF_sq_le n (hgm ω)
    _  ≤  H ω := hh

end IGBlueprint.Lib.N21_1Pair
