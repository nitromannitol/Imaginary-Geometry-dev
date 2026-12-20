import IGBlueprint.Lib.N21_1DiskStochProc
import IGBlueprint.Lib.SemimartExit

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory InteractingSLE
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N21_1Pair

open IGBlueprint.Lib.N2_2Ito IGBlueprint.Lib.N2_2Avg

variable {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {F : Filtration ℝ≥0 mΩ}

/-- Continuous martingales obtained by stopping a predictable block
sum partway through its deterministic time grid. -/
theorem martingale_diskPredProcess {B : ℝ≥0 → Ω → ℝ} {τ : Ω → WithTop ℝ≥0}
    {g : Ω → ℝ → ℝ} {K : ℝ}
    (hM : Martingale (stoppedProcess B τ) F P) (hc : ∀ ω,Continuous (B · ω))
    (hg : IsIntegrand F g K) (n : ℕ) :
    Martingale (diskPredProcess B τ g n) F P ∧
      ∀ ω,Continuous (fun t => diskPredProcess B τ g n t ω) := by
  let M := stoppedProcess B τ
  have hMc (ω : Ω) : Continuous (M · ω) := by
    by_cases ht : τ ω=⊤
    · have he : (M · ω)=fun u => B u ω := by
        funext u
        change B (min (u:WithTop ℝ≥0) (τ ω)).untopA ω = _
        rw [ht,min_eq_left le_top,WithTop.untopA_eq_untop WithTop.coe_ne_top,WithTop.untop_coe]
      rw [he]
      exact hc ω
    · obtain ⟨s,hs⟩ := WithTop.ne_top_iff_exists.1 ht
      have he : (M · ω)=fun u => B (min u s) ω := by
        funext u
        change stoppedProcess B τ u ω=_
        rw [stoppedProcess,← hs,← WithTop.coe_min,WithTop.untopA_eq_untop WithTop.coe_ne_top,WithTop.untop_coe]
      rw [he]
      exact (hc ω).comp (continuous_id.min continuous_const)
  let S (i : ℕ) (t : ℝ≥0) (ω : Ω) := coef g n i ω*(M (min t (gridT n (i+1))) ω-M (min t (gridT n i)) ω)
  have hS (i : ℕ) : Martingale (S i) F P :=
    martingale_radial_block hM hMc (gridT_mono n (Nat.le_succ i)) (hg.adapted n i) (hg.abs_coef_le n i)
  have hEq : diskPredProcess B τ g n=∑ i ∈ Finset.range ((n+1)^2),S i := by
    funext t ω
    unfold diskPredProcess predSum elemSum
    simp only [Finset.sum_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    have he (j : ℕ) : stoppedProcess B (fun ω => min (t:WithTop ℝ≥0) (τ ω)) (gridT n j) ω=M (min t (gridT n j)) ω := by
      rw [← stoppedProcess_stoppedProcess']
      rw [Semimart.stoppedProcess_coe,min_comm]
    rw [he,he]
  rw [hEq]
  constructor
  · have hsum (s : Finset ℕ) : Martingale (∑ i ∈ s,S i) F P := by
      induction s using Finset.induction_on with
      | empty => simpa using martingale_zero ℝ F P
      | insert i s hi ih => rw [Finset.sum_insert hi];exact (hS i).add ih
    exact hsum _
  · intro ω
    simp only [Finset.sum_apply]
    exact continuous_finsetSum _ fun i _ => continuous_const.mul
      (((hMc ω).comp (continuous_id.min continuous_const)).sub ((hMc ω).comp (continuous_id.min continuous_const)))

/-- Beyond the grid horizon the process equals the original full sum. -/
theorem diskPredProcess_terminal (B : ℝ≥0 → Ω → ℝ) (τ : Ω → WithTop ℝ≥0) (g : Ω → ℝ → ℝ)
    (n : ℕ) {t : ℝ≥0} (ht : gridT n ((n+1)^2) ≤ t) :
    diskPredProcess B τ g n t=predSum (stoppedProcess B τ) g n := by
  funext ω
  unfold diskPredProcess predSum elemSum
  refine Finset.sum_congr rfl fun i hi => ?_
  have h (j : ℕ) (hj : j ≤ (n+1)^2) : stoppedProcess B (fun ω => min (t:WithTop ℝ≥0) (τ ω)) (gridT n j) ω=stoppedProcess B τ (gridT n j) ω := by
    rw [← stoppedProcess_stoppedProcess',Semimart.stoppedProcess_coe,min_eq_left ((gridT_mono n hj).trans ht)]
  have hi' := Finset.mem_range.1 hi
  rw [h _ hi',h _ hi'.le]

end IGBlueprint.Lib.N21_1Pair
