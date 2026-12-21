import IGBlueprint.Lib.N21_1RestartGridEnergy
import IGBlueprint.Lib.N21_1RestartIntervalEnergy

set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N21_1Pair

open IGBlueprint.Lib.N2_2Ito IGBlueprint.Lib.N2_2Avg

/-- A finite sum of stopped increments, with the actual random interval
endpoints. -/
def restartIntervalSum {Ω ι : Type} [Fintype ι] (Y : ℝ≥0 → Ω → ℝ)
    (s t : ι → Ω → ℝ≥0) (c : ι → Ω → ℝ) (ω : Ω) : ℝ :=
  ∑ i,c i ω*(Y (t i ω) ω-Y (s i ω) ω)

/-- Its unpredictable-time description has predictable coefficients at
each interval's own beginning. -/
def restartIntervalStep {Ω ι : Type} [Fintype ι] (s t : ι → Ω → ℝ≥0) (c : ι → Ω → ℝ)
    (ω : Ω) (u : ℝ) : ℝ := ∑ i,(Ioc (s i ω:ℝ) (t i ω:ℝ)).indicator (fun _ => c i ω) u

/-- The deterministic grid coefficient obtained by rounding each of the
finite random intervals up to the next grid point. -/
def restartIntervalCoef {Ω ι : Type} [Fintype ι] (s t : ι → Ω → ℝ≥0) (c : ι → Ω → ℝ)
    (n j : ℕ) (ω : Ω) : ℝ := ∑ i,if s i ω ≤ gridT n j ∧ gridT n j<t i ω then c i ω else 0

/-- Applying the step-function construction to a sum of coefficients
commutes with the finite sum. -/
theorem restartIntervalCoef_step {Ω ι : Type} [Fintype ι] (s t : ι → Ω → ℝ≥0) (c : ι → Ω → ℝ)
    (hst : ∀ i ω,s i ω ≤ t i ω) (n : ℕ) (ω : Ω) (u : ℝ) :
    stepC n (fun j => restartIntervalCoef s t c n j ω) u = restartIntervalStep
      (fun i ω => gridT n (restartGridIndex n (min (s i ω) (gridT n ((n+1)^2)))))
      (fun i ω => gridT n (restartGridIndex n (min (t i ω) (gridT n ((n+1)^2))))) c ω u := by
  unfold restartIntervalStep
  have he : (fun j => restartIntervalCoef s t c n j ω)=fun j => ∑ i,if s i ω ≤ gridT n j ∧ gridT n j<t i ω then c i ω else 0 := rfl
  rw [he]
  conv_lhs => unfold stepC
  have h (j : ℕ) : (blk n j).indicator (fun _ => ∑ i,if s i ω ≤ gridT n j ∧ gridT n j<t i ω then c i ω else 0) u =
      ∑ i,(blk n j).indicator (fun _ => if s i ω ≤ gridT n j ∧ gridT n j<t i ω then c i ω else 0) u := by
    by_cases h : u∈blk n j <;> simp [h]
  simp_rw [h]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i hi
  exact stepC_gridInterval_clip (hst i ω) n (c i ω) u

/-- The rounded sums converge on every continuous noise path, with no
boundedness assumption on the start time. -/
theorem tendsto_restartIntervalSum {Ω ι : Type} [Fintype ι] (Y : ℝ≥0 → Ω → ℝ)
    (hYc : ∀ ω,Continuous (Y · ω)) (s t : ι → Ω → ℝ≥0) (c : ι → Ω → ℝ)
    (hst : ∀ i ω,s i ω ≤ t i ω) (ω : Ω) :
    Tendsto (fun n => elemSum Y n (restartIntervalCoef s t c n) ω) atTop (𝓝 (restartIntervalSum Y s t c ω)) := by
  have ht (i : ι) : ∀ᶠ n in atTop,t i ω ≤ gridT n ((n+1)^2) := by
    have h : Tendsto (fun n : ℕ => (n:ℝ)+1) atTop atTop := tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop
    filter_upwards [h.eventually_ge_atTop (t i ω:ℝ)] with n hn
    exact_mod_cast (by rwa [coe_gridT,grid_sq] : (t i ω:ℝ) ≤ (gridT n ((n+1)^2):ℝ))
  have hlim (i : ι) : Tendsto (fun n => elemSum Y n (fun j ω => if s i ω ≤ gridT n j ∧ gridT n j<t i ω then c i ω else 0) ω)
      atTop (𝓝 (c i ω*(Y (t i ω) ω-Y (s i ω) ω))) := by
    have h1 := ((hYc ω).continuousAt.tendsto.comp (tendsto_restartGrid (t i ω))).sub
      ((hYc ω).continuousAt.tendsto.comp (tendsto_restartGrid (s i ω)))
    apply (h1.const_mul (c i ω)).congr'
    filter_upwards [ht i] with n hn
    exact (elemSum_gridInterval Y n (s i) (t i) (hst i) (c i) ω hn).symm
  have h := tendsto_finset_sum Finset.univ (fun i _ => hlim i)
  apply h.congr
  intro n
  unfold elemSum restartIntervalCoef
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]

/-- The rounded coefficient is adapted and bounded by the number of
intervals times the common bound on the individual coefficients. -/
theorem restartIntervalCoef_adapted {Ω ι : Type} [Fintype ι] [mΩ : MeasurableSpace Ω]
    {F : Filtration ℝ≥0 mΩ} {s t : ι → Ω → ℝ≥0} {c : ι → Ω → ℝ}
    (hs : ∀ i,IsStoppingTime F (fun ω => (s i ω:WithTop ℝ≥0)))
    (ht : ∀ i,IsStoppingTime F (fun ω => (t i ω:WithTop ℝ≥0)))
    (hc : ∀ i,Measurable[(hs i).measurableSpace] (c i)) {C : ℝ} (hC : 0 ≤ C) (hcb : ∀ i ω,|c i ω| ≤ C)
    (n j : ℕ) : StronglyMeasurable[F (gridT n j)] (restartIntervalCoef s t c n j) ∧
      ∀ ω,|restartIntervalCoef s t c n j ω| ≤ (Fintype.card ι:ℝ)*C := by
  constructor
  · exact (Finset.measurable_sum _ fun i _ => (stronglyMeasurable_restartGridCoeff (hs i) (ht i) (hc i) (gridT n j)).measurable).stronglyMeasurable
  · intro ω
    unfold restartIntervalCoef
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    calc _  ≤  ∑ _i : ι,C := Finset.sum_le_sum fun i _ => by split_ifs <;> simp [hcb,hC]
      _ = _ := by simp

end IGBlueprint.Lib.N21_1Pair
