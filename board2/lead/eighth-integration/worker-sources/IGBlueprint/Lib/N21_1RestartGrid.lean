import IGBlueprint.Lib.N2_2Ito3

set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N21_1Pair

open IGBlueprint.Lib.N2_2Ito IGBlueprint.Lib.N2_2Avg

/-- The first index of the deterministic integration grid at or beyond t. -/
def restartGridIndex (n : ℕ) (t : ℝ≥0) : ℕ := ⌈(t:ℝ)*((n:ℝ)+1)⌉₊

theorem restartGridIndex_le_iff (n : ℕ) (t : ℝ≥0) (i : ℕ) :
    restartGridIndex n t ≤ i  ↔  t ≤ gridT n i := by
  rw [restartGridIndex,Nat.ceil_le,← NNReal.coe_le_coe,coe_gridT,grid,mesh,← div_eq_mul_inv,le_div_iff₀ (by positivity)]

theorem restartGridIndex_mono (n : ℕ) {s t : ℝ≥0} (hst : s ≤ t) : restartGridIndex n s ≤ restartGridIndex n t := by
  apply (restartGridIndex_le_iff n s _).2
  exact hst.trans ((restartGridIndex_le_iff n t _).1 le_rfl)

theorem le_restartGrid (n : ℕ) (t : ℝ≥0) : t ≤ gridT n (restartGridIndex n t) :=
  (restartGridIndex_le_iff n t _).1 le_rfl

theorem restartGrid_lt_add_mesh (n : ℕ) (t : ℝ≥0) :
    (gridT n (restartGridIndex n t):ℝ)<(t:ℝ)+mesh n := by
  have h := Nat.ceil_lt_add_one (show 0 ≤ (t:ℝ)*((n:ℝ)+1) by positivity)
  change (restartGridIndex n t:ℝ)<(t:ℝ)*((n:ℝ)+1)+1 at h
  have h' := mul_lt_mul_of_pos_right h (mesh_pos n)
  rw [coe_gridT,grid]
  have he : ((t:ℝ)*((n:ℝ)+1)+1)*mesh n=(t:ℝ)+mesh n := by
    unfold mesh
    field_simp
    <;> ring
  rw [he] at h'
  exact h'

theorem tendsto_restartGrid (t : ℝ≥0) : Tendsto (fun n => gridT n (restartGridIndex n t)) atTop (𝓝 t) := by
  rw [← NNReal.tendsto_coe]
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (h := fun n => (t:ℝ)+mesh n)
  · have h : Tendsto mesh atTop (𝓝 0) := by
      unfold mesh
      exact tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)
    simpa using tendsto_const_nhds.add h (a := (t:ℝ))
  · exact fun n => NNReal.coe_le_coe.2 (le_restartGrid n t)
  · exact fun n => (restartGrid_lt_add_mesh n t).le

/-- The predictable coefficient for one interval becomes active at the
first grid point at or after its left end, then stops at the first grid
point at or after its right end. -/
theorem elemSum_gridInterval {Ω : Type} (Y : ℝ≥0 → Ω → ℝ) (n : ℕ)
    (s t : Ω → ℝ≥0) (hst : ∀ ω,s ω ≤ t ω) (c : Ω → ℝ) (ω : Ω)
    (ht : t ω ≤ gridT n ((n+1)^2)) :
    elemSum Y n (fun i ω => if s ω ≤ gridT n i  ∧  gridT n i<t ω then c ω else 0) ω =
      c ω*(Y (gridT n (restartGridIndex n (t ω))) ω-Y (gridT n (restartGridIndex n (s ω))) ω) := by
  let a := restartGridIndex n (s ω)
  let b := restartGridIndex n (t ω)
  have hab : a ≤ b := restartGridIndex_mono n (hst ω)
  have hb : b ≤ (n+1)^2 := (restartGridIndex_le_iff n _ _).2 ht
  unfold elemSum
  have h (i : ℕ) : (s ω ≤ gridT n i  ∧  gridT n i<t ω)  ↔  a ≤ i  ∧  i<b := by
    rw [← restartGridIndex_le_iff,← not_le,← restartGridIndex_le_iff,not_le]
  simp_rw [h,ite_mul,zero_mul]
  rw [← Finset.sum_filter]
  have he : (Finset.range ((n+1)^2)).filter (fun i => a ≤ i  ∧  i<b)=Finset.Ico a b := by
    ext i
    simp only [Finset.mem_filter,Finset.mem_range,Finset.mem_Ico]
    exact ⟨And.right,fun hi => ⟨hi.2.trans_le hb,hi⟩⟩
  rw [he,← Finset.mul_sum,Finset.sum_Ico_eq_sub _ hab,Finset.sum_range_sub (fun i => Y (gridT n i) ω),Finset.sum_range_sub (fun i => Y (gridT n i) ω)]
  ring

end IGBlueprint.Lib.N21_1Pair
