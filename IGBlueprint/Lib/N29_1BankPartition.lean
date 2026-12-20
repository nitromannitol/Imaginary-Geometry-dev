import IGBlueprint.Lib.N24_5H

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory Metric

namespace IGBlueprint.Lib.N29_1
open IGBlueprint

/-- Partition a fixed nonnegative capacity interval into `m+1` equal pieces. -/
def bankPartition (c : ℝ) (m j : ℕ) : ℝ := c*(j : ℝ)/(m+1 : ℕ)

theorem bankPartition_zero (c : ℝ) (m : ℕ) : bankPartition c m 0 = 0 := by simp [bankPartition]

theorem bankPartition_end (c : ℝ) (m : ℕ) : bankPartition c m (m+1) = c := by
  unfold bankPartition
  exact mul_div_cancel_right₀ _ (by positivity : ((m+1 : ℕ) : ℝ) ≠ 0)

theorem bankPartition_gap (c : ℝ) (m j : ℕ) :
    bankPartition c m (j+1)-bankPartition c m j = c/(m+1 : ℕ) := by
  unfold bankPartition
  push_cast
  ring

theorem bankPartition_mem {c : ℝ} (hc : 0 ≤ c) {m j : ℕ} (hj : j ≤ m+1) :
    bankPartition c m j ∈ Icc 0 c := by
  unfold bankPartition
  have hden : (0 : ℝ) < (m+1 : ℕ) := by positivity
  exact ⟨by positivity,(div_le_iff₀ hden).2 (mul_le_mul_of_nonneg_left (by exact_mod_cast hj) hc)⟩

/-- Short-piece driver oscillation can be tested at a countable family of
clipped rational times. -/
def bankPartitionEvent {p : Seed} (c ε τ : ℝ) (m : ℕ) : Set (PlanePair p) :=
  {x | c/(m+1 : ℕ) ≤ τ ∧ ∀ j < m+1, ∀ r : ℚ,
    |x.1.U (min (bankPartition c m (j+1)) (max (bankPartition c m j) (r : ℝ)))-x.1.U (bankPartition c m j)| ≤ ε/4}

theorem measurableSet_bankPartitionEvent {p : Seed} (c ε τ : ℝ) (m : ℕ) :
    MeasurableSet (bankPartitionEvent (p := p) c ε τ m) := by
  let A := fun j (r : ℚ) => {x : PlanePair p | j < m+1 →
    |x.1.U (min (bankPartition c m (j+1)) (max (bankPartition c m j) (r : ℝ)))-x.1.U (bankPartition c m j)| ≤ ε/4}
  have he : bankPartitionEvent (p := p) c ε τ m = {x : PlanePair p | c/(m+1 : ℕ) ≤ τ} ∩ ⋂ j : ℕ, ⋂ r : ℚ, A j r := by
    ext x
    simp only [bankPartitionEvent,A,mem_setOf_eq,mem_inter_iff,mem_iInter]
    exact and_congr_right (fun _ => ⟨fun h j r hj => h j hj r,fun h j hj r => h j r hj⟩)
  rw [he]
  refine (MeasurableSet.const _).inter (MeasurableSet.iInter fun j => MeasurableSet.iInter fun r => ?_)
  by_cases hj : j < m+1
  · have h0 := (N24_5.measurable_rayU (min (bankPartition c m (j+1)) (max (bankPartition c m j) (r : ℝ)))).comp
      (measurable_fst : Measurable (Prod.fst : PlanePair p → PlaneRay))
    have h1 := (N24_5.measurable_rayU (bankPartition c m j)).comp (measurable_fst : Measurable (Prod.fst : PlanePair p → PlaneRay))
    have h : Measurable (fun x : PlanePair p => |x.1.U (min (bankPartition c m (j+1))
        (max (bankPartition c m j) (r : ℝ)))-x.1.U (bankPartition c m j)|) := (h0.sub h1).abs
    simpa only [A,hj,true_implies] using measurableSet_le h measurable_const
  · have he : A j r = univ := by ext x; simp only [A,mem_setOf_eq,hj,false_implies,mem_univ]
    rw [he]
    exact MeasurableSet.univ

/-- The countable condition implies the real-time oscillation estimate for a
continuous lifted driver throughout each piece. -/
theorem bankPartitionEvent_osc {p : Seed} {c ε τ : ℝ} {m : ℕ} {x : PlanePair p}
    (hx : x ∈ bankPartitionEvent c ε τ m) (hU : Continuous x.1.U) {j : ℕ} (hj : j < m+1)
    {u : ℝ} (hu : u ∈ Icc (bankPartition c m j) (bankPartition c m (j+1))) :
    |x.1.U u-x.1.U (bankPartition c m j)| ≤ ε/4 := by
  let F := fun v : ℝ => |x.1.U (min (bankPartition c m (j+1)) (max (bankPartition c m j) v))-x.1.U (bankPartition c m j)|
  have hFc : Continuous F := ((hU.comp (continuous_const.min (continuous_const.max continuous_id))).sub continuous_const).abs
  have hClosed : IsClosed (F ⁻¹' Iic (ε/4)) := isClosed_Iic.preimage hFc
  have hDense : closure (range ((↑) : ℚ → ℝ)) ⊆ F ⁻¹' Iic (ε/4) :=
    closure_minimal (by rintro _ ⟨r,rfl⟩; exact hx.2 j hj r) hClosed
  rw [Rat.denseRange_cast.closure_range] at hDense
  have h := hDense (mem_univ u)
  change F u ≤ ε/4 at h
  dsimp [F] at h
  rwa [max_eq_right hu.1,min_eq_right hu.2] at h

/-- Uniform continuity on the compact capacity interval supplies a sufficiently
fine partition for every continuous lifted driver. -/
theorem exists_bankPartitionEvent {p : Seed} {c ε τ : ℝ} (hc : 0 < c) (hε : 0 < ε) (hτ : 0 < τ)
    {x : PlanePair p} (hU : Continuous x.1.U) : ∃ m, x ∈ bankPartitionEvent c ε τ m := by
  have hUC := isCompact_Icc.uniformContinuousOn_of_continuous (s := Icc 0 c) hU.continuousOn
  obtain ⟨δ,hδ,hUC'⟩ := Metric.uniformContinuousOn_iff.1 hUC (ε/4) (by positivity)
  obtain ⟨m,hm⟩ := exists_nat_gt (max (c/τ) (c/δ))
  have hmτ : c/τ < (m : ℝ)+1 := (le_max_left _ _).trans_lt (by linarith)
  have hmδ : c/δ < (m : ℝ)+1 := (le_max_right _ _).trans_lt (by linarith)
  have hd : (0 : ℝ) < (m+1 : ℕ) := by positivity
  have hδ' : c/(m+1 : ℕ) < δ := (div_lt_iff₀ hd).2 (by have h := (div_lt_iff₀ hδ).1 hmδ; push_cast; nlinarith)
  have hτ' : c/(m+1 : ℕ) ≤ τ := (div_le_iff₀ hd).2 (by have h := (div_lt_iff₀ hτ).1 hmτ; push_cast; nlinarith)
  refine ⟨m,hτ',fun j hj r => ?_⟩
  let s := bankPartition c m j
  let t := bankPartition c m (j+1)
  let u := min t (max s (r : ℝ))
  have hs : s ∈ Icc 0 c := bankPartition_mem hc.le hj.le
  have ht : t ∈ Icc 0 c := bankPartition_mem hc.le hj
  have hgap : t-s = c/(m+1 : ℕ) := bankPartition_gap c m j
  have hst : s ≤ t := by linarith [(div_pos hc hd).le]
  have hu : u ∈ Icc s t := ⟨le_min hst (le_max_left _ _),min_le_left _ _⟩
  have hu' : u ∈ Icc 0 c := ⟨hs.1.trans hu.1,hu.2.trans ht.2⟩
  have hd' : dist u s < δ := by
    rw [Real.dist_eq,abs_of_nonneg (sub_nonneg.2 hu.1)]
    linarith [hu.2,hδ']
  exact le_of_lt (by simpa only [Real.dist_eq] using hUC' u hu' s hs hd')

end IGBlueprint.Lib.N29_1
