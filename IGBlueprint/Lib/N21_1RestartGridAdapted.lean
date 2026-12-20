import IGBlueprint.Lib.N21_1RestartGrid
import Mathlib.Probability.Process.Stopping

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N21_1Pair

open IGBlueprint.Lib.N2_2Ito IGBlueprint.Lib.N2_2Avg

/-- The coefficient of a random stopped interval is known on a deterministic
left endpoint whenever the interval has started. -/
theorem stronglyMeasurable_restartGridCoeff {Ω : Type} [mΩ : MeasurableSpace Ω]
    {F : Filtration ℝ≥0 mΩ} {s t : Ω → ℝ≥0}
    (hs : IsStoppingTime F (fun ω => (s ω:WithTop ℝ≥0)))
    (ht : IsStoppingTime F (fun ω => (t ω:WithTop ℝ≥0)))
    {c : Ω → ℝ} (hc : Measurable[hs.measurableSpace] c) (u : ℝ≥0) :
    StronglyMeasurable[F u] (fun ω => if s ω≤u ∧ u<t ω then c ω else 0) := by
  apply Measurable.stronglyMeasurable
  intro E hE
  have hS : MeasurableSet[F u] {ω | s ω≤u} := by simpa only [WithTop.coe_le_coe] using hs u
  have hT : MeasurableSet[F u] {ω | u<t ω} := by simpa only [WithTop.coe_lt_coe] using ht.measurableSet_gt u
  have hA : MeasurableSet[F u] {ω | s ω≤u ∧ u<t ω} := hS.inter hT
  have hC : MeasurableSet[F u] ((c ⁻¹' E)∩{ω | s ω≤u}) := by
    simpa only [WithTop.coe_le_coe] using (hc hE).2 u
  by_cases h0 : (0:ℝ)∈E
  · have he : (fun ω => if s ω≤u ∧ u<t ω then c ω else 0) ⁻¹' E =
        ((c ⁻¹' E)∩{ω | s ω≤u})∩{ω | u<t ω} ∪ {ω | s ω≤u ∧ u<t ω}ᶜ := by
      ext ω
      by_cases h : s ω≤u ∧ u<t ω <;> simp [h,h0] <;> grind
    rw [he]
    exact (hC.inter hT).union hA.compl
  · have he : (fun ω => if s ω≤u ∧ u<t ω then c ω else 0) ⁻¹' E =
        ((c ⁻¹' E)∩{ω | s ω≤u})∩{ω | u<t ω} := by
      ext ω
      by_cases h : s ω≤u ∧ u<t ω <;> simp [h,h0] <;> grind
    rw [he]
    exact hC.inter hT

/-- The grid step function for an interval coefficient is exactly the
indicator of its rounded interval, whenever the right endpoint is in the
grid horizon. -/
theorem stepC_gridInterval {s t : ℝ≥0} (hst : s≤t) (n : ℕ) (ht : t≤gridT n ((n+1)^2))
    (c u : ℝ) : stepC n (fun i => if s≤gridT n i ∧ gridT n i<t then c else 0) u=
      (Ioc (grid n (restartGridIndex n s)) (grid n (restartGridIndex n t))).indicator (fun _ => c) u := by
  let a := restartGridIndex n s
  let b := restartGridIndex n t
  have hab : a≤ b := restartGridIndex_mono n hst
  have hb : b≤(n+1)^2 := (restartGridIndex_le_iff n _ _).2 ht
  have he (i : ℕ) : s≤gridT n i ∧ gridT n i<t ↔ a≤ i ∧ i < b := by
    rw [← restartGridIndex_le_iff,← not_le,← restartGridIndex_le_iff,not_le]
  unfold stepC
  simp_rw [he]
  have hf (i : ℕ) : (blk n i).indicator (fun _ => if a≤ i ∧ i < b then c else 0) u=
      if a≤ i ∧ i < b then (blk n i).indicator (fun _ => c) u else 0 := by
    by_cases h : a≤ i ∧ i < b <;> simp [h]
  simp_rw [hf]
  rw [← Finset.sum_filter]
  have hfilter : (Finset.range ((n+1)^2)).filter (fun i => a≤ i ∧ i < b)=Finset.Ico a b := by
    ext i; simp only [Finset.mem_filter,Finset.mem_range,Finset.mem_Ico]
    exact ⟨And.right,fun hi => ⟨hi.2.trans_le hb,hi⟩⟩
  rw [hfilter]
  have hsum (a b : ℕ) (hab : a≤b) :
      (∑ i ∈ Finset.Ico a b,(blk n i).indicator (fun _ => c) u) =
        (Ioc (grid n a) (grid n b)).indicator (fun _ => c) u := by
    induction b,hab using Nat.le_induction with
    | base => simp
    | succ k hk ih =>
      rw [Finset.sum_Ico_succ_top hk,ih]
      by_cases hu : u∈Ioc (grid n a) (grid n k)
      · have hnot : u∉blk n k := fun h => (not_lt_of_ge hu.2) h.1
        rw [indicator_of_mem hu,indicator_of_notMem hnot,add_zero,
          indicator_of_mem (show u∈Ioc (grid n a) (grid n (k+1)) from ⟨hu.1,hu.2.trans (grid_mono n (Nat.le_succ k))⟩)]
      · rw [indicator_of_notMem hu,zero_add]
        by_cases h : u∈blk n k
        · rw [indicator_of_mem h,indicator_of_mem (show u∈Ioc (grid n a) (grid n (k+1)) from ⟨(grid_mono n hk).trans_lt h.1,h.2⟩)]
        · rw [indicator_of_notMem h,indicator_of_notMem]
          intro h'
          by_cases hle : u≤grid n k
          · exact hu ⟨h'.1,hle⟩
          · exact h ⟨lt_of_not_ge hle,h'.2⟩
  
  exact hsum a b hab

end IGBlueprint.Lib.N21_1Pair
