import IGBlueprint.Lib.N15_4TargetStop
import IGBlueprint.Lib.N15_4TestLaw

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N15_4
open IGBlueprint N4_6PrefixStop N4_6ClosedHit

/-- On any positive event of a confined strictly alive hit, a deterministic
integer truncation of the actual first-target stopping rule succeeds with
positive measure. The stop is strictly positive and still alive. -/
theorem positive_target_stop {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {A : Ω→Stage} {K : Set Sph} (hK : IsClosed K) (h0K : pt 0∉K) {U : Set ℂ}
    (hA : ∀ᵐ ω ∂P,(A ω).generated ∧ Continuous (A ω).W ∧ (A ω).W 0=0 ∧ N2_8.SimpleStage (A ω))
    (hpos : 0<P {ω | ∃ t : ℝ≥0,(t:ℝ≥0∞)<(A ω).life ∧ pt ((A ω).η t)∈K ∧ (A ω).track t⊆U}) :
    ∃ n : ℕ,let T := fun ω=>aliveHitN (closedHit K) (n:ℝ≥0) (A ω)
      0<P {ω | 0<T ω ∧ (T ω:ℝ≥0∞)<(A ω).life ∧ pt ((A ω).η (T ω))∈K ∧ (A ω).track (T ω)⊆U} := by
  let E := {ω | ∃ t : ℝ≥0,(t:ℝ≥0∞)<(A ω).life ∧ pt ((A ω).η t)∈K ∧ (A ω).track t⊆U}
  let T (n : ℕ) (ω : Ω) := aliveHitN (closedHit K) (n:ℝ≥0) (A ω)
  let B (n : ℕ) := {ω | 0<T n ω ∧ (T n ω:ℝ≥0∞)<(A ω).life ∧ pt ((A ω).η (T n ω))∈K ∧ (A ω).track (T n ω)⊆U}
  apply positive_countable_cover (A:=E) hpos B
  filter_upwards [hA] with ω hω hE
  obtain ⟨t,ht,htK,htU⟩ := hE
  obtain ⟨n,hn⟩ := exists_nat_ge t
  have h := target_stop_of_live_hit hω.1 hω.2.1 hω.2.2.1 hω.2.2.2 hK ht hn htK
  have hT0 : 0<T n ω := by
    by_contra! hT
    have hT' : T n ω=0 := le_antisymm hT bot_le
    have hh : pt ((A ω).η (T n ω))∈K := h.2.2.1
    rw [hT',hω.1.1.1] at hh
    exact h0K hh
  exact ⟨n,hT0,h.2.1,h.2.2.1,(image_mono (Icc_subset_Icc_right h.1)).trans htU⟩

end IGBlueprint.Lib.N15_4
