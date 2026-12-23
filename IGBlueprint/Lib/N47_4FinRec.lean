import IGBlueprint.Lib.N47_4FinFib

/-!
# Node 47.4: reading a stopped word from the remainder

`rec_of`: a value of the record of a stopped word is a Borel function of the remainder of the field after the projection on one unit test, on the
event that the word misses the support of the test; this event is read too (42.1, last clause).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal

namespace IGBlueprint.Lib.N47_4Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N47_2Fin (slitField slit_law slit_eq side_valid tipPlan side_sub permits_mono)
open IGBlueprint.Lib.N47_2FinLaw (tipB wks)

theorem meas_getD {α : Type} [MeasurableSpace α] (a : α) : Measurable fun o : Option α => o.getD a := by
  intro A hA
  have h1 : MeasurableSet (some '' A : Set (Option α)) := MeasurableSpace.measurableSet_generateFrom (mem_insert_of_mem _ ⟨A, hA, rfl⟩)
  have : Inhabited α := ⟨a⟩
  by_cases ha : a ∈ A
  · convert h1.union N2_3.measurableSet_none_opt
    ext o; rcases o with _ | b <;> simp [ha]
  · convert h1
    ext o; rcases o with _ | b <;> simp [ha]

/-- `rd` reads `z` and `N` reads the event `A` from the remainder. -/
structure Reads {Z : Type} [MeasurableSpace Z] (μ : Measure HField) (v : HTest) (m : ℂ → ℝ) (A : HField → Prop) (z : HField → Z) (N : Set HField)
    (rd : HField → Z) : Prop where
  mN : MeasurableSet N
  mrd : Measurable rd
  ev : ∀ᵐ h ∂μ, remainder (one v) m h ∈ N ↔ A h
  val : ∀ᵐ h ∂μ, A h → z h = rd (remainder (one v) m h)

/-- The record of a word. -/
abbrev Inf : Type := WordLog × ℕ × ℝ × (Curve × Word × Bool × (Sph → Sph))

theorem rec_of {k : ℝ} (hk : flowing k) {b : Steps} (hb : b.valid) {p : BoundaryPlan} (hp : p.valid) (ha : b.permits k p) {v : HTest}
    (hv : OrthonormalTests (one v)) {Z : Type} [MeasurableSpace Z] {γ : Inf → Z} (hγ : Measurable γ) :
    ∃ N rd, Reads b.law v b.mean (fun h => tsupport (v : ℂ → ℝ) ⊆ H \ (Outward.result k b p h).state.past.finiteTrace)
      (fun h => γ (Outward.result k b p h).info) N rd := by
  classical
  obtain ⟨-, -, hcut, -⟩ := N42_1Fin.n42_1_of k b p hk hb hp ha
  obtain ⟨-, -, -, h1⟩ := hcut
  obtain ⟨-, f, hf, h2⟩ := h1 1 (one v) hv
  let c₀ : Inf := ([], 0, 0, .const (pt 0), .bare, false, id)
  refine ⟨f ⁻¹' {none}ᶜ, fun T => γ ((f T).getD c₀), ?_, ?_, ?_, ?_⟩
  · exact hf (N2_3.measurableSet_none_opt).compl
  · exact hγ.comp ((meas_getD c₀).comp hf)
  · filter_upwards [h2] with h e
    show f (remainder (one v) b.mean h) ∈ ({none} : Set _)ᶜ ↔ _
    rw [e]
    by_cases hs : ∀ i : Fin 1, tsupport (one v i : ℂ → ℝ) ⊆ H \ (Outward.result k b p h).state.past.finiteTrace
    · rw [ite_eq_left hs]
      exact ⟨fun _ => hs 0, fun _ => by simp⟩
    · rw [ite_eq_right hs]
      exact ⟨fun h' => absurd rfl h', fun h' => absurd (fun _ => h') hs⟩
  · filter_upwards [h2] with h e hs
    show _ = γ ((f (remainder (one v) b.mean h)).getD c₀)
    rw [e, ite_eq_left (show ∀ i : Fin 1, tsupport (one v i : ℂ → ℝ) ⊆ H \ (Outward.result k b p h).state.past.finiteTrace from fun _ => hs)]
    rfl

/-- **Reading a walk from fixed step data.** -/
theorem walk_rec {K : ℝ} (hK : 4 < K) {p : Word × ℝ} (ha : (tipB K p).permits (dual K) tipPlan) {v : HTest} (hv : OrthonormalTests (one v)) (s : Side) :
    ∃ N rd, Reads (tipB K p).law v (tipB K p).mean
      (fun h => tsupport (v : ℂ → ℝ) ⊆ H \ (N47_2Fin.Wal.wk (dual K) (tipB K p) s h).finiteTrace)
      (fun h => N47_2Fin.Wal.wk (dual K) (tipB K p) s h) N rd := by
  have hγ : Measurable fun i : Inf => i.2.2.2.1 := measurable_fst.comp (measurable_snd.comp (measurable_snd.comp measurable_snd))
  exact rec_of (N47_2Fin.dual_flowing hK) (N47_2Fin.tipSteps_valid _ _) (side_valid s) (permits_mono ha (side_sub s)) hv hγ

end IGBlueprint.Lib.N47_4Fin
