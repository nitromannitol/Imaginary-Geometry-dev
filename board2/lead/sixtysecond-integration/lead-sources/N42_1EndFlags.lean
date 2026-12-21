import IGBlueprint.Lib.N2_3Stage
import IGBlueprint.Lib.N4_1Stage

/-! The two Boolean flags in a disclosed event remain measurable at a
closed horizon, even when the test fires exactly at the natural
lifetime. The equality case uses the full original frozen stage. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N42_1EndFlags

open InteractingSLE

/-- If the closed record extends to the natural lifetime, freezing
the already frozen stage leaves all of its coordinates unchanged. -/
theorem eq_original_at_life {a Z : Stage} {w : Word} (hf : a.toDrive.frozen w)
    (hg : a.generated) (hl : Z.life = a.life)
    (hW : ∀ t, Z.W t = a.W (min (t:ℝ≥0∞) a.life).toNNReal)
    (hV : ∀ s i t, Z.V s i t = a.V s i (min (t:ℝ≥0∞) a.life).toNNReal)
    (hη : ∀ t, Z.η t = a.η (min (t:ℝ≥0∞) a.life).toNNReal) : Z = a := by
  apply N2_3.stage_ext
  · apply N2_3.drive_ext
    · funext t
      rw [hW]
      by_cases ht : (t:ℝ≥0∞) ≤ a.life
      · rw [min_eq_left ht,ENNReal.toNNReal_coe]
      · rw [min_eq_right (le_of_not_ge ht)]
        exact (hf.2.2.2 t (le_of_not_ge ht)).1.symm
    · funext s i t
      rw [hV]
      by_cases ht : (t:ℝ≥0∞) ≤ a.life
      · rw [min_eq_left ht,ENNReal.toNNReal_coe]
      · rw [min_eq_right (le_of_not_ge ht)]
        exact ((hf.2.2.2 t (le_of_not_ge ht)).2 s i).symm
    · exact hl
  · funext t
    rw [hη]
    by_cases ht : (t:ℝ≥0∞) ≤ a.life
    · rw [min_eq_left ht,ENNReal.toNNReal_coe]
    · rw [min_eq_right (le_of_not_ge ht)]
      exact (hg.2.2.1 t (le_of_not_ge ht)).symm

variable {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
  {w : Word} {X Z : Ω → Stage} (r : RecordedDrive w X)

/-- The announced record knows whether the stop was a natural threshold,
and whether the original test fired (including simultaneous firing). -/
theorem exists_end_flags {test : Stage → ℝ≥0∞} (htest : Measurable test)
    (hT : IsStoppingTime (driveInfo P w X r) (test ∘ X))
    {τ : ℕ → Ω → ℝ≥0∞} (hτ : ∀ n, IsStoppingTime (driveInfo P w X r) (τ n))
    (hflag : ∀ᵐ ω ∂P, (∀ n, τ n ω < test (X ω)) ↔ (X ω).life ≤ test (X ω))
    (hfg : ∀ᵐ ω ∂P, (X ω).toDrive.frozen w ∧ (X ω).generated)
    (hZ : Measurable[⨆ n, (hτ n).measurableSpace] Z)
    (hread : ∀ᵐ ω ∂P,
      let σ := min (test (X ω)) (X ω).life
      (Z ω).life = σ ∧
      (∀ t, (Z ω).W t = (X ω).W (min (t:ℝ≥0∞) σ).toNNReal) ∧
      (∀ s i t, (Z ω).V s i t = (X ω).V s i (min (t:ℝ≥0∞) σ).toNNReal) ∧
      (∀ t, (Z ω).η t = (X ω).η (min (t:ℝ≥0∞) σ).toNNReal)) :
    let G := ⨆ n, (hτ n).measurableSpace
    ∃ N U : Ω → Bool, Measurable[G] N ∧ Measurable[G] U ∧
      (N =ᵐ[P] fun ω => decide ((X ω).life ≤ test (X ω))) ∧
      (U =ᵐ[P] fun ω => decide (test (X ω) ≤ (X ω).life)) := by
  let G := ⨆ n, (hτ n).measurableSpace
  let E : Set Ω := {ω | ∀ n, τ n ω < test (X ω)}
  have hE : MeasurableSet[G] E := by
    rw [show E = ⋂ n, {ω | τ n ω < test (X ω)} from by ext ω; simp [E]]
    apply MeasurableSet.iInter
    intro n
    have hm := hT.measurableSet_stopping_time_le (hτ n)
    have he : {ω | τ n ω < test (X ω)} = {ω | test (X ω) ≤ τ n ω}ᶜ := by
      ext ω
      simp [not_le]
    rw [he]
    exact (le_iSup (fun n => (hτ n).measurableSpace) n) _ hm.compl
  let N : Ω → Bool := fun ω => if ω∈E then true else false
  let U : Ω → Bool := fun ω => if ω∈E then decide (test (Z ω) ≤ (Z ω).life) else true
  have hN : Measurable[G] N := Measurable.ite hE measurable_const measurable_const
  have htestZ : Measurable[G] fun ω => decide (test (Z ω) ≤ (Z ω).life) := by
    have hS := measurableSet_le (htest.comp hZ) (PathMeasurable.measurable_life.comp hZ)
    have he : (fun ω => decide (test (Z ω) ≤ (Z ω).life)) =
        fun ω => if test (Z ω) ≤ (Z ω).life then true else false := by
      funext ω
      by_cases h : test (Z ω) ≤ (Z ω).life <;> simp [h]
    rw [he]
    exact Measurable.ite hS measurable_const measurable_const
  refine ⟨N,U,hN,Measurable.ite hE htestZ measurable_const,?_,?_⟩
  · filter_upwards [hflag] with ω hω
    have he : ω ∈ E ↔ (X ω).life ≤ test (X ω) := hω
    by_cases h : ω∈E
    · simp [N,h,he.1 h]
    · have hn : ¬ (X ω).life ≤ test (X ω) := fun hl => h (he.2 hl)
      simp [N,h,hn]
  · filter_upwards [hflag,hfg,hread] with ω hω hfg hr
    by_cases h : ω∈E
    · have hl : (X ω).life ≤ test (X ω) := hω.1 h
      have hσ : min (test (X ω)) (X ω).life = (X ω).life := min_eq_right hl
      dsimp only at hr
      rw [hσ] at hr
      have he := eq_original_at_life hfg.1 hfg.2 hr.1 hr.2.1 hr.2.2.1 hr.2.2.2
      simp [U,h,he]
    · have hl : test (X ω) ≤ (X ω).life := (lt_of_not_ge (fun hl => h (hω.2 hl))).le
      simp [U,h,hl]

end IGBlueprint.Lib.N42_1EndFlags

#print axioms IGBlueprint.Lib.N42_1EndFlags.eq_original_at_life
#print axioms IGBlueprint.Lib.N42_1EndFlags.exists_end_flags
