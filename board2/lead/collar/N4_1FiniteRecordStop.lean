import InteractingSLE.Spec.Ito.FiltrationBasic

/-! The supremum of a sequence of observed stops is a stopping
time. On the usual augmentation, a finite positive record can be
made finite and positive on every sample by a null modification. -/
set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory
open scoped NNReal ENNReal
open InteractingSLE InteractingSLE.Ito
namespace IGBlueprint.Lib.N4_1

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {F : Filtration ℝ≥0 mΩ} {P : Measure Ω}

theorem record_sup_stopping {τ : ℕ → Ω → ℝ≥0∞} (hτ : ∀ n, IsStoppingTime F (τ n)) :
    IsStoppingTime F (fun ω => ⨆ n, τ n ω) := by
  intro t
  have he : {ω | (⨆ n,τ n ω)≤t} = ⋂ n, {ω | τ n ω≤t} := by
    ext ω
    simp only [mem_setOf_eq,mem_iInter,iSup_le_iff]
  change MeasurableSet[F t] {ω | (⨆ n, τ n ω) ≤ (t:ℝ≥0∞)}
  rw [he]
  exact MeasurableSet.iInter fun n => hτ n t

theorem finite_positive_record_version {τ : Ω → ℝ≥0∞}
    (hτ : IsStoppingTime F τ)
    (hgood : ∀ᵐ ω ∂P, 0<τ ω ∧ τ ω≠⊤) :
    ∃ σ : Ω → ℝ≥0, IsStoppingTime (usualAugmentation F P) (fun ω => (σ ω:WithTop ℝ≥0)) ∧
      (∀ ω, 0<σ ω) ∧ (fun ω => (σ ω:ℝ≥0∞))=ᵐ[P]τ := by
  let D := {ω | ¬ (0<τ ω ∧ τ ω≠⊤)}
  have hm : Measurable τ := hτ.measurable.mono hτ.measurableSpace_le le_rfl
  have hD : MeasurableSet D := (measurableSet_lt measurable_const hm |>.inter
    (measurableSet_eq_fun hm measurable_const).compl).compl
  have hD0 : P D=0 := ae_iff.1 hgood
  let σ := fun ω => if ω∈D then (1:ℝ≥0) else (τ ω).toNNReal
  have hcoe (ω : Ω) (hω : ω∉D) : (σ ω:ℝ≥0∞)=τ ω := by
    have hg : 0<τ ω ∧ τ ω≠⊤ := not_not.1 hω
    rw [show σ ω=(τ ω).toNNReal from if_neg hω,ENNReal.coe_toNNReal hg.2]
  refine ⟨σ,?_,?_,hgood.mono fun ω hω => hcoe ω (by simpa [D] using hω)⟩
  · intro t
    have hDm : MeasurableSet[usualAugmentation F P t] D := measurableSet_usualAugmentation_of_null hD hD0 t
    have hτm : MeasurableSet[usualAugmentation F P t] {ω | τ ω≤t} :=
      (le_usualAugmentation F P t) _ (hτ t)
    have he : {ω | (σ ω:WithTop ℝ≥0)≤t}=
        (Dᶜ∩{ω | τ ω≤t})∪(if (1:ℝ≥0)≤t then D else ∅) := by
      ext ω
      by_cases hω : ω∈D
      · simp [σ,hω]
        exact WithTop.coe_le_coe
      · have he := hcoe ω hω
        by_cases ht : (1:ℝ≥0)≤t <;> simp [hω,ht,he] <;> rfl
    rw [he]
    exact (hDm.compl.inter hτm).union (by split <;> simp [hDm])
  · intro ω
    by_cases hω : ω∈D
    · simp [σ,hω]
    · have hg : 0<τ ω ∧ τ ω≠⊤ := not_not.1 hω
      rw [show σ ω=(τ ω).toNNReal from if_neg hω]
      exact ENNReal.toNNReal_pos hg.1.ne' hg.2

end IGBlueprint.Lib.N4_1

#print axioms IGBlueprint.Lib.N4_1.record_sup_stopping
#print axioms IGBlueprint.Lib.N4_1.finite_positive_record_version
