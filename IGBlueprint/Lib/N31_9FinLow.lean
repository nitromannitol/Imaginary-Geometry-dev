import IGBlueprint.Laws

/-!
# Node 31.9: the conditional mass of the value which is taken does not go to zero

`given_low`: given an observation, the value `q (J x) = b` has conditional mass below `δ` with probability at most `δ`, whatever the
observation is. `recur`: so for a sequence of observations the conditional masses of two fixed values are infinitely often at least
some positive number, at once.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace IGBlueprint.Lib.N31_9Fin

open IGBlueprint

variable {Ω X C D : Type} [MeasurableSpace Ω] [MeasurableSpace X] [MeasurableSpace C] {P : Measure Ω}

/-- **A value of small conditional mass is rarely taken.** -/
theorem given_low [IsProbabilityMeasure P] {F : Ω → X} {J : Ω → C} {K : X → Measure C} (h : Given P F J K) {B : Set C}
    (hB : MeasurableSet B) (δ : ℝ≥0∞) : P {x | J x ∈ B ∧ K (F x) B < δ} ≤ δ := by
  obtain ⟨hF, hJ, hK, -, hG⟩ := h
  have hA : MeasurableSet {z | hK.mk K z B < δ} :=
    measurableSet_lt ((Measure.measurable_coe hB).comp hK.measurable_mk) measurable_const
  have he : ∀ᵐ x ∂P, K (F x) = hK.mk K (F x) := ae_of_ae_map hF hK.ae_eq_mk
  calc P {x | J x ∈ B ∧ K (F x) B < δ} = P {x | F x ∈ {z | hK.mk K z B < δ} ∧ J x ∈ B} := by
        refine measure_congr ?_
        filter_upwards [he] with x hx
        show (J x ∈ B ∧ K (F x) B < δ) = (hK.mk K (F x) B < δ ∧ J x ∈ B)
        rw [hx, and_comm]
    _ = ∫⁻ x in F ⁻¹' {z | hK.mk K z B < δ}, K (F x) B ∂P := hG _ _ hA hB
    _ ≤ ∫⁻ _ in F ⁻¹' {z | hK.mk K z B < δ}, δ ∂P := by
        refine lintegral_mono_ae ?_
        filter_upwards [ae_restrict_of_ae he, ae_restrict_mem₀ (hF.nullMeasurableSet_preimage hA)] with x h1 h2
        rw [h1]; exact le_of_lt h2
    _ ≤ δ := by
        rw [lintegral_const, Measure.restrict_apply_univ]
        exact mul_le_of_le_one_right' prob_le_one

/-- What holds from some index on has at most the bound of the single events. -/
theorem eventually_le {B : ℕ → Set Ω} {c : ℝ≥0∞} {m : ℕ} (h : ∀ n ≥ m, P (B n) ≤ c) : P {x | ∀ᶠ n in atTop, x ∈ B n} ≤ c := by
  have e : {x | ∀ᶠ n in atTop, x ∈ B n} = ⋃ n, ⋂ l ≥ n, B l := by
    ext x; simp only [mem_ofPred_eq, eventually_atTop, mem_iUnion, mem_iInter]
  have hm : Monotone fun n => ⋂ l ≥ n, B l := fun a b hab x hx => mem_iInter₂.2 fun l hl => mem_iInter₂.1 hx l (hab.trans hl)
  rw [e, hm.measure_iUnion]
  refine iSup_le fun n => ?_
  exact (measure_mono (iInter₂_subset (max n m) (le_max_left _ _))).trans (h _ (le_max_right _ _))

/-- **Two masses are infinitely often bounded below at once.** -/
theorem recur [Countable D] {κ₁ κ₂ : Ω → D} {g₁ g₂ : ℕ → Ω → ℝ≥0∞} {m : ℕ}
    (h₁ : ∀ b (δ : ℝ≥0∞), ∀ n ≥ m, P {x | κ₁ x = b ∧ g₁ n x < δ} ≤ δ) (h₂ : ∀ b (δ : ℝ≥0∞), ∀ n ≥ m, P {x | κ₂ x = b ∧ g₂ n x < δ} ≤ δ) :
    ∀ᵐ x ∂P, ∃ δ : ℝ≥0∞, 0 < δ ∧ ∃ᶠ n in atTop, δ ≤ g₁ n x ∧ δ ≤ g₂ n x := by
  have key : ∀ b b' : D, ∀ᵐ x ∂P, κ₁ x = b → κ₂ x = b' → ∃ δ : ℝ≥0∞, 0 < δ ∧ ∃ᶠ n in atTop, δ ≤ g₁ n x ∧ δ ≤ g₂ n x := by
    intro b b'
    refine le_antisymm (ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_) bot_le
    have hδ : (0 : ℝ≥0∞) < ε / 2 := ENNReal.div_pos (by exact_mod_cast hε.ne') (by simp)
    rw [zero_add]
    have h1 : ∀ n ≥ m, P ({x | κ₁ x = b ∧ g₁ n x < ε / 2} ∪ {x | κ₂ x = b' ∧ g₂ n x < ε / 2}) ≤ ε := fun n hn =>
      (measure_union_le _ _).trans ((add_le_add (h₁ b _ n hn) (h₂ b' _ n hn)).trans (ENNReal.add_halves _).le)
    refine (measure_mono fun x hx => ?_).trans (eventually_le h1)
    simp only [mem_compl_iff, mem_ofPred_eq, not_forall] at hx
    obtain ⟨e1, e2, h3⟩ := hx
    have h4 : ¬ ∃ᶠ n in atTop, (ε / 2 : ℝ≥0∞) ≤ g₁ n x ∧ (ε / 2 : ℝ≥0∞) ≤ g₂ n x := fun h => h3 ⟨_, hδ, h⟩
    rw [not_frequently] at h4
    refine h4.mono fun n hn => ?_
    by_cases h5 : g₁ n x < ε / 2
    · exact Or.inl ⟨e1, h5⟩
    · exact Or.inr ⟨e2, lt_of_not_ge fun h6 => hn ⟨not_lt.1 h5, h6⟩⟩
  filter_upwards [ae_all_iff.2 fun b => ae_all_iff.2 (key b)] with x hx
  exact hx _ _ rfl rfl

end IGBlueprint.Lib.N31_9Fin
