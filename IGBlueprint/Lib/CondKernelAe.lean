import IGBlueprint.Lib.MathlibAll

/-!
# Almost sure statements and the conditional expectation kernel

For any σ-algebra `m` (not necessarily below the ambient one), `condExpKernel P m` disintegrates `P`
on measurable sets (`lintegral_condExpKernel`). Hence:

* `ae_ae_condExpKernel`: a `P`-almost sure property holds, for `P`-almost every `ω₀`, almost surely
  under `condExpKernel P m ω₀`;
* `ae_of_ae_ae_condExpKernel`: conversely, a property that holds, for `P`-almost every `ω₀`, almost
  surely under `condExpKernel P m ω₀`, holds `P`-almost surely, provided its failure set is
  `P`-null-measurable.
-/

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace IGBlueprint.Lib.CondKernelAe

variable {Ω : Type*} {m : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] [StandardBorelSpace Ω] {P : Measure Ω}
  [IsFiniteMeasure P]

theorem condExpKernel_apply_inf (ω : Ω) :
    condExpKernel P m ω = condExpKernel P (m ⊓ mΩ) ω := by
  rcases isEmpty_or_nonempty Ω with h | h
  · exact isEmptyElim ω
  rw [condExpKernel_apply_eq_condDistrib, condExpKernel_apply_eq_condDistrib, inf_assoc, inf_idem]

/-- **Disintegration on measurable sets.** -/
theorem lintegral_condExpKernel {A : Set Ω} (hA : MeasurableSet A) :
    ∫⁻ ω₀, condExpKernel P m ω₀ A ∂P = P A := by
  have hm : m ⊓ mΩ ≤ mΩ := inf_le_right
  have hmeas : Measurable[m ⊓ mΩ] fun ω₀ => condExpKernel P (m ⊓ mΩ) ω₀ A :=
    (condExpKernel P (m ⊓ mΩ)).measurable_coe hA
  have h1 : P A = ∫⁻ ω₀, condExpKernel P (m ⊓ mΩ) ω₀ A ∂(P.trim hm) := by
    conv_lhs => rw [← condExpKernel_comp_trim (μ := P) hm]
    exact Measure.bind_apply hA (Kernel.aemeasurable _)
  rw [h1, lintegral_trim hm hmeas]
  simp_rw [condExpKernel_apply_inf (m := m)]

/-- **From `P` to the conditional laws.** -/
theorem ae_ae_condExpKernel {p : Ω → Prop} (h : ∀ᵐ ω ∂P, p ω) :
    ∀ᵐ ω₀ ∂P, ∀ᵐ ω ∂condExpKernel P m ω₀, p ω := by
  set Z := toMeasurable P {ω | ¬ p ω}
  have hZ : P Z = 0 := by
    show P (toMeasurable P {ω | ¬ p ω}) = 0
    rw [measure_toMeasurable]; exact ae_iff.1 h
  have hint : ∫⁻ ω₀, condExpKernel P m ω₀ Z ∂P = 0 := by
    rw [lintegral_condExpKernel (m := m) (measurableSet_toMeasurable _ _), hZ]
  have hmeas : Measurable fun ω₀ => condExpKernel P m ω₀ Z := by
    have := (condExpKernel P (m ⊓ mΩ)).measurable_coe (measurableSet_toMeasurable P {ω | ¬ p ω})
    have e : (fun ω₀ => condExpKernel P m ω₀ Z) = fun ω₀ => condExpKernel P (m ⊓ mΩ) ω₀ Z :=
      funext fun ω₀ => by rw [condExpKernel_apply_inf (m := m)]
    rw [e]; exact this.mono inf_le_right le_rfl
  filter_upwards [(lintegral_eq_zero_iff hmeas).1 hint] with ω₀ h0
  refine ae_iff.2 (measure_mono_null (subset_toMeasurable P _) ?_)
  exact h0

/-- **From the conditional laws to `P`**, for a property whose failure set is null-measurable. -/
theorem ae_of_ae_ae_condExpKernel {p : Ω → Prop}
    (hN : NullMeasurableSet {ω | ¬ p ω} P) (h : ∀ᵐ ω₀ ∂P, ∀ᵐ ω ∂condExpKernel P m ω₀, p ω) :
    ∀ᵐ ω ∂P, p ω := by
  set N := {ω | ¬ p ω}
  set M := toMeasurable P N
  have hMN : M =ᵐ[P] N := hN.toMeasurable_ae_eq
  have hd : P (M \ N) = 0 := by
    have := hMN.le
    exact ae_le_set.1 this
  have hdd := ae_ae_condExpKernel (P := P) (m := m) (p := fun ω => ω ∉ M \ N)
    (measure_eq_zero_iff_ae_notMem.1 hd)
  have hMint : ∫⁻ ω₀, condExpKernel P m ω₀ M ∂P = 0 := by
    refine lintegral_eq_zero_of_ae_eq_zero ?_
    filter_upwards [h, hdd] with ω₀ h1 h2
    have hN0 : condExpKernel P m ω₀ N = 0 := ae_iff.1 h1
    have hD0 : condExpKernel P m ω₀ (M \ N) = 0 := measure_eq_zero_iff_ae_notMem.2 h2
    have hsub : M ⊆ N ∪ (M \ N) := fun x hx => by
      by_cases hxN : x ∈ N
      · exact Or.inl hxN
      · exact Or.inr ⟨hx, hxN⟩
    simp only [Pi.zero_apply]
    exact measure_mono_null hsub (measure_union_null hN0 hD0)
  rw [lintegral_condExpKernel (m := m) (measurableSet_toMeasurable _ _)] at hMint
  exact ae_iff.2 (measure_mono_null (subset_toMeasurable P N) hMint)

/-- **A conditioning event is decided by the conditional laws**: if `A` is measurable for `m` and for
the ambient σ-algebra, then for `P`-almost every `ω₀`, almost every `ω` under `condExpKernel P m ω₀`
lies in `A` exactly when `ω₀` does. -/
theorem ae_ae_mem_iff {A : Set Ω} (hAm : MeasurableSet[m] A) (hA : MeasurableSet A) :
    ∀ᵐ ω₀ ∂P, ∀ᵐ ω ∂condExpKernel P m ω₀, (ω ∈ A ↔ ω₀ ∈ A) := by
  have hA' : MeasurableSet[m ⊓ mΩ] A := MeasurableSpace.measurableSet_inf.2 ⟨hAm, hA⟩
  have hsm : StronglyMeasurable[m ⊓ mΩ] (A.indicator fun _ : Ω => (1 : ℝ)) :=
    (@stronglyMeasurable_const Ω ℝ (m ⊓ mΩ) _ (1 : ℝ)).indicator hA'
  have hce : P[A.indicator (fun _ : Ω => (1 : ℝ)) | m ⊓ mΩ] = A.indicator fun _ : Ω => (1 : ℝ) :=
    condExp_of_stronglyMeasurable inf_le_right hsm ((integrable_const (1 : ℝ)).indicator hA)
  filter_upwards [condExpKernel_ae_eq_condExp' (μ := P) (m := m) hA] with ω₀ h
  rw [hce] at h
  by_cases h0 : ω₀ ∈ A
  · rw [indicator_of_mem h0, measureReal_def, ENNReal.toReal_eq_one_iff] at h
    have hc : condExpKernel P m ω₀ Aᶜ = 0 := (prob_compl_eq_zero_iff hA).2 h
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 hc] with ω hω
    simp only [mem_compl_iff, not_not] at hω
    exact ⟨fun _ => h0, fun _ => hω⟩
  · rw [indicator_of_notMem h0, measureReal_eq_zero_iff] at h
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 h] with ω hω
    exact ⟨fun h' => absurd h' hω, fun h' => absurd h' h0⟩

end IGBlueprint.Lib.CondKernelAe
