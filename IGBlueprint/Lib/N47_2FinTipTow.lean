import IGBlueprint.Lib.CondKernelAe
import IGBlueprint.Lib.AeFactor

/-!
# Node 47.2, the single step: two conditional laws

Two records of one experiment, a coarse one (`𝒢`, the retained history of the staged construction) and
a fine one (`𝒟`, the record of the blueprint walk). On an event `A` which the coarse record knows, and
on which every coarse event is a fine event (`Knows`), the coarse conditional law is the mixture of the
fine conditional laws (`Knows.tower`).
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal

namespace IGBlueprint.Lib.N47_2FinTip

variable {Ω : Type} {𝒢 𝒟 : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω]

/-- On `A`, up to null sets: the σ-algebra `𝒢` knows `A`, and `𝒢` is contained in `𝒟`. -/
structure Knows (𝒢 𝒟 : MeasurableSpace Ω) [mΩ : MeasurableSpace Ω] (P : Measure Ω) (A : Set Ω) : Prop where
  known : ∃ A', MeasurableSet[𝒢] A' ∧ A =ᵐ[P] A'
  sub : ∀ B, MeasurableSet[𝒢] B → ∃ B', MeasurableSet[𝒟] B' ∧ (A ∩ B : Set Ω) =ᵐ[P] B'

theorem Knows.of_factor {P : Measure Ω} {R C : Type} [MeasurableSpace R] [MeasurableSpace C]
    {r : Ω → R} {d : Ω → C} {A : Set Ω} {A' : Set R} {A'' : Set C} (hA' : MeasurableSet A')
    (hA : A =ᵐ[P] r ⁻¹' A') (hA'' : MeasurableSet A'') (hAd : A =ᵐ[P] d ⁻¹' A'') {F : C → R}
    (hF : Measurable F) (h : ∀ᵐ ω ∂P, ω ∈ A → r ω = F (d ω)) :
    Knows (MeasurableSpace.comap r inferInstance) (MeasurableSpace.comap d inferInstance) P A := by
  refine ⟨⟨_, ⟨A', hA', rfl⟩, hA⟩, ?_⟩
  rintro _ ⟨B, hB, rfl⟩
  refine ⟨d ⁻¹' (A'' ∩ F ⁻¹' B), ⟨_, hA''.inter (hF hB), rfl⟩, ?_⟩
  filter_upwards [hAd, h] with ω h1 h2
  have h1' : (ω ∈ A) = (d ω ∈ A'') := h1
  refine propext ⟨fun h3 => ⟨h1' ▸ h3.1, ?_⟩, fun h3 => ⟨h1'.symm ▸ h3.1, ?_⟩⟩
  · show F (d ω) ∈ B
    rw [← h2 h3.1]; exact h3.2
  · show r ω ∈ B
    rw [h2 (h1'.symm ▸ h3.1)]; exact h3.2

variable [StandardBorelSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {A : Set Ω}

/-- The coarse conditional law sees `A`. -/
theorem Knows.ae_mem (h : Knows 𝒢 𝒟 P A) (h𝒢 : 𝒢 ≤ mΩ) :
    ∀ᵐ ω₀ ∂P, ω₀ ∈ A → ∀ᵐ ω ∂condExpKernel P 𝒢 ω₀, ω ∈ A := by
  obtain ⟨A', hA', hA⟩ := h.known
  have h1 := condExpKernel_ae_eq_condExp h𝒢 (μ := P) (h𝒢 _ hA')
  have h2 : P[A'.indicator (fun _ => (1 : ℝ)) | 𝒢] = A'.indicator fun _ => (1 : ℝ) :=
    condExp_of_stronglyMeasurable h𝒢 (stronglyMeasurable_const.indicator hA')
      ((integrable_const (1 : ℝ)).indicator (h𝒢 _ hA'))
  filter_upwards [h1, hA, CondKernelAe.ae_ae_condExpKernel (m := 𝒢) hA] with ω₀ a1 a2 a3 a4
  have a5 : ω₀ ∈ A' := (show (ω₀ ∈ A) = (ω₀ ∈ A') from a2) ▸ a4
  have a6 : (condExpKernel P 𝒢 ω₀).real A' = 1 := by
    rw [a1, h2, indicator_of_mem a5]
  have a7 : ∀ᵐ ω ∂condExpKernel P 𝒢 ω₀, ω ∈ A' :=
    (prob_compl_eq_zero_iff (h𝒢 _ hA')).2 ((ENNReal.toReal_eq_one_iff _).1 a6)
  filter_upwards [a3, a7] with ω b1 b2
  exact (show (ω ∈ A) = (ω ∈ A') from b1) ▸ b2

/-- The coarse conditional law sees the complement of `A`. -/
theorem Knows.ae_notMem (h : Knows 𝒢 𝒟 P A) (h𝒢 : 𝒢 ≤ mΩ) :
    ∀ᵐ ω₀ ∂P, ω₀ ∉ A → ∀ᵐ ω ∂condExpKernel P 𝒢 ω₀, ω ∉ A := by
  obtain ⟨A', hA', hA⟩ := h.known
  have h1 : Knows 𝒢 𝒢 P Aᶜ := ⟨⟨A'ᶜ, hA'.compl, hA.compl⟩, fun B hB =>
    ⟨A'ᶜ ∩ B, hA'.compl.inter hB, hA.compl.inter (ae_eq_refl _)⟩⟩
  exact h1.ae_mem h𝒢

theorem Knows.set (h : Knows 𝒢 𝒟 P A) (h𝒢 : 𝒢 ≤ mΩ) (h𝒟 : 𝒟 ≤ mΩ) {B : Set Ω} (hB : MeasurableSet B) :
    ∀ᵐ ω₀ ∂P, ω₀ ∈ A → (condExpKernel P 𝒢 ω₀).real B =
      ∫ ω, (condExpKernel P 𝒟 ω).real B ∂condExpKernel P 𝒢 ω₀ := by
  obtain ⟨A', hA', hA⟩ := h.known
  set f : Ω → ℝ := B.indicator fun _ => 1
  set g : Ω → ℝ := fun ω => (condExpKernel P 𝒟 ω).real B
  have hf : Integrable f P := (integrable_const (1 : ℝ)).indicator hB
  have e1 : g =ᵐ[P] P[f | 𝒟] := condExpKernel_ae_eq_condExp h𝒟 hB
  have hg : Integrable g P := integrable_condExp.congr e1.symm
  have hi : ∀ G, MeasurableSet[𝒢] G → ∫ ω in G, A'.indicator f ω ∂P = ∫ ω in G, A'.indicator g ω ∂P := by
    intro G hG
    obtain ⟨D, hD, e⟩ := h.sub G hG
    have e2 : (G ∩ A' : Set Ω) =ᵐ[P] D := by
      refine Filter.EventuallyEq.trans ?_ e
      rw [inter_comm]
      exact hA.symm.inter (ae_eq_refl _)
    rw [setIntegral_indicator (h𝒢 _ hA'), setIntegral_indicator (h𝒢 _ hA'), setIntegral_congr_set e2,
      setIntegral_congr_set e2, ← setIntegral_condExp h𝒟 hf hD]
    exact setIntegral_congr_ae (h𝒟 _ hD) (e1.mono fun ω h _ => h.symm)
  have e3 : P[A'.indicator f | 𝒢] =ᵐ[P] P[A'.indicator g | 𝒢] := by
    refine (ae_eq_condExp_of_forall_setIntegral_eq h𝒢 (hg.indicator (h𝒢 _ hA'))
      (fun s _ _ => integrable_condExp.integrableOn) (fun s hs _ => ?_)
      stronglyMeasurable_condExp.aestronglyMeasurable)
    rw [setIntegral_condExp h𝒢 (hf.indicator (h𝒢 _ hA')) hs, hi s hs]
  filter_upwards [e3, condExp_indicator hf hA', condExp_indicator hg hA', hA,
    condExpKernel_ae_eq_condExp h𝒢 (μ := P) hB, condExp_ae_eq_integral_condExpKernel h𝒢 hg] with
    ω₀ a1 a2 a3 a4 a5 a6 a7
  have a8 : ω₀ ∈ A' := (show (ω₀ ∈ A) = (ω₀ ∈ A') from a4) ▸ a7
  rw [a2, a3, indicator_of_mem a8, indicator_of_mem a8] at a1
  rw [a5, a1, a6]

/-- The conditional laws given `𝒟` as a kernel on `Ω`. -/
def fine (h𝒟 : 𝒟 ≤ mΩ) (P : Measure Ω) [IsFiniteMeasure P] : Kernel Ω Ω :=
  (condExpKernel P 𝒟).comap id (measurable_id'' h𝒟)

instance (h𝒟 : 𝒟 ≤ mΩ) : IsMarkovKernel (fine h𝒟 P) := by unfold fine; infer_instance

/-- **The coarse conditional law is the mixture of the fine ones.** -/
theorem Knows.tower (h : Knows 𝒢 𝒟 P A) (h𝒢 : 𝒢 ≤ mΩ) (h𝒟 : 𝒟 ≤ mΩ) :
    ∀ᵐ ω₀ ∂P, ω₀ ∈ A → condExpKernel P 𝒢 ω₀ = (condExpKernel P 𝒢 ω₀).bind (fine h𝒟 P) := by
  have h1 := ae_all_iff.2 fun s : Finset ℕ => h.set h𝒢 h𝒟 (AeFactor.measurableSet_piGen (Y := Ω) s)
  filter_upwards [h1] with ω₀ a1 a2
  refine AeFactor.ext_piGen fun s => ?_
  have hs := AeFactor.measurableSet_piGen (Y := Ω) s
  rw [Measure.bind_apply hs (fine h𝒟 P).aemeasurable]
  have a4 := a1 s a2
  have a5 : ∫ ω, (condExpKernel P 𝒟 ω).real (AeFactor.piGen Ω s) ∂condExpKernel P 𝒢 ω₀ =
      (∫⁻ ω, fine h𝒟 P ω (AeFactor.piGen Ω s) ∂condExpKernel P 𝒢 ω₀).toReal :=
    integral_toReal ((fine h𝒟 P).measurable_coe hs).aemeasurable (Eventually.of_forall fun ω => measure_lt_top _ _)
  rw [a5] at a4
  refine (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (ne_of_lt ?_)).1 a4
  calc _ ≤ ∫⁻ _, 1 ∂condExpKernel P 𝒢 ω₀ := lintegral_mono fun ω => prob_le_one
    _ < ⊤ := by simp

omit [StandardBorelSpace Ω] in
/-- A measurable property that holds in almost every component holds in the mixture. -/
theorem ae_of_mix {ν : Measure Ω} {κ : Kernel Ω Ω} (h : ν = ν.bind κ) {p : Ω → Prop}
    (hp : MeasurableSet {ω | ¬ p ω}) (hκ : ∀ᵐ ω ∂ν, ∀ᵐ ω' ∂κ ω, p ω') : ∀ᵐ ω ∂ν, p ω := by
  rw [ae_iff, h, Measure.bind_apply hp κ.aemeasurable]
  exact lintegral_eq_zero_of_ae_eq_zero (hκ.mono fun ω hω => ae_iff.1 hω)

omit [StandardBorelSpace Ω] in
theorem integral_mix {ν : Measure Ω} [IsProbabilityMeasure ν] {κ : Kernel Ω Ω} [IsMarkovKernel κ]
    (h : ν = ν.bind κ) {f : Ω → ℂ} (hf : Integrable f ν) :
    ∫ ω, f ω ∂ν = ∫ ω, ∫ ω', f ω' ∂κ ω ∂ν := by
  have h1 : ν = (κ ∘ₖ Kernel.const Unit ν) () := h.trans (Measure.comp_eq_comp_const_apply)
  have h2 := Kernel.integral_comp (η := κ) (κ := Kernel.const Unit ν) (a := ()) (f := f) (h1 ▸ hf)
  rw [← h1] at h2
  exact h2

end IGBlueprint.Lib.N47_2FinTip
