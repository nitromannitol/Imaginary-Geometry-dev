import Mathlib.Probability.Kernel.CondDistrib
import Mathlib.Probability.Kernel.Composition.MeasureCompProd
import Mathlib.MeasureTheory.Function.FactorsThrough
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real

/-! # Node 4.1, the stop kernel: disintegration over a sub-σ-algebra

Pure measure theory. A probability space `(Ω', ρ)` with a map `f` onto `(Ω, P)`, a sub-σ-algebra `m`
of `Ω` and a random element `Y` of a standard Borel space. Then `Y` has a conditional law given
`f⁻¹ m` which is a family `Γ ω` indexed by `ω` (`exists_disintegration`):
* a function `k` measurable for `m` with the same integrals over the events of `m` as `u(Y)` is
  almost surely the integral of `u` against `Γ`;
* events of the pair (a function known at `m`, `Y`) are `ρ`-null exactly when almost every `Γ ω`
  gives them mass zero. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology

namespace IGBlueprint.Lib.N4_1Kernel

section Generic

variable {Ω' T Z : Type} [MeasurableSpace Ω'] [MeasurableSpace T] [MeasurableSpace Z]
  [StandardBorelSpace Z] [Nonempty Z] {ρ : Measure Ω'} [IsProbabilityMeasure ρ]

theorem condDistrib_integral_eq {f : Ω' → T} (hf : Measurable f) {Y : Ω' → Z} (hY : Measurable Y)
    {u : Z → ℂ} (hu : Measurable u) {C : ℝ} (hC : ∀ z, ‖u z‖ ≤ C) {k : T → ℂ} (hk : Measurable k)
    (hkC : ∀ t, ‖k t‖ ≤ C)
    (heq : ∀ A : Set T, MeasurableSet A → ∫ x in f ⁻¹' A, u (Y x) ∂ρ = ∫ x in f ⁻¹' A, k (f x) ∂ρ) :
    ∀ᵐ t ∂(ρ.map f), ∫ z, u z ∂(condDistrib Y f ρ t) = k t := by
  have hint : Integrable (fun x => u (Y x)) ρ :=
    Integrable.of_bound (hu.comp hY).aestronglyMeasurable C (Eventually.of_forall fun x => hC _)
  have h1 := condExp_ae_eq_integral_condDistrib hf hY.aemeasurable hu.stronglyMeasurable hint
  have h2 : (fun x => k (f x)) =ᵐ[ρ] ρ[fun x => u (Y x) | MeasurableSpace.comap f inferInstance] := by
    refine ae_eq_condExp_of_forall_setIntegral_eq hf.comap_le hint ?_ ?_ ?_
    · intro s _ _
      exact (Integrable.of_bound (hk.comp hf).aestronglyMeasurable C
        (Eventually.of_forall fun x => hkC _)).integrableOn
    · rintro s ⟨A, hA, rfl⟩ _
      exact (heq A hA).symm
    · exact (hk.comp (comap_measurable f)).stronglyMeasurable.aestronglyMeasurable
  have hm : Measurable fun t => ∫ z, u z ∂(condDistrib Y f ρ t) :=
    (hu.stronglyMeasurable.integral_kernel (κ := condDistrib Y f ρ)).measurable
  refine (ae_map_iff hf.aemeasurable (measurableSet_eq_fun hm hk)).2 ?_
  filter_upwards [h1, h2] with x h1 h2
  rw [← h1, ← h2]

theorem condDistrib_null_iff {f : Ω' → T} (hf : Measurable f) {Y : Ω' → Z} (hY : Measurable Y)
    {S : Type} [MeasurableSpace S] {g : T → S} (hg : Measurable g) {E : Set (S × Z)}
    (hE : MeasurableSet E) :
    ρ {x | (g (f x), Y x) ∈ E} = 0 ↔
      ∀ᵐ t ∂(ρ.map f), condDistrib Y f ρ t {z | (g t, z) ∈ E} = 0 := by
  have hE' : MeasurableSet ((fun p : T × Z => (g p.1, p.2)) ⁻¹' E) :=
    ((hg.comp measurable_fst).prodMk measurable_snd) hE
  have h1 : ρ {x | (g (f x), Y x) ∈ E} =
      ((ρ.map f) ⊗ₘ condDistrib Y f ρ) ((fun p : T × Z => (g p.1, p.2)) ⁻¹' E) := by
    rw [compProd_map_condDistrib hf.aemeasurable hY.aemeasurable, Measure.map_apply (hf.prodMk hY) hE']
    rfl
  rw [h1, Measure.compProd_apply hE',
    lintegral_eq_zero_iff (Kernel.measurable_kernel_prodMk_left hE')]
  rfl

theorem measurableSet_condDistrib_null {f : Ω' → T} {Y : Ω' → Z}
    {S : Type} [MeasurableSpace S] {g : T → S} (hg : Measurable g) {E : Set (S × Z)}
    (hE : MeasurableSet E) :
    MeasurableSet {t | condDistrib Y f ρ t {z | (g t, z) ∈ E} = 0} := by
  have hE' : MeasurableSet ((fun p : T × Z => (g p.1, p.2)) ⁻¹' E) :=
    ((hg.comp measurable_fst).prodMk measurable_snd) hE
  exact (Kernel.measurable_kernel_prodMk_left (κ := condDistrib Y f ρ) hE')
    (measurableSet_singleton 0)

/-- The conditional law of `Y` given `f`, as a family of measures. -/
theorem exists_disint_gen {f : Ω' → T} (hf : Measurable f) {Y : Ω' → Z} (hY : Measurable Y) :
    ∃ Γ : T → Measure Z, (∀ t, IsProbabilityMeasure (Γ t)) ∧
      (∀ (u : Z → ℂ) (k : T → ℂ) (C : ℝ), Measurable u → Measurable k → (∀ z, ‖u z‖ ≤ C) →
        (∀ t, ‖k t‖ ≤ C) →
        (∀ A, MeasurableSet A → ∫ x in f ⁻¹' A, u (Y x) ∂ρ = ∫ x in f ⁻¹' A, k (f x) ∂ρ) →
        ∀ᵐ t ∂(ρ.map f), ∫ z, u z ∂(Γ t) = k t) ∧
      ∀ {S : Type} [MeasurableSpace S] (g : T → S), Measurable g → ∀ E : Set (S × Z),
        MeasurableSet E →
        MeasurableSet {t | Γ t {z | (g t, z) ∈ E} = 0} ∧
        (ρ {x | (g (f x), Y x) ∈ E} = 0 ↔ ∀ᵐ t ∂(ρ.map f), Γ t {z | (g t, z) ∈ E} = 0) :=
  ⟨fun t => condDistrib Y f ρ t, fun _ => inferInstance,
    fun _ _ _ hu hk hC hkC heq => condDistrib_integral_eq hf hY hu hC hk hkC heq,
    fun _ hg _ hE => ⟨measurableSet_condDistrib_null hg hE, condDistrib_null_iff hf hY hg hE⟩⟩

end Generic

/-- **Disintegration over a sub-σ-algebra.** -/
theorem exists_disintegration {Ω' Ω Z : Type} [mΩ' : MeasurableSpace Ω'] [mΩ : MeasurableSpace Ω]
    [MeasurableSpace Z] [StandardBorelSpace Z] [Nonempty Z] {ρ : Measure Ω'}
    [IsProbabilityMeasure ρ] {P : Measure Ω} {f : Ω' → Ω} (hf : Measurable f) (hfP : ρ.map f = P)
    {Y : Ω' → Z} (hY : Measurable Y) {m : MeasurableSpace Ω} (hm : m ≤ mΩ) :
    ∃ Γ : Ω → Measure Z, (∀ ω, IsProbabilityMeasure (Γ ω)) ∧
      (∀ (u : Z → ℂ) (k : Ω → ℂ) (C : ℝ), Measurable u → Measurable[m] k → (∀ z, ‖u z‖ ≤ C) →
        (∀ ω, ‖k ω‖ ≤ C) →
        (∀ A, MeasurableSet[m] A → ∫ x in f ⁻¹' A, u (Y x) ∂ρ = ∫ x in f ⁻¹' A, k (f x) ∂ρ) →
        ∀ᵐ ω ∂P, ∫ z, u z ∂(Γ ω) = k ω) ∧
      ∀ {S : Type} [MeasurableSpace S] (g : Ω → S), Measurable[m] g → ∀ E : Set (S × Z),
        MeasurableSet E →
        (ρ {x | (g (f x), Y x) ∈ E} = 0 ↔ ∀ᵐ ω ∂P, Γ ω {z | (g ω, z) ∈ E} = 0) := by
  have hfm : Measurable[mΩ', m] f := hf.mono le_rfl hm
  have hmap : @Measure.map _ _ mΩ' m f ρ = P.trim hm := by
    refine @Measure.ext Ω m _ _ fun s hs => ?_
    rw [trim_measurableSet_eq hm hs, ← hfP, @Measure.map_apply _ _ mΩ' m _ _ hfm _ hs,
      Measure.map_apply hf (hm _ hs)]
  obtain ⟨Γ, h1, h2, h3⟩ := @exists_disint_gen Ω' Ω Z mΩ' m _ _ _ ρ _ f hfm Y hY
  refine ⟨Γ, h1, fun u k C hu hk hC hkC heq => ?_, fun {S} _ g hg E hE => ?_⟩
  · have h := h2 u k C hu hk hC hkC heq
    rw [hmap] at h
    exact ae_of_ae_trim hm h
  · obtain ⟨hs, hiff⟩ := h3 g hg E hE
    rw [hiff, hmap]
    refine ⟨fun h => ae_of_ae_trim hm h, fun h => ?_⟩
    rw [ae_iff] at h ⊢
    exact (trim_measurableSet_eq hm hs.compl).trans h

end IGBlueprint.Lib.N4_1Kernel
