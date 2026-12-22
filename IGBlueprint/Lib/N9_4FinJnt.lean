import IGBlueprint.Lib.N8_1FinMart
import IGBlueprint.Lib.N7_3FinInd

/-!
# Node 9.4: joint laws from a law and a kernel

`exists_joint`: the joint law of an input and an output drawn from an almost everywhere measurable
family of probability laws. `given_map`: a disintegration is a statement about the joint law.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N9_4Fin

open IGBlueprint

section Joint

variable {X Y Z Ω Ω' : Type} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
  [MeasurableSpace Ω] [MeasurableSpace Ω']

/-- An almost everywhere measurable family of probability laws is a Markov kernel off a null set. -/
theorem exists_markov [Nonempty Y] {μ : Measure X} {K : X → Measure Y} (hK : AEMeasurable K μ)
    (hp : ∀ᵐ x ∂μ, IsProbabilityMeasure (K x)) :
    ∃ κ : Kernel X Y, IsMarkovKernel κ ∧ ∀ᵐ x ∂μ, K x = κ x := by
  classical
  set M := hK.mk K with hM
  have hMm : Measurable M := hK.measurable_mk
  have hB : MeasurableSet {x | M x univ = 1} :=
    (Measure.measurable_coe MeasurableSet.univ).comp hMm (measurableSet_singleton 1)
  let c₀ : Y := Classical.arbitrary Y
  let κ : Kernel X Y := ⟨fun x => if x ∈ {x | M x univ = 1} then M x else Measure.dirac c₀,
    Measurable.ite hB hMm measurable_const⟩
  have hκ : ∀ x, κ x = if x ∈ {x | M x univ = 1} then M x else Measure.dirac c₀ := fun x => rfl
  refine ⟨κ, ⟨fun x => ?_⟩, ?_⟩
  · rw [hκ]
    split_ifs with h
    · exact ⟨h⟩
    · infer_instance
  · filter_upwards [hp, hK.ae_eq_mk] with x h1 h2
    have : x ∈ {x | M x univ = 1} := by
      show M x univ = 1
      rw [hM, ← h2]; exact h1.measure_univ
    rw [hκ, ite_eq_left this, hM, ← h2]

/-- **The joint law of an input and an output.** -/
theorem exists_joint [Nonempty Y] {μ : Measure X} [IsProbabilityMeasure μ] {K : X → Measure Y}
    (hK : AEMeasurable K μ) (hp : ∀ᵐ x ∂μ, IsProbabilityMeasure (K x)) :
    ∃ L : Measure (X × Y), IsProbabilityMeasure L ∧ L.map Prod.fst = μ ∧
      Given L Prod.fst Prod.snd K := by
  obtain ⟨κ, hκ, he⟩ := exists_markov hK hp
  have h1 : (μ ⊗ₘ κ).map Prod.fst = μ := Measure.fst_compProd _ _
  refine ⟨μ ⊗ₘ κ, inferInstance, h1, measurable_fst.aemeasurable, measurable_snd.aemeasurable,
    by rwa [h1], by rwa [h1], fun A B hA hB => ?_⟩
  have h2 : {ω : X × Y | ω.1 ∈ A ∧ ω.2 ∈ B} = A ×ˢ B := rfl
  rw [h2, Measure.compProd_apply_prod hA hB]
  have h3 : ∫⁻ ω in Prod.fst ⁻¹' A, K ω.1 B ∂(μ ⊗ₘ κ) = ∫⁻ x in A, K x B ∂μ := by
    have h4 : AEMeasurable (fun x => K x B) (((μ ⊗ₘ κ).map Prod.fst).restrict A) := by
      rw [h1]; exact ((Measure.measurable_coe hB).comp_aemeasurable hK).restrict
    rw [Measure.restrict_map measurable_fst hA] at h4
    rw [← lintegral_map' h4 measurable_fst.aemeasurable, ← Measure.restrict_map measurable_fst hA, h1]
  rw [h3]
  exact lintegral_congr_ae ((ae_restrict_of_ae he).mono fun x h => by
    show κ x B = K x B
    rw [h])

/-- A disintegration is a statement about the joint law. -/
theorem given_map {P : Measure Ω} {e : Ω → Ω'} (he : Measurable e) {F : Ω' → X} {G : Ω' → Y}
    (hF : Measurable F) (hG : Measurable G) {K : X → Measure Y} :
    Given (P.map e) F G K ↔ Given P (F ∘ e) (G ∘ e) K := by
  have h1 : (P.map e).map F = P.map (F ∘ e) := Measure.map_map hF he
  unfold Given
  rw [h1]
  refine ⟨fun ⟨_, _, h2, h3, h4⟩ => ⟨(hF.comp he).aemeasurable, (hG.comp he).aemeasurable, h2, h3,
    fun A B hA hB => ?_⟩, fun ⟨_, _, h2, h3, h4⟩ => ⟨hF.aemeasurable, hG.aemeasurable, h2, h3,
    fun A B hA hB => ?_⟩⟩
  all_goals
    have h5 : (P.map e) {ω | F ω ∈ A ∧ G ω ∈ B} = P {ω | (F ∘ e) ω ∈ A ∧ (G ∘ e) ω ∈ B} :=
      Measure.map_apply he ((hF hA).inter (hG hB))
    have h7 : AEMeasurable (fun ω' => K (F ω') B) (P.map e) := by
      refine ((Measure.measurable_coe hB).comp_aemeasurable ?_ : AEMeasurable _ _)
      refine AEMeasurable.comp_measurable (g := K) ?_ hF
      rwa [h1]
    have h6 : ∫⁻ ω in F ⁻¹' A, K (F ω) B ∂(P.map e) =
        ∫⁻ ω in (F ∘ e) ⁻¹' A, K ((F ∘ e) ω) B ∂P := by
      rw [Measure.restrict_map he (hF hA), lintegral_map' _ he.aemeasurable]
      · rfl
      · rw [← Measure.restrict_map he (hF hA)]
        exact h7.restrict
  · rw [← h5, ← h6]; exact h4 A B hA hB
  · rw [h5, h6]; exact h4 A B hA hB

/-- The family may be changed off a null set. -/
theorem given_congr {P : Measure Ω} {F : Ω → X} {G : Ω → Y} {K K' : X → Measure Y}
    (h : Given P F G K) (he : ∀ᵐ x ∂P.map F, K x = K' x) : Given P F G K' := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  refine ⟨h1, h2, h3.congr he, (h4.and he).mono fun x hx => hx.2 ▸ hx.1, fun A B hA hB => ?_⟩
  rw [h5 A B hA hB]
  exact lintegral_congr_ae ((ae_restrict_of_ae (ae_of_ae_map h1 he)).mono fun ω h => by
    show K (F ω) B = K' (F ω) B
    rw [h])

variable [StandardBorelSpace X] [StandardBorelSpace Y] [Nonempty Y]

/-- Means under a joint law, iterated. -/
theorem joint_lint {L : Measure (X × Y)} [IsFiniteMeasure L] {μ : Measure X} (hL : L.map Prod.fst = μ)
    {K : X → Measure Y} (hG : Given L Prod.fst Prod.snd K) {Λ : X × Y → ℝ≥0∞} (hΛ : AEMeasurable Λ L) :
    AEMeasurable (fun x => ∫⁻ y, Λ (x, y) ∂K x) μ ∧
      ∫⁻ x, ∫⁻ y, Λ (x, y) ∂K x ∂μ = ∫⁻ z, Λ z ∂L := by
  obtain ⟨-, h2, h3⟩ := N8_1Fin.given_lint (P := L) (F := Prod.fst) (G := Prod.snd) hG (Λ := Λ) hΛ
  have h4 : AEMeasurable (fun x => ∫⁻ y, Λ (x, y) ∂K x) μ := by
    rw [← hL]
    exact AeFactor.aemeasurable_of_factor measurable_fst (φ := h2.mk _) h2.measurable_mk
      (h2.ae_eq_mk.mono fun ω h => h.symm)
  refine ⟨h4, ?_⟩
  rw [← h3, ← hL]
  rw [← hL] at h4
  exact lintegral_map' h4 measurable_fst.aemeasurable

theorem joint_ae {L : Measure (X × Y)} [IsFiniteMeasure L] {μ : Measure X} (hL : L.map Prod.fst = μ)
    {K : X → Measure Y} (hG : Given L Prod.fst Prod.snd K) {G : Set (X × Y)} (hGm : MeasurableSet G)
    (h : ∀ᵐ x ∂μ, ∀ᵐ y ∂K x, (x, y) ∈ G) : ∀ᵐ z ∂L, z ∈ G := by
  obtain ⟨κ, hκ, he⟩ := N7_3Fin.exists_kernel_of_given hG
  have he' := ae_of_ae_map hG.1 he
  rw [← hL] at h
  refine ((N7_3Fin.cl_of_given hG he').ae_iff hGm).2 ?_
  filter_upwards [he', ae_of_ae_map hG.1 h] with z h1 h2
  rwa [← h1]

end Joint

end IGBlueprint.Lib.N9_4Fin
