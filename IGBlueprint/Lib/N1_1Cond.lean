import IGBlueprint.Laws

/-!
# Node 1.1, step 1: reading a restart statement almost surely

`Given P F G K` (the rectangle identity of `Laws.lean`) says that the joint law of `(F, G)` is
`P.map F ⊗ₘ K`. Hence a jointly measurable property that holds `K x`-almost surely for
`P.map F`-almost every `x` holds `P`-almost surely along `(F, G)` (`ae_of_given`). This is how
the Markov property of the restart statement is used at countably many stops.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal

namespace IGBlueprint.Lib.N1_1

variable {Ω X Y : Type} [MeasurableSpace Ω] [MeasurableSpace X] [MeasurableSpace Y]

/-- A Markov kernel equal to `K` almost everywhere. -/
theorem exists_markov_version [Nonempty Y] {μ : Measure X} {K : X → Measure Y}
    (hK : AEMeasurable K μ) (hp : ∀ᵐ x ∂μ, IsProbabilityMeasure (K x)) :
    ∃ κ : Kernel X Y, IsMarkovKernel κ ∧ ∀ᵐ x ∂μ, κ x = K x := by
  classical
  obtain y0 : Y := Classical.arbitrary Y
  set L := hK.mk K
  have hLm : Measurable L := hK.measurable_mk
  have hset : MeasurableSet {x | L x univ = 1} :=
    measurableSet_eq_fun (Measure.measurable_coe MeasurableSet.univ |>.comp hLm) measurable_const
  let M : X → Measure Y := fun x => if L x univ = 1 then L x else Measure.dirac y0
  have hMm : Measurable M := Measurable.ite hset hLm measurable_const
  have hMp : ∀ x, IsProbabilityMeasure (M x) := fun x => by
    by_cases h : L x univ = 1
    · simp only [M, h, if_true]
      exact ⟨h⟩
    · show IsProbabilityMeasure (if L x univ = 1 then L x else Measure.dirac y0)
      rw [if_neg h]
      infer_instance
  refine ⟨⟨M, hMm⟩, ⟨fun x => hMp x⟩, ?_⟩
  filter_upwards [hK.ae_eq_mk, hp] with x hx hpx
  have h1 : L x univ = 1 := by
    rw [show L x = K x from hx.symm]
    exact measure_univ
  show M x = K x
  simp only [M, h1, if_true]
  exact hx.symm

/-- **The joint law under `Given`**. -/
theorem map_pair_eq_compProd [Nonempty Y] {P : Measure Ω} [IsFiniteMeasure P] {F : Ω → X}
    {G : Ω → Y} {K : X → Measure Y} (hG : Given P F G K) :
    ∃ κ : Kernel X Y, IsMarkovKernel κ ∧ (∀ᵐ x ∂P.map F, κ x = K x) ∧
      P.map (fun ω => (F ω, G ω)) = (P.map F) ⊗ₘ κ := by
  obtain ⟨hF, hGm, hK, hp, hrect⟩ := hG
  obtain ⟨κ, hκ, hκK⟩ := exists_markov_version hK hp
  refine ⟨κ, hκ, hκK, ?_⟩
  have hFG : AEMeasurable (fun ω => (F ω, G ω)) P := hF.prodMk hGm
  refine ext_of_generate_finite _ generateFrom_prod.symm isPiSystem_prod ?_ ?_
  · rintro _ ⟨A, hA, B, hB, rfl⟩
    rw [Measure.map_apply_of_aemeasurable hFG (hA.prod hB), Measure.compProd_apply_prod hA hB]
    have h1 : (fun ω => (F ω, G ω)) ⁻¹' (A ×ˢ B) = {ω | F ω ∈ A ∧ G ω ∈ B} := rfl
    rw [h1, hrect A B hA hB]
    have hmeasB : Measurable fun x => κ x B := κ.measurable_coe hB
    have hF' : Measurable (hF.mk F) := hF.measurable_mk
    have he : F =ᵐ[P] hF.mk F := hF.ae_eq_mk
    have hmap : P.map F = P.map (hF.mk F) := Measure.map_congr he
    have hκF : ∀ᵐ ω ∂P, κ (F ω) = K (F ω) := ae_of_ae_map hF hκK
    have hset : F ⁻¹' A =ᵐ[P] hF.mk F ⁻¹' A := by
      filter_upwards [he] with ω hω
      show (F ω ∈ A) = (hF.mk F ω ∈ A)
      rw [hω]
    rw [hmap, setLIntegral_map hA hmeasB hF', ← Measure.restrict_congr_set hset]
    refine lintegral_congr_ae (ae_restrict_of_ae ?_)
    filter_upwards [he, hκF] with ω hω hωκ
    rw [← hω, hωκ]
  · rw [Measure.map_apply_of_aemeasurable hFG MeasurableSet.univ, Measure.compProd_apply_univ,
      preimage_univ, Measure.map_apply_of_aemeasurable hF MeasurableSet.univ, preimage_univ]

/-- **Reading `Given` almost surely.** -/
theorem ae_of_given [Nonempty Y] {P : Measure Ω} [IsFiniteMeasure P] {F : Ω → X} {G : Ω → Y}
    {K : X → Measure Y} (hG : Given P F G K) {E : Set (X × Y)} (hE : MeasurableSet E)
    (h : ∀ᵐ x ∂P.map F, ∀ᵐ y ∂K x, (x, y) ∈ E) :
    ∀ᵐ ω ∂P, (F ω, G ω) ∈ E := by
  obtain ⟨κ, hκ, hκK, hlaw⟩ := map_pair_eq_compProd hG
  have hFG : AEMeasurable (fun ω => (F ω, G ω)) P := hG.1.prodMk hG.2.1
  have h' : ∀ᵐ p ∂(P.map F) ⊗ₘ κ, p ∈ E := by
    rw [Measure.ae_compProd_iff (p := fun q => q ∈ E) hE]
    filter_upwards [h, hκK] with x hx hxK
    rw [hxK]
    exact hx
  rw [← hlaw] at h'
  exact ae_of_ae_map hFG h'

/-- **Reading `Conditional` almost surely.** -/
theorem ae_of_conditional [Nonempty Y] {P : Measure Ω} [IsFiniteMeasure P] {F : Ω → X}
    {G : Ω → Y} {R : X → Measure Y → Prop} (hC : Conditional P F G R) {E : Set (X × Y)}
    (hE : MeasurableSet E) (h : ∀ x ν, R x ν → ∀ᵐ y ∂ν, (x, y) ∈ E) :
    ∀ᵐ ω ∂P, (F ω, G ω) ∈ E := by
  obtain ⟨K, hG, hR⟩ := hC
  exact ae_of_given hG hE (hR.mono fun x hx => h x (K x) hx)

end IGBlueprint.Lib.N1_1
