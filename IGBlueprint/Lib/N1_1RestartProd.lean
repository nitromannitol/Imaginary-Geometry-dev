import IGBlueprint.Lib.N1_1Cond

/-!
# Node 1.1, step 4(c): the restart identity as a product formula

If a disintegration of `G` given `F` satisfies a predicate `R` under which every admissible kernel
law gives the same mass `p` to the section of a measurable set `S ⊆ X × Y`, then
`P(F ∈ B ∧ (F, G) ∈ S) = P(F ∈ B) · p` for every measurable `B` (**`measure_inter_of_conditional`**).
With `F` the cut of a first-passage stop of the s-clock, `G` the tail and `S` the pairs whose
log-gap increment lies in `A`, this is the hypothesis `hR` of `levy_of_restart`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal

namespace IGBlueprint.Lib.N1_1

open IGBlueprint

variable {Ω X Y : Type} [MeasurableSpace Ω] [MeasurableSpace X] [MeasurableSpace Y]

open scoped Classical in
/-- **The product formula from a disintegration with constant section mass.** -/
theorem measure_inter_of_given [Nonempty Y] {P : Measure Ω} [IsFiniteMeasure P] {F : Ω → X}
    {G : Ω → Y} {K : X → Measure Y} (hG : Given P F G K) {S : Set (X × Y)} (hS : MeasurableSet S)
    {p : ℝ≥0∞} (hp : ∀ᵐ x ∂P.map F, K x (Prod.mk x ⁻¹' S) = p) {B : Set X}
    (hB : MeasurableSet B) :
    P {ω | F ω ∈ B ∧ (F ω, G ω) ∈ S} = P (F ⁻¹' B) * p := by
  obtain ⟨κ, hκ, hκK, hlaw⟩ := map_pair_eq_compProd hG
  have hFG : AEMeasurable (fun ω => (F ω, G ω)) P := hG.1.prodMk hG.2.1
  have hBS : MeasurableSet (B ×ˢ univ ∩ S) := (hB.prod MeasurableSet.univ).inter hS
  have e1 : {ω | F ω ∈ B ∧ (F ω, G ω) ∈ S} = (fun ω => (F ω, G ω)) ⁻¹' (B ×ˢ univ ∩ S) := by
    ext ω
    simp only [mem_setOf_eq, mem_preimage, mem_inter_iff, mem_prod, mem_univ, and_true]
  rw [e1, ← Measure.map_apply_of_aemeasurable hFG hBS, hlaw,
    Measure.compProd_apply hBS]
  have e2 : ∀ x, Prod.mk x ⁻¹' (B ×ˢ univ ∩ S) = if x ∈ B then Prod.mk x ⁻¹' S else ∅ := fun x => by
    ext y
    by_cases hx : x ∈ B <;> simp [hx]
  have h3 : (fun x => κ x (Prod.mk x ⁻¹' (B ×ˢ univ ∩ S))) =ᵐ[P.map F] B.indicator fun _ => p := by
    filter_upwards [hκK, hp] with x hxK hxp
    rw [e2 x]
    by_cases hx : x ∈ B
    · rw [if_pos hx, indicator_of_mem hx, hxK, hxp]
    · rw [if_neg hx, indicator_of_notMem hx, measure_empty]
  rw [lintegral_congr_ae h3, lintegral_indicator hB, setLIntegral_const,
    Measure.map_apply_of_aemeasurable hG.1 hB, mul_comm]

/-- **The product formula from `Conditional`.** -/
theorem measure_inter_of_conditional [Nonempty Y] {P : Measure Ω} [IsFiniteMeasure P] {F : Ω → X}
    {G : Ω → Y} {R : X → Measure Y → Prop} (hC : Conditional P F G R) {S : Set (X × Y)}
    (hS : MeasurableSet S) {p : ℝ≥0∞} (hp : ∀ x ν, R x ν → ν (Prod.mk x ⁻¹' S) = p) {B : Set X}
    (hB : MeasurableSet B) :
    P {ω | F ω ∈ B ∧ (F ω, G ω) ∈ S} = P (F ⁻¹' B) * p := by
  obtain ⟨K, hG, hR⟩ := hC
  exact measure_inter_of_given hG hS (hR.mono fun x hx => hp x (K x) hx) hB

/-- **The product formula on a live set.** Read with `P = μ.restrict L`, an event `D` of the whole
space that agrees a.s. on `L` with `(F, G) ∈ S`: `μ(L ∩ F⁻¹B ∩ D) = μ(L ∩ F⁻¹B) · p`. -/
theorem measure_live_inter_of_conditional [Nonempty Y] {μ : Measure Ω} [IsFiniteMeasure μ]
    {L : Set Ω} (hL : MeasurableSet L) {F : Ω → X} {G : Ω → Y} {R : X → Measure Y → Prop}
    (hC : Conditional (μ.restrict L) F G R) {S : Set (X × Y)} (hS : MeasurableSet S)
    {p : ℝ≥0∞} (hp : ∀ x ν, R x ν → ν (Prod.mk x ⁻¹' S) = p) {B : Set X} (hB : MeasurableSet B)
    {D : Set Ω} (hD : ∀ᵐ ω ∂μ.restrict L, ω ∈ D ↔ (F ω, G ω) ∈ S) (hFm : Measurable F) :
    μ (L ∩ F ⁻¹' B ∩ D) = μ (L ∩ F ⁻¹' B) * p := by
  have h := measure_inter_of_conditional hC hS hp hB
  have hFB : MeasurableSet (F ⁻¹' B) := hFm hB
  rw [Measure.restrict_apply hFB, inter_comm] at h
  rw [← h]
  have e : {ω | F ω ∈ B ∧ (F ω, G ω) ∈ S} =ᵐ[μ.restrict L] F ⁻¹' B ∩ D := by
    filter_upwards [hD] with ω hω
    show (F ω ∈ B ∧ (F ω, G ω) ∈ S) = (ω ∈ F ⁻¹' B ∧ ω ∈ D)
    rw [hω]
    rfl
  rw [measure_congr e, Measure.restrict_apply' hL, inter_comm (F ⁻¹' B ∩ D), ← inter_assoc,
    inter_comm L]

end IGBlueprint.Lib.N1_1
