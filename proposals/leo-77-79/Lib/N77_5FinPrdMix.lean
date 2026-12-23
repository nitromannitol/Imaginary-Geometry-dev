import IGBlueprint.Lib.N1_1Cond
import IGBlueprint.Lib.N10_7Launch107

/-!
# 77.5, the product clause: measure theory

`null_law`: a pair whose second coordinate has, given the first observation, the null events of one fixed measure has the null events of a
product. `two_ways`: a law with two such descriptions has the null events of the product of the two fixed measures. `ae_down`: an almost
sure property of an observation holds almost surely for its law, without any measurability of the property.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal

namespace IGBlueprint.Lib.N77_5FinPrd

open IGBlueprint

theorem equiv_of_null {X : Type} [MeasurableSpace X] {μ ν : Measure X} (h : ∀ N, MeasurableSet N → (μ N = 0 ↔ ν N = 0)) :
    Equivalent μ ν :=
  ⟨Measure.AbsolutelyContinuous.mk fun s hs e => (h s hs).2 e, Measure.AbsolutelyContinuous.mk fun s hs e => (h s hs).1 e⟩

theorem Equiv.symm {X : Type} [MeasurableSpace X] {μ ν : Measure X} (h : Equivalent μ ν) : Equivalent ν μ := ⟨h.2, h.1⟩

theorem Equiv.trans {X : Type} [MeasurableSpace X] {μ ν ρ : Measure X} (h : Equivalent μ ν) (h' : Equivalent ν ρ) :
    Equivalent μ ρ := ⟨h.1.trans h'.1, h'.2.trans h.2⟩

theorem Equiv.null {X : Type} [MeasurableSpace X] {μ ν : Measure X} (h : Equivalent μ ν) (N : Set X) : μ N = 0 ↔ ν N = 0 :=
  ⟨fun e => h.2 e, fun e => h.1 e⟩

/-- **The null events of a pair**, if the conditional law of `G` given `P` is equivalent to `β` on the event `S` for all values in `T`. -/
theorem null_law {Ω X Y V : Type} [MeasurableSpace Ω] [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace V] [Nonempty Y]
    {μ : Measure Ω} [IsFiniteMeasure μ] {P : Ω → X} {G : Ω → Y} {κ : X → Measure Y} (h : Given μ P G κ) (hP : Measurable P)
    (hG : Measurable G) {H : X → V} (hH : Measurable H) {T : Set X} (hT : MeasurableSet T) {S : Set Y} (hS : MeasurableSet S)
    {β : Measure Y} [SFinite β] (hβ : ∀ᵐ x ∂μ.map P, x ∈ T → Equivalent ((κ x).restrict S) β) :
    Equivalent ((μ.restrict {ω | P ω ∈ T ∧ G ω ∈ S}).map fun ω => (H (P ω), G ω))
      (((μ.restrict {ω | P ω ∈ T}).map fun ω => H (P ω)).prod β) := by
  obtain ⟨L, hL, hLK, hPG⟩ := N1_1.map_pair_eq_compProd h
  refine equiv_of_null fun N hN => ?_
  have hE : MeasurableSet {ω | P ω ∈ T ∧ G ω ∈ S} := (hP hT).inter (hG hS)
  have hm : Measurable fun q : X × Y => (H q.1, q.2) := (hH.comp measurable_fst).prodMk measurable_snd
  have hR : MeasurableSet {q : X × Y | (q.1 ∈ T ∧ q.2 ∈ S) ∧ (H q.1, q.2) ∈ N} :=
    ((measurable_fst hT).inter (measurable_snd hS)).inter (hm hN)
  have e1 : ((μ.restrict {ω | P ω ∈ T ∧ G ω ∈ S}).map fun ω => (H (P ω), G ω)) N =
      ((μ.map P) ⊗ₘ L) {q : X × Y | (q.1 ∈ T ∧ q.2 ∈ S) ∧ (H q.1, q.2) ∈ N} := by
    have hφ : Measurable fun ω => (H (P ω), G ω) := (hH.comp hP).prodMk hG
    rw [← hPG, Measure.map_apply (hP.prodMk hG) hR, Measure.map_apply hφ hN, Measure.restrict_apply (hφ hN)]
    congr 1
    ext ω
    simp only [mem_inter_iff, mem_preimage, mem_ofPred_eq]
    tauto
  have e2 : (((μ.restrict {ω | P ω ∈ T}).map fun ω => H (P ω)).prod β) N = 0 ↔
      ∀ᵐ x ∂μ.map P, x ∈ T → β (Prod.mk (H x) ⁻¹' N) = 0 := by
    have hs : MeasurableSet {v : V | β (Prod.mk v ⁻¹' N) = 0} := (measurable_measure_prodMk_left hN) (measurableSet_singleton 0)
    rw [Measure.measure_prod_null hN]
    have e3 : (μ.restrict {ω | P ω ∈ T}).map (fun ω => H (P ω)) = ((μ.map P).restrict T).map H := by
      rw [Measure.restrict_map hP hT, Measure.map_map hH hP]; rfl
    rw [e3]
    show (∀ᵐ v ∂((μ.map P).restrict T).map H, β (Prod.mk v ⁻¹' N) = 0) ↔ _
    rw [ae_map_iff hH.aemeasurable hs, ae_restrict_iff' hT]
  rw [e1, e2, Measure.compProd_apply hR, lintegral_eq_zero_iff (Kernel.measurable_kernel_prodMk_left hR)]
  refine eventually_congr ?_
  filter_upwards [hβ, hLK] with x h1 h2
  by_cases hx : x ∈ T
  · have h3 := Equiv.null (h1 hx) (Prod.mk (H x) ⁻¹' N)
    rw [Measure.restrict_apply (measurable_prodMk_left hN), ← h2] at h3
    simp only [Pi.zero_apply, hx, true_imp_iff]
    rw [← h3]
    have : Prod.mk x ⁻¹' {q : X × Y | (q.1 ∈ T ∧ q.2 ∈ S) ∧ (H q.1, q.2) ∈ N} = Prod.mk (H x) ⁻¹' N ∩ S := by
      ext y
      simp only [mem_preimage, mem_ofPred_eq, mem_inter_iff]
      tauto
    rw [this]
  · have : Prod.mk x ⁻¹' {q : X × Y | (q.1 ∈ T ∧ q.2 ∈ S) ∧ (H q.1, q.2) ∈ N} = ∅ := by
      ext y
      simp only [mem_preimage, mem_ofPred_eq, mem_empty_iff_false]
      tauto
    simp only [Pi.zero_apply, hx, false_imp_iff, this, measure_empty]

/-- **Two descriptions of one law.** -/
theorem two_ways {U V : Type} [MeasurableSpace U] [MeasurableSpace V] {Λ : Measure (U × V)} (h0 : Λ ≠ 0) {α ν₁ : Measure U}
    {ρ ν₂ : Measure V} [SFinite α] [SFinite ν₁] [SFinite ρ] [SFinite ν₂] (h1 : Equivalent Λ (ν₁.prod ρ))
    (h2 : Equivalent Λ (α.prod ν₂)) : Equivalent Λ (α.prod ρ) := by
  have h3 : Equivalent (ν₁.prod ρ) (α.prod ν₂) := Equiv.trans (Equiv.symm h1) h2
  have hu : Λ univ ≠ 0 := fun e => h0 (Measure.measure_univ_eq_zero.1 e)
  have hρ : ρ univ ≠ 0 := fun e => hu ((Equiv.null h1 _).2 (by rw [← univ_prod_univ, Measure.prod_prod, e, mul_zero]))
  have hν : ν₂ univ ≠ 0 := fun e => hu ((Equiv.null h2 _).2 (by rw [← univ_prod_univ, Measure.prod_prod, e, mul_zero]))
  have h4 : Equivalent ν₁ α := equiv_of_null fun N _ => by
    have := Equiv.null h3 (N ×ˢ (univ : Set V))
    rw [Measure.prod_prod, Measure.prod_prod, mul_eq_zero, mul_eq_zero, or_iff_left hρ, or_iff_left hν] at this
    exact this
  exact Equiv.trans h1 ⟨h4.1.prod Measure.AbsolutelyContinuous.rfl, h4.2.prod Measure.AbsolutelyContinuous.rfl⟩

/-- **An almost sure property of an observation**, measurable or not, holds almost surely for its law. -/
theorem ae_down {Ω X : Type} [MeasurableSpace Ω] [StandardBorelSpace Ω] [Nonempty Ω] [MeasurableSpace X] [MeasurableEq X]
    {μ : Measure Ω} [IsFiniteMeasure μ] {P : Ω → X} (hP : Measurable P) {p : X → Prop} (h : ∀ᵐ ω ∂μ, p (P ω)) :
    ∀ᵐ x ∂μ.map P, p x := by
  set N := toMeasurable μ {ω | ¬ p (P ω)} with hN
  have hNm : MeasurableSet N := measurableSet_toMeasurable _ _
  have hN0 : μ N = 0 := by rw [hN, measure_toMeasurable]; exact ae_iff.1 h
  have hS : MeasurableSet {q : X × Ω | P q.2 = q.1 ∧ q.2 ∉ N} :=
    (measurableSet_eq_fun (hP.comp measurable_snd) measurable_fst).inter (measurable_snd hNm).compl
  have hae : ∀ᵐ q ∂(μ.map P) ⊗ₘ condDistrib id P μ, q ∈ {q : X × Ω | P q.2 = q.1 ∧ q.2 ∉ N} := by
    rw [compProd_map_condDistrib hP.aemeasurable aemeasurable_id]
    refine (ae_map_iff (hP.prodMk measurable_id).aemeasurable hS).2 ?_
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 hN0] with ω hω
    exact ⟨rfl, hω⟩
  filter_upwards [Measure.ae_ae_of_ae_compProd hae] with x hx
  obtain ⟨ω, h1, h2⟩ := hx.exists
  by_contra hc
  exact h2 (subset_toMeasurable _ _ (show ¬ p (P ω) by rw [h1]; exact hc))

/-- The same for an observation which is measurable up to a null set. -/
theorem ae_down' {Ω X : Type} [MeasurableSpace Ω] [StandardBorelSpace Ω] [Nonempty Ω] [MeasurableSpace X] [MeasurableEq X]
    {μ : Measure Ω} [IsFiniteMeasure μ] {P : Ω → X} (hP : AEMeasurable P μ) {p : X → Prop} (h : ∀ᵐ ω ∂μ, p (P ω)) :
    ∀ᵐ x ∂μ.map P, p x := by
  rw [Measure.map_congr hP.ae_eq_mk]
  refine ae_down hP.measurable_mk ?_
  filter_upwards [h, hP.ae_eq_mk] with ω h1 h2
  rwa [← h2]

/-- **An almost sure property of the point and its data** holds under almost every conditional law, measurable or not. -/
theorem ae_fibre {Ω X : Type} [MeasurableSpace Ω] [StandardBorelSpace Ω] [Nonempty Ω] [MeasurableSpace X] [MeasurableEq X]
    {μ : Measure Ω} [IsFiniteMeasure μ] {W : Ω → X} (hW : AEMeasurable W μ) {K : Kernel X Ω} [IsMarkovKernel K]
    (hK : (μ.map W) ⊗ₘ K = μ.map fun ω => (W ω, ω)) {Q : X → Ω → Prop} (h : ∀ᵐ ω ∂μ, Q (W ω) ω) :
    ∀ᵐ w ∂μ.map W, ∀ᵐ ω ∂K w, Q w ω := by
  have h' : ∀ᵐ ω ∂μ, hW.mk W ω = W ω ∧ Q (W ω) ω := (hW.ae_eq_mk.symm).and h
  set N := toMeasurable μ {ω | ¬(hW.mk W ω = W ω ∧ Q (W ω) ω)} with hN
  have hNm : MeasurableSet N := measurableSet_toMeasurable _ _
  have hN0 : μ N = 0 := by rw [hN, measure_toMeasurable]; exact ae_iff.1 h'
  have hS : MeasurableSet {z : X × Ω | hW.mk W z.2 = z.1 ∧ z.2 ∉ N} :=
    (measurableSet_eq_fun (hW.measurable_mk.comp measurable_snd) measurable_fst).inter (measurable_snd hNm).compl
  have hae : ∀ᵐ z ∂(μ.map W) ⊗ₘ K, z ∈ {z : X × Ω | hW.mk W z.2 = z.1 ∧ z.2 ∉ N} := by
    rw [hK]
    refine (ae_map_iff (hW.prodMk aemeasurable_id) hS).2 ?_
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 hN0, h'] with ω a1 a2
    exact ⟨a2.1, a1⟩
  filter_upwards [Measure.ae_ae_of_ae_compProd hae] with w hw
  filter_upwards [hw] with ω hω
  have h1 : hW.mk W ω = W ω ∧ Q (W ω) ω := by
    by_contra hc
    exact hω.2 (subset_toMeasurable _ _ hc)
  have h2 : W ω = w := h1.1.symm.trans hω.1
  exact h2 ▸ h1.2

end IGBlueprint.Lib.N77_5FinPrd
