import IGBlueprint.Lib.N14_1FinTstDefs
import IGBlueprint.Lib.N40_4FinTlt

/-!
# Node 14.1, uniqueness: bounds of kernels and bounds of joint records

`rec_up`, `rec_low`: bounds for the conditional law of a tested record give bounds for the law of the pair of
records. `rec_of_given`: the joint law of a `Bichord` in both orders.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal

namespace IGBlueprint.Lib.N14_1FinTst
open IGBlueprint

variable {X Y X' Y' : Type} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace X'] [MeasurableSpace Y']
  {ρ : Measure X} [IsFiniteMeasure ρ] {K : Kernel X Y} [IsMarkovKernel K] {A : Set X} {D : Set Y}
  {L : X → X'} {R : Y → Y'} {B : Kernel X' Y'} [IsFiniteKernel B] {M : ℝ≥0∞}

/-- The law of the records on tests is an integral of conditional laws. -/
theorem rec_apply (hA : MeasurableSet A) (hD : MeasurableSet D) (hL : Measurable L) (hR : Measurable R)
    {S : Set (X' × Y')} (hS : MeasurableSet S) :
    (((ρ ⊗ₘ K).restrict (A ×ˢ D)).map (Prod.map L R)) S =
      ∫⁻ x in A, (((K x).restrict D).map R) (Prod.mk (L x) ⁻¹' S) ∂ρ := by
  have hm : Measurable (Prod.map L R) := hL.prodMap hR
  rw [Measure.map_apply hm hS, Measure.restrict_apply (hm hS),
    Measure.compProd_apply ((hm hS).inter (hA.prod hD)), ← lintegral_indicator hA]
  refine lintegral_congr fun x => ?_
  by_cases hx : x ∈ A
  · rw [indicator_of_mem hx, Measure.map_apply hR (measurable_prodMk_left hS),
      Measure.restrict_apply (hR (measurable_prodMk_left hS))]
    congr 1
    ext y
    simp only [mem_preimage, mem_inter_iff, mem_prod, Prod.map]
    tauto
  · rw [indicator_of_notMem hx]
    convert measure_empty (μ := K x)
    ext y
    simp only [mem_preimage, mem_inter_iff, mem_prod, mem_empty_iff_false, iff_false]
    tauto

theorem ref_apply (hL : Measurable L) {S : Set (X' × Y')} (hS : MeasurableSet S) :
    ((ρ.restrict A).map L ⊗ₘ B) S = ∫⁻ x in A, B (L x) (Prod.mk (L x) ⁻¹' S) ∂ρ := by
  rw [Measure.compProd_apply hS, lintegral_map (Kernel.measurable_kernel_prodMk_left hS) hL]

theorem rec_up (hA : MeasurableSet A) (hD : MeasurableSet D) (hL : Measurable L) (hR : Measurable R)
    (h : ∀ᵐ x ∂ρ, x ∈ A → ((K x).restrict D).map R ≤ M • B (L x)) :
    ((ρ ⊗ₘ K).restrict (A ×ˢ D)).map (Prod.map L R) ≤ M • ((ρ.restrict A).map L ⊗ₘ B) := by
  refine Measure.le_iff.2 fun S hS => ?_
  rw [rec_apply hA hD hL hR hS, Measure.smul_apply, ref_apply hL hS, smul_eq_mul]
  have hme : Measurable fun x => B (L x) (Prod.mk (L x) ⁻¹' S) :=
    (Kernel.measurable_kernel_prodMk_left (κ := B) hS).comp hL
  rw [← lintegral_const_mul _ hme]
  refine lintegral_mono_ae ?_
  filter_upwards [ae_restrict_of_ae h, ae_restrict_mem hA] with x h1 h2
  exact (h1 h2 _).trans (by rw [Measure.smul_apply, smul_eq_mul])

theorem rec_low {E : Set X} (hA : MeasurableSet A) (hE : MeasurableSet E) (hD : MeasurableSet D) (hL : Measurable L)
    (hR : Measurable R) (hM0 : M ≠ 0) (hM : M ≠ ∞)
    (h : ∀ᵐ x ∂ρ, x ∈ E → x ∈ A ∧ B (L x) ≤ M • ((K x).restrict D).map R) :
    M⁻¹ • ((ρ.restrict E).map L ⊗ₘ B) ≤ ((ρ ⊗ₘ K).restrict (A ×ˢ D)).map (Prod.map L R) := by
  refine Measure.le_iff.2 fun S hS => ?_
  rw [Measure.smul_apply, ref_apply hL hS, rec_apply hA hD hL hR hS, smul_eq_mul]
  have hme : Measurable fun x => B (L x) (Prod.mk (L x) ⁻¹' S) :=
    (Kernel.measurable_kernel_prodMk_left (κ := B) hS).comp hL
  rw [← lintegral_const_mul _ hme]
  calc ∫⁻ x in E, M⁻¹ * B (L x) (Prod.mk (L x) ⁻¹' S) ∂ρ
      ≤ ∫⁻ x in E, A.indicator (fun x => (((K x).restrict D).map R) (Prod.mk (L x) ⁻¹' S)) x ∂ρ := by
        refine lintegral_mono_ae ?_
        filter_upwards [ae_restrict_of_ae h, ae_restrict_mem hE] with x h1 h2
        rw [indicator_of_mem (h1 h2).1]
        calc M⁻¹ * B (L x) (Prod.mk (L x) ⁻¹' S)
            ≤ M⁻¹ * (M * (((K x).restrict D).map R) (Prod.mk (L x) ⁻¹' S)) :=
              mul_le_mul_right (((h1 h2).2 _).trans (by rw [Measure.smul_apply, smul_eq_mul])) _
          _ = _ := by rw [← mul_assoc, ENNReal.inv_mul_cancel hM0 hM, one_mul]
    _ ≤ ∫⁻ x, A.indicator (fun x => (((K x).restrict D).map R) (Prod.mk (L x) ⁻¹' S)) x ∂ρ :=
        lintegral_mono' Measure.restrict_le_self le_rfl
    _ = _ := lintegral_indicator hA _

/-- The joint law of a pair from a conditional law. -/
theorem joint_of_given {P : Measure (X × Y)} [IsFiniteMeasure P] [Nonempty Y] {κ : X → Measure Y}
    (h : Given P Prod.fst Prod.snd κ) :
    ∃ K : Kernel X Y, IsMarkovKernel K ∧ (∀ᵐ x ∂P.map Prod.fst, κ x = K x) ∧ P = P.map Prod.fst ⊗ₘ K := by
  obtain ⟨K, hK, h1, h2⟩ := N40_4Fin.exists_cl h
  exact ⟨K, hK, h1, by rw [← h2]; exact Measure.map_id.symm⟩

theorem given_swap {P : Measure (X × Y)} {κ : Y → Measure X} (h : Given P Prod.snd Prod.fst κ) :
    Given (P.map Prod.swap) Prod.fst Prod.snd κ := by
  obtain ⟨-, -, h3, h4, h5⟩ := h
  have e : (P.map Prod.swap).map Prod.fst = P.map Prod.snd := Measure.map_map measurable_fst measurable_swap
  refine ⟨measurable_fst.aemeasurable, measurable_snd.aemeasurable, by rwa [e], by rwa [e], fun A B hA hB => ?_⟩
  have h6 := h5 A B hA hB
  refine (Measure.map_apply measurable_swap ((measurable_fst hA).inter (measurable_snd hB))).trans (Eq.trans h6 ?_)
  have h7 : AEMeasurable (fun y => κ y B) ((P.map Prod.snd).restrict A) :=
    (((Measure.measurable_coe hB).comp_aemeasurable h3)).mono_measure Measure.restrict_le_self
  have e1 : ∫⁻ z in Prod.snd ⁻¹' A, κ z.2 B ∂P = ∫⁻ y in A, κ y B ∂P.map Prod.snd := by
    rw [Measure.restrict_map measurable_snd hA] at h7 ⊢
    rw [lintegral_map' h7 measurable_snd.aemeasurable]
  have e2 : ∫⁻ z in Prod.fst ⁻¹' A, κ z.1 B ∂P.map Prod.swap = ∫⁻ y in A, κ y B ∂(P.map Prod.swap).map Prod.fst := by
    rw [← e] at h7
    rw [Measure.restrict_map measurable_fst hA] at h7 ⊢
    rw [lintegral_map' h7 measurable_fst.aemeasurable]
  rw [e1, e2, e]

end IGBlueprint.Lib.N14_1FinTst
