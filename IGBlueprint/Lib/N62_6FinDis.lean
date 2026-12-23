import IGBlueprint.Lib.N1_1Cond

/-!
# Node 62.6: a second field with a prescribed part

`ν` is the law of a field `g`, and `res g` is the part of it which is to be equal to a given variable `Z` on an event `Γ`. If the law of `Z`, given a
record `ρ`, is absolutely continuous for the law of `res g`, then `g` can be sampled on an extension of the space (`exists_ext`): the law of the pair
`(ρ, g)` is absolutely continuous for the product law, and what holds for every record, for almost every `g`, holds for almost every sample.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal

namespace IGBlueprint.Lib.N62_6Fin

open IGBlueprint IGBlueprint.Lib

variable {Ω R Y T : Type} [MeasurableSpace Ω] [MeasurableSpace R] [MeasurableSpace Y] [MeasurableSpace T]

theorem null_compProd {α : Measure Y} [SFinite α] {κ : Kernel Y T} [IsSFiniteKernel κ] {S : Set (Y × T)} (hS : MeasurableSet S) :
    (α ⊗ₘ κ) S = 0 ↔ ∀ᵐ y ∂α, κ y (Prod.mk y ⁻¹' S) = 0 := by
  rw [Measure.compProd_apply hS, lintegral_eq_zero_iff (Kernel.measurable_kernel_prodMk_left hS)]; rfl

/-- The integral of the conditional law of `g` given its part `res g`. -/
theorem part_null [StandardBorelSpace T] [Nonempty T] {ν : Measure T} [IsProbabilityMeasure ν] {res : T → Y} (hres : Measurable res) {α : Measure Y}
    (hα : α ≪ ν.map res) {M : Set T} (hM : MeasurableSet M) (h0 : ν M = 0) : ∀ᵐ y ∂α, condDistrib id res ν y M = 0 := by
  have h1 : (ν.map res ⊗ₘ condDistrib id res ν) (univ ×ˢ M) = 0 := by
    rw [compProd_map_condDistrib hres.aemeasurable aemeasurable_id, Measure.map_apply (hres.prodMk measurable_id) (MeasurableSet.univ.prod hM)]
    exact measure_mono_null (fun g hg => hg.2) h0
  rw [null_compProd (MeasurableSet.univ.prod hM)] at h1
  exact hα.ae_le (h1.mono fun y hy => measure_mono_null (show M ⊆ Prod.mk y ⁻¹' (univ ×ˢ M) from fun g hg => ⟨mem_univ _, hg⟩) hy)

theorem part_eq [StandardBorelSpace T] [Nonempty T] [MeasurableEq Y] {ν : Measure T} [IsProbabilityMeasure ν] {res : T → Y} (hres : Measurable res)
    {α : Measure Y} (hα : α ≪ ν.map res) : ∀ᵐ y ∂α, ∀ᵐ g ∂condDistrib id res ν y, res g = y := by
  have hs : MeasurableSet {p : Y × T | res p.2 = p.1} := measurableSet_eq_fun (hres.comp measurable_snd) measurable_fst
  have h1 : ∀ᵐ p ∂ν.map res ⊗ₘ condDistrib id res ν, res p.2 = p.1 := by
    rw [compProd_map_condDistrib hres.aemeasurable aemeasurable_id, ae_map_iff (hres.prodMk measurable_id).aemeasurable hs]
    exact Eventually.of_forall fun g => rfl
  exact hα.ae_le (Measure.ae_ae_of_ae_compProd h1)

/-- **A second field with a prescribed part.** -/
theorem exists_ext [StandardBorelSpace Ω] [StandardBorelSpace Y] [StandardBorelSpace T] [Nonempty T] [Nonempty Y] [Nonempty Ω] [MeasurableEq R]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ν : Measure T} [IsProbabilityMeasure ν] {res : T → Y} (hres : Measurable res) {ρ : Ω → R}
    (hρ : Measurable ρ) {Z : Ω → Y} (hZ : Measurable Z) {Γ : Set Ω} (hΓ : MeasurableSet Γ) {κ : R → Measure Y} (hG : Given (μ.restrict Γ) ρ Z κ)
    (hκ : ∀ᵐ r ∂(μ.restrict Γ).map ρ, κ r ≪ ν.map res) :
    ∃ K : Kernel Ω T, IsMarkovKernel K ∧ (∀ h ∉ Γ, K h = ν) ∧ (∀ᵐ h ∂μ, h ∈ Γ → ∀ᵐ g ∂K h, res g = Z h) ∧
      (∀ N : Set (R × T), MeasurableSet N → (∀ᵐ r ∂(μ.restrict Γ).map ρ, ν (Prod.mk r ⁻¹' N) = 0) →
        ∀ᵐ h ∂μ, h ∈ Γ → K h (Prod.mk (ρ h) ⁻¹' N) = 0) ∧
      ∀ W E : Set (Ω × T), NullMeasurableSet E (μ ⊗ₘ K) → (∀ᵐ p ∂μ ⊗ₘ K, p ∈ W) →
        (∀ᵐ r ∂(μ.restrict Γ).map ρ, ∀ᵐ g ∂ν, ∀ h ∈ Γ, ρ h = r → (h, g) ∈ W → (h, g) ∈ E) → ∀ᵐ p ∂μ ⊗ₘ K, p.1 ∈ Γ → p ∈ E := by
  classical
  set μΓ := μ.restrict Γ with hμΓ
  set κν := condDistrib id res ν with hκν
  set K : Kernel Ω T := Kernel.piecewise hΓ (κν.comap Z hZ) (Kernel.const _ ν) with hK
  have eK : ∀ h ∈ Γ, K h = κν (Z h) := fun h hh => by
    rw [hK, Kernel.piecewise_apply, ite_eq_left hh]; rfl
  have eK' : ∀ h ∉ Γ, K h = ν := fun h hh => by
    rw [hK, Kernel.piecewise_apply, ite_eq_right hh]; rfl
  obtain ⟨κ', hκ', hκK, hj⟩ := N1_1.map_pair_eq_compProd hG
  -- the disintegration over the record
  set q := condDistrib id ρ μΓ with hq
  have hdis : μΓ.map ρ ⊗ₘ q = μΓ.map fun h => (ρ h, h) := compProd_map_condDistrib hρ.aemeasurable aemeasurable_id
  have hZq : ∀ᵐ r ∂μΓ.map ρ, (q r).map Z ≪ ν.map res := by
    have h1 : condDistrib Z ρ μΓ =ᵐ[μΓ.map ρ] κ' := condDistrib_ae_eq_of_measure_eq_compProd hρ.aemeasurable hZ.aemeasurable hj
    have h2 : condDistrib (Z ∘ id) ρ μΓ =ᵐ[μΓ.map ρ] q.map Z := condDistrib_comp hρ.aemeasurable aemeasurable_id hZ
    filter_upwards [h1, h2, hκK, hκ] with r h1 h2 h3 h4
    rw [← Kernel.map_apply _ hZ, ← h2, Function.comp_id, h1, h3]; exact h4
  have hρq : ∀ᵐ r ∂μΓ.map ρ, ∀ᵐ h ∂q r, ρ h = r := by
    refine Measure.ae_ae_of_ae_compProd (p := fun x : R × Ω => ρ x.2 = x.1) ?_
    rw [hdis, ae_map_iff (f := fun h => (ρ h, h)) (hρ.prodMk measurable_id).aemeasurable (p := fun x : R × Ω => ρ x.2 = x.1)
      (measurableSet_eq_fun (hρ.comp measurable_snd) measurable_fst)]
    exact Eventually.of_forall fun h => rfl
  -- a null set for the field is null for the sample, in every fibre
  have key : ∀ᵐ r ∂μΓ.map ρ, ∀ M : Set T, ν M = 0 → ∀ᵐ h ∂q r, κν (Z h) M = 0 := by
    filter_upwards [hZq] with r hr M hM
    have h1 := part_null hres hr (measurableSet_toMeasurable ν M) (by rw [measure_toMeasurable]; exact hM)
    exact (ae_of_ae_map hZ.aemeasurable h1).mono fun h hh => measure_mono_null (subset_toMeasurable ν M) hh
  have back : ∀ {p : Ω → Prop}, MeasurableSet {h | p h} → (∀ᵐ r ∂μΓ.map ρ, ∀ᵐ h ∂q r, p h) → ∀ᵐ h ∂μ, h ∈ Γ → p h := by
    intro p hp h
    have h1 : ∀ᵐ x ∂μΓ.map ρ ⊗ₘ q, p x.2 := Measure.ae_compProd_of_ae_ae (measurable_snd hp) h
    rw [hdis] at h1
    exact (ae_restrict_iff' hΓ).1 (ae_of_ae_map (hρ.prodMk measurable_id).aemeasurable h1)
  refine ⟨K, inferInstance, eK', ?_, fun N hN h0 => ?_, fun W E hE hW h => ?_⟩
  · have h1 : ∀ᵐ y ∂μΓ.map Z, ∀ᵐ g ∂κν y, res g = y := by
      refine part_eq hres (Measure.AbsolutelyContinuous.mk fun M hM h0 => ?_)
      have h2 : (μΓ.map ρ ⊗ₘ κ') (univ ×ˢ M) = 0 := by
        rw [null_compProd (MeasurableSet.univ.prod hM)]
        filter_upwards [hκK, hκ] with r h3 h4
        rw [h3]; exact measure_mono_null (fun y hy => hy.2) (h4 h0)
      rw [← hj, Measure.map_apply (hρ.prodMk hZ) (MeasurableSet.univ.prod hM)] at h2
      rw [Measure.map_apply hZ hM]; exact measure_mono_null (show Z ⁻¹' M ⊆ (fun h => (ρ h, Z h)) ⁻¹' (univ ×ˢ M) from fun h hh => ⟨mem_univ _, hh⟩) h2
    filter_upwards [(ae_restrict_iff' hΓ).1 (ae_of_ae_map hZ.aemeasurable h1)] with h hh hΓ'
    rw [eK h hΓ']; exact hh hΓ'
  · have hm : MeasurableSet {h | κν (Z h) (Prod.mk (ρ h) ⁻¹' N) = 0} := by
      have h1 : Measurable fun x : Ω => κν.comap Z hZ x (Prod.mk x ⁻¹' {p : Ω × T | (ρ p.1, p.2) ∈ N}) :=
        Kernel.measurable_kernel_prodMk_left (((hρ.comp measurable_fst).prodMk measurable_snd) hN)
      exact h1 (measurableSet_singleton 0)
    filter_upwards [back hm (by
      filter_upwards [key, hρq, h0] with r h1 h2 h3
      filter_upwards [h1 _ h3, h2] with h h4 h5
      rw [h5]; exact h4)] with h h1 hh
    rw [eK h hh]; exact h1 hh
  · -- a measurable part of the bad event
    obtain ⟨B, hB1, hB, hB2⟩ := (hE.compl.inter (NullMeasurableSet.of_compl (NullMeasurableSet.of_null hW : NullMeasurableSet Wᶜ (μ ⊗ₘ K)))).exists_measurable_subset_ae_eq
    have hBn : ∀ᵐ x ∂μ, x ∈ Γ → K x (Prod.mk x ⁻¹' B) = 0 := by
      have hm : MeasurableSet {h | κν (Z h) (Prod.mk h ⁻¹' B) = 0} :=
        Kernel.measurable_kernel_prodMk_left (κ := κν.comap Z hZ) hB (measurableSet_singleton 0)
      filter_upwards [back (p := fun h => h ∈ Γ → κν (Z h) (Prod.mk h ⁻¹' B) = 0) (by
        have e : {h | h ∈ Γ → κν (Z h) (Prod.mk h ⁻¹' B) = 0} = Γᶜ ∪ {h | κν (Z h) (Prod.mk h ⁻¹' B) = 0} := by ext h; simp [imp_iff_not_or]
        rw [e]; exact hΓ.compl.union hm) (by
        filter_upwards [key, hρq, h] with r h1 h2 h3
        filter_upwards [h1 _ (ae_iff.1 h3), h2] with x h4 h5 hx
        refine measure_mono_null (fun g hg => ?_) h4
        exact fun h6 => (hB1 hg).1 (h6 x hx h5 (hB1 hg).2))] with x h1 hx
      rw [eK x hx]; exact h1 hx hx
    have h1 : ∀ᵐ p ∂μ ⊗ₘ K, p.1 ∈ Γ → p ∉ B := by
      refine Measure.ae_compProd_of_ae_ae ?_ ?_
      · have e : {p : Ω × T | p.1 ∈ Γ → p ∉ B} = (Prod.fst ⁻¹' Γᶜ) ∪ Bᶜ := by ext p; simp [imp_iff_not_or]
        rw [e]; exact (measurable_fst hΓ.compl).union hB.compl
      · filter_upwards [hBn] with x hx
        by_cases hh : x ∈ Γ
        · filter_upwards [measure_eq_zero_iff_ae_notMem.1 (hx hh)] with g hg _ using hg
        · exact Eventually.of_forall fun g h => absurd h hh
    filter_upwards [h1, hB2.mem_iff, hW] with p h1 h2 h3 h4
    by_contra h5
    exact h1 h4 (h2.2 ⟨h5, h3⟩)

end IGBlueprint.Lib.N62_6Fin
