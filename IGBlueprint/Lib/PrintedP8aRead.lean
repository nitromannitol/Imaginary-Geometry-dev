import Mathlib

/-!
# Reading a variable off another one through a uniqueness property

If almost surely the pair `(Z, C)` lies in a measurable set `S`, and for almost every value of `Z` at most one value
`c` has `(Z, c) ∈ S`, then `C` is almost surely a measurable function of `Z`.  The set of those values of `Z` with
the uniqueness property need not be measurable.
-/

namespace IGBlueprint.PrintedIV

open MeasureTheory ProbabilityTheory

variable {Ω α β : Type*} {mΩ : MeasurableSpace Ω} [MeasurableSpace α] [MeasurableSpace β] [StandardBorelSpace β]

theorem ae_eq_comp_of_unique_section (P : Measure Ω) [IsProbabilityMeasure P] (Z : Ω → α) (C : Ω → β)
    (hZ : AEMeasurable Z P) (hC : AEMeasurable C P) (S : Set (α × β)) (hS : MeasurableSet S)
    (hmem : ∀ᵐ ω ∂P, (Z ω, C ω) ∈ S)
    (huniq : ∀ᵐ ω ∂P, ∀ c c', (Z ω, c) ∈ S → (Z ω, c') ∈ S → c = c') :
    ∃ Φ : α → β, Measurable Φ ∧ ∀ᵐ ω ∂P, C ω = Φ (Z ω) := by
  have hΩ : Nonempty Ω := nonempty_of_isProbabilityMeasure P
  have hβ : Nonempty β := hΩ.map C
  set κ := condDistrib C Z P with hκ
  have hlaw : P.map Z ⊗ₘ κ = P.map (fun ω => (Z ω, C ω)) := compProd_map_condDistrib hZ hC
  have hpair : AEMeasurable (fun ω => (Z ω, C ω)) P := hZ.prodMk hC
  -- the kernel charges only the section of `S`
  have hsec : ∀ᵐ z ∂P.map Z, κ z (Prod.mk z ⁻¹' Sᶜ) = 0 := by
    have h0 : (P.map Z ⊗ₘ κ) Sᶜ = 0 := by
      rw [hlaw, Measure.map_apply_of_aemeasurable hpair hS.compl]
      exact ae_iff.1 hmem
    rw [Measure.compProd_apply hS.compl,
      lintegral_eq_zero_iff (Kernel.measurable_kernel_prodMk_left hS.compl)] at h0
    exact h0
  -- a measurable code of the values of `β`
  obtain ⟨e, he⟩ := exists_measurableEmbedding_real β
  obtain ⟨d, hd, hde⟩ := he.exists_measurable_extend (measurable_id (α := β)) fun _ => hβ
  set Φ : α → β := fun z => d (∫ c, e c ∂κ z) with hΦ
  have hΦm : Measurable Φ :=
    hd.comp ((he.measurable.stronglyMeasurable.integral_kernel (κ := κ)).measurable)
  -- the values of `Z` at which the kernel is not the point mass at `Φ`
  set N : Set α := {z | κ z {Φ z}ᶜ ≠ 0} with hN
  have hNm : MeasurableSet N := by
    have hT : MeasurableSet {p : α × β | p.2 ≠ Φ p.1} :=
      (measurableSet_eq_fun measurable_snd (hΦm.comp measurable_fst)).compl
    have hf : Measurable fun z => κ z (Prod.mk z ⁻¹' {p : α × β | p.2 ≠ Φ p.1}) :=
      Kernel.measurable_kernel_prodMk_left hT
    exact (hf (measurableSet_singleton 0)).compl
  have hN0 : P.map Z N = 0 := by
    rw [Measure.map_apply_of_aemeasurable hZ hNm]
    refine measure_eq_zero_iff_ae_notMem.2 ?_
    filter_upwards [ae_of_ae_map hZ hsec, huniq] with ω h1 h2
    have hne : ({c | (Z ω, c) ∈ S}).Nonempty := by
      refine nonempty_of_measure_ne_zero (μ := κ (Z ω)) fun h0 => ?_
      have : κ (Z ω) Set.univ = 0 := by
        refine measure_mono_null (t := {c | (Z ω, c) ∈ S} ∪ Prod.mk (Z ω) ⁻¹' Sᶜ) (fun c _ => ?_)
          (measure_union_null h0 h1)
        by_cases h : (Z ω, c) ∈ S
        · exact Or.inl h
        · exact Or.inr h
      simp at this
    obtain ⟨c₀, hc₀⟩ := hne
    have hae : ∀ᵐ c ∂κ (Z ω), c = c₀ := by
      filter_upwards [measure_eq_zero_iff_ae_notMem.1 h1] with c hc
      exact h2 c c₀ (not_not.1 hc) hc₀
    have hint : ∫ c, e c ∂κ (Z ω) = e c₀ := by
      rw [integral_congr_ae (g := fun _ => e c₀) (hae.mono fun c hc => by rw [hc])]
      simp
    have hΦ0 : Φ (Z ω) = c₀ := by
      simp only [hΦ, hint]
      exact congrFun hde c₀
    show ¬ κ (Z ω) {Φ (Z ω)}ᶜ ≠ 0
    rw [hΦ0]
    exact not_not_intro (ae_iff.1 hae)
  refine ⟨Φ, hΦm, ?_⟩
  have hgood : ∀ᵐ p ∂P.map (fun ω => (Z ω, C ω)), p.2 = Φ p.1 := by
    rw [← hlaw]
    refine (Measure.ae_compProd_iff (measurableSet_eq_fun measurable_snd (hΦm.comp measurable_fst))).2 ?_
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 hN0] with z hz
    exact ae_iff.2 (not_not.1 hz)
  exact ae_of_ae_map hpair hgood

end IGBlueprint.PrintedIV
