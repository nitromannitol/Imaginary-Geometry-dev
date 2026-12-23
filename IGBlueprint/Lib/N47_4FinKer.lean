import IGBlueprint.Lib.N47_4FinCrt

/-!
# Node 47.4: characters of a conditional law

`char_abs`: the characters of a conditional law from its integrals. `ker_zero`: a function whose integrals over the events of `F` vanish has integral zero
under almost every conditional law. `int_all`: integrals over the events of `Y` vanish if they vanish on a countable family.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal

namespace IGBlueprint.Lib.N47_4Fin

open IGBlueprint IGBlueprint.Lib

attribute [-instance] curveTopology
attribute [local instance] sideFin borel_pair

/-- **The characters of a conditional law.** -/
theorem char_abs {μ : Measure HField} [IsFiniteMeasure μ] {Y : HField → BankPair} (hY : AEMeasurable Y μ) {κ : BankPair → Measure HField}
    (hκ : Given μ Y id κ) {f : HField → ℂ} (hf : Measurable f) (hf1 : ∀ g, ‖f g‖ ≤ 1) {ψ : BankPair → ℂ} {D : Set BankPair} (hD : MeasurableSet D)
    (hm : AEStronglyMeasurable (fun g => D.indicator ψ (Y g)) μ) (hb : ∀ᵐ g ∂μ, ‖D.indicator ψ (Y g)‖ ≤ 1)
    (hint : ∀ C, MeasurableSet C → ∫ g in Y ⁻¹' (C ∩ D), f g ∂μ = ∫ g in Y ⁻¹' (C ∩ D), ψ (Y g) ∂μ) :
    ∀ᵐ z ∂μ.map Y, z ∈ D → ∫ g, f g ∂κ z = ψ z := by
  classical
  have i1 : StandardBorelSpace HField := LQGMetric.standardBorelSpace_distOn hWin
  have hN : Nonempty HField := ⟨0⟩
  obtain ⟨c, hcm, hce⟩ := char_version hκ.2.2.1 hκ.2.2.2.1 hf
  obtain ⟨p, hp, hp1, -⟩ := AeFactor.ae_factor (P := μ) (π := hY.mk Y) hY.measurable_mk (φ := hm.mk _) hm.stronglyMeasurable_mk.measurable
    (ψ := D.indicator ψ) (by
      filter_upwards [hm.ae_eq_mk, hY.ae_eq_mk] with g a1 a2
      rw [← a1, ← a2])
  rw [← Measure.map_congr hY.ae_eq_mk] at hp1
  have hp2 : ∀ᵐ g ∂μ, D.indicator ψ (Y g) = p (Y g) := ae_of_ae_map hY hp1
  have hc1 : ∀ᵐ z ∂μ.map Y, ‖D.indicator c z‖ ≤ 1 := by
    filter_upwards [hce, hκ.2.2.2.1] with z a1 a2
    refine (norm_indicator_le_norm_self _ _).trans ?_
    rw [a1]
    refine (norm_integral_le_of_norm_le_const (C := 1) (ae_of_all _ fun g => hf1 g)).trans ?_
    rw [probReal_univ, mul_one]
  have hp3 : ∀ᵐ z ∂μ.map Y, ‖p z‖ ≤ 1 := by
    refine (ae_map_iff hY (measurableSet_le hp.norm measurable_const)).2 ?_
    filter_upwards [hp2, hb] with g a1 a2
    rwa [← a1]
  have h2 : D.indicator c =ᵐ[μ.map Y] p := by
    refine Integrable.ae_eq_of_forall_setIntegral_eq _ _ (Integrable.of_bound (hcm.indicator hD).aestronglyMeasurable 1 hc1)
      (Integrable.of_bound hp.aestronglyMeasurable 1 hp3) fun C hC _ => ?_
    have hCD := hC.inter hD
    have e1 : ∫ z in C, D.indicator c z ∂μ.map Y = ∫ g in Y ⁻¹' (C ∩ D), c (Y g) ∂μ := by
      rw [setIntegral_indicator hD, setIntegral_map hCD hcm.aestronglyMeasurable hY]
    have hce' : ∀ᵐ g ∂μ, c (Y g) = ∫ g', f g' ∂κ (Y g) := ae_of_ae_map hY hce
    have e2 : ∫ g in Y ⁻¹' (C ∩ D), c (Y g) ∂μ = ∫ g in Y ⁻¹' (C ∩ D), f g ∂μ := by
      refine (integral_congr_ae (ae_restrict_of_ae hce')).trans ?_
      exact (given_int2 (f := fun x : BankPair × HField => f x.2) hκ (hf.comp measurable_snd) (fun g => hf1 g.2) hCD).symm
    have hSn : NullMeasurableSet (Y ⁻¹' D) μ := hY.nullMeasurableSet_preimage hD
    have e3 : ∫ g in Y ⁻¹' C, p (Y g) ∂μ = ∫ g in Y ⁻¹' (C ∩ D), ψ (Y g) ∂μ := by
      refine (integral_congr_ae (ae_restrict_of_ae (hp2.mono fun g h => h.symm))).trans ?_
      have e4 : ∀ g, D.indicator ψ (Y g) = (Y ⁻¹' D).indicator (fun g => ψ (Y g)) g := fun g => rfl
      simp only [e4]
      rw [integral_indicator₀ (hSn.mono_ac Measure.absolutelyContinuous_restrict), Measure.restrict_restrict₀ (hSn.mono_ac Measure.absolutelyContinuous_restrict),
        inter_comm, ← preimage_inter]
    rw [e1, e2, hint C hC, ← e3, setIntegral_map hC hp.aestronglyMeasurable hY]
  filter_upwards [h2, hp1, hce] with z a1 a2 a3 hz
  rw [← a3]
  rw [indicator_of_mem hz] at a1 a2
  exact a1.trans a2.symm

/-- **A function with vanishing integrals over the events of `F` has integral zero under almost every conditional law.** -/
theorem ker_zero {X : Type} [MeasurableSpace X] {P : Measure HField} [IsProbabilityMeasure P] {F : HField → X} {κ : X → Measure HField}
    (hκ : Given P F id κ) {f : HField → ℂ} (hf : Measurable f) (hb : ∀ᵐ g ∂P, ‖f g‖ ≤ 1)
    (h0 : ∀ D, MeasurableSet D → ∫ g in F ⁻¹' D, f g ∂P = 0) : ∀ᵐ x ∂P.map F, ∫ g, f g ∂κ x = 0 := by
  classical
  have i1 : StandardBorelSpace HField := LQGMetric.standardBorelSpace_distOn hWin
  have hN : Nonempty HField := ⟨0⟩
  set f' : HField → ℂ := {g | ‖f g‖ ≤ 1}.indicator f with ef
  have hS : MeasurableSet {g | ‖f g‖ ≤ 1} := measurableSet_le hf.norm measurable_const
  have hf' : Measurable f' := hf.indicator hS
  have hb' : ∀ g, ‖f' g‖ ≤ 1 := fun g => by
    by_cases h : g ∈ {g | ‖f g‖ ≤ 1}
    · rw [ef, indicator_of_mem h]; exact h
    · rw [ef, indicator_of_notMem h, norm_zero]; exact zero_le_one
  have he : ∀ᵐ g ∂P, f g = f' g := hb.mono fun g h => (indicator_of_mem (s := {g | ‖f g‖ ≤ 1}) h f).symm
  obtain ⟨c, hcm, hce⟩ := char_version hκ.2.2.1 hκ.2.2.2.1 hf'
  have hprob : IsProbabilityMeasure (P.map F) := (Measure.isProbabilityMeasure_map_iff hκ.1).2 inferInstance
  have hc1 : ∀ᵐ z ∂P.map F, ‖c z‖ ≤ 1 := by
    filter_upwards [hce, hκ.2.2.2.1] with z a1 a2
    rw [a1]
    refine (norm_integral_le_of_norm_le_const (C := 1) (ae_of_all _ fun g => hb' g)).trans ?_
    rw [probReal_univ, mul_one]
  have h1 : c =ᵐ[P.map F] 0 := by
    refine Integrable.ae_eq_zero_of_forall_setIntegral_eq_zero (Integrable.of_bound hcm.aestronglyMeasurable 1 hc1) fun D hD _ => ?_
    have hce' : ∀ᵐ g ∂P, c (F g) = ∫ g', f' g' ∂κ (F g) := ae_of_ae_map hκ.1 hce
    rw [setIntegral_map hD hcm.aestronglyMeasurable hκ.1, integral_congr_ae (ae_restrict_of_ae hce')]
    rw [← given_int2 (f := fun x : X × HField => f' x.2) hκ (hf'.comp measurable_snd) (fun g => hb' g.2) hD, ← h0 D hD]
    exact integral_congr_ae (ae_restrict_of_ae (he.mono fun g h => h.symm))
  filter_upwards [h1, hce, N61_2Fin.ae_fib hκ he] with x a1 a2 a3
  rw [integral_congr_ae a3, ← a2, a1]; rfl

/-- A countable family of Borel sets of pairs. -/
def Dq (q : ℚ) : Set BankPair := embeddingReal BankPair ⁻¹' Iic (q : ℝ)

theorem meas_Dq (q : ℚ) : MeasurableSet (Dq q) := (measurableEmbedding_embeddingReal BankPair).measurable measurableSet_Iic

/-- **Integrals over the events of `Y` vanish if they vanish on a countable family.** -/
theorem int_all {μ : Measure HField} [IsFiniteMeasure μ] {Y : HField → BankPair} (hY : Measurable Y) {f : HField → ℂ} (hf : Integrable f μ)
    (h0 : ∫ g, f g ∂μ = 0) (hq : ∀ q, ∫ g in Y ⁻¹' Dq q, f g ∂μ = 0) {C : Set BankPair} (hC : MeasurableSet C) : ∫ g in Y ⁻¹' C, f g ∂μ = 0 := by
  have hgen : (inferInstance : MeasurableSpace BankPair) = MeasurableSpace.generateFrom (range Dq) := by
    have h1 := (measurableEmbedding_embeddingReal BankPair).comap_eq
    rw [← h1, BorelSpace.measurable_eq (α := ℝ), Real.borel_eq_generateFrom_Iic_rat, MeasurableSpace.comap_generateFrom]
    refine congrArg MeasurableSpace.generateFrom (Set.ext fun s => ?_)
    constructor
    · rintro ⟨t, ht, rfl⟩
      obtain ⟨q, hq⟩ := mem_iUnion.1 ht
      rw [mem_singleton_iff.1 hq]
      exact ⟨q, rfl⟩
    · rintro ⟨q, rfl⟩
      exact ⟨_, mem_iUnion.2 ⟨q, rfl⟩, rfl⟩
  have hpi : IsPiSystem (range Dq) := by
    rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩ -
    refine ⟨min a b, ?_⟩
    ext x
    simp [Dq]
  refine MeasurableSpace.induction_on_inter (C := fun C _ => ∫ g in Y ⁻¹' C, f g ∂μ = 0) hgen hpi (by simp) ?_ ?_ ?_ C hC
  · rintro _ ⟨q, rfl⟩; exact hq q
  · intro C hC h
    have h2 := integral_add_compl (hY hC) hf
    rw [h, h0, zero_add] at h2
    exact h2
  · intro F hd hF h
    rw [preimage_iUnion, integral_iUnion (fun i => hY (hF i)) (fun i j hij => (hd hij).preimage _) hf.integrableOn]
    simp [h]

end IGBlueprint.Lib.N47_4Fin
