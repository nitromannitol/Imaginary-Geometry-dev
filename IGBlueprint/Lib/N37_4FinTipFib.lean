import IGBlueprint.Lib.N37_4FinTipMean
import IGBlueprint.Lib.N14_4Kernel
import IGBlueprint.Lib.N27_3K1Fib
import IGBlueprint.Lib.N30_5FinMkNor
import IGBlueprint.Lib.N30_2FinProp

/-!
# Node 37.4: conditional laws in the fibres

`given_fib`: let `K` be the law of `y` given `a`, and let `κ` be the law of `G` given `a` and a record `R`. For almost every `a` the law of
`G` given the record under `K a` is `κ (a, ·)`. `nor_of_given`: if the conditional laws of a field have the Green forms of open sets, the
field is conditionally normal in the sense of `Nor`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N37_4Fin
open IGBlueprint IGBlueprint.Lib LQGMetric

section Fib

variable {A Y Z W : Type} [MeasurableSpace A] [MeasurableSpace Y] [MeasurableSpace Z] [MeasurableSpace W]

/-- **An almost sure property holds almost surely in almost every fibre.** -/
theorem ae_fib [Nonempty Y] {Q : Measure (A × Y)} [IsProbabilityMeasure Q] {K : A → Measure Y} (hK : Given Q Prod.fst Prod.snd K)
    {T : A × Y → Prop} (hT : ∀ᵐ z ∂Q, T z) : ∀ᵐ a ∂Q.map Prod.fst, ∀ᵐ y ∂K a, T (a, y) := by
  obtain ⟨κ, hκ, hκK, he⟩ := N1_1.map_pair_eq_compProd hK
  have hf : IsProbabilityMeasure (Q.map Prod.fst) := (Measure.isProbabilityMeasure_map_iff measurable_fst.aemeasurable).2 inferInstance
  have e : Q = (Q.map Prod.fst) ⊗ₘ κ := Eq.trans Measure.map_id.symm he
  have h2 : ∀ᵐ z ∂(Q.map Prod.fst) ⊗ₘ κ, T z := by rw [← e]; exact hT
  filter_upwards [Measure.ae_ae_of_ae_compProd h2, hκK] with a h3 h4
  rw [← h4]; exact h3

/-- **Iterated conditioning.** -/
theorem given_fib [Nonempty Y] [Nonempty W] [MeasurableSpace.CountablyGenerated Z] [MeasurableSpace.CountablyGenerated W]
    {Q : Measure (A × Y)} [IsProbabilityMeasure Q] {K : A → Measure Y} (hK : Given Q Prod.fst Prod.snd K) {R : A × Y → Z}
    {G : A × Y → W} (hR : AEMeasurable R Q) {κ : A × Z → Measure W} (hκ : Given Q (fun z => (z.1, R z)) G κ) :
    ∀ᵐ a ∂Q.map Prod.fst, Given (K a) (fun y => R (a, y)) (fun y => G (a, y)) fun r => κ (a, r) := by
  obtain ⟨k, hk, hkK, he⟩ := N1_1.map_pair_eq_compProd hK
  obtain ⟨κ', hκ', hκe, he'⟩ := N1_1.map_pair_eq_compProd hκ
  set QA := Q.map Prod.fst with hQA
  have hf : IsProbabilityMeasure QA := (Measure.isProbabilityMeasure_map_iff measurable_fst.aemeasurable).2 inferInstance
  have e : Q = QA ⊗ₘ k := Eq.trans Measure.map_id.symm he
  have hG : AEMeasurable G Q := hκ.2.1
  set R' := hR.mk R
  set G' := hG.mk G
  have hR' : Measurable R' := hR.measurable_mk
  have hG' : Measurable G' := hG.measurable_mk
  let k1 : Kernel A Z := (Kernel.id ×ₖ k).map R'
  let k2 : Kernel A (Z × W) := (Kernel.id ×ₖ k).map fun z => (R' z, G' z)
  have hk1 : IsMarkovKernel k1 := Kernel.IsMarkovKernel.map _ hR'
  have hk2 : IsMarkovKernel k2 := Kernel.IsMarkovKernel.map _ (hR'.prodMk hG')
  have a1 : ∀ a, k1 a = (k a).map fun y => R' (a, y) := fun a => by
    show ((Kernel.id ×ₖ k).map R') a = _
    rw [Kernel.map_apply _ hR', Kernel.prod_apply, Kernel.id_apply, Measure.dirac_prod, Measure.map_map hR' measurable_prodMk_left]
    rfl
  have a2 : ∀ a, k2 a = (k a).map fun y => (R' (a, y), G' (a, y)) := fun a => by
    show ((Kernel.id ×ₖ k).map fun z => (R' z, G' z)) a = _
    rw [Kernel.map_apply _ (hR'.prodMk hG'), Kernel.prod_apply, Kernel.id_apply, Measure.dirac_prod,
      Measure.map_map (hR'.prodMk hG') measurable_prodMk_left]
    rfl
  -- joint laws
  have b1 : ∀ {T : Type} [MeasurableSpace T] {f : A × Y → T} (hf : Measurable f) (k' : Kernel A T) [IsMarkovKernel k'],
      (∀ a, k' a = (k a).map fun y => f (a, y)) → QA ⊗ₘ k' = Q.map fun z => (z.1, f z) := by
    intro T _ f hf k' _ hk'
    refine Measure.ext_prod fun {s t} hs ht => ?_
    have hm : MeasurableSet ((fun z : A × Y => (z.1, f z)) ⁻¹' s ×ˢ t) := (measurable_fst.prodMk hf) (hs.prod ht)
    rw [Measure.compProd_apply_prod hs ht, Measure.map_apply (measurable_fst.prodMk hf) (hs.prod ht)]
    conv_rhs => rw [e]
    rw [Measure.compProd_apply hm, ← lintegral_indicator hs]
    refine lintegral_congr fun a => ?_
    by_cases ha : a ∈ s
    · rw [indicator_of_mem ha, hk', Measure.map_apply (show Measurable fun y => f (a, y) from hf.comp measurable_prodMk_left) ht]
      congr 1; ext y; simp [ha]
    · rw [indicator_of_notMem ha]
      have : Prod.mk a ⁻¹' ((fun z : A × Y => (z.1, f z)) ⁻¹' s ×ˢ t) = ∅ := by ext y; simp [ha]
      rw [this, measure_empty]
  have c1 : QA ⊗ₘ k1 = Q.map fun z => (z.1, R z) := (b1 hR' k1 a1).trans
    (Measure.map_congr (hR.ae_eq_mk.mono fun z hz => by simp only; rw [hz]))
  have c2 : QA ⊗ₘ k2 = QA ⊗ₘ (k1 ⊗ₖ κ') := by
    rw [← Measure.compProd_assoc', c1, ← he', AEMeasurable.map_map_of_aemeasurable MeasurableEquiv.prodAssoc.measurable.aemeasurable
      ((measurable_fst.aemeasurable.prodMk hR).prodMk hG), b1 (hR'.prodMk hG') k2 a2]
    refine Measure.map_congr ?_
    filter_upwards [hR.ae_eq_mk, hG.ae_eq_mk] with z h1 h2
    show (z.1, hR.mk R z, hG.mk G z) = (z.1, R z, G z)
    rw [← h1, ← h2]
  have c3 := Kernel.ae_eq_of_compProd_eq c2
  -- the exceptional values of the kernel
  obtain ⟨N, hN, hNm, hN0⟩ := exists_measurable_superset_of_null (ae_iff.1 hκe)
  have c4 : ∀ᵐ z ∂Q, (z.1, R z) ∉ N := by
    have := ae_of_ae_map hκ.1 (measure_eq_zero_iff_ae_notMem.1 hN0)
    exact this
  filter_upwards [c3, hkK, ae_fib hK hR.ae_eq_mk, ae_fib hK hG.ae_eq_mk, ae_fib hK c4] with a d1 d2 d3 d4 d5
  rw [← d2] at d3 d4 d5 ⊢
  have hRa : Measurable fun y => R' (a, y) := hR'.comp measurable_prodMk_left
  have hGa : Measurable fun y => G' (a, y) := hG'.comp measurable_prodMk_left
  have f1 : AEMeasurable (fun y => R (a, y)) (k a) := ⟨_, hRa, d3⟩
  have f2 : AEMeasurable (fun y => G (a, y)) (k a) := ⟨_, hGa, d4⟩
  have f3 : (k a).map (fun y => R (a, y)) = k1 a := by rw [a1]; exact Measure.map_congr d3
  have f4 : ∀ᵐ r ∂(k a).map (fun y => R (a, y)), κ (a, r) = κ' (a, r) := by
    have h1 : MeasurableSet (Prod.mk a ⁻¹' N : Set Z) := measurable_prodMk_left hNm
    have h2 : ∀ᵐ r ∂(k a).map (fun y => R (a, y)), r ∉ Prod.mk a ⁻¹' N := (ae_map_iff f1 h1.compl).2 d5
    filter_upwards [h2] with r hr
    by_contra h3
    exact hr (hN fun h4 => h3 h4.symm)
  have f5 : Measurable fun r => κ' (a, r) := κ'.measurable.comp measurable_prodMk_left
  refine ⟨f1, f2, ⟨_, f5, f4⟩, f4.mono fun r hr => by simp only; rw [hr]; infer_instance, fun C B hC hB => ?_⟩
  have g1 : k a {y | R (a, y) ∈ C ∧ G (a, y) ∈ B} = k2 a (C ×ˢ B) := by
    rw [a2, Measure.map_apply (hRa.prodMk hGa) (hC.prod hB)]
    refine measure_congr ?_
    filter_upwards [d3, d4] with y h1 h2
    refine propext ?_
    show (R (a, y) ∈ C ∧ G (a, y) ∈ B) ↔ (R' (a, y) ∈ C ∧ G' (a, y) ∈ B)
    rw [h1, h2]
  have g2 : ∫⁻ y in (fun y => R (a, y)) ⁻¹' C, κ (a, R (a, y)) B ∂k a = ∫⁻ y in (fun y => R (a, y)) ⁻¹' C, κ' (a, R (a, y)) B ∂k a :=
    lintegral_congr_ae (ae_restrict_of_ae ((ae_of_ae_map f1 f4).mono fun y hy => by simp only; rw [hy]))
  have f6 : Measurable fun r => κ' (a, r) B := (Measure.measurable_coe hB).comp f5
  rw [g1, g2, d1, Kernel.compProd_apply_prod hC hB, ← f3, ← lintegral_indicator hC,
    lintegral_map' (f6.indicator hC).aemeasurable f1, ← lintegral_indicator₀ (f1.nullMeasurableSet_preimage hC)]
  rfl

/-- **The conditional laws of a field with Green forms are conditionally normal.** -/
theorem nor_of_given {Ω X : Type} [MeasurableSpace Ω] [MeasurableSpace X] {J : Measure Ω} [IsProbabilityMeasure J] {U : Window}
    (hU : ZBAdmissible U) {R : Ω → X} {h : Ω → Fld U} {κ : X → Measure (Fld U)} (hκ : Given J R h κ) {A : Ω → Window}
    (hG : ∀ᵐ y ∂J, A y ≤ U ∧ ∃ M : Fld U, Gau (A y) (κ (R y)) id M) (φ : Test U) :
    N30_5Fin.Nor J (readSigma J R) univ (fun y => h y φ) fun y => greenCov (points (A y)) φ φ := by
  have : Nonempty (Fld U) := ⟨0⟩
  obtain ⟨κ', hκ', hκe, -⟩ := N1_1.map_pair_eq_compProd hκ
  let c : X → ℝ := fun x => ∫ T : Fld U, T φ ∂κ' x
  have hc : Measurable c := ((measurable_distOn_apply φ).stronglyMeasurable.integral_kernel (κ := κ')).measurable
  have h1 : ∀ᵐ y ∂J, κ' (R y) = κ (R y) := ae_of_ae_map hκ.1 hκe
  have h0 : ∀ᵐ y ∂J, ∀ t : ℝ, ∫ T : Fld U, cis (t * T φ) ∂κ (R y) = charGaussian (t * c (R y)) (t ^ 2 * greenCov (points (A y)) φ φ) := by
    filter_upwards [h1, hG] with y h2 ⟨h3, M, hM⟩
    rw [← h2] at hM ⊢
    have h4 : ∀ t : ℝ, ∫ T : Fld U, cis (t * T φ) ∂κ' (R y) = charGaussian (t * M φ) (t ^ 2 * greenCov (points (A y)) φ φ) := fun t => by
      have := hM (t • φ)
      rw [map_smul, smul_eq_mul] at this
      rw [show greenCov (points (A y)) (t • φ : Test U) (t • φ : Test U) = t ^ 2 * greenCov (points (A y)) φ φ by
        rw [N26_1Fin.greenCov_smul_left hU h3, N26_1Fin.greenCov_comm hU h3, N26_1Fin.greenCov_smul_left hU h3]; ring] at this
      rw [← this]
      exact integral_congr_ae (ae_of_all _ fun T => by simp only [id, map_smul, smul_eq_mul])
    have h5 := (mean_of_char (measurable_distOn_apply φ).aemeasurable (N26_1Fin.greenCov_nonneg hU h3 φ) h4).2
    intro t
    rw [h4, show c (R y) = M φ from h5]
  -- the mean is read from the record
  refine ⟨fun y => c (hκ.1.mk R y), ?_, fun t => ?_⟩
  · exact N30_2Fin.meas_mk hκ.1 hc
  · have h2 := N27_3K1.fib_condExp hκ (f := fun T : Fld U => cis (t * T φ))
      (N30_5Fin.continuous_cisR.measurable.comp ((measurable_distOn_apply φ).const_mul t)) fun T => (N30_5Fin.norm_cisR _).le
    filter_upwards [h2, h0, hκ.1.ae_eq_mk] with y h3 h4 h5 _
    rw [h3, h4 t, ← h5]

end Fib

end IGBlueprint.Lib.N37_4Fin
