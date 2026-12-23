import IGBlueprint.Lib.N11_3FinDis

/-!
# Two integrals which are compared on the fibres

`fibre_cmp`: the functions `F`, `F'` are comparable at points with the same reading `f u = f' u'`, and the laws of the readings are
comparable. Then the integrals are comparable. The fibres are used through the conditional laws given the reading.

`fibre_pos`: if two weights are comparable on the fibres and the weighted laws of the readings are comparable, then the laws of the
readings are comparable where the weight is not `0`. No lower bound of the weight is used.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal

namespace IGBlueprint.Lib.N14_1FinTrc
open IGBlueprint.Lib.N11_3Fin (graph graph_meas)

variable {U V X : Type} [MeasurableSpace U] [MeasurableSpace V] [MeasurableSpace X] [StandardBorelSpace U] [StandardBorelSpace V]
  [StandardBorelSpace X] [Nonempty U] [Nonempty V]

/-- What is used of the conditional law given the reading. -/
theorem fibre_law {η : Measure U} [IsFiniteMeasure η] {f : U → X} (hf : Measurable f) {F : U → ℝ≥0∞} (hF : Measurable F)
    {P : U → Prop} (hP : ∀ᵐ u ∂η, P u) :
    (∫⁻ u, F u ∂η = ∫⁻ x, ∫⁻ u, F u ∂(condDistrib id f η x) ∂(η.map f)) ∧
      ∀ᵐ x ∂(η.map f), ∀ᵐ u ∂(condDistrib id f η x), P u ∧ f u = x := by
  have hj := graph (η := η) hf
  have hgm : Measurable fun u : U => (f u, u) := graph_meas hf
  constructor
  · rw [← Measure.lintegral_compProd (f := fun z : X × U => F z.2) (hF.comp measurable_snd), hj]
    exact (lintegral_map (f := fun z : X × U => F z.2) (hF.comp measurable_snd) hgm).symm
  · refine Measure.ae_ae_of_ae_compProd (p := fun z : X × U => P z.2 ∧ f z.2 = z.1) ?_
    rw [hj]
    obtain ⟨S, hS, hSm, hS0⟩ := exists_measurable_superset_of_null (s := {u | ¬ P u}) hP
    have hm : MeasurableSet {z : X × U | z.2 ∉ S ∧ f z.2 = z.1} :=
      (measurable_snd hSm.compl).inter (measurableSet_eq_fun (hf.comp measurable_snd) measurable_fst)
    have h1 : ∀ᵐ z ∂(η.map fun u => (f u, u)), z.2 ∉ S ∧ f z.2 = z.1 := by
      refine (ae_map_iff hgm.aemeasurable hm).2 ?_
      have : ∀ᵐ u ∂η, u ∉ S := measure_eq_zero_iff_ae_notMem.1 hS0
      filter_upwards [this] with u hu using ⟨hu, rfl⟩
    filter_upwards [h1] with z hz
    exact ⟨by by_contra h; exact hz.1 (hS h), hz.2⟩

/-- **Comparison on the fibres.** -/
theorem fibre_cmp {η : Measure U} [IsFiniteMeasure η] {η' : Measure V} [IsFiniteMeasure η'] {f : U → X} {f' : V → X}
    (hf : Measurable f) (hf' : Measurable f') {F : U → ℝ≥0∞} {F' : V → ℝ≥0∞} (hF : Measurable F) (hF' : Measurable F')
    {P : U → Prop} {P' : V → Prop} (hP : ∀ᵐ u ∂η, P u) (hP' : ∀ᵐ v ∂η', P' v) {C M : ℝ≥0∞}
    (h1 : ∀ S, MeasurableSet S → η (f ⁻¹' S) ≤ C * η' (f' ⁻¹' S))
    (h2 : ∀ u v, P u → P' v → f u = f' v → F u ≤ M * F' v) : ∫⁻ u, F u ∂η ≤ M * (C * ∫⁻ v, F' v ∂η') := by
  obtain ⟨e1, a1⟩ := fibre_law hf hF hP
  obtain ⟨e2, a2⟩ := fibre_law hf' hF' hP'
  have hle : η.map f ≤ C • η'.map f' := Measure.le_iff.2 fun S hS => by
    rw [Measure.map_apply hf hS, Measure.smul_apply, Measure.map_apply hf' hS, smul_eq_mul]; exact h1 S hS
  have hac : η.map f ≪ η'.map f' := (Measure.absolutelyContinuous_of_le hle).trans Measure.smul_absolutelyContinuous
  have m2 : Measurable fun x => ∫⁻ v, F' v ∂(condDistrib id f' η' x) := hF'.lintegral_kernel
  rw [e1, e2]
  calc _ ≤ ∫⁻ x, M * ∫⁻ v, F' v ∂(condDistrib id f' η' x) ∂(η.map f) := by
        refine lintegral_mono_ae ?_
        filter_upwards [a1, hac.ae_le a2] with x b1 b2
        refine (lintegral_mono_ae (g := fun _ => M * ∫⁻ v, F' v ∂(condDistrib id f' η' x)) ?_).trans (by simp)
        filter_upwards [b1] with u hu
        calc F u = ∫⁻ _v, F u ∂(condDistrib id f' η' x) := by simp
          _ ≤ ∫⁻ v, M * F' v ∂(condDistrib id f' η' x) := by
              refine lintegral_mono_ae ?_
              filter_upwards [b2] with v hv using h2 u v hu.1 hv.1 (hu.2.trans hv.2.symm)
          _ = _ := lintegral_const_mul _ hF'
    _ ≤ ∫⁻ x, M * ∫⁻ v, F' v ∂(condDistrib id f' η' x) ∂(C • η'.map f') := lintegral_mono' hle le_rfl
    _ = _ := by rw [lintegral_const_mul _ m2, lintegral_smul_measure, smul_eq_mul]

/-- **The laws of the readings where the weight is not `0`.** -/
theorem fibre_pos {η : Measure U} [IsFiniteMeasure η] {η' : Measure V} [IsFiniteMeasure η'] {f : U → X} {f' : V → X}
    (hf : Measurable f) (hf' : Measurable f') {F : U → ℝ≥0∞} {F' : V → ℝ≥0∞} (hF : Measurable F) (hF' : Measurable F')
    {P : U → Prop} {P' : V → Prop} (hP : ∀ᵐ u ∂η, P u) (hP' : ∀ᵐ v ∂η', P' v) (hF1 : ∀ u, F u ≤ 1) {C M : ℝ≥0∞}
    (h1 : ∀ S, MeasurableSet S → ∫⁻ u in f ⁻¹' S, F u ∂η ≤ C * ∫⁻ v in f' ⁻¹' S, F' v ∂η')
    (h2 : ∀ u v, P u → P' v → f u = f' v → F' v ≤ M * F u) :
    ∃ N O : Set X, MeasurableSet N ∧ MeasurableSet O ∧ η (f ⁻¹' O) = 0 ∧
      (∀ S, MeasurableSet S → η (f ⁻¹' (S ∩ N)) ≤ C * (M * η' (f' ⁻¹' S))) ∧
      ∀ x, x ∉ N → x ∉ O → ∃ u, P u ∧ f u = x ∧ F u = 0 := by
  set κ : Kernel X U := condDistrib id f η with hκ
  set κ' : Kernel X V := condDistrib id f' η' with hκ'
  have a1 := (fibre_law hf hF hP).2
  have a2 := (fibre_law hf' hF' hP').2
  set g : X → ℝ≥0∞ := fun x => ∫⁻ u, F u ∂(κ x) with hg
  set g' : X → ℝ≥0∞ := fun x => ∫⁻ v, F' v ∂(κ' x) with hg'
  have mg : Measurable g := hF.lintegral_kernel
  have mg' : Measurable g' := hF'.lintegral_kernel
  obtain ⟨O, hO, mO, hO0⟩ := exists_measurable_superset_of_null (s := {x | ¬ ∀ᵐ u ∂(κ x), P u ∧ f u = x}) a1
  have good : ∀ x, x ∉ O → ∀ᵐ u ∂(κ x), P u ∧ f u = x := fun x hx => by
    by_contra h; exact hx (hO h)
  -- the weighted laws
  have w1 : ∀ S, MeasurableSet S → ∫⁻ u in f ⁻¹' S, F u ∂η = ∫⁻ x in S, g x ∂(η.map f) := fun S hS => by
    have e := (fibre_law (η := η) hf (F := (f ⁻¹' S).indicator F) (hF.indicator (hf hS)) hP).1
    rw [← lintegral_indicator (hf hS), e, ← lintegral_indicator hS]
    refine lintegral_congr_ae ?_
    filter_upwards [a1] with x hx
    by_cases h : x ∈ S
    · rw [indicator_of_mem h]
      refine lintegral_congr_ae ?_
      filter_upwards [hx] with u hu
      exact indicator_of_mem (show u ∈ f ⁻¹' S by rw [mem_preimage, hu.2]; exact h) F
    · rw [indicator_of_notMem h]
      refine (lintegral_congr_ae (g := fun _ => 0) ?_).trans (by simp)
      filter_upwards [hx] with u hu
      exact indicator_of_notMem (show u ∉ f ⁻¹' S by rw [mem_preimage, hu.2]; exact h) F
  have w2 : ∀ S, MeasurableSet S → ∫⁻ v in f' ⁻¹' S, F' v ∂η' = ∫⁻ x in S, g' x ∂(η'.map f') := fun S hS => by
    have e := (fibre_law (η := η') hf' (F := (f' ⁻¹' S).indicator F') (hF'.indicator (hf' hS)) hP').1
    rw [← lintegral_indicator (hf' hS), e, ← lintegral_indicator hS]
    refine lintegral_congr_ae ?_
    filter_upwards [a2] with x hx
    by_cases h : x ∈ S
    · rw [indicator_of_mem h]
      refine lintegral_congr_ae ?_
      filter_upwards [hx] with u hu
      exact indicator_of_mem (show u ∈ f' ⁻¹' S by rw [mem_preimage, hu.2]; exact h) F'
    · rw [indicator_of_notMem h]
      refine (lintegral_congr_ae (g := fun _ => 0) ?_).trans (by simp)
      filter_upwards [hx] with u hu
      exact indicator_of_notMem (show u ∉ f' ⁻¹' S by rw [mem_preimage, hu.2]; exact h) F'
  have hle : (η.map f).withDensity g ≤ C • (η'.map f').withDensity g' := Measure.le_iff.2 fun S hS => by
    rw [withDensity_apply _ hS, Measure.smul_apply, withDensity_apply _ hS, ← w1 S hS, ← w2 S hS, smul_eq_mul]; exact h1 S hS
  have g1 : ∀ x, g x ≤ 1 := fun x => (lintegral_mono hF1).trans (by simp)
  set N : Set X := {x | g x ≠ 0} ∩ Oᶜ with hN
  have mN : MeasurableSet N := (mg (measurableSet_singleton 0)).compl.inter mO.compl
  refine ⟨N, O, mN, mO, by rwa [Measure.map_apply hf mO] at hO0, fun S hS => ?_, fun x hx hxO => ?_⟩
  · have mi : Measurable fun x => (g x)⁻¹ := mg.inv
    have hSN := hS.inter mN
    calc η (f ⁻¹' (S ∩ N)) = ∫⁻ x in S ∩ N, 1 ∂(η.map f) := by rw [setLIntegral_one, Measure.map_apply hf hSN]
      _ = ∫⁻ x in S ∩ N, g x * (g x)⁻¹ ∂(η.map f) := by
          refine setLIntegral_congr_fun hSN fun x hx => ?_
          exact (ENNReal.mul_inv_cancel hx.2.1 ((g1 x).trans_lt ENNReal.one_lt_top).ne).symm
      _ = ∫⁻ x in S ∩ N, (g x)⁻¹ ∂((η.map f).withDensity g) := by
          rw [restrict_withDensity hSN, lintegral_withDensity_eq_lintegral_mul _ mg mi]; rfl
      _ ≤ ∫⁻ x in S ∩ N, (g x)⁻¹ ∂(C • (η'.map f').withDensity g') := lintegral_mono' (Measure.restrict_mono le_rfl hle) le_rfl
      _ = C * ∫⁻ x in S ∩ N, g' x * (g x)⁻¹ ∂(η'.map f') := by
          rw [Measure.restrict_smul, lintegral_smul_measure, smul_eq_mul, restrict_withDensity hSN,
            lintegral_withDensity_eq_lintegral_mul _ mg' mi]; rfl
      _ ≤ C * ∫⁻ _x in S ∩ N, M ∂(η'.map f') := by
          refine mul_le_mul' le_rfl (lintegral_mono_ae ?_)
          filter_upwards [ae_restrict_of_ae a2, ae_restrict_mem hSN] with x b2 hx
          have b1 := good x hx.2.2
          have h3 : g' x ≤ M * g x := by
            calc g' x ≤ ∫⁻ _v, M * g x ∂(κ' x) := by
                  refine lintegral_mono_ae ?_
                  filter_upwards [b2] with v hv
                  calc F' v = ∫⁻ _u, F' v ∂(κ x) := by simp
                    _ ≤ ∫⁻ u, M * F u ∂(κ x) := by
                        refine lintegral_mono_ae ?_
                        filter_upwards [b1] with u hu using h2 u v hu.1 hv.1 (hu.2.trans hv.2.symm)
                    _ = _ := lintegral_const_mul _ hF
              _ = _ := by simp
          calc g' x * (g x)⁻¹ ≤ M * g x * (g x)⁻¹ := mul_le_mul' h3 le_rfl
            _ = M := by rw [mul_assoc, ENNReal.mul_inv_cancel hx.2.1 ((g1 x).trans_lt ENNReal.one_lt_top).ne, mul_one]
      _ ≤ C * (M * η' (f' ⁻¹' S)) := by
          rw [setLIntegral_const, Measure.map_apply hf' hSN]
          exact mul_le_mul' le_rfl (mul_le_mul' le_rfl (measure_mono (preimage_mono inter_subset_left)))
  · have h3 : g x = 0 := by
      by_contra h; exact hx ⟨h, hxO⟩
    have h4 := (lintegral_eq_zero_iff hF).1 h3
    obtain ⟨u, hu, hu'⟩ := ((good x hxO).and h4).exists
    exact ⟨u, hu.1, hu.2, hu'⟩

end IGBlueprint.Lib.N14_1FinTrc
