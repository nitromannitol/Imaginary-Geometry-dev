import IGBlueprint.Lib.N37_4FinTipMean
import IGBlueprint.Lib.N37_4FinTipMsh
import IGBlueprint.Lib.N30_2FinProp

/-!
# Node 37.4: independent data drop out of a conditional law

`Z` and `W` are independent, the event `E` is `{Z ∈ R} ∩ {W ∈ w₀}`, and `K` is the conditional law of `Z` given `τ Z` on `R`. A record `F` which
on `E` is a function of `τ Z` and `W`, and from which `τ Z` is read, has the same conditional law. `drop_char`: if a variable `ψ Z` is
conditionally normal given `F` on `E`, its law under `K (τ Z)` is normal with the same variance.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N37_4Fin
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N22_1Fin

variable {Ω X Y A B : Type} [MeasurableSpace Ω] [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace A] [MeasurableSpace B]

/-- Integrals over events of the condition. -/
theorem given_int [Nonempty Y] {μ : Measure Ω} [IsFiniteMeasure μ] {F : Ω → X} {G : Ω → Y} {K : X → Measure Y} (hK : Given μ F G K)
    {κ : Kernel X Y} [IsMarkovKernel κ] (hj : μ.map (fun ω => (F ω, G ω)) = (μ.map F) ⊗ₘ κ) {f : Y → ℂ} (hf : Measurable f)
    (hb : ∀ y, ‖f y‖ ≤ 1) {D : Set X} (hD : MeasurableSet D) :
    ∫ ω in F ⁻¹' D, f (G ω) ∂μ = ∫ ω in F ⁻¹' D, (∫ y, f y ∂κ (F ω)) ∂μ := by
  have hF := hK.1
  have hp := hK.1.prodMk hK.2.1
  have hs : MeasurableSet (D ×ˢ (univ : Set Y)) := hD.prod MeasurableSet.univ
  have h1 : ∫ z in D ×ˢ univ, f z.2 ∂(μ.map fun ω => (F ω, G ω)) = ∫ ω in F ⁻¹' D, f (G ω) ∂μ := by
    refine (setIntegral_map (f := fun z : X × Y => f z.2) hs (hf.comp measurable_snd).aestronglyMeasurable hp).trans ?_
    have : (fun ω => (F ω, G ω)) ⁻¹' (D ×ˢ (univ : Set Y)) = F ⁻¹' D := by ext ω; simp
    rw [this]
  rw [← h1, hj, Measure.setIntegral_compProd hD MeasurableSet.univ]
  · simp only [Measure.restrict_univ]
    rw [setIntegral_map hD (hf.stronglyMeasurable.integral_kernel (κ := κ)).aestronglyMeasurable hF]
  · have : IsFiniteMeasure (μ.map F) := inferInstance
    exact (Integrable.of_bound (hf.comp measurable_snd).aestronglyMeasurable 1 (ae_of_all _ fun z => hb z.2)).integrableOn

/-- **The integral over an event of the condition and of independent data.** -/
theorem indep_int [Nonempty Y] {J : Measure Ω} [IsProbabilityMeasure J] {Z : Ω → Y} {W : Ω → B} (hZ : AEMeasurable Z J) (hW : AEMeasurable W J)
    (hi : IndepFun Z W J) {R : Set Y} (hR : MeasurableSet R) {τ : Y → A} (hτ : Measurable τ) {K : A → Measure Y}
    (hK : Given ((J.map Z).restrict R) τ id K) {κ : Kernel A Y} [IsMarkovKernel κ]
    (hj : ((J.map Z).restrict R).map (fun z => (τ z, id z)) = (((J.map Z).restrict R).map τ) ⊗ₘ κ) {f : Y → ℂ} (hf : Measurable f)
    (hb : ∀ y, ‖f y‖ ≤ 1) {D : Set (A × B)} (hD : MeasurableSet D) :
    ∫ y, {z : Y × B | z.1 ∈ R ∧ (τ z.1, z.2) ∈ D}.indicator (fun z => f z.1) (Z y, W y) ∂J =
      ∫ y, {z : Y × B | z.1 ∈ R ∧ (τ z.1, z.2) ∈ D}.indicator (fun z => ∫ x, f x ∂κ (τ z.1)) (Z y, W y) ∂J := by
  have : IsProbabilityMeasure (J.map Z) := (Measure.isProbabilityMeasure_map_iff hZ).2 inferInstance
  have : IsProbabilityMeasure (J.map W) := (Measure.isProbabilityMeasure_map_iff hW).2 inferInstance
  have hS : MeasurableSet {z : Y × B | z.1 ∈ R ∧ (τ z.1, z.2) ∈ D} :=
    (measurable_fst hR).inter (((hτ.comp measurable_fst).prodMk measurable_snd) hD)
  have hn : Measurable fun a : A => ∫ x, f x ∂κ a := (hf.stronglyMeasurable.integral_kernel (κ := κ)).measurable
  have hnb : ∀ a, ‖∫ x, f x ∂κ a‖ ≤ 1 := fun a => by
    refine (norm_integral_le_of_norm_le_const (ae_of_all _ hb)).trans ?_
    simp
  have m1 : Measurable ({z : Y × B | z.1 ∈ R ∧ (τ z.1, z.2) ∈ D}.indicator fun z => f z.1) := (hf.comp measurable_fst).indicator hS
  have m2 : Measurable ({z : Y × B | z.1 ∈ R ∧ (τ z.1, z.2) ∈ D}.indicator fun z => ∫ x, f x ∂κ (τ z.1)) :=
    ((hn.comp hτ).comp measurable_fst).indicator hS
  have b1 : ∀ z, ‖{z : Y × B | z.1 ∈ R ∧ (τ z.1, z.2) ∈ D}.indicator (fun z => f z.1) z‖ ≤ 1 := fun z =>
    (norm_indicator_le_norm_self _ _).trans (hb _)
  have b2 : ∀ z, ‖{z : Y × B | z.1 ∈ R ∧ (τ z.1, z.2) ∈ D}.indicator (fun z => ∫ x, f x ∂κ (τ z.1)) z‖ ≤ 1 := fun z =>
    (norm_indicator_le_norm_self _ _).trans (hnb _)
  have hprod := (indepFun_iff_map_prod_eq_prod_map_map hZ hW).1 hi
  rw [← integral_map (φ := fun y => (Z y, W y)) (hZ.prodMk hW) m1.aestronglyMeasurable,
    ← integral_map (φ := fun y => (Z y, W y)) (hZ.prodMk hW) m2.aestronglyMeasurable, hprod,
    integral_prod_symm _ (Integrable.of_bound m1.aestronglyMeasurable 1 (ae_of_all _ b1)),
    integral_prod_symm _ (Integrable.of_bound m2.aestronglyMeasurable 1 (ae_of_all _ b2))]
  refine integral_congr_ae (ae_of_all _ fun w => ?_)
  have hDw : MeasurableSet {a : A | (a, w) ∈ D} := (measurable_id.prodMk measurable_const) hD
  have e : ∀ g : Y → ℂ, ∫ z, {z : Y × B | z.1 ∈ R ∧ (τ z.1, z.2) ∈ D}.indicator (fun z => g z.1) (z, w) ∂(J.map Z) =
      ∫ z in τ ⁻¹' {a : A | (a, w) ∈ D}, g z ∂((J.map Z).restrict R) := fun g => by
    rw [Measure.restrict_restrict (hτ hDw), ← integral_indicator ((hτ hDw).inter hR)]
    refine integral_congr_ae (ae_of_all _ fun z => ?_)
    beta_reduce
    by_cases hz : z ∈ R ∧ (τ z, w) ∈ D
    · rw [indicator_of_mem (show (z, w) ∈ {z : Y × B | z.1 ∈ R ∧ (τ z.1, z.2) ∈ D} from hz), indicator_of_mem (show z ∈ _ ∩ R from ⟨hz.2, hz.1⟩)]
    · rw [indicator_of_notMem (show (z, w) ∉ {z : Y × B | z.1 ∈ R ∧ (τ z.1, z.2) ∈ D} from hz),
        indicator_of_notMem (show z ∉ _ ∩ R from fun h => hz ⟨h.2, h.1⟩)]
  show ∫ z, {z : Y × B | z.1 ∈ R ∧ (τ z.1, z.2) ∈ D}.indicator (fun z => f z.1) (z, w) ∂(J.map Z) =
    ∫ z, {z : Y × B | z.1 ∈ R ∧ (τ z.1, z.2) ∈ D}.indicator (fun z => ∫ x, f x ∂κ (τ z.1)) (z, w) ∂(J.map Z)
  rw [e f, e fun z => ∫ x, f x ∂κ (τ z)]
  exact given_int hK hj hf hb hDw

/-- **Independent data drop out.** -/
theorem drop_char [Nonempty Y] {J : Measure Ω} [IsProbabilityMeasure J] {Z : Ω → Y} {W : Ω → B} (hZ : AEMeasurable Z J) (hW : AEMeasurable W J)
    (hi : IndepFun Z W J) {R : Set Y} (hR : MeasurableSet R) {w₀ : Set B} (hw : MeasurableSet w₀) {τ : Y → A} (hτ : Measurable τ)
    {K : A → Measure Y} (hK : Given ((J.map Z).restrict R) τ id K) {F : Ω → X} (hF : AEMeasurable F J) {E : Set Ω}
    (hE : ∀ᵐ y ∂J, y ∈ E ↔ Z y ∈ R ∧ W y ∈ w₀) (hEF : Known J (observed F) E)
    (hg : ∃ g : A × B → X, Measurable g ∧ ∀ᵐ y ∂J, y ∈ E → F y = g (τ (Z y), W y))
    (hf : ∃ f : X → A, Measurable f ∧ ∀ᵐ y ∂J, y ∈ E → τ (Z y) = f (F y)) {ψ : Y → ℝ} (hψ : Measurable ψ) {V : Ω → ℝ}
    (hN : N30_5Fin.Nor J (readSigma J F) E (fun y => ψ (Z y)) V) :
    ∀ᵐ y ∂J, y ∈ E → ∃ m : ℝ, ∀ t : ℝ, ∫ z, cis (t * ψ z) ∂K (τ (Z y)) = charGaussian (t * m) (t ^ 2 * V y) := by
  obtain ⟨κ, hκ, hκK, hj⟩ := N1_1.map_pair_eq_compProd hK
  obtain ⟨g, hgm, hge⟩ := hg
  obtain ⟨f, hfm, hfe⟩ := hf
  obtain ⟨m, hm, hmN⟩ := hN
  obtain ⟨CE, hCE, hEe⟩ := known_iff.1 hEF
  have hG := N21_3.readSigma_le J F
  -- a version of the event
  set Fm := hF.mk F with hFm
  have hFe := hF.ae_eq_mk
  let E' : Set Ω := Fm ⁻¹' CE
  have hE'm : MeasurableSet E' := hF.measurable_mk hCE
  have hE'G : MeasurableSet[readSigma J F] E' := mem_readSigma.2 ⟨hE'm, CE, hCE, by filter_upwards [hFe] with y h1; rw [h1]; rfl⟩
  have hE'e : ∀ᵐ y ∂J, y ∈ E' ↔ y ∈ E := by filter_upwards [hFe, hEe] with y h1 h2; rw [h2, h1]; rfl
  have hu : ∀ t : ℝ, Measurable fun z : Y => cis (t * ψ z) := fun t => N30_5Fin.continuous_cisR.measurable.comp (hψ.const_mul t)
  have hub : ∀ (t : ℝ) (z : Y), ‖cis (t * ψ z)‖ ≤ 1 := fun t z => (N30_5Fin.norm_cisR _).le
  let n : ℝ → A → ℂ := fun t a => ∫ z, cis (t * ψ z) ∂κ a
  have hn : ∀ t, Measurable (n t) := fun t => ((hu t).stronglyMeasurable.integral_kernel (κ := κ)).measurable
  have hnb : ∀ t a, ‖n t a‖ ≤ 1 := fun t a => by
    refine (norm_integral_le_of_norm_le_const (ae_of_all _ (hub t))).trans ?_
    simp
  have hint : ∀ t : ℝ, Integrable (fun y => cis (t * ψ (Z y))) J := fun t =>
    Integrable.of_bound ((hu t).comp_aemeasurable hZ).aestronglyMeasurable 1 (ae_of_all _ fun y => hub t _)
  -- the conditional expectation is the integral under the kernel
  have key : ∀ t : ℝ, ∀ᵐ y ∂J, y ∈ E → (J[fun y => cis (t * ψ (Z y)) | readSigma J F]) y = n t (τ (Z y)) := fun t => by
    have m1 : Measurable[readSigma J F] fun y => n t (f (Fm y)) := N30_2Fin.meas_mk hF ((hn t).comp hfm)
    have m2 : Measurable[readSigma J F] (E'.indicator fun y => n t (f (Fm y))) := Measurable.indicator (m := readSigma J F) m1 hE'G
    have h1 : E'.indicator (fun y => n t (f (Fm y))) =ᵐ[J] J[E'.indicator fun y => cis (t * ψ (Z y)) | readSigma J F] := by
      refine ae_eq_condExp_of_forall_setIntegral_eq hG ((hint t).indicator hE'm) (fun s hs _ => ?_) (fun s hs _ => ?_)
        (Measurable.stronglyMeasurable (mα := readSigma J F) m2).aestronglyMeasurable
      · refine (Integrable.of_bound (m2.mono hG le_rfl).aestronglyMeasurable 1 (ae_of_all _ fun y => ?_)).integrableOn
        exact (norm_indicator_le_norm_self _ _).trans (hnb _ _)
      · obtain ⟨hsm, D, hD, hsD⟩ := mem_readSigma.1 hs
        have h2 := indep_int hZ hW hi hR hτ hK hj (hu t) (hub t) (D := {q : A × B | q.2 ∈ w₀} ∩ g ⁻¹' D)
          ((measurable_snd hw).inter (hgm hD))
        set Q : Set (Y × B) := {z : Y × B | z.1 ∈ R ∧ (τ z.1, z.2) ∈ {q : A × B | q.2 ∈ w₀} ∩ g ⁻¹' D} with hQ
        have h3 : ∀ᵐ y ∂J, (Z y, W y) ∈ Q ↔ y ∈ s ∩ E' := by
          filter_upwards [hsD, hE'e, hE, hge] with y k1 k2 k3 k4
          show Z y ∈ R ∧ W y ∈ w₀ ∧ g (τ (Z y), W y) ∈ D ↔ y ∈ s ∧ y ∈ E'
          rw [k2, k1]
          constructor
          · rintro ⟨a1, a2, a3⟩
            have a4 := k3.2 ⟨a1, a2⟩
            exact ⟨by rw [k4 a4]; exact a3, a4⟩
          · rintro ⟨a1, a2⟩
            exact ⟨(k3.1 a2).1, (k3.1 a2).2, by rw [← k4 a2]; exact a1⟩
        rw [← integral_indicator hsm, ← integral_indicator hsm]
        refine Eq.trans (integral_congr_ae ?_) (h2.symm.trans (integral_congr_ae ?_))
        · filter_upwards [h3, hE'e, hfe, hFe] with y k1 k2 k3 k4
          by_cases hy : y ∈ s ∩ E'
          · rw [indicator_of_mem hy.1, indicator_of_mem hy.2, indicator_of_mem (show (Z y, W y) ∈ Q from k1.2 hy)]
            show n t (f (Fm y)) = n t (τ (Z y))
            rw [k3 (k2.1 hy.2), k4]
          · rw [indicator_of_notMem (show (Z y, W y) ∉ Q from mt k1.1 hy)]
            by_cases hs : y ∈ s
            · rw [indicator_of_mem hs, indicator_of_notMem fun h => hy ⟨hs, h⟩]
            · rw [indicator_of_notMem hs]
        · filter_upwards [h3] with y k1
          by_cases hy : y ∈ s ∩ E'
          · rw [indicator_of_mem hy.1, indicator_of_mem hy.2, indicator_of_mem (show (Z y, W y) ∈ Q from k1.2 hy)]
          · rw [indicator_of_notMem (show (Z y, W y) ∉ Q from mt k1.1 hy)]
            by_cases hs : y ∈ s
            · rw [indicator_of_mem hs, indicator_of_notMem fun h => hy ⟨hs, h⟩]
            · rw [indicator_of_notMem hs]
    have h2 := condExp_indicator (m := readSigma J F) (hint t) hE'G
    filter_upwards [h1, h2, hE'e, hfe, hFe] with y k1 k2 k3 k4 k5 hy
    have hy' := k3.2 hy
    rw [k2, indicator_of_mem hy', indicator_of_mem hy'] at k1
    rw [← k1, k4 hy, k5]
  -- the kernel
  have hKe : ∀ᵐ y ∂J, y ∈ E → κ (τ (Z y)) = K (τ (Z y)) := by
    have h1 := (ae_restrict_iff' hR).1 (ae_of_ae_map hτ.aemeasurable hκK)
    filter_upwards [ae_of_ae_map hZ h1, hE] with y h2 h3 h4
    exact h2 (h3.1 h4).1
  have hq : ∀ᵐ y ∂J, ∀ t : ℚ, y ∈ E → n t (τ (Z y)) = charGaussian (t * m y) ((t : ℝ) ^ 2 * V y) := ae_all_iff.2 fun t => by
    filter_upwards [key t, hmN t] with y h1 h2 h3
    rw [← h1 h3, h2 h3]
  filter_upwards [hq, hKe] with y h1 h2 hy
  refine ⟨m y, fun t => ?_⟩
  rw [← h2 hy]
  have c1 : Continuous fun t : ℝ => n t (τ (Z y)) :=
    continuous_of_dominated (fun t => (hu t).aestronglyMeasurable) (fun t => ae_of_all _ (hub t)) (integrable_const 1)
      (ae_of_all _ fun z => N30_5Fin.continuous_cisR.comp (continuous_id.mul continuous_const))
  have c2 : Continuous fun t : ℝ => charGaussian (t * m y) (t ^ 2 * V y) := by
    unfold charGaussian; fun_prop
  exact congrFun (Rat.isDenseEmbedding_coe_real.dense.equalizer c1 c2 (funext fun t => h1 t hy)) t

end IGBlueprint.Lib.N37_4Fin
