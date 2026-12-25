import IGBlueprint.Lib.N30_2PatchReplay
import MoT.S05M6E

/-!
# Pieces 8i1, 8i, part A: conditional laws modulo constants, read through integrals over events

`FreeGivenOn` in the form "for each event `A` of `𝒟` in `E` the integrals over `A` agree" (`set_eq`, `of_set`). From this: a smaller
σ-algebra (`coarsen`), added null sets (`augment`), a field changed by a random constant (`congr_field`), and the passage to another
probability space with the same joint law (`transport`). `indep_pin`: with a deterministic mean, the pinned field is independent of `𝒟`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S08I

open MoT.S03F1 MoT.Anc6 MoT.S05M6

variable {Ω : Type} {𝒟 𝒟' : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] {P : Measure Ω} {E E' : Set Ω} {U : Window}
  {K : ℂ → ℂ → ℝ} {M : Ω → ℂ → ℝ} {h h' : Ω → Fld U}

theorem charGaussian_eq (m v : ℝ) : charGaussian m v = cis m * charGaussian 0 v := by
  rw [cis_mul_charGaussian, add_zero]

theorem charGaussian_fun {α : Type} (m : α → ℝ) (v : ℝ) :
    (fun x => charGaussian (m x) v) = fun x => cis (m x) * charGaussian 0 v := funext fun x => charGaussian_eq (m x) v

theorem measurable_cis : Measurable cis := continuous_cis.measurable

theorem norm_cis' (x : ℝ) : ‖cis x‖ ≤ 1 := (Lib.norm_cis x).le

theorem int_cis [IsProbabilityMeasure P] {E : Set Ω} (hh : AEMeasurable h (P.restrict E)) (φ : Test U) :
    IntegrableOn (fun ω => cis (h ω φ)) E P :=
  Integrable.of_bound (measurable_cis.comp_aemeasurable ((measurable_eval φ).comp_aemeasurable hh)).aestronglyMeasurable 1
    (Eventually.of_forall fun _ => norm_cis' _)

theorem int_char [IsProbabilityMeasure P] {m : Ω → ℝ} (hm : Measurable m) (v : ℝ) : Integrable (fun ω => charGaussian (m ω) v) P := by
  rw [charGaussian_fun]
  exact (Integrable.of_bound (measurable_cis.comp hm).aestronglyMeasurable 1 (Eventually.of_forall fun _ => norm_cis' _)).mul_const _

/-- The conditional character, integrated over an event. -/
theorem set_eq (hh : FreeGivenOn 𝒟 P E U K M h) {φ : Test U} (hφ : ∫ z, φ z = 0) {A : Set Ω} (hA : MeasurableSet[𝒟] A) (hAE : A ⊆ E) :
    ∫ ω in A, cis (h ω φ) ∂P = ∫ ω in A, charGaussian (∫ z, M ω z * φ z) (pair K φ φ) ∂P := by
  have := hh.prob
  have hE := hh.le _ hh.event
  have hi : Integrable (E.indicator fun ω => cis (h ω φ)) P := (integrable_indicator_iff hE).2 (int_cis hh.meas φ)
  have h1 : ∫ ω in A, cis (h ω φ) ∂P = ∫ ω in A, E.indicator (fun ω => cis (h ω φ)) ω ∂P :=
    setIntegral_congr_fun (hh.le _ hA) fun ω hω => (indicator_of_mem (hAE hω) (fun ω => cis (h ω φ))).symm
  rw [h1, ← setIntegral_condExp hh.le hi hA]
  exact setIntegral_congr_ae (hh.le _ hA) ((hh.char φ hφ).mono fun ω h hω => h (hAE hω))

/-- The converse, for a mean which is known from `𝒟`. -/
theorem of_set [hP : IsProbabilityMeasure P] (hle : 𝒟 ≤ mΩ) (hE : MeasurableSet[𝒟] E) (hh : AEMeasurable h (P.restrict E))
    (hM : ∀ φ : Test U, Measurable[𝒟] fun ω => ∫ z, M ω z * φ z)
    (H : ∀ φ : Test U, ∫ z, φ z = 0 → ∀ A, MeasurableSet[𝒟] A → A ⊆ E →
      ∫ ω in A, cis (h ω φ) ∂P = ∫ ω in A, charGaussian (∫ z, M ω z * φ z) (pair K φ φ) ∂P) : FreeGivenOn 𝒟 P E U K M h := by
  refine ⟨hP, hle, hE, hh, fun φ hφ => ?_⟩
  have hE' := hle _ hE
  have hi : Integrable (E.indicator fun ω => cis (h ω φ)) P := (integrable_indicator_iff hE').2 (int_cis hh φ)
  have hc := int_char (P := P) ((hM φ).mono hle le_rfl) (pair K φ φ)
  have hcm : Measurable[𝒟] fun ω => charGaussian (∫ z, M ω z * φ z) (pair K φ φ) := by
    rw [charGaussian_fun]
    exact (measurable_cis.comp (hM φ)).mul_const _
  have key := ae_eq_condExp_of_forall_setIntegral_eq hle hi (g := E.indicator fun ω => charGaussian (∫ z, M ω z * φ z) (pair K φ φ))
    (fun _ _ _ => (hc.indicator hE').integrableOn) (fun A hA _ => ?_) (hcm.indicator hE).stronglyMeasurable.aestronglyMeasurable
  · filter_upwards [key] with ω h1 hω
    rw [← h1, indicator_of_mem hω]
  · rw [setIntegral_indicator hE', setIntegral_indicator hE']
    exact (H φ hφ _ (hA.inter hE) inter_subset_right).symm

/-- **A smaller σ-algebra** which still knows the mean, on a smaller event. -/
theorem coarsen (hh : FreeGivenOn 𝒟 P E U K M h) (hle : 𝒟' ≤ 𝒟) (hE : MeasurableSet[𝒟'] E') (hEE : ∀ᵐ ω ∂P, ω ∈ E' → ω ∈ E)
    (hM : ∀ φ : Test U, Measurable[𝒟'] fun ω => ∫ z, M ω z * φ z) : FreeGivenOn 𝒟' P E' U K M h := by
  have := hh.prob
  refine of_set (hle.trans hh.le) hE (hh.meas.mono_measure (Measure.restrict_mono_ae hEE)) hM fun φ hφ A hA hAE => ?_
  have hAe : (A ∩ E : Set Ω) =ᵐ[P] A := by
    filter_upwards [hEE] with ω h1
    exact propext ⟨fun h2 => h2.1, fun h2 => ⟨h2, h1 (hAE h2)⟩⟩
  rw [← setIntegral_congr_set hAe, ← setIntegral_congr_set hAe]
  exact set_eq hh hφ ((hle _ hA).inter hh.event) inter_subset_right

/-- **More information which is known already**: each event of `𝒟'` is almost surely an event of `𝒟`. -/
theorem augment (hh : FreeGivenOn 𝒟 P E U K M h) (hle : 𝒟' ≤ mΩ) (hA : ∀ A, MeasurableSet[𝒟'] A → Known P 𝒟 A)
    (hE : MeasurableSet[𝒟'] E) (hM : ∀ φ : Test U, Measurable[𝒟'] fun ω => ∫ z, M ω z * φ z) : FreeGivenOn 𝒟' P E U K M h := by
  have := hh.prob
  refine of_set hle hE hh.meas hM fun φ hφ A hAm hAE => ?_
  obtain ⟨B, hB, hAB⟩ := hA A hAm
  have hAe : (B ∩ E : Set Ω) =ᵐ[P] A := by
    filter_upwards [hAB] with ω h1
    exact propext ⟨fun h2 => h1.2 h2.1, fun h2 => ⟨h1.1 h2, hAE h2⟩⟩
  rw [← setIntegral_congr_set hAe, ← setIntegral_congr_set hAe]
  exact set_eq hh hφ (hB.inter hh.event) inter_subset_right

/-- The field may be changed by a random constant, and on a null set. -/
theorem congr_field (hh : FreeGivenOn 𝒟 P E U K M h) (hh' : AEMeasurable h' (P.restrict E))
    (H : ∀ φ : Test U, ∫ z, φ z = 0 → ∀ᵐ ω ∂P, ω ∈ E → h' ω φ = h ω φ) : FreeGivenOn 𝒟 P E U K M h' := by
  refine ⟨hh.prob, hh.le, hh.event, hh', fun φ hφ => ?_⟩
  have e : (E.indicator fun ω => cis (h' ω φ)) =ᵐ[P] E.indicator fun ω => cis (h ω φ) := by
    filter_upwards [H φ hφ] with ω h1
    by_cases hω : ω ∈ E
    · rw [indicator_of_mem hω, indicator_of_mem hω, h1 hω]
    · rw [indicator_of_notMem hω, indicator_of_notMem hω]
  filter_upwards [condExp_congr_ae (m := 𝒟) e, hh.char φ hφ] with ω h1 h2 hω
  rw [h1, h2 hω]

/-- The mean may be changed on a null set. -/
theorem congr_mean {M' : Ω → ℂ → ℝ} (hh : FreeGivenOn 𝒟 P E U K M h) (H : ∀ᵐ ω ∂P, ω ∈ E → M' ω = M ω) : FreeGivenOn 𝒟 P E U K M' h := by
  refine ⟨hh.prob, hh.le, hh.event, hh.meas, fun φ hφ => ?_⟩
  filter_upwards [H, hh.char φ hφ] with ω h1 h2 hω
  rw [h1 hω, h2 hω]

/-- **Another probability space.** The statement for the σ-algebra of an observation `Z` depends only on the joint law of `(Z, h)`. -/
theorem transport {Ω' : Type} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P'] {S : Type} [MeasurableSpace S]
    {Z : Ω → S} {Z' : Ω' → S} {h' : Ω' → Fld U} {G : Set S} (hG : MeasurableSet G) {N : S → ℂ → ℝ}
    (hN : ∀ φ : Test U, Measurable fun s => ∫ z, N s z * φ z)
    (hZ : Measurable Z) (hZ' : Measurable Z') (hI : IdentDistrib (fun ω => (Z ω, h ω)) (fun ω => (Z' ω, h' ω)) P P')
    (hh : FreeGivenOn (MeasurableSpace.comap Z inferInstance) P (Z ⁻¹' G) U K (fun ω => N (Z ω)) h) :
    FreeGivenOn (MeasurableSpace.comap Z' inferInstance) P' (Z' ⁻¹' G) U K (fun ω => N (Z' ω)) h' := by
  have hm := measurable_snd.comp_aemeasurable hI.aemeasurable_snd
  refine of_set hZ'.comap_le ⟨G, hG, rfl⟩ hm.restrict (fun φ => (hN φ).comp (comap_measurable Z')) ?_
  rintro φ hφ _ ⟨A, hA, rfl⟩ hAE
  have hc : Measurable fun s => charGaussian (∫ z, N s z * φ z) (pair K φ φ) := by
    rw [charGaussian_fun]
    exact (measurable_cis.comp (hN φ)).mul_const _
  have hAG : MeasurableSet (A ∩ G) := hA.inter hG
  have key := set_eq hh hφ (A := Z ⁻¹' (A ∩ G)) ⟨_, hAG, rfl⟩ (preimage_mono inter_subset_right)
  have e : Z' ⁻¹' A = Z' ⁻¹' (A ∩ G) := by rw [preimage_inter, inter_eq_left.2 hAE]
  have h1 : ∀ {F : S × Fld U → ℂ}, Measurable F → ∫ ω in Z' ⁻¹' (A ∩ G), F (Z' ω, h' ω) ∂P' = ∫ ω in Z ⁻¹' (A ∩ G), F (Z ω, h ω) ∂P := by
    intro F hF
    have h2 := (hI.comp (hF.indicator (hAG.preimage measurable_fst))).integral_eq
    rw [← integral_indicator (hZ hAG), ← integral_indicator (hZ' hAG)]
    exact h2.symm
  rw [e, h1 (F := fun q => cis (q.2 φ)) (measurable_cis.comp ((measurable_eval φ).comp measurable_snd)), key,
    h1 (F := fun q => charGaussian (∫ z, N q.1 z * φ z) (pair K φ φ)) (hc.comp measurable_fst)]

/-- **With a deterministic mean the pinned field is independent of `𝒟`.** -/
theorem indep_pin {m : ℂ → ℝ} (hh : FreeGiven 𝒟 P U K (fun _ => m) h) (ρ : Test U) (hρ : ∫ z, ρ z = 1) :
    AEMeasurable (fun ω => shift (h ω) (-(h ω ρ))) P ∧
    ∀ A, MeasurableSet[𝒟] A → ∀ B, MeasurableSet B →
      P (A ∩ (fun ω => shift (h ω) (-(h ω ρ))) ⁻¹' B) = P A * P.map (fun ω => shift (h ω) (-(h ω ρ))) B := by
  have := hh.prob
  have hm : AEMeasurable h P := by simpa using hh.meas
  set g : Ω → Fld U := fun ω => shift (h ω) (-(h ω ρ)) with hg
  have hgm : AEMeasurable g P := aemeasurable_shift hm ((measurable_eval ρ).comp_aemeasurable hm).neg
  refine ⟨hgm, fun A hA B hB => ?_⟩
  have hA' := hh.le _ hA
  have hφ0 (φ : Test U) : ∫ z, (φ - (∫ z, φ z) • ρ) z = 0 := by
    show ∫ z, (φ z - (∫ z, φ z) * ρ z) = 0
    rw [integral_sub (integrable_test φ) ((integrable_test ρ).const_mul _), integral_const_mul, hρ, mul_one, sub_self]
  have hgφ (φ : Test U) (ω : Ω) : g ω φ = h ω (φ - (∫ z, φ z) • ρ) := by
    rw [hg]; show shift (h ω) (-(h ω ρ)) φ = _
    rw [shift_eval, map_sub, map_smul, smul_eq_mul]; ring
  have hc (φ : Test U) : ∃ c : ℂ, ∀ A, MeasurableSet[𝒟] A → ∫ ω in A, cis (g ω φ) ∂P = P.real A • c := by
    refine ⟨charGaussian (∫ z, m z * (φ - (∫ z, φ z) • ρ) z) (pair K (φ - (∫ z, φ z) • ρ) (φ - (∫ z, φ z) • ρ)), fun A hA => ?_⟩
    simp only [hgφ φ]
    rw [set_eq hh (hφ0 φ) hA (subset_univ _), setIntegral_const]
    rfl
  have key : (P.restrict A).map g = P A • P.map g := by
    have : IsFiniteMeasure (P A • P.map g) := Measure.smul_finite _ (measure_ne_top _ _)
    refine fld_law_ext fun φ => ?_
    obtain ⟨c, hc⟩ := hc φ
    have hcm : AEStronglyMeasurable (fun g : Fld U => cis (g φ)) ((P.restrict A).map g) :=
      (measurable_cis.comp (measurable_eval φ)).aestronglyMeasurable
    have hcm' : AEStronglyMeasurable (fun g : Fld U => cis (g φ)) (P.map g) :=
      (measurable_cis.comp (measurable_eval φ)).aestronglyMeasurable
    rw [integral_map hgm.restrict hcm, integral_smul_measure, integral_map hgm hcm', hc A hA]
    have h1 := hc univ MeasurableSet.univ
    rw [Measure.restrict_univ, probReal_univ, one_smul] at h1
    rw [h1]
    first | done | rfl
  have h2 := congrArg (fun μ => μ B) key
  simp only [Measure.smul_apply, smul_eq_mul] at h2
  rw [← h2, Measure.map_apply_of_aemeasurable hgm.restrict hB, Measure.restrict_apply₀' hA'.nullMeasurableSet, inter_comm]

end MoT.S08I
