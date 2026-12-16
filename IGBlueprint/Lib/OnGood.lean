import InteractingSLE.Stochastic.LocalTime.Bridge
import InteractingSLE.Frozen.Spec.IsIntegratedSLEEvolution

/-!
# Restricting a probability space to a full-measure good set

For a measurable set `G` of full `P`-measure, the subtype `G` carries the probability measure
`onG P G = P.comap Subtype.val` and the trace filtration `filt 𝓕 G`. Processes are composed with
`Subtype.val`. On the subtype every point is good, which turns almost-sure pathwise hypotheses into
hypotheses for every point.

* `map_val`, `onG_preimage`, `isProbabilityMeasure_onG`, `ae_onG_iff` (almost-sure statements
  in both directions);
* `exists_good`: a measurable full-measure set inside an almost-sure event;
* transfers: measurability, `Adapted`, `StronglyAdapted`, `IsStoppingTime`, `AdaptedBefore`,
  `Indep`, `HasLaw`, `IsPreBrownianReal`, `IsBrownianReal`, `IsFilteredPreBrownian`,
  `IsFilteredBrownianReal`, `IsIntegratedSLEEvolution`.

No global instances: `isProbabilityMeasure_onG` is a theorem, to be installed with `haveI`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.OnGood

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

/-- The probability measure restricted to the subtype `G`. -/
def onG (P : Measure Ω) (G : Set Ω) : Measure G := P.comap Subtype.val

/-- The filtration traced on `G`. -/
def filt (𝓕 : Filtration ℝ≥0 mΩ) (G : Set Ω) :
    Filtration ℝ≥0 (inferInstance : MeasurableSpace G) where
  seq t := (𝓕 t).comap Subtype.val
  mono' _ _ hst := MeasurableSpace.comap_mono (𝓕.mono hst)
  le' t := MeasurableSpace.comap_mono (𝓕.le t)

/-- A measurable full-measure set inside an almost-sure event. -/
theorem exists_good {P : Measure Ω} {p : Ω → Prop} (h : ∀ᵐ ω ∂P, p ω) :
    ∃ G : Set Ω, MeasurableSet G ∧ (∀ᵐ ω ∂P, ω ∈ G) ∧ ∀ ω ∈ G, p ω := by
  obtain ⟨N, hsub, hN, hN0⟩ := exists_measurable_superset_of_null (MeasureTheory.ae_iff.1 h)
  refine ⟨Nᶜ, hN.compl, measure_eq_zero_iff_ae_notMem.1 hN0, fun ω hω => ?_⟩
  by_contra hp
  exact hω (hsub hp)

section Measurability

variable {G : Set Ω} {𝓕 : Filtration ℝ≥0 mΩ}

theorem measurableSet_filt {t : ℝ≥0} {A : Set Ω} (hA : MeasurableSet[𝓕 t] A) :
    MeasurableSet[filt 𝓕 G t] (Subtype.val ⁻¹' A) :=
  ⟨A, hA, rfl⟩

theorem measurable_filt {β : Type*} [MeasurableSpace β] {f : Ω → β} {t : ℝ≥0}
    (hf : Measurable[𝓕 t] f) : Measurable[filt 𝓕 G t] (fun x : G => f x.1) :=
  fun _ hs => ⟨_, hf hs, rfl⟩

theorem adapted_filt {X : ℝ≥0 → Ω → ℝ} (h : Adapted 𝓕 X) :
    Adapted (filt 𝓕 G) (fun t (x : G) => X t x.1) :=
  fun t => measurable_filt (h t)

theorem stronglyAdapted_filt {X : ℝ≥0 → Ω → ℝ} (h : StronglyAdapted 𝓕 X) :
    StronglyAdapted (filt 𝓕 G) (fun t (x : G) => X t x.1) :=
  fun t => (measurable_filt (G := G) (h t).measurable).stronglyMeasurable

theorem isStoppingTime_filt {τ : Ω → WithTop ℝ≥0} (h : IsStoppingTime 𝓕 τ) :
    IsStoppingTime (filt 𝓕 G) (fun x : G => τ x.1) :=
  fun t => measurableSet_filt (h t)

theorem adaptedBefore_filt {ζ : Ω → ℝ≥0∞} {X : ℝ≥0 → Ω → ℝ}
    (h : InteractingSLE.AdaptedBefore 𝓕 ζ X) :
    InteractingSLE.AdaptedBefore (filt 𝓕 G) (fun x : G => ζ x.1) (fun t (x : G) => X t x.1) :=
  fun t A hA => measurableSet_filt (h t A hA)

end Measurability

section Good

variable {P : Measure Ω} {G : Set Ω} (hG : MeasurableSet G) (hP : ∀ᵐ ω ∂P, ω ∈ G)
include hG hP

theorem map_val : (onG P G).map Subtype.val = P := by
  rw [onG, (MeasurableEmbedding.subtype_coe hG).map_comap, Subtype.range_coe]
  exact Measure.restrict_eq_self_of_ae_mem hP

theorem onG_preimage {A : Set Ω} (hA : MeasurableSet A) :
    onG P G (Subtype.val ⁻¹' A) = P A := by
  rw [← Measure.map_apply measurable_subtype_coe hA, map_val hG hP]

theorem isProbabilityMeasure_onG [IsProbabilityMeasure P] : IsProbabilityMeasure (onG P G) := by
  have h := onG_preimage hG hP MeasurableSet.univ
  rw [preimage_univ] at h
  exact ⟨by rw [h, measure_univ]⟩

/-- Almost-sure statements on `G` and on `Ω` agree. -/
theorem ae_onG_iff {p : Ω → Prop} : (∀ᵐ x ∂onG P G, p x.1) ↔ ∀ᵐ ω ∂P, p ω := by
  conv_rhs => rw [← map_val hG hP]
  exact ((MeasurableEmbedding.subtype_coe hG).ae_map_iff).symm

theorem indep_onG {m₁ m₂ : MeasurableSpace Ω} (h₁ : m₁ ≤ mΩ) (h₂ : m₂ ≤ mΩ)
    (h : Indep m₁ m₂ P) :
    Indep (m₁.comap Subtype.val) (m₂.comap Subtype.val) (onG P G) := by
  rw [Indep_iff] at h ⊢
  rintro _ _ ⟨A, hA, rfl⟩ ⟨B, hB, rfl⟩
  rw [← preimage_inter, onG_preimage hG hP ((h₁ _ hA).inter (h₂ _ hB)),
    onG_preimage hG hP (h₁ _ hA), onG_preimage hG hP (h₂ _ hB)]
  exact h A B hA hB

theorem hasLaw_onG {β : Type*} [MeasurableSpace β] {f : Ω → β} {μ : Measure β}
    (h : HasLaw f μ P) : HasLaw (fun x : G => f x.1) μ (onG P G) := by
  have h1 := h.aemeasurable
  rw [← map_val hG hP] at h1
  have e := AEMeasurable.map_map_of_aemeasurable h1 measurable_subtype_coe.aemeasurable
  rw [map_val hG hP] at e
  refine ⟨h1.comp_measurable measurable_subtype_coe, ?_⟩
  calc (onG P G).map (fun x : G => f x.1) = (onG P G).map (f ∘ Subtype.val) := rfl
    _ = P.map f := e.symm
    _ = μ := h.map_eq

theorem isPreBrownianReal_onG {X : ℝ≥0 → Ω → ℝ} (h : IsPreBrownianReal X P) :
    IsPreBrownianReal (fun t (x : G) => X t x.1) (onG P G) :=
  ⟨fun I => hasLaw_onG hG hP (h.hasLaw I)⟩

theorem isBrownianReal_onG {X : ℝ≥0 → Ω → ℝ} (h : IsBrownianReal X P) :
    IsBrownianReal (fun t (x : G) => X t x.1) (onG P G) :=
  ⟨isPreBrownianReal_onG hG hP h.toIsPreBrownianReal,
    (ae_onG_iff hG hP (p := fun ω => Continuous (X · ω))).2 h.cont⟩

theorem isFilteredPreBrownian_onG {𝓕 : Filtration ℝ≥0 mΩ} {X : ℝ≥0 → Ω → ℝ}
    (h : IsFilteredPreBrownian X 𝓕 P) :
    IsFilteredPreBrownian (fun t (x : G) => X t x.1) (filt 𝓕 G) (onG P G) where
  toIsPreBrownianReal := isPreBrownianReal_onG hG hP h.toIsPreBrownianReal
  stronglyAdapted := stronglyAdapted_filt h.stronglyAdapted
  indep s t hst := by
    have hm : Measurable (X t - X s) :=
      ((h.stronglyAdapted t).measurable.mono (𝓕.le t) le_rfl).sub
        ((h.stronglyAdapted s).measurable.mono (𝓕.le s) le_rfl)
    have h' := indep_onG hG hP hm.comap_le (𝓕.le s) (h.indep s t hst)
    rw [MeasurableSpace.comap_comp] at h'
    exact h'

theorem isFilteredBrownianReal_onG {𝓕 : Filtration ℝ≥0 mΩ} {X : ℝ≥0 → Ω → ℝ}
    (h : InteractingSLE.IsFilteredBrownianReal 𝓕 X P) :
    InteractingSLE.IsFilteredBrownianReal (filt 𝓕 G) (fun t (x : G) => X t x.1) (onG P G) := by
  refine ⟨isBrownianReal_onG hG hP h.1, adapted_filt h.2.1, fun s t hst => ?_⟩
  have hm : Measurable (fun ω => X t ω - X s ω) :=
    ((h.2.1 t).mono (𝓕.le t) le_rfl).sub ((h.2.1 s).mono (𝓕.le s) le_rfl)
  have h' := indep_onG hG hP hm.comap_le (𝓕.le s) (h.2.2 s t hst)
  rw [MeasurableSpace.comap_comp] at h'
  exact h'

/-- **An integrated evolution restricted to a full-measure set.** -/
theorem evolution_onG {a : ℝ} {nL nR : ℕ} {xL : Fin nL → ℝ} {xR : Fin nR → ℝ}
    {ρL : Fin nL → ℝ} {ρR : Fin nR → ℝ} {𝓕 : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ}
    {VL : Fin nL → ℝ≥0 → Ω → ℝ} {VR : Fin nR → ℝ≥0 → Ω → ℝ} {B : ℝ≥0 → Ω → ℝ}
    {ζ : Ω → ℝ≥0∞}
    (hE : InteractingSLE.IsIntegratedSLEEvolution a xL xR ρL ρR P 𝓕 W VL VR B ζ) :
    InteractingSLE.IsIntegratedSLEEvolution a xL xR ρL ρR (onG P G) (filt 𝓕 G)
      (fun t (x : G) => W t x.1) (fun i t (x : G) => VL i t x.1) (fun i t (x : G) => VR i t x.1)
      (fun t (x : G) => B t x.1) (fun x : G => ζ x.1) :=
  ⟨isFilteredBrownianReal_onG hG hP hE.1, adaptedBefore_filt hE.2.1,
    fun i => adaptedBefore_filt (hE.2.2.1 i), fun i => adaptedBefore_filt (hE.2.2.2.1 i),
    (ae_onG_iff hG hP (p := fun ω => InteractingSLE.IsIntegratedSLEPath a xL xR ρL ρR
      (fun t => W t ω) (fun i t => VL i t ω) (fun i t => VR i t ω) (fun t => B t ω) (ζ ω))).2
      hE.2.2.2.2⟩

end Good

end IGBlueprint.Lib.OnGood
