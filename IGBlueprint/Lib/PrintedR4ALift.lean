/-
The martingale facts and the drive, read on a product with the law of the first coordinate.
The field of the coupling lives on such a product.
-/
import IGBlueprint.Lib.PrintedR4AChain5
import InteractingSLE.Spec.Exist.TransferFilt
import InteractingSLE.Spec.Coupling.CompactTransfer

namespace IGBlueprint.PrintedIV.R4A

open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology

open InteractingSLE InteractingSLE.Coupling InteractingSLE.Exist QuantumZipper LQGMetric
  ProbabilityTheory

variable {Ω Y : Type*} {mΩ : MeasurableSpace Ω} {mY : MeasurableSpace Y}

/-- An almost sure property of the first coordinate holds almost surely for the first marginal,
with no measurability, when the second space is standard Borel. -/
theorem ae_fst_of_ae [StandardBorelSpace Y] [Nonempty Y] {μ : Measure (Ω × Y)}
    [IsFiniteMeasure μ] {P : Measure Ω} (hμ : μ.map Prod.fst = P) {Q : Ω → Prop}
    (h : ∀ᵐ p ∂μ, Q p.1) : ∀ᵐ ω ∂P, Q ω := by
  have hfst : μ.fst = P := hμ
  set N : Set (Ω × Y) := toMeasurable μ {p | ¬ Q p.1} with hN
  have hNm : MeasurableSet N := measurableSet_toMeasurable _ _
  have hN0 : μ N = 0 := by
    rw [hN, measure_toMeasurable]
    exact ae_iff.1 h
  have hdis : (μ.fst ⊗ₘ μ.condKernel) N = 0 := by
    rw [μ.disintegrate μ.condKernel]
    exact hN0
  rw [Measure.compProd_apply hNm, lintegral_eq_zero_iff
    (Kernel.measurable_kernel_prodMk_left hNm)] at hdis
  rw [← hfst]
  filter_upwards [hdis] with ω hω
  by_contra hQ
  have huniv : Prod.mk ω ⁻¹' N = univ :=
    eq_univ_of_forall fun y => subset_toMeasurable μ _ (show ¬ Q ω from hQ)
  rw [huniv, Pi.zero_apply, measure_univ] at hω
  exact one_ne_zero hω

variable {nL nR : ℕ} {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ}
  {VL : Fin nL → ℝ≥0 → Ω → ℝ} {VR : Fin nR → ℝ≥0 → Ω → ℝ} {ζ : Ω → ℝ≥0∞}
  {κ : ℝ} {u : Ω → ℝ≥0 → ℂ → ℝ} {u₀ : ℂ → ℝ} {μ : Measure (Ω × Y)}

theorem adaptedBefore_fst {X : ℝ≥0 → Ω → ℝ} (h : AdaptedBefore 𝓕 ζ X) :
    AdaptedBefore (filtrationFst 𝓕 Y) (fun p => ζ p.1) fun t p => X t p.1 := fun t A hA =>
  MeasurableSpace.measurableSet_comap.2 ⟨_, h t A hA, rfl⟩

theorem CfDrive.fst (hμ : μ.map Prod.fst = P) (hD : CfDrive P 𝓕 W VL VR ζ) :
    CfDrive μ (filtrationFst 𝓕 Y) (fun t p => W t p.1) (fun i t p => VL i t p.1)
      (fun i t p => VR i t p.1) fun p => ζ p.1 := by
  refine ⟨adaptedBefore_fst hD.adW, fun i => adaptedBefore_fst (hD.adL i),
    fun i => adaptedBefore_fst (hD.adR i), ?_⟩
  have h := hD.path
  rw [← hμ] at h
  exact ae_of_ae_map measurable_fst.aemeasurable h

theorem CfFacts.fst [StandardBorelSpace Y] [Nonempty Y] [IsProbabilityMeasure μ]
    (hμ : μ.map Prod.fst = P) (hF : CfFacts κ P 𝓕 W ζ u u₀)
    (h0 : ∀ (ψ : TestOn upperHalfPlaneOpens) (θ : ℝ),
      AEStronglyMeasurable (cfAt κ W u ψ θ fun _ => 0) P) :
    CfFacts κ μ (filtrationFst 𝓕 Y) (fun t p => W t p.1) (fun p => ζ p.1) (fun p => u p.1)
      u₀ := by
  have hmp : MeasurePreserving Prod.fst μ P := ⟨measurable_fst, hμ⟩
  -- a stopping time of the product is one of the base
  have key : ∀ {τ' : Ω × Y → ℝ≥0},
      IsStoppingTime (usualAugmentation (filtrationFst 𝓕 Y) μ) (fun p => (τ' p : WithTop ℝ≥0)) →
      ∃ τ : Ω → ℝ≥0, IsStoppingTime (usualAugmentation 𝓕 P) (fun ω => (τ ω : WithTop ℝ≥0)) ∧
        ∀ᵐ p ∂μ, τ' p = τ p.1 := by
    intro τ' hτ'
    obtain ⟨s, hs, h⟩ := exists_isStoppingTime_ae_eq_comp (𝒢 := 𝓕) measurable_fst hμ hτ'
      (Eventually.of_forall fun p => WithTop.coe_ne_top)
    exact ⟨s, hs, h.mono fun p hp => WithTop.coe_eq_coe.1 hp⟩
  have safe : ∀ (ψ : TestOn upperHalfPlaneOpens) {τ' : Ω × Y → ℝ≥0} {τ : Ω → ℝ≥0},
      (∀ᵐ p ∂μ, τ' p = τ p.1) →
      (∀ᵐ p ∂μ, (τ' p : ℝ≥0∞) < ζ p.1 ∧
        Disjoint (tsupport ψ) (fwdHull (fun s : ℝ => W s.toNNReal p.1) (τ' p))) →
      ∀ᵐ ω ∂P, (τ ω : ℝ≥0∞) < ζ ω ∧
        Disjoint (tsupport ψ) (fwdHull (fun s : ℝ => W s.toNNReal ω) (τ ω)) := by
    intro ψ τ' τ he hs
    refine ae_fst_of_ae hμ (Q := fun ω => (τ ω : ℝ≥0∞) < ζ ω ∧
      Disjoint (tsupport ψ) (fwdHull (fun s : ℝ => W s.toNNReal ω) (τ ω))) ?_
    filter_upwards [he, hs] with p h1 h2
    rwa [h1] at h2
  have hcf : ∀ (ψ : TestOn upperHalfPlaneOpens) (θ : ℝ) {τ' : Ω × Y → ℝ≥0} {τ : Ω → ℝ≥0}
      (p : Ω × Y), τ' p = τ p.1 →
      cfAt κ (fun t p => W t p.1) (fun p => u p.1) ψ θ τ' p = cfAt κ W u ψ θ τ p.1 := by
    intro ψ θ τ' τ p h
    show cfAt κ W u ψ θ (fun _ => τ' p) p.1 = cfAt κ W u ψ θ τ p.1
    exact cfAt_congr u θ h
  refine
    { prob := inferInstance
      adapted := adaptedBefore_fst hF.adapted
      path := ?_
      harm := fun p s => hF.harm p.1 s
      harm₀ := hF.harm₀
      meas := ?_
      mart := ?_
      zero := ?_ }
  · have h := hF.path
    rw [← hμ] at h
    exact ae_of_ae_map measurable_fst.aemeasurable h
  · intro ψ τ' hτ' hs θ
    obtain ⟨τ, hτ, he⟩ := key hτ'
    have h := (hF.meas ψ hτ (safe ψ he hs) θ).comp_measurePreserving hmp
    refine h.congr ?_
    filter_upwards [he] with p hp
    exact (hcf ψ θ p hp).symm
  · intro ψ σ' τ' hσ' hτ' hle hs S hS θ
    obtain ⟨σ, hσ, heσ⟩ := key hσ'
    obtain ⟨τ₁, hτ₁, heτ₁⟩ := key hτ'
    set τ : Ω → ℝ≥0 := fun ω => max (σ ω) (τ₁ ω) with hτdef
    have hτ : IsStoppingTime (usualAugmentation 𝓕 P) fun ω => (τ ω : WithTop ℝ≥0) := by
      have e : (fun ω => (τ ω : WithTop ℝ≥0))
          = fun ω => max (σ ω : WithTop ℝ≥0) (τ₁ ω : WithTop ℝ≥0) := by
        funext ω
        exact WithTop.coe_max _ _
      rw [e]
      exact hσ.max hτ₁
    have heτ : ∀ᵐ p ∂μ, τ' p = τ p.1 := by
      filter_upwards [heσ, heτ₁] with p h1 h2
      simp only [hτdef]
      rw [← h1, ← h2, max_eq_right (hle p)]
    obtain ⟨S₀, hS₀, hSS⟩ := exists_stopped_ae_eq_preimage (𝒢 := 𝓕) measurable_fst hμ hσ hσ'
      (heσ.mono fun p hp => WithTop.coe_eq_coe.2 hp) hS
    have hS₀m : MeasurableSet S₀ := hσ.measurableSpace_le _ hS₀
    have hsb := safe ψ heτ hs
    have hsbσ : ∀ᵐ ω ∂P, (σ ω : ℝ≥0∞) < ζ ω ∧
        Disjoint (tsupport ψ) (fwdHull (fun s : ℝ => W s.toNNReal ω) (σ ω)) := by
      filter_upwards [hsb] with ω h
      have hle' : σ ω ≤ τ ω := le_max_left _ _
      refine ⟨lt_of_le_of_lt (by exact_mod_cast hle') h.1, h.2.mono_right ?_⟩
      exact (fwdHull_mono (W := fun r : ℝ => W r.toNNReal ω)).1 (by exact_mod_cast hle')
    have hm := hF.mart ψ hσ hτ (fun ω => le_max_left _ _) hsb hS₀ θ
    have push : ∀ {ρ' : Ω × Y → ℝ≥0} {ρ : Ω → ℝ≥0}, (∀ᵐ p ∂μ, ρ' p = ρ p.1) →
        AEStronglyMeasurable (cfAt κ W u ψ θ ρ) P →
        ∫ p in S, cfAt κ (fun t p => W t p.1) (fun p => u p.1) ψ θ ρ' p ∂μ
          = ∫ ω in S₀, cfAt κ W u ψ θ ρ ω ∂P := by
      intro ρ' ρ he hm'
      rw [setIntegral_congr_set hSS]
      have e : ∫ p in Prod.fst ⁻¹' S₀, cfAt κ (fun t p => W t p.1) (fun p => u p.1) ψ θ ρ' p ∂μ
          = ∫ p in Prod.fst ⁻¹' S₀, cfAt κ W u ψ θ ρ p.1 ∂μ := by
        refine setIntegral_congr_ae (measurable_fst hS₀m) ?_
        filter_upwards [he] with p hp _
        exact hcf ψ θ p hp
      rw [e, ← hμ]
      rw [← hμ] at hm'
      exact (setIntegral_map hS₀m hm' measurable_fst.aemeasurable).symm
    rw [push heτ (hF.meas ψ hτ hsb θ), push heσ (hF.meas ψ hσ hsbσ θ)]
    exact hm
  · intro ψ θ
    have e : (fun p : Ω × Y => cfAt κ (fun t p => W t p.1) (fun p => u p.1) ψ θ
        (fun _ => 0) p) = fun p => cfAt κ W u ψ θ (fun _ => 0) p.1 := by
      funext p
      exact hcf ψ θ (τ' := fun _ => 0) (τ := fun _ => 0) p rfl
    rw [e, ← hF.zero ψ θ, ← hμ]
    have h := h0 ψ θ
    rw [← hμ] at h
    exact (integral_map measurable_fst.aemeasurable h).symm

end IGBlueprint.PrintedIV.R4A
