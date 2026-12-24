import IGBlueprint.Lib.PrintedR4AChain3
import InteractingSLE.Spec.Coupling.ResampleProjBridge

/-!
The coupling of the drive and the field, over the facts `CfFacts`. Copied, with the hypotheses changed,
from `InteractingSLE.Spec.Coupling.ResampleProjBridge` (`finiteFamilyProjStatement`),
`Assembly11B` (`exists_safeFamilyLoc`) and `Assembly11BProvider` (`exists_locCoupling_of_evolution`).
-/

set_option autoImplicit false

noncomputable section

open scoped Classical NNReal ENNReal RealInnerProductSpace

namespace IGBlueprint.PrintedIV.R4A

open InteractingSLE InteractingSLE.Coupling
open MeasureTheory ProbabilityTheory Set Filter Topology TopologicalSpace LQGMetric QuantumZipper
open GFF Ito LocalSets

universe v

variable {Ω : Type v} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ} {κ : ℝ}
  {W : ℝ≥0 → Ω → ℝ} {ζ : Ω → ℝ≥0∞} {u : Ω → ℝ≥0 → ℂ → ℝ} {u₀ : ℂ → ℝ}

theorem cfFinite_s (hF : CfFacts κ P 𝓕 W ζ u u₀) (hκ : 0 < κ) {ι : Type} [Countable ι]
    (U K : ι → Set ℂ) (hUo : ∀ i, IsOpen (U i))
    (hK : ∀ i, IsCompact (K i) ∧ K i ⊆ H ∧ U i ⊆ K i) (s : ι → Ω → ℝ≥0)
    (hs : ∀ i, IsStoppingTime (usualAugmentation 𝓕 P) fun ω => (s i ω : WithTop ℝ≥0))
    (hsK : ∀ i, ∀ᵐ ω ∂P, (s i ω : ℝ≥0∞) < ζ ω ∧
      Disjoint (K i) (fwdHull (fun r : ℝ => W r.toNNReal ω) (s i ω))) (F : Finset ι) :
    ∃ μ : Measure (Ω × DistOn upperHalfPlaneOpens), IsProbabilityMeasure μ ∧ μ.map Prod.fst = P ∧
      μ.map Prod.snd = fieldLaw0 u₀ ∧ ∀ i ∈ F, IsSampledCoupling κ W u P (U i) (hs i) μ ∧
        IsProjIndepCoupling ⟨U i, hUo i⟩ (hs i) μ := by
  classical
  have := hF.prob
  have hUH : ∀ i, U i ⊆ H := fun i => (hK i).2.2.trans (hK i).2.1
  have hsU : ∀ i, ∀ᵐ ω ∂P, (s i ω : ℝ≥0∞) < ζ ω ∧
      Disjoint (U i) (fwdHull (fun r : ℝ => W r.toNNReal ω) (s i ω)) := fun i =>
    (hsK i).mono fun ω h => ⟨h.1, h.2.mono_left (hK i).2.2⟩
  have hcoupling : ∀ η : Kernel Ω (DistOn upperHalfPlaneOpens), IsMarkovKernel η →
      (∀ S, MeasurableSet S → ∫⁻ ω, η ω S ∂P = fieldLaw0 u₀ S) →
      IsProbabilityMeasure (P ⊗ₘ η) ∧ (P ⊗ₘ η).map Prod.fst = P ∧
        (P ⊗ₘ η).map Prod.snd = fieldLaw0 u₀ := by
    intro η hη hmarg
    refine ⟨inferInstance, Measure.fst_compProd P η, Measure.ext fun S hS => ?_⟩
    rw [Measure.map_apply measurable_snd hS, show (Prod.snd ⁻¹' S : Set (Ω × _)) = univ ×ˢ S by
      ext; simp, Measure.compProd_apply_prod MeasurableSet.univ hS, Measure.restrict_univ, hmarg S hS]
  have hsampled : ∀ (η : Kernel Ω (DistOn upperHalfPlaneOpens)), IsMarkovKernel η → ∀ i,
      (∀ ψ : TestOn upperHalfPlaneOpens, tsupport ψ ⊆ U i → ∀ A,
        MeasurableSet[(hs i).measurableSpace] A →
          ∫ ω in A, ∫ g, Complex.exp (Complex.I * (g ψ : ℂ)) ∂(η ω) ∂P =
            ∫ ω in A, cfAt κ W u ψ 1 (s i) ω ∂P) →
      IsSampledCoupling κ W u P (U i) (hs i) (P ⊗ₘ η) := by
    intro η hη i h ψ hψ A hA
    have hA' : MeasurableSet A := (hs i).measurableSpace_le A hA
    have hmeas : Measurable fun g : DistOn upperHalfPlaneOpens =>
        Complex.exp (Complex.I * (g ψ : ℂ)) := measurable_exp_I_mul (measurable_distOn_apply ψ)
    rw [show (Prod.fst ⁻¹' A : Set (Ω × DistOn upperHalfPlaneOpens)) = A ×ˢ univ by ext; simp,
      Measure.setIntegral_compProd hA' MeasurableSet.univ]
    · simp only [Measure.restrict_univ]
      exact h ψ hψ A hA
    · exact (Integrable.of_bound (hmeas.comp measurable_snd).aestronglyMeasurable 1
        (Eventually.of_forall fun p => (Complex.norm_exp_I_mul_ofReal _).le)).integrableOn
  have hprojc : ∀ (η : Kernel Ω (DistOn upperHalfPlaneOpens)), IsMarkovKernel η → ∀ i,
      (∀ A, MeasurableSet[(hs i).measurableSpace] A →
        IsProjIndepMeasure ⟨U i, hUo i⟩ (secMeas P A η)) →
      IsProjIndepCoupling ⟨U i, hUo i⟩ (hs i) (P ⊗ₘ η) := by
    intro η hη i h f Ξ A hA
    have hA' : MeasurableSet A := (hs i).measurableSpace_le A hA
    have hb : ∀ (Ψ : TestOn upperHalfPlaneOpens) (x : DistOn upperHalfPlaneOpens),
        ‖Complex.exp (Complex.I * (x Ψ : ℂ))‖ ≤ 1 := fun Ψ x => (Complex.norm_exp_I_mul_ofReal _).le
    rw [setIntegral_fst_preimage_eq_integral_secMeas hA'
        (measurable_exp_I_mul (measurable_distOn_apply _)) (hb _),
      setIntegral_fst_preimage_eq_integral_secMeas hA'
        (measurable_exp_I_mul (measurable_distOn_apply _)) (hb _)]
    exact h A hA f Ξ
  rcases F.eq_empty_or_nonempty with rfl | hFne
  · set η : Kernel Ω (DistOn upperHalfPlaneOpens) := Kernel.const Ω (fieldLaw0 u₀)
    obtain ⟨h1, h2, h3⟩ := hcoupling η inferInstance fun S _ => by
      simp [η, Kernel.const_apply, lintegral_const, measure_univ]
    exact ⟨P ⊗ₘ η, h1, h2, h3, fun i hi => absurd hi (Finset.notMem_empty i)⟩
  · have : Nonempty F := hFne.coe_sort
    obtain ⟨η, hηM, hmarg, hpair, hproj⟩ := exists_finiteFamilyKernelProj_s hF hκ
      (ι := F) (fun j => ⟨U j, hUo j⟩) (fun j => hUH j) (fun j => s j) (fun j => hs j)
      (fun j => hsU j)
    obtain ⟨h1, h2, h3⟩ := hcoupling η hηM hmarg
    exact ⟨P ⊗ₘ η, h1, h2, h3, fun i hi =>
      ⟨hsampled η hηM i (hpair ⟨i, hi⟩), hprojc η hηM i (hproj ⟨i, hi⟩)⟩⟩

theorem exists_safeFamilyLoc_s (hF : CfFacts κ P 𝓕 W ζ u u₀)
    {T : ℕ → Ω → ℝ≥0} (hT : IsAnnouncingSeq (usualAugmentation 𝓕 P) P ζ T) :
    ∃ s : RatBallSet × ℕ → Ω → ℝ≥0,
      (∀ i, IsStoppingTime (usualAugmentation 𝓕 P) fun ω => (s i ω : WithTop ℝ≥0)) ∧
      (∀ i, ∀ᵐ ω ∂P, (s i ω : ℝ≥0∞) < ζ ω ∧
        Disjoint (ballsK i.1.1) (fwdHull (fun r : ℝ => W r.toNNReal ω) (s i ω))) ∧
      ∀ᵐ ω ∂P, ∀ t : ℝ≥0, (t : ℝ≥0∞) < ζ ω → ∀ K : Set ℂ, IsCompact K → K ⊆ H →
        Disjoint K (fwdHull (fun r : ℝ => W r.toNNReal ω) t) → ∀ O : Set ℂ, IsOpen O → K ⊆ O →
          ∃ i, K ⊆ ballsU i.1.1 ∧ ballsK i.1.1 ⊆ O ∧ t ≤ s i ω := by
  obtain ⟨hTst, hTm, hTζ, hTex⟩ := hT
  have hseq : ∀ F : RatBallSet, ∃ ρ : ℕ → Ω → ℝ≥0,
      (∀ n, IsStoppingTime (usualAugmentation 𝓕 P) fun ω => (ρ n ω : WithTop ℝ≥0)) ∧
      (∀ n : ℕ, ∀ᵐ ω ∂P, ∃ δ, IsSafeAt (ballsK F.1) δ n (T n ω) (ζ ω) (W · ω) (ρ n ω)) ∧
      ∀ᵐ ω ∂P, ∀ (j : ℕ) (t : ℝ≥0), t ≤ T j ω →
        (∀ z ∈ ballsK F.1, ∃ u, IsForwardSol (rpath (W · ω)) z t u) → ∀ᶠ n in atTop, t ≤ ρ n ω := by
    intro F
    obtain ⟨m, hm, hKm⟩ := exists_pos_le_im_of_isCompact (isCompact_ballsK F.1) F.2
    obtain ⟨ρ, h1, -, -, h4, h5⟩ := exists_safeSeq_of_adapted (𝓗 := 𝓕) hF.adapted hF.path (isCompact_ballsK F.1)
      F.2 hm hKm hTst hTm hTζ
    exact ⟨ρ, h1, fun n => (h4 n).mono fun ω h => ⟨_, h⟩, h5⟩
  choose ρ hρst hρsafe hρex using hseq
  refine ⟨fun i => ρ i.1 i.2, fun i => hρst i.1 i.2, fun i => ?_, ?_⟩
  · filter_upwards [hρsafe i.1 i.2, hF.path] with ω hS hP
    obtain ⟨δ, hS⟩ := hS
    exact ⟨hS.1, Set.disjoint_left.2 fun z hz =>
      notMem_fwdHull_of_alive hP.1 hS.1 (i.1.2 hz) (hS.2.2.2 z hz).1⟩
  · filter_upwards [ae_all_iff.2 hρex, hTex, hF.path] with ω hex hTω hP
    intro t ht K hK hKH hdis O hO hKO
    have hwt := continuousOn_rpath hP.1 ht
    set O' : Set ℂ := O ∩ (H \ fwdHull (clampDrv (rpath (W · ω)) t) t) with hO'_def
    have hO' : IsOpen O' := hO.inter
      (FwdHolo.isOpen_compl_fwdHull (continuous_clampDrv t.coe_nonneg hwt) t.coe_nonneg)
    have hKO' : K ⊆ O' := fun z hz => ⟨hKO hz,
      mem_diff_fwdHull_clampDrv t.coe_nonneg hwt (hKH hz)
        (exists_isForwardSol_of_mem t.coe_nonneg ⟨hKH hz, fun h' => hdis.ne_of_mem hz h' rfl⟩)⟩
    obtain ⟨F₀, hKF, hFO⟩ := exists_rationalBalls hK hO' hKO'
    set F : RatBallSet := ⟨F₀, hFO.trans (inter_subset_right.trans sdiff_subset)⟩
    have halive : ∀ z ∈ ballsK F.1, ∃ u, IsForwardSol (rpath (W · ω)) z t u := fun z hz => by
      obtain ⟨u, hu⟩ := exists_isForwardSol_of_mem t.coe_nonneg (hFO hz).2
      exact ⟨u, (isForwardSol_iff_of_eqOn (clampDrv_eqOn (W := rpath (W · ω))) u).1 hu⟩
    obtain ⟨j, hj⟩ := hTω t ht
    obtain ⟨n, hn⟩ := (hex F j t hj halive).exists
    exact ⟨(F, n), hKF, hFO.trans inter_subset_left, hn⟩

/-- The coupling on `Ω × 𝒟'(ℍ)`, sampled and projection independent along a countable family of
stops which exhausts every compact set off the hull. -/
theorem exists_cfCoupling_s (hF : CfFacts κ P 𝓕 W ζ u u₀) (hκ : 0 < κ)
    {Y : Type*} [MeasurableSpace Y] [StandardBorelSpace Y] {G : Ω → Y} (hG : Measurable G)
    (hgen : ∀ t, IsAeGen P G (usualAugmentation 𝓕 P t))
    (hann : (∃ T, IsAnnouncingSeq (usualAugmentation 𝓕 P) P ζ T) ∨ ∀ᵐ ω ∂P, ζ ω = 0) :
    ∃ μ : Measure (Ω × DistOn upperHalfPlaneOpens), IsProbabilityMeasure μ ∧ μ.map Prod.fst = P ∧
      μ.map Prod.snd = fieldLaw0 u₀ ∧
      ∃ (ι : Type) (_ : Countable ι) (U : ι → Set ℂ) (hUo : ∀ i, IsOpen (U i)) (s : ι → Ω → ℝ≥0)
        (hs : ∀ i, IsStoppingTime (usualAugmentation 𝓕 P) fun ω => (s i ω : WithTop ℝ≥0)),
        (∀ i, U i ⊆ H) ∧
        (∀ i, ∀ᵐ ω ∂P, (s i ω : ℝ≥0∞) < ζ ω ∧
          Disjoint (U i) (fwdHull (fun r : ℝ => W r.toNNReal ω) (s i ω))) ∧
        (∀ᵐ ω ∂P, ∀ t : ℝ≥0, (t : ℝ≥0∞) < ζ ω → ∀ K : Set ℂ, IsCompact K → K ⊆ H →
          Disjoint K (fwdHull (fun r : ℝ => W r.toNNReal ω) t) → ∀ O : Set ℂ, IsOpen O → K ⊆ O →
            ∃ i, K ⊆ U i ∧ U i ⊆ O ∧ t ≤ s i ω) ∧
        (∀ i, IsSampledCoupling κ W u P (U i) (hs i) μ) ∧
        ∀ i, IsProjIndepCoupling ⟨U i, hUo i⟩ (hs i) μ := by
  have := hF.prob
  rcases hann with ⟨T, hT⟩ | hζ0
  · obtain ⟨s, hs, hsafe, hexh⟩ := exists_safeFamilyLoc_s hF hT
    set U : RatBallSet × ℕ → Set ℂ := fun i => ballsU i.1.1 with hU
    have hUo : ∀ i, IsOpen (U i) := fun i => isOpen_ballsU _
    have hUH : ∀ i, U i ⊆ H := fun i => (ballsU_subset_ballsK _).trans i.1.2
    have hsafeU : ∀ i, ∀ᵐ ω ∂P, (s i ω : ℝ≥0∞) < ζ ω ∧
        Disjoint (U i) (fwdHull (fun r : ℝ => W r.toNNReal ω) (s i ω)) := fun i =>
      (hsafe i).mono fun ω h => ⟨h.1, h.2.mono_left (ballsU_subset_ballsK _)⟩
    have hK : ∀ i : RatBallSet × ℕ,
        IsCompact (ballsK i.1.1) ∧ ballsK i.1.1 ⊆ H ∧ U i ⊆ ballsK i.1.1 :=
      fun i => ⟨isCompact_ballsK _, i.1.2, ballsU_subset_ballsK _⟩
    have : IsProbabilityMeasure (fieldLaw0 u₀) := by
      obtain ⟨μ, hμ, -, h2, -⟩ := cfFinite_s hF hκ U (fun i => ballsK i.1.1) hUo hK s hs hsafe ∅
      rw [← h2]
      exact (Measure.isProbabilityMeasure_map_iff measurable_snd.aemeasurable).2 inferInstance
    obtain ⟨μ, hμp, hμ1, hμ2, hμs⟩ := exists_projCoupling_of_finite κ W u hG U hUo s hs
      (fun i => IsAeGen.stopped hgen (hs i)) (fieldLaw0 u₀)
      (cfFinite_s hF hκ U (fun i => ballsK i.1.1) hUo hK s hs hsafe)
    refine ⟨μ, hμp, hμ1, hμ2, _, inferInstance, U, hUo, s, hs, hUH, hsafeU, ?_,
      fun i => (hμs i).1, fun i => (hμs i).2⟩
    exact hexh.mono fun ω h t ht K hK hKH hdis O hO hKO => by
      obtain ⟨i, h1, h2, h3⟩ := h t ht K hK hKH hdis O hO hKO
      exact ⟨i, h1, (ballsU_subset_ballsK _).trans h2, h3⟩
  · set U0 : Empty → Set ℂ := fun i => i.elim
    set s0 : Empty → Ω → ℝ≥0 := fun i => i.elim
    have hs0 : ∀ i, IsStoppingTime (usualAugmentation 𝓕 P) fun ω => (s0 i ω : WithTop ℝ≥0) :=
      fun i => i.elim
    have hU0o : ∀ i, IsOpen (U0 i) := fun i => i.elim
    obtain ⟨μ, hμp, hμ1, hμ2, -⟩ :=
      cfFinite_s hF hκ U0 U0 hU0o (fun i => i.elim) s0 hs0 (fun i => i.elim) ∅
    refine ⟨μ, hμp, hμ1, hμ2, Empty, inferInstance, U0, hU0o, s0, hs0, fun i => i.elim,
      fun i => i.elim, ?_, fun i => i.elim, fun i => i.elim⟩
    filter_upwards [hζ0] with ω h t ht
    rw [h] at ht
    exact absurd ht not_lt_zero

end IGBlueprint.PrintedIV.R4A
