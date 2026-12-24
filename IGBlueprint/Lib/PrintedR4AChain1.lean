import IGBlueprint.Lib.PrintedR4AFacts
import InteractingSLE.Spec.Coupling.ProtectedKernel

/-!
# The coupling for a general driving process, 1: the protected kernels

Copied from `InteractingSLE.Spec.Coupling.ProtectedKernel` and `.StopFamily`, with the hypothesis
"the driving process is an integrated `SLE_κ(ρ)` evolution and `u` is the harmonic extension of the
boundary data" replaced by `CfFacts`.
-/

set_option autoImplicit false

noncomputable section

open scoped Classical NNReal ENNReal RealInnerProductSpace

namespace IGBlueprint.PrintedIV.R4A

open InteractingSLE InteractingSLE.Coupling
open Set Filter MeasureTheory ProbabilityTheory Topology QuantumZipper
open LQGMetric GFF Ito

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ}
  {κ : ℝ} {W : ℝ≥0 → Ω → ℝ} {ζ : Ω → ℝ≥0∞} {u : Ω → ℝ≥0 → ℂ → ℝ} {u₀ : ℂ → ℝ}

section Main

variable (hF : CfFacts κ P 𝓕 W ζ u u₀) (hκ : 0 < κ)
include hF hκ

/-- The tested mean and the Green energy at a protected stop are almost everywhere measurable. -/
theorem aemeasurable_mean_energy_of_stoppingTime_s {s : Ω → ℝ≥0}
    (hs : IsStoppingTime (usualAugmentation 𝓕 P) fun ω => (s ω : WithTop ℝ≥0))
    (ψ : TestOn upperHalfPlaneOpens)
    (hsψ : ∀ᵐ ω ∂P, (s ω : ℝ≥0∞) < ζ ω ∧
      Disjoint (tsupport ψ) (fwdHull (fun r : ℝ => W r.toNNReal ω) (s ω))) :
    AEMeasurable (fun ω => ∫ z, couplingMean κ (fun r : ℝ => W r.toNNReal ω) (s ω) (u ω (s ω)) z * ψ z)
        P ∧
      AEMeasurable (fun ω => loewnerGreenEnergy (fun r : ℝ => W r.toNNReal ω) (s ω) ψ) P :=
  aemeasurable_of_aestronglyMeasurable_cexp fun θ =>
    hF.meas ψ hs hsψ θ

/-- **The protected Gaussian kernel `Q_s^V`** (Astra §1, after (1.7)). For a stopping time `s` of the usual
augmentation and an open `V ⊆ ℍ` with `s < ζ` and `V ∩ K_s = ∅` almost surely, there is a Markov kernel
`Q : Ω → 𝒟'(V)` whose characteristic functional is, almost surely, `ψ ↦ exp(i (𝔥_s, ψ) − E_s(ψ)/2)` for every
test function `ψ` on `V`: the law of `(𝔥_s + h̃⁰ ∘ f_s)|_V` given the history. -/
theorem exists_protectedKernel_s {s : Ω → ℝ≥0}
    (hs : IsStoppingTime (usualAugmentation 𝓕 P) fun ω => (s ω : WithTop ℝ≥0))
    {V : TopologicalSpace.Opens ℂ} (hVH : (V : Set ℂ) ⊆ H)
    (hsV : ∀ᵐ ω ∂P, (s ω : ℝ≥0∞) < ζ ω ∧
      Disjoint (V : Set ℂ) (fwdHull (fun r : ℝ => W r.toNNReal ω) (s ω))) :
    ∃ Q : ProbabilityTheory.Kernel Ω (DistOn V), IsMarkovKernel Q ∧
      ∀ᵐ ω ∂P, ∀ ψ : TestOn V,
        ∫ g, Complex.exp (Complex.I * (g ψ : ℂ)) ∂(Q ω) = cfAt κ W u ψ 1 s ω := by
  -- the good event
  have hgood : ∀ᵐ ω ∂P, ((s ω : ℝ≥0∞) < ζ ω ∧
      Disjoint (V : Set ℂ) (fwdHull (fun r : ℝ => W r.toNNReal ω) (s ω))) ∧
      ContinuousOn (rpath (W · ω)) (Icc 0 (s ω : ℝ)) ∧ W 0 ω = 0 := by
    filter_upwards [hsV, hF.path] with ω h hp
    exact ⟨h, continuousOn_rpath hp.1 h.1, hp.2⟩
  -- test functions supported in `V` are protected
  have hsψ : ∀ ψ : TestOn V, ∀ᵐ ω ∂P, (s ω : ℝ≥0∞) < ζ ω ∧
      Disjoint (tsupport (toTestH V ψ)) (fwdHull (fun r : ℝ => W r.toNNReal ω) (s ω)) := fun ψ => by
    filter_upwards [hsV] with ω h
    refine ⟨h.1, h.2.mono_left ?_⟩
    rw [coe_toTestH hVH]
    exact ψ.tsupport_subset
  set D : Ω → TopologicalSpace.Opens ℂ := fun ω => hullDom (W · ω) (s ω) with hD
  set c : Ω → DistOn V := fun ω => meanDist κ (W · ω) (s ω) (u ω (s ω)) V with hc
  -- pointwise identities on the good event
  have hDV : ∀ᵐ ω ∂P, V ≤ D ω ∧ (D ω : Set ℂ) ⊆ H := by
    filter_upwards [hgood] with ω hω
    exact ⟨le_hullDom hω.2.1 hVH hω.1.2, hullDom_subset_H _ _⟩
  have hcψ : ∀ ψ : TestOn V, ∀ᵐ ω ∂P, c ω ψ =
      ∫ z, couplingMean κ (fun r : ℝ => W r.toNNReal ω) (s ω) (u ω (s ω)) z * (toTestH V ψ) z := by
    intro ψ
    filter_upwards [hgood] with ω hω
    rw [coe_toTestH hVH]
    exact meanDist_apply κ hω.2.1 (hF.harm ω (s ω)) hVH hω.1.2 ψ
  have hEψ : ∀ ψ : TestOn V, ∀ᵐ ω ∂P, zeroGFFTestCov (D ω : Set ℂ) ψ ψ =
      loewnerGreenEnergy (fun r : ℝ => W r.toNNReal ω) (s ω) (toTestH V ψ) := by
    intro ψ
    filter_upwards [hgood] with ω hω
    rw [coe_toTestH hVH]
    exact zeroGFFTestCov_hullDom hω.2.1 hω.2.2 hVH hω.1.2 ψ
  -- measurability of the data
  have hcm : ∀ j, AEMeasurable (fun ω => c ω (distGen V j)) P := fun j =>
    (aemeasurable_mean_energy_of_stoppingTime_s hF hκ hs _ (hsψ (distGen V j))).1.congr
      ((hcψ (distGen V j)).mono fun _ h => h.symm)
  have hEm : ∀ ψ : TestOn V, AEMeasurable (fun ω => zeroGFFTestCov (D ω : Set ℂ) ψ ψ) P := fun ψ =>
    (aemeasurable_mean_energy_of_stoppingTime_s hF hκ hs _ (hsψ ψ)).2.congr
      ((hEψ ψ).mono fun _ h => h.symm)
  have hpol : ∀ (ω : Ω), (D ω : Set ℂ) ⊆ H → ∀ a b : TestOn V, V ≤ D ω →
      zeroGFFTestCov (D ω : Set ℂ) a b = (zeroGFFTestCov (D ω : Set ℂ) ⇑(a + b) ⇑(a + b) -
        zeroGFFTestCov (D ω : Set ℂ) a a - zeroGFFTestCov (D ω : Set ℂ) b b) / 2 := by
    intro ω hDH a b _
    have e : ∀ φ ψ : TestOn V, zeroGFFTestCov (D ω : Set ℂ) φ ψ =
        ⟪Thm11Asm.covVec (D ω : Set ℂ) (toTestH V φ), Thm11Asm.covVec (D ω : Set ℂ) (toTestH V ψ)⟫ := by
      intro φ ψ
      rw [← LocalSets.zeroGFFTestCov_eq_inner_covVec (D ω).isOpen hDH, coe_toTestH hVH,
        coe_toTestH hVH]
    rw [e, e, e, e, show toTestH V (a + b) = toTestH V a + toTestH V b from map_add _ a b,
      LocalSets.covVec_add (D ω).isOpen hDH, real_inner_add_add_self]
    ring
  have hcov : ∀ i j, AEMeasurable
      (fun ω => zeroGFFTestCov (D ω : Set ℂ) (distGen V i) (distGen V j)) P := by
    intro i j
    refine (((hEm (distGen V i + distGen V j)).sub (hEm (distGen V i))).sub
      (hEm (distGen V j))).div_const 2 |>.congr ?_
    filter_upwards [hDV] with ω hω
    exact (hpol ω hω.2 _ _ hω.1).symm
  obtain ⟨Q, hQ, hQae⟩ := exists_kernel_ae_eq_gaussLaw P V hVH hDV hcm hcov
  refine ⟨Q, hQ, ?_⟩
  -- the characteristic functional
  have hall : ∀ᵐ ω ∂P, Q ω = gaussLaw V (D ω) (c ω) ∧ (V ≤ D ω ∧ (D ω : Set ℂ) ⊆ H) ∧
      ContinuousOn (rpath (W · ω)) (Icc 0 (s ω : ℝ)) ∧ W 0 ω = 0 ∧
      Disjoint (V : Set ℂ) (fwdHull (fun r : ℝ => W r.toNNReal ω) (s ω)) := by
    filter_upwards [hQae, hDV, hgood] with ω h1 h2 h3
    exact ⟨h1, h2, h3.2.1, h3.2.2, h3.1.2⟩
  filter_upwards [hall] with ω ⟨hQω, hVD, hw, hw0, hdis⟩ ψ
  rw [hQω, integral_cexp_gaussLaw hVD.1 hVD.2, cfAt]
  have h1 : c ω ψ = ∫ z, couplingMean κ (fun r : ℝ => W r.toNNReal ω) (s ω) (u ω (s ω)) z * ψ z :=
    meanDist_apply κ hw (hF.harm ω (s ω)) hVH hdis ψ
  have h2 : zeroGFFTestCov (D ω : Set ℂ) ψ ψ =
      loewnerGreenEnergy (fun r : ℝ => W r.toNNReal ω) (s ω) ψ :=
    zeroGFFTestCov_hullDom hw hw0 hVH hdis ψ
  rw [h1, h2]
  congr 1
  push_cast
  ring

/-- **(1.8) for the protected kernels** (Astra (1.8): `E[Q_T^U | 𝓕_S] = Q_S^U` for protected stops `S ≤ T`). For
stopping times `σ ≤ τ` of the usual augmentation with `V` protected through `τ`, and Markov kernels `Q_σ`, `Q_τ` with
the protected characteristic functionals at `σ` and `τ`, the joint laws `P ⊗ Q_τ` and `P ⊗ Q_σ` agree on every
rectangle `A × B` with `A ∈ 𝓖_σ`. -/
theorem compProd_prod_eq_of_protected_s {σ τ : Ω → ℝ≥0}
    (hσ : IsStoppingTime (usualAugmentation 𝓕 P) fun ω => (σ ω : WithTop ℝ≥0))
    (hτ : IsStoppingTime (usualAugmentation 𝓕 P) fun ω => (τ ω : WithTop ℝ≥0))
    (hστ : ∀ ω, σ ω ≤ τ ω) {V : TopologicalSpace.Opens ℂ} (hVH : (V : Set ℂ) ⊆ H)
    (hτV : ∀ᵐ ω ∂P, (τ ω : ℝ≥0∞) < ζ ω ∧
      Disjoint (V : Set ℂ) (fwdHull (fun r : ℝ => W r.toNNReal ω) (τ ω)))
    {Qσ Qτ : ProbabilityTheory.Kernel Ω (DistOn V)} [IsMarkovKernel Qσ] [IsMarkovKernel Qτ]
    (hQσ : ∀ᵐ ω ∂P, ∀ ψ : TestOn V,
      ∫ g, Complex.exp (Complex.I * (g ψ : ℂ)) ∂(Qσ ω) = cfAt κ W u ψ 1 σ ω)
    (hQτ : ∀ᵐ ω ∂P, ∀ ψ : TestOn V,
      ∫ g, Complex.exp (Complex.I * (g ψ : ℂ)) ∂(Qτ ω) = cfAt κ W u ψ 1 τ ω)
    {A : Set Ω} (hA : MeasurableSet[hσ.measurableSpace] A) {B : Set (DistOn V)}
    (hB : MeasurableSet B) : (P ⊗ₘ Qτ) (A ×ˢ B) = (P ⊗ₘ Qσ) (A ×ˢ B) := by
  have hP : IsProbabilityMeasure P := hF.prob
  have hA' : MeasurableSet A := hσ.measurableSpace_le _ hA
  refine compProd_prod_eq_of_setIntegral_cexp hA' (fun ψ => ?_) hB
  have hτs : ∀ᵐ ω ∂P, (τ ω : ℝ≥0∞) < ζ ω ∧
      Disjoint (tsupport (toTestH V ψ)) (fwdHull (fun s : ℝ => W s.toNNReal ω) (τ ω)) := by
    filter_upwards [hτV] with ω h
    refine ⟨h.1, h.2.mono_left ?_⟩
    rw [coe_toTestH hVH]
    exact ψ.tsupport_subset
  have hmart := hF.mart (toTestH V ψ) hσ hτ hστ hτs hA 1
  rw [coe_toTestH hVH] at hmart
  rw [setIntegral_congr_ae hA' (hQτ.mono fun ω h _ => h ψ),
    setIntegral_congr_ae hA' (hQσ.mono fun ω h _ => h ψ), hmart]

end Main

/-- **The constraint at every stopping time** (Astra §1, "Arbitrary stopping times"). Let `(U_i, s_i)`, `i ∈ ι`
countable, be stops of the usual augmentation with `s_i < ζ` and `U_i ∩ K_{s_i} = ∅` almost surely, at each of which
the field satisfies `IsSampledAt`, and which exhaust avoidance: almost surely, for every `t < ζ` and compact
`K ⊆ ℍ ∖ K_t` there is `i` with `K ⊆ U_i` and `t ≤ s_i`. Then for every stopping time `τ < ζ` of the usual
augmentation, every test function `ψ` and every `A ∈ 𝓖_τ` inside `{supp ψ ∩ K_τ = ∅}`,
`∫_A exp(i (h, ψ)) = ∫_A exp(i (𝔥_τ, ψ) − E_τ(ψ)/2)`. -/
theorem setIntegral_cexp_eq_cfAt_of_family_s
    (hF : CfFacts κ P 𝓕 W ζ u u₀) (hκ : 0 < κ)
    (h : Ω → LQGMetric.DistOn upperHalfPlaneOpens) (hh : ∀ ψ, Measurable fun ω => h ω ψ)
    {ι : Type*} [Countable ι] (U : ι → Set ℂ) (s : ι → Ω → ℝ≥0)
    (hs : ∀ i, IsStoppingTime (usualAugmentation 𝓕 P) fun ω => (s i ω : WithTop ℝ≥0))
    (hsafe : ∀ i, ∀ᵐ ω ∂P, (s i ω : ℝ≥0∞) < ζ ω ∧
      Disjoint (U i) (fwdHull (fun r : ℝ => W r.toNNReal ω) (s i ω)))
    (hsamp : ∀ i, IsSampledAt κ W u P h (U i) (hs i))
    (hexh : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, (t : ℝ≥0∞) < ζ ω → ∀ K : Set ℂ, IsCompact K → K ⊆ H →
      Disjoint K (fwdHull (fun r : ℝ => W r.toNNReal ω) t) → ∃ i, K ⊆ U i ∧ t ≤ s i ω)
    (ψ : LQGMetric.TestOn upperHalfPlaneOpens) {τ : Ω → ℝ≥0}
    (hτ : IsStoppingTime (usualAugmentation 𝓕 P) fun ω => (τ ω : WithTop ℝ≥0))
    (hτζ : ∀ᵐ ω ∂P, (τ ω : ℝ≥0∞) < ζ ω) {A : Set Ω} (hA : MeasurableSet[hτ.measurableSpace] A)
    (hAE : A ⊆ {ω | Disjoint (tsupport ψ) (fwdHull (fun r : ℝ => W r.toNNReal ω) (τ ω))}) :
    ∫ ω in A, Complex.exp (Complex.I * (h ω ψ : ℂ)) ∂P = ∫ ω in A, cfAt κ W u ψ 1 τ ω ∂P := by
  have hP : IsProbabilityMeasure P := hF.prob
  set 𝓖 := usualAugmentation 𝓕 P with h𝓖
  have hpath := hF.path
  have hKH : tsupport (ψ : ℂ → ℝ) ⊆ H := tsupport_subset_H ψ
  have hK : IsCompact (tsupport (ψ : ℂ → ℝ)) := ψ.hasCompactSupport.isCompact
  have hAm : MeasurableSet A := hτ.measurableSpace_le _ hA
  -- the stops at which `ψ` is admissible
  set C : ι → Set Ω := fun i => if tsupport (ψ : ℂ → ℝ) ⊆ U i then A ∩ {ω | τ ω ≤ s i ω} else ∅
    with hC_def
  have hCτ : ∀ i, MeasurableSet[hτ.measurableSpace] (C i) := fun i => by
    by_cases hi : tsupport (ψ : ℂ → ℝ) ⊆ U i
    · simp only [hC_def, hi, ↓reduceIte]
      have h1 := hτ.measurableSet_le_stopping_time (hs i)
      simp only [WithTop.coe_le_coe] at h1
      exact @MeasurableSet.inter Ω hτ.measurableSpace _ _ hA h1
    · simp only [hC_def, hi, ↓reduceIte]; exact @MeasurableSet.empty Ω hτ.measurableSpace
  -- on each piece the identity holds
  have hpiece : ∀ i, ∀ D : Set Ω, MeasurableSet[hτ.measurableSpace] D → D ⊆ C i →
      ∫ ω in D, Complex.exp (Complex.I * (h ω ψ : ℂ)) ∂P = ∫ ω in D, cfAt κ W u ψ 1 τ ω ∂P := by
    intro i D hD hDC
    by_cases hi : tsupport (ψ : ℂ → ℝ) ⊆ U i
    swap
    · have hD0 : D = ∅ := by
        refine Set.subset_empty_iff.1 (hDC.trans ?_)
        simp only [hC_def, hi, ↓reduceIte, subset_refl]
      simp [hD0]
    have hDC' : D ⊆ A ∩ {ω | τ ω ≤ s i ω} := by
      simpa only [hC_def, hi, ↓reduceIte] using hDC
    have hmin : IsStoppingTime 𝓖 fun ω => ((min (τ ω) (s i ω) : ℝ≥0) : WithTop ℝ≥0) := by
      rw [coe_min_fun]; exact hτ.min (hs i)
    have hDmin : MeasurableSet[hmin.measurableSpace] D := by
      have h1 := hτ.measurableSet_inter_le (hs i) D hD
      simp only [WithTop.coe_le_coe] at h1
      have h2 : D ∩ {ω | τ ω ≤ s i ω} = D := inter_eq_left.2 fun ω hω => (hDC' hω).2
      rw [h2] at h1
      exact measurableSet_stopping_congr rfl (coe_min_fun τ (s i)).symm _ hmin h1
    have hDs : MeasurableSet[(hs i).measurableSpace] D :=
      hmin.measurableSpace_mono (hs i) (fun ω => WithTop.coe_le_coe.2 (min_le_right (τ ω) (s i ω)))
        _ hDmin
    have hsψ : ∀ᵐ ω ∂P, (s i ω : ℝ≥0∞) < ζ ω ∧
        Disjoint (tsupport ψ) (fwdHull (fun r : ℝ => W r.toNNReal ω) (s i ω)) := by
      filter_upwards [hsafe i] with ω hω using ⟨hω.1, hω.2.mono_left hi⟩
    have e1 := hsamp i ψ hi D hDs
    have e2 := hF.mart ψ hmin (hs i) (fun ω => min_le_right _ _) hsψ
      hDmin 1
    rw [e1, e2]
    exact setIntegral_congr_fun (hτ.measurableSpace_le _ hD) fun ω hω =>
      cfAt_congr u 1 (min_eq_left (hDC' hω).2)
  -- enumerate the pieces and cut them disjoint
  let _ : Encodable ι := Encodable.ofCountable ι
  set C' : ℕ → Set Ω := fun n => ⋃ b ∈ Encodable.decode₂ ι n, C b with hC'_def
  have hC'τ : ∀ n, MeasurableSet[hτ.measurableSpace] (C' n) := fun n => by
    simp only [hC'_def]
    cases Encodable.decode₂ ι n with
    | none => simp
    | some b => simpa using hCτ b
  have hpiece' : ∀ n, ∀ D : Set Ω, MeasurableSet[hτ.measurableSpace] D → D ⊆ C' n →
      ∫ ω in D, Complex.exp (Complex.I * (h ω ψ : ℂ)) ∂P = ∫ ω in D, cfAt κ W u ψ 1 τ ω ∂P := by
    intro n D hD hDC
    simp only [hC'_def] at hDC
    cases hb : Encodable.decode₂ ι n with
    | none =>
      have hD0 : D = ∅ := by
        refine Set.subset_empty_iff.1 (hDC.trans ?_)
        simp [hb]
      simp [hD0]
    | some b => exact hpiece b D hD (by simpa [hb] using hDC)
  set D : ℕ → Set Ω := disjointed C' with hD_def
  have hDτ : ∀ n, MeasurableSet[hτ.measurableSpace] (D n) := fun n =>
    @MeasurableSet.disjointed Ω hτ.measurableSpace C' hC'τ n
  have hDm : ∀ n, MeasurableSet (D n) := fun n => hτ.measurableSpace_le _ (hDτ n)
  have hUnion : ⋃ n, D n = ⋃ i, C i := by
    rw [hD_def, iUnion_disjointed, hC'_def, Encodable.iUnion_decode₂]
  have hCA : ⋃ i, C i ⊆ A := iUnion_subset fun i => by
    by_cases hi : tsupport (ψ : ℂ → ℝ) ⊆ U i
    · simp only [hC_def, hi, ↓reduceIte]; exact inter_subset_left
    · simp only [hC_def, hi, ↓reduceIte]; exact empty_subset _
  have hAU : A =ᵐ[P] (⋃ n, D n : Set Ω) := by
    rw [hUnion]
    refine (ae_eq_set.2 ⟨?_, ?_⟩)
    · refine measure_mono_null (fun ω hω => ?_) (ae_iff.1 (hexh.and hτζ))
      obtain ⟨hωA, hωC⟩ := hω
      intro hgood
      obtain ⟨i, hi, hle⟩ := hgood.1 (τ ω) hgood.2 _ hK hKH (hAE hωA)
      exact hωC (mem_iUnion.2 ⟨i, by simp only [hC_def, hi, ↓reduceIte]; exact ⟨hωA, hle⟩⟩)
    · rw [sdiff_eq_empty.2 hCA, measure_empty]
  -- integrability
  have hint1 : Integrable (fun ω => Complex.exp (Complex.I * (h ω ψ : ℂ))) P := by
    refine Integrable.of_bound (((by fun_prop : Measurable fun x : ℝ => Complex.exp (Complex.I * x)).comp
      (hh ψ)).aestronglyMeasurable) 1 (Eventually.of_forall fun ω => ?_)
    simp [Complex.norm_exp]
  have hbound : ∀ᵐ ω ∂P.restrict A, ‖cfAt κ W u ψ 1 τ ω‖ ≤ 1 := by
    refine (ae_restrict_iff' hAm).2 ?_
    filter_upwards [hτζ, hpath] with ω hω hP hωA
    exact norm_cfAt_le_one u 1 ψ (continuousOn_rpath hP.1 hω) hP.2 fun z hz =>
      exists_isForwardSol_of_mem (τ ω).coe_nonneg ⟨hKH hz, fun h' => (hAE hωA).ne_of_mem hz h' rfl⟩
  have hmeasD : ∀ n, AEStronglyMeasurable (cfAt κ W u ψ 1 τ) (P.restrict (D n)) := by
    intro n
    have hDC : D n ⊆ C' n := disjointed_subset C' n
    simp only [hC'_def] at hDC
    cases hb : Encodable.decode₂ ι n with
    | none =>
      have hD0 : D n = ∅ := by
        refine Set.subset_empty_iff.1 (hDC.trans ?_)
        simp [hb]
      rw [hD0, Measure.restrict_empty]; exact aestronglyMeasurable_zero_measure _
    | some b =>
      have hDC' : D n ⊆ C b := by simpa [hb] using hDC
      by_cases hi : tsupport (ψ : ℂ → ℝ) ⊆ U b
      swap
      · have hD0 : D n = ∅ := by
          refine Set.subset_empty_iff.1 (hDC'.trans ?_)
          simp only [hC_def, hi, ↓reduceIte, subset_refl]
        rw [hD0, Measure.restrict_empty]; exact aestronglyMeasurable_zero_measure _
      have hDC'' : D n ⊆ A ∩ {ω | τ ω ≤ s b ω} := by
        simpa only [hC_def, hi, ↓reduceIte] using hDC'
      have hmin : IsStoppingTime 𝓖 fun ω => ((min (τ ω) (s b ω) : ℝ≥0) : WithTop ℝ≥0) := by
        rw [coe_min_fun]; exact hτ.min (hs b)
      have hms : ∀ᵐ ω ∂P, ((min (τ ω) (s b ω) : ℝ≥0) : ℝ≥0∞) < ζ ω ∧
          Disjoint (tsupport ψ) (fwdHull (fun r : ℝ => W r.toNNReal ω) (min (τ ω) (s b ω))) := by
        filter_upwards [hsafe b] with ω hω
        refine ⟨lt_of_le_of_lt (by exact_mod_cast min_le_right _ _) hω.1, ?_⟩
        refine (hω.2.mono_left hi).mono_right ?_
        exact (fwdHull_mono (W := fun r : ℝ => W r.toNNReal ω)).1
          (by exact_mod_cast min_le_right (τ ω) (s b ω))
      refine (hF.meas ψ hmin hms 1).restrict.congr ?_
      refine (ae_restrict_iff' (hDm n)).2 (Eventually.of_forall fun ω hω => ?_)
      exact cfAt_congr u 1 (min_eq_left (hDC'' hω).2)
  have hint2 : IntegrableOn (cfAt κ W u ψ 1 τ) (⋃ n, D n) P := by
    have hm : AEStronglyMeasurable (cfAt κ W u ψ 1 τ) (P.restrict (⋃ n, D n)) :=
      aestronglyMeasurable_iUnion_iff.2 hmeasD
    refine Integrable.of_bound hm 1 ?_
    rw [← Measure.restrict_congr_set hAU]
    exact hbound
  rw [setIntegral_congr_set hAU, setIntegral_congr_set hAU,
    integral_iUnion hDm (disjoint_disjointed C') hint1.integrableOn,
    integral_iUnion hDm (disjoint_disjointed C') hint2]
  exact tsum_congr fun n => hpiece' n (D n) (hDτ n) (disjointed_subset C' n)


end IGBlueprint.PrintedIV.R4A
