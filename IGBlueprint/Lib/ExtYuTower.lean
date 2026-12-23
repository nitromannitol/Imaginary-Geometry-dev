import InteractingSLE.Spec.Supplement.KernelTower2
import InteractingSLE.Spec.Restart.DomainMarkovTransfer
import InteractingSLE.Spec.Sec6.Prop61BMarked

/-!
# Conditional laws of the field off a marked local set, as kernels

* `ae_forall_integral_kernel`: the conditional characteristic functional off a marked local set holds under
  the regular conditional law simultaneously for all test functions of all components.
* `ae_forall_setIntegral_kernel`: for almost every `ω₀`, under the conditional law given `m` the integrals
  over all events of a countably generated history are the integrals of the kernel of a larger `m'`.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology TopologicalSpace
open QuantumZipper (H zeroGFFTestCov)
open LQGMetric (DistOn TestOn)
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.ExtYu

open InteractingSLE InteractingSLE.LocalSets InteractingSLE.Restart.DomainMarkov

variable {Ω : Type*} {𝒢 m m' : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] [StandardBorelSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- **Countably many test functions determine the conditional law on every component.** -/
theorem ae_forall_integral_kernel (h𝒢 : 𝒢 ≤ mΩ) {X : Ω → DistOn upperHalfPlaneOpens}
    (hX : Measurable X) {A : Ω → Set ℂ} (hA : ∀ᵐ ω ∂P, IsOpen (H \ A ω)) (M : Ω → DistOn upperHalfPlaneOpens)
    (hcond : ∀ φ : TestOn upperHalfPlaneOpens, ∀ᵐ ω ∂P, ∀ z₀ ∈ H \ A ω,
      tsupport φ ⊆ connectedComponentIn (H \ A ω) z₀ →
      P[fun ω' => Complex.exp (Complex.I * (X ω' φ : ℂ)) | 𝒢] ω =
        Complex.exp (Complex.I * (M ω φ : ℂ)) * ((Real.exp (-(1 / 2) *
          zeroGFFTestCov (connectedComponentIn (H \ A ω) z₀) φ φ) : ℝ) : ℂ)) :
    ∀ᵐ ω ∂P, ∀ z₀ ∈ H \ A ω, ∀ φ : TestOn upperHalfPlaneOpens,
      tsupport φ ⊆ connectedComponentIn (H \ A ω) z₀ →
      ∫ ω', Complex.exp (Complex.I * (X ω' φ : ℂ)) ∂(condExpKernel P 𝒢 ω) =
        Complex.exp (Complex.I * (M ω φ : ℂ)) * ((Real.exp (-(1 / 2) *
          zeroGFFTestCov (connectedComponentIn (H \ A ω) z₀) φ φ) : ℝ) : ℂ) := by
  have hm : ∀ φ : TestOn upperHalfPlaneOpens,
      Measurable fun u : DistOn upperHalfPlaneOpens => Complex.exp (Complex.I * (u φ : ℂ)) := fun φ =>
    GFF.measurable_exp_I_mul (LQGMetric.measurable_distOn_apply φ)
  have hi : ∀ φ : TestOn upperHalfPlaneOpens,
      Integrable (fun ω => Complex.exp (Complex.I * (X ω φ : ℂ))) P := fun φ =>
    GFF.integrable_exp_I_mul ((LQGMetric.measurable_distOn_apply φ).comp hX)
  have hall : ∀ᵐ ω ∂P, ∀ p : RatIdx, ∀ z₀ ∈ H \ A ω,
      tsupport (ratTest upperHalfPlaneOpens p) ⊆ connectedComponentIn (H \ A ω) z₀ →
      ∫ ω', Complex.exp (Complex.I * (X ω' (ratTest upperHalfPlaneOpens p) : ℂ)) ∂(condExpKernel P 𝒢 ω) =
        Complex.exp (Complex.I * (M ω (ratTest upperHalfPlaneOpens p) : ℂ)) * ((Real.exp (-(1 / 2) *
          zeroGFFTestCov (connectedComponentIn (H \ A ω) z₀) (ratTest upperHalfPlaneOpens p)
            (ratTest upperHalfPlaneOpens p)) : ℝ) : ℂ) :=
    ae_all_iff.2 fun p => by
      filter_upwards [hcond (ratTest upperHalfPlaneOpens p),
        condExp_ae_eq_integral_condExpKernel h𝒢 (hi (ratTest upperHalfPlaneOpens p))] with ω h1 h2 z₀ hz₀ hs
      rw [← h1 z₀ hz₀ hs, h2]
  filter_upwards [hall, hA] with ω hω hAω z₀ hz₀ φ hφ
  set C : Set ℂ := connectedComponentIn (H \ A ω) z₀ with hC
  have hCo : IsOpen C := hAω.connectedComponentIn
  have hCH : C ⊆ H := (connectedComponentIn_subset _ _).trans sdiff_subset
  obtain ⟨F, hF, hφF, hFC⟩ := RandomTest.exists_basisUnion φ.hasCompactSupport.isCompact hCo hφ
  set R : Opens ℂ := RandomTest.basisUnion F with hR
  have hle : R ≤ upperHalfPlaneOpens := fun x hx => hCH (hFC hx)
  obtain ⟨μ, hμP, hμ⟩ := RandomTest.exists_gaussExtLaw (U := ⟨C, hCo⟩) hCH (M ω)
  have hμ' : ∀ ψ : TestOn upperHalfPlaneOpens, ∫ u, Complex.exp (Complex.I * (u ψ : ℂ)) ∂μ =
      Complex.exp (Complex.I * (M ω ψ : ℂ)) * ((Real.exp (-(1 / 2) * zeroGFFTestCov C ψ ψ) : ℝ) : ℂ) := by
    intro ψ
    rw [hμ ψ, Complex.ofReal_exp, ← Complex.exp_add]
    congr 1
    push_cast
    ring_nf
    rfl
  set ν : Measure (DistOn upperHalfPlaneOpens) := (condExpKernel P 𝒢 ω).map X with hν
  have hνP : IsProbabilityMeasure ν := inferInstance
  have hνi : ∀ ψ : TestOn upperHalfPlaneOpens, ∫ u, Complex.exp (Complex.I * (u ψ : ℂ)) ∂ν =
      ∫ ω', Complex.exp (Complex.I * (X ω' ψ : ℂ)) ∂(condExpKernel P 𝒢 ω) := fun ψ => by
    rw [hν, integral_map hX.aemeasurable (hm ψ).aestronglyMeasurable]
  have hmap : ∀ (ν : Measure (DistOn upperHalfPlaneOpens)) (ψ : TestOn R),
      ∫ v, Complex.exp (Complex.I * (v ψ : ℂ)) ∂(ν.map (GFF.restrictDist R)) =
        ∫ u, Complex.exp (Complex.I * (u (GFF.testIncl R upperHalfPlaneOpens ψ) : ℂ)) ∂ν := fun ν ψ => by
    rw [integral_map (GFF.measurable_restrictDist R).aemeasurable
      (GFF.measurable_exp_I_mul (LQGMetric.measurable_distOn_apply ψ)).aestronglyMeasurable]
    rfl
  have heq : ν.map (GFF.restrictDist R) = μ.map (GFF.restrictDist R) := by
    refine RandomTest.ext_of_integral_cexp_rat fun s q => ?_
    have hts : tsupport (ratTest upperHalfPlaneOpens ⟨⟨F, hF⟩, ⟨s, q⟩⟩) ⊆ C := by
      simp only [ratTest]
      rw [GFF.coe_testIncl hle]
      exact (TestFunction.tsupport_subset _).trans hFC
    have h1 := hω ⟨⟨F, hF⟩, ⟨s, q⟩⟩ z₀ hz₀ hts
    rw [← hνi, ← hμ'] at h1
    rw [hmap, hmap]
    exact h1
  set TR : TestOn R := ⟨φ, φ.contDiff, φ.hasCompactSupport, hφF⟩ with hTR
  have hTe : GFF.testIncl R upperHalfPlaneOpens TR = φ := by
    ext z
    rw [GFF.coe_testIncl hle]
    rfl
  rw [← hνi, ← hμ', ← hTe, ← hmap, ← hmap, heq]

/-- **The tower identity over all events of a history, for almost every conditional law.** -/
theorem ae_forall_setIntegral_kernel (hm : m ≤ m') (hm' : m' ≤ mΩ) {S : Type*}
    [mS : MeasurableSpace S] [MeasurableSpace.CountablyGenerated S] {Y : Ω → S} (hY : Measurable[m'] Y) :
    ∀ᵐ ω₀ ∂P, ∀ C, MeasurableSet[MeasurableSpace.comap Y mS] C → ∀ f : Ω → ℂ, Measurable f →
      (∀ ω, ‖f ω‖ ≤ 1) → ∫ x in C, f x ∂(condExpKernel P m ω₀) =
        ∫ x in C, (∫ y, f y ∂(condExpKernel P m' x)) ∂(condExpKernel P m ω₀) := by
  obtain ⟨b', hb'c, hbpi, hb'e⟩ := Exist.Param12.exists_countable_isPiSystem_generate S
  obtain ⟨a', ha'c, hapi, ha'e⟩ := Exist.Param12.exists_countable_isPiSystem_generate Ω
  have hbm : ∀ B ∈ b', MeasurableSet B := fun B hB => by rw [hb'e]; exact MeasurableSpace.measurableSet_generateFrom hB
  have ham : ∀ A ∈ a', MeasurableSet A := fun A hA => by
    rw [ha'e]; exact MeasurableSpace.measurableSet_generateFrom hA
  have h1 : ∀ᵐ ω₀ ∂P, ∀ B ∈ insert univ b', ∀ A ∈ insert univ a',
      ∫⁻ x in Y ⁻¹' B, condExpKernel P m' x A ∂(condExpKernel P m ω₀) =
        condExpKernel P m ω₀ (Y ⁻¹' B ∩ A) := by
    refine (ae_ball_iff (hb'c.insert _)).2 fun B hB => (ae_ball_iff (ha'c.insert _)).2 fun A hA => ?_
    refine KernelTower.ae_setLIntegral_condExpKernel_eq hm hm' (hY ?_) ?_
    · rcases hB with rfl | hB
      exacts [MeasurableSet.univ, hbm B hB]
    · rcases hA with rfl | hA
      exacts [MeasurableSet.univ, ham A hA]
  filter_upwards [h1] with ω₀ h0 C hC f hf hf1
  set ν := condExpKernel P m ω₀ with hν
  set K : Kernel Ω Ω := (condExpKernel P m').comap id (measurable_id'' hm') with hK
  have hYm : Measurable Y := hY.mono hm' le_rfl
  have hKm : ∀ A, MeasurableSet A → Measurable fun x => condExpKernel P m' x A := fun A hA =>
    (K.measurable_coe hA)
  -- all events of the history, for `A` in the π-system
  have h2 : ∀ A ∈ insert univ a', ∀ B, MeasurableSet B →
      ∫⁻ x in Y ⁻¹' B, condExpKernel P m' x A ∂ν = ν (Y ⁻¹' B ∩ A) := by
    intro A hA B hB
    have hAm : MeasurableSet A := by
      rcases hA with rfl | hA
      exacts [MeasurableSet.univ, ham A hA]
    have hfin : IsFiniteMeasure (((ν.withDensity fun x => condExpKernel P m' x A)).map Y) := by
      refine ⟨?_⟩
      rw [Measure.map_apply hYm MeasurableSet.univ, preimage_univ, withDensity_apply _ MeasurableSet.univ,
        ← preimage_univ (f := Y), h0 univ (mem_insert _ _) A hA]
      exact measure_lt_top _ _
    have he : ((ν.withDensity fun x => condExpKernel P m' x A)).map Y = (ν.restrict A).map Y := by
      refine ext_of_generate_finite b' hb'e hbpi (fun B hB => ?_) ?_
      · rw [Measure.map_apply hYm (hbm B hB), Measure.map_apply hYm (hbm B hB),
          withDensity_apply _ (hYm (hbm B hB)), Measure.restrict_apply (hYm (hbm B hB))]
        exact h0 B (mem_insert_of_mem _ hB) A hA
      · rw [Measure.map_apply hYm MeasurableSet.univ, Measure.map_apply hYm MeasurableSet.univ,
          withDensity_apply _ (hYm MeasurableSet.univ), Measure.restrict_apply (hYm MeasurableSet.univ)]
        exact h0 univ (mem_insert _ _) A hA
    have := congrArg (fun μ : Measure S => μ B) he
    simp only [Measure.map_apply hYm hB, withDensity_apply _ (hYm hB), Measure.restrict_apply (hYm hB)] at this
    exact this
  obtain ⟨B, hB, rfl⟩ := hC
  have hBm : MeasurableSet (Y ⁻¹' B) := hYm hB
  have h3 : (ν.restrict (Y ⁻¹' B)).bind K = ν.restrict (Y ⁻¹' B) := by
    refine ext_of_generate_finite a' ha'e hapi (fun A hA => ?_) ?_
    · rw [Measure.bind_apply (ham A hA) K.aemeasurable, Measure.restrict_apply (ham A hA), inter_comm]
      exact h2 A (mem_insert_of_mem _ hA) B hB
    · rw [Measure.bind_apply MeasurableSet.univ K.aemeasurable, Measure.restrict_apply MeasurableSet.univ,
        inter_comm]
      exact h2 univ (mem_insert _ _) B hB
  have hfi : Integrable f ((ν.restrict (Y ⁻¹' B)).bind K) := by
    rw [h3]
    exact Integrable.of_bound hf.aestronglyMeasurable 1 (Eventually.of_forall hf1)
  calc ∫ x in Y ⁻¹' B, f x ∂ν = ∫ x, f x ∂((ν.restrict (Y ⁻¹' B)).bind K) := by rw [h3]
    _ = ∫ x in Y ⁻¹' B, (∫ y, f y ∂(K x)) ∂ν := by
        have e : (ν.restrict (Y ⁻¹' B)).bind K = (K ∘ₖ Kernel.const Unit (ν.restrict (Y ⁻¹' B))) () := by
          rw [Kernel.comp_apply, Kernel.const_apply]
        rw [e] at hfi ⊢
        rw [Kernel.integral_comp hfi, Kernel.const_apply]
    _ = _ := rfl

end IGBlueprint.Lib.ExtYu
