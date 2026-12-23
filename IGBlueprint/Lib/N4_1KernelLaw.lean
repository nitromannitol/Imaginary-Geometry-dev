import IGBlueprint.Lib.N4_1KernelCouple
import IGBlueprint.Lib.N4_1KernelMeas
import IGBlueprint.Lib.N4_1KernelMean
import IGBlueprint.Lib.N2_2RefC

/-! # Node 4.1, the stop kernel: the reference field over a given evolution

`μ` is a law on `Ω × HField` with first marginal `P` that couples `X` with the second coordinate
(`exists_coupling`), and `refμ` is the reference coupling of node 2.2 over it. For a finite stop
`σ` of the usual augmentation of `F`, which may be equal to the lifetime:
* the limit of the predictable sums and the remaining Green form over `μ` are those over `P`
  (`ilimF_fst`, `vcov_fst`);
* over an event of `F` at `σ`, the characteristic function of the reference field is the integral
  of the Gaussian kernel read on `Ω` (`setIntegral_ref`). -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Complex
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N4_1Kernel

open IGBlueprint IGBlueprint.Lib.N2_2Ito IGBlueprint.Lib.N4_1Parts
open IGBlueprint.Lib.N2_2Integrand (vcov filt refμ href meanD kexp setIntegral_refμ setIntegral_href
  refμ_map_fst)
open IGBlueprint.Lib.N4_1Diff (Ev)
open InteractingSLE InteractingSLE.Coupling InteractingSLE.Ito

variable {Ω : Type} [mΩ : MeasurableSpace Ω] {q : ℝ} {w : Word} {P : Measure Ω}
  {F : Filtration ℝ≥0 mΩ} {X : Ω → Stage} {β : ℝ≥0 → Ω → ℝ}

theorem ev_of_good (hG : Good q w P F X β) : Ev q w P F X β :=
  ⟨hG.evol.1, ⟨hG.evol.2, trivial⟩, hG.reg.mono fun _ h => h.2.1⟩

theorem ev_of_coupling {h : Ω → HField} (hC : SignedCoupling q w P F X β h) : Ev q w P F X β :=
  ⟨hC.1, ⟨hC.2.1.1, trivial⟩, hC.2.2⟩

/-- Almost sure statements pull back along the first coordinate. -/
theorem ae_fst {μ : Measure (Ω × HField)} (hμ : μ.map Prod.fst = P) {r : Ω → Prop}
    (h : ∀ᵐ ω ∂P, r ω) : ∀ᵐ p ∂μ, r p.1 := by
  rw [← hμ] at h
  exact ae_of_ae_map measurable_fst.aemeasurable h

/-- Convergence in measure pulls back along the first coordinate. -/
theorem tendstoInMeasure_fst {μ : Measure (Ω × HField)} (hμ : μ.map Prod.fst = P)
    {S : ℕ → Ω → ℝ} {I : Ω → ℝ} (h : TendstoInMeasure P S atTop I) :
    TendstoInMeasure μ (fun n p => S n p.1) atTop fun p => I p.1 := by
  intro ε hε
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (h ε hε)
    (fun _ => zero_le) (fun n => ?_)
  rw [← hμ]
  exact Measure.le_map_apply (f := fun p : Ω × HField => p.1) measurable_fst.aemeasurable
    {ω | ε ≤ edist (S n ω) (I ω)}

variable {σ : Ω → ℝ≥0} {μ : Measure (Ω × HField)}

/-- Events known at the stop pull back to events known at the pulled-back stop. -/
theorem measurableSet_fst_stopped (hμ : μ.map Prod.fst = P)
    (hσ : IsStoppingTime (filt F P) fun ω => ((σ ω : ℝ≥0) : ℝ≥0∞)) {A : Set Ω}
    (hA : MeasurableSet[hσ.measurableSpace] A) :
    MeasurableSet[(isStoppingTime_fst (X := HField) hμ hσ).measurableSpace]
      (Prod.fst ⁻¹' A : Set (Ω × HField)) := by
  have hA2 := ((hσ.measurableSet A).1 hA).2
  have h2 : ∀ i : ℝ≥0, MeasurableSet[usualAugmentation (filtrationFst F HField) μ i]
      (Prod.fst ⁻¹' A ∩ {p : Ω × HField | ((σ p.1 : ℝ≥0) : WithTop ℝ≥0) ≤ i}) := fun i =>
    measurableSet_usualAugmentation_fst hμ (hA2 i)
  refine ((isStoppingTime_fst (X := HField) hμ hσ).measurableSet _).2 ⟨?_, h2⟩
  have e : (Prod.fst ⁻¹' A : Set (Ω × HField)) =
      ⋃ n : ℕ, Prod.fst ⁻¹' A ∩ {p : Ω × HField | ((σ p.1 : ℝ≥0) : WithTop ℝ≥0) ≤ ((n : ℝ≥0))} := by
    ext p
    simp only [mem_iUnion, mem_inter_iff, mem_ofPred_eq, exists_and_left]
    refine ⟨fun h => ⟨h, ?_⟩, fun h => h.1⟩
    obtain ⟨n, hn⟩ := exists_nat_ge (σ p.1)
    exact ⟨n, WithTop.coe_le_coe.2 hn⟩
  rw [e]
  exact MeasurableSet.iUnion fun n =>
    (le_iSup (fun i => usualAugmentation (filtrationFst F HField) μ i) (n : ℝ≥0)) _ (h2 n)

variable (hE : Ev q w P F X β)
  (hσ : IsStoppingTime (filt F P) fun ω => ((σ ω : ℝ≥0) : ℝ≥0∞))
  (hμ : μ.map Prod.fst = P)
  (hC : SignedCoupling q w μ (filtrationFst F HField) (fun p => X p.1) (fun t p => β t p.1)
    fun p => p.2)

include hE hσ hμ hC

/-- **The limit of the predictable sums over the coupling is the one over `Ω`.** -/
theorem ilimF_fst (φ : HTest) :
    N2_2Integrand.ilimF hC (isStoppingTime_fst (X := HField) hμ hσ) φ =ᵐ[μ]
      fun p => N4_1Diff.ilimF hE hσ φ p.1 := by
  have hE₁ := ev_of_coupling hC
  have h1 : N2_2Integrand.ilimF hC (isStoppingTime_fst (X := HField) hμ hσ) φ =ᵐ[μ]
      N4_1Diff.ilimF hE₁ (isStoppingTime_fst (X := HField) hμ hσ) φ :=
    tendstoInMeasure_ae_unique (N2_2Integrand.ilimF_spec hC _ φ).2.2
      (N4_1Diff.ilimF_spec hE₁ _ φ).2.2
  have h2 := tendsto_predictableSum_ev hE₁ (isStoppingTime_fst (X := HField) hμ hσ) φ
  have h3 := tendstoInMeasure_fst hμ (tendsto_predictableSum_ev hE hσ φ)
  exact h1.trans (tendstoInMeasure_ae_unique h2 h3)

omit hσ in
/-- **The remaining Green form over the coupling is the one over `Ω`.** -/
theorem vcov_fst (hq : 0 < q) (hreg : ∀ᵐ ω ∂P, (X ω).generated)
    (hσl : ∀ᵐ ω ∂P, (σ ω : ℝ≥0∞) ≤ (X ω).life) :
    ∀ᵐ p ∂μ, ∀ φ : HTest,
      vcov μ (fun p => X p.1) (fun p => ((σ p.1 : ℝ≥0) : ℝ≥0∞)) φ φ p =
        vcov P X (fun ω => ((σ ω : ℝ≥0) : ℝ≥0∞)) φ φ p.1 := by
  filter_upwards [vcov_eq_greenCov_of_le (ev_of_coupling hC) hq (ae_fst hμ hreg) (ae_fst hμ hσl),
    ae_fst hμ (vcov_eq_greenCov_of_le hE hq hreg hσl)] with p h1 h2 φ
  rw [h1 φ, h2 φ]

/-- **The kernel of the reference field at the stop, read on `Ω`.** -/
theorem setIntegral_ref (hq : 0 < q) (hreg : ∀ᵐ ω ∂P, (X ω).generated)
    (hσl : ∀ᵐ ω ∂P, (σ ω : ℝ≥0∞) ≤ (X ω).life) {φ : HTest} {J : Ω → ℝ} (hJ : Measurable J)
    (hJI : N4_1Diff.ilimF hE hσ φ =ᵐ[P] J) {A : Set Ω} (hA : MeasurableSet[hσ.measurableSpace] A) :
    ∫ x in (fun x : (Ω × HField) × HField => x.1.1) ⁻¹' A, cexp (I * ((x.2 φ : ℝ) : ℂ)) ∂(refμ hC) =
      ∫ x in (fun x : (Ω × HField) × HField => x.1.1) ⁻¹' A,
        charGaussian (meanD w q φ - J x.1.1)
          (vcov P X (fun ω => ((σ ω : ℝ≥0) : ℝ≥0∞)) φ φ x.1.1) ∂(refμ hC) := by
  have hle : hσ.measurableSpace ≤ mΩ := N2_2Integrand.stop_le hσ
  have hA₀ : MeasurableSet (Prod.fst ⁻¹' A : Set (Ω × HField)) := measurable_fst (hle _ hA)
  have hVm : Measurable (vcov P X (fun ω => ((σ ω : ℝ≥0) : ℝ≥0∞)) φ φ) :=
    (measurable_vcov_ev hE hσ φ φ).mono hle le_rfl
  have hkm : Measurable fun p : Ω × HField => charGaussian (meanD w q φ - J p.1)
      (vcov P X (fun ω => ((σ ω : ℝ≥0) : ℝ≥0∞)) φ φ p.1) :=
    continuous_charGaussian.measurable.comp
      (((hJ.comp measurable_fst).const_sub _).prodMk (hVm.comp measurable_fst))
  have h1 := (setIntegral_refμ hC hA₀ (measurable_cexp_test φ)).trans
    (setIntegral_href hC (isStoppingTime_fst (X := HField) hμ hσ)
      (measurableSet_fst_stopped hμ hσ hA) φ)
  have h2 : ∫ p in Prod.fst ⁻¹' A, charGaussian (meanD w q φ - J p.1)
        (vcov P X (fun ω => ((σ ω : ℝ≥0) : ℝ≥0∞)) φ φ p.1) ∂μ =
      ∫ x in Prod.fst ⁻¹' (Prod.fst ⁻¹' A : Set (Ω × HField)), charGaussian (meanD w q φ - J x.1.1)
        (vcov P X (fun ω => ((σ ω : ℝ≥0) : ℝ≥0∞)) φ φ x.1.1) ∂(refμ hC) := by
    have h := setIntegral_map (μ := refμ hC) (g := Prod.fst) hA₀
      (f := fun p : Ω × HField => charGaussian (meanD w q φ - J p.1)
        (vcov P X (fun ω => ((σ ω : ℝ≥0) : ℝ≥0∞)) φ φ p.1))
      hkm.aestronglyMeasurable measurable_fst.aemeasurable
    rwa [refμ_map_fst hC] at h
  refine Eq.trans ?_ (h1.trans (Eq.trans ?_ h2))
  · rfl
  · have hJ' : ∀ᵐ p ∂μ, N4_1Diff.ilimF hE hσ φ p.1 = J p.1 := ae_fst hμ hJI
    refine integral_congr_ae (ae_restrict_of_ae ?_)
    filter_upwards [ilimF_fst hE hσ hμ hC φ, vcov_fst hE hμ hC hq hreg hσl, hJ'] with p h3 h4 h5
    show charGaussian _ _ = _
    rw [h3, h5]
    exact congrArg _ (h4 φ)

/-- The limits are homogeneous in the test. -/
theorem ilimF_smul_ev (t : ℝ) {φ : HTest} {J J' : Ω → ℝ} (hJ : Measurable J) (hJ' : Measurable J')
    (h : N4_1Diff.ilimF hE hσ φ =ᵐ[P] J) (h' : N4_1Diff.ilimF hE hσ (t • φ) =ᵐ[P] J') :
    ∀ᵐ ω ∂P, J' ω = t * J ω := by
  have hs := N2_2Integrand.ilimF_smul hC (isStoppingTime_fst (X := HField) hμ hσ) t φ
  have hm : MeasurableSet {ω | J' ω = t * J ω} := measurableSet_eq_fun hJ' (hJ.const_mul t)
  have h3 : ∀ᵐ p ∂μ, J' p.1 = t * J p.1 := by
    filter_upwards [hs, ilimF_fst hE hσ hμ hC φ, ilimF_fst hE hσ hμ hC (t • φ), ae_fst hμ h, ae_fst hμ h']
      with p h1 h2 h3 h4 h5
    rw [← h4, ← h5, ← h2, ← h3, h1]
  have h4 := (ae_map_iff measurable_fst.aemeasurable hm).2 h3
  rwa [hμ] at h4

end IGBlueprint.Lib.N4_1Kernel
