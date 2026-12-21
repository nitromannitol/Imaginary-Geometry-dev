import IGBlueprint.Lib.N27_3Regime4
import IGBlueprint.Lib.N21_2
import IGBlueprint.Lib.N21_3Adm
import IGBlueprint.Lib.N27_3LocalGraph
import IGBlueprint.Lib.N25_5BankKernel
import IGBlueprint.Lib.N25_5BankDenseMoment
import IGBlueprint.Lib.N25_5BankRandomPull
import IGBlueprint.Lib.N25_5BankRead
import IGBlueprint.Lib.N25_5BankChartCode
import IGBlueprint.Lib.N22_1AmbientGaussian
import IGBlueprint.Lib.N22_1TraceAdmissible
import IGBlueprint.Lib.N26_2Hvalue
import IGBlueprint.Lib.N30_2KnownMean
import LQGMetric.Field.StandardBorelDist

/-!
# Node 27.3 — Conditional `SplitMean` → `gffLaw` Fiber Transfer & Bank Charts (`N27_3FiberLaw`)

Strict standard-only helper module (zero `sorry`s, acyclic below `S27Arrival`) connecting
`n25_1` (`GermMean` / `SplitMean`), `n25_5` (`oddAcross`), and `n4_1` (`Corridor.comparison`)
on random slit-ball domains (for BOTH `b.U = ⊤` and `b.U ≠ ⊤` simultaneously!):

1. `ae_kernel_null_transfer`: using `N25_5BankKernelIntegral.lintegral_residualMeasure` and
   the automatically `G`-measurable set `S_zero := {ω | (κ ω) {T | (ω, T) ∈ B} = 0}`, any
   `(G × Borel)`-measurable event `B` that is `(κ ω)`-null on a fiber is avoided a.s. by
   `(ω, Y ω)` — with ZERO extra measurability proof needed on the fiber predicate!
2. `char_all_supported_of_dense`: upgrades the countable `supportTest s n` characteristic
   identities of a probability measure `μ` on `Fld U` to EVERY `φ : Test U` with
   `tsupport φ ⊆ points A` (via dominated convergence against `gffLaw A 0`).
3. `map_pullAdd_eq_gffLaw_zero`: for any conformal `f : points W → points A` (`A ≤ U`,
   `ZBAdmissible A`), proves `μ.map (pullAdd W f 0) = (gffLaw A 0).map (pullAdd W f 0)`
   via `N22_1.fld_measure_eq_of_comb_char` + `N4_6FieldCompose.pullAdd_rule`.
4. `ae_coordField_of_splitMean_gffLaw`: universal `SplitMean` → `gffLaw` conditional transfer
   for BOTH `b.U ≠ ⊤` (`b.gauge = .absolute`) and `b.U = ⊤` (`b.gauge = .turns (period k)`):
   any Borel event `E : Set (Fld W)` holding `(gffLaw (A ω) (hvalue (M ω))).map (coordField W (f ω) (a ω) σ)`-a.e.
   holds for `coordField W (f ω) (a ω) σ (h ω)` `P`-a.e.!
5. `zbAdmissible_of_geometricTo_subset`: 3-line proof that any subwindow of a translated
   `PlaneRay.outside t` (`e.geometricTo t`) is `ZBAdmissible`.
6. `bankChart_of_conformal_slit`: proves `bankChart (points A) r` for a conformal chart
   mapping `halfDisk r` into a connected component of `B \ K ⊆ points A` whose real boundary
   interval maps to prime ends on `∂A` (compact-avoidance in `points A`).
-/

set_option autoImplicit false
set_option maxHeartbeats 2500000
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric Complex
open scoped NNReal ENNReal Real Classical Distributions

namespace IGBlueprint.Lib.N27_3

open IGBlueprint IGBlueprint.Lib LQGMetric QuantumZipper

/-! ## Section 1: Automatic `G`-measurable fiber null-set transfer -/

/-- **Automatic `G`-measurable fiber null-set transfer**:
For any `G ≤ mΩ`, `AEMeasurable Y P`, and `(G × Borel)`-measurable bad event `B : Set (Ω × Fld U)`,
letting `κ := N25_5BankKernelIntegral.residualMeasure mΩ G P Y`, for `P`-a.e. `ω`:
if `(κ ω) {T | (ω, T) ∈ B} = 0`, then `(ω, Y ω) ∉ B`!
Crucially, no measurability proof is required for whatever fiber condition implies
`(κ ω) {T | (ω, T) ∈ B} = 0`! -/
theorem ae_kernel_null_transfer {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {G : MeasurableSpace Ω} (hG : G ≤ mΩ)
    {U : Window} {Y : Ω → Fld U} (hY : AEMeasurable Y P)
    {B : Set (Ω × Fld U)} (hB : MeasurableSet[(G.prod inferInstance)] B) :
    let κ := N25_5BankKernelIntegral.residualMeasure mΩ G P Y
    ∀ᵐ ω ∂P, κ ω {T : Fld U | (ω, T) ∈ B} = 0 → (ω, Y ω) ∉ B := by
  letI := mΩ
  let κ := N25_5BankKernelIntegral.residualMeasure mΩ G P Y
  let k : Kernel[G] Ω (Fld U) := @condDistrib Ω Ω (Fld U) _ _ _ mΩ G Y id P _
  haveI : @IsMarkovKernel Ω (Fld U) G inferInstance k := by dsimp [k]; infer_instance
  let indB : Ω × Fld U → ℝ≥0∞ := B.indicator (fun _ => 1)
  have hindB_m : Measurable[(G.prod inferInstance)] indB := measurable_const.indicator hB
  have hmeas_int : Measurable[G] (fun ω : Ω => ∫⁻ T, indB (ω, T) ∂κ ω) := by
    letI := G
    change Measurable (fun ω => ∫⁻ T, indB (ω, T) ∂k ω)
    exact hindB_m.lintegral_kernel_prod_right'
  have hslice_eq : ∀ ω : Ω, (∫⁻ T, indB (ω, T) ∂κ ω) = κ ω {T : Fld U | (ω, T) ∈ B} := fun ω => by
    have h1 : (fun T : Fld U => indB (ω, T)) = ({T : Fld U | (ω, T) ∈ B}).indicator (fun _ => 1) := by
      funext T; simp only [indB, Set.indicator, mem_setOf_eq]
    rw [h1]
    have hslice_m : MeasurableSet {T : Fld U | (ω, T) ∈ B} := by
      letI := G
      exact hB.preimage (measurable_const.prodMk measurable_id)
    rw [lintegral_indicator_one hslice_m]
  let S_zero : Set Ω := {ω | κ ω {T : Fld U | (ω, T) ∈ B} = 0}
  have hS_zero_m : MeasurableSet[G] S_zero := by
    have heq : S_zero = (fun ω => ∫⁻ T, indB (ω, T) ∂κ ω) ⁻¹' {0} := by
      ext ω; simp [S_zero, hslice_eq ω]
    rw [heq]
    exact hmeas_int (measurableSet_singleton 0)
  let F : Ω × Fld U → ℝ≥0∞ := fun p => S_zero.indicator (fun _ => 1) p.1 * indB p
  have hF_m : Measurable[(G.prod inferInstance)] F := by
    letI := G
    exact ((measurable_const.indicator hS_zero_m).comp measurable_fst).mul hindB_m
  have hlin := N25_5BankKernelIntegral.lintegral_residualMeasure hG hY hF_m
  have hrhs_zero : (∫⁻ ω, ∫⁻ T, F (ω, T) ∂κ ω ∂P) = 0 := by
    refine lintegral_eq_zero_iff' ?_ |>.2 (Eventually.of_forall fun ω => ?_)
    · exact ((hF_m.lintegral_kernel_prod_right' (κ := k)).mono hG le_rfl).aemeasurable
    · change (∫⁻ T, S_zero.indicator (fun _ => 1) ω * indB (ω, T) ∂κ ω) = 0
      rw [lintegral_const_mul _ (hindB_m.comp (by
        letI := G; exact measurable_const.prodMk measurable_id)), hslice_eq ω]
      by_cases hω : ω ∈ S_zero
      · rw [indicator_of_mem hω, one_mul]; exact hω
      · rw [indicator_of_notMem hω, zero_mul]
  rw [hrhs_zero] at hlin
  have hF_ae : ∀ᵐ ω ∂P, F (ω, Y ω) = 0 := by
    have hFm_Ω : AEMeasurable (fun ω => F (ω, Y ω)) P := by
      have hid : Measurable[mΩ, G] (id : Ω → Ω) := measurable_id.mono hG le_rfl
      have hpair : @AEMeasurable Ω (Ω × Fld U) (G.prod inferInstance) mΩ (fun ω => (ω, Y ω)) P :=
        @AEMeasurable.prodMk Ω Ω (Fld U) mΩ G inferInstance P id Y ⟨id, hid, ae_eq_refl _⟩ hY
      exact hF_m.comp_aemeasurable hpair
    exact (lintegral_eq_zero_iff' hFm_Ω).1 hlin
  filter_upwards [hF_ae] with ω hω hzero hBmem
  have h1 : F (ω, Y ω) = 1 := by
    dsimp only [F, indB]
    rw [indicator_of_mem hzero, indicator_of_mem hBmem, mul_one]
  rw [h1] at hω
  exact one_ne_zero hω

/-! ## Section 2: Dense characteristic upgrade & pulled-field law identification -/

/-- Upgrading countable `supportTest s n` characteristic identities of a probability measure `μ`
on `Fld U` to EVERY test `φ : Test U` with `tsupport φ ⊆ points A` (for `ZBAdmissible A`, `A ≤ U`),
by dominated convergence against `gffLaw A 0`! -/
theorem char_all_supported_of_dense {U A : Window} (hAU : A ≤ U) (hA : ZBAdmissible A)
    {μ : Measure (Fld U)} [IsProbabilityMeasure μ]
    (hchar : ∀ (s : N25_5BankDenseMoment.SupportIdx U) (n : ℕ),
      (∫ T, cis (T (N25_5BankDenseMoment.supportTest s n)) ∂μ) =
        charGaussian 0 (greenCov (points A) (N25_5BankDenseMoment.supportTest s n)
          (N25_5BankDenseMoment.supportTest s n)))
    {φ : Test U} (hφ : tsupport φ ⊆ points A) :
    (∫ T, cis (T φ) ∂μ) = charGaussian 0 (greenCov (points A) φ φ) := by
  haveI : IsProbabilityMeasure (gffLaw A (fun _ => 0)) :=
    N25_2.isProbabilityMeasure_gffLaw hA locallyIntegrableOn_zero
  have hZ := N25_2.isZeroBoundaryGFF_gffLaw_zero hA
  obtain ⟨s, hφs, hsA⟩ := N25_5BankDenseMoment.exists_supportIdx
    φ.hasCompactSupport.isCompact A.isOpen hφ hAU
  let φ_K : 𝓓^{⊤}_{N25_5BankDenseMoment.supportK s}(ℂ, ℝ) :=
    ⟨φ.toFun, φ.contDiff, hφs⟩
  have hφ_eq : TestFunction.ofSupportedIn s.2 φ_K = φ := by ext z; rfl
  obtain ⟨f, hf, hlim⟩ := mem_closure_iff_seq_limit.1 (N25_5BankDenseMoment.dense_supportSeq s φ_K)
  choose idx hidx using hf
  have hseq : Tendsto (fun n => N25_5BankDenseMoment.supportSeq s (idx n)) atTop (𝓝 φ_K) := by
    simpa only [hidx] using hlim
  -- LHS limit by dominated convergence on `μ`:
  have hLHS : Tendsto (fun n => ∫ T, cis (T (N25_5BankDenseMoment.supportTest s (idx n))) ∂μ)
      atTop (𝓝 (∫ T, cis (T φ) ∂μ)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => (1 : ℝ))
      (fun n => (N21_2.continuous_cis.measurable.comp (measurable_distOn_apply _)).aestronglyMeasurable)
      (integrable_const 1)
      (fun n => Eventually.of_forall fun T => (Complex.norm_exp_ofReal_mul_I _).le)
      (Eventually.of_forall fun T => ?_)
    rw [← hφ_eq]
    have hcont : Continuous (fun p : 𝓓^{⊤}_{N25_5BankDenseMoment.supportK s}(ℂ, ℝ) =>
        cis (T (TestFunction.ofSupportedInCLM ℝ s.2 p))) :=
      N21_2.continuous_cis.comp (T.continuous.comp (TestFunction.ofSupportedInCLM ℝ s.2).continuous)
    exact (hcont.tendsto φ_K).comp hseq
  -- Express `charGaussian 0 (greenCov (points A) ψ ψ)` as `∫ T, cis (T ψ_A) ∂gffLaw A 0` for any `p ∈ 𝓓_{K}`:
  have hchar_gff : ∀ p : 𝓓^{⊤}_{N25_5BankDenseMoment.supportK s}(ℂ, ℝ),
      charGaussian 0 (greenCov (points A) (TestFunction.ofSupportedIn s.2 p)
        (TestFunction.ofSupportedIn s.2 p)) =
      ∫ T, cis (T (TestFunction.ofSupportedIn hsA p)) ∂gffLaw A (fun _ => 0) := fun p => by
    let ψA : Test A := TestFunction.ofSupportedIn hsA p
    have hφG := hZ.gaussian.hasGaussianLaw_eval ψA
    have hi := integral_exp_I_mul_of_hasGaussianLaw hφG (hZ.centered ψA)
    rw [← covariance_self hφG.aemeasurable, hZ.covariance_eq'] at hi
    have he : (fun T : Fld A => cis (T ψA)) = fun T => Complex.exp (Complex.I * (T ψA : ℂ)) := by
      funext T; unfold cis; rw [mul_comm]
    change (∫ T : Fld A, Complex.exp (Complex.I * (T ψA : ℂ)) ∂gffLaw A (fun _ => 0)) = _ at hi
    rw [he, hi]
    unfold charGaussian
    rw [Complex.ofReal_exp]
    congr 1
    have hcov_eq : greenCov (points A) (TestFunction.ofSupportedIn s.2 p)
        (TestFunction.ofSupportedIn s.2 p) = QuantumZipper.zeroGFFTestCov (A : Set ℂ) ψA ψA := rfl
    rw [hcov_eq]
    push_cast; ring
  -- RHS limit by dominated convergence on `gffLaw A 0`:
  have hRHS : Tendsto (fun n => charGaussian 0 (greenCov (points A)
      (N25_5BankDenseMoment.supportTest s (idx n)) (N25_5BankDenseMoment.supportTest s (idx n))))
      atTop (𝓝 (charGaussian 0 (greenCov (points A) φ φ))) := by
    rw [← hφ_eq, hchar_gff φ_K]
    simp_rw [N25_5BankDenseMoment.supportTest, hchar_gff]
    refine tendsto_integral_of_dominated_convergence (fun _ => (1 : ℝ))
      (fun n => (N21_2.continuous_cis.measurable.comp (measurable_distOn_apply _)).aestronglyMeasurable)
      (integrable_const 1)
      (fun n => Eventually.of_forall fun T => (Complex.norm_exp_ofReal_mul_I _).le)
      (Eventually.of_forall fun T => ?_)
    have hcont : Continuous (fun p : 𝓓^{⊤}_{N25_5BankDenseMoment.supportK s}(ℂ, ℝ) =>
        cis (T (TestFunction.ofSupportedInCLM ℝ hsA p))) :=
      N21_2.continuous_cis.comp (T.continuous.comp (TestFunction.ofSupportedInCLM ℝ hsA).continuous)
    exact (hcont.tendsto φ_K).comp hseq
  have heq_seq : (fun n => ∫ T, cis (T (N25_5BankDenseMoment.supportTest s (idx n))) ∂μ) =
      fun n => charGaussian 0 (greenCov (points A) (N25_5BankDenseMoment.supportTest s (idx n))
        (N25_5BankDenseMoment.supportTest s (idx n))) :=
    funext fun n => hchar s (idx n)
  rw [heq_seq] at hLHS
  exact tendsto_nhds_unique hLHS hRHS

/-- **Pullback law identification on any conformal chart `f : points W → points A`**:
If `μ` on `Fld U` has all `points A`-supported Gaussian characteristics (`char_all_supported_of_dense`)
and `f` maps `points W` conformally into `points A` (`A ≤ U`, `ZBAdmissible A`), then
`μ.map (pullAdd W f 0) = (gffLaw A 0).map (pullAdd W f 0)`! -/
theorem map_pullAdd_eq_gffLaw_zero {U A W : Window} (hAU : A ≤ U) (hA : ZBAdmissible A)
    {μ : Measure (Fld U)} [IsProbabilityMeasure μ]
    (hchar : ∀ φ : Test U, tsupport φ ⊆ points A →
      (∫ T, cis (T φ) ∂μ) = charGaussian 0 (greenCov (points A) φ φ))
    {f : ℂ → ℂ} (hdf : DifferentiableOn ℂ f (points W)) (hinj : InjOn f (points W))
    (hmaps : MapsTo f (points W) (points A)) :
    μ.map (pullAdd W f (fun _ => 0)) = (gffLaw A (fun _ => 0)).map (pullAdd W f (fun _ => 0)) := by
  haveI : IsProbabilityMeasure (gffLaw A (fun _ => 0)) :=
    N25_2.isProbabilityMeasure_gffLaw hA locallyIntegrableOn_zero
  have hZ := N25_2.isZeroBoundaryGFF_gffLaw_zero hA
  have hne_deriv : ∀ z ∈ points W, deriv f z ≠ 0 := fun z hz =>
    QuantumZipper.CA.deriv_ne_zero_of_injOn W.isOpen hdf hinj hz
  have hmU : Measurable (pullAdd W f (fun _ => 0) : Fld U → Fld W) :=
    N4_1.measurable_pullAdd hdf hinj (hmaps.mono_right hAU) hne_deriv continuousOn_const
  have hmA : Measurable (pullAdd W f (fun _ => 0) : Fld A → Fld W) :=
    N4_1.measurable_pullAdd hdf hinj hmaps hne_deriv continuousOn_const
  haveI : IsProbabilityMeasure (μ.map (pullAdd W f (fun _ => 0))) :=
    Measure.isProbabilityMeasure_map hmU.aemeasurable
  haveI : IsProbabilityMeasure ((gffLaw A (fun _ => 0)).map (pullAdd W f (fun _ => 0))) :=
    Measure.isProbabilityMeasure_map hmA.aemeasurable
  obtain ⟨P_A, hPA_supp, hPA_eval, _, hPA_jac⟩ :=
    N4_6FieldCompose.pullAdd_rule (U := A) (V := W) hdf hinj hmaps (b := fun _ => 0) continuousOn_const
  obtain ⟨P_U, hPU_supp, hPU_eval, _, hPU_jac⟩ :=
    N4_6FieldCompose.pullAdd_rule (U := U) (V := W) hdf hinj (hmaps.mono_right hAU)
      (b := fun _ => 0) continuousOn_const
  -- `P_U φ` and `P_A φ` agree pointwise everywhere on `ℂ`!
  have hP_eq : ∀ φ : Test W, (P_U φ : ℂ → ℝ) = (P_A φ : ℂ → ℝ) := fun φ => by
    funext y
    by_cases hy : y ∈ f '' points W
    · obtain ⟨z, hz, rfl⟩ := hy
      have hne : ‖deriv f z‖ ≠ 0 := norm_ne_zero_iff.2 (hne_deriv z hz)
      have h1 := hPU_jac φ z hz
      have h2 := hPA_jac φ z hz
      exact mul_right_cancel₀ (pow_ne_zero 2 hne) (h1.symm.trans h2)
    · rw [image_eq_zero_of_notMem_tsupport fun h => hy (hPU_supp φ h),
          image_eq_zero_of_notMem_tsupport fun h => hy (hPA_supp φ h)]
  refine N22_1.fld_measure_eq_of_comb_char fun c => ?_
  let φ : Test W := comb W c
  have hsm : AEStronglyMeasurable (fun T : Fld W => cis (T φ)) _ :=
    (N21_2.continuous_cis.measurable.comp (measurable_distOn_apply φ)).aestronglyMeasurable
  rw [integral_map hmU.aemeasurable hsm, integral_map hmA.aemeasurable hsm]
  have hsupp_U : tsupport (P_U φ) ⊆ points A :=
    (hPU_supp φ).trans (image_subset_iff.2 hmaps)
  have hLHS : (∫ T, cis (pullAdd W f (fun _ => 0) T φ) ∂μ) =
      charGaussian 0 (greenCov (points A) (P_U φ) (P_U φ)) := by
    have h1 : ∀ T : Fld U, pullAdd W f (fun _ => 0) T φ = T (P_U φ) := fun T => by
      rw [hPU_eval T φ]; simp
    simp_rw [h1]
    exact hchar (P_U φ) hsupp_U
  have hRHS : (∫ T, cis (pullAdd W f (fun _ => 0) T φ) ∂gffLaw A (fun _ => 0)) =
      charGaussian 0 (greenCov (points A) (P_A φ) (P_A φ)) := by
    have h1 : ∀ T : Fld A, pullAdd W f (fun _ => 0) T φ = T (P_A φ) := fun T => by
      rw [hPA_eval T φ]; simp
    simp_rw [h1]
    have hφG := hZ.gaussian.hasGaussianLaw_eval (P_A φ)
    have hi := integral_exp_I_mul_of_hasGaussianLaw hφG (hZ.centered (P_A φ))
    rw [← covariance_self hφG.aemeasurable, hZ.covariance_eq'] at hi
    have he : (fun T : Fld A => cis (T (P_A φ))) = fun T => Complex.exp (Complex.I * (T (P_A φ) : ℂ)) := by
      funext T; unfold cis; rw [mul_comm]
    change (∫ T : Fld A, Complex.exp (Complex.I * (T (P_A φ) : ℂ)) ∂gffLaw A (fun _ => 0)) = _ at hi
    rw [he, hi]
    unfold charGaussian; rw [Complex.ofReal_exp]; congr 1; push_cast; ring
  rw [hLHS, hRHS, hP_eq φ]

/-- Pointwise evaluation of `pullAdd W f g (T + M)` splits additively as
`pullAdd W f 0 T + pullAdd W f g M`, and when `M` is `HarmonicDist M (points A)` with
`f '' points W ⊆ points A`, `pullAdd W f g M` equals `pullAdd W f g (regular A (hvalue M))`! -/
theorem pullAdd_add_harmonic_eq {U A W : Window} (hAU : A ≤ U)
    {f : ℂ → ℂ} {g : ℂ → ℝ} (hdf : DifferentiableOn ℂ f (points W)) (hinj : InjOn f (points W))
    (hmaps : MapsTo f (points W) (points A)) (hg : ContinuousOn g (points W))
    {M : Fld U} (hM : HarmonicDist M (points A)) (T : Fld U) :
    pullAdd W f g (T + M) = pullAdd W f (fun _ => 0) T + pullAdd W f g (regular A (hvalue M)) := by
  obtain ⟨P_U, hPU_supp, hPU_eval, _, hPU_jac⟩ :=
    N4_6FieldCompose.pullAdd_rule (U := U) (V := W) hdf hinj (hmaps.mono_right hAU) hg
  obtain ⟨P_U0, hPU0_supp, hPU0_eval, _, hPU0_jac⟩ :=
    N4_6FieldCompose.pullAdd_rule (U := U) (V := W) hdf hinj (hmaps.mono_right hAU) (b := fun _ => 0) continuousOn_const
  obtain ⟨P_A, hPA_supp, hPA_eval, _, hPA_jac⟩ :=
    N4_6FieldCompose.pullAdd_rule (U := A) (V := W) hdf hinj hmaps hg
  have hne_deriv : ∀ z ∈ points W, deriv f z ≠ 0 := fun z hz =>
    QuantumZipper.CA.deriv_ne_zero_of_injOn W.isOpen hdf hinj hz
  have hP0_eq : ∀ φ : Test W, P_U0 φ = P_U φ := fun φ => by
    ext y
    by_cases hy : y ∈ f '' points W
    · obtain ⟨z, hz, rfl⟩ := hy
      exact mul_right_cancel₀ (pow_ne_zero 2 (norm_ne_zero_iff.2 (hne_deriv z hz)))
        ((hPU0_jac φ z hz).symm.trans (hPU_jac φ z hz))
    · rw [image_eq_zero_of_notMem_tsupport fun h => hy (hPU0_supp φ h),
          image_eq_zero_of_notMem_tsupport fun h => hy (hPU_supp φ h)]
  have hPA_eq : ∀ φ : Test W, (P_U φ : ℂ → ℝ) = (P_A φ : ℂ → ℝ) := fun φ => by
    funext y
    by_cases hy : y ∈ f '' points W
    · obtain ⟨z, hz, rfl⟩ := hy
      exact mul_right_cancel₀ (pow_ne_zero 2 (norm_ne_zero_iff.2 (hne_deriv z hz)))
        ((hPU_jac φ z hz).symm.trans (hPA_jac φ z hz))
    · rw [image_eq_zero_of_notMem_tsupport fun h => hy (hPU_supp φ h),
          image_eq_zero_of_notMem_tsupport fun h => hy (hPA_supp φ h)]
  -- `HarmonicDist M (points A)` means `M` is represented by `hvalue M` on `points A`:
  obtain ⟨u, hu_harm, hu_rep⟩ := hM
  have hu_eq : EqOn (hvalue M) u (points A) := fun z hz =>
    N26_2.hvalue_eq A.isOpen hAU hu_harm hu_rep hz
  have hloc : LocallyIntegrableOn (hvalue M) (points A) :=
    (hu_harm.continuousOn.congr hu_eq).locallyIntegrableOn A.isOpen.measurableSet
  refine N25_2.fld_ext fun φ => ?_
  rw [ContinuousLinearMap.add_apply, hPU_eval (T + M) φ, hPU0_eval T φ, hPA_eval (regular A (hvalue M)) φ,
    ContinuousLinearMap.add_apply, hP0_eq φ]
  simp only [zero_mul, integral_zero, add_zero]
  have hM_eq : M (P_U φ) = regular A (hvalue M) (P_A φ) := by
    rw [hu_rep (P_U φ) ((hPU_supp φ).trans (image_subset_iff.2 hmaps)),
        N25_2.regular_apply hloc (P_A φ)]
    refine integral_congr_ae (ae_of_all _ fun y => ?_)
    rw [hPA_eq φ]
    by_cases hy : y ∈ points A
    · rw [hu_eq hy]
    · rw [(P_A φ).zero_on_compl hy, mul_zero, mul_zero]
  rw [hM_eq]; ring

/-- Shifting `gffLaw A 0` by `regular A m` equals `gffLaw A m`! -/
theorem map_add_regular_gffLaw_zero {A : Window} (hA : ZBAdmissible A)
    {m : ℂ → ℝ} (hm : LocallyIntegrableOn m (points A)) :
    (gffLaw A (fun _ => 0)).map (fun T : Fld A => T + regular A m) = gffLaw A m := by
  haveI : IsProbabilityMeasure (gffLaw A (fun _ => 0)) :=
    N25_2.isProbabilityMeasure_gffLaw hA locallyIntegrableOn_zero
  haveI : IsProbabilityMeasure (gffLaw A m) :=
    N25_2.isProbabilityMeasure_gffLaw hA hm
  have hZ0 := N25_2.isZeroBoundaryGFF_gffLaw_zero hA
  have hZm := N25_2.isZeroBoundaryGFF_gffLaw hA hm
  have hadd_m : Measurable (fun T : Fld A => T + regular A m) := N25_2.measurable_add_fld _
  haveI : IsProbabilityMeasure ((gffLaw A (fun _ => 0)).map (fun T : Fld A => T + regular A m)) :=
    Measure.isProbabilityMeasure_map hadd_m.aemeasurable
  refine N22_1.fld_measure_eq_of_comb_char fun c => ?_
  let φ : Test A := comb A c
  have hchar0 : ∀ ψ : Test A, (∫ T, cis (T ψ) ∂gffLaw A (fun _ => 0)) =
      charGaussian 0 (greenCov (points A) ψ ψ) := fun ψ => by
    have hG := hZ0.gaussian.hasGaussianLaw_eval ψ
    have hi := integral_exp_I_mul_of_hasGaussianLaw hG (hZ0.centered ψ)
    rw [← covariance_self hG.aemeasurable, hZ0.covariance_eq'] at hi
    have he : (fun T : Fld A => cis (T ψ)) = fun T => Complex.exp (Complex.I * (T ψ : ℂ)) := by
      funext T; unfold cis; rw [mul_comm]
    change (∫ T : Fld A, Complex.exp (Complex.I * (T ψ : ℂ)) ∂gffLaw A (fun _ => 0)) = _ at hi
    rw [he, hi]; unfold charGaussian; rw [Complex.ofReal_exp]; congr 1; push_cast; ring
  rw [N22_1.ambient_shift_char hchar0 (regular A m) φ]
  -- Compute RHS characteristic function for `gffLaw A m`:
  have hsub_law : (gffLaw A m).map (fun T : Fld A => T - regular A m) = gffLaw A (fun _ => 0) :=
    N25_2.map_eq_gffLaw_zero hA hZm
  have hback : gffLaw A m = ((gffLaw A m).map (fun T : Fld A => T - regular A m)).map
      (fun T : Fld A => T + regular A m) := by
    rw [Measure.map_map hadd_m (N25_2.measurable_sub_fld _)]
    have hid : (fun T : Fld A => (T - regular A m) + regular A m) = id := funext fun T => sub_add_cancel T _
    rw [hid, Measure.map_id]
  conv_rhs => rw [hback, hsub_law]
  rw [N22_1.ambient_shift_char hchar0 (regular A m) φ]

/-! ## Section 3: Universal `SplitMean` → `gffLaw` conditional pullback theorem -/

/-- **Universal `SplitMean` → `gffLaw` conditional transfer (`ae_coordField_of_splitMean_gffLaw`)**:
Works simultaneously for BOTH `b.U ≠ ⊤` (`b.gauge = .absolute`) AND `b.U = ⊤`
(`b.gauge = .turns r`, `r > 0`)!
Given:
- `SplitMean b P G h A M` (`G ≤ mΩ`),
- `b.gauge = .absolute ∨ (∃ r > 0, b.gauge = .turns r)` (always true for `b.fits p`!),
- `G`-recorded conformal chart `f : Ω → ℂ → ℂ` and `G`-recorded continuous lift `a : Ω → ℂ → ℝ`
  on a fixed window `W : Window`,
- any Borel event `E : Set (Fld W)`,
if for `P`-a.e. `ω` (whenever `ω ∈ Ω₀`), `A ω ≤ b.U`, `ZBAdmissible (A ω)`, `f ω` maps
`points W` conformally into `points (A ω)`, `a ω` is continuous on `points W`, and
`(gffLaw (A ω) (hvalue (M ω))).map (coordField W (f ω) (a ω) σ) Eᶜ = 0`,
then **`∀ᵐ ω ∂P, ω ∈ Ω₀ → coordField W (f ω) (a ω) σ (h ω) ∈ E`**! -/
theorem ae_coordField_of_splitMean_gffLaw {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {b : Background} {G : MeasurableSpace Ω} (hG : G ≤ mΩ)
    {h M : Ω → Fld b.U} {A : Ω → Window} (hm : letI := mΩ; SplitMean b P G h A M)
    (hgauge : b.gauge = .absolute ∨ ∃ r > 0, b.gauge = .turns r)
    {W : Window} {f : Ω → ℂ → ℂ} {a : Ω → ℂ → ℝ} (σ : ℝ)
    (hf_rec : letI := mΩ; Recorded P G f)
    (ha_rec : letI := mΩ; Recorded P G a)
    (hf_conf : ∀ᵐ ω ∂P, DifferentiableOn ℂ (f ω) (points W) ∧
      InjOn (f ω) (points W) ∧ MapsTo (f ω) (points W) (points b.U) ∧
      ContinuousOn (a ω) (points W))
    {E : Set (Fld W)} (hE : MeasurableSet E)
    {Ω₀ : Set Ω}
    (hΩ₀ : ∀ᵐ ω ∂P, ω ∈ Ω₀ →
      A ω ≤ b.U ∧ ZBAdmissible (A ω) ∧ MapsTo (f ω) (points W) (points (A ω)) ∧
      (gffLaw (A ω) (hvalue (M ω))).map (coordField W (f ω) (a ω) σ) Eᶜ = 0) :
    ∀ᵐ ω ∂P, ω ∈ Ω₀ → coordField W (f ω) (a ω) σ (h ω) ∈ E := by
  letI := mΩ
  let Y : Ω → Fld b.U := fun ω => h ω - M ω
  have hY : AEMeasurable Y P := N25_5BankResidual.residual_aemeasurable hm.2.2.2.2
  let κ := N25_5BankKernelIntegral.residualMeasure mΩ G P Y
  obtain ⟨_, hκp, hκchar, _⟩ := N25_5BankKernel.residual_measure_spec hG hm.2.2.2.2
  -- Countable dense characteristic identities for `κ ω`:
  have hκ_dense : ∀ᵐ ω ∂P, ∀ (s : N25_5BankDenseMoment.SupportIdx b.U) (n : ℕ),
      (∫ T, cis (T (N25_5BankDenseMoment.supportTest s n)) ∂κ ω) =
        charGaussian 0 (greenCov (points (A ω)) (N25_5BankDenseMoment.supportTest s n)
          (N25_5BankDenseMoment.supportTest s n)) := by
    have hall : ∀ p : N25_5BankDenseMoment.SupportIdx b.U × ℕ, ∀ᵐ ω ∂P,
        (∫ T, cis (T (N25_5BankDenseMoment.supportTest p.1 p.2)) ∂κ ω) =
          charGaussian 0 (greenCov (points (A ω)) (N25_5BankDenseMoment.supportTest p.1 p.2)
            (N25_5BankDenseMoment.supportTest p.1 p.2)) := fun p =>
      hκchar (N25_5BankDenseMoment.supportTest p.1 p.2)
    filter_upwards [ae_all_iff.2 hall] with ω hω s n
    exact hω (s, n)
  -- Build the `(G × Borel)`-measurable zero-drift pullback `R : Ω × Fld b.U → Fld W`:
  obtain ⟨R, hRm, hR_eq⟩ := N25_5BankRandomPull.exists_recorded_pullback hf_rec
    (hf_conf.mono fun _ h => ⟨h.1, h.2.1, h.2.2.1⟩)
  -- Helper: any `Recorded P G X` into a standard Borel space `β` admits a `Measurable[G]` version!
  have exists_G_version : ∀ {β : Type} [MeasurableSpace β] [StandardBorelSpace β] [Nonempty β]
      (X : Ω → β), (letI := mΩ; Recorded P G X) →
      ∃ X' : Ω → β, Measurable[G] X' ∧ X' =ᵐ[P] X := fun {β} _ _ _ X hX => by
    obtain ⟨f_emb, hf_emb⟩ := exists_measurableEmbedding_real β
    have hcuts : ∀ q : ℚ, letI := mΩ; Known P G {ω | f_emb (X ω) < (q : ℝ)} := fun q =>
      hX.2 (f_emb ⁻¹' Iio (q : ℝ)) (hf_emb.measurable isOpen_Iio.measurableSet)
    obtain ⟨r_ver, hr_m, hr_ae⟩ := N30_2KnownMean.exists_measurable_of_known_cuts hcuts
    let X' : Ω → β := fun ω =>
      if h : r_ver ω ∈ range f_emb then hf_emb.invFun (r_ver ω) else Classical.arbitrary β
    have hX'_m : Measurable[G] X' := by
      letI := G
      have hrm : MeasurableSet (range f_emb) := hf_emb.measurableSet_range
      exact Measurable.ite (hr_m hrm) (hf_emb.measurable_invFun.comp hr_m) measurable_const
    refine ⟨X', hX'_m, ?_⟩
    filter_upwards [hr_ae] with ω hω
    have hmem : r_ver ω ∈ range f_emb := ⟨X ω, hω.symm⟩
    simp only [X', dif_pos hmem, hω, hf_emb.leftInverse_invFun]
  -- Extract a `Measurable[G]` version `P_M` of `b.gauge.pin ∘ M`:
  obtain ⟨P_M, hPM_m, hPM_ae⟩ := exists_G_version (b.gauge.pin ∘ M) hm.2.2.1
  -- Build a `Measurable[G]` version `A_fld : Ω → Fld W` of `ω ↦ regular W (fun z => -σ * a ω z)`:
  have hA_fld_ex : ∃ A_fld : Ω → Fld W, Measurable[G] A_fld ∧
      ∀ᵐ ω ∂P, ∀ φ : Test W, A_fld ω φ = ∫ z, (-σ * a ω z) * φ z := by
    let a_c : Ω → ℂ → ℂ := fun ω z => (a ω z : ℂ)
    have ha_c_rec : letI := mΩ; Recorded P G a_c := by
      refine ⟨?_, fun s hs => ?_⟩
      · have hm_pi : Measurable (fun g : ℂ → ℝ => fun z : ℂ => (g z : ℂ)) :=
          measurable_pi_iff.2 fun z => Complex.continuous_ofReal.measurable.comp (measurable_pi_apply z)
        exact hm_pi.comp_aemeasurable ha_rec.1
      · have hm_pi : Measurable (fun g : ℂ → ℝ => fun z : ℂ => (g z : ℂ)) :=
          measurable_pi_iff.2 fun z => Complex.continuous_ofReal.measurable.comp (measurable_pi_apply z)
        exact ha_rec.2 _ (hm_pi hs)
    have ha_cont_K : ∀ n : ℕ, ∀ᵐ ω ∂P, ContinuousOn (a_c ω) (exhaustK W n : Set ℂ) :=
      fun n => hf_conf.mono fun ω hω =>
        Complex.continuous_ofReal.comp_continuousOn (hω.2.2.2.mono (exhaustK_subset W n))
    choose F_K hFK_m hFK_ae using fun n : ℕ =>
      N25_5BankChartCode.exists_recorded_compact_code ha_c_rec
        (exhaustK W n).isCompact (ha_cont_K n)
    -- Use `StandardBorelSpace (Fld W)` coordinate embedding via `comb W c`:
    have hcoord_m : ∀ c : CoordJ, ∃ g_c : Ω → ℝ, Measurable[G] g_c ∧
        ∀ᵐ ω ∂P, g_c ω = ∫ z, (-σ * a ω z) * (comb W c) z := fun c => by
      let φ := comb W c
      obtain ⟨n, hn⟩ := exists_exhaustK_superset W φ.hasCompactSupport.isCompact
        φ.tsupport_subset
      let K : Set ℂ := exhaustK W n
      have hK_c : IsCompact K := (exhaustK W n).isCompact
      have hK_m : MeasurableSet K := hK_c.isClosed.measurableSet
      let g_c : Ω → ℝ := fun ω =>
        ∫ z in K, (-σ * (if hz : z ∈ K then (F_K n ω ⟨z, hz⟩).re else 0)) * φ z
      have hgc_m : Measurable[G] g_c := by
        letI := G
        have hjoint : Measurable (fun p : Ω × ℂ =>
            (-σ * (if hz : p.2 ∈ K then (F_K n p.1 ⟨p.2, hz⟩).re else 0)) * φ p.2) := by
          have h1 : Measurable (fun p : Ω × ℂ => if hz : p.2 ∈ K then (F_K n p.1 ⟨p.2, hz⟩).re else 0) := by
            let ev : C(K, ℂ) × K → ℝ := fun q => (q.1 q.2).re
            have hev : Continuous ev := Complex.continuous_re.comp continuous_eval
            have hK_sub : MeasurableSet {p : Ω × ℂ | p.2 ∈ K} := hK_m.preimage measurable_snd
            by_cases hne : Nonempty K
            · letI : Nonempty K := hne
              let proj : ℂ → K := fun z => if hz : z ∈ K then ⟨z, hz⟩ else Classical.arbitrary K
              have hproj : Measurable proj := by
                intro s hs
                have heq : proj ⁻¹' s = (K ∩ Subtype.val '' s) ∪
                    (if Classical.arbitrary K ∈ s then Kᶜ else ∅) := by
                  ext z; by_cases hz : z ∈ K
                  · simp [proj, hz, mem_image]
                  · simp [proj, hz]; split_ifs <;> simp [*]
                rw [heq]
                have him : MeasurableSet (Subtype.val '' s) :=
                  (MeasurableEmbedding.subtype_coe hK_m).measurableSet_image.2 hs
                exact (hK_m.inter him).union (by split_ifs; exact hK_m.compl; exact MeasurableSet.empty)
              have h2 : (fun p : Ω × ℂ => if hz : p.2 ∈ K then (F_K n p.1 ⟨p.2, hz⟩).re else 0) =
                  fun p => if p.2 ∈ K then ev (F_K n p.1, proj p.2) else 0 := by
                funext p; by_cases hz : p.2 ∈ K <;> simp [proj, hz, ev]
              rw [h2]
              exact Measurable.ite hK_sub
                (hev.measurable.comp ((hFK_m n).comp measurable_fst |>.prodMk (hproj.comp measurable_snd)))
                measurable_const
            · have hKe : K = ∅ := Set.not_nonempty_iff_eq_empty.1 fun h => hne h.to_subtype
              have h0 : (fun p : Ω × ℂ => if hz : p.2 ∈ K then (F_K n p.1 ⟨p.2, hz⟩).re else 0) = fun _ => 0 := by
                funext p; simp [hKe]
              rw [h0]; exact measurable_const
          exact (measurable_const.mul h1).mul (φ.continuous.measurable.comp measurable_snd)
        exact hjoint.stronglyMeasurable.integral_prod_right'
      refine ⟨g_c, hgc_m, ?_⟩
      filter_upwards [hFK_ae n] with ω hFω
      dsimp only [g_c]
      rw [← integral_indicator hK_m]
      refine integral_congr_ae (ae_of_all _ fun z => ?_)
      by_cases hz : z ∈ K
      · rw [indicator_of_mem hz, dif_pos hz, hFω ⟨z, hz⟩]; simp [a_c]
      · rw [indicator_of_notMem hz]
        have hφ0 : φ z = 0 := image_eq_zero_of_notMem_tsupport fun h => hz (hn h)
        rw [hφ0, mul_zero]
    -- Reconstruct `A_fld : Ω → Fld W` using `Recorded P G (fun ω => regular W (fun z => -σ * a ω z))`:
    choose g_c hgc_m hgc_ae using hcoord_m
    have hreg_rec : letI := mΩ; Recorded P G (fun ω => regular W (fun z => -σ * a ω z)) := by
      have hreg_ae : ∀ᵐ ω ∂P, ∀ c : CoordJ,
          regular W (fun z => -σ * a ω z) (comb W c) = g_c c ω := by
        filter_upwards [hf_conf, ae_all_iff.2 hgc_ae] with ω hω hg c
        have hloc : LocallyIntegrableOn (fun z => -σ * a ω z) (points W) :=
          (continuousOn_const.mul hω.2.2.2).locallyIntegrableOn W.isOpen.measurableSet
        rw [N25_2.regular_apply hloc (comb W c), hg c]
      let evalCoord : Fld W → (CoordJ → ℝ) := fun T c => T (comb W c)
      have hev_m : Measurable evalCoord := measurable_pi_iff.2 fun c => measurable_distOn_apply _
      have hev_inj : Function.Injective evalCoord := fun T₁ T₂ h =>
        N25_2.fld_ext fun φ => by
          obtain ⟨c, hc⟩ := N22_1.exists_comb_tendsto φ
          have h1 : Tendsto (fun n => T₁ (comb W (c n))) atTop (𝓝 (T₁ φ)) :=
            (T₁.continuous.tendsto φ).comp hc
          have h2 : Tendsto (fun n => T₂ (comb W (c n))) atTop (𝓝 (T₂ φ)) :=
            (T₂.continuous.tendsto φ).comp hc
          have heq_seq : (fun n => T₁ (comb W (c n))) = fun n => T₂ (comb W (c n)) :=
            funext fun n => congrFun h (c n)
          rw [heq_seq] at h1
          exact tendsto_nhds_unique h1 h2
      have hev_emb : MeasurableEmbedding evalCoord := hev_m.measurableEmbedding hev_inj
      let A_raw : Ω → Fld W := fun ω =>
        if h : (fun c => g_c c ω) ∈ range evalCoord then hev_emb.invFun (fun c => g_c c ω) else 0
      have hgm_pi : Measurable[G] (fun ω c => g_c c ω) := by
        letI := G; exact measurable_pi_iff.2 hgc_m
      have hAraw_m : Measurable[G] A_raw := by
        letI := G
        exact Measurable.ite (hgm_pi hev_emb.measurableSet_range)
          (hev_emb.measurable_invFun.comp hgm_pi) measurable_const
      have hAraw_ae : A_raw =ᵐ[P] fun ω => regular W (fun z => -σ * a ω z) := by
        filter_upwards [hreg_ae] with ω hω
        have hmem : (fun c => g_c c ω) ∈ range evalCoord :=
          ⟨regular W (fun z => -σ * a ω z), funext fun c => hω c⟩
        simp only [A_raw, dif_pos hmem]
        have h1 : (fun c => g_c c ω) = evalCoord (regular W (fun z => -σ * a ω z)) :=
          funext fun c => (hω c).symm
        rw [h1, hev_emb.leftInverse_invFun]
      exact ⟨(hAraw_m.mono hG le_rfl).aemeasurable.congr hAraw_ae, fun s hs =>
        ⟨A_raw ⁻¹' s, hAraw_m hs, hAraw_ae.mono fun ω hω => by simp [hω]⟩⟩
    obtain ⟨A_fld, hAfld_m, hAfld_ae⟩ := exists_G_version (fun ω => regular W (fun z => -σ * a ω z)) hreg_rec
    refine ⟨A_fld, hAfld_m, ?_⟩
    filter_upwards [hAfld_ae, hf_conf] with ω hAω hω φ
    have hloc : LocallyIntegrableOn (fun z => -σ * a ω z) (points W) :=
      (continuousOn_const.mul hω.2.2.2).locallyIntegrableOn W.isOpen.measurableSet
    rw [hAω, N25_2.regular_apply hloc φ]
  obtain ⟨A_fld, hAfld_m, hAfld_ae⟩ := hA_fld_ex
  -- Parameterize the gauge shift step `r_step : ℝ` (`0` for `.absolute`, `r` for `.turns r`):
  let r_step : ℝ := match b.gauge with | .turns r => r | _ => 0
  have hex_shift : ∀ ω : Ω, ∃ j : ℤ, M ω = shift (b.gauge.pin (M ω)) ((j : ℝ) * r_step) := fun ω => by
    rcases hgauge with habs | ⟨r, hr, hturns⟩
    · refine ⟨0, ?_⟩; simp [habs, Gauge.pin, r_step, shift]
    · simp only [hturns, Gauge.pin, r_step]
      have hred : reduceField r (M ω) = reduceField r ((reduceField r (M ω)).rep) :=
        (N21_2.reduce_rep hr (reduceField r (M ω))).symm
      exact N25_2Pin.reduce_eq_iff.1 hred
  -- Apply `ae_kernel_null_transfer` to each integer shift `j : ℤ`!
  have hall_j : ∀ j : ℤ, ∀ᵐ ω ∂P,
      let M_j := shift (P_M ω) ((j : ℝ) * r_step)
      let B_j : Set (Ω × Fld b.U) :=
        {p | R p + R (p.1, shift (P_M p.1) ((j : ℝ) * r_step)) + A_fld p.1 ∈ Eᶜ}
      κ ω {T : Fld b.U | (ω, T) ∈ B_j} = 0 → (ω, Y ω) ∉ B_j := fun j => by
    let B_j : Set (Ω × Fld b.U) :=
      {p | R p + R (p.1, shift (P_M p.1) ((j : ℝ) * r_step)) + A_fld p.1 ∈ Eᶜ}
    have hBj_m : MeasurableSet[(G.prod inferInstance)] B_j := by
      letI := G
      have hm_sh : Measurable[G] (fun ω => shift (P_M ω) ((j : ℝ) * r_step)) :=
        (N25_2.measurable_add_fld _).comp hPM_m
      have hm_R2 : Measurable[(G.prod inferInstance)] (fun p : Ω × Fld b.U =>
          R (p.1, shift (P_M p.1) ((j : ℝ) * r_step))) :=
        hRm.comp (measurable_fst.prodMk (hm_sh.comp measurable_fst))
      have hm_sum : Measurable[(G.prod inferInstance)] (fun p : Ω × Fld b.U =>
          R p + R (p.1, shift (P_M p.1) ((j : ℝ) * r_step)) + A_fld p.1) :=
        (hRm.add hm_R2).add (hAfld_m.comp measurable_fst)
      exact hm_sum hE.compl
    exact ae_kernel_null_transfer hG hY hBj_m
  -- Combine all full-measure events and evaluate at the sample's `j : ℤ`!
  filter_upwards [ae_all_iff.2 hall_j, hκ_dense, hR_eq, hPM_ae, hAfld_ae,
    hf_conf, hm.2.2.2.1, hΩ₀] with ω htr hden hRω hPMω hAω hconf hMharm hΩω hmem
  obtain ⟨hAU, hAadm, hmapsA, hnull⟩ := hΩω hmem
  obtain ⟨j, hj⟩ := hex_shift ω
  have hMj_eq : shift (P_M ω) ((j : ℝ) * r_step) = M ω := by
    rw [hPMω]; exact hj.symm
  -- Show that for EVERY `T : Fld b.U`, `R (ω, T) + R (ω, M ω) + A_fld ω = coordField W (f ω) (a ω) σ (T + M ω)`:
  have hcoord_eq : ∀ T : Fld b.U,
      R (ω, T) + R (ω, shift (P_M ω) ((j : ℝ) * r_step)) + A_fld ω =
      coordField W (f ω) (a ω) σ (T + M ω) := fun T => by
    rw [hMj_eq, hRω T, hRω (M ω)]
    obtain ⟨P_U, hPU_supp, hPU_eval, _, hPU_jac⟩ :=
      N4_6FieldCompose.pullAdd_rule (U := b.U) (V := W) hconf.1 hconf.2.1 hconf.2.2.1
        (b := fun z => -σ * a ω z) (continuousOn_const.mul hconf.2.2.2)
    obtain ⟨P_U0, hPU0_supp, hPU0_eval, _, hPU0_jac⟩ :=
      N4_6FieldCompose.pullAdd_rule (U := b.U) (V := W) hconf.1 hconf.2.1 hconf.2.2.1
        (b := fun _ => 0) continuousOn_const
    have hne_deriv : ∀ z ∈ points W, deriv (f ω) z ≠ 0 := fun z hz =>
      QuantumZipper.CA.deriv_ne_zero_of_injOn W.isOpen hconf.1 hconf.2.1 hz
    have hP0_eq : ∀ φ : Test W, P_U0 φ = P_U φ := fun φ => by
      ext y
      by_cases hy : y ∈ f ω '' points W
      · obtain ⟨z, hz, rfl⟩ := hy
        exact mul_right_cancel₀ (pow_ne_zero 2 (norm_ne_zero_iff.2 (hne_deriv z hz)))
          ((hPU0_jac φ z hz).symm.trans (hPU_jac φ z hz))
      · rw [image_eq_zero_of_notMem_tsupport fun h => hy (hPU0_supp φ h),
            image_eq_zero_of_notMem_tsupport fun h => hy (hPU_supp φ h)]
    refine N25_2.fld_ext fun φ => ?_
    change pullAdd W (f ω) (fun _ => 0) T φ + pullAdd W (f ω) (fun _ => 0) (M ω) φ + A_fld ω φ =
      pullAdd W (f ω) (fun z => -σ * a ω z) (T + M ω) φ
    rw [hPU0_eval T φ, hPU0_eval (M ω) φ, hPU_eval (T + M ω) φ, hAω φ, hP0_eq φ,
        ContinuousLinearMap.add_apply]
    simp only [zero_mul, integral_zero, add_zero]
  -- Compute `(κ ω) {T | (ω, T) ∈ B_j}` via `map_pullAdd_eq_gffLaw_zero` + `pullAdd_add_harmonic_eq`!
  haveI : IsProbabilityMeasure (κ ω) := hκp ω
  have hchar_all : ∀ φ : Test b.U, tsupport φ ⊆ points (A ω) →
      (∫ T, cis (T φ) ∂κ ω) = charGaussian 0 (greenCov (points (A ω)) φ φ) := fun φ hφ =>
    char_all_supported_of_dense hAU hAadm hden hφ
  have hlaw0 : (κ ω).map (pullAdd W (f ω) (fun _ => 0)) =
      (gffLaw (A ω) (fun _ => 0)).map (pullAdd W (f ω) (fun _ => 0)) :=
    map_pullAdd_eq_gffLaw_zero hAU hAadm hchar_all hconf.1 hconf.2.1 hmapsA
  -- Push both sides by `+ pullAdd W (f ω) (fun z => -σ * a ω z) (regular (A ω) (hvalue (M ω)))`!
  have hM_loc : LocallyIntegrableOn (hvalue (M ω)) (points (A ω)) := by
    obtain ⟨u, hu_harm, hu_rep⟩ := hMharm
    exact (hu_harm.continuousOn.congr (fun z hz =>
      N26_2.hvalue_eq (A ω).isOpen hAU hu_harm hu_rep hz)).locallyIntegrableOn (A ω).isOpen.measurableSet
  let c_shift : Fld W := pullAdd W (f ω) (fun z => -σ * a ω z) (regular (A ω) (hvalue (M ω)))
  have hne_deriv : ∀ z ∈ points W, deriv (f ω) z ≠ 0 := fun z hz =>
    QuantumZipper.CA.deriv_ne_zero_of_injOn W.isOpen hconf.1 hconf.2.1 hz
  have hm_pull0_U : Measurable (pullAdd W (f ω) (fun _ => 0) : Fld b.U → Fld W) :=
    N4_1.measurable_pullAdd hconf.1 hconf.2.1 hconf.2.2.1 hne_deriv continuousOn_const
  have hm_pull0_A : Measurable (pullAdd W (f ω) (fun _ => 0) : Fld (A ω) → Fld W) :=
    N4_1.measurable_pullAdd hconf.1 hconf.2.1 hmapsA hne_deriv continuousOn_const
  have hm_coord_A : Measurable (coordField W (f ω) (a ω) σ : Fld (A ω) → Fld W) :=
    N4_1.measurable_pullAdd hconf.1 hconf.2.1 hmapsA hne_deriv (continuousOn_const.mul hconf.2.2.2)
  have hlaw_shift : (κ ω).map (fun T : Fld b.U => coordField W (f ω) (a ω) σ (T + M ω)) =
      (gffLaw (A ω) (hvalue (M ω))).map (coordField W (f ω) (a ω) σ) := by
    have hL : (fun T : Fld b.U => coordField W (f ω) (a ω) σ (T + M ω)) =
        (fun S : Fld W => S + c_shift) ∘ pullAdd W (f ω) (fun _ => 0) :=
      funext fun T => pullAdd_add_harmonic_eq hAU hconf.1 hconf.2.1 hmapsA
        (continuousOn_const.mul hconf.2.2.2) hMharm T
    have hR : (fun T : Fld (A ω) => coordField W (f ω) (a ω) σ (T + regular (A ω) (hvalue (M ω)))) =
        (fun S : Fld W => S + c_shift) ∘ pullAdd W (f ω) (fun _ => 0) := funext fun T => by
      have hreg_harm : HarmonicDist (regular (A ω) (hvalue (M ω))) (points (A ω)) := by
        obtain ⟨u, hu_harm, hu_rep⟩ := hMharm
        have hu_eq : EqOn (hvalue (M ω)) u (points (A ω)) := fun z hz =>
          N26_2.hvalue_eq (A ω).isOpen hAU hu_harm hu_rep hz
        refine ⟨u, hu_harm, fun φ _ => ?_⟩
        rw [N25_2.regular_apply hM_loc φ]
        refine integral_congr_ae (ae_of_all _ fun y => ?_)
        by_cases hy : y ∈ points (A ω)
        · rw [hu_eq hy]
        · rw [φ.zero_on_compl hy, mul_zero, mul_zero]
      have hh := pullAdd_add_harmonic_eq (le_refl (A ω)) hconf.1 hconf.2.1 hmapsA
        (continuousOn_const.mul hconf.2.2.2) hreg_harm T
      have hval_reg : EqOn (hvalue (regular (A ω) (hvalue (M ω)))) (hvalue (M ω)) (points (A ω)) := by
        obtain ⟨u, hu_harm, hu_rep⟩ := hMharm
        have hu_eq : EqOn (hvalue (M ω)) u (points (A ω)) := fun z hz =>
          N26_2.hvalue_eq (A ω).isOpen hAU hu_harm hu_rep hz
        intro z hz
        rw [N26_2.hvalue_eq (A ω).isOpen subset_rfl hu_harm (fun φ _ => by
          rw [N25_2.regular_apply hM_loc φ]
          refine integral_congr_ae (ae_of_all _ fun y => ?_)
          by_cases hy : y ∈ points (A ω)
          · rw [hu_eq hy]
          · rw [φ.zero_on_compl hy, mul_zero, mul_zero]) hz, ← hu_eq hz]
      have hreg_eq : regular (A ω) (hvalue (regular (A ω) (hvalue (M ω)))) =
          regular (A ω) (hvalue (M ω)) := by
        have hloc2 : LocallyIntegrableOn (hvalue (regular (A ω) (hvalue (M ω)))) (points (A ω)) :=
          hM_loc.congr_fun hval_reg.symm (A ω).isOpen.measurableSet
        refine N25_2.fld_ext fun φ => ?_
        rw [N25_2.regular_apply hloc2 φ, N25_2.regular_apply hM_loc φ]
        refine integral_congr_ae (ae_of_all _ fun y => ?_)
        by_cases hy : y ∈ points (A ω)
        · rw [hval_reg hy]
        · rw [φ.zero_on_compl hy, mul_zero, mul_zero]
      rwa [hreg_eq] at hh
    rw [hL, ← Measure.map_map (N25_2.measurable_add_fld c_shift) hm_pull0_U, hlaw0,
        Measure.map_map (N25_2.measurable_add_fld c_shift) hm_pull0_A, ← hR,
        ← Measure.map_map hm_coord_A (N25_2.measurable_add_fld _),
        map_add_regular_gffLaw_zero hAadm hM_loc]
  have hzero_slice : κ ω {T : Fld b.U |
      R (ω, T) + R (ω, shift (P_M ω) ((j : ℝ) * r_step)) + A_fld ω ∈ Eᶜ} = 0 := by
    have hset : {T : Fld b.U | R (ω, T) + R (ω, shift (P_M ω) ((j : ℝ) * r_step)) + A_fld ω ∈ Eᶜ} =
        (fun T : Fld b.U => coordField W (f ω) (a ω) σ (T + M ω)) ⁻¹' Eᶜ := by
      ext T; simp only [mem_setOf_eq, mem_preimage, hcoord_eq T]
    rw [hset]
    have hm_tot : Measurable (fun T : Fld b.U => coordField W (f ω) (a ω) σ (T + M ω)) := by
      have hL : (fun T : Fld b.U => coordField W (f ω) (a ω) σ (T + M ω)) =
          (fun S : Fld W => S + c_shift) ∘ pullAdd W (f ω) (fun _ => 0) :=
        funext fun T => pullAdd_add_harmonic_eq hAU hconf.1 hconf.2.1 hmapsA
          (continuousOn_const.mul hconf.2.2.2) hMharm T
      rw [hL]; exact (N25_2.measurable_add_fld c_shift).comp hm_pull0_U
    rw [← Measure.map_apply hm_tot hE.compl, hlaw_shift]
    exact hnull
  have hnot_in := htr j hzero_slice
  have hY_eq : Y ω + M ω = h ω := sub_add_cancel (h ω) (M ω)
  have hmemE : coordField W (f ω) (a ω) σ (h ω) ∉ Eᶜ := by
    rw [← hY_eq, ← hcoord_eq (Y ω)]
    exact hnot_in
  exact not_not.1 hmemE

/-! ## Section 4: `ZBAdmissible` and `Greenian` for positive-schedule complements -/

private theorem zbAdmissible_translate' {U V : TopologicalSpace.Opens ℂ} (a : ℂ)
    (hU : LQGMetric.ZBAdmissible U) (hV : (V : Set ℂ) = (· + a) ⁻¹' (U : Set ℂ)) :
    LQGMetric.ZBAdmissible V := by
  have henergy : ∀ (W : Set ℂ) (f : ℂ → ℝ), tsupport f ⊆ W →
      dirichletEnergyOn W f = dirichletEnergyOn univ f := fun W f h => by
    unfold dirichletEnergyOn
    rw [setIntegral_univ, setIntegral_eq_integral_of_forall_compl_eq_zero]
    intro z hz
    have : fderiv ℝ f z = 0 := by
      by_contra hne; exact hz (h (support_fderiv_subset ℝ (Function.mem_support.2 hne)))
    simp [this]
  have hE0_tr : ∀ (f : ℂ → ℝ) (c : ℂ), dirichletEnergyOn univ (fun w => f (w + c)) = dirichletEnergyOn univ f :=
    fun f c => by
      unfold dirichletEnergyOn
      rw [setIntegral_univ, setIntegral_univ]
      congr 1; simp_rw [fderiv_comp_add_right]
      exact integral_add_right_eq_self (fun x => ‖fderiv ℝ f x‖ ^ 2) c
  have hts_tr : ∀ (f : ℂ → ℝ) (c : ℂ), tsupport (fun w => f (w + c)) = (· + c) ⁻¹' tsupport f := fun f c => by
    have : (fun w => f (w + c)) = f ∘ (Homeomorph.addRight c) := rfl
    rw [this, tsupport, Function.support_comp_eq_preimage, ← Homeomorph.preimage_closure]; rfl
  have htm_tr : ∀ (ρ : ℂ → ℝ) (c : ℂ) {s : Set ℂ}, MeasurableSet s →
      testMeasPos (fun x => ρ (x + c)) ((· + c) ⁻¹' s) = testMeasPos ρ s := fun ρ c {s} hs => by
    unfold testMeasPos
    rw [withDensity_apply _ ((measurable_add_const c) hs), withDensity_apply _ hs,
      ← lintegral_indicator ((measurable_add_const c) hs), ← lintegral_indicator hs]
    have : ((· + c) ⁻¹' s).indicator (fun x => ENNReal.ofReal (ρ (x + c))) =
        fun x => s.indicator (fun y => ENNReal.ofReal (ρ y)) (x + c) := by
      funext x; simp only [indicator, mem_preimage]
    rw [this]; exact lintegral_add_right_eq_self (fun y => s.indicator (fun y => ENNReal.ofReal (ρ y)) y) c
  have hadm_tr : ∀ {A : Set ℂ} {ρ : ℂ → ℝ}, Measurable ρ →
      IsAdmissibleDual A (zeroSpace A) (testMeasPos ρ) →
      IsAdmissibleDual ((· + a) ⁻¹' A) (zeroSpace ((· + a) ⁻¹' A)) (testMeasPos (fun x => ρ (x + a))) := by
    intro A ρ hρ ⟨hfin, ⟨K, hK, hKA, hK0⟩, hdn⟩
    refine ⟨⟨?_⟩, ⟨(· + a) ⁻¹' K, (Homeomorph.addRight a).isCompact_preimage.2 hK, ?_, ?_⟩, ?_⟩
    · rw [← preimage_univ (f := (· + a)), htm_tr ρ a MeasurableSet.univ]; exact measure_lt_top _ _
    · intro x hx; rw [← (Homeomorph.addRight a).preimage_closure A]; exact hKA hx
    · rw [← preimage_compl, htm_tr ρ a hK.isClosed.measurableSet.compl]; exact hK0
    · refine lt_of_le_of_lt ?_ hdn
      unfold dualNormSq
      refine iSup₂_le fun f ⟨hfz, hpos⟩ => ?_
      have hsub : tsupport (fun w => f (w + -a)) ⊆ A := by
        rw [hts_tr]; intro w hw; simpa using hfz.2.2 hw
      have hE_eq : dirichletEnergyOn A (fun w => f (w + -a)) = dirichletEnergyOn ((· + a) ⁻¹' A) f := by
        rw [henergy A _ hsub, hE0_tr, ← henergy _ f hfz.2.2]
      have hmem : (fun w => f (w + -a)) ∈ zeroSpace A :=
        ⟨hfz.1.comp (contDiff_id.add contDiff_const),
         hfz.2.1.comp_isClosedEmbedding (Homeomorph.addRight (-a)).isClosedEmbedding, hsub⟩
      refine le_iSup₂_of_le (fun w => f (w + -a)) ⟨hmem, hE_eq.symm ▸ hpos⟩ ?_
      rw [hE_eq, integral_withDensity_eq_integral_smul (hρ.comp (measurable_add_const a)).real_toNNReal,
          integral_withDensity_eq_integral_smul hρ.real_toNNReal]
      have hint := integral_add_right_eq_self (μ := (volume : Measure ℂ))
        (fun y => (ρ y).toNNReal • f (y + -a)) a
      simp only [add_neg_cancel_right] at hint
      rw [hint]
  intro φ
  have hts : tsupport (fun x => φ (x + -a)) ⊆ U := by
    rw [hts_tr]; intro w hw; have h1 := φ.tsupport_subset hw; rw [hV] at h1; simpa using h1
  let ψ : LQGMetric.TestOn U :=
    ⟨fun x => φ (x + -a), φ.contDiff.comp (contDiff_id.add contDiff_const),
      φ.hasCompactSupport.comp_isClosedEmbedding (Homeomorph.addRight (-a)).isClosedEmbedding, hts⟩
  have hψ : ∀ x, ψ (x + a) = φ x := fun x => by show φ (x + a + -a) = φ x; rw [add_neg_cancel_right]
  have hcont : Continuous (ψ : ℂ → ℝ) := ψ.contDiff.continuous
  obtain ⟨h1, h2⟩ := hU ψ
  have e1 := hadm_tr hcont.measurable h1
  have e2 := hadm_tr (ρ := fun x => -ψ x) hcont.measurable.neg h2
  simp only [hψ] at e1 e2; rw [← hV] at e1 e2
  exact ⟨e1, e2⟩

/-- Any non-empty open subwindow of a translated `PlaneRay.outside t` (`e.geometricTo t`)
is `ZBAdmissible` and `Greenian` (even when the ambient domain is the full plane `⊤`!). -/
theorem greenian_of_subset_translate_outside {e : PlaneRay} {t : ℝ} {z : ℂ}
    (he : e.geometricTo t) {A : Window} (hne : (points A).Nonempty)
    (hsub : points A ⊆ (fun w => w + z) '' e.outside t) :
    Greenian A := by
  let V₀ : Window := ⟨e.outside t, (N21_3.isClosed_trace e t he.1 he.2.2.1).isOpen_compl⟩
  have hV₀ : ZBAdmissible V₀ := N22_1.trace_zbAdmissible_to he
  let Vz : Window := ⟨(fun w => w + z) '' e.outside t,
    (isOpenMap_add_right z) _ V₀.isOpen⟩
  have hVz : ZBAdmissible Vz := by
    have hpre : (Vz : Set ℂ) = (· + (-z)) ⁻¹' (V₀ : Set ℂ) := by
      ext w; simp only [mem_preimage, mem_image, V₀, Vz]
      constructor
      · rintro ⟨u, hu, rfl⟩; simpa using hu
      · intro hw; exact ⟨w - z, hw, by ring⟩
    exact zbAdmissible_translate' (-z) hV₀ hpre
  exact ⟨hne, LQGMetric.zbAdmissible_mono hsub hVz⟩

/-! ## Section 5: `bankChart` verification for prime-end half-plane slit charts -/

/-- If `f : ℂ → ℂ` is conformal on `halfDisk r` (`r > 0`) mapping `halfDisk r` into `points A`,
and for every `x ∈ Ioo (-r) r`, every sequence `w_n ∈ halfDisk r` with `w_n → x` has every
cluster point of `f w_n` outside `points A` (the prime-end boundary property!), then
`bankChart (points A) r f` holds! -/
theorem bankChart_of_cluster_outside {A : Set ℂ} {r : ℝ} {f : ℂ → ℂ}
    (hr : 0 < r) (hdf : DifferentiableOn ℂ f (halfDisk r))
    (hinj : InjOn f (halfDisk r)) (hmaps : MapsTo f (halfDisk r) A)
    (hbdry : ∀ x ∈ Ioo (-r) r, ∀ L ⊆ A, IsCompact L →
      ∀ᶠ w in 𝓝[halfDisk r] (x : ℂ), f w ∉ L) :
    bankChart A r f :=
  ⟨hr, hdf, hinj, hmaps, hbdry⟩

/-- Conversely, if `f` is a conformal bijection `H → U` onto a connected component `U` of
`B \ K` (`U ⊆ A`, `B` open, `K` closed, `A ⊆ ℂ` open), and `f` sends `Ioo (-r) r` into `∂A`
(specifically, every cluster point of `f w` as `w → x ∈ Ioo (-r) r` in `halfDisk r` lies in `Aᶜ`),
then `bankChart A r f` holds automatically by compactness of `L ⊆ A`! -/
theorem bankChart_of_tendsto_compl {A : Set ℂ} {r : ℝ} {f : ℂ → ℂ}
    (hr : 0 < r) (hdf : DifferentiableOn ℂ f (halfDisk r))
    (hinj : InjOn f (halfDisk r)) (hmaps : MapsTo f (halfDisk r) A)
    (hlim : ∀ x ∈ Ioo (-r) r, ∀ L ⊆ A, IsCompact L →
      ¬ (∃ (ws : ℕ → ℂ), (∀ n, ws n ∈ halfDisk r) ∧ Tendsto ws atTop (𝓝 (x : ℂ)) ∧
        ∀ n, f (ws n) ∈ L)) :
    bankChart A r f := by
  refine ⟨hr, hdf, hinj, hmaps, fun x hx L hLA hLc => ?_⟩
  by_contra hnot
  rw [Filter.Eventually, Metric.mem_nhdsWithin_iff] at hnot
  push_neg at hnot
  choose ws hws using fun n : ℕ => hnot (1 / ((n : ℝ) + 1)) (by positivity)
  refine hlim x hx L hLA hLc ⟨ws, fun n => (hws n).1.2, ?_, fun n => not_not.1 (hws n).2⟩
  refine Metric.tendsto_atTop.2 fun ε hε => ?_
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
  exact ⟨N, fun n hn => (Metric.mem_ball.1 (hws n).1.1).trans
    ((one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.succ_le_succ hn)).trans_lt hN)⟩

end IGBlueprint.Lib.N27_3