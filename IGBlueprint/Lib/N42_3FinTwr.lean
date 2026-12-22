import IGBlueprint.Lib.CondKernelAe
import InteractingSLE.Spec.Exist.StagedLawData
import InteractingSLE.Spec.Restart.ChartGauss

/-!
# Node 42.3: two conditional Gaussian descriptions of one field

`same_char`: if a bounded variable has conditional means of the same constant modulus given two observations, and the coarse one
is known from the fine one on an event, then the two means agree there. `fine_gff`: so if the field `X` is Gaussian with the word
`β (r ω)` given `r`, and Gaussian with some data given the finer `d`, then it has the word `β (r ω)` also given `d`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology ComplexConjugate
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N42_3Fin

open InteractingSLE InteractingSLE.Restart LQGMetric

variable {Ω : Type} {𝒢 𝒟 : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

theorem eq_of_re {a b : ℂ} {V : ℝ} (ha : ‖a‖ = V) (hb : ‖b‖ = V) (h : V ^ 2 ≤ (conj a * b).re) : b = a := by
  have h1 : ‖b - a‖ ^ 2 ≤ 0 := by
    have h2 : ‖b - a‖ ^ 2 = ‖a‖ ^ 2 + ‖b‖ ^ 2 - 2 * (conj a * b).re := by
      rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
      simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.conj_re, Complex.conj_im]
      ring
    rw [h2, ha, hb]
    linarith
  have h3 : ‖b - a‖ = 0 := by
    have := norm_nonneg (b - a)
    nlinarith
  exact sub_eq_zero.1 (norm_eq_zero.1 h3)

open scoped Classical in
theorem same_char (h𝒢 : 𝒢 ≤ mΩ) (h𝒟 : 𝒟 ≤ mΩ) {f g₁ g₃ : Ω → ℂ} {M B : Set Ω}
    (hM : MeasurableSet[𝒢] M) (hB : MeasurableSet[𝒟] B) (hMB : M =ᵐ[P] B) (hf : AEStronglyMeasurable f P)
    (hf1 : ∀ ω, ‖f ω‖ ≤ 1) (hg₁ : StronglyMeasurable[𝒢] g₁) (hg₃ : StronglyMeasurable[𝒟] g₃)
    (h1 : ∀ᵐ ω ∂P, ω ∈ M → P[f|𝒢] ω = g₁ ω) (he : ∀ᵐ ω ∂P, ω ∈ B → g₁ ω = g₃ ω) {V : ℝ} (hV : 0 ≤ V) (n1 : ∀ ω, ‖g₁ ω‖ = V)
    (n2 : ∀ᵐ ω ∂P, ω ∈ B → ‖P[f|𝒟] ω‖ = V) : ∀ᵐ ω ∂P, ω ∈ B → P[f|𝒟] ω = g₁ ω := by
  have hfi : Integrable f P := Integrable.of_bound hf 1 (ae_of_all _ hf1)
  set q : Ω → ℂ := M.indicator fun ω => conj (g₁ ω) with hq
  set q' : Ω → ℂ := B.indicator fun ω => conj (g₃ ω) with hq'
  have qm : StronglyMeasurable[𝒢] q := (Complex.continuous_conj.comp_stronglyMeasurable hg₁).indicator hM
  have qm' : StronglyMeasurable[𝒟] q' := (Complex.continuous_conj.comp_stronglyMeasurable hg₃).indicator hB
  have hqq : q =ᵐ[P] q' := by
    filter_upwards [hMB.mem_iff, he] with ω a1 a2
    by_cases h : ω ∈ B
    · rw [hq, hq', indicator_of_mem (a1.2 h), indicator_of_mem h, a2 h]
    · rw [hq, hq', indicator_of_notMem (fun h' => h (a1.1 h')), indicator_of_notMem h]
  have qb : ∀ ω, ‖q ω‖ ≤ V := fun ω => by
    rw [hq]
    refine (norm_indicator_le_norm_self _ _).trans ?_
    rw [RCLike.norm_conj, n1]
  have hqf : Integrable (fun ω => q ω * f ω) P := by
    refine Integrable.of_bound ((qm.mono h𝒢).aestronglyMeasurable.mul hf) V (ae_of_all _ fun ω => ?_)
    rw [norm_mul]
    nlinarith [qb ω, hf1 ω, norm_nonneg (q ω), norm_nonneg (f ω)]
  have hqf' : Integrable (fun ω => q' ω * f ω) P := hqf.congr (hqq.mono fun ω h => by simp only [h])
  have e1 : ∫ ω, q ω * f ω ∂P = ∫ ω, M.indicator (fun _ => ((V ^ 2 : ℝ) : ℂ)) ω ∂P := by
    rw [← integral_condExp h𝒢]
    refine integral_congr_ae ?_
    have h2 := condExp_bilin_of_stronglyMeasurable_left (m := 𝒢) (μ := P) (ContinuousLinearMap.mul ℝ ℂ) qm hqf hfi
    filter_upwards [h2, h1] with ω a1 a2
    refine a1.trans ?_
    show q ω * P[f|𝒢] ω = _
    by_cases h : ω ∈ M
    · rw [hq, indicator_of_mem h, indicator_of_mem h, a2 h, ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq, n1]
    · rw [hq, indicator_of_notMem h, indicator_of_notMem h, zero_mul]
  have e2 : ∫ ω, q' ω * f ω ∂P = ∫ ω, q' ω * P[f|𝒟] ω ∂P := by
    rw [← integral_condExp h𝒟]
    exact integral_congr_ae (condExp_bilin_of_stronglyMeasurable_left (m := 𝒟) (μ := P) (ContinuousLinearMap.mul ℝ ℂ) qm' hqf' hfi)
  have e3 : ∫ ω, q ω * f ω ∂P = ∫ ω, q' ω * f ω ∂P := integral_congr_ae (hqq.mono fun ω h => by simp only [h])
  have hi2 : Integrable (fun ω => q' ω * P[f|𝒟] ω) P := by
    have h2 := condExp_bilin_of_stronglyMeasurable_left (m := 𝒟) (μ := P) (ContinuousLinearMap.mul ℝ ℂ) qm' hqf' hfi
    exact (integrable_condExp (m := 𝒟) (μ := P) (f := fun ω => q' ω * f ω)).congr h2
  have hi1 : Integrable (M.indicator fun _ : Ω => ((V ^ 2 : ℝ) : ℂ)) P := (integrable_const _).indicator (h𝒢 _ hM)
  set F : Ω → ℝ := fun ω => (M.indicator (fun _ => ((V ^ 2 : ℝ) : ℂ)) ω - q' ω * P[f|𝒟] ω).re with hF
  have hF0 : ∫ ω, F ω ∂P = 0 := by
    have h2 : ∫ ω, (M.indicator (fun _ => ((V ^ 2 : ℝ) : ℂ)) ω - q' ω * P[f|𝒟] ω) ∂P = 0 := by
      rw [integral_sub hi1 hi2, ← e1, ← e2, e3, sub_self]
    have h3 := integral_re (hi1.sub hi2)
    refine h3.trans ?_
    have h4 : ∫ ω, ((M.indicator fun _ => ((V ^ 2 : ℝ) : ℂ)) - fun ω => q' ω * P[f|𝒟] ω) ω ∂P = 0 := h2
    rw [h4]
    rfl
  have hkey : ∀ᵐ ω ∂P, F ω = if ω ∈ B then V ^ 2 - (conj (g₁ ω) * P[f|𝒟] ω).re else 0 := by
    filter_upwards [hMB.mem_iff, he] with ω a1 a2
    by_cases h : ω ∈ B
    · rw [hF, ite_eq_left h, hq']
      simp only
      rw [indicator_of_mem (a1.2 h), indicator_of_mem h, ← a2 h, Complex.sub_re, Complex.ofReal_re]
    · rw [hF, ite_eq_right h, hq']
      simp only
      rw [indicator_of_notMem (fun h' => h (a1.1 h')), indicator_of_notMem h, zero_mul, sub_zero, Complex.zero_re]
  have hFn : 0 ≤ᵐ[P] F := by
    filter_upwards [hkey, n2] with ω a1 a2
    rw [a1]
    split_ifs with h
    · have h2 := Complex.re_le_norm (conj (g₁ ω) * P[f|𝒟] ω)
      rw [norm_mul, RCLike.norm_conj, n1, a2 h] at h2
      show 0 ≤ V ^ 2 - _
      nlinarith
    · exact le_rfl
  have h5 := (integral_eq_zero_iff_of_nonneg_ae hFn (hi1.sub hi2).re).1 hF0
  filter_upwards [h5, hkey, n2] with ω a1 a2 a3 h
  have a4 : F ω = 0 := a1
  rw [a2, ite_eq_left h] at a4
  exact eq_of_re (n1 ω) (a3 h) (by linarith)

theorem norm_gaussCF (c : BoundaryWord) (φ : TestOn upperHalfPlaneOpens) :
    ‖gaussCF c φ‖ = Real.exp (-(QuantumZipper.zeroGFFTestCov (upperHalfPlaneOpens : Set ℂ) φ φ) / 2) := by
  unfold gaussCF
  rw [Complex.norm_exp]
  congr 1
  simp
  ring

/-- The law of a field from its characteristic values on the rational tests. -/
theorem gff_of_char {Q : Measure Ω} [IsProbabilityMeasure Q] {X : Ω → DistOn upperHalfPlaneOpens} (hX : Measurable X)
    {c : BoundaryWord} (hc : c.IsSorted)
    (h : ∀ q : RatComb, ∫ ω, Complex.exp (Complex.I * (X ω (ratComb upperHalfPlaneOpens q) : ℂ)) ∂Q =
      gaussCF c (ratComb upperHalfPlaneOpens q)) : IsGFFWithBoundaryData Q X c.fn c.jumps := by
  have h1 := c.isGFFWithBoundaryData_gffLaw hc
  have h2 : IsProbabilityMeasure c.gffLaw := inferInstance
  have : IsProbabilityMeasure (Q.map X) :=
    (Measure.isProbabilityMeasure_map_iff hX.aemeasurable).2 inferInstance
  have h3 : Q.map X = c.gffLaw := ext_of_integral_cexp_ratComb fun q => by
    rw [← gaussCF_eq_integral, ← h q, integral_map hX.aemeasurable]
    exact (Complex.measurable_exp.comp (measurable_const.mul (Complex.measurable_ofReal.comp
      (measurable_distOn_apply _)))).aestronglyMeasurable
  refine ⟨hX, fun u hu => ?_⟩
  have h4 := h1.2 u hu
  rw [← h3] at h4
  exact isZBGFFProcess_comp hX h4

/-- **The word given the finer observation.** -/
theorem fine_gff [StandardBorelSpace Ω] {S D : Type} [MeasurableSpace S] [MeasurableSpace D] {r : Ω → S} (hr : Measurable r)
    {d : Ω → D} (hd : Measurable d) {TS : Set S} (hTS : MeasurableSet TS) {B' : Set D} (hB' : MeasurableSet B')
    (hMB : r ⁻¹' TS =ᵐ[P] d ⁻¹' B') {ρ : D → S} (hρ : Measurable ρ) (hrd : ∀ᵐ ω ∂P, d ω ∈ B' → r ω = ρ (d ω))
    {β : S → BoundaryWord} (hβ : Measurable β) (hs : ∀ᵐ ω ∂P, r ω ∈ TS → (β (r ω)).IsSorted)
    {X : Ω → DistOn upperHalfPlaneOpens} (hX : Measurable X)
    (h1 : ∀ φ : TestOn upperHalfPlaneOpens, ∀ᵐ ω ∂P, r ω ∈ TS →
      P[fun ω' => Complex.exp (Complex.I * (X ω' φ : ℂ)) | MeasurableSpace.comap r inferInstance] ω = gaussCF (β (r ω)) φ)
    (h2 : ∀ᵐ ω₀ ∂P, d ω₀ ∈ B' → ∃ c : BoundaryWord, c.IsSorted ∧
      IsGFFWithBoundaryData (condExpKernel P (MeasurableSpace.comap d inferInstance) ω₀) X c.fn c.jumps) :
    ∀ᵐ ω₀ ∂P, d ω₀ ∈ B' → IsGFFWithBoundaryData (condExpKernel P (MeasurableSpace.comap d inferInstance) ω₀) X
      (β (r ω₀)).fn (β (r ω₀)).jumps := by
  have hm : ∀ φ : TestOn upperHalfPlaneOpens, Measurable fun ω => Complex.exp (Complex.I * (X ω φ : ℂ)) := fun φ =>
    Complex.measurable_exp.comp (measurable_const.mul (Complex.measurable_ofReal.comp ((measurable_distOn_apply φ).comp hX)))
  have hn : ∀ (φ : TestOn upperHalfPlaneOpens) (ω : Ω), ‖Complex.exp (Complex.I * (X ω φ : ℂ))‖ ≤ 1 := fun φ ω =>
    (Complex.norm_exp_I_mul_ofReal _).le
  have hce : ∀ φ : TestOn upperHalfPlaneOpens,
      P[fun ω' => Complex.exp (Complex.I * (X ω' φ : ℂ)) | MeasurableSpace.comap d inferInstance] =ᵐ[P] fun ω₀ =>
        ∫ ω, Complex.exp (Complex.I * (X ω φ : ℂ)) ∂condExpKernel P (MeasurableSpace.comap d inferInstance) ω₀ := fun φ =>
    condExp_ae_eq_integral_condExpKernel hd.comap_le (Integrable.of_bound (hm φ).aestronglyMeasurable 1 (ae_of_all _ (hn φ)))
  have key : ∀ᵐ ω₀ ∂P, ∀ q : RatComb, d ω₀ ∈ B' →
      ∫ ω, Complex.exp (Complex.I * (X ω (ratComb upperHalfPlaneOpens q) : ℂ))
        ∂condExpKernel P (MeasurableSpace.comap d inferInstance) ω₀ = gaussCF (β (r ω₀)) (ratComb upperHalfPlaneOpens q) := by
    refine ae_all_iff.2 fun q => ?_
    set φ := ratComb upperHalfPlaneOpens q
    have hg : Measurable fun s => gaussCF (β s) φ := (measurable_gaussCF φ).comp hβ
    have h3 := same_char (P := P) hr.comap_le hd.comap_le (M := r ⁻¹' TS) (B := d ⁻¹' B')
      (g₁ := fun ω => gaussCF (β (r ω)) φ) (g₃ := fun ω => gaussCF (β (ρ (d ω))) φ) ⟨TS, hTS, rfl⟩ ⟨B', hB', rfl⟩ hMB
      (hm φ).aestronglyMeasurable (hn φ) (hg.comp (comap_measurable r)).stronglyMeasurable
      ((hg.comp hρ).comp (comap_measurable d)).stronglyMeasurable (h1 φ)
      (hrd.mono fun ω a h => by simp only [a h]) (Real.exp_pos _).le (fun ω => norm_gaussCF _ φ) (by
        filter_upwards [hce φ, h2] with ω a1 a2 h
        obtain ⟨c, hc, hG⟩ := a2 h
        rw [a1, Exist.StagedLaw.integral_cexp_eq_gaussCF hc hG φ]
        exact norm_gaussCF _ φ)
    filter_upwards [h3, hce φ] with ω a1 a2 h
    rw [← a2]
    exact a1 h
  filter_upwards [key, hs, hMB.mem_iff] with ω a1 a2 a3 h
  exact gff_of_char hX (a2 (a3.2 h)) fun q => a1 q h

end IGBlueprint.Lib.N42_3Fin
