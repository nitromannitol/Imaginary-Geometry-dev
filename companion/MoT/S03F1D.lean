import IGBlueprint.Lib.N21_2FinPush
import MoT.S03F1B
import MoT.S03F1C

/-!
# F1, part D: transport by conformal maps and by the reflection

`comp_free`: if the kernels agree under `f` up to functions of one variable, `h ∘ f` is free. `even_pair`:
the covariance of `(h + h ∘ conj)/√2`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S03F1

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}

/-! ## Conformal maps -/

/-- Kernels which agree up to functions of one variable have the same neutral pairings. -/
theorem pair_push {U V : Window} {K K' : ℂ → ℂ → ℝ} {f : ℂ → ℂ} (hf : Conf f V U) (hK' : Ker V K')
    {a : ℂ → ℝ} (ha : ContinuousOn a (points V))
    (hk : ∀ z ∈ points V, ∀ w ∈ points V, z ≠ w → K (f z) (f w) = K' z w + a z + a w)
    {φ : Test V} (hφ : ∫ z, φ z = 0) {ψ : Test U} (hψ : Lib.N21_2Fin.IsPush f V φ ψ) :
    pair K ψ ψ = pair K' φ φ := by
  have hpush := fun u : ℂ → ℝ => hψ.integral hf.diff hf.inj hf.maps u
  have hφi := integrable_test φ
  have hai : Integrable fun z => a z * φ z := Lib.N4_6FieldCompose.integrable_mul_test ha φ
  have e1 : pair K ψ ψ = ∫ z, ∫ w, K (f z) (f w) * φ z * φ w := by
    unfold pair
    have h1 : ∀ y, ∫ y', K y y' * ψ y * ψ y' = (∫ w, K y (f w) * φ w) * ψ y := by
      intro y
      rw [hpush fun y' => K y y' * ψ y, ← integral_mul_const]
      exact integral_congr_ae (Eventually.of_forall fun w => by simp only; ring)
    simp_rw [h1]
    rw [hpush fun y => ∫ w, K y (f w) * φ w]
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    simp only
    rw [← integral_mul_const]
    exact integral_congr_ae (Eventually.of_forall fun w => by simp only; ring)
  have hI := hK'.int φ φ
  have h2 : ∀ᵐ z ∂(volume : Measure ℂ), ∫ w, K (f z) (f w) * φ z * φ w =
      (∫ w, K' z w * φ z * φ w) + φ z * ∫ w, a w * φ w := by
    filter_upwards [hI.prod_right_ae] with z hz
    by_cases hzV : z ∈ points V
    · have h3 : (fun w => K (f z) (f w) * φ z * φ w) =ᵐ[volume] fun w =>
          (K' z w * φ z * φ w + (a z * φ z) * φ w) + φ z * (a w * φ w) := by
        filter_upwards [measure_eq_zero_iff_ae_notMem.1 ((countable_singleton z).measure_zero volume)]
          with w hw
        by_cases hwV : w ∈ points V
        · rw [hk z hzV w hwV fun h => hw h.symm]; ring
        · rw [test_off φ hwV]; ring
      rw [integral_congr_ae h3, integral_add (f := fun w => K' z w * φ z * φ w + (a z * φ z) * φ w)
        (hz.add (hφi.const_mul _)) (hai.const_mul _),
        integral_add hz (hφi.const_mul _), integral_const_mul, integral_const_mul, hφ, mul_zero,
        add_zero]
    · simp [test_off φ hzV]
  rw [e1, integral_congr_ae h2, integral_add hI.integral_prod_left (hφi.mul_const _),
    integral_mul_const, hφ, zero_mul, add_zero]
  rfl

theorem measurable_comp {U V : Window} {f : ℂ → ℂ} (hf : Conf f V U) :
    Measurable (comp V f : Fld U → Fld V) :=
  Lib.N25_6.measurable_pullAdd_window hf.diff hf.inj hf.maps continuousOn_const

theorem comp_free {U V : Window} {K K' : ℂ → ℂ → ℝ} {f : ℂ → ℂ} (hf : Conf f V U) (hK' : Ker V K')
    {a : ℂ → ℝ} (ha : ContinuousOn a (points V))
    (hk : ∀ z ∈ points V, ∀ w ∈ points V, z ≠ w → K (f z) (f w) = K' z w + a z + a w)
    {h : Ω → Fld U} (hh : IsFree U K P h) : IsFree V K' P fun ω => comp V f (h ω) := by
  refine ⟨hh.prob, (measurable_comp hf).comp_aemeasurable hh.meas, fun φ hφ => ?_⟩
  obtain ⟨ψ, hψ, -⟩ := Lib.N21_2Fin.exists_push hf.diff hf.inj hf.maps φ
  have e (ω : Ω) : comp V f (h ω) φ = h ω ψ := by
    unfold comp
    rw [hψ.apply hf.diff hf.inj hf.maps continuousOn_const]
    simp
  have h0 : ∫ z, ψ z = 0 := by
    have := hψ.integral hf.diff hf.inj hf.maps fun _ => 1
    simpa [hφ] using this
  simp only [e]
  rw [hh.char ψ h0, pair_push hf hK' ha hk hφ hψ]

/-- Restriction to a smaller window. -/
theorem restrict_eval {U V : Window} (hVU : V ≤ U) (h : Fld U) (φ : Test V) :
    restrictField V h φ = h (asTest U φ) := Lib.N2_3R.restrictField_apply hVU h φ

theorem asTest_apply {U V : Window} (hVU : V ≤ U) (φ : Test V) (z : ℂ) : asTest U φ z = φ z := by
  rw [Lib.N2_3R.asTest_eq hVU]
  simp [Lib.N2_3R.incl, TestFunction.monoCLM_apply, hVU]

theorem IsFree.restrict {U V : Window} (hVU : V ≤ U) {K : ℂ → ℂ → ℝ} {h : Ω → Fld U}
    (hh : IsFree U K P h) : IsFree V K P fun ω => restrictField V (h ω) := by
  refine ⟨hh.prob, (Lib.N2_3R.measurable_restrictField hVU).comp_aemeasurable hh.meas, fun φ hφ => ?_⟩
  have e : (asTest U φ : ℂ → ℝ) = φ := funext (asTest_apply hVU φ)
  simp only [restrict_eval hVU]
  rw [hh.char _ (by rw [e]; exact hφ), e]

theorem IsGauss.restrict {U V : Window} (hVU : V ≤ U) {K : ℂ → ℂ → ℝ} {h : Ω → Fld U}
    (hh : IsGauss U K P h) : IsGauss V K P fun ω => restrictField V (h ω) := by
  refine ⟨hh.prob, (Lib.N2_3R.measurable_restrictField hVU).comp_aemeasurable hh.meas, fun φ => ?_⟩
  have e : (asTest U φ : ℂ → ℝ) = φ := funext (asTest_apply hVU φ)
  simp only [restrict_eval hVU]
  rw [hh.char _, e]

/-! ## The reflection -/

section Even
variable {U V : Window}

/-- `φ ∘ conj` as a test on a symmetric window. -/
theorem exists_flip (hU : MapsTo star (points U) (points U)) (hVU : V ≤ U) (φ : Test V) :
    ∀ z, asTest U (fun z => φ (star z)) z = φ (star z) := by
  have hex : ∃ ψ : Test U, ∀ z, ψ z = φ (star z) :=
    ⟨Lib.N76_1Reflection.conjTest hU (asTest U φ), fun z => asTest_apply hVU φ (star z)⟩
  exact Classical.epsilon_spec hex

theorem conjFld_eval (hU : MapsTo star (points U) (points U)) (hVU : V ≤ U) (h : Fld U) (φ : Test V) :
    conjFld V h φ = h (asTest U fun z => φ (star z)) := by
  have hex : ∃ k : Fld V, ∀ φ : Test V, k φ = h (asTest U fun z => φ (star z)) := by
    refine ⟨(h.comp (Lib.N76_1Reflection.conjTest hU)).comp (Lib.N2_3R.incl V U), fun φ => ?_⟩
    show h (Lib.N76_1Reflection.conjTest hU (Lib.N2_3R.incl V U φ)) = _
    congr 1
    ext z
    rw [exists_flip hU hVU, ← Lib.N2_3R.asTest_eq hVU]
    exact asTest_apply hVU φ (star z)
  exact Classical.epsilon_spec hex φ

/-- The test `(φ + φ ∘ conj)/√2`. -/
def evenTest (U : Window) (φ : Test V) : Test U :=
  (√2)⁻¹ • (asTest U φ + asTest U fun z => φ (star z))

theorem evenFld_eval (hU : MapsTo star (points U) (points U)) (hVU : V ≤ U) (h : Fld U) (φ : Test V) :
    evenFld V h φ = h (evenTest U φ) := by
  unfold evenTest
  rw [map_smul, map_add, ← restrict_eval hVU, ← conjFld_eval hU hVU]
  rfl

theorem measurable_evenFld (hU : MapsTo star (points U) (points U)) (hVU : V ≤ U) :
    Measurable (evenFld V : Fld U → Fld V) := by
  refine Lib.N2_3R.measurable_fld_iff.2 fun φ => ?_
  simp only [evenFld_eval hU hVU]
  exact measurable_eval _

theorem integral_evenTest (hU : MapsTo star (points U) (points U)) (hVU : V ≤ U) (φ : Test V) :
    ∫ z, evenTest U φ z = (√2)⁻¹ * (2 * ∫ z, φ z) := by
  show ∫ z, (√2)⁻¹ * (asTest U φ z + asTest U (fun z => φ (star z)) z) = _
  rw [integral_const_mul, integral_add (integrable_test _) (integrable_test _)]
  simp only [asTest_apply hVU, exists_flip hU hVU]
  rw [integral_star fun z => φ z, two_mul]

/-- **Covariance of the even part**: `K(z,w) + K(z,w̄)`. -/
theorem even_pair (hU : MapsTo star (points U) (points U)) (hVU : V ≤ U) {K : ℂ → ℂ → ℝ}
    (hK : Ker U K) (hs : ∀ z w, K (star z) (star w) = K z w) (φ : Test V) :
    pair K (evenTest U φ) (evenTest U φ) = pair (fun z w => K z w + K z (star w)) φ φ := by
  set φ₁ := asTest U φ with h1
  set φ₂ := asTest U fun z => φ (star z) with h2
  have e1 : ∀ z, φ₁ z = φ z := asTest_apply hVU φ
  have e2 : ∀ z, φ₂ z = φ (star z) := exists_flip hU hVU φ
  have h22 : pair K φ₂ φ₂ = pair K φ₁ φ₁ := by
    unfold pair
    simp only [e1, e2]
    rw [← integral_star]
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    simp only [star_star]
    rw [← integral_star]
    simp only [star_star, hs]
  have hmix : Integrable (fun p : ℂ × ℂ => K p.1 (star p.2) * φ p.1 * φ p.2)
      (volume.prod volume) := by
    refine (((MeasurePreserving.id (volume : Measure ℂ)).prod
      measurePreserving_star).integrable_comp_of_integrable (hK.int φ₁ φ₂)).congr
      (Eventually.of_forall fun p => ?_)
    simp [Function.comp_apply, e1, e2]
  have h12 : pair K φ₁ φ₂ = ∫ p : ℂ × ℂ, K p.1 (star p.2) * φ p.1 * φ p.2 ∂(volume.prod volume) := by
    rw [integral_prod _ hmix]
    unfold pair
    simp only [e1, e2]
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    simp only
    rw [← integral_star]
    simp only [star_star]
  have h11 : Integrable (fun p : ℂ × ℂ => K p.1 p.2 * φ p.1 * φ p.2) (volume.prod volume) := by
    have := hK.int φ₁ φ₁
    simpa only [e1] using this
  have hsum : pair (fun z w => K z w + K z (star w)) φ φ = pair K φ₁ φ₁ + pair K φ₁ φ₂ := by
    rw [h12, pair_prod hK]
    simp only [e1]
    rw [← integral_add h11 hmix, integral_prod (fun p : ℂ × ℂ => K p.1 p.2 * φ p.1 * φ p.2 +
      K p.1 (star p.2) * φ p.1 * φ p.2) (h11.add hmix)]
    unfold pair
    simp only [add_mul]
  unfold evenTest
  rw [pair_smul_smul hK, pair_add_add hK, ← h1, ← h2, h22, hsum, inv_pow,
    Real.sq_sqrt (by norm_num)]
  ring

/-- Even part of a free field on a symmetric window. -/
theorem IsFree.even (hU : MapsTo star (points U) (points U)) (hVU : V ≤ U) {K : ℂ → ℂ → ℝ}
    (hK : Ker U K) (hs : ∀ z w, K (star z) (star w) = K z w) {h : Ω → Fld U} (hh : IsFree U K P h) :
    IsFree V (fun z w => K z w + K z (star w)) P fun ω => evenFld V (h ω) := by
  refine ⟨hh.prob, (measurable_evenFld hU hVU).comp_aemeasurable hh.meas, fun φ hφ => ?_⟩
  simp only [evenFld_eval hU hVU]
  rw [hh.char _ (by rw [integral_evenTest hU hVU, hφ]; ring), even_pair hU hVU hK hs]

/-- Even part of a Gaussian field on a symmetric window (also for zero boundary values). -/
theorem IsGauss.even (hU : MapsTo star (points U) (points U)) (hVU : V ≤ U) {K : ℂ → ℂ → ℝ}
    (hK : Ker U K) (hs : ∀ z w, K (star z) (star w) = K z w) {h : Ω → Fld U} (hh : IsGauss U K P h) :
    IsGauss V (fun z w => K z w + K z (star w)) P fun ω => evenFld V (h ω) := by
  refine ⟨hh.prob, (measurable_evenFld hU hVU).comp_aemeasurable hh.meas, fun φ => ?_⟩
  simp only [evenFld_eval hU hVU]
  rw [hh.char _, even_pair hU hVU hK hs]

end Even

/-- F1 (a). -/
theorem free_even_aux {G : Ω → PlaneField} (hG : IsFree ⊤ kerC P G) :
    IsFree hWin kerH P fun ω => evenFld hWin (G ω) := by
  have hT : MapsTo star (points (⊤ : Window)) (points (⊤ : Window)) := fun z _ => mem_univ (star z)
  have h := hG.even (V := hWin) hT le_top (ker_kerC ⊤)
    fun z w => by unfold kerC; rw [norm_star_sub]
  have e : (fun z w => kerC z w + kerC z (star w)) = kerH := by
    funext z w; rw [kerH_eq]
  rwa [e] at h

end MoT.S03F1
