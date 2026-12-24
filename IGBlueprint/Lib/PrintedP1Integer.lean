import IGBlueprint.Lib.N22_1FinIdx
import IGBlueprint.Lib.N22_1FinIota
import IGBlueprint.Lib.N22_1GroundSource
import IGBlueprint.Lib.N26_1FinRecover
import IGBlueprint.Lib.N29_7TerminalLimit

/-!
# Readings of a field along tests of small variance

* `tendsto_dif`: under a Green conditional kernel given a record, the difference of the field and
  its mean tends to zero along tests chosen from the record with summable variances.
* `tendsto_grounded`: a grounded mean reads, along tests of vanishing variance which approach the
  trace, as the prescribed harmonic function.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology TopologicalSpace
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.PrintedIV

open IGBlueprint IGBlueprint.Lib.N22_1Fin LQGMetric QuantumZipper

variable {U : Window}

/-- A test of the window as a test of the plane. -/
def planeT (φ : Test U) : TestC := ⟨φ, φ.contDiff, φ.hasCompactSupport, subset_univ _⟩

/-- A nonempty open set on which the Green form is defined on every test. -/
def AnchAt (A : Set ℂ) : Prop := ∃ B : Opens ℂ, (B : Set ℂ) = A ∧ Anch B ∧ (B : Set ℂ).Nonempty

theorem AnchAt.nonneg {A : Set ℂ} (hA : AnchAt A) (φ : Test U) : 0 ≤ greenCov A φ φ := by
  obtain ⟨B, rfl, hB, hne⟩ := hA
  exact gc_nonneg (A := B) hB hne (planeT φ)

theorem AnchAt.abs_le {A : Set ℂ} (hA : AnchAt A) (φ ψ : Test U) :
    |greenCov A φ ψ| ≤ √(greenCov A φ φ) * √(greenCov A ψ ψ) := by
  obtain ⟨B, rfl, hB, hne⟩ := hA
  exact gc_abs_le (A := B) hB hne (planeT φ) (planeT ψ)

theorem anchAt_diff {K : Set ℂ} (hKc : IsClosed K) (hK : IsConnected K) (h0 : (0 : ℂ) ∈ K)
    (hz : ∃ z ∈ K, z ≠ 0) (hne : (points U \ K).Nonempty) : AnchAt (points U \ K) := by
  let B : Opens ℂ := U ⊓ ⟨Kᶜ, hKc.isOpen_compl⟩
  have e : (B : Set ℂ) = points U \ K := rfl
  exact ⟨B, e, (anch_compl hKc hK h0 hz).mono inf_le_right, e ▸ hne⟩

theorem measurable_apply_fld (φ : Test U) : Measurable fun g : Fld U => g φ :=
  (measurable_pi_apply φ).comp (comap_measurable fun (g : Fld U) (ψ : Test U) => g ψ)

variable {Ω H : Type} [mΩ : MeasurableSpace Ω] [MeasurableSpace H] {P : Measure Ω}
  [IsProbabilityMeasure P] {F : Ω → H} {h M : Ω → Fld U} {A : Ω → Set ℂ}

/-- A measurable function of a version of the record is read from the record. -/
theorem measurable_read (hF : AEMeasurable F P) {c : H → ℕ} (hc : Measurable c) :
    Measurable[readSigma P F] fun x => c (hF.mk F x) := by
  intro S _
  have hS : MeasurableSet S := trivial
  refine mem_readSigma.2 ⟨(hc.comp hF.measurable_mk) hS, c ⁻¹' S, hc hS, ?_⟩
  filter_upwards [hF.ae_eq_mk] with x hx
  rw [hx]
  rfl

/-- **One test.** The field minus its mean is conditionally centred Gaussian given the record. -/
theorem cg_of_green (hh : AEMeasurable h P) (hg : GreenGiven P (readSigma P F) h M A)
    (hA : ∀ᵐ x ∂P, AnchAt (A x)) (φ : Test U) :
    CG P (readSigma P F) (fun x => h x φ - M x φ) (fun x => greenCov (A x) φ φ) := by
  have hG := IGBlueprint.Lib.N21_3.readSigma_le P F
  have hp : Measurable fun g : Fld U => g φ := measurable_apply_fld φ
  have hhm : AEMeasurable (fun x => h x φ) P := hp.comp_aemeasurable hh
  have hMm : AEMeasurable (fun x => M x φ) P := hp.comp_aemeasurable hg.1
  have hMG : AEStronglyMeasurable[readSigma P F] (fun x => M x φ) P :=
    aesm_of_known hMm fun B hB => hg.2.1 _ (hp hB)
  have hv : AEStronglyMeasurable[readSigma P F] (fun x => greenCov (A x) φ φ) P := by
    refine ⟨fun x => -2 * Real.log ‖(P[fun ω => cis (h ω φ) | readSigma P F]) x‖, ?_, ?_⟩
    · have key : ∀ g : Ω → ℂ, StronglyMeasurable[readSigma P F] g →
          StronglyMeasurable[readSigma P F] fun x => -2 * Real.log ‖g x‖ := fun g hg' => by
        letI := readSigma P F
        exact ((Real.measurable_log.comp hg'.measurable.norm).const_mul _).stronglyMeasurable
      exact key _ stronglyMeasurable_condExp
    · filter_upwards [hg.2.2 φ] with x hx
      rw [hx, norm_charGaussian, Real.log_exp]
      ring
  refine ⟨hhm.sub hMm, hv, hA.mono fun x hx => hx.nonneg φ, fun s S hS => ?_⟩
  have hcis : ∀ x, cis ((s • φ : Test U) |> h x) = cis (s * h x φ) := fun x => by
    rw [map_smul, smul_eq_mul]
  have h1 : P[fun x => cis (s * h x φ) | readSigma P F] =ᵐ[P]
      fun x => charGaussian (s * M x φ) (s ^ 2 * greenCov (A x) φ φ) := by
    have h2 := hg.2.2 (s • φ)
    simp only [hcis] at h2
    refine h2.trans (Eventually.of_forall fun x => ?_)
    have e2 : M x (s • φ) = s * M x φ := by rw [map_smul, smul_eq_mul]
    have e3 : greenCov (A x) (s • φ : Test U) (s • φ : Test U) = s ^ 2 * greenCov (A x) φ φ :=
      IGBlueprint.Lib.N29_7.Limit.zeroGFFTestCov_smul_any _ _ _
    show charGaussian _ _ = charGaussian _ _
    rw [e2, e3]
  set u : Ω → ℂ := fun x => cis (-(s * M x φ)) with hu_def
  have hu : AEStronglyMeasurable[readSigma P F] u P :=
    continuous_cis'.comp_aestronglyMeasurable ((hMG.const_mul s).neg)
  have hc : Integrable (fun x => cis (s * h x φ)) P :=
    Integrable.of_bound (continuous_cis'.measurable.comp_aemeasurable
      (hhm.const_mul s)).aestronglyMeasurable 1 (Eventually.of_forall fun x => (norm_cis1 _).le)
  have hprod : Integrable (fun x => u x * cis (s * h x φ)) P := by
    refine Integrable.of_bound ((hu.mono hG).mul hc.1) 1 (Eventually.of_forall fun x => ?_)
    rw [norm_mul, hu_def, norm_cis1, norm_cis1, mul_one]
  have hpull : P[fun x => u x * cis (s * h x φ) | readSigma P F] =ᵐ[P]
      fun x => u x * (P[fun x => cis (s * h x φ) | readSigma P F]) x :=
    condExp_bilin_of_aestronglyMeasurable_left (ContinuousLinearMap.mul ℝ ℂ) hu hprod hc
  calc ∫ x in S, cis (s * (h x φ - M x φ)) ∂P
      = ∫ x in S, u x * cis (s * h x φ) ∂P := by
        refine integral_congr_ae (Eventually.of_forall fun x => ?_)
        show cis (s * (h x φ - M x φ)) = cis (-(s * M x φ)) * cis (s * h x φ)
        rw [mul_sub, cis_sub']
    _ = ∫ x in S, (P[fun x => u x * cis (s * h x φ) | readSigma P F]) x ∂P :=
        (setIntegral_condExp hG hprod hS).symm
    _ = _ := by
        refine integral_congr_ae (ae_restrict_of_ae ?_)
        filter_upwards [hpull, h1] with x hx hx1
        rw [hx, hx1, hu_def]
        unfold cis charGaussian
        rw [← Complex.exp_add, Complex.ofReal_exp]
        congr 1
        push_cast
        ring

/-- **Tests of summable variance.** The tests may be chosen from the record. -/
theorem tendsto_dif (hh : AEMeasurable h P) (hg : GreenGiven P (readSigma P F) h M A)
    (hA : ∀ᵐ x ∂P, AnchAt (A x)) (T : ℕ → Test U) (ix : ℕ → Ω → ℕ)
    (hix : ∀ k, Measurable[readSigma P F] (ix k))
    (hs : ∀ᵐ x ∂P, ∑' k, ENNReal.ofReal (greenCov (A x) (T (ix k x)) (T (ix k x))) < ⊤) :
    ∀ᵐ x ∂P, Tendsto (fun k => h x (T (ix k x)) - M x (T (ix k x))) atTop (𝓝 0) := by
  have hG := IGBlueprint.Lib.N21_3.readSigma_le P F
  exact CG.tendsto_zero hG
    (fun k => CG.glue hG (fun j => cg_of_green hh hg hA (T j)) (hix k)) hs

/-- **The grounded mean along tests which approach the trace.** -/
theorem tendsto_grounded {e : PlaneRay} {p : Seed} {m : ℂ → ℝ} {s : ℝ} {N : Fld U}
    (hm : Harmonic (points U) m) (hg : e.grounded p m s N) (hK : IsCompact (e.trace s))
    (hKU : e.trace s ⊆ points U) (hA : AnchAt (points U \ e.trace s)) (φ : ℕ → Test U)
    (hsup : ∀ᶠ k in atTop, tsupport (φ k) ⊆ points U \ e.trace s)
    (hnear : ∀ V : Set ℂ, IsOpen V → e.trace s ⊆ V → ∀ᶠ k in atTop, tsupport (φ k) ⊆ V)
    (hv : Tendsto (fun k => greenCov (points U \ e.trace s) (φ k) (φ k)) atTop (𝓝 0)) :
    Tendsto (fun k => N (φ k) - ∫ z, e.mean p s z * φ k z) atTop (𝓝 0) := by
  obtain ⟨ψ, hψ⟩ := IGBlueprint.Lib.N26_1Fin.exists_plateau hK hKU
  obtain ⟨S, hS, -⟩ := IGBlueprint.Lib.N22_1.sourceTerm_test p s hm hg.1 hK.isClosed hKU hψ
  obtain ⟨-, -, -, V, hV, hKV, hone⟩ := id hψ
  have h1 : ∀ᶠ k in atTop, N (φ k) - ∫ z, e.mean p s z * φ k z =
      greenCov (points U \ e.trace s) S (φ k) := by
    filter_upwards [hsup, hnear V hV hKV] with k hk hkV
    have h2 := hg.2 ψ hψ (φ k) hk
    have h3 : against (m + ψ * (e.mean p s - m)) (φ k) = ∫ z, e.mean p s z * φ k z := by
      refine integral_congr_ae (Eventually.of_forall fun z => ?_)
      by_cases hz : z ∈ tsupport (φ k)
      · have : ψ z = 1 := hone (hkV hz)
        simp only [Pi.add_apply, Pi.mul_apply, Pi.sub_apply, this]
        ring
      · simp only [image_eq_zero_of_notMem_tsupport hz, mul_zero]
    rw [h2, h3, ← hS]
    ring
  have h4 : Tendsto (fun k => greenCov (points U \ e.trace s) S (φ k)) atTop (𝓝 0) := by
    have h5 := (hv.sqrt.const_mul (√(greenCov (points U \ e.trace s) S S)))
    rw [Real.sqrt_zero, mul_zero] at h5
    exact squeeze_zero_norm (fun k => hA.abs_le S (φ k)) h5
  exact h4.congr' (h1.mono fun k hk => hk.symm)

end IGBlueprint.PrintedIV
