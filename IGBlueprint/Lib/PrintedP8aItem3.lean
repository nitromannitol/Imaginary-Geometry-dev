import IGBlueprint.Boundary
import IGBlueprint.SurveyKernels
import IGBlueprint.Lib.N26_1FinPlate
import IGBlueprint.Lib.N26_2Hvalue
import IGBlueprint.Lib.N27_1RefTail
import IGBlueprint.Lib.N30_4FinEneDet
import InteractingSLE.GFF.LocalSets.Prop38
import InteractingSLE.GFF.LocalSets.SubdomainLaw

/-!
# The union mean of two local sets has finite energy away from one of them

`member_of_zero_limit` is the deterministic part: a harmonic function on an open part of the half plane which
tends to zero at every boundary point in the support of a cutoff lies, after the cutoff, in the Dirichlet space
(a Caccioppoli estimate for smooth truncations). With the zero limits of `ae_tendsto_sub_of_union` it gives
`union_mean_finite_energy`.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology InnerProductSpace
open InteractingSLE InteractingSLE.LocalSets
open QuantumZipper (zeroSpace)
open QuantumZipper.K3 (gradInner gradFeat)
open scoped NNReal ENNReal Real RealInnerProductSpace Laplacian

namespace IGBlueprint.PrintedIV

namespace Item3

/-! ## A smooth truncation at zero -/

/-- The derivative of the truncation. -/
def slope (ε t : ℝ) : ℝ := Real.smoothTransition ((t ^ 2 - ε ^ 2) / (3 * ε ^ 2))

/-- A smooth function which vanishes on `[-ε, ε]` and is within `2ε` of the identity. -/
def trunc (ε t : ℝ) : ℝ := ∫ s in (0 : ℝ)..t, slope ε s

theorem contDiff_slope (ε : ℝ) : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (slope ε) :=
  Real.smoothTransition.contDiff.comp (((contDiff_id.pow 2).sub contDiff_const).div_const _)

theorem continuous_slope (ε : ℝ) : Continuous (slope ε) := (contDiff_slope ε).continuous

theorem slope_nonneg (ε t : ℝ) : 0 ≤ slope ε t := Real.smoothTransition.nonneg _

theorem slope_le_one (ε t : ℝ) : slope ε t ≤ 1 := Real.smoothTransition.le_one _

theorem slope_neg (ε t : ℝ) : slope ε (-t) = slope ε t := by simp [slope]

theorem slope_mono {ε s t : ℝ} (h : s ^ 2 ≤ t ^ 2) : slope ε s ≤ slope ε t :=
  Real.smoothTransition.monotone (by gcongr)

theorem slope_of_le {ε t : ℝ} (h : t ^ 2 ≤ ε ^ 2) : slope ε t = 0 :=
  Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity))

theorem slope_of_ge {ε t : ℝ} (hε : 0 < ε) (h : 4 * ε ^ 2 ≤ t ^ 2) : slope ε t = 1 :=
  Real.smoothTransition.one_of_one_le (by
    rw [le_div_iff₀ (by positivity)]
    linarith)

theorem hasDerivAt_trunc (ε t : ℝ) : HasDerivAt (trunc ε) (slope ε t) t :=
  ((continuous_slope ε).integral_hasStrictDerivAt 0 t).hasDerivAt

theorem contDiff_trunc (ε : ℝ) : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (trunc ε) := by
  refine contDiff_infty_iff_deriv.2 ⟨fun t => (hasDerivAt_trunc ε t).differentiableAt, ?_⟩
  rw [show deriv (trunc ε) = slope ε from funext fun t => (hasDerivAt_trunc ε t).deriv]
  exact contDiff_slope ε

theorem trunc_neg (ε t : ℝ) : trunc ε (-t) = -trunc ε t := by
  have h := intervalIntegral.integral_comp_neg (a := (0 : ℝ)) (b := t) (slope ε)
  simp only [slope_neg, neg_zero] at h
  rw [trunc, trunc, h, intervalIntegral.integral_symm]

theorem trunc_nonneg_le {ε t : ℝ} (ht : 0 ≤ t) : 0 ≤ trunc ε t ∧ trunc ε t ≤ t * slope ε t := by
  refine ⟨intervalIntegral.integral_nonneg ht fun s _ => slope_nonneg _ _, ?_⟩
  have h : trunc ε t ≤ ∫ _ in (0 : ℝ)..t, slope ε t :=
    intervalIntegral.integral_mono_on ht ((continuous_slope ε).intervalIntegrable _ _)
      intervalIntegrable_const fun s hs => slope_mono (pow_le_pow_left₀ hs.1 hs.2 2)
  simpa using h

theorem abs_trunc_le (ε t : ℝ) : |trunc ε t| ≤ |t| * slope ε t := by
  rcases le_total 0 t with ht | ht
  · have h := trunc_nonneg_le (ε := ε) ht
    rw [abs_of_nonneg h.1, abs_of_nonneg ht]
    exact h.2
  · have h := trunc_nonneg_le (ε := ε) (neg_nonneg.2 ht)
    rw [trunc_neg, slope_neg] at h
    rw [abs_of_nonpos (neg_nonneg.1 h.1), abs_of_nonpos ht]
    exact h.2

theorem abs_trunc_le_abs (ε t : ℝ) : |trunc ε t| ≤ |t| :=
  (abs_trunc_le ε t).trans (mul_le_of_le_one_right (abs_nonneg _) (slope_le_one _ _))

theorem trunc_eq_zero {ε t : ℝ} (h : |t| ≤ ε) : trunc ε t = 0 := by
  have h2 : t ^ 2 ≤ ε ^ 2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) h 2
  have h1 := abs_trunc_le ε t
  rw [slope_of_le h2, mul_zero] at h1
  exact abs_nonpos_iff.1 h1

theorem abs_trunc_sub_le_of_nonneg {ε t : ℝ} (hε : 0 < ε) (ht : 0 ≤ t) : |trunc ε t - t| ≤ 2 * ε := by
  have hle : trunc ε t ≤ t :=
    (trunc_nonneg_le ht).2.trans (mul_le_of_le_one_right ht (slope_le_one _ _))
  rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 hle)]
  rcases le_total t (2 * ε) with h | h
  · linarith [(trunc_nonneg_le (ε := ε) ht).1]
  · have hsplit : trunc ε t = trunc ε (2 * ε) + ∫ s in (2 * ε)..t, slope ε s :=
      (intervalIntegral.integral_add_adjacent_intervals ((continuous_slope ε).intervalIntegrable _ _)
        ((continuous_slope ε).intervalIntegrable _ _)).symm
    have h1 : ∫ s in (2 * ε)..t, slope ε s = ∫ _ in (2 * ε)..t, (1 : ℝ) := by
      refine intervalIntegral.integral_congr fun s hs => ?_
      rw [uIcc_of_le h] at hs
      refine slope_of_ge hε ?_
      have := pow_le_pow_left₀ (by positivity) hs.1 2
      linarith
    have h2 := (trunc_nonneg_le (ε := ε) (t := 2 * ε) (by positivity)).1
    rw [hsplit, h1, intervalIntegral.integral_const, smul_eq_mul, mul_one]
    linarith

theorem abs_trunc_sub_le {ε : ℝ} (hε : 0 < ε) (t : ℝ) : |trunc ε t - t| ≤ 2 * ε := by
  rcases le_total 0 t with ht | ht
  · exact abs_trunc_sub_le_of_nonneg hε ht
  · have h := abs_trunc_sub_le_of_nonneg hε (neg_nonneg.2 ht)
    rw [trunc_neg, ← neg_sub', abs_neg] at h
    exact h

/-! ## The deterministic lemma -/

/-- The pointwise form of the Caccioppoli estimate. Here `x` is the cutoff, `(c, d)` its gradient, `(a, b)` the
gradient of the harmonic function `v`, `e` the slope of the truncation at `v` and `β` the truncation. -/
theorem pointwise {x e β v a b c d M : ℝ} (he : 0 ≤ e) (he1 : e ≤ 1) (hβ : |β| ≤ |v| * e)
    (hv : c ^ 2 + d ^ 2 ≠ 0 → |v| ≤ M) :
    (x * (e * a) + β * c) ^ 2 + (x * (e * b) + β * d) ^ 2 ≤
      4 * (a * (x * (x * (e * a) + β * c) + x * β * c) + b * (x * (x * (e * b) + β * d) + x * β * d)) +
        10 * M ^ 2 * (c ^ 2 + d ^ 2) := by
  obtain ⟨τ, hτ, rfl⟩ : ∃ τ, |τ| ≤ |v| ∧ β = τ * e := by
    rcases he.eq_or_lt with h | h
    · subst h
      rw [mul_zero] at hβ
      exact ⟨0, by simp, by rw [mul_zero]; exact abs_nonpos_iff.1 hβ⟩
    · refine ⟨β / e, ?_, (div_mul_cancel₀ _ h.ne').symm⟩
      rw [abs_div, abs_of_pos h, div_le_iff₀ h]
      exact hβ
  have hcd : 0 ≤ c ^ 2 + d ^ 2 := by positivity
  have hτM : τ ^ 2 * (c ^ 2 + d ^ 2) ≤ M ^ 2 * (c ^ 2 + d ^ 2) := by
    by_cases h : c ^ 2 + d ^ 2 = 0
    · rw [h, mul_zero, mul_zero]
    · refine mul_le_mul_of_nonneg_right ?_ hcd
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (hτ.trans (hv h)) 2
  have key : 0 ≤ e * ((x * a + 2 * τ * c) ^ 2 + (x * b + 2 * τ * d) ^ 2) := mul_nonneg he (by positivity)
  have hsq : (x * (e * a) + τ * e * c) ^ 2 + (x * (e * b) + τ * e * d) ^ 2 ≤
      2 * (x ^ 2 * e * (a ^ 2 + b ^ 2)) + 2 * (M ^ 2 * (c ^ 2 + d ^ 2)) := by
    have h1 : (x * (e * a) + τ * e * c) ^ 2 + (x * (e * b) + τ * e * d) ^ 2 ≤
        e ^ 2 * (2 * x ^ 2 * (a ^ 2 + b ^ 2) + 2 * (τ ^ 2 * (c ^ 2 + d ^ 2))) := by
      have h2 : 0 ≤ e ^ 2 * ((x * a - τ * c) ^ 2 + (x * b - τ * d) ^ 2) := by positivity
      nlinarith [h2]
    have h3 : e ^ 2 ≤ e := by nlinarith
    have h4 : e ^ 2 * (x ^ 2 * (a ^ 2 + b ^ 2)) ≤ e * (x ^ 2 * (a ^ 2 + b ^ 2)) :=
      mul_le_mul_of_nonneg_right h3 (by positivity)
    have h5 : e ^ 2 * (τ ^ 2 * (c ^ 2 + d ^ 2)) ≤ M ^ 2 * (c ^ 2 + d ^ 2) :=
      (mul_le_of_le_one_left (by positivity) (pow_le_one₀ he he1)).trans hτM
    nlinarith [h1, h4, h5]
  have h6 : e * (τ ^ 2 * (c ^ 2 + d ^ 2)) ≤ M ^ 2 * (c ^ 2 + d ^ 2) :=
    (mul_le_of_le_one_left (by positivity) he1).trans hτM
  nlinarith [hsq, key, h6]

theorem integrable_gradInner {f g : ℂ → ℝ} (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g)
    (hc : HasCompactSupport g) : Integrable (gradInner f g) := by
  have h : ∀ w : ℂ, Integrable fun z => fderiv ℝ f z w * fderiv ℝ g z w := fun w =>
    (((hf.continuous_fderiv one_ne_zero).clm_apply continuous_const).mul
      ((hg.continuous_fderiv one_ne_zero).clm_apply continuous_const)).integrable_of_hasCompactSupport
      (hc.fderiv_apply (𝕜 := ℝ) w).mul_left
  exact (h 1).add (h Complex.I)

variable {A : Window} {u χ : ℂ → ℝ} {M : ℝ}

/-- The truncated cutoff function: a test function of `A` whose energy does not depend on the truncation. -/
theorem exists_truncation (hu : Harmonic (A : Set ℂ) u) (hχ : smooth χ) (hχc : HasCompactSupport χ)
    (h0 : ∀ z ∈ tsupport χ, z ∉ (A : Set ℂ) → Tendsto u (𝓝[(A : Set ℂ)] z) (𝓝 0))
    (hM : ∀ z ∈ tsupport χ, z ∈ (A : Set ℂ) → |u z| ≤ M) (hM0 : 0 ≤ M) {ε : ℝ} (hε : 0 < ε) :
    ∃ F : ℂ → ℝ, F ∈ zeroSpace (A : Set ℂ) ∧ (∀ z ∈ (A : Set ℂ), F z = χ z * trunc ε (u z)) ∧
      energy (A : Set ℂ) F ≤ (2 * π)⁻¹ * (10 * M ^ 2 * ∫ z, gradInner χ χ z) := by
  set K : Set ℂ := {z | z ∈ tsupport χ ∧ z ∈ (A : Set ℂ) ∧ ε ≤ |u z|} with hKdef
  have hKc : IsCompact K := by
    refine hχc.isCompact.of_isClosed_subset (isClosed_of_closure_subset fun z hz => ?_) fun z hz => hz.1
    have hzs : z ∈ tsupport χ := closure_minimal (fun w hw => hw.1) (isClosed_tsupport χ) hz
    have : (𝓝[K] z).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hz
    have hev : ∀ᶠ w in 𝓝[K] z, ε ≤ |u w| :=
      eventually_nhdsWithin_of_forall fun w hw => hw.2.2
    by_cases hzA : z ∈ (A : Set ℂ)
    · exact ⟨hzs, hzA, ge_of_tendsto ((hu z hzA).1.continuousAt.mono_left nhdsWithin_le_nhds).abs hev⟩
    · have h1 := ((h0 z hzs hzA).mono_left (nhdsWithin_mono z fun w (hw : w ∈ K) => hw.2.1)).abs
      rw [abs_zero] at h1
      exact absurd (ge_of_tendsto h1 hev) (not_le.2 hε)
  have hKA : K ⊆ (A : Set ℂ) := fun z hz => hz.2.1
  obtain ⟨ρ, hρs, hρ01, -, hρA, hρ1⟩ := InteractingSLE.GFF.exists_cutoff_of_isCompact hKc A.isOpen hKA
  set v : ℂ → ℝ := fun z => ρ z * u z with hvdef
  have hv : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) v := IGBlueprint.Lib.N30_4FinEne.smooth_cut hu hρs hρA
  have hvK : ∀ z ∈ K, v z = u z := fun z hz => by
    have h1 : 1 - ρ z = 0 :=
      image_eq_zero_of_notMem_tsupport (f := fun z => 1 - ρ z) fun h => hρ1 h hz
    show ρ z * u z = u z
    rw [← sub_eq_zero.1 h1, one_mul]
  have hvu : ∀ z, |v z| ≤ |u z| := fun z => by
    show |ρ z * u z| ≤ |u z|
    rw [abs_mul, abs_of_nonneg (hρ01 z).1]
    exact mul_le_of_le_one_left (abs_nonneg _) (hρ01 z).2
  have hv0 : ∀ z, z ∉ (A : Set ℂ) → v z = 0 := fun z hz => by
    show ρ z * u z = 0
    rw [image_eq_zero_of_notMem_tsupport fun h => hz (hρA h), zero_mul]
  set F : ℂ → ℝ := fun z => χ z * trunc ε (v z) with hFdef
  have hF : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) F := hχ.mul ((contDiff_trunc ε).comp hv)
  have hFK : tsupport F ⊆ K := by
    refine closure_minimal (fun z hz => ?_) hKc.isClosed
    have h1 : χ z ≠ 0 := left_ne_zero_of_mul hz
    have h2 : ε < |v z| := by
      by_contra h
      exact right_ne_zero_of_mul hz (trunc_eq_zero (not_lt.1 h))
    have h3 : z ∈ (A : Set ℂ) := by
      by_contra h
      rw [hv0 z h, abs_zero] at h2
      exact lt_asymm hε h2
    exact ⟨subset_tsupport χ h1, h3, h2.le.trans (hvu z)⟩
  have hFc : HasCompactSupport F := hKc.of_isClosed_subset (isClosed_tsupport _) hFK
  refine ⟨F, ⟨hF, hFc, hFK.trans hKA⟩, fun z _ => ?_, ?_⟩
  · show χ z * trunc ε (v z) = χ z * trunc ε (u z)
    by_cases h1 : χ z = 0
    · rw [h1, zero_mul, zero_mul]
    by_cases h2 : ε ≤ |u z|
    · rw [hvK z ⟨subset_tsupport χ h1, ‹_›, h2⟩]
    · have h3 := (not_le.1 h2).le
      rw [trunc_eq_zero h3, trunc_eq_zero ((hvu z).trans h3)]
  set G : ℂ → ℝ := fun z => χ z * F z with hGdef
  have hG : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) G := hχ.mul hF
  have hG2 : ContDiff ℝ 2 G := hG.of_le (WithTop.coe_le_coe.2 le_top)
  have hGF : tsupport G ⊆ tsupport F := tsupport_mul_subset_right
  have hGc : HasCompactSupport G := hFc.mul_left
  have hv1 : ContDiff ℝ 1 v := hv.of_le (by exact_mod_cast le_top)
  have hχ1 : ContDiff ℝ 1 χ := hχ.of_le (by exact_mod_cast le_top)
  have hG0 : ∫ z, gradInner v G z = 0 := by
    rw [QuantumZipper.K3.integral_gradInner_eq_neg_integral_mul_laplacian hv1 hG2 hGc, neg_eq_zero]
    refine Eq.trans (integral_congr_ae (ae_of_all _ fun z => ?_))
      (LQGMetric.HarmLoc.integral_mul_laplacian_of_harmonic A.isOpen hu hG2 hGc
        (hGF.trans (hFK.trans hKA)))
    by_cases h : z ∈ tsupport G
    · show v z * Δ G z = u z * Δ G z
      rw [hvK z (hFK (hGF h))]
    · have h1 : Δ G z = 0 := by
        have h2 := laplacian_congr_nhds (notMem_tsupport_iff_eventuallyEq.1 h)
        rw [h2.eq_of_nhds]
        show Δ (fun _ : ℂ => (0 : ℝ)) z = 0
        simp
      show v z * Δ G z = u z * Δ G z
      rw [h1, mul_zero, mul_zero]
  -- the pointwise estimate
  have hpt : ∀ z, gradInner F F z ≤ 4 * gradInner v G z + 10 * M ^ 2 * gradInner χ χ z := fun z => by
    have hvd : HasFDerivAt v (fderiv ℝ v z) z := (hv1.differentiable one_ne_zero z).hasFDerivAt
    have hχd : HasFDerivAt χ (fderiv ℝ χ z) z := (hχ1.differentiable one_ne_zero z).hasFDerivAt
    have hFd : HasFDerivAt F (χ z • (slope ε (v z) • fderiv ℝ v z) + trunc ε (v z) • fderiv ℝ χ z) z :=
      hχd.mul ((hasDerivAt_trunc ε (v z)).comp_hasFDerivAt z hvd)
    have hGd : HasFDerivAt G (χ z • (χ z • (slope ε (v z) • fderiv ℝ v z) + trunc ε (v z) • fderiv ℝ χ z) +
        F z • fderiv ℝ χ z) z := hχd.mul hFd
    have h := pointwise (x := χ z) (e := slope ε (v z)) (β := trunc ε (v z)) (v := v z)
      (a := fderiv ℝ v z 1) (b := fderiv ℝ v z Complex.I) (c := fderiv ℝ χ z 1)
      (d := fderiv ℝ χ z Complex.I) (M := M) (slope_nonneg _ _) (slope_le_one _ _) (abs_trunc_le _ _)
      (fun hcd => by
        by_cases hzA : z ∈ (A : Set ℂ)
        · refine (hvu z).trans (hM z ?_ hzA)
          by_contra hz
          refine hcd ?_
          rw [fderiv_of_notMem_tsupport ℝ hz]
          simp
        · rw [hv0 z hzA, abs_zero]
          exact hM0)
    simp only [gradInner]
    rw [hFd.fderiv, hGd.fderiv]
    simp only [add_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, hFdef]
    refine le_of_eq_of_le ?_ (h.trans_eq ?_) <;> ring
  have hiF : Integrable (gradInner F F) :=
    integrable_gradInner (hF.of_le (by exact_mod_cast le_top)) (hF.of_le (by exact_mod_cast le_top)) hFc
  have hiG : Integrable (gradInner v G) := integrable_gradInner hv1 (hG.of_le (by exact_mod_cast le_top)) hGc
  have hiχ : Integrable (gradInner χ χ) := integrable_gradInner hχ1 hχ1 hχc
  have hint : ∫ z, gradInner F F z ≤ 10 * M ^ 2 * ∫ z, gradInner χ χ z := by
    refine (integral_mono hiF ((hiG.const_mul 4).add (hiχ.const_mul _)) hpt).trans_eq ?_
    rw [integral_add' (hiG.const_mul 4) (hiχ.const_mul _), integral_const_mul, integral_const_mul,
      hG0, mul_zero, zero_add]
  show (2 * π)⁻¹ * ∫ z in (A : Set ℂ), ‖fderiv ℝ F z‖ ^ 2 ≤ _
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  simp only [QuantumZipper.K3.norm_fderiv_sq_eq_gradInner]
  refine (setIntegral_le_integral hiF (ae_of_all _ fun z => ?_)).trans hint
  rw [← QuantumZipper.K3.norm_fderiv_sq_eq_gradInner]
  positivity

/-- **A harmonic function with zero boundary values where the cutoff lives is in the Dirichlet space after the
cutoff.** -/
theorem member_of_zero_limit (hAH : (A : Set ℂ) ⊆ QuantumZipper.H) (hu : Harmonic (A : Set ℂ) u) (hχ : smooth χ)
    (hχc : HasCompactSupport χ)
    (h0 : ∀ z ∈ tsupport χ, z ∉ (A : Set ℂ) → Tendsto u (𝓝[(A : Set ℂ)] z) (𝓝 0)) :
    dirichletMember A fun z => χ z * u z := by
  have hbd : ∃ M, 0 ≤ M ∧ ∀ z ∈ tsupport χ, z ∈ (A : Set ℂ) → |u z| ≤ M := by
    refine hχc.isCompact.induction_on (p := fun s => ∃ M, 0 ≤ M ∧ ∀ z ∈ s, z ∈ (A : Set ℂ) → |u z| ≤ M)
      ⟨0, le_rfl, fun z hz => hz.elim⟩ ?_ ?_ ?_
    · rintro s t hst ⟨M, hM0, hM⟩
      exact ⟨M, hM0, fun z hz => hM z (hst hz)⟩
    · rintro s t ⟨M, hM0, hM⟩ ⟨N, -, hN⟩
      refine ⟨max M N, hM0.trans (le_max_left _ _), fun z hz hzA => ?_⟩
      rcases hz with hz | hz
      · exact (hM z hz hzA).trans (le_max_left _ _)
      · exact (hN z hz hzA).trans (le_max_right _ _)
    · intro z hz
      by_cases hzA : z ∈ (A : Set ℂ)
      · have h1 : ∀ᶠ w in 𝓝 z, |u w| < |u z| + 1 :=
          (hu z hzA).1.continuousAt.abs.eventually_lt_const (lt_add_one _)
        exact ⟨{w | |u w| < |u z| + 1}, mem_nhdsWithin_of_mem_nhds h1, |u z| + 1, by positivity,
          fun w hw _ => le_of_lt hw⟩
      · have h1 := (h0 z hz hzA).abs
        rw [abs_zero] at h1
        have h2 := eventually_nhdsWithin_iff.1 (h1.eventually_lt_const one_pos)
        exact ⟨_, mem_nhdsWithin_of_mem_nhds h2, 1, zero_le_one, fun w hw hwA => le_of_lt (hw hwA)⟩
  obtain ⟨M, hM0, hM⟩ := hbd
  have hU : LQGMetric.ZBAdmissible hWin := IGBlueprint.Lib.N27_1.RefTail.hWin_adm
  have hAU : A ≤ hWin := hAH
  set E : ℝ := (2 * π)⁻¹ * (10 * M ^ 2 * ∫ z, gradInner χ χ z) with hEdef
  have hE0 : 0 ≤ E := by
    have : 0 ≤ ∫ z, gradInner χ χ z := integral_nonneg fun z => by
      rw [← QuantumZipper.K3.norm_fderiv_sq_eq_gradInner]
      positivity
    positivity
  refine ⟨E, hE0, fun φ => ?_⟩
  let φ' : Test hWin := ⟨φ, φ.contDiff, φ.hasCompactSupport, φ.tsupport_subset.trans hAU⟩
  have hG : greenCov (points A) φ φ = ‖IGBlueprint.Lib.N30_2AmbientCov.ambientRiesz A φ'‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, ← IGBlueprint.Lib.N26_1Fin.greenCov_eq hU hAU φ' φ']
    rfl
  choose F hF hFu hFE using fun n : ℕ =>
    exists_truncation hu hχ hχc h0 hM hM0 (ε := 1 / ((n : ℝ) + 1)) (by positivity)
  have hbound : ∀ n, (∫ z, F n z * φ z) ^ 2 ≤ E * greenCov (points A) φ φ := fun n => by
    have h1 : ∫ z, F n z * φ z = ⟪IGBlueprint.Lib.N30_2AmbientCov.ambientRiesz A φ', gradFeat (A : Set ℂ) (F n)⟫ :=
      (IGBlueprint.Lib.N26_1Fin.inner_aR hU hAU φ' (hF n)).symm
    have h2 : ‖gradFeat (A : Set ℂ) (F n)‖ ^ 2 ≤ E :=
      (IGBlueprint.Lib.N26_1Fin.energy_eq_norm (hF n)).symm.trans_le (hFE n)
    rw [h1, hG, ← sq_abs]
    refine (pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm _ _) 2).trans ?_
    rw [mul_pow, mul_comm E]
    exact mul_le_mul_of_nonneg_left h2 (sq_nonneg _)
  have hi : Integrable fun z => (χ z * u z) * φ z :=
    IGBlueprint.Lib.N30_2EnergyLocalRep.integrable_mul_test (U := A)
      (fun z hz => (hχ.continuous.continuousAt.mul (hu z hz).1.continuousAt).continuousWithinAt) φ
  have hiF : ∀ n, Integrable fun z => F n z * φ z := fun n =>
    ((hF n).1.continuous.mul φ.continuous).integrable_of_hasCompactSupport φ.hasCompactSupport.mul_left
  have hiχ : Integrable fun z => |χ z * φ z| :=
    ((hχ.continuous.mul φ.continuous).integrable_of_hasCompactSupport φ.hasCompactSupport.mul_left).abs
  have hlim : Tendsto (fun n => ∫ z, F n z * φ z) atTop (𝓝 (∫ z, (χ z * u z) * φ z)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have h1 : ∀ n, ‖(∫ z, F n z * φ z) - ∫ z, (χ z * u z) * φ z‖ ≤
        (2 * (1 / ((n : ℝ) + 1))) * ∫ z, |χ z * φ z| := fun n => by
      rw [← integral_sub (hiF n) hi, ← integral_const_mul]
      refine norm_integral_le_of_norm_le (hiχ.const_mul _) (ae_of_all _ fun z => ?_)
      by_cases hz : z ∈ (A : Set ℂ)
      · have h2 : F n z * φ z - χ z * u z * φ z =
            (trunc (1 / ((n : ℝ) + 1)) (u z) - u z) * (χ z * φ z) := by
          rw [hFu n z hz]
          ring
        rw [h2, Real.norm_eq_abs, abs_mul]
        exact mul_le_mul_of_nonneg_right (abs_trunc_sub_le (by positivity) _) (abs_nonneg _)
      · have h2 : φ z = 0 := image_eq_zero_of_notMem_tsupport fun h => hz (φ.tsupport_subset h)
        simp [h2]
    refine squeeze_zero (fun n => norm_nonneg _) h1 ?_
    have h3 := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul 2
    simpa using h3.mul_const (∫ z, |χ z * φ z|)
  exact le_of_tendsto (hlim.pow 2) (Eventually.of_forall hbound)

end Item3

variable {Ω : Type} [mΩ : MeasurableSpace Ω]

/-- The mean of the zero-boundary field on two local sets differs from the mean on the second one by a
function of finite energy, after a cutoff which stays away from the part of the first set which is not in the
second. Points of the real line may lie in the support of the cutoff. -/
theorem union_mean_finite_energy (P : Measure Ω) [IsProbabilityMeasure P]
    (h₀ : Ω → HField) (hh₀ : LQGMetric.IsZeroBoundaryGFF upperHalfPlaneOpens h₀ P)
    (A₁ A₂ : Ω → Set ℂ)
    (hA₁ : Measurable[mΩ, hittingSigma] A₁) (hA₂ : Measurable[mΩ, hittingSigma] A₂)
    (hci : LQGMetric.CondIndepEv (MeasurableSpace.comap h₀ inferInstance)
      (MeasurableSpace.comap A₁ hittingSigma) (MeasurableSpace.comap A₂ hittingSigma) P)
    (h₁ : IsLocalSet A₁ h₀ P) (h₂ : IsLocalSet A₂ h₀ P)
    (hunb : ∀ᵐ ω ∂P, ∀ z ∈ lowerUnion (A₂ ω),
      ¬ Bornology.IsBounded (connectedComponentIn (lowerUnion (A₂ ω)) z))
    (g g₂ : Ω → HField)
    (hg : IsLocalSetMean (fun ω => A₁ ω ∪ A₂ ω) h₀ P g) (hg₂ : IsLocalSetMean A₂ h₀ P g₂) :
    ∀ᵐ ω ∂P, ∀ χ : ℂ → ℝ, smooth χ → HasCompactSupport χ →
      Disjoint (tsupport χ) (closure (A₁ ω \ A₂ ω)) →
        dirichletMember (win (QuantumZipper.H \ (A₁ ω ∪ A₂ ω)))
          (fun z => χ z * (hvalue (g ω) z - hvalue (g₂ ω) z)) := by
  filter_upwards [IsLocalSetMean.ae_tendsto_sub_of_union hh₀ hA₁ hA₂ hci h₁ h₂ hunb hg hg₂, h₁.2.1, h₂.2.1,
    hg₂.2.1] with ω ⟨u, huh, hur, hul⟩ o1 o2 ⟨v, hv, hvr⟩ χ hχ hχc hdis
  have hDo : IsOpen (QuantumZipper.H \ (A₁ ω ∪ A₂ ω)) := by
    have e : QuantumZipper.H \ (A₁ ω ∪ A₂ ω) = (QuantumZipper.H \ A₁ ω) ∩ (QuantumZipper.H \ A₂ ω) := by
      ext z; simp only [Set.mem_sdiff, mem_union, mem_inter_iff, not_or]; tauto
    rw [e]; exact o1.2.inter o2.2
  have hwin : win (QuantumZipper.H \ (A₁ ω ∪ A₂ ω)) = ⟨QuantumZipper.H \ (A₁ ω ∪ A₂ ω), hDo⟩ :=
    TopologicalSpace.Opens.ext hDo.interior_eq
  rw [hwin]
  set D : Window := ⟨QuantumZipper.H \ (A₁ ω ∪ A₂ ω), hDo⟩ with hD
  have hDH : (D : Set ℂ) ⊆ QuantumZipper.H := fun z hz => hz.1
  have hsub : (D : Set ℂ) ⊆ QuantumZipper.H \ A₂ ω := fun z hz => ⟨hz.1, fun h => hz.2 (Or.inr h)⟩
  have hvD : Harmonic (D : Set ℂ) v := fun z hz => hv z (hsub hz)
  have huD : Harmonic (D : Set ℂ) u := huh
  have hrep₂ : Represents (g₂ ω) (D : Set ℂ) v := fun φ hφ => hvr φ (hφ.trans hsub)
  have hrep : Represents (g ω) (D : Set ℂ) (v + u) := fun φ hφ => by
    let ψ : Test D := ⟨φ, φ.contDiff, φ.hasCompactSupport, hφ⟩
    have i1 : Integrable fun z => v z * φ z :=
      IGBlueprint.Lib.N30_2EnergyLocalRep.integrable_mul_test (U := D)
        (fun z hz => (hvD z hz).1.continuousAt.continuousWithinAt) ψ
    have i2 : Integrable fun z => u z * φ z :=
      IGBlueprint.Lib.N30_2EnergyLocalRep.integrable_mul_test (U := D)
        (fun z hz => (huD z hz).1.continuousAt.continuousWithinAt) ψ
    have e : g ω φ = (∫ z, v z * φ z) + ∫ z, u z * φ z := by
      rw [← hrep₂ φ hφ, ← hur φ hφ]
      ring
    rw [e, ← integral_add i1 i2]
    refine integral_congr_ae (ae_of_all _ fun z => ?_)
    show _ = (v z + u z) * φ z
    ring
  have hval : ∀ z ∈ (D : Set ℂ), hvalue (g ω) z - hvalue (g₂ ω) z = u z := fun z hz => by
    rw [IGBlueprint.Lib.N26_2.hvalue_eq (U := hWin) hDo hDH (hvD.add huD) hrep hz,
      IGBlueprint.Lib.N26_2.hvalue_eq (U := hWin) hDo hDH hvD hrep₂ hz]
    show v z + u z - v z = u z
    ring
  have h0 : ∀ z ∈ tsupport χ, z ∉ (D : Set ℂ) → Tendsto u (𝓝[(D : Set ℂ)] z) (𝓝 0) := by
    intro z hz hzD
    by_cases hcl : z ∈ closure (D : Set ℂ)
    swap
    · rw [notMem_closure_iff_nhdsWithin_eq_bot.1 hcl]
      exact tendsto_bot
    have him : 0 ≤ z.im :=
      closure_minimal (fun w hw => le_of_lt (hDH hw)) (isClosed_le continuous_const Complex.continuous_im) hcl
    have hnc : z ∉ closure (A₁ ω \ A₂ ω) := fun h => hdis.le_bot ⟨hz, h⟩
    obtain ⟨r, hr, hball⟩ : ∃ r > 0, A₁ ω ∩ Metric.ball z r ⊆ A₂ ω := by
      rw [Metric.mem_closure_iff] at hnc
      push Not at hnc
      obtain ⟨r, hr, h⟩ := hnc
      refine ⟨r, hr, fun w hw => ?_⟩
      by_contra hw2
      have := h w ⟨hw.1, hw2⟩
      rw [dist_comm] at this
      exact not_lt.2 this hw.2
    refine hul z ?_ ⟨r, hr, hball⟩
    rcases him.eq_or_lt with h | h
    · exact Or.inr h.symm
    refine Or.inl ?_
    by_contra h2
    have h3 : z ∈ A₁ ω ∪ A₂ ω := by
      by_contra h3
      exact hzD ⟨h, h3⟩
    exact hnc (subset_closure ⟨h3.resolve_right h2, h2⟩)
  obtain ⟨C, hC, hmem⟩ := Item3.member_of_zero_limit hDH huD hχ hχc h0
  refine ⟨C, hC, fun φ => ?_⟩
  have e : ∫ z, (χ z * (hvalue (g ω) z - hvalue (g₂ ω) z)) * φ z = ∫ z, (χ z * u z) * φ z := by
    refine integral_congr_ae (ae_of_all _ fun z => ?_)
    show χ z * (hvalue (g ω) z - hvalue (g₂ ω) z) * φ z = χ z * u z * φ z
    by_cases hz : z ∈ (D : Set ℂ)
    · rw [hval z hz]
    · rw [show φ z = 0 from image_eq_zero_of_notMem_tsupport fun h => hz (φ.tsupport_subset h),
        mul_zero, mul_zero]
  rw [e]
  exact hmem φ

end IGBlueprint.PrintedIV
