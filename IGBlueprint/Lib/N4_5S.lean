import IGBlueprint.Lib.N4_5R
import IGBlueprint.Fields
import InteractingSLE.GFF.LocalSets.SubdomainCov
import InteractingSLE.Spec.Sec7.SideC13Gaussian
import InteractingSLE.Spec.Sec6.Prop65Gauss

/-!
# Node 4.5, the mean given the chord: the mean freezes when the variance does

Two Gaussian conditional laws of the field along `𝒢₁ ≤ 𝒢₂`, with means `M₁`, `M₂` and the
zero boundary variances of domains `A₁ ω`, `A₂ ω`: on an event of `𝒢₁` where a test has the same
variance in both domains, its two means agree (`freeze`). This is the tower comparison of equal
Gaussian variances (Leo's `SideC13.ae_cos_eq_one_of_condCharFun_on`).

With `cov_clopen`, the variance of a test supported in a part of the domain that is closed in it
(for instance in a pocket already closed) does not change when the domain shrinks elsewhere, so
the mean of such a test is frozen (`freeze_clopen`). This is the freezing of the mean at closing in
the printed proof (IG.tex 1797-1798).
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Topology Complex

namespace IGBlueprint.Lib.N4_5S

open IGBlueprint.Lib.N4_5R

local notation "QH" => QuantumZipper.H

variable {Ω : Type}

/-- The centred form of a Gaussian conditional characteristic value. -/
theorem centred {G : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (hG : G ≤ mΩ) {X μ v : Ω → ℝ} (hX : Measurable[mΩ] X)
    (hμ : Measurable[G] μ)
    (hc : P[fun ω => cexp (I * (X ω : ℂ)) | G] =ᵐ[P] fun ω => IGBlueprint.charGaussian (μ ω) (v ω)) :
    P[fun ω => cexp (I * ((X ω - μ ω : ℝ) : ℂ)) | G] =ᵐ[P]
      fun ω => ((Real.exp (-(1 / 2) * v ω) : ℝ) : ℂ) := by
  have h := InteractingSLE.Sec6.Prop65.condCharFun_sub_of_condCharFun (mΩ := mΩ) (P := P) (V := v)
    hX hμ hG 1
    (by
      filter_upwards [hc] with ω hω
      simp only [one_mul, one_pow] at hω ⊢
      rw [hω, IGBlueprint.charGaussian, Complex.exp_sub, Complex.ofReal_exp, div_eq_mul_inv,
        ← Complex.exp_neg]
      congr 2
      push_cast
      ring)
  simpa only [one_mul, one_pow] using h

/-- **The mean freezes when the variance does.** -/
theorem freeze {G₁ G₂ : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (h12 : G₁ ≤ G₂)
    (h2 : G₂ ≤ mΩ) {h M₁ M₂ : Ω → IGBlueprint.HField} (hh : Measurable[mΩ] h)
    (hM₁ : Measurable[G₁] M₁) (hM₂ : Measurable[G₂] M₂) {A₁ A₂ : Ω → Set ℂ}
    (hA₂ : ∀ᵐ ω ∂P, IsOpen (A₂ ω) ∧ A₂ ω ⊆ QH) (hA₁ : ∀ᵐ ω ∂P, IsOpen (A₁ ω) ∧ A₁ ω ⊆ QH)
    (hc₁ : ∀ φ : IGBlueprint.HTest, P[fun ω => cexp (I * (h ω φ : ℂ)) | G₁] =ᵐ[P]
      fun ω => IGBlueprint.charGaussian (M₁ ω φ) (IGBlueprint.greenCov (A₁ ω) φ φ))
    (hc₂ : ∀ φ : IGBlueprint.HTest, P[fun ω => cexp (I * (h ω φ : ℂ)) | G₂] =ᵐ[P]
      fun ω => IGBlueprint.charGaussian (M₂ ω φ) (IGBlueprint.greenCov (A₂ ω) φ φ))
    (Φ : IGBlueprint.HTest) {E : Set Ω} (hE : MeasurableSet[G₁] E)
    (hv : ∀ᵐ ω ∂P, ω ∈ E →
      IGBlueprint.greenCov (A₂ ω) Φ Φ = IGBlueprint.greenCov (A₁ ω) Φ Φ) :
    ∀ᵐ ω ∂P, ω ∈ E → M₂ ω Φ = M₁ ω Φ := by
  have hev : ∀ φ : IGBlueprint.HTest, Measurable fun f : IGBlueprint.HField => f φ :=
    fun φ => LQGMetric.measurable_distOn_apply φ
  have hn : ∀ n : ℕ, ∀ᵐ ω ∂P, ω ∈ E →
      Real.cos (((n : ℝ) + 1)⁻¹ * (M₂ ω Φ - M₁ ω Φ)) = 1 := by
    intro n
    set c : ℝ := ((n : ℝ) + 1)⁻¹
    have hX : Measurable[mΩ] fun ω => h ω (c • Φ) := (hev _).comp hh
    have hm₁ : Measurable[G₁] fun ω => M₁ ω (c • Φ) := (hev _).comp hM₁
    have hm₂ : Measurable[G₂] fun ω => M₂ ω (c • Φ) := (hev _).comp hM₂
    have hlo := centred (h12.trans h2) hX hm₁ (hc₁ (c • Φ))
    have hhi := centred h2 hX hm₂ (hc₂ (c • Φ))
    have hcos := InteractingSLE.Sec7.SideC13.ae_cos_eq_one_of_condCharFun_on h12 h2 hX hm₁ hm₂
      hlo hE (by
        filter_upwards [hhi, hv, hA₁, hA₂] with ω h1 h3 h4 h5 hω
        rw [h1]
        congr 3
        rw [IGBlueprint.greenCov, InteractingSLE.LocalSets.zeroGFFTestCov_smul_self h5.1 h5.2,
          InteractingSLE.LocalSets.zeroGFFTestCov_smul_self h4.1 h4.2]
        have e := h3 hω
        simp only [IGBlueprint.greenCov] at e
        rw [e])
    filter_upwards [hcos] with ω hω hωE
    have := hω hωE
    simpa only [map_smul, smul_eq_mul, ← mul_sub] using this
  filter_upwards [ae_all_iff.2 hn] with ω hω hωE
  exact sub_eq_zero.1 (InteractingSLE.LocalSets.eq_zero_of_forall_cos_eq_one fun n => hω n hωE)

/-- **The mean of a test supported in a closed part of both domains freezes.** -/
theorem freeze_clopen {G₁ G₂ : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (h12 : G₁ ≤ G₂)
    (h2 : G₂ ≤ mΩ) {h M₁ M₂ : Ω → IGBlueprint.HField} (hh : Measurable[mΩ] h)
    (hM₁ : Measurable[G₁] M₁) (hM₂ : Measurable[G₂] M₂) {A₁ A₂ : Ω → Set ℂ}
    (hA₂ : ∀ᵐ ω ∂P, IsOpen (A₂ ω) ∧ A₂ ω ⊆ QH) (hA₁ : ∀ᵐ ω ∂P, IsOpen (A₁ ω) ∧ A₁ ω ⊆ QH)
    (hc₁ : ∀ φ : IGBlueprint.HTest, P[fun ω => cexp (I * (h ω φ : ℂ)) | G₁] =ᵐ[P]
      fun ω => IGBlueprint.charGaussian (M₁ ω φ) (IGBlueprint.greenCov (A₁ ω) φ φ))
    (hc₂ : ∀ φ : IGBlueprint.HTest, P[fun ω => cexp (I * (h ω φ : ℂ)) | G₂] =ᵐ[P]
      fun ω => IGBlueprint.charGaussian (M₂ ω φ) (IGBlueprint.greenCov (A₂ ω) φ φ))
    (Φ : IGBlueprint.HTest) {E : Set Ω} (hE : MeasurableSet[G₁] E)
    (hC : ∀ᵐ ω ∂P, ω ∈ E → ∃ C : Set ℂ, IsOpen C ∧ C ⊆ A₂ ω ∧ A₂ ω ⊆ A₁ ω ∧
      closure C ∩ A₁ ω ⊆ C ∧ tsupport Φ ⊆ C) :
    ∀ᵐ ω ∂P, ω ∈ E → M₂ ω Φ = M₁ ω Φ := by
  refine freeze h12 h2 hh hM₁ hM₂ hA₂ hA₁ hc₁ hc₂ Φ hE ?_
  filter_upwards [hC, hA₁, hA₂] with ω h1 h3 h4 hω
  obtain ⟨C, hCo, hC2, h21, hcl, hΦ⟩ := h1 hω
  rw [IGBlueprint.greenCov, cov_clopen h4.1 h4.2 hCo hC2
      (fun z hz => hcl ⟨hz.1, h21 hz.2⟩) Φ hΦ,
    cov_clopen h3.1 h3.2 hCo (hC2.trans h21) hcl Φ hΦ]

end IGBlueprint.Lib.N4_5S
