import IGBlueprint.Lib.PrintedP16PlaneInfinityRepr

set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.PrintedIV.PlaneInf
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N22_1Fin LQGMetric
open IGBlueprint.Lib.N21_2Fin (bumpT ctr rad tests)


local instance : Countable ℚ≥0 := inferInstanceAs (Countable {q : ℚ // 0 ≤ q})

variable (p : Seed) (hp : p.good) (J : Measure (PlanePair p))

/-! # The characters of the field at the time infinity -/

include hp in
/-- The point of the circle given by the field on one resonant test, when the time is infinite. -/
theorem ae_cis_top (hJ : PlanePrescription p J) (hJf : J.map Prod.fst = p.rayLaw)
    {τ : PlaneRay → EReal} (hτ : AEMeasurable τ p.rayLaw) (hbot : ∀ᵐ e ∂p.rayLaw, τ e ≠ ⊥)
    (hstop : ∀ t : ℝ, Known p.rayLaw (observed fun e : PlaneRay => e.prefixTo t)
      {e | τ e ≤ (t : EReal)})
    (M : PlanePair p → PlaneField)
    (hM : ModGreenGiven J (⨆ n, readSigma J (fun x => x.1.prefixTo (stopAt τ n x.1))) Prod.snd M
      (fun x => outsideUpTo x.1 (τ x.1)))
    (hpath : ∀ᵐ x ∂J, Path p x.1) (ψ : PlaneTest) (hψ : resonant p.r ψ) :
    ∀ᵐ x ∂J, τ x.1 = ⊤ → tsupport (ψ : ℂ → ℝ) ⊆ outsideUpTo x.1 ⊤ →
      cis (M x ψ) = cis (∫ z, meanUpTo p x.1 ⊤ z * ψ z) := by
  have : IsProbabilityMeasure J := hJ.1
  have hr : 0 < p.r := IGBlueprint.Lib.N21_2.seed_r_pos hp
  set F : ℕ → MeasurableSpace (PlanePair p) :=
    fun n => readSigma J (fun x => x.1.record p.ρ (stopAt τ n x.1)) with hF
  have hmono : Monotone F := readSigma_stop_mono p hp J hJf hτ hbot
  have hle (n : ℕ) : F n ≤ (inferInstance : MeasurableSpace (PlanePair p)) :=
    IGBlueprint.Lib.N21_3.readSigma_le _ _
  have hFeq : (fun n => readSigma J (fun x => x.1.prefixTo (stopAt τ n x.1))) = F :=
    funext fun n => readSigma_curve_record p hp J hJf (aemeasurable_stopAt hτ n)
  rw [hFeq] at hM
  set H : PlanePair p → PlaneField := fun x => x.2.rep with hHdef
  have hH : Measurable H := (IGBlueprint.Lib.N21_2.measurable_rep hr).comp measurable_snd
  have hint : Integrable (fun x => cis (H x ψ)) J :=
    Integrable.of_bound (continuous_cis.measurable.comp
        ((measurable_distOn_apply ψ).comp hH)).aestronglyMeasurable 1
      (ae_of_all _ fun x => (norm_cis _).le)
  have hn (n : ℕ) : ∃ N : PlanePair p → PlaneField,
      (∀ᵐ x ∂J, ∃ k : ℤ, Represents (N x) (x.1.outside (stopAt τ n x.1))
        (fun z => x.1.mean p (stopAt τ n x.1) z + k * p.r)) ∧
      (∀ᵐ x ∂J, (J[fun x => cis (H x ψ) | F n]) x
        = charGaussian (N x ψ) (greenCov (x.1.outside (stopAt τ n x.1)) ψ ψ)) := by
    obtain ⟨N, hR, hG⟩ := plane_markov_curve p hp J hJ hJf (aemeasurable_stopAt hτ n)
      (curveStop_stopAt p hbot hstop n)
    rw [readSigma_curve_record p hp J hJf (aemeasurable_stopAt hτ n)] at hG
    exact ⟨N, hR.mono fun x hx => hx.2, hG.2.2 ψ hψ⟩
  choose N hR hC using hn
  have hgreen : ∀ᵐ x ∂J, Tendsto (fun n : ℕ => greenCov (x.1.outside (stopAt τ n x.1)) ψ ψ) atTop
      (𝓝 (greenCov (outsideUpTo x.1 (τ x.1)) ψ ψ)) :=
    ae_of_ray p J hJf (tendsto_greenCov_stop p hp hbot ψ)
  filter_upwards [ae_all_iff.2 hR, ae_all_iff.2 hC, hM.2.2 ψ hψ,
    IGBlueprint.Lib.N29_7Fin.tendsto_condExp_complex (P := J) hmono hle hint, hgreen, hpath]
    with x h1 h2 h3 h4 h5 h6 htop hsupp
  have hst (n : ℕ) : stopAt τ n x.1 = n := by
    unfold stopAt; rw [htop, min_eq_right le_top, EReal.toReal_coe]
  have hsub (n : ℕ) : outsideUpTo x.1 ⊤ ⊆ x.1.outside n := by
    rw [outsideUpTo_top]
    exact compl_subset_compl.2 (insert_subset_insert (image_subset_range _ _))
  have hcisn (n : ℕ) : cis (N n x ψ) = cis (∫ z, x.1.mean p n z * ψ z) := by
    obtain ⟨k, hk⟩ := h1 n
    rw [hst] at hk
    obtain ⟨m, hm⟩ := hψ
    have i1 : Integrable (fun z => x.1.mean p n z * ψ z) :=
      continuous_mul_test h6.isOpen_top (h6.continuousOn_mean n) ψ hsupp
    have i2 : Integrable (ψ : ℂ → ℝ) :=
      ψ.continuous.integrable_of_hasCompactSupport ψ.hasCompactSupport
    have e : N n x ψ = (∫ z, x.1.mean p n z * ψ z) + ((k * m : ℤ) : ℝ) * (2 * π) := by
      rw [hk ψ (hsupp.trans (hsub n))]
      simp only [add_mul]
      rw [integral_add i1 (i2.const_mul _), integral_const_mul]
      change _ + (k * p.r) * mass ψ = _
      rw [mul_assoc, hm]
      push_cast
      ring
    rw [e, cis_add, cis_two_pi, mul_one]
  set w : ℝ := greenCov (outsideUpTo x.1 ⊤) ψ ψ with hw
  rw [htop] at h3 h5
  have hexp (a : ℝ) : Complex.exp (-(a : ℂ) / 2) * Complex.exp ((a : ℂ) / 2) = 1 := by
    rw [← Complex.exp_add, neg_div, neg_add_cancel, Complex.exp_zero]
  have hlim : Tendsto (fun n : ℕ => cis (N n x ψ)) atTop
      (𝓝 ((J[fun x => cis (H x ψ) | ⨆ n, F n]) x * Complex.exp ((w : ℂ) / 2))) := by
    have h7 : Tendsto (fun n => Complex.exp ((greenCov (x.1.outside (stopAt τ n x.1)) ψ ψ : ℂ) / 2))
        atTop (𝓝 (Complex.exp ((w : ℂ) / 2))) :=
      Complex.continuous_exp.continuousAt.tendsto.comp
        ((Complex.continuous_ofReal.continuousAt.tendsto.comp h5).div_const 2)
    refine (h4.mul h7).congr fun n => ?_
    rw [h2 n, charGaussian_cis, mul_assoc, hexp, mul_one]
  have hlim2 : Tendsto (fun n : ℕ => cis (N n x ψ)) atTop
      (𝓝 (cis (∫ z, meanUpTo p x.1 ⊤ z * ψ z))) := by
    refine (continuous_cis.continuousAt.tendsto.comp (h6.tendsto_integral ψ hsupp)).congr
      fun n => (hcisn n).symm
  have h8 := tendsto_nhds_unique hlim hlim2
  change (J[fun x => cis (H x ψ) | ⨆ n, F n]) x = charGaussian (M x ψ) w at h3
  rw [h3, charGaussian_cis, mul_assoc, hexp, mul_one] at h8
  exact h8

end IGBlueprint.PrintedIV.PlaneInf
