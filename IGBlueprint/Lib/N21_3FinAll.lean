import IGBlueprint.Lib.N21_3FinApprox
import IGBlueprint.Lib.N24_4FiniteLaw

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory Complex ProbabilityTheory Metric
open scoped Real ComplexConjugate

/-! # Node 21.3: the joint law of the recovered ray and the field

`map_joint_eq`: all plane prescriptions give the same law to the pair (recovered ray, field). -/

namespace IGBlueprint.Lib.N21_3Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N21_3 IGBlueprint.Lib.N21_2Fin

variable {p : Seed}

section One

variable (hp : p.good) {K : Measure (PlanePair p)} (hK : PlanePrescription p K)
include hp hK

/-- The variance formula for a test of mass zero. -/
theorem char_zero {d : PlaneTest} (hd : mass d = 0) :
    ∫ x : PlanePair p, x.2.character d ∂K = charGaussian 0 (planeCov d d) := by
  have hres : resonant p.r d := ⟨0, by rw [hd]; simp⟩
  rw [← integral_map (f := fun h : WPField p.r => h.character d) measurable_snd.aemeasurable
    (N21_2.measurable_character (r_pos hp) hres).aestronglyMeasurable, hK.2.1.2 _ hres,
    ite_eq_left hd]

/-- Replacing a test by a test of the same mass costs at most the variance of the difference. -/
theorem char_replace {f d : PlaneTest} (hf : resonant p.r f) (hd : mass d = 0) {Z : PlanePair p → ℂ}
    (hZm : AEStronglyMeasurable Z K) (hZ : ∀ x, ‖Z x‖ = 1) :
    ‖(∫ x : PlanePair p, Z x * x.2.character f ∂K) -
      ∫ x : PlanePair p, Z x * x.2.character ((1 : ℝ) • f + (-1 : ℝ) • d) ∂K‖ ^ 2 ≤
        2 - 2 * Real.exp (-(planeCov d d / 2)) := by
  have : IsProbabilityMeasure K := hK.1
  have hr := r_pos hp
  have hdr : resonant p.r d := ⟨0, by rw [hd]; simp⟩
  have hfr : resonant p.r ((1 : ℝ) • f + (-1 : ℝ) • d) := by
    obtain ⟨k, hk⟩ := hf
    exact ⟨k, by rw [mass_lin, hd, ← hk]; ring⟩
  have m1 : Measurable fun x : PlanePair p => x.2.character f :=
    (N21_2.measurable_character hr hf).comp measurable_snd
  have m2 : Measurable fun x : PlanePair p => x.2.character ((1 : ℝ) • f + (-1 : ℝ) • d) :=
    (N21_2.measurable_character hr hfr).comp measurable_snd
  have m3 : Measurable fun x : PlanePair p => x.2.character d :=
    (N21_2.measurable_character hr hdr).comp measurable_snd
  have hb : ∀ {g : PlaneTest}, Measurable (fun x : PlanePair p => x.2.character g) →
      Integrable (fun x : PlanePair p => x.2.character g) K := fun hm =>
    Integrable.of_bound hm.aestronglyMeasurable 1 (.of_forall fun x => (norm_cis _).le)
  let q : PlanePair p → ℝ := fun x =>
    ‖x.2.character f - x.2.character ((1 : ℝ) • f + (-1 : ℝ) • d)‖
  have hq2 : ∀ x : PlanePair p, q x ^ 2 = 2 - 2 * (x.2.character d).re := fun x => by
    have hrep : x.2.rep ((1 : ℝ) • f + (-1 : ℝ) • d) = x.2.rep f - x.2.rep d := by
      rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]; ring
    simp only [q, ModField.character, hrep]
    have e : cis (x.2.rep f - x.2.rep d) = cis (x.2.rep f) * conj (cis (x.2.rep d)) := by
      rw [← N20_2.cis_neg_eq_conj]
      unfold cis; rw [← Complex.exp_add]; congr 1; push_cast; ring
    rw [e, ← mul_one_sub, norm_mul, norm_cis, one_mul, ← Complex.normSq_eq_norm_sq,
      Complex.normSq_sub]
    have h1 : Complex.normSq (conj (cis (x.2.rep d))) = 1 := by
      rw [Complex.normSq_conj, Complex.normSq_eq_norm_sq, norm_cis]; norm_num
    rw [h1]
    simp
    ring
  have hqm : AEStronglyMeasurable q K := (m1.sub m2).norm.aestronglyMeasurable
  have hqL : MemLp q 2 K := MemLp.of_bound hqm 2 (.of_forall fun x => by
    rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
    refine (norm_sub_le _ _).trans ?_
    rw [show ‖x.2.character f‖ = 1 from norm_cis _,
      show ‖x.2.character ((1 : ℝ) • f + (-1 : ℝ) • d)‖ = 1 from norm_cis _]
    norm_num)
  have h1 : ‖(∫ x : PlanePair p, Z x * x.2.character f ∂K) -
      ∫ x : PlanePair p, Z x * x.2.character ((1 : ℝ) • f + (-1 : ℝ) • d) ∂K‖ ≤ ∫ x, q x ∂K := by
    rw [← integral_sub ((hb m1).bdd_mul hZm (.of_forall fun x => (hZ x).le))
      ((hb m2).bdd_mul hZm (.of_forall fun x => (hZ x).le))]
    refine norm_integral_le_of_norm_le (hqL.integrable (by norm_num)) (.of_forall fun x => ?_)
    rw [← mul_sub, norm_mul, hZ, one_mul]
  have h2 : (∫ x, q x ∂K) ^ 2 ≤ ∫ x, q x ^ 2 ∂K := by
    have h3 := variance_nonneg q K
    rw [variance_eq_sub hqL] at h3
    have : ∫ x, (q ^ 2) x ∂K = ∫ x, q x ^ 2 ∂K := rfl
    linarith
  have h4 : ∫ x, q x ^ 2 ∂K = 2 - 2 * Real.exp (-(planeCov d d / 2)) := by
    simp only [hq2]
    have hre : ∫ x : PlanePair p, (x.2.character d).re ∂K =
        (∫ x : PlanePair p, x.2.character d ∂K).re := integral_re (𝕜 := ℂ) (hb m3)
    have hri : Integrable (fun x : PlanePair p => 2 * (x.2.character d).re) K :=
      (hb m3).re.const_mul 2
    rw [integral_sub (integrable_const _) hri, integral_const_mul, hre, char_zero hp hK hd,
      re_charGaussian, Real.cos_zero, mul_one]
    simp
  calc _ ≤ (∫ x, q x ∂K) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
    _ ≤ _ := h2.trans h4.le

end One

section Two

variable (hp : p.good) {J J' : Measure (PlanePair p)} (hJ : PlanePrescription p J)
  (hJ' : PlanePrescription p J') (hc : ∀ᵐ x ∂J', kapR x.1 = x.1)
include hp hJ hJ' hc

/-- **All resonant characters pair equally with products of phases.** -/
theorem char_all {f : PlaneTest} (hf : resonant p.r f) {T : ℝ} {Z : PlaneRay → ℂ} (hZ : Adm p T Z) :
    ∫ x : PlanePair p, Z x.1 * x.2.character f ∂J = ∫ x : PlanePair p, Z x.1 * x.2.character f ∂J' := by
  obtain ⟨ψ, hψ⟩ := exists_center p 0
  have hbd : Tendsto (fun n => 2 - 2 * Real.exp (-(planeCov (remT f ψ n) (remT f ψ n) / 2))) atTop
      (𝓝 0) := by
    have h1 : Continuous fun v : ℝ => 2 - 2 * Real.exp (-(v / 2)) := by fun_prop
    have h2 := (h1.tendsto 0).comp (planeCov_remT f ψ)
    rw [zero_div, neg_zero, Real.exp_zero, mul_one, sub_self] at h2
    exact h2
  have key : ∀ {K : Measure (PlanePair p)}, PlanePrescription p K →
      Tendsto (fun n => ∫ x : PlanePair p, Z x.1 * x.2.character (offT f ψ n) ∂K) atTop
        (𝓝 (∫ x : PlanePair p, Z x.1 * x.2.character f ∂K)) := by
    intro K hK
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have h3 : Tendsto (fun n => ‖(∫ x : PlanePair p, Z x.1 * x.2.character (offT f ψ n) ∂K) -
        ∫ x : PlanePair p, Z x.1 * x.2.character f ∂K‖ ^ 2) atTop (𝓝 0) := by
      refine squeeze_zero (fun n => by positivity) (fun n => ?_) hbd
      rw [norm_sub_rev]
      exact char_replace hp hK hf (mass_remT f hψ.mass_one n)
        ((hZ.aesm hK).mono ((recFilt K p.ρ).le T)) fun x => hZ.norm x.1
    have h4 := (Real.continuous_sqrt.tendsto 0).comp h3
    rw [Real.sqrt_zero] at h4
    exact h4.congr fun n => Real.sqrt_sq (norm_nonneg _)
  refine tendsto_nhds_unique (key hJ) ((key hJ').congr fun n => ?_)
  obtain ⟨δ, hδ, hoff⟩ := offT_off f (by positivity) hψ.off n
  refine (char_adm hp hJ hJ' hc ?_ hδ hoff hZ).symm
  obtain ⟨k, hk⟩ := hf
  exact ⟨k, by rw [mass_offT f hψ.mass_one, hk]⟩

/-- **The joint law of the recovered ray and the field.** -/
theorem map_joint_eq : J.map (fun x : PlanePair p => (kapR x.1, x.2)) =
    J'.map (fun x : PlanePair p => (kapR x.1, x.2)) := by
  have : IsProbabilityMeasure J := hJ.1
  have : IsProbabilityMeasure J' := hJ'.1
  have hr := r_pos hp
  have hPm : Measurable fun x : PlanePair p => Pth p x.1 := measurable_Pth.comp measurable_fst
  have hm : ∀ {K : Measure (PlanePair p)}, PlanePrescription p K →
      AEMeasurable (fun x : PlanePair p => (kapR x.1, x.2)) K := fun hK =>
    (aemeasurable_kapR hp hK).prodMk measurable_snd.aemeasurable
  have hev : ∀ A : Set CPath, MeasurableSet A →
      (J.restrict ((fun x : PlanePair p => Pth p x.1) ⁻¹' A)).map Prod.snd =
        (J'.restrict ((fun x : PlanePair p => Pth p x.1) ⁻¹' A)).map Prod.snd := fun A hA => by
    refine N24_4.finite_law hr fun f hf => ?_
    have hχ := N21_2.measurable_character hr hf
    have hi : ∀ (K : Measure (PlanePair p)) [IsProbabilityMeasure K],
        Integrable (fun x : PlanePair p => x.2.character f) K := fun K _ =>
      Integrable.of_bound (hχ.comp measurable_snd).aestronglyMeasurable 1
        (.of_forall fun x => (norm_cis _).le)
    rw [integral_map measurable_snd.aemeasurable hχ.aestronglyMeasurable,
      integral_map measurable_snd.aemeasurable hχ.aestronglyMeasurable]
    refine total_complex hPm hPm (hi J) (hi J') ?_ hA
    rintro _ ⟨S, k, rfl⟩
    obtain ⟨u, hu⟩ := S.bddAbove
    exact char_all hp hJ hJ' hc hf (adm_trig (p := p) S k u fun t ht => hu ht)
  have rect : ∀ (H : Set PlaneRay), MeasurableSet H → ∀ B : Set (WPField p.r), MeasurableSet B →
      J.map (fun x : PlanePair p => (kapR x.1, x.2)) (H ×ˢ B) =
        J'.map (fun x : PlanePair p => (kapR x.1, x.2)) (H ×ˢ B) := by
    intro H hH B hB
    obtain ⟨A, hA, he⟩ := kapR_event hp hH
    have h1 : ∀ {K : Measure (PlanePair p)}, PlanePrescription p K →
        K.map (fun x : PlanePair p => (kapR x.1, x.2)) (H ×ˢ B) =
          (K.restrict ((fun x : PlanePair p => Pth p x.1) ⁻¹' A)).map Prod.snd B := fun {K} hK => by
      rw [Measure.map_apply_of_aemeasurable (hm hK) (hH.prod hB), Measure.map_apply measurable_snd hB,
        Measure.restrict_apply (measurable_snd hB)]
      refine measure_congr ?_
      filter_upwards [he K hK] with x hx
      refine propext ?_
      show (kapR x.1 ∈ H ∧ x.2 ∈ B) ↔ (x.2 ∈ B ∧ Pth p x.1 ∈ A)
      rw [hx, and_comm]
    rw [h1 hJ, h1 hJ', hev A hA]
  have : IsProbabilityMeasure (J.map fun x : PlanePair p => (kapR x.1, x.2)) :=
    (Measure.isProbabilityMeasure_map_iff (hm hJ)).2 inferInstance
  have : IsProbabilityMeasure (J'.map fun x : PlanePair p => (kapR x.1, x.2)) :=
    (Measure.isProbabilityMeasure_map_iff (hm hJ')).2 inferInstance
  refine ext_of_generate_finite _ generateFrom_prod.symm isPiSystem_prod ?_ ?_
  · rintro _ ⟨H, hH, B, hB, rfl⟩
    exact rect H hH B hB
  · rw [measure_univ, measure_univ]

end Two

end IGBlueprint.Lib.N21_3Fin
