import IGBlueprint.Lib.PrintedP16PlaneInfinityLimit
import IGBlueprint.Lib.PrintedP16CurveEndMarkov
import IGBlueprint.Lib.N21_2FinPush
import IGBlueprint.Lib.N24_5Closed
import IGBlueprint.Lib.N22_1FinPathMeas
import IGBlueprint.Lib.N21_3Stop

set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.PrintedIV.PlaneInf
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N22_1Fin LQGMetric
open IGBlueprint.Lib.N21_2Fin (bumpT ctr rad tests)

/-! # The conditional mean at the time infinity: the probability -/

local instance : Countable ℚ≥0 := inferInstanceAs (Countable {q : ℚ // 0 ≤ q})

variable (p : Seed) (hp : p.good) (J : Measure (PlanePair p))

theorem cis_two_pi (k : ℤ) : cis (k * (2 * π)) = 1 := by
  unfold cis
  push_cast
  rw [← Complex.exp_int_mul_two_pi_mul_I k]
  congr 1
  ring

theorem charGaussian_cis (m s : ℝ) : charGaussian m s = cis m * Complex.exp (-(s : ℂ) / 2) := by
  unfold charGaussian cis
  rw [← Complex.exp_add]
  congr 1
  ring

theorem sub_eq_of_cis {a b : ℝ} (h : cis a = cis b) : ∃ j : ℤ, a - b = j * (2 * π) := by
  unfold cis at h
  obtain ⟨j, hj⟩ := Complex.exp_eq_exp_iff_exists_int.1 h
  refine ⟨j, ?_⟩
  have h' := congrArg Complex.im hj
  simp at h'
  linarith

theorem mass_smul_test (c : ℝ) (φ : PlaneTest) : mass (c • φ) = c * mass φ := by
  unfold mass
  have e : ∀ z, (c • φ) z = c * φ z := fun _ => rfl
  simp only [e]
  rw [integral_const_mul]

theorem mass_bumpT (i j : ℕ) : mass (bumpT i j) = 1 :=
  (IGBlueprint.Lib.N21_2Fin.bumpF i j).integral_normed

include hp in
theorem ae_curve : ∀ᵐ e ∂p.rayLaw, e.generated ∧ Continuous e.X ∧ Continuous e.η ∧
    Tendsto e.η atBot (𝓝 0) ∧ Tendsto (fun t => ‖e.η t‖) atTop atTop := by
  obtain ⟨G, hG⟩ := IGBlueprint.Lib.N24_5.Closed.exists_F hp
  have hfar : ∀ᵐ e ∂p.rayLaw, Tendsto e.η atTop (Bornology.cobounded ℂ) :=
    hG.mono fun _ he => he.2.2.2.1
  filter_upwards [ae_rayLaw_starts hp, hfar] with e he hf
  exact ⟨he.2.1, he.2.2.1, he.1.1.2.1, IGBlueprint.Lib.N22_1Fin.Starts.tendsto he.1,
    tendsto_norm_atTop_iff_cobounded.2 hf⟩

theorem ae_of_ray (hJf : J.map Prod.fst = p.rayLaw) {P : PlaneRay → Prop}
    (h : ∀ᵐ e ∂p.rayLaw, P e) : ∀ᵐ x ∂J, P x.1 := by
  rw [← hJf] at h
  exact ae_of_ae_map measurable_fst.aemeasurable h

include hp in
theorem readSigma_const_mono (hJf : J.map Prod.fst = p.rayLaw) :
    Monotone fun q : ℚ≥0 => readSigma J (fun x => x.1.record p.ρ (q : ℝ)) := by
  intro m n hmn
  have hmn' : (m : ℝ) ≤ (n : ℝ) := by exact_mod_cast hmn
  let f := fun z : ℝ × (ℝ → ℂ × ℝ × ℂ) × CircleWord =>
    rebuild p.ρ (min z.1 (m : ℝ), rationals fun s => z.2.1 (min s (m : ℝ)))
  have hf : Measurable f := by
    have h1 : Measurable fun z : ℝ × (ℝ → ℂ × ℝ × ℂ) × CircleWord =>
        rationals fun s => z.2.1 (min s (m : ℝ)) :=
      Measurable.of_eval fun q =>
        (measurable_pi_apply (min (q : ℝ) (m : ℝ))).comp (measurable_fst.comp measurable_snd)
    exact (measurable_rebuild p.ρ).comp ((measurable_fst.min measurable_const).prodMk h1)
  refine IGBlueprint.Lib.N42_1Fin.readSigma_mono_of hf ?_
  have h : ∀ᵐ e ∂p.rayLaw, e.record p.ρ (m : ℝ) = f (e.record p.ρ (n : ℝ)) := by
    filter_upwards [ae_rayLaw_starts hp] with e he
    have hcut : (fun s => e.past (n : ℝ) (min s (m : ℝ))) = e.past (m : ℝ) := by
      funext s
      simp only [PlaneRay.past]
      rw [min_assoc, min_eq_left hmn']
    change _ = rebuild p.ρ (min (n : ℝ) (m : ℝ), rationals fun s => e.past (n : ℝ) (min s (m : ℝ)))
    rw [min_eq_right hmn', hcut]
    exact record_eq_rebuild p he.1.1 _
  exact ae_of_ray p J hJf h

include hp in
/-- The tested mean converges along all times, on the event that the disc is never swallowed. -/
theorem ae_tendsto_testAv (hJ : PlanePrescription p J) (hJf : J.map Prod.fst = p.rayLaw)
    (i j : ℕ) : ∀ᵐ x ∂J, Forever x.1 i j → ∃ l, Tendsto (testAv p x.1 i j) atTop (𝓝 l) := by
  have : IsProbabilityMeasure J := hJ.1
  have hr : 0 < p.r := IGBlueprint.Lib.N21_2.seed_r_pos hp
  set u : ℝ := 2 * π / p.r with hu
  have hur : p.r * u = 2 * π := by rw [hu]; field_simp
  have hu0 : u ≠ 0 := by
    intro h
    rw [h, mul_zero] at hur
    exact (by positivity : (2 : ℝ) * π ≠ 0) hur.symm
  set ψ : PlaneTest := u • bumpT i j with hψ
  have hmψ : mass ψ = u := by rw [hψ, mass_smul_test, mass_bumpT, mul_one]
  have hres : resonant p.r ψ := ⟨1, by rw [hmψ, hur]; simp⟩
  set H : PlanePair p → PlaneField := fun x => x.2.rep with hHdef
  have hH : Measurable H := (IGBlueprint.Lib.N21_2.measurable_rep hr).comp measurable_snd
  have hint : Integrable (fun x => cis (H x ψ)) J :=
    Integrable.of_bound (continuous_cis.measurable.comp
        ((measurable_distOn_apply ψ).comp hH)).aestronglyMeasurable 1
      (ae_of_all _ fun x => (norm_cis _).le)
  set 𝓕 : Filtration ℚ≥0 (inferInstance : MeasurableSpace (PlanePair p)) :=
    ⟨fun q => readSigma J (fun x => x.1.record p.ρ (q : ℝ)),
      readSigma_const_mono p hp J hJf, fun _ => IGBlueprint.Lib.N21_3.readSigma_le _ _⟩ with h𝓕
  have hgen := ae_of_ray p J hJf (ae_curve p hp)
  have hq (q : ℚ≥0) : ∀ᵐ x ∂J, Forever x.1 i j →
      (J[fun x => cis (H x ψ) | 𝓕 q]) x
        = cis (u * testAv p x.1 i j q) * Complex.exp (-(greenCov (x.1.outside q) ψ ψ : ℂ) / 2) := by
    have hst : ∀ t : ℝ, Known p.rayLaw (observed fun e : PlaneRay => e.prefixTo t)
        {_e : PlaneRay | (q : ℝ) ≤ t} :=
      fun t => ⟨_, MeasurableSet.const _, ae_of_all _ fun _ => Iff.rfl⟩
    obtain ⟨M, hR, hG⟩ := plane_markov_curve p hp J hJ hJf (τ := fun _ => (q : ℝ))
      aemeasurable_const hst
    rw [readSigma_curve_record p hp J hJf aemeasurable_const] at hG
    filter_upwards [hG.2.2 ψ hres, hR, hgen] with x h1 h2 hg hF
    obtain ⟨-, k, hk⟩ := h2
    have hb : tsupport (bumpT i j : ℂ → ℝ) ⊆ x.1.exterior q := by
      rw [IGBlueprint.Lib.N21_2Fin.tsupport_bumpT]; exact hF _
    have hsupp : tsupport (ψ : ℂ → ℝ) ⊆ x.1.outside q := by
      have h3 : tsupport (ψ : ℂ → ℝ) ⊆ tsupport (bumpT i j : ℂ → ℝ) :=
        closure_mono (Function.support_const_smul_subset u (bumpT i j : ℂ → ℝ))
      exact (h3.trans hb).trans (IGBlueprint.Lib.N21_3.exterior_subset_outside (IGBlueprint.Lib.N21_2Fin.rd hg.1 (q : ℝ)))
    have e1 : M x ψ = ∫ z, (x.1.mean p q z + k * p.r) * ψ z := hk ψ hsupp
    have hopen := IGBlueprint.Lib.N21_2Fin.isOpen_exterior hg.1 (q : ℝ)
    have hcont : ContinuousOn (x.1.extMean p q) (x.1.exterior q) := by
      intro w hw
      obtain ⟨d, hd, hB⟩ := Metric.isOpen_iff.1 hopen w hw
      exact (harmonic_extMean hg.1 p hd hB w
        (mem_ball_self hd)).1.continuousAt.continuousWithinAt
    have i1 : Integrable (fun z => x.1.extMean p q z * bumpT i j z) :=
      continuous_mul_test hopen hcont (bumpT i j) hb
    have i2 : Integrable (ψ : ℂ → ℝ) :=
      ψ.continuous.integrable_of_hasCompactSupport ψ.hasCompactSupport
    have e2 : (fun z => (x.1.mean p q z + k * p.r) * ψ z)
        = fun z => u * (x.1.extMean p q z * bumpT i j z) + (k * p.r) * ψ z := by
      funext z
      have e3 : ψ z = u * bumpT i j z := rfl
      have e4 : x.1.mean p q z * bumpT i j z = x.1.extMean p q z * bumpT i j z := by
        by_cases hz : z ∈ tsupport (bumpT i j : ℂ → ℝ)
        · have e5 : x.1.mean p q z = x.1.extMean p q z := by
            unfold PlaneRay.mean; exact ite_eq_left (hb hz)
          rw [e5]
        · rw [image_eq_zero_of_notMem_tsupport hz, mul_zero, mul_zero]
      rw [add_mul, ← e4]
      congr 1
      rw [e3]
      ring
    have e6 : M x ψ = u * testAv p x.1 i j q + k * (2 * π) := by
      rw [e1, e2, integral_add (i1.const_mul u) (i2.const_mul _), integral_const_mul,
        integral_const_mul]
      change u * testAv p x.1 i j q + (k * p.r) * mass ψ = _
      rw [hmψ, mul_assoc, hur]
    change (J[fun x => cis (H x ψ) | readSigma J (fun x => x.1.record p.ρ (q : ℝ))]) x = _
    refine h1.trans ?_
    rw [charGaussian_cis, e6, cis_add, cis_two_pi, mul_one]
  have htop : ∀ᵐ e ∂p.rayLaw, Tendsto
      (fun n : ℕ => greenCov (e.outside (stopAt (fun _ => ⊤) n e)) ψ ψ) atTop
      (𝓝 (greenCov (outsideUpTo e ⊤) ψ ψ)) :=
    tendsto_greenCov_stop p hp (τ := fun _ => ⊤) (ae_of_all _ fun _ => by simp) ψ
  filter_upwards [ae_all_iff.2 hq, ae_tendsto_condExp_rat 𝓕 hint
    (ae_of_all _ fun x => (norm_cis _).le), ae_of_ray p J hJf htop, hgen] with x h1 h2 h3 hg hF
  set f : ℝ → ℝ := testAv p x.1 i j with hf
  set v : ℝ → ℝ := fun t => greenCov (x.1.outside t) ψ ψ with hv
  set w : ℝ := greenCov (outsideUpTo x.1 ⊤) ψ ψ with hw
  set Y : ℂ := (J[fun x => cis (H x ψ) | ⨆ n : ℕ, 𝓕 (n : ℚ≥0)]) x with hY
  have hvn : Tendsto (fun n : ℕ => v n) atTop (𝓝 w) := by
    refine h3.congr fun n => ?_
    have e : stopAt (fun _ => ⊤) n x.1 = n := by
      unfold stopAt; rw [min_eq_right le_top, EReal.toReal_coe]
    rw [e]
  have hexp (a : ℝ) : Complex.exp (-(a : ℂ) / 2) * Complex.exp ((a : ℂ) / 2) = 1 := by
    rw [← Complex.exp_add, neg_div, neg_add_cancel, Complex.exp_zero]
  have hexpt {l : Filter ℕ} {g : ℕ → ℝ} {a : ℝ} (h : Tendsto g l (𝓝 a)) :
      Tendsto (fun n => Complex.exp ((g n : ℂ) / 2)) l (𝓝 (Complex.exp ((a : ℂ) / 2))) :=
    Complex.continuous_exp.continuousAt.tendsto.comp
      ((Complex.continuous_ofReal.continuousAt.tendsto.comp h).div_const 2)
  have hn : Tendsto (fun n : ℕ => cis (u * f n)) atTop (𝓝 (Y * Complex.exp ((w : ℂ) / 2))) := by
    have h4 : Tendsto (fun n : ℕ => (J[fun x => cis (H x ψ) | 𝓕 (n : ℚ≥0)]) x) atTop (𝓝 Y) := by
      exact h2.comp tendsto_natCast_atTop_atTop
    refine (h4.mul (hexpt hvn)).congr fun n => ?_
    rw [h1 n hF, mul_assoc]
    have e : (((n : ℚ≥0)) : ℝ) = (n : ℝ) := NNRat.cast_natCast n
    rw [e, hexp, mul_one]
  have hY1 : ‖Y * Complex.exp ((w : ℂ) / 2)‖ = 1 :=
    tendsto_nhds_unique hn.norm (by simp only [norm_cis]; exact tendsto_const_nhds)
  have hY0 : Y ≠ 0 := by
    intro h
    rw [h, zero_mul, norm_zero] at hY1
    exact zero_ne_one hY1
  have hrat : Tendsto (fun q : ℚ≥0 => cis (u * f q)) atTop (𝓝 (Y / (‖Y‖ : ℂ))) := by
    have h4 : Tendsto (fun q : ℚ≥0 => (J[fun x => cis (H x ψ) | 𝓕 q]) x) atTop (𝓝 Y) := h2
    refine (h4.div ((Complex.continuous_ofReal.continuousAt.tendsto.comp h4.norm))
      (Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 hY0))).congr fun q => ?_
    change (J[fun x => cis (H x ψ) | 𝓕 q]) x
      / (‖(J[fun x => cis (H x ψ) | 𝓕 q]) x‖ : ℂ) = _
    have e1 : -(v q : ℂ) / 2 = ((-(v q) / 2 : ℝ) : ℂ) := by push_cast; ring
    rw [h1 q hF]
    change cis (u * f q) * Complex.exp (-(v q : ℂ) / 2)
      / (‖cis (u * f q) * Complex.exp (-(v q : ℂ) / 2)‖ : ℂ) = _
    rw [norm_mul, norm_cis, one_mul, e1, Complex.norm_exp_ofReal, ← Complex.ofReal_exp]
    exact mul_div_cancel_right₀ _ (Complex.ofReal_ne_zero.2 (Real.exp_pos _).ne')
  have hcf : ContinuousOn f (Ici 0) := continuousOn_testAv hg.1 hg.2.1 hp.1 hF
  have hc : ContinuousOn (fun t => cis (u * f t)) (Ici 0) :=
    continuous_cis.comp_continuousOn (continuousOn_const.mul hcf)
  exact tendsto_of_tendsto_cis hu0 hcf (tendsto_atTop_of_rat hc hrat)

include hp in
/-- Almost every curve has what the analysis along one curve uses. -/
theorem ae_path (hJ : PlanePrescription p J) (hJf : J.map Prod.fst = p.rayLaw) :
    ∀ᵐ x ∂J, Path p x.1 := by
  have hh (n : ℕ) : ∀ᵐ x ∂J, InnerProductSpace.HarmonicOnNhd (x.1.mean p n) (x.1.outside n) := by
    have hst : ∀ t : ℝ, Known p.rayLaw (observed fun e : PlaneRay => e.prefixTo t)
        {_e : PlaneRay | (n : ℝ) ≤ t} :=
      fun t => ⟨_, MeasurableSet.const _, ae_of_all _ fun _ => Iff.rfl⟩
    obtain ⟨M, hR, -⟩ := plane_markov_curve p hp J hJ hJf (τ := fun _ => (n : ℝ))
      aemeasurable_const hst
    exact hR.mono fun x hx => hx.1.1
  filter_upwards [ae_of_ray p J hJf (ae_curve p hp), ae_all_iff.2 hh,
    ae_all_iff.2 (fun i => ae_all_iff.2 (fun j => ae_tendsto_testAv p hp J hJ hJf i j))]
    with x hg h1 h2
  exact ⟨hg.1, hg.2.1, hg.2.2.1, hp.1, hg.2.2.2.1, hg.2.2.2.2, h2, h1⟩

end IGBlueprint.PrintedIV.PlaneInf
