import IGBlueprint.Lib.PrintedP16LimitStatements
import IGBlueprint.Lib.N25_1FinMean
import IGBlueprint.Lib.N29_7TerminalLimit

/-! The limit lemma for fields in a Greenian window, from the convergence of the Green variances and
the limit of Gaussian conditional characters. The limit mean is made a distribution by the theorem
that the conditional mean of a random distribution is a random distribution. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology QuantumZipper QuantumZipper.K3
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.PrintedIV.Limit

/-- The Green variance is read off the modulus of the conditional character. -/
private theorem fieldLimit_variance {Ω : Type} {G : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {D : Window} (hle : G ≤ mΩ)
    {h M : Ω → Fld D} {A : Ω → Set ℂ} (hg : GreenGiven P G h M A) (φ : Test D) :
    ∃ v : Ω → ℝ, Measurable[G] v ∧ (∀ x, 0 ≤ v x) ∧
      ∀ᵐ x ∂P, v x = greenCov (A x) φ φ := by
  refine ⟨fun x => max 0 (-2 * Real.log ‖(P[fun y => cis (h y φ) | G]) x‖), ?_,
    fun x => le_max_left _ _, ?_⟩
  · exact measurable_const.max
      ((Real.measurable_log.comp stronglyMeasurable_condExp.norm.measurable).const_mul _)
  have h1 : ∀ᵐ x ∂P, ‖(P[fun y => cis (h y φ) | G]) x‖ ≤ 1 := by
    have e : (fun y => ‖cis (h y φ)‖) = fun _ => (1 : ℝ) :=
      funext fun y => Complex.norm_exp_ofReal_mul_I _
    filter_upwards [norm_condExp_le (μ := P) (m := G) (fun y => cis (h y φ))] with x hx
    rwa [e, condExp_const hle] at hx
  filter_upwards [h1, hg.2.2 φ] with x h1x h2x
  have e : ‖charGaussian (M x φ) (greenCov (A x) φ φ)‖
      = Real.exp (-(greenCov (A x) φ φ) / 2) := by
    rw [charGaussian, Complex.norm_exp]
    congr 1
    try simp [neg_div]
  rw [h2x, e] at h1x ⊢
  have h0 : 0 ≤ greenCov (A x) φ φ := by
    have := Real.exp_le_one_iff.1 h1x
    linarith
  rw [Real.log_exp, show -2 * (-(greenCov (A x) φ φ) / 2) = greenCov (A x) φ φ by ring]
  exact max_eq_right h0

/-- The conditional character of `X - z` given `z`-measurable information. -/
private theorem fieldLimit_char {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {G : MeasurableSpace Ω} (hle : G ≤ mΩ) {X z w : Ω → ℝ}
    (hX : AEMeasurable X P) (hz : StronglyMeasurable[G] z)
    (hc : ∀ c : ℝ, P[fun x => cis (c * X x) | G] =ᵐ[P]
      fun x => charGaussian (c * z x) (c ^ 2 * w x))
    (s : ℝ) {S : Set Ω} (hS : MeasurableSet[G] S) {Y : Ω → ℝ} (hY : ∀ᵐ x ∂P, Y x = X x - z x) :
    ∫ x in S, cis (s * Y x) ∂P
      = ∫ x in S, ((Real.exp (-(s ^ 2 * w x / 2)) : ℝ) : ℂ) ∂P := by
  have hcis : Continuous cis := by unfold cis; fun_prop
  have hb (u : ℝ) : ‖cis u‖ = 1 := Complex.norm_exp_ofReal_mul_I _
  have hint (u : Ω → ℝ) (hu : AEMeasurable u P) : Integrable (fun x => cis (u x)) P :=
    Integrable.of_bound (hcis.comp_aestronglyMeasurable hu.aestronglyMeasurable) 1
      (ae_of_all _ fun x => (hb _).le)
  have hzm : AEMeasurable z P := (hz.mono hle).measurable.aemeasurable
  set f : Ω → ℂ := fun x => cis (-(s * z x)) with hf
  set g : Ω → ℂ := fun x => cis (s * X x) with hg
  have hfm : AEStronglyMeasurable[G] f P :=
    (hcis.comp_stronglyMeasurable (hz.const_mul s).neg).aestronglyMeasurable
  have e : (fun x => cis (s * Y x)) =ᵐ[P] fun x => f x * g x := by
    filter_upwards [hY] with x hx
    simp only [hf, hg, cis, hx, ← Complex.exp_add]
    congr 1; push_cast; ring
  have hfg : Integrable (fun x => f x * g x) P := by
    refine Integrable.of_bound ((hfm.mono hle).mul
      (hint _ (hX.const_mul s)).aestronglyMeasurable) 1 (ae_of_all _ fun x => ?_)
    rw [norm_mul, hf, hg]; simp only [hb, mul_one, le_refl]
  have h1 : P[fun x => f x * g x | G] =ᵐ[P] fun x => f x * (P[g | G]) x :=
    condExp_bilin_of_aestronglyMeasurable_left (ContinuousLinearMap.mul ℝ ℂ) hfm hfg
      (hint _ (hX.const_mul s))
  have h2 : P[fun x => f x * g x | G] =ᵐ[P]
      fun x => ((Real.exp (-(s ^ 2 * w x / 2)) : ℝ) : ℂ) := by
    filter_upwards [h1, hc s] with x h1x h2x
    rw [h1x, hg, h2x, hf]
    simp only [cis, charGaussian, ← Complex.exp_add, Complex.ofReal_exp]
    congr 1; push_cast; ring
  rw [setIntegral_congr_ae (hle _ hS) (e.mono fun x hx _ => hx),
    ← setIntegral_condExp hle hfg hS]
  exact setIntegral_congr_ae (hle _ hS) (h2.mono fun x hx _ => hx)

/-- **Statement 4 from statements 2 and 3.** -/
theorem field_limit (hGL : GreenLimitStmt) (hC : CharLimitStmt) : FieldLimitStmt := by
  intro D _ m _ Ω mΩ P _ h hh G hGm hle M K hK hg
  have hle' : (⨆ n, G n) ≤ mΩ := iSup_le hle
  choose v hvm hv0 hv using fun (φ : Test D) n => fieldLimit_variance (hle n) (hg n) φ
  set w : Test D → Ω → ℝ := fun φ x => greenCov (points D \ closure (⋃ n, K n x)) φ φ with hw
  have hvw (φ : Test D) : ∀ᵐ x ∂P, Tendsto (fun n => v φ n x) atTop (𝓝 (w φ x)) := by
    filter_upwards [hK, ae_all_iff.2 (hv φ)] with x hx hvx
    exact (hGL (points D) D.isOpen (fun n => K n x) hx φ φ.contDiff.continuous
      φ.hasCompactSupport).congr fun n => (hvx n).symm
  have hXm (φ : Test D) : AEMeasurable (fun x => h x φ) P :=
    (LQGMetric.measurable_distOn_apply φ).comp_aemeasurable hh.1
  have hscale (φ : Test D) (c : ℝ) (n : ℕ) : P[fun x => cis (c * h x φ) | G n] =ᵐ[P]
      fun x => charGaussian (c * M n x φ) (c ^ 2 * v φ n x) := by
    have e : (fun x => cis (h x (c • φ))) = fun x => cis (c * h x φ) :=
      funext fun x => by rw [map_smul, smul_eq_mul]
    filter_upwards [(hg n).2.2 (c • φ), hv φ n] with x hx hvx
    rw [e] at hx
    rw [hx, map_smul, smul_eq_mul, hvx]
    congr 1
    exact IGBlueprint.Lib.N29_7.Limit.zeroGFFTestCov_smul_any _ _ c
  have hz (φ : Test D) := hC Ω P (fun x => h x φ) (hXm φ) G hGm hle (fun n x => M n x φ)
    (v φ) (w φ)
    (fun n => (LQGMetric.measurable_distOn_apply φ).comp_aemeasurable (hg n).1)
    (fun n => ((hvm φ n).mono (hle n) le_rfl).aemeasurable) (hv0 φ) (hvw φ) (hscale φ)
  choose z0 hz0m hz0lim hz0char using hz
  set z : Test D → Ω → ℝ := fun φ => (hz0m φ).mk (z0 φ) with hzdef
  have hzm (φ : Test D) : StronglyMeasurable[⨆ n, G n] (z φ) := (hz0m φ).stronglyMeasurable_mk
  have hze (φ : Test D) : z0 φ =ᵐ[P] z φ := (hz0m φ).ae_eq_mk
  have hlim (φ : Test D) : ∀ᵐ x ∂P, Tendsto (fun n => M n x φ) atTop (𝓝 (z φ x)) := by
    filter_upwards [hz0lim φ, hze φ] with x hx he
    rwa [← he]
  have hchar (φ : Test D) (c : ℝ) : P[fun x => cis (c * h x φ) | ⨆ n, G n] =ᵐ[P]
      fun x => charGaussian (c * z φ x) (c ^ 2 * w φ x) := by
    filter_upwards [hz0char φ c, hze φ] with x hx he
    rw [hx, he]
  have hwm (φ : Test D) : AEStronglyMeasurable[⨆ n, G n] (w φ) P := by
    have hm : Measurable[⨆ n, G n] fun x => limsup (fun n => v φ n x) atTop := by
      have hn (n : ℕ) : Measurable[⨆ n, G n] (v φ n) := (hvm φ n).mono (le_iSup G n) le_rfl
      let _ : MeasurableSpace Ω := ⨆ n, G n
      exact Measurable.limsup hn
    refine ⟨_, hm.stronglyMeasurable, ?_⟩
    filter_upwards [hvw φ] with x hx
    exact hx.limsup_eq.symm
  set h' : Ω → Fld D := hh.1.mk h with hh'
  have hh'm : Measurable h' := hh.1.measurable_mk
  have hhe : h =ᵐ[P] h' := hh.1.ae_eq_mk
  have hCG (φ : Test D) : IGBlueprint.Lib.N22_1Fin.CG P (⨆ n, G n)
      (fun x => h' x φ - z φ x) (w φ) := by
    refine ⟨?_, hwm φ, ?_, fun s S hS => ?_⟩
    · exact ((LQGMetric.measurable_distOn_apply φ).comp hh'm).aemeasurable.sub
        ((hzm φ).mono hle').measurable.aemeasurable
    · filter_upwards [hvw φ] with x hx
      exact ge_of_tendsto' hx fun n => hv0 φ n x
    · refine fieldLimit_char hle' (hXm φ) (hzm φ) (hchar φ) s hS ?_
      filter_upwards [hhe] with x hx
      rw [hx]
  have hadd (φ ψ : Test D) : ∀ᵐ x ∂P, h' x (φ + ψ) - z (φ + ψ) x
      = (h' x φ - z φ x) + (h' x ψ - z ψ x) := by
    filter_upwards [hlim (φ + ψ), hlim φ, hlim ψ] with x h1 h2 h3
    have e : z (φ + ψ) x = z φ x + z ψ x :=
      tendsto_nhds_unique (h1.congr fun n => map_add _ _ _) (h2.add h3)
    rw [map_add, e]; ring
  have hsmul (c : ℝ) (φ : Test D) : ∀ᵐ x ∂P, h' x (c • φ) - z (c • φ) x
      = c * (h' x φ - z φ x) := by
    filter_upwards [hlim (c • φ), hlim φ] with x h1 h2
    have e : z (c • φ) x = c * z φ x :=
      tendsto_nhds_unique (h1.congr fun n => by rw [map_smul, smul_eq_mul]) (h2.const_mul c)
    rw [map_smul, smul_eq_mul, e]; ring
  have hXz (φ : Test D) : AEStronglyMeasurable[⨆ n, G n]
      (fun x => h' x φ - (h' x φ - z φ x)) P := by
    have e : (fun x => h' x φ - (h' x φ - z φ x)) = z φ := funext fun x => by ring
    rw [e]
    exact (hzm φ).aestronglyMeasurable
  obtain ⟨N, hNm, hN⟩ := IGBlueprint.Lib.N25_1Fin.exists_mean hle' hh'm hCG hadd hsmul hXz
  have hNz (φ : Test D) : ∀ᵐ x ∂P, N x φ = z φ x := by
    filter_upwards [hN φ] with x hx
    rw [hx]; ring
  refine ⟨N, ⟨hNm, fun B hB => ?_, fun φ => ?_⟩, fun φ => ?_⟩
  · rw [LQGMetric.distOn_measurableSpace_eq_comap] at hB
    obtain ⟨T, hT, rfl⟩ := hB
    refine ⟨(fun x j => z (LQGMetric.distGen D j) x) ⁻¹' T, ?_, ?_⟩
    · have hm : Measurable[⨆ n, G n] fun x j => z (LQGMetric.distGen D j) x := by
        let _ : MeasurableSpace Ω := ⨆ n, G n
        exact measurable_pi_iff.2 fun j => (hzm _).measurable
      exact hm hT
    · filter_upwards [ae_all_iff.2 fun j => hNz (LQGMetric.distGen D j)] with x hx
      simp only [mem_preimage, funext hx]
  · have h1 := hchar φ 1
    simp only [one_mul, one_pow] at h1
    filter_upwards [h1, hNz φ] with x hx hNx
    rw [hx, hNx]
  · filter_upwards [hlim φ, hNz φ] with x hx hNx
    rwa [hNx]

end IGBlueprint.PrintedIV.Limit
