import IGBlueprint.Lib.N26_1FinTilt
import LQGMetric.Field.StandardBorelRange

/-!
# Node 26.1: the tilt of a Green conditional law is a Green conditional law

* `greenGiven_exp_real`: the conditional expectation of `exp (t h(ψ))`;
* `mean_unique`: the mean of a Green conditional law is almost surely unique;
* `greenGiven_tilt`: under the density `exp (t h(ψ) + c)` the mean gains `t Cov_A(ψ, ·)`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N26_1Fin

open IGBlueprint IGBlueprint.Lib.N22_1Fin LQGMetric

variable {Ω : Type} {G : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
  [IsProbabilityMeasure P] {U : Window} {h M : Ω → Fld U} {A : Ω → Set ℂ}

theorem cis_zero : cis 0 = 1 := by simp [cis]

theorem greenCov_zero_right (hU : ZBAdmissible U) {K : Set ℂ} (hK : IsClosed K) (ψ : Test U) :
    greenCov (points U \ K) ψ (0 : Test U) = 0 := by
  have h1 := greenCov_smul_left hU (sv_le hK) 0 (0 : Test U) ψ
  rw [zero_smul, zero_mul, greenCov_comm hU (sv_le hK)] at h1
  exact h1

theorem greenGiven_exp_cplx (hG : G ≤ mΩ) (hh : Measurable h) (hU : ZBAdmissible U)
    (hA : Holes P U A) (hM : GreenGiven P G h M A) (ψ : Test U)
    (hexp : ∀ a : ℝ, Integrable (fun ω => Real.exp (a * h ω ψ)) P) (t : ℝ) :
    P[fun ω => ((Real.exp (t * h ω ψ) : ℝ) : ℂ) | G] =ᵐ[P]
      fun ω => ((Real.exp (t * M ω ψ + t ^ 2 * greenCov (A ω) ψ ψ / 2) : ℝ) : ℂ) := by
  have h1 := greenGiven_exp hG hh hU hA hM ψ 0 hexp t
  have e : (fun ω => ((Real.exp (t * h ω ψ) : ℝ) : ℂ) * cis (h ω (0 : Test U))) =
      fun ω => ((Real.exp (t * h ω ψ) : ℝ) : ℂ) := by
    funext ω; rw [map_zero, cis_zero, mul_one]
  rw [e] at h1
  filter_upwards [h1, hA] with ω h2 ⟨K, hK, hAK⟩
  rw [h2, hAK, greenCov_zero_right hU hK, greenCov_zero_right hU hK, map_zero]
  simp [charGaussian]

theorem greenGiven_exp_real (hG : G ≤ mΩ) (hh : Measurable h) (hU : ZBAdmissible U)
    (hA : Holes P U A) (hM : GreenGiven P G h M A) (ψ : Test U)
    (hexp : ∀ a : ℝ, Integrable (fun ω => Real.exp (a * h ω ψ)) P) (t : ℝ) :
    P[fun ω => Real.exp (t * h ω ψ) | G] =ᵐ[P]
      fun ω => Real.exp (t * M ω ψ + t ^ 2 * greenCov (A ω) ψ ψ / 2) := by
  have h1 := greenGiven_exp_cplx hG hh hU hA hM ψ hexp t
  have h2 := Complex.reCLM.comp_condExp_comm (m := G) (μ := P)
    (f := fun ω => ((Real.exp (t * h ω ψ) : ℝ) : ℂ)) (hexp t).ofReal
  filter_upwards [h1, h2] with ω h3 h4
  have h5 : (Complex.reCLM ∘ fun ω => ((Real.exp (t * h ω ψ) : ℝ) : ℂ)) =
      fun ω => Real.exp (t * h ω ψ) := funext fun _ => Complex.ofReal_re _
  rw [h5] at h4
  rw [← h4, Function.comp_apply, h3]
  exact Complex.ofReal_re _

/-! ## Reading fields from their pairings -/

omit [IsProbabilityMeasure P] in
theorem field_ae_eq {M M' : Ω → Fld U} (h : ∀ φ : Test U, (fun ω => M ω φ) =ᵐ[P] fun ω => M' ω φ) :
    M =ᵐ[P] M' := by
  filter_upwards [ae_all_iff.2 fun j : ℕ × ℕ => h (distGen U j)] with ω hω
  exact injective_distOn_pairings U (funext hω)

omit [IsProbabilityMeasure P] in
/-- A field whose pairings have versions measurable for `G` has a version measurable for `G`. -/
theorem exists_field_version {N : Ω → Fld U}
    (h : ∀ φ : Test U, ∃ f : Ω → ℝ, Measurable[G] f ∧ (fun ω => N ω φ) =ᵐ[P] f) :
    ∃ N₀ : Ω → Fld U, Measurable[G] N₀ ∧ N =ᵐ[P] N₀ := by
  have : Nonempty (Fld U) := ⟨0⟩
  choose f hf hN using fun j : ℕ × ℕ => h (distGen U j)
  let code (T : Fld U) (j : ℕ × ℕ) := T (distGen U j)
  have hc : Measurable code := measurable_pi_iff.2 fun j => measurable_distOn_apply _
  let e := hc.measurableEmbedding (injective_distOn_pairings U)
  refine ⟨fun ω => e.invFun fun j => f j ω, ?_, ?_⟩
  · exact e.measurable_invFun.comp (@measurable_pi_iff Ω (ℕ × ℕ) (fun _ => ℝ) G _ _ |>.2 hf)
  · filter_upwards [ae_all_iff.2 hN] with ω hω
    have : (fun j => f j ω) = code (N ω) := funext fun j => (hω j).symm
    simp only [this]
    exact (e.leftInverse_invFun _).symm

omit [IsProbabilityMeasure P] in
/-- The mean of a Green conditional law has a version measurable for the σ-algebra. -/
theorem exists_mean_version (hM : GreenGiven P G h M A) :
    ∃ M₀ : Ω → Fld U, Measurable[G] M₀ ∧ M =ᵐ[P] M₀ := by
  have : Nonempty (Fld U) := ⟨0⟩
  have : StandardBorelSpace (Fld U) := LQGMetric.standardBorelSpace_distOn U
  obtain ⟨g, hg, hgM⟩ := @known_factor Ω Ω mΩ G P (Fld U) _ _ _ id M fun B hB => by
    obtain ⟨C, hC, h⟩ := hM.2.1 B hB
    exact ⟨C, hC, h⟩
  exact ⟨g, hg, hgM⟩

/-- The variances of a Green conditional law have versions measurable for the σ-algebra. -/
theorem exists_var_version (hM : GreenGiven P G h M A) (φ : Test U) :
    ∃ f : Ω → ℝ, Measurable[G] f ∧ (fun ω => greenCov (A ω) φ φ) =ᵐ[P] f := by
  refine ⟨fun ω => -2 * Real.log ‖(P[fun ω => cis (h ω φ) | G]) ω‖, ?_, ?_⟩
  · exact (Real.measurable_log.comp stronglyMeasurable_condExp.norm.measurable).const_mul _
  · filter_upwards [hM.2.2 φ] with ω hω
    rw [hω]
    unfold charGaussian
    rw [Complex.norm_exp]
    simp
    ring

theorem exists_cov_version (hU : ZBAdmissible U) (hA : Holes P U A) (hM : GreenGiven P G h M A)
    (ψ φ : Test U) :
    ∃ f : Ω → ℝ, Measurable[G] f ∧ (fun ω => greenCov (A ω) ψ φ) =ᵐ[P] f := by
  obtain ⟨f₁, h₁, e₁⟩ := exists_var_version hM ((1 : ℝ) • ψ + φ)
  obtain ⟨f₂, h₂, e₂⟩ := exists_var_version hM ψ
  obtain ⟨f₃, h₃, e₃⟩ := exists_var_version hM φ
  refine ⟨fun ω => (f₁ ω - f₂ ω - f₃ ω) / 2, ((h₁.sub h₂).sub h₃).div_const 2, ?_⟩
  filter_upwards [e₁, e₂, e₃, hA] with ω a₁ a₂ a₃ ⟨K, hK, hAK⟩
  rw [← a₁, ← a₂, ← a₃, hAK]
  have := greenCov_quad hU (sv_le hK) 1 ψ φ
  change greenCov (points U \ K) _ _ = _ * greenCov (points U \ K) _ _ +
    _ * greenCov (points U \ K) _ _ + greenCov (points U \ K) _ _ at this
  rw [this]
  ring

/-- **The mean of a Green conditional law is unique.** -/
theorem mean_unique (hU : ZBAdmissible U) (hA : Holes P U A) {M' : Ω → Fld U}
    (hint : ∀ φ : Test U, Integrable (fun ω => h ω φ) P)
    (hM : GreenGiven P G h M A) (hM' : GreenGiven P G h M' A) : M =ᵐ[P] M' := by
  have key : ∀ {M : Ω → Fld U}, GreenGiven P G h M A → ∀ φ : Test U,
      P[fun ω => h ω φ | G] =ᵐ[P] fun ω => M ω φ := by
    intro M hM φ
    refine InteractingSLE.Coupling.MartMeans.condExp_ae_eq_of_condCharFun (𝒢 := G)
      (v := fun ω => greenCov (A ω) φ φ) (hint φ) fun c => ?_
    have e : (fun ω => Complex.exp (Complex.I * ((c * h ω φ : ℝ) : ℂ))) =
        fun ω => cis (h ω (c • φ)) := by
      funext ω
      rw [map_smul, smul_eq_mul]
      unfold cis
      rw [mul_comm]
    rw [e]
    filter_upwards [hM.2.2 (c • φ), hA] with ω h1 ⟨K, hK, hAK⟩
    rw [h1, hAK]
    unfold charGaussian
    rw [map_smul, smul_eq_mul]
    have hv : greenCov (points U \ K) ⇑(c • φ) ⇑(c • φ) = c ^ 2 * greenCov (points U \ K) φ φ :=
      N30_2AmbientCov.ambient_cov_smul_self hU (sv_le hK) c φ
    rw [hv]
    congr 1
    push_cast
    ring
  exact field_ae_eq fun φ => (key hM φ).symm.trans (key hM' φ)

/-! ## The tilt -/

omit [IsProbabilityMeasure P] in
theorem aesm_charGaussian {a v : Ω → ℝ} {a' v' : Ω → ℝ} (ha : Measurable[G] a') (hv : Measurable[G] v')
    (haa : a =ᵐ[P] a') (hvv : v =ᵐ[P] v') :
    AEStronglyMeasurable[G] (fun ω => charGaussian (a ω) (v ω)) P := by
  have hc : Continuous fun q : ℝ × ℝ => charGaussian q.1 q.2 := by
    unfold charGaussian; fun_prop
  refine ⟨fun ω => charGaussian (a' ω) (v' ω), ?_, ?_⟩
  · exact (hc.measurable.comp (ha.prodMk hv)).stronglyMeasurable
  · filter_upwards [haa, hvv] with ω h1 h2
    rw [h1, h2]

/-- **The tilt of a Green conditional law.** -/
theorem greenGiven_tilt (hG : G ≤ mΩ) (hh : Measurable h) (hU : ZBAdmissible U)
    (hA : Holes P U A) (hM : GreenGiven P G h M A) (ψ : Test U)
    (hexp : ∀ a : ℝ, Integrable (fun ω => Real.exp (a * h ω ψ)) P) (t c : ℝ)
    (hQ : IsProbabilityMeasure
      (P.withDensity fun ω => ENNReal.ofReal (Real.exp (t * h ω ψ + c)))) {N : Ω → Fld U}
    (hN : ∀ᵐ ω ∂P, ∀ φ : Test U, N ω φ = M ω φ + t * greenCov (A ω) ψ φ) :
    GreenGiven (P.withDensity fun ω => ENNReal.ofReal (Real.exp (t * h ω ψ + c))) G h N A := by
  set L : Ω → ℝ := fun ω => Real.exp (t * h ω ψ + c) with hL
  set Q := P.withDensity fun ω => ENNReal.ofReal (L ω) with hQdef
  have hQP : Q ≪ P := withDensity_absolutelyContinuous _ _
  have hLm : Measurable L :=
    Real.measurable_exp.comp ((((measurable_distOn_apply ψ).comp hh).const_mul t).add_const c)
  obtain ⟨M₀, hM₀, hMM⟩ := exists_mean_version hM
  have hNφ : ∀ φ : Test U, ∃ f : Ω → ℝ, Measurable[G] f ∧ (fun ω => N ω φ) =ᵐ[P] f := fun φ => by
    obtain ⟨f, hf, he⟩ := exists_cov_version hU hA hM ψ φ
    refine ⟨fun ω => M₀ ω φ + t * f ω,
      ((measurable_distOn_apply φ).comp hM₀).add (hf.const_mul t), ?_⟩
    filter_upwards [hN, hMM, he] with ω h1 h2 h3
    rw [h1 φ, h2, h3]
  obtain ⟨N₀, hN₀, hNN⟩ := exists_field_version hNφ
  refine ⟨⟨N₀, hN₀.mono hG le_rfl, hQP.ae_le hNN⟩, fun B hB => ⟨N₀ ⁻¹' B, hN₀ hB, ?_⟩,
    fun φ => ?_⟩
  · filter_upwards [hQP.ae_le hNN] with ω hω
    simp only [mem_preimage, hω]
  -- the character
  obtain ⟨v, hv, hvv⟩ := exists_var_version hM φ
  obtain ⟨n, hn, hnn⟩ := hNφ φ
  set Ψ : Ω → ℂ := fun ω => charGaussian (N ω φ) (greenCov (A ω) φ φ) with hΨ
  have hΨm : AEStronglyMeasurable[G] Ψ P := aesm_charGaussian hn hv hnn hvv
  have hΨ1 : ∀ᵐ ω ∂P, ‖Ψ ω‖ ≤ 1 := by
    filter_upwards [hA] with ω ⟨K, hK, hAK⟩
    simp only [hΨ, hAK]
    unfold charGaussian
    rw [Complex.norm_exp]
    refine Real.exp_le_one_iff.2 ?_
    have := greenCov_nonneg hU (sv_le hK) φ
    change 0 ≤ greenCov (points U \ K) φ φ at this
    simp only [Complex.sub_re, Complex.mul_re, Complex.I_re, zero_mul, Complex.I_im, one_mul,
      Complex.ofReal_im, sub_self, Complex.div_ofNat_re, Complex.ofReal_re, zero_sub]
    linarith
  have hLint : Integrable (fun ω => ((L ω : ℝ) : ℂ)) P := by
    have : (fun ω => ((L ω : ℝ) : ℂ)) = fun ω => ((Real.exp c * Real.exp (t * h ω ψ) : ℝ) : ℂ) := by
      funext ω; rw [hL, ← Real.exp_add, add_comm]
    rw [this]
    exact ((hexp t).const_mul _).ofReal
  have hcm : AEStronglyMeasurable (fun ω => cis (h ω φ)) P :=
    (measurable_test hh φ).aestronglyMeasurable
  have hLc : Integrable (fun ω => ((L ω : ℝ) : ℂ) * cis (h ω φ)) P :=
    hLint.mul_bdd (c := 1) hcm (ae_of_all _ fun _ => (norm_cis _).le)
  have hLΨ : Integrable (fun ω => ((L ω : ℝ) : ℂ) * Ψ ω) P :=
    hLint.mul_bdd (c := 1) (hΨm.mono hG) hΨ1
  -- the two conditional expectations agree
  have e1 := greenGiven_exp hG hh hU hA hM ψ φ hexp t
  have e2 := greenGiven_exp_cplx hG hh hU hA hM ψ hexp t
  have hi0 : Integrable (fun ω => ((Real.exp (t * h ω ψ) : ℝ) : ℂ)) P := (hexp t).ofReal
  have hi1 : Integrable (fun ω => ((Real.exp (t * h ω ψ) : ℝ) : ℂ) * Ψ ω) P :=
    hi0.mul_bdd (c := 1) (hΨm.mono hG) hΨ1
  have e3 := condExp_bilin_of_aestronglyMeasurable_right (ContinuousLinearMap.mul ℝ ℂ)
    hΨm hi1 hi0
  have e4 : P[fun ω => ((Real.exp (t * h ω ψ) : ℝ) : ℂ) * cis (h ω φ) | G] =ᵐ[P]
      P[fun ω => ((Real.exp (t * h ω ψ) : ℝ) : ℂ) * Ψ ω | G] := by
    filter_upwards [e1, e2, e3, hN] with ω a1 a2 a3 a4
    simp only [ContinuousLinearMap.mul_apply'] at a3
    rw [a1, a3, a2]
    simp only [hΨ, a4 φ]
  symm
  refine ae_eq_condExp_of_forall_setIntegral_eq hG (integrable_test hh φ) (fun s _ _ => ?_)
    (fun s hs _ => ?_) ?_
  · refine (Integrable.of_bound ((hΨm.mono hG).mono_ac hQP) 1 (hQP.ae_le hΨ1)).integrableOn
  · have hsm := hG _ hs
    have hden : ∀ f : Ω → ℂ, ∫ ω in s, f ω ∂Q = ∫ ω in s, ((L ω : ℝ) : ℂ) * f ω ∂P := fun f => by
      rw [hQdef, setIntegral_withDensity_eq_setIntegral_toReal_smul hLm.ennreal_ofReal
        (ae_of_all _ fun _ => ENNReal.ofReal_lt_top) f hsm]
      refine integral_congr_ae (ae_of_all _ fun ω => ?_)
      show (ENNReal.ofReal (L ω)).toReal • f ω = _
      rw [ENNReal.toReal_ofReal (Real.exp_pos _).le]
      exact Complex.real_smul
    rw [hden, hden]
    have hfac : ∀ f : Ω → ℂ, (fun ω => ((L ω : ℝ) : ℂ) * f ω) =
        fun ω => ((Real.exp c : ℝ) : ℂ) * (((Real.exp (t * h ω ψ) : ℝ) : ℂ) * f ω) := fun f => by
      funext ω; rw [hL]; simp only [Real.exp_add]; push_cast; ring
    rw [hfac, hfac, integral_const_mul, integral_const_mul]
    congr 1
    have hi2 : Integrable (fun ω => ((Real.exp (t * h ω ψ) : ℝ) : ℂ) * cis (h ω φ)) P :=
      hi0.mul_bdd (c := 1) hcm (ae_of_all _ fun _ => (norm_cis _).le)
    rw [← setIntegral_condExp hG hi1 hs, ← setIntegral_condExp hG hi2 hs]
    exact setIntegral_congr_ae hsm (e4.mono fun ω h _ => h.symm)
  · exact hΨm.mono_ac hQP

end IGBlueprint.Lib.N26_1Fin
