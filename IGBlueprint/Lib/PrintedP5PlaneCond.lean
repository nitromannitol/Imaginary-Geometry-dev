import IGBlueprint.Lib.N21_2PlaneCovVec
import IGBlueprint.Lib.N21_2FinOut
import IGBlueprint.Lib.N22_1FinExistsExit
import IGBlueprint.Lib.N26_1FinTilt
import IGBlueprint.Lib.N46_2FinCam
import IGBlueprint.Lib.N46_2FinTes

/-!
# IG IV 1.7 in the plane: the conditional law under the tilted coupling

The plane field, tilted by a compactly supported function, keeps a Gaussian conditional law given
the stopped path: its mean gains the covariance of the exterior domain with the function.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology TopologicalSpace
open scoped NNReal ENNReal Real Classical RealInnerProductSpace
open LQGMetric LQGMetric.MarkovZB

namespace IGBlueprint.PrintedP5

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N20_0 IGBlueprint.Lib.N46_2Fin

/-- The information carried by the record of the first path up to the time `τ`. -/
abbrev planePast (p : Seed) (τ : PlaneRay → ℝ) : MeasurableSpace (PlanePair p) :=
  readSigma (entrance p) fun x => x.1.record p.ρ (τ x.1)

theorem plane_cond {p : Seed} (hp : p.good) (θ φ : PlaneTest) (hφ : resonant p.r φ)
    {τ : PlaneRay → ℝ} (H0 : PlanePair p → PlaneRecord) (hH0 : Measurable H0)
    (hH : H0 =ᵐ[entrance p] fun x => x.1.record p.ρ (τ x.1))
    (M : PlanePair p → PlaneField) (gH : PlaneRecord → PlaneField) (hg : Measurable gH)
    (hM : ∀ᵐ x ∂entrance p, M x = gH (H0 x))
    (hMG : ModGreenGiven (entrance p)
      (readSigma (entrance p) fun x => x.1.record p.ρ (τ x.1))
      Prod.snd M (fun x => x.1.outside (τ x.1)))
    (S : Set (PlanePair p)) (hS : MeasurableSet S) (S' : Set PlaneRecord) (hS' : MeasurableSet S')
    (hSS : S =ᵐ[entrance p] (H0 ⁻¹' S' : Set (PlanePair p))) :
    ∫ x in S, x.2.character φ ∂((entrance p).withDensity fun x =>
        ENNReal.ofReal (Real.exp (crd θ x.2 - enr θ / 2)))
      = ∫ x in S, charGaussian (gH (H0 x) φ
            + greenCov (IGBlueprint.Lib.N21_2Fin.outR (H0 x)) (dirTest θ) φ)
          (greenCov (IGBlueprint.Lib.N21_2Fin.outR (H0 x)) φ φ)
          ∂((entrance p).withDensity fun x =>
            ENNReal.ofReal (Real.exp (crd θ x.2 - enr θ / 2))) := by
  set J := entrance p with hJ
  have hE := IGBlueprint.Lib.N22_1Fin.isEntrance hp
  have : IsProbabilityMeasure J := hE.2.1.1
  have hr : 0 < p.r := IGBlueprint.Lib.N21_2.seed_r_pos hp
  have hGle : planePast p τ ≤ (Prod.instMeasurableSpace : MeasurableSpace (PlanePair p)) :=
    IGBlueprint.Lib.N21_3.readSigma_le J _
  have hH0G : Measurable[planePast p τ] H0 := by
    intro B hB
    exact MeasurableSpace.measurableSet_generateFrom
      ⟨hH0 hB, (fun x : PlanePair p => x.1.record p.ρ (τ x.1)) ⁻¹' B, ⟨B, hB, rfl⟩,
        hH.mono fun x hx => by
          show H0 x ∈ B ↔ x.1.record p.ρ (τ x.1) ∈ B
          rw [hx]⟩
  have hgen : ∀ᵐ x ∂J, x.1.generated := hE.2.2.1.mono fun x h T => (h.2 T).1
  have hout : ∀ᵐ x ∂J, IGBlueprint.Lib.N21_2Fin.outR (H0 x) = x.1.outside (τ x.1) := by
    filter_upwards [hH, hgen] with x h1 h2
    rw [h1]
    exact IGBlueprint.Lib.N21_2Fin.outR_record h2 _ _
  obtain ⟨X, hXd⟩ : ∃ X : PlanePair p → ℝ, X = fun x => x.2.rep (dirTest θ) := ⟨_, rfl⟩
  have hsm : Measurable fun x : PlanePair p => x.2.rep :=
    (IGBlueprint.Lib.N21_2Fin.measurable_rep hr).comp measurable_snd
  have hXm : Measurable X := by
    rw [hXd]
    exact (measurable_distOn_apply _).comp hsm
  have hYm : ∀ ψ : PlaneTest, Measurable fun x : PlanePair p => x.2.rep ψ := fun ψ =>
    (measurable_distOn_apply ψ).comp hsm
  have hsnd : J.map Prod.snd = wpField p.r := IGBlueprint.Lib.N22_1Fin.entrance_snd hp
  have hexp : ∀ a : ℝ, Integrable (fun x => Real.exp (a * X x)) J := by
    intro a
    have h1 : Integrable (fun g : WPField p.r => Real.exp (a * crd θ g - a ^ 2 * enr θ / 2))
        (wpField p.r) := by
      have hPr : IsProbabilityMeasure (wpField p.r) :=
        hsnd ▸ (Measure.isProbabilityMeasure_map_iff measurable_snd.aemeasurable).2 inferInstance
      refine ⟨(Real.measurable_exp.comp (((measurable_crd hr θ).const_mul a).sub_const
        _)).aestronglyMeasurable, ?_⟩
      rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun g => (Real.exp_pos _).le),
        ← setLIntegral_univ, ← add_law hr θ a MeasurableSet.univ]
      exact measure_lt_top _ _
    have h2 : Integrable (fun g : WPField p.r => Real.exp (a * crd θ g)) (wpField p.r) := by
      refine (h1.mul_const (Real.exp (a ^ 2 * enr θ / 2))).congr (ae_of_all _ fun g => ?_)
      show Real.exp _ * Real.exp _ = _
      rw [← Real.exp_add, sub_add_cancel]
    rw [← hsnd] at h2
    rw [hXd]
    exact h2.comp_measurable measurable_snd
  -- the Green covariances of the exterior domain read from the record
  set V : PlaneTest → PlaneTest → PlanePair p → ℝ := fun f g x =>
    greenCov (IGBlueprint.Lib.N21_2Fin.outR (H0 x)) f g with hV
  have hVG : ∀ f g : PlaneTest, Measurable[planePast p τ] (V f g) := fun f g =>
    (IGBlueprint.Lib.N21_2Fin.measurable_greenCov_outR f g).comp hH0G
  have hmG : ∀ ψ : PlaneTest, Measurable[planePast p τ] fun x => gH (H0 x) ψ := fun ψ =>
    (measurable_distOn_apply ψ).comp (hg.comp hH0G)
  have hm0 : mass (dirTest θ) = 0 := mass_dir θ
  -- the conditional characteristic functions along the tilt direction
  have hn : ∀ ψ : PlaneTest, resonant p.r ψ → ∀ n : ℕ,
      J[fun x => cis (1 / ((n : ℝ) + 1) * X x + x.2.rep ψ) | planePast p τ] =ᵐ[J]
        fun x => charGaussian (1 / ((n : ℝ) + 1) * gH (H0 x) (dirTest θ) + gH (H0 x) ψ)
          ((1 / ((n : ℝ) + 1)) ^ 2 * V (dirTest θ) (dirTest θ) x
            + 2 * (1 / ((n : ℝ) + 1)) * V (dirTest θ) ψ x + V ψ ψ x) := by
    intro ψ hψ n
    set c : ℝ := 1 / ((n : ℝ) + 1) with hc
    obtain ⟨χ, hχ⟩ : ∃ χ : PlaneTest, χ = c • dirTest θ + ψ := ⟨_, rfl⟩
    have happ : ∀ z, χ z = c * dirTest θ z + ψ z := fun z => by
      rw [hχ]
      rfl
    have hmass : mass χ = mass ψ := by
      have h1 : Integrable (dirTest θ : ℂ → ℝ) :=
        (dirTest θ).continuous.integrable_of_hasCompactSupport (dirTest θ).hasCompactSupport
      have h2 : Integrable (ψ : ℂ → ℝ) :=
        ψ.continuous.integrable_of_hasCompactSupport ψ.hasCompactSupport
      have h3 : mass χ = c * mass (dirTest θ) + mass ψ := by
        unfold mass
        simp only [happ]
        rw [integral_add (h1.const_mul c) h2, integral_const_mul]
      rw [h3, hm0, mul_zero, zero_add]
    have hres : resonant p.r χ := by
      unfold resonant at hψ ⊢
      rwa [hmass]
    have h1 : (fun x : PlanePair p => cis (c * X x + x.2.rep ψ))
        = fun x : PlanePair p => x.2.character χ := by
      funext x
      show _ = cis (x.2.rep χ)
      rw [hχ, map_add, map_smul, smul_eq_mul, hXd]
    rw [h1]
    refine (hMG.2.2 χ hres).trans ?_
    filter_upwards [hM, hout, hgen] with x h2 h3 h4
    have h5 : M x χ = c * gH (H0 x) (dirTest θ) + gH (H0 x) ψ := by
      rw [h2, hχ, map_add, map_smul, smul_eq_mul]
    have h6 : greenCov (x.1.outside (τ x.1)) χ χ
        = c ^ 2 * V (dirTest θ) (dirTest θ) x + 2 * c * V (dirTest θ) ψ x + V ψ ψ x := by
      simp only [hV, h3]
      rw [IGBlueprint.Lib.N21_2.plane_greenCov_inner h4,
        IGBlueprint.Lib.N21_2.plane_greenCov_inner h4,
        IGBlueprint.Lib.N21_2.plane_greenCov_inner h4,
        IGBlueprint.Lib.N21_2.plane_greenCov_inner h4,
        IGBlueprint.Lib.N21_2.plane_covVec_linear h4 (τ x.1) (dirTest θ) ψ χ c happ]
      simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right]
      rw [real_inner_comm (QuantumZipper.Thm11Asm.covVec (x.1.outside (τ x.1)) (dirTest θ))
        (QuantumZipper.Thm11Asm.covVec (x.1.outside (τ x.1)) ψ)]
      ring
    rw [h5, h6]
  -- the tilted conditional expectations
  have h0res : resonant p.r (0 : PlaneTest) := by
    refine ⟨0, ?_⟩
    have : mass (0 : PlaneTest) = 0 := by
      unfold mass
      simp
    rw [this]
    simp
  have e1 := IGBlueprint.Lib.N26_1Fin.condExp_exp_cis hGle hXm (hYm φ) hexp (hn φ hφ) 1
  have e0 := IGBlueprint.Lib.N26_1Fin.condExp_exp_cis hGle hXm (hYm 0) hexp (hn 0 h0res) 1
  have he0 : J[fun x => ((Real.exp (X x) : ℝ) : ℂ) | planePast p τ] =ᵐ[J]
      fun x => ((Real.exp (gH (H0 x) (dirTest θ) + V (dirTest θ) (dirTest θ) x / 2) : ℝ) : ℂ) := by
    have h1 : (fun x => ((Real.exp (X x) : ℝ) : ℂ))
        = fun x => ((Real.exp (1 * X x) : ℝ) : ℂ) * cis (x.2.rep (0 : PlaneTest)) := by
      funext x
      rw [map_zero, one_mul]
      simp [cis]
    rw [h1]
    refine e0.trans ?_
    filter_upwards [hout, hgen] with x h3 h4
    have hz : QuantumZipper.Thm11Asm.covVec (x.1.outside (τ x.1)) (0 : PlaneTest) = 0 := by
      have h := IGBlueprint.Lib.N21_2.plane_covVec_linear h4 (τ x.1) (0 : PlaneTest) 0 0 1
        (fun z => by simp)
      rw [one_smul] at h
      exact left_eq_add.1 h
    have hV0 : ∀ f : PlaneTest, V f 0 x = 0 := fun f => by
      simp only [hV, h3]
      rw [IGBlueprint.Lib.N21_2.plane_greenCov_inner h4, hz, inner_zero_right]
    rw [hV0, hV0, map_zero]
    simp [charGaussian, one_mul, mul_zero, add_zero, sub_zero]
  obtain ⟨gm, hgm⟩ : ∃ gm : PlanePair p → ℂ, gm = fun x =>
      charGaussian (gH (H0 x) φ + V (dirTest θ) φ x) (V φ φ x) := ⟨_, rfl⟩
  have hgmG : StronglyMeasurable[planePast p τ] gm := by
    have h1 : Measurable[planePast p τ] fun x => gH (H0 x) φ + V (dirTest θ) φ x := (hmG φ).add (hVG _ _)
    have h2 : Measurable[planePast p τ] gm := by
      rw [hgm]
      unfold charGaussian
      exact Complex.measurable_exp.comp (((Complex.measurable_ofReal.comp h1).const_mul _).sub
        ((Complex.measurable_ofReal.comp (hVG φ φ)).div_const _))
    exact h2.stronglyMeasurable
  have hgmm : AEStronglyMeasurable gm J := (hgmG.mono hGle).aestronglyMeasurable
  have hgmb : ∀ᵐ x ∂J, ‖gm x‖ ≤ 1 := by
    filter_upwards [hout, hgen] with x h3 h4
    have h0 : 0 ≤ V φ φ x := by
      simp only [hV, h3]
      rw [IGBlueprint.Lib.N21_2.plane_greenCov_inner h4]
      exact real_inner_self_nonneg
    rw [hgm]
    dsimp only
    unfold charGaussian
    rw [Complex.norm_exp]
    refine Real.exp_le_one_iff.2 ?_
    have : ∀ a s : ℝ, (Complex.I * (a : ℂ) - (s : ℂ) / 2).re = -(s / 2) := fun a s => by
      simp [Complex.mul_re]
    rw [this]
    linarith
  have hcisb : ∀ᵐ x ∂J, ‖cis (x.2.rep φ)‖ ≤ 1 := ae_of_all _ fun x => by
    unfold cis
    exact (Complex.norm_exp_ofReal_mul_I _).le
  have hcism : AEStronglyMeasurable (fun x : PlanePair p => cis (x.2.rep φ)) J := by
    have h1 : Measurable fun a : ℝ => cis a := by
      unfold cis
      fun_prop
    exact (h1.comp (hYm φ)).aestronglyMeasurable
  have hgi : Integrable (fun x => ((Real.exp (X x) : ℝ) : ℂ)) J := by
    have h1 := (hexp 1).ofReal (𝕜 := ℂ)
    simp only [one_mul] at h1
    exact h1
  have hi1 : Integrable (fun x => ((Real.exp (X x) : ℝ) : ℂ) * cis (x.2.rep φ)) J :=
    hgi.mul_bdd hcism hcisb
  have hi2 : Integrable (fun x => gm x * ((Real.exp (X x) : ℝ) : ℂ)) J := hgi.bdd_mul hgmm hgmb
  -- the set, up to a null set, is read from the past
  set T : Set (PlanePair p) := H0 ⁻¹' S' with hT
  have hTG : MeasurableSet[planePast p τ] T := hH0G hS'
  have hTm : MeasurableSet T := hGle _ hTG
  set σ : PlanePair p → ℝ≥0∞ := fun x => ENNReal.ofReal (Real.exp (crd θ x.2 - enr θ / 2)) with hσ
  have hσm : Measurable σ :=
    ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp
      (((measurable_crd hr θ).comp measurable_snd).sub_const _))
  have hSQ : S =ᵐ[J.withDensity σ] T := (withDensity_absolutelyContinuous J σ).ae_eq hSS
  have hQ : ∀ c : PlanePair p → ℂ, ∫ x in T, c x ∂J.withDensity σ
      = ((Real.exp (-(enr θ / 2)) : ℝ) : ℂ) * ∫ x in T, ((Real.exp (X x) : ℝ) : ℂ) * c x ∂J := by
    intro c
    rw [setIntegral_withDensity_eq_setIntegral_toReal_smul hσm
      (ae_of_all _ fun x => ENNReal.ofReal_lt_top) c hTm, ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    have h1 : crd θ x.2 = X x := by
      rw [hXd]
      rfl
    show (σ x).toReal • c x = _
    simp only [hσ]
    rw [ENNReal.toReal_ofReal (Real.exp_pos _).le, Complex.real_smul, h1, sub_eq_add_neg,
      Real.exp_add]
    push_cast
    ring
  have key : ∫ x in T, ((Real.exp (X x) : ℝ) : ℂ) * cis (x.2.rep φ) ∂J
      = ∫ x in T, ((Real.exp (X x) : ℝ) : ℂ) * gm x ∂J := by
    have h1 : J[fun x => ((Real.exp (X x) : ℝ) : ℂ) * cis (x.2.rep φ) | planePast p τ]
        =ᵐ[J] J[fun x => gm x * ((Real.exp (X x) : ℝ) : ℂ) | planePast p τ] := by
      have h2 := condExp_bilin_of_stronglyMeasurable_left (μ := J) (m := planePast p τ)
        (ContinuousLinearMap.mul ℝ ℂ) (f := gm) (g := fun x => ((Real.exp (X x) : ℝ) : ℂ))
        hgmG hi2 hgi
      have h3 : J[fun x => ((Real.exp (X x) : ℝ) : ℂ) * cis (x.2.rep φ) | planePast p τ] =ᵐ[J]
          fun x => gm x * J[fun x => ((Real.exp (X x) : ℝ) : ℂ) | planePast p τ] x := by
        have h4 : (fun x => ((Real.exp (X x) : ℝ) : ℂ) * cis (x.2.rep φ))
            = fun x => ((Real.exp (1 * X x) : ℝ) : ℂ) * cis (x.2.rep φ) := by
          simp only [one_mul]
        rw [h4]
        filter_upwards [e1, he0] with x hx hx0
        rw [hx, hx0, hgm]
        simp only [one_mul, one_pow]
        exact mul_comm _ _
      exact h3.trans h2.symm
    rw [← setIntegral_condExp hGle hi1 hTG, setIntegral_congr_ae hTm (h1.mono fun x hx _ => hx),
      setIntegral_condExp hGle hi2 hTG]
    simp only [mul_comm]
  rw [setIntegral_congr_set hSQ, setIntegral_congr_set hSQ]
  have hfin : ∫ x in T, cis (x.2.rep φ) ∂J.withDensity σ = ∫ x in T, gm x ∂J.withDensity σ := by
    rw [hQ, hQ, key]
  rw [hgm] at hfin
  exact hfin

end IGBlueprint.PrintedP5
