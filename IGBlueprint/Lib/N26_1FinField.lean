import IGBlueprint.Lib.N26_1FinTiltB
import InteractingSLE.Spec.Supplement.WalkUnionLawKernel

/-!
# Node 26.1: the proper field under an exponential tilt

A proper field `h` with mean `m` has Gaussian pairings (`gff_law`), hence a Green conditional law
given the trivial σ-algebra (`gff_green`). Under the density `exp (t h(ψ) + c)`, `ψ = -Δf/2π`, the
field `h - t f` has again the law of `h` (`gff_tilt`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N26_1Fin

open IGBlueprint IGBlueprint.Lib.N22_1Fin LQGMetric LQGMetric.MarkovHarm LQGMetric.MarkovZB

variable {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω} {U : Window} {h : Ω → Fld U}
  {m : ℂ → ℝ}

theorem gff_law (hG : GFF P h m) (φ : Test U) :
    P.map (fun ω => h ω φ) = gaussianReal (∫ z, m z * φ z) (greenCov (points U) φ φ).toNNReal := by
  obtain ⟨hP, hh, hX⟩ := hG
  set c : ℝ := ∫ z, m z * φ z
  have hL : HasGaussianLaw (fun ω => h ω φ - c) P := hX.gaussian.hasGaussianLaw_eval φ
  have hvar : Var[fun ω => h ω φ - c; P] = greenCov (points U) φ φ := by
    rw [← covariance_self hL.aemeasurable]; exact hX.covariance_eq φ φ
  have hmap := hL.map_eq_gaussianReal
  rw [hX.centered φ, hvar] at hmap
  have e : (fun ω => h ω φ) = (fun x => x + c) ∘ fun ω => h ω φ - c := by
    funext ω; simp
  rw [e, ← Measure.map_map (measurable_add_const c) (hX.measurable φ), hmap,
    gaussianReal_map_add_const, zero_add]

theorem gff_exp (hG : GFF P h m) (φ : Test U) (a : ℝ) :
    Integrable (fun ω => Real.exp (a * h ω φ)) P := by
  have hm : Measurable fun ω => h ω φ := (measurable_distOn_apply φ).comp hG.2.1
  have h1 : Integrable (fun x : ℝ => Real.exp (a * x)) (P.map fun ω => h ω φ) := by
    rw [gff_law hG φ]; exact integrable_exp_mul_gaussianReal a
  exact (integrable_map_measure (by fun_prop) hm.aemeasurable).1 h1

theorem gff_integrable (hG : GFF P h m) (φ : Test U) : Integrable (fun ω => h ω φ) P := by
  have hP := hG.1
  have hm : Measurable fun ω => h ω φ := (measurable_distOn_apply φ).comp hG.2.1
  refine ((gff_exp hG φ 1).add (gff_exp hG φ (-1))).mono' hm.aestronglyMeasurable
    (ae_of_all _ fun ω => ?_)
  rw [Real.norm_eq_abs]
  show _ ≤ Real.exp (1 * h ω φ) + Real.exp (-1 * h ω φ)
  rcases abs_choice (h ω φ) with hy | hy <;> rw [hy]
  · linarith [Real.add_one_le_exp (1 * h ω φ), Real.exp_pos (-1 * h ω φ)]
  · linarith [Real.add_one_le_exp (-1 * h ω φ), Real.exp_pos (1 * h ω φ)]

theorem gff_char (hU : ZBAdmissible U) (hG : GFF P h m) (φ : Test U) :
    ∫ ω, cis (h ω φ) ∂P = charGaussian (∫ z, m z * φ z) (greenCov (points U) φ φ) := by
  have hm : Measurable fun ω => h ω φ := (measurable_distOn_apply φ).comp hG.2.1
  have h1 : ∫ ω, cis (h ω φ) ∂P = ∫ x, cis x ∂(P.map fun ω => h ω φ) :=
    (integral_map hm.aemeasurable continuous_cis.aestronglyMeasurable).symm
  have h2 := charFun_gaussianReal (μ := ∫ z, m z * φ z) (v := (greenCov (points U) φ φ).toNNReal) 1
  rw [charFun_apply_real] at h2
  rw [h1, gff_law hG φ]
  have h3 : ∀ x : ℝ, cis x = Complex.exp ((1 : ℝ) * x * Complex.I) := fun x => by
    rw [cis_eq_exp]; simp
  simp only [h3]
  rw [h2, Real.coe_toNNReal _ (greenCov_nonneg hU le_rfl φ)]
  unfold charGaussian
  congr 1
  push_cast
  ring

/-- Constant fields are known from nothing. -/
theorem known_const (T : Fld U) (B : Set (Fld U)) : Known P ⊥ ((fun _ : Ω => T) ⁻¹' B) := by
  by_cases hT : T ∈ B
  · refine ⟨univ, @MeasurableSet.univ _ ⊥, ae_of_all _ fun ω => ?_⟩
    simp [hT]
  · refine ⟨∅, @MeasurableSet.empty _ ⊥, ae_of_all _ fun ω => ?_⟩
    simp [hT]

theorem condExp_bot_ae [IsProbabilityMeasure P] {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] (f : Ω → E) : P[f | ⊥] =ᵐ[P] fun _ => ∫ ω, f ω ∂P :=
  Eventually.of_forall fun ω => congrFun (condExp_bot f) ω

theorem holes_full : Holes P U fun _ => points U :=
  ae_of_all _ fun _ => ⟨∅, isClosed_empty, (sdiff_empty).symm⟩

theorem gff_green (hU : ZBAdmissible U) (hm : LocallyIntegrableOn m (points U))
    (hG : GFF P h m) : GreenGiven P ⊥ h (fun _ => regular U m) (fun _ => points U) := by
  have hP := hG.1
  refine ⟨aemeasurable_const, fun B _ => known_const _ B, fun φ => ?_⟩
  refine (condExp_bot_ae _).trans (ae_of_all _ fun ω => ?_)
  show ∫ ω, cis (h ω φ) ∂P = charGaussian (regular U m φ) (greenCov (points U) φ φ)
  rw [gff_char hU hG φ, N25_2.regular_apply hm]

theorem gff_of_char (hU : ZBAdmissible U) (hm : LocallyIntegrableOn m (points U))
    [IsProbabilityMeasure P] (hh : Measurable h)
    (hc : ∀ φ : Test U, ∫ ω, cis (h ω φ) ∂P =
      charGaussian (∫ z, m z * φ z) (greenCov (points U) φ φ)) : GFF P h m := by
  obtain ⟨Ω', _, P', A, hP', hA⟩ := N25_2.exists_zb hU
  have hA0 : GFF P' A fun _ => 0 := by
    refine ⟨hP', hA.measurable, ?_⟩
    have : (fun (φ : Test U) ω => A ω φ - ∫ z, (0 : ℝ) * φ z) = fun φ ω => A ω φ := by
      funext φ ω; simp
    rw [this]; exact hA.process
  have h1 := InteractingSLE.Theorem14.WalkLaw.isZBGFFProcess_of_integral_cexp_eq_on (Q := P)
    (P := P') hh (regular U m) (X' := A) 0 (by simpa using hA.process) fun φ => ?_
  · refine ⟨inferInstance, hh, ?_⟩
    have e : (fun (φ : Test U) ω => h ω φ - ∫ z, m z * φ z) =
        fun φ ω => h ω φ - regular U m φ := by
      funext φ ω; rw [N25_2.regular_apply hm]
    rw [e]; exact h1
  · have e1 : ∀ x : ℝ, Complex.exp (Complex.I * (x : ℂ)) = cis x := fun x => by
      rw [cis_eq_exp, mul_comm]
    simp only [e1]
    have h2 := gff_char hU hA0 φ
    have h3 : ∀ x y : ℝ, cis (x - y) = cis x * cis (-y) := fun x y => by
      rw [sub_eq_add_neg, cis_eq_exp, cis_eq_exp, cis_eq_exp, ← Complex.exp_add]
      congr 1; push_cast; ring
    have h4 : ∫ ω, cis (h ω φ - regular U m φ) ∂P =
        charGaussian 0 (greenCov (points U) φ φ) := by
      simp only [h3]
      rw [integral_mul_const, hc φ, N25_2.regular_apply hm]
      unfold charGaussian
      rw [cis_eq_exp, ← Complex.exp_add]
      congr 1; push_cast; ring
    rw [h4]
    have h5 : (fun ω => cis (A ω φ - (0 : Fld U) φ)) = fun ω => cis (A ω φ) := by
      funext ω
      rw [show (0 : Fld U) φ = 0 from rfl, sub_zero]
    rw [h5, h2]
    simp

/-- the density of the tilt -/
def dens (m : ℂ → ℝ) (f : zsSub (U : Set ℂ)) (t : ℝ) (T : Fld U) : ℝ :=
  Real.exp (t * T (cmTestOn f) +
    (-(t * ∫ z, m z * cmTestOn f z) - t ^ 2 * energy (points U) f.1 / 2))

theorem isProb_dens (hU : ZBAdmissible U) (hm : LocallyIntegrableOn m (points U))
    (hG : GFF P h m) (f : zsSub (U : Set ℂ)) (t : ℝ) :
    IsProbabilityMeasure (P.withDensity fun ω => ENNReal.ofReal (dens m f t (h ω))) := by
  have hP := hG.1
  have h1 := greenGiven_exp_real bot_le hG.2.1 hU holes_full (gff_green hU hm hG) (cmTestOn f)
    (gff_exp hG _) t
  obtain ⟨ω, h2, h3⟩ := (h1.and (condExp_bot_ae (P := P)
    (fun ω => Real.exp (t * h ω (cmTestOn f))))).exists
  rw [h3, N25_2.regular_apply hm, energy_eq_cov hU] at h2
  replace h2 : ∫ ω, Real.exp (t * h ω (cmTestOn f)) ∂P = _ := h2
  have hint : Integrable (fun ω => dens m f t (h ω)) P := by
    have : (fun ω => dens m f t (h ω)) = fun ω => Real.exp (t * h ω (cmTestOn f)) *
        Real.exp (-(t * ∫ z, m z * cmTestOn f z) - t ^ 2 * energy (points U) f.1 / 2) := by
      funext ω; exact Real.exp_add _ _
    rw [this]; exact (gff_exp hG _ t).mul_const _
  refine ⟨?_⟩
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun _ => (Real.exp_pos _).le)]
  have : ∫ ω, dens m f t (h ω) ∂P = 1 := by
    unfold dens
    simp only [Real.exp_add]
    rw [integral_mul_const, h2, ← Real.exp_add, ← Real.exp_zero]
    congr 1; ring
  rw [this, ENNReal.ofReal_one]

/-- **The shift of the field under the tilt.** -/
theorem gff_tilt (hU : ZBAdmissible U) (hm : LocallyIntegrableOn m (points U))
    (hG : GFF P h m) (f : zsSub (U : Set ℂ)) (t : ℝ) :
    GFF (P.withDensity fun ω => ENNReal.ofReal (dens m f t (h ω)))
      (fun ω => h ω + (-t) • regular U f.1) m := by
  have hP := hG.1
  have hQ := isProb_dens hU hm hG f t
  have hmeas : Measurable fun ω => h ω + (-t) • regular U f.1 :=
    (N25_2.measurable_add_fld _).comp hG.2.1
  refine gff_of_char hU hm hmeas fun φ => ?_
  have h1 := greenGiven_tilt (N := fun _ => regular U m + t • regular U f.1) bot_le hG.2.1 hU
    holes_full (gff_green hU hm hG) (cmTestOn f) (gff_exp hG _) t _ hQ
    (ae_of_all _ fun ω φ => by
      show regular U m φ + t * regular U f.1 φ = _
      rw [regular_zs f.2.1.continuous, ← greenCov_lap hU le_rfl f.2, ← coe_cmTestOn])
  set Q := P.withDensity fun ω => ENNReal.ofReal (dens m f t (h ω))
  replace h1 : GreenGiven Q ⊥ h (fun _ => regular U m + t • regular U f.1) fun _ => points U := h1
  obtain ⟨ω, h2, h3⟩ := ((h1.2.2 φ).and (condExp_bot_ae (P := Q)
    (fun ω => cis (h ω φ)))).exists
  have h2' : (Q[fun ω => cis (h ω φ) | ⊥]) ω = _ := h2
  rw [h3] at h2'
  replace h2' : ∫ ω, cis (h ω φ) ∂Q = _ := h2'
  have h4 : ∀ ω, cis ((h ω + (-t) • regular U f.1) φ) =
      cis (h ω φ) * cis (-(t * regular U f.1 φ)) := fun ω => by
    show cis (h ω φ + (-t) * regular U f.1 φ) = _
    rw [cis_eq_exp, cis_eq_exp, cis_eq_exp, ← Complex.exp_add]
    congr 1; push_cast; ring
  simp only [h4]
  rw [integral_mul_const, h2']
  show charGaussian (regular U m φ + t * regular U f.1 φ) _ * _ = _
  rw [N25_2.regular_apply hm]
  unfold charGaussian
  rw [cis_eq_exp, ← Complex.exp_add]
  congr 1; push_cast; ring

end IGBlueprint.Lib.N26_1Fin
