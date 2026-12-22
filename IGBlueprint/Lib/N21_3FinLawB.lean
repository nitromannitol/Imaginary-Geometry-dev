import IGBlueprint.Lib.N21_3FinPassive
import IGBlueprint.Lib.N21_3Wrap
import IGBlueprint.Lib.N20_0EntranceLaw

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal Real ENNReal

/-! # Node 21.3: the joint law of the phase and of the noise is the same for all prescriptions -/

namespace IGBlueprint.Lib.N21_3Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N21_3 IGBlueprint.Lib.N20_0

local instance : Fact (0 < fullTurn) := ⟨by unfold fullTurn; linarith [Real.pi_pos]⟩

/-- The phase whose increments are the noise. -/
def phv (p : Seed) (t : ℝ) (e : PlaneRay) : ℝ := rU t e + p.ρ / (p.ρ + 2) * rX t e

/-- The two-sided noise. -/
def Bp (p : Seed) (t : ℝ) (e : PlaneRay) : ℝ := noiseN p t e - noiseN p 0 e

theorem measurable_phv (p : Seed) (t : ℝ) : Measurable (phv p t) :=
  (measurable_rU t).add (measurable_const.mul (measurable_rX t))

theorem measurable_Bp (p : Seed) (t : ℝ) : Measurable (Bp p t) :=
  (measurable_noiseN p t).sub (measurable_noiseN p 0)

theorem continuous_Bp (p : Seed) (e : PlaneRay) : Continuous fun t => Bp p t e :=
  (continuous_noiseN p e).sub continuous_const

theorem phv_sub {p : Seed} (hp : p.good) {e : PlaneRay} (he : e.admissible) (s t : ℝ) :
    phv p t e - phv p s e = ((noiseN p t e - noiseN p s e) - p.b * (t - s)) / dco p := by
  have hd := dco_pos hp
  have hg := goodRay_of_admissible he
  have h2 : p.ρ + 2 ≠ 0 := by have := hp.2; linarith
  have hu : uco p = p.ρ / (p.ρ + 2) * dco p := by
    have := Real.sqrt_pos.2 hp.1
    unfold uco dco; field_simp
  rw [eq_div_iff hd.ne', noiseN_eq he, noiseN_eq he, centerValue_eq, centerValue_eq, hu]
  unfold phv
  rw [rU_eq hg, rU_eq hg, rX_eq hg, rX_eq hg]
  ring

/-- The Wiener measure on paths. -/
def wiener : Measure (ℝ≥0 → ℝ) :=
  Classical.epsilon fun P => IsProjectiveLimit P BrownianReal.projectiveFamily

/-- The path law of a Brownian motion is the Wiener measure. -/
theorem map_path_eq_wiener {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}
    (hB : IsPreBrownianReal B P) (hm : ∀ t, Measurable (B t)) :
    P.map (fun ω t => B t ω) = wiener := by
  have hBm : Measurable fun ω t => B t ω := Measurable.of_eval hm
  have key : IsProjectiveLimit (P.map fun ω t => B t ω) BrownianReal.projectiveFamily := by
    intro I
    rw [Measure.map_map (Finset.measurable_restrict I) hBm]
    exact (hB.hasLaw I).map_eq
  have hex : ∃ P : Measure (ℝ≥0 → ℝ), IsProjectiveLimit P BrownianReal.projectiveFamily := ⟨_, key⟩
  have hw : IsProjectiveLimit wiener BrownianReal.projectiveFamily := Classical.epsilon_spec hex
  exact key.unique hw

section Law

variable {p : Seed} (hp : p.good) {J : Measure (PlanePair p)} (hJ : PlanePrescription p J)
include hp hJ

/-- **From every cut the noise path is a Wiener path independent of the record.** -/
theorem map_noise_restrict (S : ℝ) {A : Set (PlanePair p)}
    (hA : MeasurableSet[recFilt J p.ρ S] A) :
    (J.restrict A).map (fun x (t : ℝ≥0) => noiseN p (S + t) x.1 - noiseN p S x.1) =
      J A • wiener := by
  have : IsProbabilityMeasure J := hJ.1
  have hAm : MeasurableSet A := (recFilt J p.ρ).le S A hA
  have hWm : ∀ t : ℝ≥0, Measurable fun x : PlanePair p => noiseN p (S + t) x.1 - noiseN p S x.1 :=
    fun t => ((measurable_noiseN p _).sub (measurable_noiseN p _)).comp measurable_fst
  by_cases h0 : J A = 0
  · rw [h0, zero_smul, Measure.restrict_eq_zero.2 h0, Measure.map_zero]
  have hne : J A ≠ ⊤ := measure_ne_top _ _
  set Q : Measure (PlanePair p) := (J A)⁻¹ • J.restrict A with hQ
  have hQp : IsProbabilityMeasure Q := ⟨by
    rw [hQ, Measure.smul_apply, Measure.restrict_apply_univ, smul_eq_mul,
      ENNReal.inv_mul_cancel h0 hne]⟩
  have hb := noise_brownian hp hJ S
  have hQb : InteractingSLE.IsFilteredBrownianReal (recFrom J p.ρ S)
      (fun (t : ℝ≥0) x => noiseN p (S + t) x.1 - noiseN p S x.1) Q := by
    refine Semimart.isFilteredBrownianReal_of_char hb.2.1
      (Eventually.of_forall fun ω => by simp) (Eventually.of_forall fun ω => ?_)
      fun ξ s t hst A' hA' => ?_
    · exact ((continuous_noiseN p ω.1).comp (continuous_const.add NNReal.continuous_coe)).sub
        continuous_const
    · have hA'm : MeasurableSet A' := (recFrom J p.ρ S).le s A' hA'
      have hAA : MeasurableSet[recFilt J p.ρ (S + s)] (A' ∩ A) :=
        MeasurableSet.inter hA' ((recFilt J p.ρ).mono (le_add_of_nonneg_right s.2) _ hA)
      have h := noise_char hp hJ (s := S + s) (t := S + t)
        (add_le_add_right (NNReal.coe_le_coe.2 hst) S) ξ hAA
      rw [hQ, Measure.restrict_smul, integral_smul_measure, Measure.restrict_restrict hA'm,
        measureReal_def, Measure.smul_apply, Measure.restrict_apply hA'm, smul_eq_mul,
        ENNReal.toReal_mul]
      have e1 : ∫ ω in A' ∩ A, Complex.exp (ξ * ((((noiseN p (S + t) ω.1 - noiseN p S ω.1 : ℝ)) : ℂ) -
          ((noiseN p (S + s) ω.1 - noiseN p S ω.1 : ℝ) : ℂ)) * Complex.I) ∂J =
          J.real (A' ∩ A) * ((Real.exp (-(ξ ^ 2 * ((S + t) - (S + s))) / 2) : ℝ) : ℂ) := by
        rw [← h]
        refine integral_congr_ae (Eventually.of_forall fun x => ?_)
        simp only
        congr 1; push_cast; ring
      rw [e1, Complex.real_smul]
      push_cast
      rw [measureReal_def, mul_assoc]
      congr 3
      ring
  have h1 := map_path_eq_wiener hQb.1.toIsPreBrownianReal hWm
  rw [hQ, Measure.map_smul _ (Measurable.of_eval hWm).aemeasurable] at h1
  rw [← h1, smul_smul, ENNReal.mul_inv_cancel h0 hne, one_smul]

theorem map_noise_prod (S : ℝ) {E : Type*} [MeasurableSpace E] {Y : PlanePair p → E}
    (hY : Measurable[recFilt J p.ρ S] Y) :
    J.map (fun x => (Y x, fun t : ℝ≥0 => noiseN p (S + t) x.1 - noiseN p S x.1)) =
      (J.map Y).prod wiener := by
  have : IsProbabilityMeasure J := hJ.1
  have hY' : Measurable Y := hY.mono ((recFilt J p.ρ).le S) le_rfl
  have hWm : Measurable fun (x : PlanePair p) (t : ℝ≥0) => noiseN p (S + t) x.1 - noiseN p S x.1 :=
    Measurable.of_eval fun t =>
      ((measurable_noiseN p _).sub (measurable_noiseN p _)).comp measurable_fst
  have hw : IsProbabilityMeasure wiener := by
    have h := map_noise_restrict hp hJ S (A := univ) MeasurableSet.univ
    rw [Measure.restrict_univ, measure_univ, one_smul] at h
    rw [← h]; exact (Measure.isProbabilityMeasure_map_iff hWm.aemeasurable).2 inferInstance
  have : IsProbabilityMeasure (J.map Y) :=
    (Measure.isProbabilityMeasure_map_iff hY'.aemeasurable).2 inferInstance
  refine (Measure.prod_eq fun s t hs ht => ?_).symm
  rw [Measure.map_apply (hY'.prodMk hWm) (hs.prod ht), Measure.map_apply hY' hs]
  have h := congrArg (fun μ => μ t) (map_noise_restrict hp hJ S (A := Y ⁻¹' s) (hY hs))
  simp only [Measure.smul_apply, smul_eq_mul] at h
  rw [Measure.map_apply hWm ht, Measure.restrict_apply (hWm ht)] at h
  rw [← h, inter_comm]
  rfl

omit hp in
theorem measurable_phase (S : ℝ) :
    Measurable[recFilt J p.ρ S] fun x : PlanePair p => cis (phv p S x.1) := by
  have h1 := measurable_read hJ (le_refl S)
  have e : (fun x : PlanePair p => cis (phv p S x.1)) =
      fun x => cis (rU S x.1) * cis (p.ρ / (p.ρ + 2) * rX S x.1) := by
    funext x; unfold phv cis; rw [← Complex.exp_add]; congr 1; push_cast; ring
  rw [e]
  have h2 : Measurable[recFilt J p.ρ S] fun x : PlanePair p => cis (rU S x.1) :=
    measurable_fst.comp h1
  have h3 : Measurable[recFilt J p.ρ S] fun x : PlanePair p => rX S x.1 := measurable_snd.comp h1
  exact h2.mul (continuous_cis.measurable.comp (measurable_const.mul h3))

/-- **The phase is uniform at every cut.** -/
theorem map_phase (S : ℝ) :
    J.map (fun x : PlanePair p => ((phv p S x.1 : ℝ) : AddCircle fullTurn)) = circleAngleLaw := by
  have : IsProbabilityMeasure J := hJ.1
  have := circleAngleLaw_probability
  have hd := dco_pos hp
  have hm : Measurable fun x : PlanePair p => ((phv p S x.1 : ℝ) : AddCircle fullTurn) :=
    (AddCircle.measurable_mk' (a := fullTurn)).comp ((measurable_phv p S).comp measurable_fst)
  have : IsProbabilityMeasure (J.map fun x : PlanePair p =>
      ((phv p S x.1 : ℝ) : AddCircle fullTurn)) :=
    (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).2 inferInstance
  have hF : ∀ (n : ℤ) (y : ℝ), fourier n (y : AddCircle fullTurn) = cis (n * y) := fun n y => by
    rw [fourier_coe_apply]
    unfold cis
    congr 1
    have : ((fullTurn : ℝ) : ℂ) ≠ 0 := by
      have h : fullTurn ≠ 0 := by unfold fullTurn; positivity
      exact_mod_cast h
    unfold fullTurn at this ⊢
    push_cast at this ⊢
    field_simp
  have hcirc : ∀ n : ℤ, n ≠ 0 → ∫ z, fourier n z ∂circleAngleLaw = 0 := fun n hn => by
    have h1 : ∫ z, fourier n (z + ((fullTurn / 2 / n : ℝ) : AddCircle fullTurn)) ∂circleAngleLaw =
        ∫ z, fourier n z ∂circleAngleLaw := by
      conv_rhs => rw [← circleAngleLaw_shift ((fullTurn / 2 / n : ℝ) : AddCircle fullTurn)]
      have hms : Measurable fun q : AddCircle fullTurn =>
          q + ((fullTurn / 2 / n : ℝ) : AddCircle fullTurn) := measurable_id.add_const _
      exact (integral_map hms.aemeasurable (fourier n).continuous.aestronglyMeasurable).symm
    have h2 : ∀ z : AddCircle fullTurn,
        fourier n (z + ((fullTurn / 2 / n : ℝ) : AddCircle fullTurn)) = -fourier n z := fun z =>
      fourier_add_half_inv_index hn (Fact.out : 0 < fullTurn) z
    simp only [h2, integral_neg] at h1
    exact self_eq_neg.1 h1.symm
  refine measure_eq_of_fourier fun n => ?_
  by_cases hn : n = 0
  · subst hn; simp
  rw [hcirc n hn, integral_map hm.aemeasurable (fourier n).continuous.aestronglyMeasurable]
  simp only [hF]
  -- the coefficient is damped by the noise of an arbitrarily long past
  have hbound : ∀ m : ℕ, ‖∫ x : PlanePair p, cis (n * phv p S x.1) ∂J‖ ≤
      Real.exp (-((n / dco p) ^ 2 * m) / 2) := fun m => by
    have hsm : S - m ≤ S := by linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
    let Y : PlanePair p → ℂ := fun x => cis (n * phv p (S - m) x.1)
    let Z : PlanePair p → ℝ≥0 → ℝ := fun x t => noiseN p (S - m + t) x.1 - noiseN p (S - m) x.1
    have hY : Measurable[recFilt J p.ρ (S - m)] Y := by
      have h1 := measurable_phase hJ (S - m)
      have e : Y = fun x => cis (phv p (S - m) x.1) ^ n := by
        funext x; simp only [Y, cis]; rw [← Complex.exp_int_mul]; congr 1; push_cast; ring
      rw [e]
      exact h1.pow_const n
    have hY' : Measurable Y := hY.mono ((recFilt J p.ρ).le _) le_rfl
    have hprod := map_noise_prod hp hJ (S - m) hY
    have hZ : Measurable Z := Measurable.of_eval fun t =>
      ((measurable_noiseN p _).sub (measurable_noiseN p _)).comp measurable_fst
    have hwm : wiener = J.map Z := by
      have h := map_noise_restrict hp hJ (S - m) (A := univ) MeasurableSet.univ
      rw [Measure.restrict_univ, measure_univ, one_smul] at h
      exact h.symm
    let l : ℝ := n / dco p
    let G : (ℝ≥0 → ℝ) → ℂ := fun w => cis (l * (w m - p.b * m))
    have hG : Measurable G := continuous_cis.measurable.comp
      (measurable_const.mul ((measurable_pi_apply _).sub measurable_const))
    have e1 : ∫ x : PlanePair p, cis (n * phv p S x.1) ∂J = ∫ x, Y x * G (Z x) ∂J := by
      refine integral_congr_ae ?_
      filter_upwards [hJ.2.2.1] with x hx
      have h := phv_sub hp hx (S - m) S
      have h2 : S - (m : ℝ) + ((m : ℝ≥0) : ℝ) = S := by push_cast; ring
      simp only [Y, G, Z, l, h2]
      unfold cis
      rw [← Complex.exp_add]
      congr 1
      have h3 : phv p S x.1 = phv p (S - m) x.1 +
          ((noiseN p S x.1 - noiseN p (S - m) x.1) - p.b * (S - (S - m))) / dco p := by
        linarith
      rw [h3]
      have hd' : (dco p : ℂ) ≠ 0 := by exact_mod_cast hd.ne'
      push_cast
      field_simp
      ring
    have hwp : IsProbabilityMeasure wiener := by
      rw [hwm]; exact (Measure.isProbabilityMeasure_map_iff hZ.aemeasurable).2 inferInstance
    have e2 : ∫ x, Y x * G (Z x) ∂J = (∫ x, Y x ∂J) * ∫ x, G (Z x) ∂J := by
      have h1 := integral_map (μ := J) (hY'.prodMk hZ).aemeasurable
        (f := fun z : ℂ × (ℝ≥0 → ℝ) => z.1 * G z.2)
        (measurable_fst.mul (hG.comp measurable_snd)).aestronglyMeasurable
      rw [show (fun x => (Y x, Z x)) = fun x => (Y x, fun t : ℝ≥0 => noiseN p (S - m + t) x.1 -
        noiseN p (S - m) x.1) from rfl, hprod, integral_prod_mul (f := fun y : ℂ => y),
        integral_map (f := fun y : ℂ => y) hY'.aemeasurable measurable_id.aestronglyMeasurable, hwm,
        integral_map hZ.aemeasurable hG.aestronglyMeasurable] at h1
      exact h1.symm
    have e3 : ∫ x, G (Z x) ∂J = cis (-(l * (p.b * m))) * ((Real.exp (-(l ^ 2 * m) / 2) : ℝ) : ℂ) := by
      have h := noise_char hp hJ (s := S - m) (t := S - m + m) (by simp) l
        (A := univ) MeasurableSet.univ
      rw [Measure.restrict_univ, probReal_univ, add_sub_cancel_left] at h
      push_cast at h
      rw [one_mul] at h
      push_cast
      rw [← h, ← integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      simp only [G, Z]
      unfold cis
      rw [← Complex.exp_add]
      congr 1
      push_cast
      ring
    rw [e1, e2, e3, norm_mul, norm_mul, norm_cis, one_mul]
    have h4 : ‖∫ x, Y x ∂J‖ ≤ 1 := by
      refine (norm_integral_le_of_norm_le_const (C := 1) (Eventually.of_forall fun x => ?_)).trans ?_
      · simp only [Y]; rw [norm_cis]
      · simp
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact mul_le_of_le_one_left (Real.exp_pos _).le h4
  have hl : 0 < (n / dco p) ^ 2 / 2 := by
    have : (n : ℝ) ≠ 0 := by exact_mod_cast hn
    positivity
  have hlim : Tendsto (fun m : ℕ => Real.exp (-((n / dco p) ^ 2 * m) / 2)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun m : ℕ => -((n / dco p) ^ 2 / 2 * (m : ℝ))) atTop atBot :=
      tendsto_neg_atTop_atBot.comp (tendsto_natCast_atTop_atTop.const_mul_atTop hl)
    refine (Real.tendsto_exp_atBot.comp h1).congr fun m => ?_
    simp only [Function.comp_apply]; congr 1; ring
  exact norm_le_zero_iff.1 (ge_of_tendsto' hlim hbound)

end Law

end IGBlueprint.Lib.N21_3Fin
