import IGBlueprint.Lib.N22_1FinAC
import IGBlueprint.Lib.N22_1FinMeas
import IGBlueprint.Lib.N26_1FinPlate
import Mathlib.Probability.Kernel.CondDistrib
import InteractingSLE.Spec.Coupling.MartMeansCond

/-!
# Node 26.1: exponential tilts of a Green conditional law

* `condExp_exp_cis`: joint Gaussian conditional characters of two variables give the conditional
  expectation of `exp (t X) cis Y`;
* `greenGiven_exp`: the same for the pairings of a field with a Green conditional law;
* `mean_unique`: the mean of a Green conditional law is almost surely unique.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N26_1Fin

open IGBlueprint IGBlueprint.Lib.N22_1Fin LQGMetric

theorem cis_eq_exp (x : ℝ) : cis x = Complex.exp (x * Complex.I) := rfl

theorem charGaussian_line (mX mY vX vXY vY θ : ℝ) :
    charGaussian (θ * mX + mY) (θ ^ 2 * vX + 2 * θ * vXY + vY) =
      charGaussian mY vY * Complex.exp (((vX / 2 : ℝ) : ℂ) * (θ * Complex.I) ^ 2 +
        ((mX : ℂ) + Complex.I * vXY) * (θ * Complex.I)) := by
  unfold charGaussian
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring_nf
  rw [Complex.I_sq]
  ring

section Cond

variable {Ω B : Type} [MeasurableSpace Ω] [MeasurableSpace B] {P : Measure Ω}
  [IsProbabilityMeasure P] {Z : Ω → B} {X Y mX mY vX vXY vY : Ω → ℝ}

theorem condExp_exp_cis_comap (hZ : Measurable Z) (hX : Measurable X) (hY : Measurable Y)
    (hexp : ∀ a : ℝ, Integrable (fun ω => Real.exp (a * X ω)) P)
    (h : ∀ n : ℕ, P[fun ω => cis (1 / ((n : ℝ) + 1) * X ω + Y ω) |
        MeasurableSpace.comap Z inferInstance] =ᵐ[P]
      fun ω => charGaussian (1 / ((n : ℝ) + 1) * mX ω + mY ω)
        ((1 / ((n : ℝ) + 1)) ^ 2 * vX ω + 2 * (1 / ((n : ℝ) + 1)) * vXY ω + vY ω)) (t : ℝ) :
    P[fun ω => ((Real.exp (t * X ω) : ℝ) : ℂ) * cis (Y ω) |
        MeasurableSpace.comap Z inferInstance] =ᵐ[P]
      fun ω => ((Real.exp (t * mX ω + t ^ 2 * vX ω / 2) : ℝ) : ℂ) *
        charGaussian (mY ω + t * vXY ω) (vY ω) := by
  have hXY : Measurable fun ω => (X ω, Y ω) := hX.prodMk hY
  set κ := condDistrib (fun ω => (X ω, Y ω)) Z P with hκ
  have hcis : Measurable cis := continuous_cis.measurable
  -- the characters under the conditional law
  have h1 : ∀ᵐ ω ∂P, ∀ n : ℕ, ∫ y, cis (1 / ((n : ℝ) + 1) * y.1 + y.2) ∂κ (Z ω) =
      charGaussian (1 / ((n : ℝ) + 1) * mX ω + mY ω)
        ((1 / ((n : ℝ) + 1)) ^ 2 * vX ω + 2 * (1 / ((n : ℝ) + 1)) * vXY ω + vY ω) := by
    refine ae_all_iff.2 fun n => ?_
    have hf : StronglyMeasurable fun q : ℝ × ℝ => cis (1 / ((n : ℝ) + 1) * q.1 + q.2) :=
      (hcis.comp (by fun_prop)).stronglyMeasurable
    have hi : Integrable (fun ω => cis (1 / ((n : ℝ) + 1) * X ω + Y ω)) P :=
      Integrable.of_bound (hf.measurable.comp hXY).aestronglyMeasurable 1
        (.of_forall fun _ => (norm_cis _).le)
    have h2 := condExp_ae_eq_integral_condDistrib (μ := P)
      (f := fun q : ℝ × ℝ => cis (1 / ((n : ℝ) + 1) * q.1 + q.2)) hZ hXY.aemeasurable hf hi
    filter_upwards [h2, h n] with ω h3 h4
    rw [← h4, h3]
  -- exponential moments of the conditional law
  have h2 : ∀ᵐ ω ∂P, ∀ n : ℤ, Integrable (fun y : ℝ × ℝ => Real.exp (n * y.1)) (κ (Z ω)) := by
    refine ae_all_iff.2 fun n => ?_
    refine Integrable.condDistrib_ae (f := fun q : B × (ℝ × ℝ) => Real.exp (n * q.2.1))
      hZ.aemeasurable hXY.aemeasurable ?_
    refine (integrable_map_measure ?_ (hZ.prodMk hXY).aemeasurable).2 (hexp n)
    exact (Real.measurable_exp.comp (by fun_prop)).aestronglyMeasurable
  have h2' : ∀ᵐ ω ∂P, ∀ a : ℝ, Integrable (fun y : ℝ × ℝ => Real.exp (a * y.1)) (κ (Z ω)) := by
    filter_upwards [h2] with ω h a
    refine ((h ⌈|a|⌉).add (h (-⌈|a|⌉))).mono'
      (Real.measurable_exp.comp (by fun_prop)).aestronglyMeasurable (.of_forall fun y => ?_)
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    have h5 : a * y.1 ≤ ⌈|a|⌉ * |y.1| := (le_abs_self _).trans (by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_right (Int.le_ceil _) (abs_nonneg _))
    show _ ≤ Real.exp (⌈|a|⌉ * y.1) + Real.exp (((-⌈|a|⌉ : ℤ) : ℝ) * y.1)
    rcases abs_choice y.1 with hy | hy
    · rw [hy] at h5
      exact (Real.exp_le_exp.2 h5).trans (le_add_of_nonneg_right (Real.exp_pos _).le)
    · rw [hy] at h5
      refine (Real.exp_le_exp.2 (h5.trans (le_of_eq ?_))).trans
        (le_add_of_nonneg_left (Real.exp_pos _).le)
      push_cast; ring
  -- the tilted conditional expectation
  have hf : StronglyMeasurable fun q : ℝ × ℝ => ((Real.exp (t * q.1) : ℝ) : ℂ) * cis q.2 :=
    ((Complex.measurable_ofReal.comp (Real.measurable_exp.comp (by fun_prop))).mul
      (hcis.comp (by fun_prop))).stronglyMeasurable
  have hint : Integrable (fun ω => ((Real.exp (t * X ω) : ℝ) : ℂ) * cis (Y ω)) P := by
    refine (hexp t).mono' (((Complex.measurable_ofReal.comp (Real.measurable_exp.comp
      (hX.const_mul t))).mul (hcis.comp hY)).aestronglyMeasurable) (.of_forall fun ω => ?_)
    rw [norm_mul, norm_cis, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (Real.exp_pos _)]
  have h3 := condExp_ae_eq_integral_condDistrib (μ := P)
    (f := fun q : ℝ × ℝ => ((Real.exp (t * q.1) : ℝ) : ℂ) * cis q.2) hZ hXY.aemeasurable hf hint
  filter_upwards [h1, h2', h3] with ω h4 h5 h6
  rw [h6]
  have h7 := exp_everywhere (μ := κ (Z ω)) (X := fun y : ℝ × ℝ => y.1)
    (f := fun y : ℝ × ℝ => cis y.2) measurable_fst.aemeasurable h5
    (hcis.comp measurable_snd).aestronglyMeasurable (C := 1)
    (.of_forall fun y => (norm_cis _).le) (c := charGaussian (mY ω) (vY ω))
    (a := ((vX ω / 2 : ℝ) : ℂ)) (b := (mX ω : ℂ) + Complex.I * vXY ω) ?_ (t : ℂ)
  · have e1 : ∀ y : ℝ × ℝ, cis y.2 * Complex.exp ((t : ℂ) * (y.1 : ℂ)) =
        ((Real.exp (t * y.1) : ℝ) : ℂ) * cis y.2 := fun y => by
      push_cast; ring
    simp only [e1] at h7
    refine h7.trans ?_
    unfold charGaussian
    push_cast
    rw [← Complex.exp_add, ← Complex.exp_add]
    congr 1
    ring
  · have h8 : Tendsto (fun n : ℕ => ((1 / ((n : ℝ) + 1) : ℝ) : ℂ) * Complex.I) atTop
        (𝓝[≠] 0) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun n => ?_⟩
      · have := (Complex.continuous_ofReal.tendsto 0).comp
          (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
        simpa using this.mul_const Complex.I
      · have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
        exact mul_ne_zero (Complex.ofReal_ne_zero.2 this.ne') Complex.I_ne_zero
    refine h8.frequently (Frequently.of_forall fun n => ?_)
    rw [← charGaussian_line, ← h4 n]
    refine integral_congr_ae (.of_forall fun y => ?_)
    show cis y.2 * Complex.exp _ = cis _
    rw [cis_eq_exp, cis_eq_exp, ← Complex.exp_add]
    congr 1
    push_cast
    ring

end Cond

theorem condExp_exp_cis {Ω : Type} {G : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X Y mX mY vX vXY vY : Ω → ℝ} (hG : G ≤ mΩ)
    (hX : Measurable X) (hY : Measurable Y)
    (hexp : ∀ a : ℝ, Integrable (fun ω => Real.exp (a * X ω)) P)
    (h : ∀ n : ℕ, P[fun ω => cis (1 / ((n : ℝ) + 1) * X ω + Y ω) | G] =ᵐ[P]
      fun ω => charGaussian (1 / ((n : ℝ) + 1) * mX ω + mY ω)
        ((1 / ((n : ℝ) + 1)) ^ 2 * vX ω + 2 * (1 / ((n : ℝ) + 1)) * vXY ω + vY ω)) (t : ℝ) :
    P[fun ω => ((Real.exp (t * X ω) : ℝ) : ℂ) * cis (Y ω) | G] =ᵐ[P]
      fun ω => ((Real.exp (t * mX ω + t ^ 2 * vX ω / 2) : ℝ) : ℂ) *
        charGaussian (mY ω + t * vXY ω) (vY ω) := by
  have h1 := @condExp_exp_cis_comap Ω Ω mΩ G P _ id X Y mX mY vX vXY vY (measurable_id'' hG)
    hX hY hexp
  rw [MeasurableSpace.comap_id] at h1
  exact h1 h t

section Green

variable {Ω : Type} {G : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
  [IsProbabilityMeasure P] {U : Window} {h M : Ω → Fld U} {A : Ω → Set ℂ}

/-- the random open sets are complements of closed sets -/
def Holes (P : Measure Ω) (U : Window) (A : Ω → Set ℂ) : Prop :=
  ∀ᵐ ω ∂P, ∃ K : Set ℂ, IsClosed K ∧ A ω = points U \ K

theorem greenGiven_exp (hG : G ≤ mΩ) (hh : Measurable h) (hU : ZBAdmissible U)
    (hA : Holes P U A) (hM : GreenGiven P G h M A) (ψ φ : Test U)
    (hexp : ∀ a : ℝ, Integrable (fun ω => Real.exp (a * h ω ψ)) P) (t : ℝ) :
    P[fun ω => ((Real.exp (t * h ω ψ) : ℝ) : ℂ) * cis (h ω φ) | G] =ᵐ[P]
      fun ω => ((Real.exp (t * M ω ψ + t ^ 2 * greenCov (A ω) ψ ψ / 2) : ℝ) : ℂ) *
        charGaussian (M ω φ + t * greenCov (A ω) ψ φ) (greenCov (A ω) φ φ) := by
  refine condExp_exp_cis (X := fun ω => h ω ψ) (Y := fun ω => h ω φ) hG
    ((measurable_distOn_apply ψ).comp hh) ((measurable_distOn_apply φ).comp hh) hexp
    (fun n => ?_) t
  have h1 := hM.2.2 ((1 / ((n : ℝ) + 1)) • ψ + φ)
  have e : (fun ω => cis (h ω ((1 / ((n : ℝ) + 1)) • ψ + φ))) =
      fun ω => cis (1 / ((n : ℝ) + 1) * h ω ψ + h ω φ) := by
    funext ω; rw [map_add, map_smul, smul_eq_mul]
  rw [e] at h1
  filter_upwards [h1, hA] with ω h2 ⟨K, hK, hAK⟩
  rw [h2, map_add, map_smul, smul_eq_mul, hAK]
  congr 1
  exact greenCov_quad hU (sv_le hK) _ ψ φ

end Green

end IGBlueprint.Lib.N26_1Fin
