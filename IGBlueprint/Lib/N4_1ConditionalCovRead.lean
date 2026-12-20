import IGBlueprint.Lib.N4_1ConditionalLaunch

/-! The record covariance is read by the actual tested Poisson bracket.
The record determines the original capacity and the tested coefficients
before that capacity. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology LQGMetric
open scoped NNReal ENNReal
namespace IGBlueprint.Lib.N4_1
open N2_2Ito N2_2Integrand

variable {Ω : Type} [mΩ : MeasurableSpace Ω] {q : ℝ} {P : Measure Ω}
  {F : Filtration ℝ≥0 mΩ} {X : Ω → Stage} {B : ℝ≥0 → Ω → ℝ} {h : Ω → HField}
  {N : Nest} {A : Launch}

/-- The genuine tested bracket at any finite stop, including death. -/
theorem vcov_eq_actual_bracket (hC : SignedCoupling q A.word P F X B h)
    {τ : Ω → ℝ≥0∞} (hτ : ∀ᵐ ω ∂P, τ ω ≠ ⊤) (φ ψ : HTest) :
    ∀ᵐ ω ∂P, N2_2Integrand.vcov P X τ φ ψ ω = greenCov (points hWin) φ ψ -
      ∫ u in (0:ℝ)..(τ ω).toReal,
        against (chordPoisson (X ω).toDrive u.toNNReal) φ *
        against (chordPoisson (X ω).toDrive u.toNNReal) ψ := by
  filter_upwards [hτ,measure_eq_zero_iff_ae_notMem.1 (goodSet_spec hC).2.1] with ω hne hg
  have hg' : ω ∈ goodSet P X := by simpa using hg
  have e : below τ ω ∩ Ioi 0 = Ioo 0 (τ ω).toReal := by
    ext u
    simp only [below, mem_inter_iff, mem_ofPred_eq, mem_Ioi, mem_Ioo]
    constructor
    · rintro ⟨h1,h2⟩
      exact ⟨h2,(ENNReal.ofReal_lt_iff_lt_toReal h2.le hne).1 h1⟩
    · rintro ⟨h1,h2⟩
      exact ⟨(ENNReal.ofReal_lt_iff_lt_toReal h1.le hne).2 h2,h1⟩
  unfold vcov
  rw [e,← integral_Ioc_eq_integral_Ioo,intervalIntegral.integral_of_le ENNReal.toReal_nonneg]
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioc fun u hu => ?_
  simp only [integrand]
  rw [← against_chordPoisson_eq X _ hg' hu.1.le φ,← against_chordPoisson_eq X _ hg' hu.1.le ψ]

/-- All countable covariance readings from the closed stopped record. -/
theorem exists_launch_terminal_cov_reader (hC : SignedCoupling q A.word P F X B h)
    {τ : Ω → ℝ≥0∞} (hτ : ∀ᵐ ω ∂P, τ ω ≠ ⊤)
    (push : Test N.middle.inside → HTest)
    {Z : Ω → Curve} {T : Curve → ℝ≥0} (hT : Measurable T)
    (hTread : ∀ᵐ ω ∂P, (T (Z ω) : ℝ) = (τ ω).toReal)
    {a : CoordJ → Curve → ℝ → ℝ} (ha : ∀ j, Measurable (fun p : Curve × ℝ => a j p.1 p.2))
    (haread : ∀ j, ∀ᵐ ω ∂P, ∀ᵐ u ∂(volume.restrict (Ioc 0 (τ ω).toReal)),
      a j (Z ω) u = against (chordPoisson (X ω).toDrive u.toNNReal) (push (comb N.middle.inside j))) :
    ∃ C : Curve → CoordJ → CoordJ → ℝ,
      (∀ i j, Measurable (fun c => C c i j)) ∧
      ∀ i j, N2_2Integrand.vcov P X τ (push (comb N.middle.inside i))
        (push (comb N.middle.inside j)) =ᵐ[P] fun ω => C (Z ω) i j := by
  let C (c : Curve) (i j : CoordJ) := greenCov (points hWin) (push (comb N.middle.inside i))
    (push (comb N.middle.inside j)) - ∫ u in (0:ℝ)..(T c:ℝ),a i c u*a j c u
  refine ⟨C,fun i j => ?_,fun i j => ?_⟩
  · let S : Set (Curve × ℝ) := {p | p.2 ∈ Ioc 0 (T p.1:ℝ)}
    have hS : MeasurableSet S := (measurableSet_lt measurable_const measurable_snd).inter
      (measurableSet_le measurable_snd ((NNReal.continuous_coe.measurable.comp hT).comp measurable_fst))
    have hI : Measurable (fun c => ∫ u, (Ioc 0 (T c:ℝ)).indicator (fun u => a i c u*a j c u) u) :=
      ((ha i).mul (ha j)).indicator hS |>.stronglyMeasurable.integral_prod_right'.measurable
    have he : (fun c => ∫ u in (0:ℝ)..(T c:ℝ),a i c u*a j c u) =
        fun c => ∫ u, (Ioc 0 (T c:ℝ)).indicator (fun u => a i c u*a j c u) u := by
      funext c
      rw [intervalIntegral.integral_of_le (show (0:ℝ) ≤ (T c:ℝ) from (T c).2),integral_indicator measurableSet_Ioc]
    exact measurable_const.sub (he.symm ▸ hI)
  · let φ := push (comb N.middle.inside i)
    let ψ := push (comb N.middle.inside j)
    filter_upwards [vcov_eq_actual_bracket hC hτ φ ψ,hTread,haread i,haread j] with ω hcov ht hi hj
    change N2_2Integrand.vcov P X τ φ ψ ω = C (Z ω) i j
    rw [hcov]
    unfold C
    congr 1
    rw [ht,intervalIntegral.integral_of_le ENNReal.toReal_nonneg,intervalIntegral.integral_of_le ENNReal.toReal_nonneg]
    apply integral_congr_ae
    filter_upwards [hi,hj] with u h1 h2
    rw [h1,h2]


/-- The original announcing-stop interface follows from the finite-stop read. -/
theorem exists_launch_cov_reader (hC : SignedCoupling q A.word P F X B h)
    {τ : Ω → ℝ≥0∞} (hτζ : ∀ᵐ ω ∂P, τ ω < (X ω).life)
    {M : Ω → HField}
    (hM : FieldMartAt P B τ (fun ω => chordPoisson (X ω).toDrive) (A.word.mean q)
      (fun ω => H \ (H ∩ (X ω).track (τ ω).toNNReal)) M)
    (push : Test N.middle.inside → HTest)
    {Z : Ω → Curve} {T : Curve → ℝ≥0} (hT : Measurable T)
    (hTread : ∀ᵐ ω ∂P, (T (Z ω) : ℝ) = (τ ω).toReal)
    {a : CoordJ → Curve → ℝ → ℝ} (ha : ∀ j, Measurable (fun p : Curve × ℝ => a j p.1 p.2))
    (haread : ∀ j, ∀ᵐ ω ∂P, ∀ᵐ u ∂(volume.restrict (Ioc 0 (τ ω).toReal)),
      a j (Z ω) u = against (chordPoisson (X ω).toDrive u.toNNReal) (push (comb N.middle.inside j))) :
    ∃ C : Curve → CoordJ → CoordJ → ℝ,
      (∀ i j, Measurable (fun c => C c i j)) ∧
      ∀ i j, N2_2Integrand.vcov P X τ (push (comb N.middle.inside i))
        (push (comb N.middle.inside j)) =ᵐ[P] fun ω => C (Z ω) i j := by
  exact exists_launch_terminal_cov_reader hC (hτζ.mono fun _ hp => ne_top_of_lt hp)
    push hT hTread ha haread

end IGBlueprint.Lib.N4_1
