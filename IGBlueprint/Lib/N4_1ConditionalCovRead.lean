import IGBlueprint.Lib.N4_1ConditionalLaunch

/-! The record covariance is read by the actual tested Poisson bracket.
The record determines the original capacity and the tested coefficients
before that capacity. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology LQGMetric
open scoped NNReal ENNReal
namespace IGBlueprint.Lib.N4_1

variable {Ω : Type} [mΩ : MeasurableSpace Ω] {q : ℝ} {P : Measure Ω}
  {F : Filtration ℝ≥0 mΩ} {X : Ω → Stage} {B : ℝ≥0 → Ω → ℝ} {h : Ω → HField}
  {N : Nest} {A : Launch}

/-- Measurable countable Green covariance readings on the common curve
record, from its original stopped capacity and tested original Poisson
coefficients. The covariance includes all sealed pockets. -/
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
  let C (c : Curve) (i j : CoordJ) := greenCov (points hWin) (push (comb N.middle.inside i))
    (push (comb N.middle.inside j)) - ∫ u in (0:ℝ)..(T c:ℝ), a i c u * a j c u
  refine ⟨C,fun i j => ?_,fun i j => ?_⟩
  · let S : Set (Curve × ℝ) := {p | p.2 ∈ Ioc 0 (T p.1:ℝ)}
    have hS : MeasurableSet S := (measurableSet_lt measurable_const measurable_snd).inter
      (measurableSet_le measurable_snd ((NNReal.continuous_coe.measurable.comp hT).comp measurable_fst))
    have hI : Measurable (fun c => ∫ u, (Ioc 0 (T c:ℝ)).indicator (fun u => a i c u * a j c u) u) :=
      ((ha i).mul (ha j)).indicator hS |>.stronglyMeasurable.integral_prod_right'.measurable
    have he : (fun c => ∫ u in (0:ℝ)..(T c:ℝ), a i c u * a j c u) =
        fun c => ∫ u, (Ioc 0 (T c:ℝ)).indicator (fun u => a i c u * a j c u) u := by
      funext c
      rw [intervalIntegral.integral_of_le (show (0 : ℝ) ≤ (T c : ℝ) from (T c).2),integral_indicator measurableSet_Ioc]
    exact measurable_const.sub (he.symm ▸ hI)
  · let φ := push (comb N.middle.inside i)
    let ψ := push (comb N.middle.inside j)
    filter_upwards [N2_2Integrand.vcov_eq_greenCov hC hτζ φ ψ,hM.2 φ ψ,hTread,haread i,haread j]
      with ω hcov hbr ht hi hj
    have he : (∫ u in (0:ℝ)..(T (Z ω):ℝ),a i (Z ω) u * a j (Z ω) u) =
        ∫ u in (0:ℝ)..(τ ω).toReal,
          against (chordPoisson (X ω).toDrive u.toNNReal) φ * against (chordPoisson (X ω).toDrive u.toNNReal) ψ := by
      rw [ht,intervalIntegral.integral_of_le ENNReal.toReal_nonneg,intervalIntegral.integral_of_le ENNReal.toReal_nonneg]
      apply integral_congr_ae
      filter_upwards [hi,hj] with u h1 h2
      rw [h1,h2]
    change N2_2Integrand.vcov P X τ φ ψ ω = _
    rw [hcov]
    unfold C
    rw [he,hbr]
    ring

end IGBlueprint.Lib.N4_1
