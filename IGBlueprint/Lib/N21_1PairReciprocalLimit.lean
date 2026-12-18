import IGBlueprint.Lib.N21_1PairCriticalExpectation

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N21_1Pair

open InteractingSLE.Sec2

/-- A nonnegative increasing sequence with uniformly bounded
expectations is samplewise bounded almost surely. -/
theorem ae_bounded_of_monotone_expectation {Ω : Type} [MeasurableSpace Ω]
    {P : Measure Ω} {Y : ℕ → Ω → ℝ} {C : ℝ}
    (hYi : ∀ n, Integrable (Y n) P) (hYnon : ∀ n, 0 ≤ᵐ[P] Y n)
    (hYm : ∀ᵐ ω ∂P, Monotone (fun n => Y n ω))
    (hYE : ∀ n, (∫ ω,Y n ω ∂P)≤C) :
    ∀ᵐ ω ∂P, ∃ K : ℝ, ∀ n,Y n ω≤K := by
  let Z (n : ℕ) (ω : Ω) := ENNReal.ofReal (Y n ω)
  have hZm (n : ℕ) : AEMeasurable (Z n) P := (hYi n).aemeasurable.ennreal_ofReal
  let S (ω : Ω) := ⨆ n,Z n ω
  have hSm : AEMeasurable S P := AEMeasurable.iSup hZm
  have hmono : ∀ᵐ ω ∂P, Monotone (fun n => Z n ω) := hYm.mono fun _ hm _ _ h => ENNReal.ofReal_le_ofReal (hm h)
  have hS : (∫⁻ ω,S ω ∂P)≤ENNReal.ofReal C := by
    change (∫⁻ ω, ⨆ n,Z n ω ∂P)≤_
    rw [lintegral_iSup' hZm hmono]
    apply iSup_le
    intro n
    rw [show (∫⁻ ω,Z n ω ∂P)=ENNReal.ofReal (∫ ω,Y n ω ∂P) from
      (ofReal_integral_eq_lintegral_ofReal (hYi n) (hYnon n)).symm]
    exact ENNReal.ofReal_le_ofReal (hYE n)
  have hSfin := ae_lt_top' hSm (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hS)
  filter_upwards [hSfin,ae_all_iff.2 hYnon] with ω hω hn
  refine ⟨(S ω).toReal,fun n => ?_⟩
  have hle : Z n ω≤S ω := by
    change Z n ω≤⨆ k,Z k ω
    exact le_iSup (fun k : ℕ => Z k ω) n
  have hh := ENNReal.toReal_mono hω.ne hle
  rwa [show (Z n ω).toReal=Y n ω from ENNReal.toReal_ofReal (hn n)] at hh

def reciprocalCutoff (n : ℕ) : ℝ := 1/((n:ℝ)+1)

theorem reciprocalCutoff_pos (n : ℕ) : 0 < reciprocalCutoff n := by
  unfold reciprocalCutoff
  positivity

theorem reciprocalCutoff_le_one (n : ℕ) : reciprocalCutoff n≤1 := by
  unfold reciprocalCutoff
  rw [div_le_iff₀ (show 0 < (n:ℝ)+1 by positivity),one_mul]
  linarith [Nat.cast_nonneg (α := ℝ) n]

theorem reciprocalCutoff_antitone : Antitone reciprocalCutoff := by
  intro n m h
  unfold reciprocalCutoff
  gcongr

/-- Pass from the uniform entropy-regularized reciprocal integral
bounds to the actual reciprocal on a finite collision-null prefix. -/
theorem reciprocal_integral_le_of_truncated {X : Angle} {T : ℝ≥0}
    (hXc : Continuous X) (hX : noCollisionTime X T) {K : ℝ}
    (hK : ∀ n, (∫ r in (0:ℝ)..T, xlogxReg'' (reciprocalCutoff n) (X r.toNNReal))≤K) :
    (∫ r in (0:ℝ)..T, (X r.toNNReal)⁻¹)≤K := by
  have hlim : Tendsto reciprocalCutoff atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have hae : ∀ᵐ r ∂volume.restrict (uIoc (0:ℝ) T), 0 < X r.toNNReal := by
    rw [uIoc_of_le (show (0:ℝ)≤T from T.2)]
    exact (ae_restrict_of_ae_restrict_of_subset Ioc_subset_Icc_self hX.1).mono fun _ hr => hr.1
  have hae' : ∀ᵐ r ∂volume, r∈uIoc (0:ℝ) (T:ℝ) → 0 < X r.toNNReal :=
    (ae_restrict_iff' measurableSet_uIoc).1 hae
  have hconv := intervalIntegral.tendsto_integral_filter_of_dominated_convergence
    (F := fun n r => xlogxReg'' (reciprocalCutoff n) (X r.toNNReal))
    (f := fun r => (X r.toNNReal)⁻¹) (l := atTop) (μ := volume) (a := 0) (b := (T:ℝ))
    (fun r => (X r.toNNReal)⁻¹)
    (Eventually.of_forall fun n => ((continuous_xlogxReg'' (reciprocalCutoff_pos n)).comp
      (hXc.comp continuous_real_toNNReal)).measurable.aestronglyMeasurable)
    (Eventually.of_forall fun n => by
      filter_upwards [hae'] with r hr hmem
      have hr := hr hmem
      rw [Real.norm_eq_abs,abs_of_nonneg (xlogxReg''_pos (reciprocalCutoff_pos n) _).le,xlogxReg'']
      exact (inv_le_inv₀ (hr.trans_le (le_max_left _ _)) hr).2 (le_max_left _ _))
    hX.2.1 (by
      filter_upwards [hae'] with r hr hmem
      have hr := hr hmem
      have hev : ∀ᶠ n in atTop, reciprocalCutoff n < X r.toNNReal :=
        hlim (Iio_mem_nhds hr)
      apply tendsto_const_nhds.congr'
      filter_upwards [hev] with n hn
      exact (xlogxReg''_eq hn.le).symm)
  exact le_of_tendsto' hconv hK

end IGBlueprint.Lib.N21_1Pair
