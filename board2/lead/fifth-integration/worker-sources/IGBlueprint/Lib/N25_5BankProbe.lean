import LQGMetric.Papers.GM.S2.SpatialIndepRad
import IGBlueprint.Lib.N25_5BankRectangle
import IGBlueprint.Fields

/-! Normalized radial probes at clearance comparable to the height above
a straight bank. The ordinary squared test norm is at most a constant
times the inverse squared radius. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory Metric
open IGBlueprint LQGMetric QuantumZipper
open LQGMetric.GM

namespace IGBlueprint.Lib.N25_5BankProbe

/-- The unit radial profile after scaling has support in the closed probe ball. -/
theorem tsupport_scaledRadial {x : ℂ} {δ : ℝ} (hδ : 0 < δ) :
    tsupport (fun y => radProf 1 ((y-x)/δ)) ⊆ closedBall x δ := by
  refine closure_minimal (fun y hy => ?_) isClosed_closedBall
  by_contra h
  rw [mem_closedBall, not_le] at h
  apply hy
  apply radProf_eq_zero zero_le_one
  rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hδ, le_div_iff₀ hδ, one_mul, ← dist_eq_norm]
  exact h.le

theorem integral_scaledRadial (x : ℂ) {δ : ℝ} (hδ : 0 < δ) :
    (∫ y, radProf 1 ((y-x)/δ)) = δ^2 * (∫ y, radProf 1 y) := by
  have he : (∫ y, radProf 1 ((y-x)/δ)) = ∫ y, radProf 1 (δ⁻¹ • y) := by
    rw [← integral_sub_right_eq_self (fun y => radProf 1 (δ⁻¹ • y)) x]
    congr 1
    funext y
    simp only [Complex.real_smul,Complex.ofReal_inv,div_eq_inv_mul]
  rw [he,Measure.integral_comp_inv_smul_of_nonneg volume (radProf 1) hδ.le,
    Complex.finrank_real_complex,smul_eq_mul]

/-- Mass-one smooth mean-value probe. -/
def meanTest {V : Window} (x : ℂ) {δ : ℝ} (hδ : 0 < δ) (hB : closedBall x δ ⊆ points V) : Test V :=
  let f := fun y : ℂ => radProf 1 ((y-x)/δ)
  let c := (δ^2 * (∫ y, radProf 1 y))⁻¹
  have hK : HasCompactSupport f := (isCompact_closedBall x δ).of_isClosed_subset
    (isClosed_tsupport _) (tsupport_scaledRadial hδ)
  c • (⟨f,(contDiff_radProf 1).comp ((contDiff_id.sub contDiff_const).div_const _),
    hK,(tsupport_scaledRadial hδ).trans hB⟩ : Test V)

theorem meanTest_fun {V : Window} (x : ℂ) {δ : ℝ} (hδ : 0 < δ) (hB : closedBall x δ ⊆ points V) :
    (meanTest x hδ hB : ℂ → ℝ) = fun y => (δ^2*(∫ w, radProf 1 w))⁻¹ * radProf 1 ((y-x)/δ) := rfl

theorem tsupport_meanTest {V : Window} (x : ℂ) {δ : ℝ} (hδ : 0 < δ) (hB : closedBall x δ ⊆ points V) :
    tsupport (meanTest x hδ hB) ⊆ closedBall x δ :=
  (tsupport_smul_subset_right (fun _ : ℂ => (δ^2*(∫ w, radProf 1 w))⁻¹)
    (fun y => radProf 1 ((y-x)/δ))).trans (tsupport_scaledRadial hδ)

/-- The actual probe returns the harmonic point value. -/
theorem integral_meanTest {V : Window} {g : ℂ → ℝ} (hg : Harmonic (points V) g)
    (x : ℂ) {δ : ℝ} (hδ : 0 < δ) (hB : closedBall x δ ⊆ points V) :
    (∫ z, g z * meanTest x hδ hB z) = g x := by
  have hm0 : 0 < ∫ y, radProf 1 y := integral_radProf_pos one_pos
  have hm : 0 < δ^2*(∫ y, radProf 1 y) := mul_pos (sq_pos_of_pos hδ) hm0
  have hmv := integral_mul_radial_of_harmonic V.isOpen hg hB
    (ψ := fun z => radProf 1 (z/δ)) ((contDiff_radProf 1).continuous.comp (continuous_id.div_const _))
    (fun z hz => radProf_eq_zero zero_le_one (by
      rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hδ,le_div_iff₀ hδ,one_mul]
      exact hz.le))
    (fun a z => by simp only [mul_div_assoc]; exact radProf_rot 1 a _)
  have hMass : (∫ z, radProf 1 (z/δ)) = δ^2*(∫ y, radProf 1 y) := by
    simpa only [sub_zero] using integral_scaledRadial (0:ℂ) hδ
  have hmean : (∫ z, g z*radProf 1 ((z-x)/δ)) = g x*(δ^2*(∫ y, radProf 1 y)) := by
    rw [← hMass,← hmv,← integral_add_left_eq_self (fun y => g y*radProf 1 ((y-x)/δ)) x]
    congr 1
    funext z
    simp
  simp_rw [meanTest_fun,show ∀ z, g z * ((δ^2*(∫ y, radProf 1 y))⁻¹*radProf 1 ((z-x)/δ)) =
      (δ^2*(∫ y, radProf 1 y))⁻¹*(g z*radProf 1 ((z-x)/δ)) from fun _ => by ring]
  rw [integral_const_mul,hmean]
  field_simp [hm.ne',hm0.ne']

/-- Squared norm of the normalized probe is O(δ⁻²), by the exact bump
mass and pointwise upper bound. -/
theorem meanTest_sq_le {V : Window} (x : ℂ) {δ : ℝ} (hδ : 0 < δ) (hB : closedBall x δ ⊆ points V) :
    (∫ z, (meanTest x hδ hB z)^2) ≤ (expNegInvGlue 1 / (∫ y, radProf 1 y)) / δ^2 := by
  let b := fun y => radProf 1 ((y-x)/δ)
  let m := δ^2*(∫ y, radProf 1 y)
  have hm : 0 < m := mul_pos (sq_pos_of_pos hδ) (integral_radProf_pos one_pos)
  have hb : Continuous b := ((contDiff_radProf 1).comp ((contDiff_id.sub contDiff_const).div_const _)).continuous
  have hbK : HasCompactSupport b := (isCompact_closedBall x δ).of_isClosed_subset (isClosed_tsupport _) (tsupport_scaledRadial hδ)
  have hbi : Integrable b := hb.integrable_of_hasCompactSupport hbK
  have hb2i : Integrable (fun z => b z^2) := (hb.pow 2).integrable_of_hasCompactSupport (by simpa only [pow_two] using (hbK.mul_right (f' := b)))
  have hbi' := hbi.const_mul (expNegInvGlue 1)
  have hEst : (∫ z, b z^2) ≤ expNegInvGlue 1*m := by
    calc
      _ ≤ ∫ z, expNegInvGlue 1*b z := integral_mono hb2i hbi' (fun z => by
        simpa only [pow_two] using mul_le_mul_of_nonneg_right (by simpa only [one_pow] using radProf_le 1 ((z-x)/δ)) (radProf_nonneg 1 ((z-x)/δ)))
      _ = _ := by rw [integral_const_mul,show (∫ z,b z) = m from integral_scaledRadial x hδ]
  simp_rw [meanTest_fun,mul_pow]
  rw [integral_const_mul]
  change m⁻¹^2*(∫ z,b z^2) ≤ _
  refine (mul_le_mul_of_nonneg_left hEst (sq_nonneg _)).trans_eq ?_
  dsimp only [m]
  field_simp [hδ.ne',(integral_radProf_pos one_pos).ne']
  <;> ring

end IGBlueprint.Lib.N25_5BankProbe
