import InteractingSLE.GFF.LocalSets.PointVariance
import IGBlueprint.Lib.N25_5BankRectangle
import IGBlueprint.Fields

/-! Normalized radial probes at clearance comparable to the height above
a straight bank. The ordinary squared test norm is at most a constant
times the inverse squared radius. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory Metric
open IGBlueprint LQGMetric QuantumZipper InteractingSLE.GFF

namespace IGBlueprint.Lib.N25_5BankProbe

/-- Mass-one smooth mean-value probe. -/
def meanTest {V : Window} (x : ℂ) {δ : ℝ} (hδ : 0 < δ) (hB : closedBall x δ ⊆ points V) : Test V :=
  (δ^2*bumpMass)⁻¹ • bumpTest x hδ hB

theorem meanTest_fun {V : Window} (x : ℂ) {δ : ℝ} (hδ : 0 < δ) (hB : closedBall x δ ⊆ points V) :
    (meanTest x hδ hB : ℂ → ℝ) = fun y => (δ^2*bumpMass)⁻¹ * bumpFun x δ y := rfl

theorem tsupport_meanTest {V : Window} (x : ℂ) {δ : ℝ} (hδ : 0 < δ) (hB : closedBall x δ ⊆ points V) :
    tsupport (meanTest x hδ hB) ⊆ closedBall x δ :=
  (tsupport_smul_subset_right (fun _ : ℂ => (δ^2*bumpMass)⁻¹) (bumpFun x δ)).trans (tsupport_bumpFun_subset hδ)

/-- The actual probe returns the harmonic point value. -/
theorem integral_meanTest {V : Window} {g : ℂ → ℝ} (hg : Harmonic (points V) g)
    (x : ℂ) {δ : ℝ} (hδ : 0 < δ) (hB : closedBall x δ ⊆ points V) :
    (∫ z, g z * meanTest x hδ hB z) = g x := by
  have hm : 0 < δ^2*bumpMass := mul_pos (sq_pos_of_pos hδ) bumpMass_pos
  simp_rw [meanTest_fun,show ∀ z, g z * ((δ^2*bumpMass)⁻¹*bumpFun x δ z) =
      (δ^2*bumpMass)⁻¹*(g z*bumpFun x δ z) from fun _ => by ring]
  rw [integral_const_mul,integral_mul_bumpFun_of_harmonic V.isOpen hg hδ hB]
  field_simp [hm.ne',bumpMass_pos.ne']

/-- Squared norm of the normalized probe is O(δ⁻²), by the exact bump
mass and pointwise upper bound. -/
theorem meanTest_sq_le {V : Window} (x : ℂ) {δ : ℝ} (hδ : 0 < δ) (hB : closedBall x δ ⊆ points V) :
    (∫ z, (meanTest x hδ hB z)^2) ≤ (expNegInvGlue 1 / bumpMass) / δ^2 := by
  let b := bumpFun x δ
  let m := δ^2*bumpMass
  have hm : 0 < m := mul_pos (sq_pos_of_pos hδ) bumpMass_pos
  have hb : Continuous b := (contDiff_bumpFun x δ).continuous
  have hbK : HasCompactSupport b := hasCompactSupport_bumpFun hδ
  have hbi : Integrable b := hb.integrable_of_hasCompactSupport hbK
  have hb2i : Integrable (fun z => b z^2) := (hb.pow 2).integrable_of_hasCompactSupport (by simpa only [pow_two] using (hbK.mul_right (f' := b)))
  have hbi' := hbi.const_mul (expNegInvGlue 1)
  have hEst : (∫ z, b z^2) ≤ expNegInvGlue 1*m := by
    calc
      _ ≤ ∫ z, expNegInvGlue 1*b z := integral_mono hb2i hbi' (fun z => by
        simpa only [pow_two] using mul_le_mul_of_nonneg_right (bumpFun_le x δ z) (bumpFun_nonneg x δ z))
      _ = _ := by rw [integral_const_mul,show (∫ z,b z) = m from integral_bumpFun hδ]
  simp_rw [meanTest_fun,mul_pow]
  rw [integral_const_mul]
  change m⁻¹^2*(∫ z,b z^2) ≤ _
  refine (mul_le_mul_of_nonneg_left hEst (sq_nonneg _)).trans_eq ?_
  dsimp only [m]
  field_simp [hδ.ne',bumpMass_pos.ne']
  <;> ring

end IGBlueprint.Lib.N25_5BankProbe
