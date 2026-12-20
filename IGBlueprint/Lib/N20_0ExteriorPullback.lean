import IGBlueprint.Lib.N20_0Reciprocal

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped NNReal Real

namespace IGBlueprint.Lib.N20_0

/-- A reciprocal driver read after a real-capacity cut. -/
def exteriorDriver (U : ℝ → ℝ) (s : ℝ) : Angle := fun u => -U (s + u)

def finiteExterior (U : ℝ → ℝ) (s t : ℝ) (z : ℂ) : ℂ :=
  (Real.exp s : ℂ) * (radialInv (exteriorDriver U s) (t - s).toNNReal z)⁻¹

theorem continuous_exteriorDriver {U : ℝ → ℝ} (hU : Continuous U) (s : ℝ) :
    Continuous (exteriorDriver U s) := (hU.comp (continuous_const.add NNReal.continuous_coe)).neg

/-- The closed inverse of a generated radial chain has just one zero. -/
theorem radialInv_nonzero_on_closure {W : Angle} (hW : Continuous W) {t : ℝ≥0}
    (hg : diskGenerated W t) {z : ℂ} (hz : z ∈ closure D) (hz₀ : z ≠ 0) :
    radialInv W t z ≠ 0 := by
  have hw := RadSew.contW hW t
  by_cases hzD : z ∈ D
  · exact radialInv_ne_zero hw hzD hz₀
  intro he
  have hnot := RadSew.not_mem_image_of_frontier hg.1 (RadGen.bijOn_radialInv hw).injOn
    (fun _ hs hso => RadGen.isOpen_image_radialInv hw hso hs) hz hzD
  exact hnot ⟨0, mem_ball_self one_pos, (radialInv_zero hw).trans he.symm⟩

/-- The normalized exterior chart started from a disk has a capacity-dependent
error bound uniform up to the unit circle. -/
theorem finiteExterior_difference {U : ℝ → ℝ} (hU : Continuous U) {s t : ℝ} (hst : s ≤ t)
    (hg : diskGenerated (exteriorDriver U s) (t - s).toNNReal) {z : ℂ}
    (hz : z ∈ closure D) (hz₀ : z ≠ 0) :
    ‖finiteExterior U s t z - (Real.exp t : ℂ) / z‖ ≤ 5 * Real.exp t := by
  let u := (t - s).toNNReal
  let F := radialInv (exteriorDriver U s) u
  have hW := RadSew.contW (continuous_exteriorDriver hU s) u
  let b := Real.exp (-(u : ℝ))
  have hb : 0 < b := Real.exp_pos _
  have hb' : deriv F 0 = (b : ℂ) := N20_1.deriv_radialInv_zero hW
  have h := reciprocal_error_le hg.1 (radialInv_differentiableOn hW)
    (RadGen.bijOn_radialInv hW).injOn (fun _ hs ho => RadGen.isOpen_image_radialInv hW ho hs)
    (radialInv_zero hW) hb hb' hz hz₀
  have htime : s + (u : ℝ) = t := by
    have hu : (u : ℝ) = t - s := Real.coe_toNNReal _ (sub_nonneg.2 hst)
    rw [hu]
    ring
  have hscale : Real.exp s * b⁻¹ = Real.exp t := by
    dsimp [b]
    rw [Real.exp_neg, inv_inv, ← Real.exp_add, htime]
  have hscaleC : (Real.exp s : ℂ) * (b : ℂ)⁻¹ = (Real.exp t : ℂ) := by
    exact_mod_cast hscale
  have he : (Real.exp t : ℂ) / z = (Real.exp s : ℂ) * ((b : ℂ)⁻¹ / z) := by
    rw [← hscaleC]
    simp only [div_eq_mul_inv, mul_assoc]
  rw [finiteExterior, show radialInv (exteriorDriver U s) (t - s).toNNReal = F from rfl,
    he, ← mul_sub, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (Real.exp_pos _).le]
  exact (mul_le_mul_of_nonneg_left h (Real.exp_pos _).le).trans_eq (by
    calc
      Real.exp s * (5 / b) = 5 * (Real.exp s * b⁻¹) := by rw [div_eq_mul_inv]; ring
      _ = 5 * Real.exp t := by rw [hscale])

/-- The finite exterior charts concatenate with the common radial transition map
from the later cut. -/
theorem finiteExterior_comp {U : ℝ → ℝ} (hU : Continuous U) {s v t : ℝ}
    (hsv : s ≤ v) (hvt : v ≤ t)
    (hg₁ : diskGenerated (exteriorDriver U s) (v - s).toNNReal)
    (hg₂ : diskGenerated (exteriorDriver U v) (t - v).toNNReal) {z : ℂ} (hz : z ∈ closure D) :
    finiteExterior U s t z = finiteExterior U s v
      (radialInv (exteriorDriver U v) (t - v).toNNReal z) := by
  let u := (v - s).toNNReal
  let r := (t - v).toNNReal
  have hu : (u : ℝ) = v - s := Real.coe_toNNReal _ (sub_nonneg.2 hsv)
  have hr : (r : ℝ) = t - v := Real.coe_toNNReal _ (sub_nonneg.2 hvt)
  have htu : (t - s).toNNReal = u + r := by
    apply NNReal.eq
    rw [Real.coe_toNNReal _ (sub_nonneg.2 (hsv.trans hvt)), NNReal.coe_add, hu, hr]
    ring
  have hW : RadSew.shiftW (exteriorDriver U s) u = exteriorDriver U v := by
    funext a
    show -U (s + (↑(u + a) : ℝ)) = -U (v + (a : ℝ))
    rw [NNReal.coe_add, hu]
    congr 2
    ring
  have hstep : radialInv (exteriorDriver U s) (u + r) z =
      radialInv (exteriorDriver U s) u (radialInv (RadSew.shiftW (exteriorDriver U s) u) r z) :=
    RadSew.radialInv_add_closure (continuous_exteriorDriver hU s) hg₁.1 (hW.symm ▸ hg₂.1) hz
  simp only [finiteExterior, htu, hstep, hW]
  rfl

/-- Any two finite exterior approximations differ by at most `10 e^v`, where
`v` is their common comparison cut. -/
theorem finiteExterior_compare {U : ℝ → ℝ} (hU : Continuous U) {s₁ s₂ v t : ℝ}
    (h₁ : s₁ ≤ v) (h₂ : s₂ ≤ v) (hvt : v ≤ t)
    (hg₁ : diskGenerated (exteriorDriver U s₁) (v - s₁).toNNReal)
    (hg₂ : diskGenerated (exteriorDriver U s₂) (v - s₂).toNNReal)
    (hgv : diskGenerated (exteriorDriver U v) (t - v).toNNReal)
    {z : ℂ} (hz : z ∈ closure D) (hz₀ : z ≠ 0) :
    ‖finiteExterior U s₁ t z - finiteExterior U s₂ t z‖ ≤ 10 * Real.exp v := by
  let w := radialInv (exteriorDriver U v) (t - v).toNNReal z
  have hw : w ∈ closure D := RadSew.radialInv_mem_closure (continuous_exteriorDriver hU v) hgv.1 hz
  have hw₀ : w ≠ 0 := radialInv_nonzero_on_closure (continuous_exteriorDriver hU v) hgv hz hz₀
  rw [finiteExterior_comp hU h₁ hvt hg₁ hgv hz, finiteExterior_comp hU h₂ hvt hg₂ hgv hz]
  let k := (Real.exp v : ℂ) / w
  have hA := finiteExterior_difference hU h₁ hg₁ hw hw₀
  have hB := finiteExterior_difference hU h₂ hg₂ hw hw₀
  calc
    ‖finiteExterior U s₁ v w - finiteExterior U s₂ v w‖ =
        ‖(finiteExterior U s₁ v w - k) - (finiteExterior U s₂ v w - k)‖ := by
      congr 1
      ring
    _ ≤ ‖finiteExterior U s₁ v w - k‖ + ‖finiteExterior U s₂ v w - k‖ := norm_sub_le _ _
    _ ≤ 10 * Real.exp v := by dsimp [k]; linarith

end IGBlueprint.Lib.N20_0
