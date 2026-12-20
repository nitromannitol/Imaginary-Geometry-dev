import IGBlueprint.Lib.N4_5X
import IGBlueprint.Lib.N29_1Deck

/-! Node 6.4, field comparison near the chord end. The real Möbius chart
`S(z) = j z/(j - z)` sends the point `j` to infinity and fixes zero; its
inverse `R(w) = j w/(j + w)` maps the upper half-plane into itself with
derivative `j²/(j + w)²`, a continuous argument `2π - 2 arg (j + w)`, real
values on the real line off `-j`, and boundary arguments `0` before `-j`
and `2π` after it. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Complex
open scoped Real

namespace IGBlueprint.Lib.N6_4

open IGBlueprint

/-- The Möbius chart sending `j` to infinity and fixing zero. -/
def mobS (j : ℝ) (z : ℂ) : ℂ := (j : ℂ) * z / ((j : ℂ) - z)

/-- The inverse Möbius chart. -/
def mobR (j : ℝ) (w : ℂ) : ℂ := (j : ℂ) * w / ((j : ℂ) + w)

/-- The continuous argument of the derivative of the inverse chart. -/
def mobArg (j : ℝ) (w : ℂ) : ℝ := 2 * π - 2 * Complex.arg ((j : ℂ) + w)

theorem add_mem_QH {j : ℝ} {w : ℂ} (hw : w ∈ QuantumZipper.H) : (j : ℂ) + w ∈ QuantumZipper.H := by
  show 0 < ((j : ℂ) + w).im
  simpa using (show (0 : ℝ) < w.im from hw)

theorem add_ne_zero_of_QH {j : ℝ} {w : ℂ} (hw : w ∈ QuantumZipper.H) : (j : ℂ) + w ≠ 0 := by
  intro h
  have := add_mem_QH (j := j) hw
  rw [h] at this
  exact lt_irrefl _ (show (0 : ℝ) < (0 : ℂ).im from this)

theorem mobS_mobR {j : ℝ} (hj : j ≠ 0) {w : ℂ} (h : (j : ℂ) + w ≠ 0) : mobS j (mobR j w) = w := by
  have hj' : (j : ℂ) ≠ 0 := by exact_mod_cast hj
  unfold mobS mobR
  have e : (j : ℂ) - (j : ℂ) * w / ((j : ℂ) + w) = (j : ℂ) ^ 2 / ((j : ℂ) + w) := by
    field_simp
    ring
  rw [e]
  field_simp

theorem mobR_mobS {j : ℝ} (hj : j ≠ 0) {z : ℂ} (h : (j : ℂ) - z ≠ 0) : mobR j (mobS j z) = z := by
  have hj' : (j : ℂ) ≠ 0 := by exact_mod_cast hj
  unfold mobS mobR
  have e : (j : ℂ) + (j : ℂ) * z / ((j : ℂ) - z) = (j : ℂ) ^ 2 / ((j : ℂ) - z) := by
    field_simp
    ring
  rw [e]
  field_simp

theorem mobR_im {j : ℝ} {w : ℂ} (h : (j : ℂ) + w ≠ 0) :
    (mobR j w).im = j ^ 2 * w.im / Complex.normSq ((j : ℂ) + w) := by
  unfold mobR
  rw [Complex.div_im]
  simp only [Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,Complex.add_re,
    Complex.add_im,zero_mul,sub_zero,add_zero,zero_add]
  rw [Complex.normSq_apply]
  simp only [Complex.add_re,Complex.add_im,Complex.ofReal_re,Complex.ofReal_im,zero_add]
  field_simp
  ring

theorem mobR_mem_QH {j : ℝ} (hj : j ≠ 0) {w : ℂ} (hw : w ∈ QuantumZipper.H) :
    mobR j w ∈ QuantumZipper.H := by
  show 0 < (mobR j w).im
  rw [mobR_im (add_ne_zero_of_QH hw)]
  have h1 : (0 : ℝ) < j ^ 2 := by positivity
  have h2 : 0 < Complex.normSq ((j : ℂ) + w) := Complex.normSq_pos.2 (add_ne_zero_of_QH hw)
  exact div_pos (mul_pos h1 hw) h2

theorem injOn_mobR {j : ℝ} (hj : j ≠ 0) : InjOn (mobR j) QuantumZipper.H := by
  intro w hw w' hw' he
  rw [← mobS_mobR hj (add_ne_zero_of_QH hw),he,mobS_mobR hj (add_ne_zero_of_QH hw')]

theorem hasDerivAt_mobR {j : ℝ} {w : ℂ} (h : (j : ℂ) + w ≠ 0) :
    HasDerivAt (mobR j) ((j : ℂ) ^ 2 / ((j : ℂ) + w) ^ 2) w := by
  have h1 : HasDerivAt (fun w : ℂ => (j : ℂ) * w) (j : ℂ) w := by
    simpa using (hasDerivAt_id w).const_mul (j : ℂ)
  have h2 : HasDerivAt (fun w : ℂ => (j : ℂ) + w) 1 w := by
    simpa using (hasDerivAt_id w).const_add (j : ℂ)
  exact (h1.div h2 h).congr_deriv (by ring)

theorem differentiableOn_mobR {j : ℝ} : DifferentiableOn ℂ (mobR j) QuantumZipper.H :=
  fun w hw => (hasDerivAt_mobR (add_ne_zero_of_QH hw)).differentiableAt.differentiableWithinAt

theorem continuousOn_mobArg {j : ℝ} : ContinuousOn (mobArg j) QuantumZipper.H := by
  intro w hw
  have hs : (j : ℂ) + w ∈ Complex.slitPlane := by
    right
    exact (ne_of_gt (show (0 : ℝ) < ((j : ℂ) + w).im from add_mem_QH hw))
  have hc : ContinuousAt (fun w : ℂ => Complex.arg ((j : ℂ) + w)) w :=
    (Complex.continuousAt_arg hs).comp (continuousAt_const.add continuousAt_id)
  exact (continuousAt_const.sub (continuousAt_const.mul hc)).continuousWithinAt

theorem argOf_arg {z : ℂ} (hz : z ≠ 0) : ArgOf (Complex.arg z) z := by
  refine ⟨hz,?_⟩
  unfold cis
  exact (Complex.norm_mul_exp_arg_mul_I z).symm

theorem lift_mobR {j : ℝ} (hj : j ≠ 0) : Lift QuantumZipper.H (mobR j) (mobArg j) := by
  refine ⟨continuousOn_mobArg,fun w hw => ?_⟩
  have hz := add_ne_zero_of_QH (j := j) hw
  rw [(hasDerivAt_mobR hz).deriv]
  have hpi : Complex.arg ((j : ℂ) + w) ≠ π := by
    have h0 : 0 < ((j : ℂ) + w).im := add_mem_QH hw
    intro he
    have := Complex.arg_eq_pi_iff.1 he
    linarith [this.2]
  have hinv : ArgOf (-Complex.arg ((j : ℂ) + w)) ((j : ℂ) + w)⁻¹ := by
    have h := argOf_arg (inv_ne_zero hz)
    rwa [Complex.arg_inv,if_neg hpi] at h
  have hj2 : ArgOf 0 (((j ^ 2 : ℝ)) : ℂ) := IGBlueprint.Lib.N4_5X.argOf_pos (by positivity)
  have hprod := IGBlueprint.Lib.N4_5X.argOf_mul hj2 (IGBlueprint.Lib.N4_5X.argOf_mul hinv hinv)
  have e : (j : ℂ) ^ 2 / ((j : ℂ) + w) ^ 2 =
      (((j ^ 2 : ℝ)) : ℂ) * (((j : ℂ) + w)⁻¹ * ((j : ℂ) + w)⁻¹) := by
    push_cast
    field_simp
  rw [e]
  have h := (IGBlueprint.Lib.N29_1.argOf_add_int_mul (x := 0 + (-Complex.arg ((j : ℂ) + w) +
    -Complex.arg ((j : ℂ) + w))) (z := (((j ^ 2 : ℝ)) : ℂ) * (((j : ℂ) + w)⁻¹ * ((j : ℂ) + w)⁻¹)) 1).2 hprod
  have e2 : 0 + (-Complex.arg ((j : ℂ) + w) + -Complex.arg ((j : ℂ) + w)) + ((1 : ℤ) : ℝ) * fullTurn =
      mobArg j w := by
    unfold mobArg fullTurn
    push_cast
    ring
  rwa [e2] at h

theorem mobR_real_im {j : ℝ} (t : ℝ) : (mobR j t).im = 0 := by
  unfold mobR
  rw [show (j : ℂ) * (t : ℂ) / ((j : ℂ) + (t : ℂ)) = ((j * t / (j + t) : ℝ) : ℂ) by push_cast; ring]
  exact Complex.ofReal_im _

theorem tendsto_mobArg_before {j t : ℝ} (ht : t < -j) :
    Tendsto (mobArg j) (𝓝[QuantumZipper.H] (t : ℂ)) (𝓝 0) := by
  have hre : ((j : ℂ) + t).re < 0 := by simp; linarith
  have him : ((j : ℂ) + t).im = 0 := by simp
  have h1 : Tendsto (fun w : ℂ => (j : ℂ) + w) (𝓝[QuantumZipper.H] (t : ℂ))
      (𝓝[{z : ℂ | 0 ≤ z.im}] ((j : ℂ) + t)) := by
    refine tendsto_nhdsWithin_iff.2 ⟨(continuous_const.add continuous_id).continuousAt.tendsto.mono_left
      nhdsWithin_le_nhds,eventually_nhdsWithin_of_forall fun w hw => ?_⟩
    show 0 ≤ ((j : ℂ) + w).im
    exact (show (0 : ℝ) < ((j : ℂ) + w).im from add_mem_QH hw).le
  have h2 := (Complex.tendsto_arg_nhdsWithin_im_nonneg_of_re_neg_of_im_zero hre him).comp h1
  have h3 := (tendsto_const_nhds (x := 2 * π)).sub (h2.const_mul 2)
  have e : 2 * π - 2 * π = (0 : ℝ) := by ring
  rw [e] at h3
  exact h3

theorem tendsto_mobArg_after {j t : ℝ} (ht : -j < t) :
    Tendsto (mobArg j) (𝓝[QuantumZipper.H] (t : ℂ)) (𝓝 (2 * π)) := by
  have hs : (j : ℂ) + t ∈ Complex.slitPlane := by
    left
    simp
    linarith
  have hc : ContinuousAt (fun w : ℂ => Complex.arg ((j : ℂ) + w)) (t : ℂ) :=
    (Complex.continuousAt_arg hs).comp (continuousAt_const.add continuousAt_id)
  have harg : Complex.arg ((j : ℂ) + t) = 0 := by
    rw [show (j : ℂ) + t = ((j + t : ℝ) : ℂ) by push_cast; ring]
    exact Complex.arg_ofReal_of_nonneg (by linarith)
  have hcont : ContinuousAt (fun w : ℂ => 2 * π - 2 * Complex.arg ((j : ℂ) + w)) (t : ℂ) :=
    continuousAt_const.sub (continuousAt_const.mul hc)
  have h := hcont.tendsto.mono_left (nhdsWithin_le_nhds (s := QuantumZipper.H) (a := (t : ℂ)))
  change Tendsto (fun w => 2 * π - 2 * Complex.arg ((j : ℂ) + w)) _ _
  convert h using 2
  rw [harg]
  ring

end IGBlueprint.Lib.N6_4
