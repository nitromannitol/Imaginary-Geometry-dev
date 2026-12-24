import IGBlueprint.Lib.N4_5

/-!
# Node 11.4: the map of the half-plane onto the unit half-disc

The example of the gate clause cuts the half-plane along the unit half-circle. `cup` is the
inverse of `c ↦ 2c / (1 + c²)`: it takes `0, ±1` to themselves and the pole to `i`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Complex OnePoint

namespace IGBlueprint.Lib.N11_4

/-- The square root in the closed upper half-plane, continuous there. -/
def upSqrt (u : ℂ) : ℂ := ⟨√((‖u‖ + u.re) / 2), √((‖u‖ - u.re) / 2)⟩

theorem upSqrt_cont : Continuous upSqrt := by
  have e : upSqrt = fun u : ℂ =>
      (√((‖u‖ + u.re) / 2) : ℂ) + (√((‖u‖ - u.re) / 2) : ℂ) * I := by
    funext u
    apply Complex.ext <;> simp [upSqrt]
  rw [e]
  exact Continuous.add (by fun_prop) (Continuous.mul (by fun_prop) continuous_const)

theorem abs_re_le (u : ℂ) : 0 ≤ ‖u‖ + u.re ∧ 0 ≤ ‖u‖ - u.re := by
  have h := abs_le.1 (Complex.abs_re_le_norm u)
  constructor <;> linarith [h.1, h.2]

theorem upSqrt_sq {u : ℂ} (hu : 0 ≤ u.im) : upSqrt u ^ 2 = u := by
  obtain ⟨h1, h2⟩ := abs_re_le u
  have ha : √((‖u‖ + u.re) / 2) ^ 2 = (‖u‖ + u.re) / 2 := Real.sq_sqrt (by positivity)
  have hb : √((‖u‖ - u.re) / 2) ^ 2 = (‖u‖ - u.re) / 2 := Real.sq_sqrt (by positivity)
  have hab : √((‖u‖ + u.re) / 2) * √((‖u‖ - u.re) / 2) = u.im / 2 := by
    rw [← Real.sqrt_mul (by positivity)]
    have e : (‖u‖ + u.re) / 2 * ((‖u‖ - u.re) / 2) = (u.im / 2) ^ 2 := by
      have h := Complex.sq_norm u
      rw [Complex.normSq_apply] at h
      linear_combination (1 / 4 : ℝ) * h
    rw [e, Real.sqrt_sq (by linarith)]
  rw [sq]
  apply Complex.ext
  · rw [Complex.mul_re]
    simp only [upSqrt]
    linear_combination ha - hb
  · rw [Complex.mul_im]
    simp only [upSqrt]
    linear_combination 2 * hab

theorem upSqrt_re (u : ℂ) : 0 ≤ (upSqrt u).re := Real.sqrt_nonneg _
theorem upSqrt_im (u : ℂ) : 0 ≤ (upSqrt u).im := Real.sqrt_nonneg _

/-- `√(z² − 1)` on the closed upper half-plane. -/
def cupW (z : ℂ) : ℂ := upSqrt (z - 1) * upSqrt (z + 1)

theorem cupW_cont : Continuous cupW :=
  (upSqrt_cont.comp (by fun_prop)).mul (upSqrt_cont.comp (by fun_prop))

theorem cupW_sq {z : ℂ} (hz : 0 ≤ z.im) : cupW z ^ 2 = z ^ 2 - 1 := by
  rw [cupW, mul_pow, upSqrt_sq (by simpa using hz), upSqrt_sq (by simpa using hz)]
  ring

theorem cupW_im (z : ℂ) : 0 ≤ (cupW z).im := by
  rw [cupW, Complex.mul_im]
  exact add_nonneg (mul_nonneg (upSqrt_re _) (upSqrt_im _))
    (mul_nonneg (upSqrt_im _) (upSqrt_re _))

theorem cupW_im_pos {z : ℂ} (hz : 0 < z.im) : 0 < (cupW z).im := by
  refine lt_of_le_of_ne (cupW_im z) fun h => ?_
  have hs := cupW_sq hz.le
  have h1 := congrArg Complex.im hs
  have h2 := congrArg Complex.re hs
  simp only [sq, Complex.mul_im, Complex.mul_re, Complex.sub_re, Complex.sub_im, Complex.one_re,
    Complex.one_im, ← h, mul_zero, zero_mul, add_zero, sub_zero] at h1 h2
  have h3 : z.re = 0 := by
    rcases mul_eq_zero.1 (show z.re * z.im = 0 by linarith) with h | h
    · exact h
    · exact absurd h hz.ne'
  rw [h3] at h2
  nlinarith [mul_self_nonneg (cupW z).re, mul_pos hz hz]

theorem cupW_uv {z : ℂ} (hz : 0 ≤ z.im) : (cupW z).re * (cupW z).im = z.re * z.im := by
  have h := congrArg Complex.im (cupW_sq hz)
  simp only [sq, Complex.mul_im, Complex.sub_im, Complex.one_im, sub_zero] at h
  linarith

/-- The real parts of `z` and `√(z² − 1)` have the same sign. -/
theorem cupW_sign {z : ℂ} (hz : 0 ≤ z.im) : 0 ≤ z.re * (cupW z).re := by
  have hcl : IsClosed {z : ℂ | 0 ≤ z.re * (cupW z).re} :=
    isClosed_le continuous_const (Complex.continuous_re.mul (Complex.continuous_re.comp cupW_cont))
  have hsub : {z : ℂ | 0 < z.im} ⊆ {z : ℂ | 0 ≤ z.re * (cupW z).re} := by
    intro w hw
    have hw' : 0 < w.im := hw
    have hv := cupW_im_pos hw'
    have h := cupW_uv hw'.le
    have e : w.re * (cupW w).re = w.re ^ 2 * w.im / (cupW w).im := by
      rw [eq_div_iff hv.ne']
      linear_combination w.re * h
    show 0 ≤ w.re * (cupW w).re
    rw [e]
    positivity
  have : z ∈ closure {z : ℂ | 0 < z.im} := by
    rw [Complex.closure_setOfPred_lt_im]
    exact hz
  exact closure_minimal hsub hcl this

/-- The denominator of `cup`. -/
def cupDen (z : ℂ) : ℂ := 1 - I * cupW z

theorem cupDen_re (z : ℂ) : (cupDen z).re = 1 + (cupW z).im := by
  simp [cupDen]

theorem cupDen_im (z : ℂ) : (cupDen z).im = -(cupW z).re := by
  simp [cupDen]

theorem cupDen_ne (z : ℂ) : cupDen z ≠ 0 := by
  intro h
  have h1 := congrArg Complex.re h
  rw [cupDen_re, Complex.zero_re] at h1
  linarith [cupW_im z]

def cupF (z : ℂ) : ℂ := z / cupDen z

theorem cupF_cont : Continuous cupF :=
  continuous_id.div (continuous_const.sub (continuous_const.mul cupW_cont)) cupDen_ne

theorem cupF_zero : cupF 0 = 0 := by simp [cupF]

theorem cupF_norm_le {z : ℂ} (hz : 0 ≤ z.im) : ‖cupF z‖ ≤ 1 := by
  have h2 : z ^ 2 = cupW z ^ 2 + 1 := by rw [cupW_sq hz]; ring
  have h3 : ‖z‖ ^ 2 ≤ ‖cupW z‖ ^ 2 + 1 := by
    rw [← norm_pow, h2, ← norm_pow]
    exact (norm_add_le _ _).trans (by simp)
  have h4 : ‖cupW z‖ ^ 2 + 1 ≤ ‖cupDen z‖ ^ 2 := by
    rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply, cupDen_re,
      cupDen_im]
    nlinarith [cupW_im z]
  have h5 : ‖z‖ ≤ ‖cupDen z‖ :=
    (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 (h3.trans h4)
  rw [cupF, norm_div]
  exact div_le_one_of_le₀ h5 (norm_nonneg _)

theorem cupF_norm_lt {z : ℂ} (hz : 0 < z.im) : ‖cupF z‖ < 1 := by
  have h2 : z ^ 2 = cupW z ^ 2 + 1 := by rw [cupW_sq hz.le]; ring
  have h3 : ‖z‖ ^ 2 ≤ ‖cupW z‖ ^ 2 + 1 := by
    rw [← norm_pow, h2, ← norm_pow]
    exact (norm_add_le _ _).trans (by simp)
  have h4 : ‖cupW z‖ ^ 2 + 1 < ‖cupDen z‖ ^ 2 := by
    rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply, cupDen_re,
      cupDen_im]
    nlinarith [cupW_im_pos hz]
  have h5 : ‖z‖ < ‖cupDen z‖ :=
    (pow_lt_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 (h3.trans_lt h4)
  rw [cupF, norm_div]
  exact (div_lt_one ((norm_nonneg _).trans_lt h5)).2 h5

theorem cupF_im_pos {z : ℂ} (hz : 0 < z.im) : 0 < (cupF z).im := by
  have hD : 0 < Complex.normSq (cupDen z) := Complex.normSq_pos.2 (cupDen_ne z)
  rw [cupF, Complex.div_im, cupDen_re, cupDen_im, div_sub_div_same]
  refine div_pos ?_ hD
  have h1 := cupW_sign hz.le
  have h2 := cupW_im z
  nlinarith

theorem cupF_im_nonneg {z : ℂ} (hz : 0 ≤ z.im) : 0 ≤ (cupF z).im := by
  have hD : 0 < Complex.normSq (cupDen z) := Complex.normSq_pos.2 (cupDen_ne z)
  rw [cupF, Complex.div_im, cupDen_re, cupDen_im, div_sub_div_same]
  refine div_nonneg ?_ hD.le
  have h1 := cupW_sign hz
  have h2 := cupW_im z
  nlinarith

/-- The inverse of `cup`. -/
def hF (c : ℂ) : ℂ := 2 * c / (1 + c ^ 2)

theorem one_add_cupF_sq {z : ℂ} (hz : 0 ≤ z.im) : 1 + cupF z ^ 2 = 2 / cupDen z := by
  have hD := cupDen_ne z
  have h := cupW_sq hz
  rw [cupF]
  field_simp
  rw [cupDen]
  linear_combination (I ^ 2) * h + (z ^ 2 - 1) * Complex.I_sq

theorem one_add_cupF_sq_ne {z : ℂ} (hz : 0 ≤ z.im) : 1 + cupF z ^ 2 ≠ 0 := by
  rw [one_add_cupF_sq hz]
  exact div_ne_zero two_ne_zero (cupDen_ne z)

theorem hF_cupF {z : ℂ} (hz : 0 ≤ z.im) : hF (cupF z) = z := by
  have hD := cupDen_ne z
  rw [hF, one_add_cupF_sq hz, cupF]
  field_simp

theorem cupF_inj {z w : ℂ} (hz : 0 ≤ z.im) (hw : 0 ≤ w.im) (h : cupF z = cupF w) : z = w := by
  rw [← hF_cupF hz, ← hF_cupF hw, h]

theorem cupF_ne_I {z : ℂ} (hz : 0 ≤ z.im) : cupF z ≠ I := by
  intro h
  refine one_add_cupF_sq_ne hz ?_
  rw [h, Complex.I_sq]
  ring

/-- The unit half-disc. -/
def HD : Set ℂ := {c | ‖c‖ < 1 ∧ 0 < c.im}

theorem cupF_mem_HD {z : ℂ} (hz : 0 < z.im) : cupF z ∈ HD := ⟨cupF_norm_lt hz, cupF_im_pos hz⟩

theorem one_add_sq_ne {c : ℂ} (hc : ‖c‖ < 1) : 1 + c ^ 2 ≠ 0 := by
  intro h
  have e : c ^ 2 = -1 := by linear_combination h
  have h1 := congrArg norm e
  rw [norm_pow, norm_neg, norm_one] at h1
  nlinarith [norm_nonneg c]

theorem hF_im_pos {c : ℂ} (hc : c ∈ HD) : 0 < (hF c).im := by
  have hD : 0 < Complex.normSq (1 + c ^ 2) := Complex.normSq_pos.2 (one_add_sq_ne hc.1)
  have h1 : c.re ^ 2 + c.im ^ 2 < 1 := by
    have h : ‖c‖ ^ 2 < 1 := by nlinarith [norm_nonneg c, hc.1]
    rw [Complex.sq_norm, Complex.normSq_apply] at h
    nlinarith
  rw [hF, Complex.div_im, div_sub_div_same]
  refine div_pos ?_ hD
  have e : (2 * c).im * (1 + c ^ 2).re - (2 * c).re * (1 + c ^ 2).im
      = 2 * c.im * (1 - (c.re ^ 2 + c.im ^ 2)) := by
    simp only [sq, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.one_re,
      Complex.one_im, Complex.re_ofNat, Complex.im_ofNat]
    ring
  rw [e]
  exact mul_pos (mul_pos two_pos hc.2) (by linarith)

theorem cupF_hF {c : ℂ} (hc : c ∈ HD) : cupF (hF c) = c := by
  have hz := hF_im_pos hc
  have hne := one_add_sq_ne hc.1
  set w := I * ((1 - c ^ 2) / (1 + c ^ 2)) with hw
  have hw0 : 0 < w.im := by
    have hre : 0 < ((1 - c ^ 2) / (1 + c ^ 2)).re := by
      rw [Complex.div_re, ← add_div]
      refine div_pos ?_ (Complex.normSq_pos.2 hne)
      have h : ‖c ^ 2‖ < 1 := by
        rw [norm_pow]; nlinarith [norm_nonneg c, hc.1]
      have h' : ‖c ^ 2‖ ^ 2 < 1 := by nlinarith [norm_nonneg (c ^ 2)]
      rw [Complex.sq_norm, Complex.normSq_apply] at h'
      simp only [Complex.sub_re, Complex.add_re, Complex.sub_im, Complex.add_im, Complex.one_re,
        Complex.one_im]
      nlinarith
    rw [hw, Complex.mul_im, Complex.I_re, Complex.I_im, zero_mul, one_mul, zero_add]
    exact hre
  have hsq : cupW (hF c) ^ 2 = w ^ 2 := by
    rw [cupW_sq hz.le, hw, hF]
    field_simp
    rw [Complex.I_sq]
    ring
  have heq : cupW (hF c) = w := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 hsq with h | h
    · exact h
    · have h1 := cupW_im (hF c)
      rw [h, Complex.neg_im] at h1
      linarith
  have hD : cupDen (hF c) = 2 / (1 + c ^ 2) := by
    rw [cupDen, heq, hw]
    field_simp
    rw [Complex.I_sq]
    ring
  rw [cupF, hD, hF]
  field_simp

theorem upSqrt_deriv {u : ℂ} (hu : 0 < u.im) : HasDerivAt upSqrt (2 * upSqrt u)⁻¹ u := by
  have h0 : upSqrt u ≠ 0 := by
    intro h
    have h1 := upSqrt_sq hu.le
    rw [h] at h1
    rw [← h1] at hu
    simp at hu
  refine HasDerivAt.of_local_left_inverse (f := fun w : ℂ => w ^ 2) upSqrt_cont.continuousAt
    ?_ (mul_ne_zero two_ne_zero h0) ?_
  · simpa using hasDerivAt_pow 2 (upSqrt u)
  · filter_upwards [(isOpen_lt continuous_const Complex.continuous_im).mem_nhds hu] with v hv
    exact upSqrt_sq hv.le

theorem cupF_diff : DifferentiableOn ℂ cupF {z : ℂ | 0 < z.im} := by
  intro z hz
  have h1 : DifferentiableAt ℂ upSqrt (z - 1) :=
    (upSqrt_deriv (by simpa using hz)).differentiableAt
  have h2 : DifferentiableAt ℂ upSqrt (z + 1) :=
    (upSqrt_deriv (by simpa using hz)).differentiableAt
  have hw : DifferentiableAt ℂ cupW z :=
    (h1.comp z (differentiableAt_id.sub_const 1)).mul
      (h2.comp z (differentiableAt_id.add_const 1))
  exact (differentiableAt_id.div ((differentiableAt_const _).sub
    ((differentiableAt_const _).mul hw)) (cupDen_ne z)).differentiableWithinAt

/-! ## The limit at the pole -/

theorem cupF_sub_I {z : ℂ} (hz : 0 ≤ z.im) (hz3 : 3 ≤ ‖z‖) : ‖cupF z - I‖ ≤ 4 / ‖z‖ := by
  have hz0 : 0 < ‖z‖ := by linarith
  have hD := cupDen_ne z
  have hsq := cupW_sq hz
  have h1 : (z - cupW z) * (z + cupW z) = 1 := by linear_combination -hsq
  have h2 : ‖z‖ ≤ ‖z + cupW z‖ := by
    have h : ‖z‖ ^ 2 ≤ ‖z + cupW z‖ ^ 2 := by
      rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply,
        Complex.add_re, Complex.add_im]
      nlinarith [cupW_sign hz, mul_nonneg hz (cupW_im z), mul_self_nonneg (cupW z).re,
        mul_self_nonneg (cupW z).im]
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 h
  have h3 : ‖z - cupW z‖ ≤ 1 / ‖z‖ := by
    have h := congrArg norm h1
    rw [norm_mul, norm_one] at h
    rw [le_div_iff₀ hz0]
    calc ‖z - cupW z‖ * ‖z‖ ≤ ‖z - cupW z‖ * ‖z + cupW z‖ :=
          mul_le_mul_of_nonneg_left h2 (norm_nonneg _)
      _ = 1 := h
  have h4 : 1 / ‖z‖ ≤ 1 / 3 := by
    exact one_div_le_one_div_of_le (by norm_num) hz3
  have h5 : ‖z‖ - 1 / 3 ≤ ‖cupW z‖ := by
    have h := norm_le_norm_add_norm_sub' z (cupW z)
    linarith
  have h6 : ‖cupW z‖ - 1 ≤ ‖cupDen z‖ := by
    have h := norm_sub_norm_le (I * cupW z) 1
    rw [norm_mul, Complex.norm_I, one_mul, norm_one, norm_sub_rev] at h
    exact h
  have h7 : ‖z‖ / 2 ≤ ‖cupDen z‖ + ‖z‖ / 2 - (‖z‖ - 4 / 3) := by linarith
  have h8 : ‖z‖ / 2 ≤ ‖cupDen z‖ + 0 := by
    have h9 : ‖z‖ - 4 / 3 ≤ ‖cupDen z‖ := by linarith
    linarith
  have e : cupF z - I = (z - cupW z - I) / cupDen z := by
    rw [cupF]
    field_simp
    rw [cupDen]
    linear_combination (cupW z) * Complex.I_sq
  rw [e, norm_div, div_le_div_iff₀ (norm_pos_iff.2 hD) hz0]
  have h10 : ‖z - cupW z - I‖ ≤ 1 / 3 + 1 := by
    refine (norm_sub_le _ _).trans ?_
    rw [Complex.norm_I]
    linarith
  nlinarith

/-! ## The map of the sphere -/

/-- The half-plane onto the unit half-disc: `0, ±1` stay, the pole goes to `i`. -/
def cup : SphereMap := fun p => p.elim (pt I) fun z => pt (cupF z)

@[simp] theorem cup_pt (z : ℂ) : cup (pt z) = pt (cupF z) := rfl
@[simp] theorem cup_pole : cup pole = pt I := rfl

/-- The inverse map on the sphere. -/
def cupBack : SphereMap := atInfinity hF

@[simp] theorem cupBack_pt (z : ℂ) : cupBack (pt z) = pt (hF z) := rfl

theorem pt_inj : Function.Injective pt := OnePoint.coe_injective
theorem pt_cont : Continuous pt := OnePoint.continuous_coe
theorem pt_ne_pole (z : ℂ) : pt z ≠ pole := OnePoint.coe_ne_infty z

theorem half_eq : half = pt '' {z : ℂ | 0 < z.im} := rfl

theorem mem_half {z : ℂ} : pt z ∈ half ↔ 0 < z.im := by
  rw [half_eq, pt_inj.mem_set_image]; rfl

theorem pole_notMem_half : pole ∉ half := by
  rintro ⟨z, -, h⟩
  exact pt_ne_pole z h

/-- The closed half-plane on the sphere. -/
theorem closure_half_cases {p : Sph} (hp : p ∈ closure half) :
    p = pole ∨ ∃ z : ℂ, 0 ≤ z.im ∧ p = pt z := by
  induction p using OnePoint.rec with
  | infty => exact Or.inl rfl
  | coe z =>
    refine Or.inr ⟨z, ?_, rfl⟩
    exact N1_1.mem_closure_half hp

theorem mem_closure_pt {z : ℂ} : pt z ∈ closure half ↔ 0 ≤ z.im :=
  ⟨fun h => N1_1.mem_closure_half h, N4_5.pt_mem_closure_half⟩

theorem cup_cont : ContinuousOn cup (closure half) := by
  intro p hp
  rcases closure_half_cases hp with rfl | ⟨z, hz, rfl⟩
  swap
  · refine ContinuousAt.continuousWithinAt ?_
    show ContinuousAt cup ((z : ℂ) : OnePoint ℂ)
    rw [OnePoint.continuousAt_coe]
    exact (pt_cont.comp cupF_cont).continuousAt
  have h1 : Tendsto cup (𝓝[closure half] pole) (𝓝 (pt I)) := by
    intro U hU
    have hU' : pt ⁻¹' U ∈ 𝓝 I := pt_cont.continuousAt hU
    obtain ⟨ε, hε, hsub⟩ := Metric.mem_nhds_iff.1 hU'
    set R := max 3 (4 / ε + 1) with hR
    have hK : ((pt '' closedBall (0 : ℂ) R)ᶜ) ∈ 𝓝 pole := by
      have hc : IsClosed (pt '' closedBall (0 : ℂ) R) :=
        ((isCompact_closedBall _ _).image pt_cont).isClosed
      refine hc.isOpen_compl.mem_nhds ?_
      rintro ⟨z, -, h⟩
      exact pt_ne_pole z h
    rw [mem_map]
    filter_upwards [nhdsWithin_le_nhds hK, self_mem_nhdsWithin] with q hq hqc
    rcases closure_half_cases hqc with rfl | ⟨z, hz, rfl⟩
    · have h0 : pt I ∈ U := mem_of_mem_nhds hU
      exact h0
    have hzR : R < ‖z‖ := by
      by_contra h
      exact hq ⟨z, mem_closedBall_zero_iff.2 (not_lt.1 h), rfl⟩
    have h3 : 3 ≤ ‖z‖ := (le_max_left _ _).trans hzR.le
    have hz0 : 0 < ‖z‖ := by linarith
    refine hsub (show cupF z ∈ ball I ε from ?_)
    rw [mem_ball, dist_eq_norm]
    refine (cupF_sub_I hz h3).trans_lt ?_
    rw [div_lt_iff₀ hz0]
    have h4 : 4 / ε < ‖z‖ := by linarith [le_max_right 3 (4 / ε + 1)]
    rw [div_lt_iff₀ hε] at h4
    linarith
  exact h1

theorem cup_inj : InjOn cup (closure half) := by
  intro p hp q hq h
  rcases closure_half_cases hp with rfl | ⟨z, hz, rfl⟩ <;>
    rcases closure_half_cases hq with rfl | ⟨w, hw, rfl⟩
  · rfl
  · exact absurd (pt_inj h).symm (cupF_ne_I hw)
  · exact absurd (pt_inj h) (cupF_ne_I hz)
  · rw [cupF_inj hz hw (pt_inj h)]

end IGBlueprint.Lib.N11_4
