import IGBlueprint.Lib.P10bChartSmall

/-! # The branch of the turn through a chart

The angle of the normalized quotient of a hull, moved through a chart at the origin, agrees
with the rotation of the chart and of the lift of the collar map. The difference is a multiple
of a full turn; it is evaluated deep inside the disk for a small hull, where every term is
small. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric MeasureTheory
open scoped NNReal Real ComplexConjugate Interval

namespace IGBlueprint.PrintedIV.P10bChart
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N24_3Fin
open IGBlueprint.Lib.N21_3 (chart puncDisc recipChart HConv)

/-- The branch of the logarithm of the normalized derivative. -/
def lL (K : Set ℂ) (w : ℂ) : ℂ := logD (denL K) w

theorem turnD_eq (K : Set ℂ) (w : ℂ) : turnD K w = (lL K w).im - 2 * (qq K w).im := rfl

theorem punc_of_S {h : ℝ} {ζ : ℂ} (hζ : ζ ∈ S h) : E ζ ∈ (puncDisc : Set ℂ) := Col_sub (E_mem hζ)

theorem ball_of_punc {w : ℂ} (hw : w ∈ (puncDisc : Set ℂ)) : w ∈ ball (0 : ℂ) 1 :=
  mem_ball_zero_iff.2 (mem_punc.1 hw).1

theorem int_of_exp_eq_real {X : ℂ} {t : ℝ} (ht : 0 < t) (h : Complex.exp X = t) :
    X.re = Real.log t ∧ ∃ n : ℤ, X.im = n * (2 * π) := by
  have h1 : Complex.exp X = Complex.exp (Real.log t) := by
    rw [h,← Complex.ofReal_exp,Real.exp_log ht]
  obtain ⟨n,hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 h1
  have h2 := congrArg Complex.re hn
  have h3 := congrArg Complex.im hn
  simp at h2 h3
  exact ⟨h2,n,h3⟩

section
variable {U V : Set ℂ} {f g : ℂ → ℂ} {a ℓ : ℂ → ℝ} (c : Ch U V f g a)
  (hℓa : ∀ w ∈ V, ArgOf (ℓ w) (dslope g 0 w))
include c

/-- The data at a point of the disk whose image lies in the domain of the chart. -/
theorem point_data {K : Set ℂ} (hK : Hull K) (hKU : K ⊆ U) {x : ℂ} (hx : x ∈ (puncDisc : Set ℂ))
    (hz : F K x ∈ U) :
    f (F K x) ∈ ext (f '' K) ∧ LL f K x ∈ (puncDisc : Set ℂ) ∧ F (f '' K) (LL f K x) = f (F K x) ∧
      F K x ≠ 0 ∧ f (F K x) ≠ 0 := by
  have h1 : f (F K x) ∈ ext (f '' K) := (c.ext_iff hK hKU hz).2 (hK.F_mem hx)
  have h2 := c.hull hK hKU
  refine ⟨h1,h2.J_mem h1,h2.F_J h1,hK.F_ne hx,fun h0 => ?_⟩
  have h3 := c.gf hz
  rw [h0,c.g0] at h3
  exact hK.F_ne hx h3.symm

/-- The chain rule for the collar map. -/
theorem chain {K : Set ℂ} (hK : Hull K) (hKU : K ⊆ U) {x : ℂ} (hx : x ∈ (puncDisc : Set ℂ))
    (hz : F K x ∈ U) :
    HasDerivAt (LL f K) (deriv (LL f K) x) x ∧
      deriv (F (f '' K)) (LL f K x) * deriv (LL f K) x = deriv f (F K x) * deriv (F K) x ∧
      deriv (LL f K) x ≠ 0 := by
  obtain ⟨h1,h2,h3,h4,h5⟩ := point_data c hK hKU hx hz
  have h6 := c.hull hK hKU
  have hF : HasDerivAt (F K) (deriv (F K) x) x :=
    (hK.F_diff.differentiableAt (N21_3.isOpen_puncDisc.mem_nhds hx)).hasDerivAt
  have hf := c.fderiv hz
  have hJ : DifferentiableAt ℂ (J (f '' K)) (f (F K x)) :=
    h6.J_diff.differentiableAt (h6.isOpen_ext.mem_nhds h1)
  have hLL : DifferentiableAt ℂ (LL f K) x := hJ.comp x (hf.differentiableAt.comp x hF.differentiableAt)
  have hF' : HasDerivAt (F (f '' K)) (deriv (F (f '' K)) (LL f K x)) (LL f K x) :=
    (h6.F_diff.differentiableAt (N21_3.isOpen_puncDisc.mem_nhds h2)).hasDerivAt
  have he : (fun w => F (f '' K) (LL f K w)) =ᶠ[𝓝 x] fun w => f (F K w) := by
    have hU : ∀ᶠ w in 𝓝 x, F K w ∈ U := hF.continuousAt.preimage_mem_nhds (c.oU.mem_nhds hz)
    filter_upwards [hU,N21_3.isOpen_puncDisc.mem_nhds hx] with w hw1 hw2
    exact (point_data c hK hKU hw2 hw1).2.2.1
  have h7 := hF'.comp x hLL.hasDerivAt
  have h8 := (hf.comp x hF).congr_of_eventuallyEq he
  have h9 := h7.unique h8
  refine ⟨hLL.hasDerivAt,h9,fun h0 => ?_⟩
  rw [h0,mul_zero] at h9
  have h10 := c.deriv_mul hz
  have h11 : deriv f (F K x) ≠ 0 := fun h => by simp [h] at h10
  exact mul_ne_zero h11 (hK.deriv_F_ne hx) h9.symm

include hℓa

/-- The identity of the angles at one point. -/
theorem theta_int {K : Set ℂ} (hK : Hull K) (hKU : K ⊆ U) {x : ℂ} (hx : x ∈ (puncDisc : Set ℂ))
    (hz : F K x ∈ U) {A : ℂ} (hA : Complex.exp A = x * deriv (LL f K) x / LL f K x) :
    ∃ n : ℤ, (lL K x - qq K x).im - (lL (f '' K) (LL f K x) - qq (f '' K) (LL f K x)).im +
      ℓ (f (F K x)) - a (f (F K x)) - A.im = n * (2 * π) := by
  obtain ⟨h1,h2,h3,h4,h5⟩ := point_data c hK hKU hx hz
  obtain ⟨_,hc,hne⟩ := chain c hK hKU hx hz
  have h6 := c.hull hK hKU
  have hfV : f (F K x) ∈ V := c.fmem hz
  have key : ∀ (M : Set ℂ) (hM : Hull M) (w : ℂ), w ∈ (puncDisc : Set ℂ) →
      Complex.exp (lL M w - qq M w) = -(w * deriv (F M) w) / F M w := by
    intro M hM w hw
    have hw0 : w ≠ 0 := (mem_punc.1 hw).2
    have hwb := ball_of_punc hw
    have e1 : Complex.exp (lL M w) = denL M w := (logD_spec hM.denL_props).2.2 w hwb
    have e2 : Complex.exp (qq M w) = denQ M w := (logD_spec hM.denQ_props).2.2 w hwb
    have hRe : R M =ᶠ[𝓝 w] fun v => (F M v)⁻¹ := by
      filter_upwards [N21_3.isOpen_puncDisc.mem_nhds hw] with v hv using hM.R_eq hv
    have hFd : HasDerivAt (F M) (deriv (F M) w) w :=
      (hM.F_diff.differentiableAt (N21_3.isOpen_puncDisc.mem_nhds hw)).hasDerivAt
    have hd : deriv (R M) w = -deriv (F M) w / F M w ^ 2 := by
      rw [hRe.deriv_eq]; exact (hFd.inv (hM.F_ne hw)).deriv
    have e3 : denQ M w = (Real.exp (capOf M) : ℂ) * ((F M w)⁻¹ / w) := by
      rw [denQ,dslope_of_ne _ hw0,slope_def_field,hM.R_zero,sub_zero,sub_zero,hM.R_eq hw]
    have e4 : denL M w = (Real.exp (capOf M) : ℂ) * (-deriv (F M) w / F M w ^ 2) := by rw [denL,hd]
    have hE : (Real.exp (capOf M) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (Real.exp_pos _).ne'
    have hFn := hM.F_ne hw
    rw [Complex.exp_sub,e1,e2,e3,e4]
    field_simp
  have k1 := key K hK x hx
  have k2 := key (f '' K) h6 _ h2
  rw [h3] at k2
  have hg : HasDerivAt g (deriv g (f (F K x))) (f (F K x)) := c.gderiv hfV
  obtain ⟨hg0,hge⟩ := c.arg _ hfV
  obtain ⟨hd0,hde⟩ := hℓa _ hfV
  have hdq : dslope g 0 (f (F K x)) = F K x / f (F K x) := by
    rw [dslope_of_ne _ h5,slope_def_field,c.g0,sub_zero,sub_zero,c.gf hz]
  have hdm := c.deriv_mul hz
  have hf0 : deriv f (F K x) ≠ 0 := fun h => by simp [h] at hdm
  have hrd : (0 : ℝ) < ‖deriv g (f (F K x))‖ := norm_pos_iff.2 hg0
  have hrq : (0 : ℝ) < ‖dslope g 0 (f (F K x))‖ := norm_pos_iff.2 hd0
  have hX : Complex.exp ((lL K x - qq K x) - (lL (f '' K) (LL f K x) - qq (f '' K) (LL f K x)) +
      (ℓ (f (F K x)) : ℂ) * Complex.I - (a (f (F K x)) : ℂ) * Complex.I - A) =
      ((‖deriv g (f (F K x))‖ / ‖dslope g 0 (f (F K x))‖ : ℝ) : ℂ) := by
    have hE1 : Complex.exp ((ℓ (f (F K x)) : ℂ) * Complex.I) =
        dslope g 0 (f (F K x)) / (‖dslope g 0 (f (F K x))‖ : ℂ) := by
      rw [eq_div_iff (Complex.ofReal_ne_zero.2 hrq.ne'),mul_comm]; exact hde.symm
    have hE2 : Complex.exp ((a (f (F K x)) : ℂ) * Complex.I) =
        deriv g (f (F K x)) / (‖deriv g (f (F K x))‖ : ℂ) := by
      rw [eq_div_iff (Complex.ofReal_ne_zero.2 hrd.ne'),mul_comm]; exact hge.symm
    rw [Complex.exp_sub,Complex.exp_sub,Complex.exp_add,Complex.exp_sub,k1,k2,hE1,hE2,hA]
    have hy0 : LL f K x ≠ 0 := (mem_punc.1 h2).2
    have hx0 : x ≠ 0 := (mem_punc.1 hx).2
    have hF' : deriv (F (f '' K)) (LL f K x) = deriv f (F K x) * deriv (F K) x / deriv (LL f K) x :=
      (eq_div_iff hne).2 hc
    have hg' : deriv g (f (F K x)) = (deriv f (F K x))⁻¹ := eq_inv_of_mul_eq_one_left hdm
    have hrd' : (‖deriv g (f (F K x))‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hrd.ne'
    have hrq' : (‖dslope g 0 (f (F K x))‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hrq.ne'
    have hdF := hK.deriv_F_ne hx
    rw [Complex.ofReal_div]
    generalize (‖deriv g (f (F K x))‖ : ℂ) = r at hrd' ⊢
    generalize (‖dslope g 0 (f (F K x))‖ : ℂ) = q at hrq' ⊢
    rw [hF',hg',hdq]
    field_simp
  obtain ⟨_,n,hn⟩ := int_of_exp_eq_real (div_pos hrd hrq) hX
  refine ⟨n,?_⟩
  rw [← hn]
  simp

end

end IGBlueprint.PrintedIV.P10bChart
