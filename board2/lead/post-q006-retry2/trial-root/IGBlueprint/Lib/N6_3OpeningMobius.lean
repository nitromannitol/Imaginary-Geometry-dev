import IGBlueprint.Lib.N6_3Match
import IGBlueprint.Lib.N5_2L
import IGBlueprint.Lib.N5_3LiftDivide
import IGBlueprint.Lib.N4_5X
import IGBlueprint.Lib.N17_2Raw

/-! The inverse of a translated terminal chart is a globally continuous
Möbius map. On a sufficiently small closed cap its derivative has the
real-normalized argument lift. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Complex
open scoped Real

namespace IGBlueprint.Lib.N6_3OpeningMobius

open N6_3Nest

def ψ (y : ℝ) : SphereMap := N6_3.conjX (translate (y : ℂ))

theorem continuous_ψ (y : ℝ) : Continuous (ψ y) :=
  N6_3.continuous_conjX (N5_2.continuous_translate _)

theorem translate_cancel (a : ℂ) (p : Sph) : translate (-a) (translate a p)=p := by
  induction p using OnePoint.rec with
  | infty => rfl
  | coe z =>
    change pt (z+a+-a)=pt z
    rw [add_neg_cancel_right]

theorem ψ_cancel (y : ℝ) (p : Sph) : ψ (-y) (ψ y p)=p := by
  change exchange (translate ((-y : ℝ) : ℂ)
    (exchange (exchange (translate (y : ℂ) (exchange p)))))=p
  rw [N3_2.exchange_exchange,Complex.ofReal_neg,translate_cancel,N3_2.exchange_exchange]

theorem injective_ψ (y : ℝ) : Function.Injective (ψ y) :=
  (show Function.LeftInverse (ψ (-y)) (ψ y) from ψ_cancel y).injective

theorem ψ_zero (y : ℝ) : ψ y (pt 0)=pt 0 := by
  change exchange (translate (y : ℂ) (exchange (pt 0)))=pt 0
  rw [N6_3.exchange_zero]
  exact N6_3.exchange_pole

theorem ψ_half (y : ℝ) : MapsTo (ψ y) half half :=
  N17_2Raw.mapsTo_exchange_half.comp ((N5_2L.translate_half (a:=(y:ℂ)) (by simp)).comp
    N17_2Raw.mapsTo_exchange_half)

theorem ψ_closure (y : ℝ) : MapsTo (ψ y) (closure half) (closure half) :=
  (ψ_half y).closure (continuous_ψ y)

def denom (y : ℝ) (z : ℂ) : ℂ := 1+(y:ℂ)*z

theorem ψ_neg_pt {y : ℝ} {z : ℂ} (hz : denom y z≠0) :
    ψ (-y) (pt z)=pt (z/denom y z) := by
  by_cases h0 : z=0
  · subst z
    rw [ψ_zero,zero_div]
  change exchange (translate ((-y:ℝ):ℂ) (exchange (pt z)))=pt (z/denom y z)
  rw [N6_3.exchange_pt h0]
  change exchange (pt (-z⁻¹+((-y:ℝ):ℂ)))=pt (z/denom y z)
  have hE : -z⁻¹+((-y:ℝ):ℂ) = -denom y z / z := by
    simp only [Complex.ofReal_neg,denom]
    field_simp
    ring
  rw [hE,N6_3.exchange_pt (div_ne_zero (neg_ne_zero.mpr hz) h0)]
  congr 1
  field_simp

theorem localCoord_ψ_neg {y : ℝ} {z : ℂ} (hz : denom y z≠0) :
    localCoord (ψ (-y)) z=z/denom y z := by
  change value (ψ (-y) (pt z))=_
  rw [ψ_neg_pt hz]
  rfl

theorem continuous_denom (y : ℝ) : Continuous (denom y) :=
  continuous_const.add (continuous_const.mul continuous_id)

theorem hasDerivAt_localCoord {y : ℝ} {z : ℂ} (hz : denom y z≠0) :
    HasDerivAt (localCoord (ψ (-y))) (1/(denom y z)^2) z := by
  have hd : HasDerivAt (denom y) (y:ℂ) z := by
    have hd0 : HasDerivAt (fun w : ℂ => (y:ℂ)*w) (y:ℂ) z := by
      simpa only [mul_one] using ((hasDerivAt_id z).const_mul (y:ℂ))
    exact hd0.const_add 1
  have hh := (hasDerivAt_id z).div hd hz
  have h' : HasDerivAt (fun w=>w/denom y w) (1/(denom y z)^2) z := by
    refine hh.congr_deriv ?_
    simp only [denom,id_eq]
    ring
  apply h'.congr_of_eventuallyEq
  filter_upwards [(isOpen_ne_fun (continuous_denom y) continuous_const).mem_nhds hz] with w hw
  exact localCoord_ψ_neg hw

def argument (y : ℝ) (z : ℂ) : ℝ := -2*Complex.arg (denom y z)

theorem continuousAt_argument {y : ℝ} {z : ℂ} (hz : 0<(denom y z).re) : ContinuousAt (argument y) z :=
  continuousAt_const.mul ((Complex.continuousAt_arg (Or.inl hz)).comp (continuous_denom y).continuousAt)

theorem denom_pos_ne {y : ℝ} {z : ℂ} (hz : 0<(denom y z).re) : denom y z≠0 := by
  intro he
  rw [he,Complex.zero_re] at hz
  exact lt_irrefl _ hz

theorem argOf_deriv {y : ℝ} {z : ℂ} (hz : 0<(denom y z).re) :
    ArgOf (argument y z) (deriv (localCoord (ψ (-y))) z) := by
  rw [(hasDerivAt_localCoord (denom_pos_ne hz)).deriv]
  have hA := N4_2.argOf_arg (denom_pos_ne hz)
  have hS := N4_5X.argOf_mul hA hA
  have h := N5_3LiftDivide.argOf_quotient (N4_5X.argOf_pos (show (0:ℝ)<1 by norm_num)) hS
  convert h using 1 <;> simp [argument,pow_two] <;> ring

theorem denom_re_positive {y R : ℝ} (hR : |y| * R<1) {z : ℂ} (hz : ‖z‖≤R) :
    0<(denom y z).re := by
  have hmul : |y*z.re| ≤ |y| * R := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left ((Complex.abs_re_le_norm z).trans hz) (abs_nonneg _)
  simp only [denom,Complex.add_re,Complex.one_re,Complex.mul_re,Complex.ofReal_re,
    Complex.ofReal_im,zero_mul,sub_zero]
  linarith [neg_abs_le (y*z.re)]

theorem real_formula {y x : ℝ} (h : 0<1+y*x) :
    ψ (-y) (realPt x)=realPt (x/(1+y*x)) := by
  have he : denom y (x:ℂ)=((1+y*x:ℝ):ℂ) := by simp [denom]
  have hn : denom y (x:ℂ)≠0 := by rw [he]; exact_mod_cast h.ne'
  change ψ (-y) (pt (x:ℂ))=pt ((x/(1+y*x):ℝ):ℂ)
  rw [ψ_neg_pt hn,he,Complex.ofReal_div]

theorem real_argument {y x : ℝ} (h : 0<1+y*x) : argument y (x:ℂ)=0 := by
  have he : denom y (x:ℂ)=((1+y*x:ℝ):ℂ) := by simp [denom]
  rw [argument,he,Complex.arg_ofReal_of_nonneg h.le,mul_zero]

end IGBlueprint.Lib.N6_3OpeningMobius

#print axioms IGBlueprint.Lib.N6_3OpeningMobius.continuous_ψ
#print axioms IGBlueprint.Lib.N6_3OpeningMobius.ψ_cancel
#print axioms IGBlueprint.Lib.N6_3OpeningMobius.injective_ψ
#print axioms IGBlueprint.Lib.N6_3OpeningMobius.ψ_zero
#print axioms IGBlueprint.Lib.N6_3OpeningMobius.ψ_half
#print axioms IGBlueprint.Lib.N6_3OpeningMobius.ψ_closure
#print axioms IGBlueprint.Lib.N6_3OpeningMobius.ψ_neg_pt
#print axioms IGBlueprint.Lib.N6_3OpeningMobius.localCoord_ψ_neg
#print axioms IGBlueprint.Lib.N6_3OpeningMobius.continuous_denom
#print axioms IGBlueprint.Lib.N6_3OpeningMobius.hasDerivAt_localCoord
#print axioms IGBlueprint.Lib.N6_3OpeningMobius.continuousAt_argument
#print axioms IGBlueprint.Lib.N6_3OpeningMobius.denom_pos_ne
#print axioms IGBlueprint.Lib.N6_3OpeningMobius.argOf_deriv
#print axioms IGBlueprint.Lib.N6_3OpeningMobius.denom_re_positive
#print axioms IGBlueprint.Lib.N6_3OpeningMobius.real_formula
#print axioms IGBlueprint.Lib.N6_3OpeningMobius.real_argument
