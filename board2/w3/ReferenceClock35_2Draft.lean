import IGBlueprint.Lib.N35_2ReferenceCollar

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory
open scoped NNReal Real ENNReal

namespace IGBlueprint.Lib.N35_2
open IGBlueprint IGBlueprint.Lib.N20_2

def refScale (S : Angle) (t : ℝ) := Real.exp (-atr S t)
def refZ (S : Angle) (t : ℝ) := Real.cot (S t.toNNReal/2)
def refRate (S : Angle) (t : ℝ) := refScale S t^2/(4*Real.sin (S t.toNNReal/2)^4)
def refCenter (S : Angle) (t : ℝ) :=
  -(∫ u in (0:ℝ)..t, refScale S u*refZ S u/(2*Real.sin (S u.toNNReal/2)^2))
def refDriver (S : Angle) (t : ℝ) := refScale S t*refZ S t+refCenter S t
def refClock (S : Angle) (t : ℝ) := ∫ u in (0:ℝ)..t, refRate S u

theorem ref_atr_ge_half {S : Angle} (hS : Continuous S)
    (hI : ∀ t, S t ∈ Ioo 0 (2*π)) {t : ℝ} (ht : 0 ≤ t) :
    t/2 ≤ atr S t := by
  have hsin : ∀ u : ℝ, 0 < Real.sin (S u.toNNReal/2) := fun u =>
    Real.sin_pos_of_pos_of_lt_pi (by linarith [(hI u.toNNReal).1]) (by linarith [(hI u.toNNReal).2])
  have hi : Continuous (fun u : ℝ => 1/(2*Real.sin (S u.toNNReal/2)^2)) := by
    apply continuous_const.div ((continuous_const.mul (Real.continuous_sin.comp ((hS.comp continuous_real_toNNReal).div_const 2)).pow 2))
    intro u
    exact (mul_pos (by norm_num) (pow_pos (hsin u) 2)).ne'
  have h := intervalIntegral.integral_mono_on ht intervalIntegrable_const (hi.intervalIntegrable _ _)
    (fun u _ => by
      apply (le_div_iff₀ (mul_pos (by norm_num : (0:ℝ)<2) (pow_pos (hsin u) 2))).2
      nlinarith [Real.sin_le_one (S u.toNNReal/2),hsin u])
  rw [intervalIntegral.integral_const,sub_zero,smul_eq_mul] at h
  simpa [atr,div_eq_mul_inv] using h

/-- A small collar exponent yields uniform bounds on the full chordal
clock and the driving coordinate, directly from the angular gap. -/
theorem reference_clock_bounded {S : Angle} (hS : Continuous S)
    (hI : ∀ t, S t ∈ Ioo 0 (2*π)) {c : ℝ} (hc : 0 < c)
    (hcol : ∀ t : ℝ≥0, c ≤ Real.sin (S t/2)*Real.exp ((1/8:ℝ)*atr S t)) :
    ∀ t : ℝ, 0 ≤ t → |refDriver S t| ≤ c⁻¹+2/c^3 ∧ 0 ≤ refClock S t ∧ refClock S t ≤ c⁻¹^4 := by
  have hsin (u : ℝ) : 0 < Real.sin (S u.toNNReal/2) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith [(hI u.toNNReal).1]) (by linarith [(hI u.toNNReal).2])
  have hsc : Continuous (fun u : ℝ => Real.sin (S u.toNNReal/2)) :=
    Real.continuous_sin.comp ((hS.comp continuous_real_toNNReal).div_const 2)
  have hAcont : Continuous (atr S) := intervalIntegral.continuous_primitive
    (fun t => ((continuous_const.div (continuous_const.mul (hsc.pow 2))
      (fun u => (mul_pos (by norm_num : (0:ℝ)<2) (pow_pos (hsin u) 2)).ne'))).intervalIntegrable _ _) 0
  have hscalecont : Continuous (refScale S) := hAcont.neg.exp
  have hZcont : Continuous (refZ S) := by
    unfold refZ
    rw [show (fun t : ℝ => Real.cot (S t.toNNReal/2)) = fun t => Real.cos (S t.toNNReal/2)/Real.sin (S t.toNNReal/2) from funext fun t => Real.cot_eq_cos_div_sin _]
    exact (Real.continuous_cos.comp ((hS.comp continuous_real_toNNReal).div_const 2)).div hsc (fun u => (hsin u).ne')
  have hratecont : Continuous (refRate S) :=
    (hscalecont.pow 2).div (continuous_const.mul (hsc.pow 4))
      (fun u => (mul_pos (by norm_num : (0:ℝ)<4) (pow_pos (hsin u) 4)).ne')
  have hcentercont : Continuous (fun u : ℝ => refScale S u*refZ S u/(2*Real.sin (S u.toNNReal/2)^2)) :=
    (hscalecont.mul hZcont).div (continuous_const.mul (hsc.pow 2))
      (fun u => (mul_pos (by norm_num : (0:ℝ)<2) (pow_pos (hsin u) 2)).ne')
  have hcsc (u : ℝ) (hu : 0 ≤ u) : (Real.sin (S u.toNNReal/2))⁻¹ ≤ c⁻¹*Real.exp (atr S u/8) := by
    have h := hcol u.toNNReal
    rw [Real.coe_toNNReal _ hu] at h
    rw [inv_eq_one_div,inv_eq_one_div,one_div_mul_eq_div,div_le_div_iff₀ (hsin u) hc]
    simpa [div_eq_mul_inv,mul_comm] using h
  have hAbsZ (u : ℝ) : |refZ S u| ≤ (Real.sin (S u.toNNReal/2))⁻¹ := by
    unfold refZ
    rw [Real.cot_eq_cos_div_sin,abs_div,abs_of_pos (hsin u),inv_eq_one_div]
    exact div_le_div_of_nonneg_right (Real.abs_cos_le_one _) (hsin u).le
  have hAZ (u : ℝ) (hu : 0 ≤ u) : |refScale S u*refZ S u| ≤ c⁻¹ := by
    have h := ref_atr_ge_half hS hI hu
    rw [abs_mul,abs_of_pos (Real.exp_pos _)]
    calc _ ≤ Real.exp (-atr S u)*(c⁻¹*Real.exp (atr S u/8)) :=
          mul_le_mul_of_nonneg_left ((hAbsZ u).trans (hcsc u hu)) (Real.exp_pos _).le
      _ = c⁻¹*Real.exp (-(7/8)*atr S u) := by rw [←mul_assoc,mul_comm (Real.exp _) (c⁻¹),mul_assoc,←Real.exp_add]; congr 1; ring
      _ ≤ c⁻¹*1 := mul_le_mul_of_nonneg_left (Real.exp_le_one_iff.2 (by linarith)) (inv_nonneg.2 hc.le)
      _ = _ := mul_one _
  have hcenter (u : ℝ) (hu : 0 ≤ u) :
      ‖refScale S u*refZ S u/(2*Real.sin (S u.toNNReal/2)^2)‖ ≤ (c⁻¹)^3/2*Real.exp (-(u/4)) := by
    rw [Real.norm_eq_abs,abs_div,abs_of_pos (mul_pos (by norm_num : (0:ℝ)<2) (pow_pos (hsin u) 2)),abs_mul,abs_of_pos (Real.exp_pos _)]
    have hs0 : 0 ≤ (Real.sin (S u.toNNReal/2))⁻¹ := inv_nonneg.2 (hsin u).le
    have hc0 : 0 ≤ c⁻¹*Real.exp (atr S u/8) := by positivity
    have h1 := (hAbsZ u).trans (hcsc u hu)
    have h2 := pow_le_pow_left₀ hs0 (hcsc u hu) 2
    calc _ = Real.exp (-atr S u)*|refZ S u|*(Real.sin (S u.toNNReal/2))⁻¹^2/2 := by field_simp; ring
      _ ≤ Real.exp (-atr S u)*(c⁻¹*Real.exp (atr S u/8))*(c⁻¹*Real.exp (atr S u/8))^2/2 := by gcongr
      _ = (c⁻¹)^3/2*Real.exp (-(5/8)*atr S u) := by
        rw [mul_pow,←Real.exp_nat_mul]
        ring_nf
        rw [←Real.exp_add,←Real.exp_add]
        ring_nf
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 _) (by positivity)
        linarith [ref_atr_ge_half hS hI hu]
  have hrate (u : ℝ) (hu : 0 ≤ u) : refRate S u ≤ (c⁻¹)^4/4*Real.exp (-(u/2)) := by
    have hs0 : 0 ≤ (Real.sin (S u.toNNReal/2))⁻¹ := inv_nonneg.2 (hsin u).le
    calc _ = Real.exp (-atr S u)^2*(Real.sin (S u.toNNReal/2))⁻¹^4/4 := by unfold refRate refScale; field_simp; ring
      _ ≤ Real.exp (-atr S u)^2*(c⁻¹*Real.exp (atr S u/8))^4/4 := by gcongr; exact hcsc u hu
      _ = (c⁻¹)^4/4*Real.exp (-(3/2)*atr S u) := by
        rw [mul_pow,←Real.exp_nat_mul,←Real.exp_nat_mul]
        ring_nf
        rw [←Real.exp_add]
        ring_nf
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 _) (by positivity)
        linarith [ref_atr_ge_half hS hI hu]
  intro t ht
  have hJ (ν : ℝ) (hν : 0 < ν) : ∫ u in (0:ℝ)..t, Real.exp (-(ν*u/2)) ≤ 2/ν := by
    have hd := integral_exp_le hν t.toNNReal
    rwa [Real.coe_toNNReal _ ht] at hd
  have hC : |refCenter S t| ≤ 2/c^3 := by
    unfold refCenter
    rw [abs_neg,←Real.norm_eq_abs]
    refine (intervalIntegral.norm_integral_le_integral_norm ht).trans ?_
    have hi := intervalIntegral.integral_mono_on ht (hcentercont.norm.intervalIntegrable _ _)
      ((continuous_const.mul ((continuous_id.div_const 4).neg.exp)).intervalIntegrable _ _) (fun u hu => hcenter u hu.1)
    rw [intervalIntegral.integral_const_mul] at hi
    have hj := hJ (1/2) (by norm_num)
    have he : (fun u : ℝ => Real.exp (-(u/4))) = fun u => Real.exp (-((1/2:ℝ)*u/2)) := by funext u; congr 1; ring
    rw [he] at hi
    have hb := hi.trans (mul_le_mul_of_nonneg_left hj (by positivity))
    norm_num at hb
    simpa [div_eq_mul_inv,inv_pow,mul_comm,mul_assoc] using hb
  refine ⟨(abs_add _ _).trans (add_le_add (hAZ t ht) hC),intervalIntegral.integral_nonneg ht (fun _ _ => by unfold refRate; positivity),?_⟩
  have hi := intervalIntegral.integral_mono_on ht (hratecont.intervalIntegrable _ _)
    ((continuous_const.mul ((continuous_id.div_const 2).neg.exp)).intervalIntegrable _ _) (fun u hu => hrate u hu.1)
  rw [intervalIntegral.integral_const_mul] at hi
  have hj := hJ 1 one_pos
  simp only [one_mul,div_one] at hj
  have hh := hi.trans (mul_le_mul_of_nonneg_left hj (by positivity))
  dsimp [refClock]
  nlinarith [pow_nonneg (inv_nonneg.2 hc.le) 4]

end IGBlueprint.Lib.N35_2
