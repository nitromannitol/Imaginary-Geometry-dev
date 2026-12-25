import MoT.S06P6E
import MoT.S06O3C
import MoT.S03F4A
import MoT.S03F3N
import MoT.S03F5C
import MoT.S06P6Def

/-!
# P6, part F: the field in the chart of the hit is read from the data

For a test on the window `V` of `x > -l`: field = radial part + `∑ (ξ_n e^{-n(x+l)} + X_n(x+l)) cos (n y)`. No probability.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S06P6

open Anc6 S03F3 S03F5 Sk06 S03F1

/-- One term of the lateral series. -/
def mTerm (l : ℝ) (n : ℕ) (d : ℝ × HalfPath) (z : ℂ) : ℝ :=
  (d.1 * Real.exp (-(((n + 1 : ℕ) : ℝ) * (z.re + l))) + d.2 (z.re + l).toNNReal) * Real.cos (((n : ℝ) + 1) * z.im)

/-- The lateral part, paired with the test, is `v`. -/
def LatSum {V : Window} (l : ℝ) (d : ModeData) (φ : Test V) (v : ℝ) : Prop := HasSum (fun n : ℕ => ∫ z, mTerm l n (d n) z * φ z) v

theorem mTerm_cont (l : ℝ) (n : ℕ) (d : ℝ × HalfPath) : Continuous (mTerm l n d) := by
  unfold mTerm; fun_prop

theorem slow_of_size {α : ℕ → ℝ} (h : coefSize α ≠ ⊤) : ∃ B : ℝ, 0 ≤ B ∧ ∀ n : ℕ, |α n| ≤ B * ((n + 1 : ℕ) : ℝ) ^ 2 := by
  refine ⟨(coefSize α).toReal, ENNReal.toReal_nonneg, fun n => ?_⟩
  have h1 : ‖α n‖ₑ / ((n + 1 : ℕ) : ℝ≥0∞) ^ 2 ≤ coefSize α := ENNReal.le_tsum (f := fun n : ℕ => ‖α n‖ₑ / ((n + 1 : ℕ) : ℝ≥0∞) ^ 2) n
  have hne : ((n + 1 : ℕ) : ℝ≥0∞) ^ 2 ≠ 0 := by positivity
  have hnt : ((n + 1 : ℕ) : ℝ≥0∞) ^ 2 ≠ ⊤ := ENNReal.pow_ne_top (ENNReal.natCast_ne_top _)
  have h4 := ENNReal.toReal_mono (ENNReal.mul_ne_top h hnt) ((ENNReal.div_le_iff hne hnt).1 h1)
  rwa [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_natCast, toReal_enorm, Real.norm_eq_abs] at h4

theorem test_int {U : Window} (φ : Test U) {f : ℂ → ℝ} (hf : Continuous f) : Integrable fun z => f z * φ z := int_mul φ hf

/-- The part known at the cut, paired term by term. -/
theorem tail_sum {α : ℕ → ℝ} {B : ℝ} (hB : 0 ≤ B) (hα : ∀ n : ℕ, |α n| ≤ B * ((n + 1 : ℕ) : ℝ) ^ 2) (ψ : Test rightStrip) :
    HasSum (fun n : ℕ => ∫ z, α n * Real.exp (-((n + 1 : ℕ) : ℝ) * z.re) * Real.cos (((n + 1 : ℕ) : ℝ) * z.im) * ψ z)
      (∫ z, tailFun α z * ψ z) := by
  obtain ⟨δ, hδ, hl⟩ := S06O3.test_away ψ
  have hTi : Integrable (ψ : ℂ → ℝ) := ψ.continuous.integrable_of_hasCompactSupport ψ.hasCompactSupport
  refine hasSum_integral_of_dominated_convergence (fun n z => bdC B δ n * |ψ z|)
    (fun n => (test_int ψ (f := fun z => α n * Real.exp (-((n + 1 : ℕ) : ℝ) * z.re) * Real.cos (((n + 1 : ℕ) : ℝ) * z.im)) (by fun_prop)).aestronglyMeasurable)
    (fun n => Eventually.of_forall fun z => ?_) (Eventually.of_forall fun z => (bdC_sum B hδ).mul_right _)
    (by simp only [tsum_mul_right]; exact hTi.abs.const_mul _) (Eventually.of_forall fun z => ?_)
  · by_cases hz : ψ z = 0
    · simp [hz]
    · rw [norm_mul, Real.norm_eq_abs (ψ z)]
      exact mul_le_mul_of_nonneg_right (S06O3.ser_term_le hB hα (hl _ hz) n) (abs_nonneg _)
  · by_cases hz : ψ z = 0
    · simp only [hz, mul_zero]; exact hasSum_zero
    · exact ((bdC_sum B hδ).of_norm_bounded fun n => S06O3.ser_term_le hB hα (hl _ hz) n).hasSum.mul_right _

theorem test_mem {V : Window} (φ : Test V) {z : ℂ} (h : φ z ≠ 0) : z ∈ points V := φ.tsupport_subset (subset_tsupport _ h)

/-- **The field beyond the cut, seen from the distance `T = u + l`.** -/
theorem cut_sum {V : Window} {l T : ℝ} {u : ℝ≥0} (hV : points V ⊆ {z | z ∈ stripArea ∧ -l < z.re}) (hT : T = u + l) {m d : ℝ} {α : ℕ → ℝ} {B : ℝ}
    (hB : 0 ≤ B) (hα : ∀ n : ℕ, |α n| ≤ B * ((n + 1 : ℕ) : ℝ) ^ 2) {b : HalfPath} {a : ℕ → HalfPath} {G : Fld rightStrip}
    (h : HalfSeries b a G) (φ : Test V) :
    LatSum l (cutModes α u a) φ (S03F1.comp V (fun z => z + T) (beyond m d α G) φ -
      ∫ z, (m + d * (z.re + T) + b (z.re + T).toNNReal) * φ z) := by
  have hc : Conf (fun z : ℂ => z + T) V rightStrip := by
    refine ⟨by fun_prop, fun z _ w _ hzw => add_right_cancel hzw, fun z hz => ?_⟩
    have h1 := hV hz
    show z + T ∈ points rightStrip
    rw [points_right]
    refine ⟨⟨by simpa using h1.1.1, by simpa using h1.1.2⟩, ?_⟩
    have := h1.2
    simp only [Complex.add_re, Complex.ofReal_re]
    have := u.coe_nonneg; linarith
  obtain ⟨ψ, hψ, he⟩ := push_eval hc φ
  have hi : ∀ g : ℂ → ℝ, ∫ z, g z * ψ z = ∫ z, g (z + T) * φ z := fun g => hψ.integral hc.diff hc.inj hc.maps g
  have loc1 := S06O3.lin_loc m d
  have loc2 : LocallyIntegrableOn (tailFun α) (points rightStrip) := S06O3.ser_loc hB hα
  have e1 : beyond m d α G ψ = G ψ + ((∫ z : ℂ, (m + d * z.re) * ψ z) + ∫ z, tailFun α z * ψ z) := by
    show G ψ + regular rightStrip (fun z => m + d * z.re + tailFun α z) ψ = _
    rw [show regular rightStrip (fun z => m + d * z.re + tailFun α z) ψ = ∫ z, (m + d * z.re + tailFun α z) * ψ z from
      Lib.N25_2.regular_apply (loc1.add loc2) ψ, ← integral_add (S03F4.integrable_mul_test loc1 ψ) (S03F4.integrable_mul_test loc2 ψ)]
    congr 2; funext z; exact add_mul _ _ _
  have cb : Continuous fun z : ℂ => b z.re.toNNReal := by fun_prop
  have e2 : S03F1.comp V (fun z => z + T) (beyond m d α G) φ - ∫ z, (m + d * (z.re + T) + b (z.re + T).toNNReal) * φ z =
      (G ψ - ∫ z, b z.re.toNNReal * ψ z) + ∫ z, tailFun α z * ψ z := by
    have h1 : ∫ z, (m + d * (z.re + T) + b (z.re + T).toNNReal) * φ z = ∫ z : ℂ, (m + d * z.re + b z.re.toNNReal) * ψ z := by
      rw [hi fun z => m + d * z.re + b z.re.toNNReal]; simp
    have h2 : ∫ z : ℂ, (m + d * z.re + b z.re.toNNReal) * ψ z = (∫ z : ℂ, (m + d * z.re) * ψ z) + ∫ z, b z.re.toNNReal * ψ z := by
      rw [← integral_add (test_int ψ (by fun_prop)) (test_int ψ cb)]
      congr 1; funext z; exact add_mul _ _ _
    rw [he, e1, h1, h2]; ring
  unfold LatSum
  rw [e2]
  refine ((h.sum ψ).add (tail_sum hB hα ψ)).congr_fun fun n => ?_
  have c1 : Continuous fun z : ℂ => a n z.re.toNNReal * Real.cos (((n : ℝ) + 1) * z.im) := by fun_prop
  have c2 : Continuous fun z : ℂ => α n * Real.exp (-((n + 1 : ℕ) : ℝ) * z.re) * Real.cos (((n + 1 : ℕ) : ℝ) * z.im) := by fun_prop
  rw [← integral_add (test_int ψ c1) (test_int ψ c2)]
  have e3 : ∀ z, a n z.re.toNNReal * Real.cos (((n : ℝ) + 1) * z.im) * ψ z +
      α n * Real.exp (-((n + 1 : ℕ) : ℝ) * z.re) * Real.cos (((n + 1 : ℕ) : ℝ) * z.im) * ψ z =
      (a n z.re.toNNReal * Real.cos (((n : ℝ) + 1) * z.im) + α n * Real.exp (-((n + 1 : ℕ) : ℝ) * z.re) * Real.cos (((n + 1 : ℕ) : ℝ) * z.im)) * ψ z :=
    fun z => (add_mul _ _ _).symm
  simp only [e3]
  rw [hi fun z => a n z.re.toNNReal * Real.cos (((n : ℝ) + 1) * z.im) + α n * Real.exp (-((n + 1 : ℕ) : ℝ) * z.re) * Real.cos (((n + 1 : ℕ) : ℝ) * z.im)]
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  by_cases hz : φ z = 0
  · simp [hz]
  have hz1 : 0 < z.re + l := by have := (hV (test_mem φ hz)).2; linarith
  simp only
  congr 1
  unfold mTerm cutModes cutMode
  simp only [ContinuousMap.coe_mk, Complex.add_re, Complex.ofReal_re, Complex.add_im, Complex.ofReal_im, add_zero]
  have hs : (z.re + T).toNNReal = u + (z.re + l).toNNReal := by
    refine NNReal.coe_injective ?_
    rw [NNReal.coe_add, Real.coe_toNNReal _ hz1.le, Real.coe_toNNReal _ (by rw [hT]; have := u.coe_nonneg; linarith), hT]; ring
  have hx : Real.exp (-((n + 1 : ℕ) : ℝ) * (z.re + T)) = Real.exp (-(((n + 1 : ℕ) : ℝ) * (u : ℝ))) * Real.exp (-(((n + 1 : ℕ) : ℝ) * (z.re + l))) := by
    rw [← Real.exp_add, hT]; congr 1; ring
  rw [hs, hx, Real.coe_toNNReal _ hz1.le]
  push_cast
  ring

/-- **The stationary lateral field, seen from the section `-l`.** -/
theorem stat_sum {V : Window} {l : ℝ} (hV : points V ⊆ {z | z ∈ stripArea ∧ -l < z.re}) {a : ℕ → C(ℝ, ℝ)} {Y : HField} (h : CosSeries a Y) (φ : Test V) :
    LatSum l (fun n => statMode (n + 1) (-l) (a n)) φ (S03F1.comp V Complex.exp Y φ) := by
  refine (chart_half (fun z hz => (hV hz).1) h φ).congr_fun fun n => ?_
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  by_cases hz : φ z = 0
  · simp [hz]
  have hz1 : 0 < z.re + l := by have := (hV (test_mem φ hz)).2; linarith
  simp only
  congr 1
  unfold mTerm
  congr 1
  show a n (-l) * Real.exp (-(((n + 1 : ℕ) : ℝ) * (z.re + l))) +
    (a n (((z.re + l).toNNReal : ℝ) + -l) - Real.exp (-(((n + 1 : ℕ) : ℝ) * ((z.re + l).toNNReal : ℝ))) * a n (0 + -l)) = a n z.re
  rw [Real.coe_toNNReal _ hz1.le, zero_add, add_neg_cancel_right]; ring

/-! ## The field as a Borel function of the data -/

/-- The value on a test. -/
def valL {V : Window} (l : ℝ) (φ : Test V) (d : ModeData) : ℝ := ∑' n : ℕ, ∫ z, mTerm l n (d n) z * φ z

theorem measurable_valL {V : Window} (l : ℝ) (φ : Test V) : Measurable (valL l φ) := by
  refine S06O3.measurable_tsum' fun n => ?_
  have h1 : Measurable fun p : (ℝ × HalfPath) × ℂ => mTerm l n p.1 p.2 * φ p.2 := by
    have hc : Continuous fun p : (ℝ × HalfPath) × ℂ => mTerm l n p.1 p.2 * φ p.2 := by
      have := φ.continuous
      unfold mTerm; fun_prop
    exact hc.measurable
  have h2 : Measurable fun d : ℝ × HalfPath => ∫ z, mTerm l n d z * φ z := h1.stronglyMeasurable.integral_prod_right'.measurable
  exact h2.comp (measurable_pi_apply n)

/-- The value of the radial part. -/
def valR {V : Window} (r : ℝ) (φ : Test V) (e : RadData) : ℝ := ∫ z, radOf r e z.re * φ z

theorem measurable_valR {V : Window} (r : ℝ) (φ : Test V) : Measurable (valR r φ) := by
  have h1 : Measurable fun p : RadData × ℂ => radOf r p.1 p.2.re * φ p.2 := by
    refine Measurable.mul ?_ (φ.continuous.measurable.comp measurable_snd)
    unfold radOf
    have c1 : Continuous fun p : RadData × ℂ => r - p.1.2 p.2.re.toNNReal := by fun_prop
    have c2 : Continuous fun p : RadData × ℂ => r - p.1.1.2 ((p.1.1.1 : ℝ) + p.2.re).toNNReal := by fun_prop
    exact Measurable.ite (measurableSet_le measurable_const (Complex.measurable_re.comp measurable_snd)) c1.measurable c2.measurable
  exact h1.stronglyMeasurable.integral_prod_right'.measurable

/-- A field which is read from Borel data is Borel. -/
theorem measurable_of_vals {X : Type} [MeasurableSpace X] {V : Window} {f : X → Fld V} {G : Set X} (hG : MeasurableSet G) {v : Test V → X → ℝ}
    (hv : ∀ φ, Measurable (v φ)) (h : ∀ x ∈ G, ∀ φ, f x φ = v φ x) : Measurable fun x => if x ∈ G then f x else 0 := by
  refine Lib.N2_3R.measurable_fld_iff.2 fun φ => ?_
  have e : (fun x => (if x ∈ G then f x else 0 : Fld V) φ) = fun x => if x ∈ G then v φ x else 0 := by
    funext x
    split_ifs with hx
    · exact h x hx φ
    · rfl
  rw [e]
  exact Measurable.ite hG (hv φ) measurable_const

end MoT.S06P6
