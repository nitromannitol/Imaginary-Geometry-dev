import IGBlueprint.Lib.N25_6WindowReadMeas
import IGBlueprint.S76QuantumData
import Mathlib

/-!
# O2, part W: the weights near the edges of `(0, π)` and near the diagonal
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical ContDiff

namespace MoT.S06O2

/-- `δ = 1 ∧ y ∧ (π - y)`. -/
def dep (y : ℝ) : ℝ := min 1 (min y (π - y))

/-- `δ(y) δ(y') (1 ∧ |y - y'|)`. -/
def uu (y y' : ℝ) : ℝ := dep y * dep y' * min 1 |y - y'|

theorem dep_pos {y : ℝ} (hy : y ∈ Ioo 0 π) : 0 < dep y := lt_min one_pos (lt_min hy.1 (by linarith [hy.2]))

theorem dep_le_one (y : ℝ) : dep y ≤ 1 := min_le_left _ _

theorem continuous_dep : Continuous dep := by unfold dep; fun_prop

theorem uu_pos {y y' : ℝ} (hy : y ∈ Ioo 0 π) (hy' : y' ∈ Ioo 0 π) (h : y ≠ y') : 0 < uu y y' :=
  mul_pos (mul_pos (dep_pos hy) (dep_pos hy')) (lt_min one_pos (abs_pos.2 (sub_ne_zero.2 h)))

theorem uu_nonneg {y y' : ℝ} (hy : y ∈ Ioo 0 π) (hy' : y' ∈ Ioo 0 π) : 0 ≤ uu y y' :=
  mul_nonneg (mul_nonneg (dep_pos hy).le (dep_pos hy').le) (le_min zero_le_one (abs_nonneg _))

theorem uu_le_dep {y y' : ℝ} (hy : y ∈ Ioo 0 π) (hy' : y' ∈ Ioo 0 π) : uu y y' ≤ dep y := by
  have h1 := dep_pos hy
  have h2 := dep_pos hy'
  exact (mul_le_of_le_one_right (mul_pos h1 h2).le (min_le_left _ _)).trans
    (mul_le_of_le_one_right h1.le (dep_le_one _))

theorem continuous_uu : Continuous fun p : ℝ × ℝ => uu p.1 p.2 := by unfold uu dep; fun_prop

theorem min_rpow_le {a b p : ℝ} (ha : 0 < a) (hb : 0 < b) : (min a b) ^ (-p) ≤ a ^ (-p) + b ^ (-p) := by
  rcases min_choice a b with h | h <;> rw [h]
  · exact le_add_of_nonneg_right (Real.rpow_nonneg hb.le _)
  · exact le_add_of_nonneg_left (Real.rpow_nonneg ha.le _)

theorem integrableOn_dep {p : ℝ} (hp : p < 1) : IntegrableOn (fun y => dep y ^ (-p)) (Ioo 0 π) := by
  have h1 : IntervalIntegrable (fun y : ℝ => y ^ (-p)) volume 0 π := intervalIntegral.intervalIntegrable_rpow' (by linarith)
  have h2 : IntervalIntegrable (fun y : ℝ => (π - y) ^ (-p)) volume 0 π := by
    have := (h1.comp_sub_left π).symm
    simpa using this
  have h3 : IntegrableOn (fun y : ℝ => 1 + (y ^ (-p) + (π - y) ^ (-p))) (Ioo 0 π) := by
    refine Integrable.add (integrableOn_const (by simp)) ?_
    exact Integrable.add ((intervalIntegrable_iff_integrableOn_Ioo_of_le Real.pi_pos.le).1 h1)
      ((intervalIntegrable_iff_integrableOn_Ioo_of_le Real.pi_pos.le).1 h2)
  refine Integrable.mono' h3 (continuous_dep.measurable.pow_const _).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with y hy
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (dep_pos hy).le _)]
  have h4 : 0 < π - y := by linarith [hy.2]
  refine (min_rpow_le one_pos (lt_min hy.1 h4)).trans ?_
  rw [Real.one_rpow]
  exact add_le_add_right (min_rpow_le hy.1 h4) _

/-- The open square. -/
def Sq : Set (ℝ × ℝ) := Ioo 0 π ×ˢ Ioo 0 π

theorem measurableSet_Sq : MeasurableSet Sq := measurableSet_Ioo.prod measurableSet_Ioo

theorem volume_Sq : (volume : Measure (ℝ × ℝ)).restrict Sq =
    ((volume : Measure ℝ).restrict (Ioo 0 π)).prod ((volume : Measure ℝ).restrict (Ioo 0 π)) :=
  (Measure.prod_restrict _ _).symm

theorem integrableOn_diag : IntegrableOn (fun p : ℝ × ℝ => |p.1 - p.2| ^ (-(3 / 4) : ℝ)) Sq := by
  have h1 : IntervalIntegrable (fun y : ℝ => |y| ^ (-(3 / 4) : ℝ)) volume (-π) π := by
    have h0 : IntervalIntegrable (fun y : ℝ => |y| ^ (-(3 / 4) : ℝ)) volume 0 π :=
      (intervalIntegral.intervalIntegrable_rpow' (r := -(3 / 4)) (by norm_num)).congr
        fun y hy => by rw [uIoc_of_le Real.pi_pos.le] at hy; simp only [abs_of_pos hy.1]
    have h2 : IntervalIntegrable (fun y : ℝ => |y| ^ (-(3 / 4) : ℝ)) volume (-π) 0 := by
      have := (h0.comp_sub_left 0).symm
      simpa using this
    exact h2.trans h0
  have h2 : Integrable ((Ioo (-π) π).indicator fun y : ℝ => |y| ^ (-(3 / 4) : ℝ)) :=
    (integrable_indicator_iff measurableSet_Ioo).2
      ((intervalIntegrable_iff_integrableOn_Ioo_of_le (by linarith [Real.pi_pos])).1 h1)
  have h3 : Integrable ((Ioo 0 π).indicator fun _ : ℝ => (1 : ℝ)) :=
    (integrable_indicator_iff measurableSet_Ioo).2 (integrableOn_const (by simp))
  have h4 := h3.convolution_integrand (ContinuousLinearMap.mul ℝ ℝ) h2
  refine (h4.integrableOn (s := Sq)).congr ?_
  filter_upwards [ae_restrict_mem measurableSet_Sq] with p hp
  have h5 : p.1 - p.2 ∈ Ioo (-π) π := ⟨by linarith [hp.1.1, hp.2.2], by linarith [hp.1.2, hp.2.1]⟩
  simp only [ContinuousLinearMap.mul_apply', indicator_of_mem hp.2, indicator_of_mem h5, one_mul]

theorem uu_rpow_le {y y' : ℝ} (hy : y ∈ Ioo 0 π) (hy' : y' ∈ Ioo 0 π) (h : y ≠ y') :
    uu y y' ^ (-(1 / 4) : ℝ) ≤ dep y ^ (-(3 / 4) : ℝ) + dep y' ^ (-(3 / 4) : ℝ) + (1 + |y - y'| ^ (-(3 / 4) : ℝ)) := by
  have ha := dep_pos hy
  have hb := dep_pos hy'
  have hd : 0 < |y - y'| := abs_pos.2 (sub_ne_zero.2 h)
  have hc : 0 < min 1 |y - y'| := lt_min one_pos hd
  have cube : ∀ {a : ℝ}, 0 < a → (a ^ (-(1 / 4) : ℝ)) ^ 3 = a ^ (-(3 / 4) : ℝ) := fun {a} ha => by
    rw [← Real.rpow_natCast, ← Real.rpow_mul ha.le]; norm_num
  have amgm : ∀ {a b c : ℝ}, 0 ≤ a → 0 ≤ b → 0 ≤ c → a * b * c ≤ a ^ 3 + b ^ 3 + c ^ 3 := fun {a b c} ha hb hc => by
    have h0 : 0 ≤ a + b + c := by positivity
    nlinarith [mul_nonneg h0 (add_nonneg (add_nonneg (sq_nonneg (a - b)) (sq_nonneg (b - c))) (sq_nonneg (c - a))),
      pow_nonneg ha 3, pow_nonneg hb 3, pow_nonneg hc 3]
  unfold uu
  rw [Real.mul_rpow (mul_pos ha hb).le hc.le, Real.mul_rpow ha.le hb.le]
  refine (amgm (Real.rpow_nonneg ha.le _) (Real.rpow_nonneg hb.le _) (Real.rpow_nonneg hc.le _)).trans ?_
  rw [cube ha, cube hb, cube hc]
  refine add_le_add_right ?_ _
  have := min_rpow_le (p := 3 / 4) one_pos hd
  rwa [Real.one_rpow] at this

theorem ae_offdiag : ∀ᵐ p : ℝ × ℝ, p.1 ≠ p.2 := by
  rw [ae_iff]
  simp only [not_not]
  have hm : MeasurableSet {p : ℝ × ℝ | p.1 = p.2} := measurableSet_eq_fun measurable_fst measurable_snd
  rw [show (volume : Measure (ℝ × ℝ)) = volume.prod volume from rfl, Measure.measure_prod_null hm]
  refine ae_of_all _ fun x => ?_
  have : Prod.mk x ⁻¹' {p : ℝ × ℝ | p.1 = p.2} = {x} := by ext y; simp [eq_comm]
  show volume (Prod.mk x ⁻¹' {p : ℝ × ℝ | p.1 = p.2}) = 0
  rw [this]; simp

theorem integrableOn_uu : IntegrableOn (fun p : ℝ × ℝ => uu p.1 p.2 ^ (-(1 / 4) : ℝ)) Sq := by
  have h1 : Integrable (fun p : ℝ × ℝ => dep p.1 ^ (-(3 / 4) : ℝ)) (volume.restrict Sq) := by
    rw [volume_Sq]; exact (integrableOn_dep (p := 3 / 4) (by norm_num)).comp_fst _
  have h2 : Integrable (fun p : ℝ × ℝ => dep p.2 ^ (-(3 / 4) : ℝ)) (volume.restrict Sq) := by
    rw [volume_Sq]; exact (integrableOn_dep (p := 3 / 4) (by norm_num)).comp_snd _
  have h0 : Integrable (fun _ : ℝ × ℝ => (1 : ℝ)) (volume.restrict Sq) := by
    rw [volume_Sq]; exact integrable_const _
  refine Integrable.mono' ((h1.add h2).add (h0.add integrableOn_diag))
    (continuous_uu.measurable.pow_const _).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Sq, ae_restrict_of_ae ae_offdiag] with p hp hne
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (uu_nonneg hp.1 hp.2) _)]
  exact uu_rpow_le hp.1 hp.2 hne

/-- The constant of all variance bounds. -/
def I₀ : ℝ := ∫ p in Sq, uu p.1 p.2 ^ (-(1 / 4) : ℝ)

theorem I₀_nonneg : 0 ≤ I₀ := setIntegral_nonneg measurableSet_Sq fun _ hp => Real.rpow_nonneg (uu_nonneg hp.1 hp.2) _

/-- A vertical factor which lives at depth at most `e`. -/
structure Thin (q : ℝ → ℝ) (e : ℝ) : Prop where
  bdd : ∀ y, |q y| ≤ 1
  thin : ∀ y ∈ Ioo 0 π, q y ≠ 0 → dep y ≤ e

theorem thin_le {q : ℝ → ℝ} {e : ℝ} (he : 0 < e) (hq : Thin q e) {p : ℝ × ℝ} (hp : p ∈ Sq) (hne : p.1 ≠ p.2) :
    |q p.1| * |q p.2| * uu p.1 p.2 ^ (-(1 / 8) : ℝ) ≤ e ^ (1 / 8 : ℝ) * uu p.1 p.2 ^ (-(1 / 4) : ℝ) := by
  have hu := uu_pos hp.1 hp.2 hne
  by_cases h0 : q p.1 = 0
  · rw [h0, abs_zero, zero_mul, zero_mul]; positivity
  have h1 := hq.thin _ hp.1 h0
  have h2 : 1 ≤ e ^ (1 / 8 : ℝ) * uu p.1 p.2 ^ (-(1 / 8) : ℝ) := by
    rw [Real.rpow_neg hu.le, ← div_eq_mul_inv, le_div_iff₀ (by positivity), one_mul]
    exact Real.rpow_le_rpow hu.le ((uu_le_dep hp.1 hp.2).trans h1) (by norm_num)
  have h3 : uu p.1 p.2 ^ (-(1 / 4) : ℝ) = uu p.1 p.2 ^ (-(1 / 8) : ℝ) * uu p.1 p.2 ^ (-(1 / 8) : ℝ) := by
    rw [← Real.rpow_add hu]; norm_num
  rw [h3, ← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  exact (mul_le_one₀ (hq.bdd _) (abs_nonneg _) (hq.bdd _)).trans h2

end MoT.S06O2
