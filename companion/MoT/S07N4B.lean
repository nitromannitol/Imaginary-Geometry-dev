import MoT.S07N4A
import MoT.S07N4C
import MoT.S04L2A

/-!
# 7.4, part B: the killed reverse driver on one path

`Rev`: the equations of the killed reverse driver on one path. Its normalized gap, stopped at `T`, is the killed Bessel path of coefficient
`1 - w/k` (`Rev.gap_eq`), and the driver read backwards is the rebuilt one (`Rev.rebuild`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real

namespace MoT.S07N4

/-- One path of `Sk07.Killed`. -/
structure Rev (γ w z₀ : ℝ) (s : Side) (b U V : ℝ≥0 → ℝ) (T : ℝ≥0) : Prop where
  marked : S07A.RevMarked (fun t => U t.toNNReal) (fun t => V t.toNNReal) 0 T
  drive : ∀ t ≤ T, U t = U 0 + γ * b t - (γ ^ 2 + 2 - w) * ∫ x in (0 : ℝ)..t, (V x.toNNReal - U x.toNNReal)⁻¹
  startU : U 0 = 0
  startV : V 0 = s.sign * z₀
  hit : V T = U T ∧ ∀ t < T, V t ≠ U t

variable {γ w z₀ : ℝ} {s : Side} {b U V : ℝ≥0 → ℝ} {T : ℝ≥0}

/-- The normalized gap stopped at `T`. -/
def stopped (γ : ℝ) (s : Side) (U V : ℝ≥0 → ℝ) (T t : ℝ≥0) : ℝ := gap γ s U V (min t T)

theorem inv_gap (hγ : 0 < γ) (s : Side) (U V : ℝ≥0 → ℝ) (t : ℝ≥0) : (gap γ s U V t)⁻¹ = s.sign * γ * (V t - U t)⁻¹ := by
  have hss := sign_mul_self s
  have hs0 : s.sign ≠ 0 := fun e => by simp [e] at hss
  have := hγ.ne'
  rcases eq_or_ne (V t - U t) 0 with h0 | h0
  · simp [gap, h0]
  · rw [gap]; field_simp; linear_combination (-1 : ℝ) * hss

theorem Rev.side (h : Rev γ w z₀ s b U V T) (hz : 0 < z₀) {t : ℝ≥0} (ht : t ≤ T) : 0 ≤ s.sign * (V t - U t) := by
  have hT : (0 : ℝ) ≤ T := T.2
  have m : (t : ℝ) ∈ Icc (0 : ℝ) T := ⟨t.2, ht⟩
  have m0 : (0 : ℝ) ∈ Icc (0 : ℝ) T := ⟨le_rfl, hT⟩
  rcases h.marked.side with hs | hs
  · have h1 := hs _ m; have h2 := hs _ m0
    simp only [Real.toNNReal_coe, Real.toNNReal_zero, h.startU, h.startV] at h1 h2
    cases s <;> simp only [Side.sign] at h2 ⊢ <;> linarith
  · have h1 := hs _ m; have h2 := hs _ m0
    simp only [Real.toNNReal_coe, Real.toNNReal_zero, h.startU, h.startV] at h1 h2
    cases s <;> simp only [Side.sign] at h2 ⊢ <;> linarith

theorem Rev.continuous (h : Rev γ w z₀ s b U V T) : Continuous (stopped γ s U V T) := by
  have hm : ∀ t : ℝ≥0, ((min t T : ℝ≥0) : ℝ) ∈ Icc (0 : ℝ) T := fun t => ⟨NNReal.coe_nonneg _, NNReal.coe_le_coe.2 (min_le_right _ _)⟩
  have hc : Continuous fun t : ℝ≥0 => ((min t T : ℝ≥0) : ℝ) := by fun_prop
  have h1 := h.marked.contU.comp_continuous hc hm
  have h2 := h.marked.contV.comp_continuous hc hm
  simp only [Function.comp_def, Real.toNNReal_coe] at h1 h2
  exact (continuous_const.mul (h2.sub h1)).div_const _

theorem Rev.pos (h : Rev γ w z₀ s b U V T) (hγ : 0 < γ) (hz : 0 < z₀) {t : ℝ≥0} (ht : t < T) : 0 < stopped γ s U V T t := by
  rw [stopped, min_eq_left ht.le, gap]
  have hs0 : s.sign ≠ 0 := fun e => by have := sign_mul_self s; simp [e] at this
  exact div_pos (lt_of_le_of_ne (h.side hz ht.le) (mul_ne_zero hs0 (sub_ne_zero.2 (h.hit.2 t ht))).symm) hγ

theorem Rev.after (h : Rev γ w z₀ s b U V T) {t : ℝ≥0} (ht : T ≤ t) : stopped γ s U V T t = 0 := by
  rw [stopped, min_eq_right ht, gap, h.hit.1]; simp

theorem Rev.start (h : Rev γ w z₀ s b U V T) : stopped γ s U V T 0 = z₀ / γ := by
  rw [stopped, min_eq_left (zero_le : (0 : ℝ≥0) ≤ T), gap, h.startU, h.startV, sub_zero, ← mul_assoc, sign_mul_self, one_mul]

/-- The equation of the killed Bessel process. -/
theorem Rev.gap_eq (h : Rev γ w z₀ s b U V T) (hγ : 0 < γ) {t : ℝ≥0} (ht : t ≤ T) :
    stopped γ s U V T t = z₀ / γ + -s.sign * b t + ∫ r in (0 : ℝ)..t, (1 - w / γ ^ 2) / stopped γ s U V T r.toNNReal := by
  have hg := hγ.ne'
  have e1 := h.drive t ht
  have e2 := h.marked.eq t ⟨t.2, ht⟩
  simp only [Real.toNNReal_coe, Real.toNNReal_zero] at e2
  have e3 : ∫ r in (0 : ℝ)..t, (1 - w / γ ^ 2) / stopped γ s U V T r.toNNReal =
      (1 - w / γ ^ 2) * (s.sign * γ) * ∫ r in (0 : ℝ)..t, (V r.toNNReal - U r.toNNReal)⁻¹ := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun r hr => ?_
    rw [uIcc_of_le (NNReal.coe_nonneg t)] at hr
    have : r.toNNReal ≤ T := (Real.toNNReal_le_iff_le_coe.2 hr.2).trans ht
    show _ / stopped γ s U V T r.toNNReal = _
    rw [stopped, min_eq_left this, div_eq_mul_inv, inv_gap hγ]; ring
  rw [e3, stopped, min_eq_left ht, gap, e1, e2, h.startU, h.startV]
  field_simp
  linear_combination z₀ * sign_mul_self s

/-- The marked driver read backwards is rebuilt from the stopped gap. -/
theorem Rev.rebuild_eq (h : Rev γ w z₀ s b U V T) (hγ : 0 < γ) :
    rebuild γ s.sign (T, Lev.toC (stopped γ s U V T)) = (T, Sk07.revPath U V T) := by
  have hc := h.continuous
  have hT : (0 : ℝ) ≤ T := T.2
  refine S07N4.rebuild_eq (W := fun t => U (T - t) - U T) (O := fun t => V (T - t) - U T) (fun t ht => ?_) fun t ht => ?_
  · have ht' : (t : ℝ) ≤ T := ht
    have hI : ∀ x ∈ Icc (0 : ℝ) T, IntervalIntegrable (fun r => (V r.toNNReal - U r.toNNReal)⁻¹) volume 0 x := fun x hx => by
      have hi := h.marked.int
      rw [intervalIntegrable_iff_integrableOn_Icc_of_le hx.1]
      refine (Integrable.mono' (hi.mono_set (Icc_subset_Icc_right hx.2)) ?_ (ae_of_all _ fun r => by rw [Real.norm_eq_abs, abs_inv]))
      have hZ : ContinuousOn (fun r : ℝ => V r.toNNReal - U r.toNNReal) (Icc 0 x) :=
        (h.marked.contV.sub h.marked.contU).mono (Icc_subset_Icc_right hx.2)
      exact ((hZ.aestronglyMeasurable measurableSet_Icc).aemeasurable.inv).aestronglyMeasurable
    have mt : (T : ℝ) - t ∈ Icc (0 : ℝ) T := ⟨by linarith, by linarith [t.2]⟩
    have mT : (T : ℝ) ∈ Icc (0 : ℝ) T := ⟨hT, le_rfl⟩
    have e1 := h.marked.eq _ mt
    have e2 := h.marked.eq _ mT
    have hsub : ((T : ℝ) - t).toNNReal = T - t := by rw [← NNReal.coe_sub ht, Real.toNNReal_coe]
    simp only [hsub, Real.toNNReal_coe, Real.toNNReal_zero] at e1 e2
    have e3 := intervalIntegral.integral_interval_sub_left (hI _ mT) (hI _ mt)
    have e4 : ∫ u in (0 : ℝ)..t, (Lev.toC (stopped γ s U V T) (T - u.toNNReal))⁻¹ =
        s.sign * γ * ∫ r in ((T : ℝ) - t)..T, (V r.toNNReal - U r.toNNReal)⁻¹ := by
      have e5 := intervalIntegral.integral_comp_sub_left (a := (0 : ℝ)) (b := t) (fun r : ℝ => (V r.toNNReal - U r.toNNReal)⁻¹) (T : ℝ)
      rw [sub_zero] at e5
      rw [← e5, ← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun u hu => ?_
      rw [uIcc_of_le (NNReal.coe_nonneg t)] at hu
      have hu' : ((T : ℝ) - u).toNNReal = T - u.toNNReal := by
        have h1 : u.toNNReal ≤ T := (Real.toNNReal_le_iff_le_coe.2 hu.2).trans ht
        refine NNReal.eq ?_
        rw [Real.coe_toNNReal _ (by linarith [hu.2]), NNReal.coe_sub h1, Real.coe_toNNReal _ hu.1]
      show (Lev.toC (stopped γ s U V T) (T - u.toNNReal))⁻¹ = s.sign * γ * (V ((T : ℝ) - u).toNNReal - U ((T : ℝ) - u).toNNReal)⁻¹
      rw [S04L2.toC_apply hc, stopped, min_eq_left tsub_le_self, inv_gap hγ, hu']
    show V (T - t) - U T = _
    rw [e4, ← e3, ← h.hit.1, e1, e2]
    have := hγ.ne'
    generalize (∫ x in (0 : ℝ)..T, (V x.toNNReal - U x.toNNReal)⁻¹) = I₁
    generalize (∫ x in (0 : ℝ)..((T : ℝ) - t), (V x.toNNReal - U x.toNNReal)⁻¹) = I₂
    have e6 : 2 * s.sign / γ * (s.sign * γ * (I₁ - I₂)) = s.sign * s.sign * (2 * (I₁ - I₂)) := by field_simp
    rw [e6, sign_mul_self]; ring
  · show V (T - t) - U T - (U (T - t) - U T) = _
    rw [S04L2.toC_apply hc, stopped, min_eq_left tsub_le_self, ← gap_mul hγ]; ring

end MoT.S07N4
