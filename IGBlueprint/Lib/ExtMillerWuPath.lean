import InteractingSLE.Spec.Sec2.MartingaleFinalFlow
import InteractingSLE.Spec.Zhan.StripTimeGap

/-!
# Miller–Wu, boundary dimension: one path

`w = V - T` with `V = ∫ 2/T` and `T ≥ 0` is the driver of a one-force process. For `x > 0` the
centred image `b = g(x) - w` and for `x < y` the pair `(b, A)`. The products
`c = b - T = g(x) - V` and `D = A - b = g(y) - g(x)` are exponentials of time integrals.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open InteractingSLE.MartChar.RealFlow InteractingSLE.Zhan

namespace IGBlueprint.Lib.ExtMillerWu

/-- The path data of a one-force process seen from `0⁺`. -/
structure Pth (w T V : ℝ → ℝ) : Prop where
  wc : Continuous w
  Tc : Continuous T
  Tnn : ∀ s, 0 ≤ T s
  T0 : T 0 = 0
  w_eq : ∀ s, 0 ≤ s → w s = V s - T s
  V_eq : ∀ s, 0 ≤ s → V s = ∫ u in (0 : ℝ)..s, 2 / T u
  int : ∀ s, 0 ≤ s → IntervalIntegrable (fun u => 2 / T u) volume 0 s
  null : volume {u : ℝ | 0 ≤ u ∧ T u = 0} = 0

/-- The regularized centred flow, bounded below by `δ`. -/
def fl (w : ℝ → ℝ) (δ x s : ℝ) : ℝ := max (regFlow w δ x (max s 0)) δ

/-- `exp` of a primitive is the primitive of its derivative. -/
theorem exp_prim {f : ℝ → ℝ} {t : ℝ} (ht : 0 ≤ t) (hf : IntervalIntegrable f volume 0 t) :
    Real.exp (∫ u in (0 : ℝ)..t, f u) =
      1 + ∫ s in (0 : ℝ)..t, f s * Real.exp (∫ u in (0 : ℝ)..s, f u) := by
  have h0 : (0 : ℝ) ∈ uIcc 0 t := left_mem_uIcc
  have hF := hf.absolutelyContinuousOnInterval_intervalIntegral h0
  have hE : AbsolutelyContinuousOnInterval (fun s => Real.exp (∫ u in (0 : ℝ)..s, f u)) 0 t := by
    obtain ⟨M, hM⟩ := hF.exists_bound
    have hd : ContDiffOn ℝ 1 Real.exp (Icc (-M) M) := Real.contDiff_exp.contDiffOn
    obtain ⟨K, hK⟩ := hd.exists_lipschitzOnWith one_ne_zero (convex_Icc _ _) isCompact_Icc
    exact hK.comp_absolutelyContinuousOnInterval (fun s hs => abs_le.1 (hM s hs)) hF
  have h := hE.integral_deriv_eq_sub
  rw [intervalIntegral.integral_same, Real.exp_zero] at h
  rw [← sub_eq_iff_eq_add', ← h]
  refine intervalIntegral.integral_congr_ae ?_
  filter_upwards [hf.ae_hasDerivAt_integral] with s hs hmem
  rw [((hs (uIoc_subset_uIcc hmem) 0 h0).exp).deriv]
  ring

section

variable {w T V : ℝ → ℝ} {δ x y t : ℝ}

theorem continuous_fl (hw : Continuous w) (hδ : 0 < δ) (x : ℝ) : Continuous (fl w δ x) := by
  refine Continuous.max ?_ continuous_const
  exact (continuousOn_regFlow hw hδ x).comp_continuous (continuous_id.max continuous_const)
    fun s => mem_Ici.2 (le_max_right _ _)

theorem le_fl (w : ℝ → ℝ) (δ x s : ℝ) : δ ≤ fl w δ x s := le_max_right _ _

/-- The flow of `x` stays above `δ` up to time `t`. -/
def Reg (w : ℝ → ℝ) (δ x t : ℝ) : Prop := ∀ s ∈ Icc 0 t, δ ≤ regFlow w δ x s

theorem Reg.mono (h : Reg w δ x t) {s : ℝ} (hs : s ≤ t) : Reg w δ x s :=
  fun r hr => h r ⟨hr.1, hr.2.trans hs⟩

theorem Reg.fl_eq (h : Reg w δ x t) {s : ℝ} (hs : s ∈ Icc 0 t) : fl w δ x s = regFlow w δ x s := by
  rw [fl, max_eq_left hs.1, max_eq_left (h s hs)]

theorem Reg.alive (hw : Continuous w) (hδ : 0 < δ) (h : Reg w δ x t) : Alive w x t :=
  ⟨_, isPosSol_regFlow hw hδ h⟩

theorem Reg.eq (hw : Continuous w) (hδ : 0 < δ) (h : Reg w δ x t) {s : ℝ} (hs : s ∈ Icc 0 t) :
    fl w δ x s = x - w s + ∫ u in (0 : ℝ)..s, 2 / fl w δ x u := by
  have := ((isPosSol_regFlow hw hδ h).2 s hs).2
  rw [h.fl_eq hs, this]
  congr 1
  refine intervalIntegral.integral_congr fun u hu => ?_
  rw [uIcc_of_le hs.1] at hu
  simp only [h.fl_eq ⟨hu.1, hu.2.trans hs.2⟩]

theorem Reg.up (hw : Continuous w) (hδ : 0 < δ) (h : Reg w δ x t) (hxy : x ≤ y) :
    Reg w δ y t := by
  rcases hxy.eq_or_lt with rfl | hlt
  · exact h
  · exact fun s hs => (h s hs).trans (regFlow_lt_regFlow hw hδ hlt hs.1).le

theorem Reg.fl_lt (hw : Continuous w) (hδ : 0 < δ) (h : Reg w δ x t) (hxy : x < y) {s : ℝ}
    (hs : s ∈ Icc 0 t) : fl w δ x s < fl w δ y s := by
  rw [h.fl_eq hs, (h.up hw hδ hxy.le).fl_eq hs]
  exact regFlow_lt_regFlow hw hδ hxy hs.1

theorem ii_of_cont {f : ℝ → ℝ} (hf : Continuous f) (a b : ℝ) : IntervalIntegrable f volume a b :=
  hf.intervalIntegrable _ _

theorem cont_inv (hw : Continuous w) (hδ : 0 < δ) (x : ℝ) :
    Continuous fun u => 2 / fl w δ x u :=
  continuous_const.div (continuous_fl hw hδ x) fun u => (hδ.trans_le (le_fl w δ x u)).ne'

theorem cont_inv2 (hw : Continuous w) (hδ : 0 < δ) (x y : ℝ) :
    Continuous fun u => 2 / (fl w δ x u * fl w δ y u) :=
  continuous_const.div ((continuous_fl hw hδ x).mul (continuous_fl hw hδ y)) fun u =>
    mul_ne_zero (hδ.trans_le (le_fl w δ x u)).ne' (hδ.trans_le (le_fl w δ y u)).ne'

/-- `∫ 2/(b A)`. -/
def Id (w : ℝ → ℝ) (δ x y s : ℝ) : ℝ := ∫ u in (0 : ℝ)..s, 2 / (fl w δ x u * fl w δ y u)

/-- `∫ 2/(b T)`. -/
def Ic (w T : ℝ → ℝ) (δ x s : ℝ) : ℝ := ∫ u in (0 : ℝ)..s, 2 / (fl w δ x u * T u)

/-- The distance `g(y) - g(x)`. -/
theorem Reg.D_eq (hw : Continuous w) (hδ : 0 < δ) (h : Reg w δ x t) (hxy : x ≤ y) {s : ℝ}
    (hs : s ∈ Icc 0 t) : fl w δ y s - fl w δ x s = (y - x) * Real.exp (-Id w δ x y s) := by
  have hy := h.up hw hδ hxy
  have ht := hs.1.trans hs.2
  have h0 : (0 : ℝ) ∈ Icc 0 t := ⟨le_rfl, ht⟩
  have e0 : fl w δ y 0 - fl w δ x 0 = y - x := by
    rw [hy.eq hw hδ h0, h.eq hw hδ h0]; simp
  have := eq_mul_exp_neg_integral (y := fun s => fl w δ y s - fl w δ x s)
    (f := fun u => 2 / fl w δ y u - 2 / fl w δ x u)
    (c := fun u => 2 / (fl w δ x u * fl w δ y u)) ht
    (ii_of_cont ((cont_inv hw hδ y).sub (cont_inv hw hδ x)) _ _)
    (ii_of_cont (cont_inv2 hw hδ x y) _ _) (fun r hr => by
      rw [intervalIntegral.integral_sub (ii_of_cont (cont_inv hw hδ y) _ _)
        (ii_of_cont (cont_inv hw hδ x) _ _), hy.eq hw hδ hr, h.eq hw hδ hr, hy.eq hw hδ h0,
        h.eq hw hδ h0]
      simp only [intervalIntegral.integral_same]
      ring) (ae_of_all _ fun u _ => by
      have h1 := (hδ.trans_le (le_fl w δ x u)).ne'
      have h2 := (hδ.trans_le (le_fl w δ y u)).ne'
      field_simp
      ring) s hs
  simp only [e0] at this
  exact this

theorem Pth.ii_bT (hp : Pth w T V) (hδ : 0 < δ) (x : ℝ) {s : ℝ} (hs : 0 ≤ s) :
    IntervalIntegrable (fun u => 2 / (fl w δ x u * T u)) volume 0 s := by
  have h := (hp.int s hs).continuousOn_mul (g := fun u => (fl w δ x u)⁻¹)
    ((continuous_fl hp.wc hδ x).inv₀ fun u => (hδ.trans_le (le_fl w δ x u)).ne').continuousOn
  refine h.congr fun u _ => ?_
  show (fl w δ x u)⁻¹ * (2 / T u) = 2 / (fl w δ x u * T u)
  rw [div_eq_mul_inv, div_eq_mul_inv, mul_inv]; ring

theorem Pth.ae_pos (hp : Pth w T V) : ∀ᵐ u ∂volume, 0 ≤ u → 0 < T u := by
  have : ∀ᵐ u ∂(volume : Measure ℝ), u ∉ {u : ℝ | 0 ≤ u ∧ T u = 0} :=
    measure_eq_zero_iff_ae_notMem.1 hp.null
  filter_upwards [this] with u hu h0
  exact lt_of_le_of_ne (hp.Tnn u) fun h => hu ⟨h0, h.symm⟩

/-- The distance `g(x) - V`. -/
theorem Reg.c_eq (hp : Pth w T V) (hδ : 0 < δ) (h : Reg w δ x t) {s : ℝ}
    (hs : s ∈ Icc 0 t) : fl w δ x s - T s = x * Real.exp (-Ic w T δ x s) := by
  have hw := hp.wc
  have ht := hs.1.trans hs.2
  have h0 : (0 : ℝ) ∈ Icc 0 t := ⟨le_rfl, ht⟩
  have hV0 : V 0 = 0 := by rw [hp.V_eq 0 le_rfl, intervalIntegral.integral_same]
  have hw0 : w 0 = 0 := by rw [hp.w_eq 0 le_rfl, hV0, hp.T0, sub_zero]
  have e0 : fl w δ x 0 - T 0 = x := by
    rw [h.eq hw hδ h0, hp.T0, hw0]; simp
  have := eq_mul_exp_neg_integral (y := fun s => fl w δ x s - T s)
    (f := fun u => 2 / fl w δ x u - 2 / T u)
    (c := fun u => 2 / (fl w δ x u * T u)) ht
    ((ii_of_cont (cont_inv hw hδ x) _ _).sub (hp.int t ht)) (hp.ii_bT hδ x ht) (fun r hr => by
      rw [intervalIntegral.integral_sub (ii_of_cont (cont_inv hw hδ x) _ _) (hp.int r hr.1),
        e0, h.eq hw hδ hr, hp.w_eq r hr.1, hp.V_eq r hr.1]
      ring) (by
      filter_upwards [hp.ae_pos] with u hu hmem
      have h1 := (hδ.trans_le (le_fl w δ x u)).ne'
      have h2 := (hu hmem.1).ne'
      field_simp
      ring) s hs
  simp only [e0] at this
  exact this

end

end IGBlueprint.Lib.ExtMillerWu
