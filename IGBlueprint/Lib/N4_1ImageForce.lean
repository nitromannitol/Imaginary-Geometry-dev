import IGBlueprint.Lib.N4_1ImageMark
import IGBlueprint.Lib.N6_1Path
import IGBlueprint.Lib.ChartAC

/-!
# Node 4.1, the law of the image: solutions of the force equation

`FSol w T x₀ x`: on `[0, T]` the path `x` solves `x' = 2 / (x - w)` in integrated form, starts at
`x₀` and meets `w` only on a null set. Geometric images without defect are such solutions, such
solutions are geometric images, they keep their order, and a real chart carries them to
solutions (`RChart.force`).
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory
open scoped NNReal

namespace IGBlueprint.Lib.N4_1Image
open IGBlueprint IGBlueprint.Lib.N4_1 IGBlueprint.Lib.N6_1 InteractingSLE
open InteractingSLE.MartChar InteractingSLE.MartChar.RealFlow

structure FSol (w : ℝ → ℝ) (T x₀ : ℝ) (x : ℝ → ℝ) : Prop where
  cont : ContinuousOn x (Icc 0 T)
  int : IntervalIntegrable (fun u => 2 / (x u - w u)) volume 0 T
  eq : ∀ t ∈ Icc 0 T, x t = x₀ + ∫ u in (0 : ℝ)..t, 2 / (x u - w u)
  ne : ∀ᵐ t : ℝ, t ∈ Icc 0 T → w t ≠ x t

variable {w : ℝ → ℝ} {T x₀ y₀ : ℝ} {x y : ℝ → ℝ}

theorem FSol.zero (h : FSol w T x₀ x) (hT : 0 ≤ T) : x 0 = x₀ := by
  have := h.eq 0 ⟨le_rfl, hT⟩
  simpa using this

theorem contOn_of_eq {φ : ℝ → ℝ} (hT : 0 ≤ T) (hint : IntervalIntegrable φ volume 0 T)
    (heq : ∀ t ∈ Icc 0 T, x t = x₀ + ∫ u in (0 : ℝ)..t, φ u) : ContinuousOn x (Icc 0 T) := by
  have h := intervalIntegral.continuousOn_primitive_interval' hint left_mem_uIcc
  rw [uIcc_of_le hT] at h
  exact (continuousOn_const.add h).congr heq

/-- **The image of a solution under a real chart is a solution.** -/
theorem RChart.force {K M : ℝ} {W s Lo Up : ℝ → ℝ}
    {g d h j v : ℝ → ℝ → ℝ} (R : RChart T K M w W s Lo Up g d h j v) {V : ℝ → ℝ}
    (hx : FSol w T x₀ x) (hin : ∀ t ∈ Icc 0 T, Lo t < x t ∧ x t < Up t)
    (hV : ∀ t ∈ Icc 0 T, V (s t) = g t (x t)) : FSol W (s T) (g 0 x₀) V := by
  obtain ⟨h1, h2, h3⟩ := R.mark hx.cont hin hx.int hx.eq hx.ne hV
  have h0 : V 0 = g 0 x₀ := by
    have := hV 0 ⟨le_rfl, R.T0⟩
    rwa [R.s0, hx.zero R.T0] at this
  have hsT : 0 ≤ s T := by
    rw [← R.s0]; exact R.strictMono.monotoneOn ⟨le_rfl, R.T0⟩ ⟨R.T0, le_rfl⟩ R.T0
  rw [h0] at h2
  exact ⟨contOn_of_eq hsT h1 h2, h1, h2, h3⟩

theorem FSol.mono (h : FSol w T x₀ x) {T' : ℝ} (h0 : 0 ≤ T') (hT : T' ≤ T) : FSol w T' x₀ x := by
  have hs : Icc 0 T' ⊆ Icc 0 T := Icc_subset_Icc_right hT
  refine ⟨h.cont.mono hs, h.int.mono_set ?_, fun t ht => h.eq t (hs ht),
    h.ne.mono fun t ht ht' => ht (hs ht')⟩
  rw [uIcc_of_le h0, uIcc_of_le (h0.trans hT)]
  exact hs

theorem FSol.congr (h : FSol w T x₀ x) (hT : 0 ≤ T) (he : EqOn y x (Icc 0 T)) :
    FSol w T x₀ y := by
  have hu : ∀ t ∈ Icc 0 T, uIcc 0 t ⊆ Icc 0 T := fun t ht => by
    rw [uIcc_of_le ht.1]; exact Icc_subset_Icc_right ht.2
  refine ⟨h.cont.congr he, h.int.congr ?_, fun t ht => ?_, ?_⟩
  · intro u hu'
    rw [uIoc_of_le hT] at hu'
    simp only [he (Ioc_subset_Icc_self hu')]
  · rw [he ht, h.eq t ht]
    congr 1
    exact intervalIntegral.integral_congr fun u hu' => by simp only [he (hu t ht hu')]
  · filter_upwards [h.ne] with t ht ht'
    rw [he ht']; exact ht ht'

/-- **Solutions keep their order.** -/
theorem FSol.order (hw : Continuous w) (hT : 0 ≤ T) (hx : FSol w T x₀ x) (hy : FSol w T y₀ y)
    {c : ℝ} (hc : 0 < c) (hyc : ∀ t ∈ Icc 0 T, c ≤ |y t - w t|) :
    ∀ t ∈ Icc 0 T, ∃ E > 0, y t - x t = (y₀ - x₀) * E := by
  have hac := fun {a : ℝ → ℝ} {a₀ : ℝ} (h : FSol w T a₀ a) =>
    WangWu.Span.absolutelyContinuousOnInterval_of_eq_add_integral hT h.int h.eq
  have hd := fun {a : ℝ → ℝ} {a₀ : ℝ} (h : FSol w T a₀ a) =>
    WangWu.Span.ae_hasDerivAt_of_eq_add_integral hT h.int h.eq
  have hne : ∀ t ∈ Icc 0 T, y t - w t ≠ 0 := fun t ht h0 => by
    have := hyc t ht
    rw [h0, abs_zero] at this
    linarith
  set φ : ℝ → ℝ := fun u => 2 / (x u - w u) * (-(y u - w u)⁻¹) with hφ
  have hφi : IntervalIntegrable φ volume 0 T := by
    refine hx.int.mul_continuousOn ?_
    rw [uIcc_of_le hT]
    exact ((hy.cont.sub hw.continuousOn).inv₀ hne).neg
  have key := ChartAC.eq_mul_exp_of_ae_deriv (F := fun t => y t - x t) hT
    ((hac hy).fun_sub (hac hx)) hφi (by
      filter_upwards [hd hy, hd hx, hx.ne, hφi.ae_hasDerivAt_integral] with t h1 h2 h3 h4 ht
      have ht' := Ioo_subset_Icc_self ht
      refine ⟨((h1 ht).sub (h2 ht)).congr_deriv ?_, h4 (by rwa [uIcc_of_le hT]) 0 left_mem_uIcc⟩
      have a1 : y t - w t ≠ 0 := hne t ht'
      have a2 : x t - w t ≠ 0 := sub_ne_zero.2 (h3 ht').symm
      simp only [hφ]
      field_simp
      ring)
  intro t ht
  refine ⟨Real.exp (∫ v in (0 : ℝ)..t, φ v), Real.exp_pos _, ?_⟩
  have := key t ht
  rw [hx.zero hT, hy.zero hT] at this
  exact this

/-! ### Geometric images -/

section Img

variable {g : ℝ → ℝ} (hg : Continuous g) (hg0 : g 0 = 0) {S : ℝ≥0}
include hg hg0

theorem fsol_right {p : ℝ} (hp : 0 ≤ p)
    (h0 : ∀ u ≤ S, forceDefect (fun t : ℝ≥0 => g t) (fun t : ℝ≥0 => rightImg g 0 t) u = 0) :
    FSol g S p (rightImg g p) := by
  have hf := isForcePath_rightImg hg p
  have hco : ContinuousOn (rightImg g p) (Icc 0 S) :=
    (continuousOn_rightImg hg p).mono fun t ht => ht.1
  refine ⟨hco, ?_, fun t ht => ?_, ?_⟩
  · refine (hf.intervalIntegrable_gap le_rfl S.coe_nonneg).congr fun u hu => ?_
    rw [uIoc_of_le S.coe_nonneg] at hu
    simp only [Real.coe_toNNReal _ hu.1.le]
  · have ht' : t.toNNReal ≤ S := Real.toNNReal_le_iff_le_coe.2 ht.2
    have h := img_eq hg hg0 hp (T := t.toNNReal) fun u hu => h0 u (hu.trans ht')
    rw [Real.coe_toNNReal _ ht.1] at h
    rw [h]
    congr 1
    refine intervalIntegral.integral_congr fun u hu => ?_
    rw [uIcc_of_le ht.1] at hu
    simp only [Real.coe_toNNReal _ hu.1]
  · have h := hf.2.2.2
    rw [ae_iff]
    refine measure_mono_null (fun u hu => ?_) h
    simp only [mem_ofPred_eq, Classical.not_imp, not_not] at hu
    refine ⟨hu.1.1, ?_⟩
    simp only [Real.coe_toNNReal _ hu.1.1]
    exact hu.2.symm

theorem fsol_left {p : ℝ} (hp : p ≤ 0)
    (h0 : ∀ u ≤ S, forceDefect (fun t : ℝ≥0 => -g t)
      (fun t : ℝ≥0 => rightImg (fun s => -g s) 0 t) u = 0) :
    FSol g S p (limg g p) := by
  have h := fsol_right (g := fun s => -g s) hg.neg (by simp [hg0]) (neg_nonneg.2 hp) h0
  have e : ∀ u, 2 / (limg g p u - g u) = -(2 / (rightImg (fun s => -g s) (-p) u - -g u)) := by
    intro u
    rw [limg, show -rightImg (fun s => -g s) (-p) u - g u =
      -(rightImg (fun s => -g s) (-p) u - -g u) by ring, div_neg]
  refine ⟨h.cont.neg, ?_, fun t ht => ?_, ?_⟩
  · simp only [e]; exact h.int.neg
  · simp only [e, intervalIntegral.integral_neg]
    rw [limg, h.eq t ht]; ring
  · filter_upwards [h.ne] with t ht ht' he
    exact ht ht' (by rw [he, limg, neg_neg])

/-- A solution above the driver is the geometric image. -/
theorem FSol.eq_right {p : ℝ} (hp : 0 ≤ p) (h : FSol g T p x)
    (hle : ∀ t ∈ Icc 0 T, g t ≤ x t) : ∀ t ∈ Icc 0 T, x t = rightImg g p t := by
  intro t ht
  refine WangWu.eq_rightImg_of_forceEq hg hg0 hp h.cont hle h.int h.eq ?_ ht
  have := h.ne
  rw [ae_iff] at this
  refine measure_mono_null (fun u hu => ?_) this
  simp only [mem_ofPred_eq, Classical.not_imp, not_not]
  exact hu

theorem FSol.eq_left {p : ℝ} (hp : p ≤ 0) (h : FSol g T p x)
    (hle : ∀ t ∈ Icc 0 T, x t ≤ g t) : ∀ t ∈ Icc 0 T, x t = limg g p t := by
  have e : ∀ u, 2 / (-x u - -g u) = -(2 / (x u - g u)) := fun u => by
    rw [show -x u - -g u = -(x u - g u) by ring, div_neg]
  have h' : FSol (fun s => -g s) T (-p) (fun t => -x t) := by
    refine ⟨h.cont.neg, ?_, fun t ht => ?_, ?_⟩
    · simp only [e]; exact h.int.neg
    · simp only [e, intervalIntegral.integral_neg]
      rw [h.eq t ht]; ring
    · filter_upwards [h.ne] with t ht ht' he
      exact ht ht' (neg_injective he)
  intro t ht
  have := FSol.eq_right (g := fun s => -g s) hg.neg (by simp [hg0]) (neg_nonneg.2 hp) h'
    (fun t ht => neg_le_neg (hle t ht)) t ht
  rw [limg, ← this, neg_neg]

omit hg hg0 in
/-- A solution from `0` has no defect. -/
theorem FSol.defect {V G : ℝ → ℝ} (hS : 0 ≤ T) (h : FSol G T 0 V) {u : ℝ≥0} (hu : (u : ℝ) ≤ T) :
    forceDefect (fun t : ℝ≥0 => G t) (fun t : ℝ≥0 => V t) u = 0 := by
  unfold forceDefect
  have e : (∫ s in (0 : ℝ)..u, 2 / (V (s.toNNReal : ℝ) - G (s.toNNReal : ℝ))) =
      ∫ s in (0 : ℝ)..u, 2 / (V s - G s) := by
    refine intervalIntegral.integral_congr fun s hs => ?_
    rw [uIcc_of_le u.coe_nonneg] at hs
    simp only [Real.coe_toNNReal _ hs.1]
  rw [e]
  show V u - V ((0 : ℝ≥0) : ℝ) - _ = 0
  rw [h.eq u ⟨u.coe_nonneg, hu⟩, NNReal.coe_zero, h.zero hS]
  ring

end Img

end IGBlueprint.Lib.N4_1Image
