import IGBlueprint.Lib.N1_1MarkShift
import IGBlueprint.Lib.N1_1DilClock

/-!
# Node 1.1, step 4(b): the gap and the s-clock of the tail (IG.tex 298-305)

Let the stage driver of a curve `d` be the shifted, scaled driver of `c` after the capacity time
`T` (`WE d = shiftScale (WE c) T α`, as `segDrv_of_tail` gives it), and start the mark of `d` at
`v = X_T / α`. Then:
* `VE_tail`: the mark of `d` is `(V_{T + α² t} − W_T) / α` (`rightImg_shiftScale`);
* **`gapR_tail`**: the gap of `d` is `X_{T + α² t} / α`;
* **`sT_tail`**: the s-clocks add up, `sT_c(T) + sT_d(S) = sT_c(T + α² S)`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N1_1

open IGBlueprint InteractingSLE InteractingSLE.Sec7.Lemma71C InteractingSLE.Sec7.PocketTraversal
  InteractingSLE.MartChar.RealFlow

section Tail

variable {E : Set Curve} {c d : Curve} {x T α : ℝ} (hT : 0 ≤ T) (hα : 0 < α)
  (hWd : ∀ s : ℝ, 0 ≤ s →
    WE E d s.toNNReal = shiftScale (fun r : ℝ => WE E c r.toNNReal) T α s)
include hT hα hWd

/-- The mark of the tail. -/
theorem VE_tail {t : ℝ} (ht : 0 ≤ t) :
    VE E ((VE E x c T.toNNReal - WE E c T.toNNReal) / α) d t.toNNReal =
      (VE E x c (T + α ^ 2 * t).toNNReal - WE E c T.toNNReal) / α := by
  set w : ℝ → ℝ := fun r => WE E c r.toNNReal with hwdef
  have hw : Continuous w := continuous_WE_real E c
  have hTt : 0 ≤ T + α ^ 2 * t := by have := mul_nonneg (sq_nonneg α) ht; linarith
  have e1 : VE E x c T.toNNReal = rightImg w x T := by
    show rightImg _ x _ = _
    rw [Real.coe_toNNReal _ hT]
  have e2 : VE E x c (T + α ^ 2 * t).toNNReal = rightImg w x (T + α ^ 2 * t) := by
    show rightImg _ x _ = _
    rw [Real.coe_toNNReal _ hTt]
  have e3 : WE E c T.toNNReal = w T := rfl
  rw [e1, e2, e3]
  show rightImg _ _ _ = _
  rw [Real.coe_toNNReal _ ht, InteractingSLE.Supp8.GB6.rightImg_congr (continuous_shiftScale hw) ht
    fun r hr => hWd r hr.1]
  exact rightImg_shiftScale hw hα hT x ht

/-- **The gap of the tail** is `X_{T + α² t} / α`. -/
theorem gapR_tail {t : ℝ} (ht : 0 ≤ t) :
    gapR E ((VE E x c T.toNNReal - WE E c T.toNNReal) / α) d t =
      gapR E x c (T + α ^ 2 * t) / α := by
  unfold gapR
  rw [VE_tail hT hα hWd ht, hWd t ht, shiftScale]
  ring

/-- The density of the tail's s-clock. -/
theorem sDen_tail {t : ℝ} (ht : 0 ≤ t) :
    sDen E ((VE E x c T.toNNReal - WE E c T.toNNReal) / α) d t =
      ENNReal.ofReal (α ^ 2) * sDen E x c (T + α ^ 2 * t) := by
  have hα2 : 0 < α ^ 2 := pow_pos hα 2
  unfold sDen
  rw [gapR_tail hT hα hWd ht, div_pow, div_eq_mul_inv, ENNReal.ofReal_mul (sq_nonneg _),
    ENNReal.ofReal_inv_of_pos hα2, ENNReal.mul_inv (Or.inr (ENNReal.inv_ne_top.2
      (ENNReal.ofReal_pos.2 hα2).ne')) (Or.inl ENNReal.ofReal_ne_top), inv_inv, mul_comm]

/-- **The s-clocks add up**: `sT_c(T) + sT_d(S) = sT_c(T + α² S)`. -/
theorem sT_tail {S : ℝ} (hS : 0 ≤ S) :
    sT E x c T + sT E ((VE E x c T.toNNReal - WE E c T.toNNReal) / α) d S =
      sT E x c (T + α ^ 2 * S) := by
  have hα2 : 0 < α ^ 2 := pow_pos hα 2
  set a : ℝ := α ^ 2 with hadef
  have hTS : T ≤ T + a * S := by have := mul_nonneg hα2.le hS; linarith
  -- the tail's clock as an integral after `T`
  have htail : sT E ((VE E x c T.toNNReal - WE E c T.toNNReal) / α) d S =
      ∫⁻ u in Ico T (T + a * S), sDen E x c u := by
    unfold sT
    rw [setLIntegral_congr_fun measurableSet_Ico fun t ht => sDen_tail hT hα hWd ht.1]
    have hm : Measurable fun t : ℝ => sDen E x c (T + a * t) :=
      (measurable_sDen E x c).comp (measurable_const_add T |>.comp (measurable_const_mul a))
    rw [lintegral_const_mul _ hm]
    have hmap : Measure.map (fun t : ℝ => T + a * t) volume =
        ENNReal.ofReal a⁻¹ • (volume : Measure ℝ) := by
      have e : (fun t : ℝ => T + a * t) = (fun u => T + u) ∘ fun t => a * t := rfl
      rw [e, ← Measure.map_map (measurable_const_add T) (measurable_const_mul a),
        Real.map_volume_mul_left hα2.ne', Measure.map_smul,
        Measure.IsAddLeftInvariant.map_add_left_eq_self (μ := (volume : Measure ℝ)) T,
        abs_of_pos (inv_pos.2 hα2)]
      exact (measurable_const_add T).aemeasurable
    have h := setLIntegral_map (μ := (volume : Measure ℝ)) (measurableSet_Ico (a := T)
      (b := T + a * S)) (measurable_sDen E x c) (by fun_prop : Measurable fun t : ℝ => T + a * t)
    have hpre : (fun t : ℝ => T + a * t) ⁻¹' Ico T (T + a * S) = Ico 0 S := by
      ext t
      simp only [mem_preimage, mem_Ico]
      constructor
      · rintro ⟨h1, h2⟩
        exact ⟨by nlinarith, by nlinarith⟩
      · rintro ⟨h1, h2⟩
        exact ⟨by nlinarith, by nlinarith⟩
    rw [hmap, hpre, Measure.restrict_smul, lintegral_smul_measure] at h
    rw [← h, smul_eq_mul, ← mul_assoc, ENNReal.ofReal_inv_of_pos hα2,
      ENNReal.mul_inv_cancel (ENNReal.ofReal_pos.2 hα2).ne' ENNReal.ofReal_ne_top, one_mul]
  rw [htail]
  unfold sT
  rw [← lintegral_union measurableSet_Ico (Ico_disjoint_Ico_same), Ico_union_Ico_eq_Ico hT hTS]

end Tail

end IGBlueprint.Lib.N1_1
