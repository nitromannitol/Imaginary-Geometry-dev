import MoT.S04L5AA
import MoT.S03F3B

/-!
# 4.L6, part A: the radial factor on a unit band

`wS a x X = sup_{x ≤ t ≤ x+1} e^{a X(t)}`. For two-sided Brownian motion of rate `v` its mean on `[-j-1,-j]` and on `[j,j+1]` is at most
`C e^{a² v j/2}` (value at the end nearer to `0`, and independent increments).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

namespace MoT.S04L6

open S04L1 (measurable_eval incr measurable_incr)
open S04L5A (gSup le_gSup measurable_gSup lintegral_gSup_lt_top)
open S03F3 (radLaw radPath)

/-- `sup_{x ≤ t ≤ x+1} e^{a X(t)}`. -/
def wS (a x : ℝ) (X : C(ℝ, ℝ)) : ℝ≥0∞ := ⨆ s : ℝ, ENNReal.ofReal (Real.exp (a * X (x + min (max s 0) 1)))

theorem le_wS (a : ℝ) {x t : ℝ} (X : C(ℝ, ℝ)) (ht : t ∈ Icc x (x + 1)) : ENNReal.ofReal (Real.exp (a * X t)) ≤ wS a x X := by
  have h := le_iSup (fun s : ℝ => ENNReal.ofReal (Real.exp (a * X (x + min (max s 0) 1)))) (t - x)
  rwa [max_eq_left (by linarith [ht.1]), min_eq_left (by linarith [ht.2]), add_sub_cancel] at h

theorem wS_le {a x : ℝ} {X : C(ℝ, ℝ)} {M : ℝ≥0∞} (h : ∀ t ∈ Icc x (x + 1), ENNReal.ofReal (Real.exp (a * X t)) ≤ M) : wS a x X ≤ M :=
  iSup_le fun s => h _ ⟨by have : 0 ≤ min (max s 0) 1 := le_min (le_max_right _ _) zero_le_one
                           linarith, by linarith [min_le_right (max s 0) 1]⟩

theorem measurable_wS (a x : ℝ) : Measurable (wS a x) :=
  (lowerSemicontinuous_iSup fun s =>
    (show Continuous fun X : C(ℝ, ℝ) => ENNReal.ofReal (Real.exp (a * X (x + min (max s 0) 1))) from
      ENNReal.continuous_ofReal.comp (by fun_prop)).lowerSemicontinuous).measurable

theorem wS_lt_top (a x : ℝ) (X : C(ℝ, ℝ)) : wS a x X < ⊤ := by
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := x) (b := x + 1)).bddAbove_image
    (f := fun t => Real.exp (a * X t)) (by fun_prop)
  exact (wS_le fun t ht => ENNReal.ofReal_le_ofReal (hM (mem_image_of_mem _ ht))).trans_lt ENNReal.ofReal_lt_top

/-- One half of the path on `[j, j+1]`. -/
def hB (c : ℝ) (j : ℕ) (w : HalfPath) : ℝ≥0∞ := ENNReal.ofReal (Real.exp (c * w (j : ℝ≥0))) * gSup |c| (incr j w)

theorem measurable_hB (c : ℝ) (j : ℕ) : Measurable (hB c j) :=
  ((show Measurable fun x : ℝ => ENNReal.ofReal (Real.exp (c * x)) by fun_prop).comp (measurable_eval _)).mul
    ((measurable_gSup _).comp (measurable_incr _))

theorem le_hB (c : ℝ) (j : ℕ) (w : HalfPath) {t : ℝ≥0} (ht : t ∈ Icc (j : ℝ≥0) (j + 1)) :
    ENNReal.ofReal (Real.exp (c * w t)) ≤ hB c j w := by
  obtain ⟨s, rfl⟩ := exists_add_of_le ht.1
  have hs : s ≤ 1 := le_of_add_le_add_left ht.2
  refine le_trans ?_ (mul_le_mul_right (le_gSup |c| (incr j w) hs) _)
  rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
  refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
  have hi : incr j w s = w (j + s) - w j := rfl
  have h1 : c * incr j w s ≤ |c| * |incr j w s| := by rw [← abs_mul]; exact le_abs_self _
  have h2 : c * w (j + s) = c * w j + c * incr j w s := by rw [hi]; ring
  linarith

theorem lintegral_hB (c : ℝ) (j : ℕ) :
    ∫⁻ w, hB c j w ∂wiener = ENNReal.ofReal (Real.exp (c ^ 2 / 2 * j)) * ∫⁻ w, gSup |c| w ∂wiener := by
  have hf : Measurable fun x : ℝ => ENNReal.ofReal (Real.exp (c * x)) := by fun_prop
  have h := S04L1.lintegral_eval_incr (j : ℝ≥0) (F := fun p => ENNReal.ofReal (Real.exp (c * p.1)) * gSup |c| p.2)
    ((hf.comp measurable_fst).mul ((measurable_gSup _).comp measurable_snd))
  have hi : Integrable (fun x : ℝ => Real.exp (c * x)) (gaussianReal 0 (j : ℝ≥0)) := integrable_exp_mul_gaussianReal _
  have hm : ∫ x, Real.exp (c * x) ∂gaussianReal 0 (j : ℝ≥0) = Real.exp (c ^ 2 / 2 * j) := by
    have := congrFun (mgf_id_gaussianReal (μ := 0) (v := (j : ℝ≥0))) c
    simp only [mgf, id] at this
    rw [this]; congr 1; push_cast; ring
  unfold hB
  rw [S04L1.wiener_eq', h, ← hm, ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun x => (Real.exp_pos _).le), ← lintegral_mul_const _ hf]
  refine lintegral_congr fun z => ?_
  exact lintegral_const_mul (ENNReal.ofReal (Real.exp (c * z))) (measurable_gSup |c|)

/-- **The radial factor**, on the bands `[-j-1,-j]` and `[j,j+1]`. -/
theorem lintegral_wS {v : ℝ} (hv : 0 ≤ v) (a : ℝ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ j : ℕ,
    ∫⁻ X, wS a (-(j + 1)) X ∂radLaw v ≤ ENNReal.ofReal (C * Real.exp (a ^ 2 * v / 2 * j)) ∧
    ∫⁻ X, wS a j X ∂radLaw v ≤ ENNReal.ofReal (C * Real.exp (a ^ 2 * v / 2 * j)) := by
  set c := a * √v with hc
  have hc2 : c ^ 2 = a ^ 2 * v := by rw [hc, mul_pow, Real.sq_sqrt hv]
  have hK := lintegral_gSup_lt_top |c|
  have hz : ∀ᵐ w : HalfPath ∂wiener, w 0 = 0 := isWiener_wiener.toIsPreBrownianReal.eval_zero_ae_eq_zero
  have p1 : MeasurePreserving (fun b : TwoSided => b.1) twoSided wiener :=
    (measurePreserving_fst (μ := wiener) (ν := wiener)).comp S03F3.twoSided_pair
  have p2 : MeasurePreserving (fun b : TwoSided => b.2.1 0) twoSided wiener :=
    (measurePreserving_snd (μ := wiener) (ν := wiener)).comp S03F3.twoSided_pair
  have fin : ∀ j : ℕ, ∫⁻ w, hB c j w ∂wiener =
      ENNReal.ofReal ((∫⁻ w, gSup |c| w ∂wiener).toReal * Real.exp (a ^ 2 * v / 2 * j)) := fun j => by
    rw [lintegral_hB, hc2, mul_comm, ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hK.ne]
  refine ⟨(∫⁻ w, gSup |c| w ∂wiener).toReal, ENNReal.toReal_nonneg, fun j => ⟨?_, ?_⟩⟩
  · rw [← fin, ← p2.lintegral_comp (measurable_hB c j), radLaw, lintegral_map (measurable_wS _ _) (S03F3.measurable_radPath v)]
    refine lintegral_mono_ae ?_
    filter_upwards [p2.quasiMeasurePreserving.ae hz] with b hb
    refine wS_le fun t ht => ?_
    have ht0 : 0 ≤ -t := by have := ht.2; have : (0 : ℝ) ≤ j := j.cast_nonneg; linarith
    have e : a * radPath v b t = c * b.2.1 0 (-t).toNNReal := by
      show a * (√v * ((b.1 t.toNNReal - b.1 0) + (b.2.1 0 (-t).toNNReal - b.2.1 0 0))) = _
      rw [Real.toNNReal_of_nonpos (by linarith), hb, hc]; ring
    rw [e]
    refine le_hB c j _ ⟨?_, ?_⟩
    · rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ ht0, NNReal.coe_natCast]; linarith [ht.2]
    · rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ ht0]; push_cast; linarith [ht.1]
  · rw [← fin, ← p1.lintegral_comp (measurable_hB c j), radLaw, lintegral_map (measurable_wS _ _) (S03F3.measurable_radPath v)]
    refine lintegral_mono_ae ?_
    filter_upwards [p1.quasiMeasurePreserving.ae hz] with b hb
    refine wS_le fun t ht => ?_
    have ht0 : 0 ≤ t := (Nat.cast_nonneg j).trans ht.1
    have e : a * radPath v b t = c * b.1 t.toNNReal := by
      show a * (√v * ((b.1 t.toNNReal - b.1 0) + (b.2.1 0 (-t).toNNReal - b.2.1 0 0))) = _
      rw [Real.toNNReal_of_nonpos (by linarith : -t ≤ 0), hb, hc]; ring
    rw [e]
    refine le_hB c j _ ⟨?_, ?_⟩
    · rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ ht0, NNReal.coe_natCast]; exact ht.1
    · rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ ht0]; push_cast; exact ht.2

/-- Four bands: `-j-3 ≤ t ≤ -j+1`. -/
def wW (a : ℝ) (j : ℕ) (X : C(ℝ, ℝ)) : ℝ≥0∞ := wS a (-j - 3) X + wS a (-j - 2) X + (wS a (-j - 1) X + wS a (-j) X)

theorem measurable_wW (a : ℝ) (j : ℕ) : Measurable (wW a j) :=
  ((measurable_wS _ _).add (measurable_wS _ _)).add ((measurable_wS _ _).add (measurable_wS _ _))

theorem le_wW (a : ℝ) {j : ℕ} {t : ℝ} (X : C(ℝ, ℝ)) (ht : t ∈ Icc (-(j : ℝ) - 3) (-j + 1)) :
    ENNReal.ofReal (Real.exp (a * X t)) ≤ wW a j X := by
  unfold wW
  rcases le_total t (-(j : ℝ) - 2) with h | h
  · exact (le_wS a X ⟨ht.1, by linarith⟩).trans (le_self_add.trans le_self_add)
  rcases le_total t (-(j : ℝ) - 1) with h' | h'
  · exact (le_wS a X ⟨h, by linarith⟩).trans (le_add_self.trans le_self_add)
  rcases le_total t (-(j : ℝ)) with h'' | h''
  · exact (le_wS a X ⟨h', by linarith⟩).trans (le_self_add.trans le_add_self)
  · exact (le_wS a X ⟨h'', ht.2⟩).trans (le_add_self.trans le_add_self)

theorem lintegral_wW {v : ℝ} (hv : 0 ≤ v) (a : ℝ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ j : ℕ,
    ∫⁻ X, wW a j X ∂radLaw v ≤ ENNReal.ofReal (C * Real.exp (a ^ 2 * v / 2 * j)) := by
  obtain ⟨C, hC, h⟩ := lintegral_wS hv a
  set b := a ^ 2 * v / 2 with hb
  have hb0 : 0 ≤ b := by positivity
  have mono : ∀ i j : ℕ, i ≤ j + 2 → ENNReal.ofReal (C * Real.exp (b * i)) ≤ ENNReal.ofReal (C * Real.exp (b * 2) * Real.exp (b * j)) :=
    fun i j hij => by
      refine ENNReal.ofReal_le_ofReal ?_
      rw [mul_assoc, ← Real.exp_add]
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hC
      have : (i : ℝ) ≤ j + 2 := by exact_mod_cast hij
      nlinarith
  refine ⟨4 * (C * Real.exp (b * 2)), by positivity, fun j => ?_⟩
  have h1 : ∫⁻ X, wS a (-j - 3) X ∂radLaw v ≤ ENNReal.ofReal (C * Real.exp (b * 2) * Real.exp (b * j)) := by
    have := (h (j + 2)).1
    rw [show -(((j + 2 : ℕ) : ℝ) + 1) = -(j : ℝ) - 3 by push_cast; ring] at this
    exact this.trans (mono _ _ le_rfl)
  have h2 : ∫⁻ X, wS a (-j - 2) X ∂radLaw v ≤ ENNReal.ofReal (C * Real.exp (b * 2) * Real.exp (b * j)) := by
    have := (h (j + 1)).1
    rw [show -(((j + 1 : ℕ) : ℝ) + 1) = -(j : ℝ) - 2 by push_cast; ring] at this
    exact this.trans (mono _ _ (by omega))
  have h3 : ∫⁻ X, wS a (-j - 1) X ∂radLaw v ≤ ENNReal.ofReal (C * Real.exp (b * 2) * Real.exp (b * j)) := by
    have := (h j).1
    rw [show -((j : ℝ) + 1) = -(j : ℝ) - 1 by ring] at this
    exact this.trans (mono _ _ (by omega))
  have h4 : ∫⁻ X, wS a (-j) X ∂radLaw v ≤ ENNReal.ofReal (C * Real.exp (b * 2) * Real.exp (b * j)) := by
    rcases j with _ | i
    · have := (h 0).2
      simp only [Nat.cast_zero, neg_zero] at this ⊢
      exact this.trans (by simpa using mono 0 0 (by omega))
    · have := (h i).1
      rw [show -((i : ℝ) + 1) = -((i + 1 : ℕ) : ℝ) by push_cast; ring] at this
      exact this.trans (mono _ _ (by omega))
  unfold wW
  rw [lintegral_add_left (show Measurable fun X => wS a (-j - 3) X + wS a (-j - 2) X from (measurable_wS _ _).add (measurable_wS _ _)),
    lintegral_add_left (measurable_wS _ _), lintegral_add_left (measurable_wS _ _)]
  refine (add_le_add (add_le_add h1 h2) (add_le_add h3 h4)).trans (le_of_eq ?_)
  have p : 0 ≤ C * Real.exp (b * 2) * Real.exp (b * j) := by positivity
  rw [← ENNReal.ofReal_add p p, ← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1; ring

end MoT.S04L6
