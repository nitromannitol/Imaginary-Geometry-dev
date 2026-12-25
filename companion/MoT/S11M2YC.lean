import MoT.S11M2E
import MoT.S11M2YA
import MoT.S11M2YB
import MoT.S03A2MB

/-!
# 11.Y, part C: the bump, and the null set of its sizes at one fixed field (no probability)

`bmp`: a smooth bump about `-1/2`, equal to one on the ball of radius `1/20` and zero off the ball of radius `1/10`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S11M2

open Anc Sk11

def bmp : ContDiffBump (-1 / 2 : ℂ) := ⟨1 / 20, 1 / 10, by norm_num, by norm_num⟩

theorem bmp_cont : Continuous bmp := bmp.continuous
theorem bmp_nonneg (z : ℂ) : 0 ≤ bmp z := bmp.nonneg
theorem bmp_le_one (z : ℂ) : bmp z ≤ 1 := bmp.le_one

theorem bmp_zero {z : ℂ} (h : 1 / 10 ≤ ‖z - (-1 / 2)‖) : bmp z = 0 :=
  bmp.zero_of_le_dist (by rw [dist_eq_norm]; exact h)

theorem dist_real (x : ℝ) : ‖(x : ℂ) - (-1 / 2)‖ = |x + 1 / 2| := by
  have e : (x : ℂ) - (-1 / 2) = ((x + 1 / 2 : ℝ) : ℂ) := by push_cast; ring
  rw [e, Complex.norm_real, Real.norm_eq_abs]

theorem bmp_right {x : ℝ} (h : 0 ≤ x) : bmp (x : ℂ) = 0 :=
  bmp_zero (by rw [dist_real, abs_of_nonneg (by linarith)]; linarith)

theorem bmp_one {x : ℝ} (h : x ∈ Icc (-11 / 20 : ℝ) (-9 / 20)) : bmp (x : ℂ) = 1 := by
  refine bmp.one_of_mem_closedBall ?_
  rw [mem_closedBall_iff_norm, dist_real, abs_le]
  constructor
  · show -(1 / 20 : ℝ) ≤ _; linarith [h.1]
  · show _ ≤ (1 / 20 : ℝ); linarith [h.2]

/-- The direction of the shift. -/
def bmpF (s : ℝ) : HField := regular hWin fun z => s * bmp z

theorem cont_sb (s : ℝ) : Continuous fun z : ℂ => s * bmp z := continuous_const.mul bmp_cont

theorem offBump_le : offBump ≤ hWin := by
  intro z hz
  exact (interior_subset (s := H \ Metric.closedBall (-1 / 2 : ℂ) (1 / 10)) hz).1

/-- The shift is not seen off the ball. -/
theorem rest_bmp (h : HField) (s : ℝ) : restrictField offBump (h + bmpF s) = restrictField offBump h := by
  rw [S03S2.rest_add offBump_le, bmpF, S03A2M.rest_reg offBump_le (cont_sb s).continuousOn]
  refine DFunLike.ext _ _ fun φ => ?_
  rw [S03S2.add_app, S03A2.reg_apply (cont_sb s).continuousOn]
  have : ∀ w, s * bmp w * φ w = 0 := fun w => by
    by_cases hw : w ∈ tsupport φ
    · have h1 : w ∈ H \ Metric.closedBall (-1 / 2 : ℂ) (1 / 10) := interior_subset (φ.tsupport_subset hw)
      have h2 : 1 / 10 < ‖w - (-1 / 2)‖ := not_le.1 fun hle => h1.2 (mem_closedBall_iff_norm.2 hle)
      rw [bmp_zero h2.le, mul_zero, zero_mul]
    · rw [image_eq_zero_of_notMem_tsupport hw, mul_zero]
  simp only [this, integral_zero, add_zero]

/-- The access of the shifted field is in the bad set. -/
def Bad (γ : ℝ) (A : Set (Fld offBump × ℝ)) : Set HField :=
  {h | 0 < acc (qLenOn γ offTwo h) ∧ (restrictField offBump h, acc (qLenOn γ offTwo h)) ∈ A}

theorem open_two : IsOpen offTwo := (Set.toFinite _).isClosed.isOpen_compl

/-- **At one field, the sizes `s` of the bump for which the shifted field is bad form a null set.** -/
theorem bad_null {γ : ℝ} (hγ : 0 < γ) {h : HField} (H : EdgeRule γ hWin offTwo h) (h0 : qLenOn γ offTwo h offTwoᶜ = 0)
    (hd : diffuseSupport offTwo (qLenOn γ offTwo h)) (hf : ∀ a b, qLenOn γ offTwo h (Icc a b) < ⊤) {A : Set (Fld offBump × ℝ)}
    (hA : ∀ᵐ u ∂(qLenOn γ offTwo h).restrict (Ioi 0), (restrictField offBump h, u) ∉ A) : ∀ᵐ s : ℝ, h + bmpF s ∉ Bad γ A := by
  set ν := qLenOn γ offTwo h with hν
  set N : Set ℝ := {u | (restrictField offBump h, u) ∈ A} ∩ Ioi 0 with hN
  have hN0 : ν N = 0 := by
    have h1 : ν.restrict (Ioi 0) {u | (restrictField offBump h, u) ∈ A} = 0 := by
      have h2 := ae_iff.1 hA
      simp only [not_not] at h2
      exact h2
    rwa [Measure.restrict_apply' measurableSet_Ioi] at h1
  have hZ := null_image hd.1 hf hN0
  have hJs : Icc (-11 / 20 : ℝ) (-9 / 20) ⊆ Icc (-1) 0 := Icc_subset_Icc (by norm_num) (by norm_num)
  have hJp : 0 < ν (Icc (-11 / 20 : ℝ) (-9 / 20)) := by
    refine (hd.2 (Ioo (-11 / 20) (-9 / 20)) (fun x hx => ?_) isOpen_Ioo (nonempty_Ioo.2 (by norm_num))).trans_le (measure_mono Ioo_subset_Icc_self)
    rintro (rfl | rfl)
    · linarith [hx.1]
    · linarith [hx.2]
  have hm : Measurable fun x : ℝ => bmp (x : ℂ) := (bmp_cont.comp Complex.continuous_ofReal).measurable
  have hw := wl_null (ν := ν) (b := γ / 2) (e := fun x : ℝ => bmp (x : ℂ)) (hf _ _) (by positivity) (fun x => bmp_nonneg _)
    (fun x => bmp_le_one _) hm measurableSet_Icc (fun x hx => bmp_one hx) hJs hJp hZ
  filter_upwards [hw] with s hs hb
  have hr : ∀ B, MeasurableSet B → qLenOn γ offTwo (h + bmpF s) B = ∫⁻ x in B, ENNReal.ofReal (Real.exp (γ / 2 * (s * bmp (x : ℂ)))) ∂ν :=
    fun B hB => rule_id open_two H h0 (cont_sb s).continuousOn hB
  have e1 : ∀ u, qLenOn γ offTwo (h + bmpF s) (Icc 0 u) = ν (Icc 0 u) := fun u => by
    rw [hr _ measurableSet_Icc, setLIntegral_congr_fun measurableSet_Icc (g := fun _ => 1) fun x hx => by
      simp only [bmp_right hx.1, mul_zero, Real.exp_zero, ENNReal.ofReal_one], setLIntegral_one]
  obtain ⟨b1, b2⟩ := hb
  rw [rest_bmp] at b2
  have hc : Continuous fun u => qLenOn γ offTwo (h + bmpF s) (Icc 0 u) := by
    simp_rw [e1]; exact (cont_len hd.1 hf).2
  have e2 := acc_eq hc b1
  rw [e1, hr _ measurableSet_Icc] at e2
  exact hs ⟨_, ⟨b2, b1⟩, congrArg ENNReal.toReal e2⟩

end MoT.S11M2
