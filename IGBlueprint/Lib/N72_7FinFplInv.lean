import IGBlueprint.Lib.N72_7FinFplFix

/-!
# Node 72.7, `LiftStep`: the inverse of the change of the field

`target_neg`: the target `-e` undoes the target `e`. `ti`: the inverse of `tf`. `tf_shift`: a shift commutes with `tf`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N72_7Fin.Fpl

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N42_1Fin IGBlueprint.Lib.N72_7Fin.Fot.Tu IGBlueprint.Lib.N44_2Fin
open InteractingSLE.Sec7.Lemma725RefFull (dilField measurable_dilField)

variable {k e κ : ℝ}

theorem arg_back (he : 0 < e) {z : ℂ} (hz : z ∈ H) : (psi e z + ((-e : ℝ) : ℂ)).arg = π - (z + e).arg := by
  have hs : 0 < (z + e).im := by have h0 : 0 < z.im := hz; simpa using h0
  have hne : z + (e : ℂ) ≠ 0 := fun h => by rw [h] at hs; simp at hs
  have hne' : (e : ℂ) + z ≠ 0 := by rwa [add_comm]
  have h1 : psi e z + ((-e : ℝ) : ℂ) = -(((e ^ 2 : ℝ) : ℂ) * (z + e)⁻¹) := by
    rw [psi_val (H_ne' hz)]; push_cast; field_simp; ring
  have h2 : (((e ^ 2 : ℝ) : ℂ) * (z + e)⁻¹).im < 0 := by
    rw [Complex.im_ofReal_mul, Complex.inv_im]
    exact mul_neg_of_pos_of_neg (by positivity) (div_neg_of_neg_of_pos (neg_neg_of_pos hs) (Complex.normSq_pos.2 hne))
  rw [h1, Complex.arg_neg_eq_arg_add_pi_of_im_neg h2, Complex.arg_real_mul _ (by positivity), Complex.arg_inv,
    ite_eq_right fun h => hs.ne' (Complex.arg_eq_pi_iff.1 h).2]
  ring

theorem psi_neg (he : 0 < e) {z : ℂ} (hz : z ∈ H) : psi (-e) (psi e z) = z := by
  have hs : 0 < (z + e).im := by have h0 : 0 < z.im := hz; simpa using h0
  have hne : (e : ℂ) + z ≠ 0 := fun h => by rw [add_comm, h] at hs; simp at hs
  have hce : (e : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 he.ne'
  rw [psi_val (H_ne' (psi_H he.ne' hz)), psi_val (H_ne' hz)]
  push_cast
  have h1 : -(e : ℂ) + e * z / (e + z) = -(e : ℂ) ^ 2 / (e + z) := by field_simp; ring
  rw [h1]; field_simp

theorem target_neg (he : 0 < e) (h : HField) : targetField k (-e) (targetField k e h) = h := by
  have hn : -e ≠ 0 := neg_ne_zero.2 he.ne'
  have h1 := N4_6FieldCompose.pullAdd_comp (U := hWin) (V := hWin) (W := hWin) (f := psi e) (g := psi (-e))
    (a := fun z => -chi k * targetArgument e z) (b := fun z => -chi k * targetArgument (-e) z)
    (fun z hz => (psi_deriv (H_ne' hz)).differentiableAt.differentiableWithinAt)
    (fun z hz y hy h => psi_inj he.ne' (H_ne' hz) (H_ne' hy) h) (fun z hz => psi_H he.ne' hz)
    (continuousOn_const.mul N33_1FinBd.cont_targetArgument)
    (fun z hz => (psi_deriv (H_ne' hz)).differentiableAt.differentiableWithinAt)
    (fun z hz y hy h => psi_inj hn (H_ne' hz) (H_ne' hy) h) (fun z hz => psi_H hn hz)
    (continuousOn_const.mul N33_1FinBd.cont_targetArgument) h
  refine h1.trans ?_
  have hback : ∀ z ∈ H, psi e (psi (-e) z) = z := fun z hz => by
    refine psi_inj hn (H_ne' (psi_H he.ne' (psi_H hn hz))) (H_ne' hz) ?_
    rw [psi_neg he (psi_H hn hz)]
  rw [N29_1.pullAdd_eqOn (f' := fun z => z + ((0 : ℝ) : ℂ)) (g' := fun _ => 0) (fun z hz => ?_) (fun z hz => ?_), pullAdd_zero]
  · show psi e (psi (-e) z) = _
    rw [hback z hz]; simp
  · have h2 := arg_back he (psi_H hn hz)
    rw [hback z hz] at h2
    show -chi k * targetArgument e (psi (-e) z) + -chi k * targetArgument (-e) z = 0
    unfold targetArgument
    rw [h2, ite_eq_right (not_lt.2 he.le), ite_eq_left (by linarith : -e < 0)]
    ring

/-- The inverse of `tf e κ k`. -/
def ti (e k : ℝ) (hκ : 0 < κ) (h : HField) : HField := targetField k (-e) (dilField hκ h)

theorem measurable_ti (he : 0 < e) (hκ : 0 < κ) : Measurable (ti e k hκ) :=
  (N33_1FinBd.measurable_targetField (neg_ne_zero.2 he.ne')).comp (measurable_dilField _)

theorem ti_tf (he : 0 < e) (hκ : 0 < κ) (h : HField) : ti e k hκ (tf e κ k h) = h := by
  have h1 : (0 : ℝ) < κ * κ⁻¹ := by rw [mul_inv_cancel₀ hκ.ne']; exact one_pos
  unfold ti
  rw [tf_eq he hκ, ExtWangWuLevel.dilField_dilField hκ (inv_pos.2 hκ) h1, ExtWangWuLevel.dilField_eq_pull,
    ExtWangWuLevel.pull_congr (m' := fun z => z + ((0 : ℝ) : ℂ)) (fun z _ => by rw [mul_inv_cancel₀ hκ.ne']; simp)]
  unfold ExtWangWuLevel.pull
  rw [pullAdd_zero, target_neg he]

theorem tf_shift (he : 0 < e) (hκ : 0 < κ) (h : HField) (c : ℝ) : tf e κ k (shift h c) = shift (tf e κ k h) c := by
  rw [tf_eq he hκ, tf_eq he hκ]
  have h1 : targetField k e (shift h c) = shift (targetField k e h) c := by
    have h2 := PlaneTurn.pullAdd_shift (U := hWin) (V := hWin) (f := psi e) (fun z hz => (psi_deriv (H_ne' hz)).differentiableAt.differentiableWithinAt)
      (fun z hz y hy h => psi_inj he.ne' (H_ne' hz) (H_ne' hy) h) (fun z hz => psi_H he.ne' hz)
      (g := fun z => -chi k * targetArgument e z) (continuousOn_const.mul N33_1FinBd.cont_targetArgument) c 0
      (g' := fun z => -chi k * targetArgument e z) (fun _ _ => (sub_zero _).symm) h
    rw [sub_zero] at h2
    exact h2
  rw [h1, ExtWangWuLevel.dilField_eq_pull, ExtWangWuLevel.dilField_eq_pull]
  refine ExtWangWuLevel.pull_shift (by fun_prop) (fun z _ y _ h => ?_) (fun z hz => ?_) _ _
  · exact mul_right_cancel₀ (b := ((κ⁻¹ : ℝ) : ℂ)⁻¹) (inv_ne_zero (Complex.ofReal_ne_zero.2 (inv_ne_zero hκ.ne'))) (by simpa only [div_eq_mul_inv] using h)
  · have h3 := mul_H hκ hz
    simpa [mul_comm] using h3

end IGBlueprint.Lib.N72_7Fin.Fpl
