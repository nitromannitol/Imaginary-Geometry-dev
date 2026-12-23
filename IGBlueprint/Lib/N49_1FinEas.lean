import IGBlueprint.Lib.N49_1FinMov
import IGBlueprint.Lib.N36_2FinWidCod

/-!
# Node 49.1: `DomStep` and `ScaleStep`

Each surviving domain is a component of the complement of a past of the curve, so it is filled in one block. The branch in another scale is
the branch to the scaled target, for each field.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N49_1Fin

open IGBlueprint.Lib.N33_1Fin (dh dh_mem one_sub_ne hasDerivAt_dh)

theorem domStep (F : FineStep) (Wh : WholeStep) : DomStep := by
  intro K hK G u hu
  filter_upwards [pair_ae G F Wh hK hu hu, G.2.2.1] with g L h1 t
  obtain ⟨s, hs, hc⟩ := isComp L.hr hu L.st L.tr L.pu t
  exact (h1.2.2.2.2.1 s hs _ hc).1

theorem scaleStep : ScaleStep := by
  intro K _ v hv s hs g
  have hs1 : (s:ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hs.ne'
  have ha : ((s:ℂ) * v).arg = v.arg := Complex.arg_real_mul v hs
  have hpts : points dWin = D := N33_1Fin.points_dWin
  have hsv : ((s:ℂ) * v) ∈ H := by
    show 0 < ((s:ℂ) * v).im
    rw [Complex.im_ofReal_mul]; exact mul_pos hs hv
  have e1 : Word.bare.circular K ((s:ℂ) * v) = Word.bare.circular K v := by
    simp [Word.circular, Word.bare, ha]
  have e2 : Word.bare.diskConstant K ((s:ℂ) * v) = Word.bare.diskConstant K v := by
    have e0 : Word.bare.mean K ((s:ℂ) * v) = Word.bare.mean K v := by
      rw [N36_2Fin.bare_mean K hsv, N36_2Fin.bare_mean K hv]; unfold N9_5Fin.two; rw [ha]
    simp only [Word.diskConstant, e0, e1]
  have d1 : ∀ w : ℂ, DifferentiableOn ℂ (dh w) D := fun w z hz => (hasDerivAt_dh (one_sub_ne hz)).differentiableAt.differentiableWithinAt
  have b1 : ContinuousOn (fun z : ℂ => -chi K * (π/2 - 2 * (1 - z).arg)) D :=
    continuousOn_const.mul (continuousOn_const.sub ((Cu.arg_cont continuousOn_id fun _ hz => hz).const_smul (2:ℝ)))
  have c1 : ∀ w : ℂ, EqOn (localCoord (diskToHalf w)) (dh w) D := fun w z hz => N33_1Fin.localCoord_diskToHalf hz
  have t1 : ∀ (w : ℂ) (h : HField), diskTargetField K w h = pullAdd dWin (dh w) (fun z : ℂ => -chi K * (π/2 - 2 * (1 - z).arg)) h :=
    fun w h => N14_1.pullAdd_congrOn (hpts ▸ c1 w) (fun _ _ => rfl) h
  have e3 : diskTargetField K v (scaleField s g) = diskTargetField K ((s:ℂ) * v) g := by
    rw [t1, t1]
    have hm : MapsTo (fun z : ℂ => (s:ℂ) * z) H H := fun z hz => by
      show 0 < ((s:ℂ) * z).im
      rw [Complex.im_ofReal_mul]; exact mul_pos hs hz
    have e := N4_6FieldCompose.pullAdd_comp (U := hWin) (V := hWin) (W := dWin) (f := fun z : ℂ => (s:ℂ) * z) (a := 0)
      ((differentiable_const _).mul differentiable_id).differentiableOn (fun z _ w _ e => mul_left_cancel₀ hs1 e) hm continuousOn_const
      (g := dh v) (hpts ▸ d1 v) (hpts ▸ N33_1Fin.injOn_dh hv) (hpts ▸ fun z hz => dh_mem hv hz) (hpts ▸ b1) g
    refine e.trans (N14_1.pullAdd_congrOn (fun z _ => ?_) (fun z _ => by simp) g)
    show (s:ℂ) * dh v z = dh (s*v) z
    unfold dh
    rw [show star ((s:ℂ) * v) = s * star v by simp]; ring
  show IGBlueprint.jointDisk K 0 _ = IGBlueprint.jointDisk K 0 _
  rw [e1, e2, e3]

end IGBlueprint.Lib.N49_1Fin
