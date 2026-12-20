import IGBlueprint.Lib.N29_4ForceWordRead

set_option autoImplicit false
noncomputable section
open Set Filter Topology Complex Metric
open scoped NNReal

namespace IGBlueprint.Lib.N29_4
open IGBlueprint InteractingSLE InteractingSLE.MartChar.RealFlow

/-- Marks outside the swallowed extent are strictly separated from the
support end. -/
theorem mark_strict_beyond_extent {a : HalfPath} (ha : a.valid) {t : ℝ≥0} (ht : 0 < t)
    {W : ℝ → ℝ} (hW : Continuous W) (hW0 : W 0 = 0)
    (hK : QuantumZipper.fwdHull W (a.cap t) = fillH (a.track t)) (side : Side) {x : ℝ}
    (hx : 0 ≤ side.sign*x) (hxB : a.extent side t < |x|) :
    side.sign*a.edge side t < side.sign*a.mark side x t := by
  let σ := side.sign
  let Ws := fun u => σ*W u
  have hσ : σ = 1 ∨ σ = -1 := by cases side <;> simp [σ,Side.sign]
  have hB : 0 ≤ a.extent side t := N29_3M.extent_nonneg ha.1 ha.2.1 hσ t
  have hx' : |x| = σ*x := by
    rcases hσ with h|h
    · rw [h,one_mul]; exact abs_of_nonneg (by simpa [σ,h] using hx)
    · rw [h,neg_one_mul]; exact abs_of_nonpos (by have h' := hx; change 0 ≤ σ*x at h'; rw [h] at h'; linarith)
  rw [hx'] at hxB
  let y := (a.extent side t+σ*x)/2
  have hy : a.extent side t < y := by dsimp [y]; linarith
  have hy' : y < σ*x := by dsimp [y]; linarith
  have hy0 : 0 < y := hB.trans_lt hy
  have hAlive := (alive_iff_extent ha ht hW hW0 hK side hy0).2 hy
  have hAlive' := (alive_iff_extent ha ht hW hW0 hK side (hy0.trans hy')).2 hxB
  have hWs : Continuous Ws := continuous_const.mul hW
  have h0 := actual_mark_eq_signed_rightImg ha ht hW hW0 hK side (x := 0) (by simp)
  have h1 := actual_mark_eq_signed_rightImg ha ht hW hW0 hK side hx
  have hm0 : a.mark side 0 t = a.edge side t := by unfold HalfPath.mark; simp [hB]
  rw [hm0,mul_zero] at h0
  rw [h0,h1,rightImg_eq_gImg hWs (a.cap t).coe_nonneg hAlive']
  refine (rightImg_le_gImg hWs (a.cap t).coe_nonneg hy0 hAlive).trans_lt ?_
  have h := (cflow_lt_and_sub_le hWs hAlive hy' (a.cap t).coe_nonneg
    ⟨(a.cap t).coe_nonneg,le_rfl⟩).1
  unfold gImg
  linarith

/-- The entire colliding group in the augmented word is either empty
or the actual cumulative word up to this side's swallowed extent,
including the extra edge coefficient. -/
theorem actual_augmented_collider {a : HalfPath} (ha : a.valid) {w : Word} (hw : w.legal)
    {t : ℝ≥0} (ht : 0 < t) {W : ℝ → ℝ} (hW : Continuous W) (hW0 : W 0 = 0)
    (hK : QuantumZipper.fwdHull W (a.cap t) = fillH (a.track t))
    (v e : ℝ) (hv : v ∈ Icc (a.edge .left t) (a.edge .right t)) (side : Side) :
    (∑ i ∈ Finset.univ.filter (fun i : Fin ((w.atSide side).length+1) => a.mark side (augX w side i) t = v),
      augRho w side e i) =
      if a.edge side t = v then side.sign*e+w.cum side (a.extent side t) else 0 := by
  have hσ : side.sign = 1 ∨ side.sign = -1 := by cases side <;> simp [Side.sign]
  have hB : 0 ≤ a.extent side t := N29_3M.extent_nonneg ha.1 ha.2.1 hσ t
  have hle : side.sign*v ≤ side.sign*a.edge side t := by
    cases side
    · simpa [Side.sign] using hv.1
    · simpa [Side.sign] using hv.2
  have hmark (i : Fin ((w.atSide side).length+1)) :
      a.mark side (augX w side i) t = v ↔
        (a.edge side t = v ∧ |augX w side i| ≤ a.extent side t) := by
    by_cases h : |augX w side i| ≤ a.extent side t
    · simp [HalfPath.mark,h]
    · have hsep := mark_strict_beyond_extent ha ht hW hW0 hK side (augX_side hw side i) (lt_of_not_ge h)
      refine ⟨fun he => ?_,by simp [h]⟩
      rw [he] at hsep
      exact (not_lt_of_ge hle hsep).elim
  rw [Finset.sum_filter]
  simp_rw [hmark]
  by_cases he : a.edge side t = v
  · simp only [he,true_and,if_true]
    rw [Fin.sum_univ_succ]
    simp only [augX,augRho,Fin.cases_zero,Fin.cases_succ,abs_zero,hB,if_true,Word.cum]
    rfl
  · simp [he]

end IGBlueprint.Lib.N29_4
