import IGBlueprint.Lib.N63_3FinAEdg

/-!
# Node 63.3: the walls of the upper disk

`c_wall`: the outward chart of the upper disk maps the half-line of the side `e` to the arm of the side `e` of the first label, and the arm runs towards
the origin.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N63_3Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N28_4Fin (Nice)

variable {d : Host} {s : Side}

/-- The rays of the label `l`. -/
def Rl (d : Host) (l : ℕ) (E : Side → PlaneRay) : Prop := ∀ s, Nice (E s) ∧ ∃ n : ℤ, d.b.ray l s = ((E s).addIndex n).sequence

theorem lens_wall_r {l : Lens} {k : ℝ} {W : Walls} (hl : l.atWalls k W .right) {A B : PlaneRay} (nA : Nice A) (nB : Nice B) {a b : ℤ}
    (w1 : W.1 = (A.addIndex a).sequence) (w2 : W.2 = (B.addIndex b).sequence) :
    ∃ τ σ, N29_7Fin.Walls l.liftMap (N29_11Fin.line B (b + 0)) (N29_11Fin.line A (a + 0)) τ σ := by
  have e1 := N34_5Fin.sheet_pos nB (.flow k 0 0) (-π/2) b 0
  have e2 := N34_5Fin.sheet_pos nA (.flow k 0 0) (π/2) a 0
  have hinc : l.incident (sheets (.flow k 0 0) (-π/2) W.2 0) (sheets (.flow k 0 0) (π/2) W.1 0) := hl.1
  rw [w1, w2] at hinc
  have h := N29_7Fin.exists_walls (by rw [e1]; exact N29_11Fin.properLine nB _) (by rw [e2]; exact N29_11Fin.properLine nA _) hinc.1 hinc.2.2
  rw [e1, e2] at h
  exact h.2

theorem inv_ray {e : Side} {y : ℝ} (hy : y ∈ e.ray) : -y⁻¹ ∈ e.opp.ray := by
  cases e with
  | left => exact N29_7Fin.mem_ray.1.2 (by have := inv_lt_zero.2 (N29_7Fin.mem_ray.2.1 hy); linarith)
  | right => exact N29_7Fin.mem_ray.2.2 (by have := inv_pos.2 (N29_7Fin.mem_ray.1.1 hy); linarith)

theorem ray_ne {e : Side} {y : ℝ} (hy : y ∈ e.ray) : y ≠ 0 := fun h => by
  have h1 : 0 < e.sign * y := hy
  rw [h, mul_zero] at h1; exact lt_irrefl _ h1

/-- **The walls of the upper disk.** -/
theorem c_wall (C : Ctx d) {E : Side → PlaneRay} (hE : Rl d d.i E) (e : Side) :
    ∃ T : ℝ → ℝ, ContinuousOn T e.ray ∧ StrictAntiOn (fun y => e.sign * T y) e.ray ∧
      ∀ y ∈ e.ray, d.outC (realPt y) = pt (N28_4Fin.pos (E e) d.z (T y)) := by
  obtain ⟨m, n, w1, w2⟩ := N63_1Fin.wall_idx hE
  have hw : d.C.atWalls d.k (d.b.walls d.i) .right := C.hc.2.1
  obtain ⟨τ, σ, hW⟩ := lens_wall_r hw (hE .right).1 (hE .left).1 w1 w2
  have hch : ∀ y : ℝ, y ≠ 0 → d.outC (realPt y) = pt (Complex.exp (d.C.liftMap ((-y⁻¹ : ℝ) : ℂ)) + d.z) := fun y hy => by
    show d.C.chartAt d.z (exchange (realPt y)) = _
    rw [N9_4Fin.exch_real hy]
    exact N50_2Fin.chart_cl hw.1.1 C.S.cptC _ (N7_3Fin.realPt_mem _)
  have hinv : ContinuousOn (fun y : ℝ => -y⁻¹) e.ray := (continuousOn_inv₀.mono fun y hy => ray_ne hy).neg
  have hmon : ∀ y ∈ e.ray, ∀ y' ∈ e.ray, y < y' → -y⁻¹ < -y'⁻¹ := fun y hy y' hy' h => by
    cases e with
    | left => exact neg_lt_neg ((inv_lt_inv_of_neg (N29_7Fin.mem_ray.2.1 hy') (N29_7Fin.mem_ray.2.1 hy)).2 h)
    | right => exact neg_lt_neg ((inv_lt_inv₀ (N29_7Fin.mem_ray.1.1 hy') (N29_7Fin.mem_ray.1.1 hy)).2 h)
  cases e with
  | left =>
    have r1 : Side.right.ray = Ioi 0 := ext fun x => N29_7Fin.mem_ray.1
    refine ⟨fun y => τ (-y⁻¹), (r1 ▸ hW.rc : ContinuousOn τ Side.right.ray).comp hinv fun y hy => inv_ray hy, fun y hy y' hy' h => ?_, fun y hy => ?_⟩
    · have := hW.rm (N29_7Fin.mem_ray.1.1 (inv_ray hy)) (N29_7Fin.mem_ray.1.1 (inv_ray hy')) (hmon y hy y' hy' h)
      show (-1 : ℝ) * τ (-y'⁻¹) < (-1) * τ (-y⁻¹); linarith
    · rw [hch y (ray_ne hy), hW.right _ (N29_7Fin.mem_ray.1.1 (inv_ray hy))]
      exact congrArg pt (N31_6Fin.exp_line (hE .left).1 _ _)
  | right =>
    have r2 : Side.left.ray = Iio 0 := ext fun x => N29_7Fin.mem_ray.2
    refine ⟨fun y => σ (-y⁻¹), (r2 ▸ hW.lc : ContinuousOn σ Side.left.ray).comp hinv fun y hy => inv_ray hy, fun y hy y' hy' h => ?_, fun y hy => ?_⟩
    · have := hW.la (N29_7Fin.mem_ray.2.1 (inv_ray hy)) (N29_7Fin.mem_ray.2.1 (inv_ray hy')) (hmon y hy y' hy' h)
      show (1 : ℝ) * σ (-y'⁻¹) < 1 * σ (-y⁻¹); linarith
    · rw [hch y (ray_ne hy), hW.left _ (N29_7Fin.mem_ray.2.1 (inv_ray hy))]
      exact congrArg pt (N31_6Fin.exp_line (hE .right).1 _ _)

end IGBlueprint.Lib.N63_3Fin
