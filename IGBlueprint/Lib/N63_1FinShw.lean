import IGBlueprint.Lib.N63_1FinRcv
import IGBlueprint.Lib.N63_1FinRys
import IGBlueprint.Lib.N50_2FinCvg
import IGBlueprint.Lib.N48_2FinCol
import IGBlueprint.Lib.N63_1FinFdh

/-!
# Node 63.1: the old shores are walls of the lower disk

`v_wall`: the chart of the lower disk at the ray of the side `e` is the arm of this side with an increasing clock. `phi_old`: the outward
map takes the old shore of the side `e` to the ray of the side `e`. `cap_old`: the cap at a contact with the old shore of the other side.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N63_1Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N28_2Fin (LocArc)
open IGBlueprint.Lib.N28_4Fin (Nice)
open IGBlueprint.Host (cut)
open IGBlueprint.Host (driver toV)
open IGBlueprint.Lib.N29_7Fin (mem_ray mem_clH)

variable {d : Host} {s : Side}

theorem lens_wall {l : Lens} {k : ℝ} {W : Walls} (hl : l.atWalls k W .left) {A B : PlaneRay} (nA : Nice A) (nB : Nice B) {a b : ℤ}
    (w1 : W.1 = (A.addIndex a).sequence) (w2 : W.2 = (B.addIndex b).sequence) :
    ∃ τ σ, N29_7Fin.Walls l.liftMap (N29_11Fin.line A (a + 0)) (N29_11Fin.line B (b + 1)) τ σ := by
  have e1 := N34_5Fin.sheet_pos nB (.flow k 0 0) (-π/2) b 1
  have e2 := N34_5Fin.sheet_pos nA (.flow k 0 0) (π/2) a 0
  have hinc : l.incident (sheets (.flow k 0 0) (π/2) W.1 0) (sheets (.flow k 0 0) (-π/2) W.2 1) := hl.1
  rw [w1, w2] at hinc
  have h := N29_7Fin.exists_walls (by rw [e2]; exact N29_11Fin.properLine nA _) (by rw [e1]; exact N29_11Fin.properLine nB _) hinc.1 hinc.2.2
  rw [e1, e2] at h
  exact h.2

theorem wall_idx {b : PlaneList} {j : ℕ} {E : Side → PlaneRay} (hE : ∀ s, Nice (E s) ∧ ∃ n : ℤ, b.ray j s = ((E s).addIndex n).sequence) :
    ∃ m n : ℤ, (b.walls j).1 = ((E .right).addIndex m).sequence ∧ (b.walls j).2 = ((E .left).addIndex n).sequence := by
  obtain ⟨-, m, hm⟩ := hE .right
  obtain ⟨-, n, hn⟩ := hE .left
  refine ⟨m + (b.ray j .right).groundIndex, n + (b.ray j .right).groundIndex, ?_, ?_⟩
  · show Ray.addIndex (b.ray j .right) (b.ray j .right).groundIndex = _
    conv_lhs => rw [show Ray.addIndex (b.ray j .right) (b.ray j .right).groundIndex = Ray.addIndex ((E .right).addIndex m).sequence (b.ray j .right).groundIndex from
      congrArg (fun r : Ray => Ray.addIndex r (b.ray j .right).groundIndex) hm]
    rw [PlaneTurn.sequence_addIndex, PlaneTurn.addIndex_addIndex]
  · show Ray.addIndex (b.ray j .left) (b.ray j .right).groundIndex = _
    rw [hn, PlaneTurn.sequence_addIndex, PlaneTurn.addIndex_addIndex]

/-- **The walls of the lower disk.** -/
theorem v_wall (S : N50_2Fin.Site d) {E : Side → PlaneRay} (hE : ∀ s, Nice (E s) ∧ ∃ n : ℤ, d.b.ray d.j s = ((E s).addIndex n).sequence) (e : Side) :
    ∃ T : ℝ → ℝ, ContinuousOn T e.ray ∧ StrictMonoOn (fun y => e.sign * T y) e.ray ∧
      ∀ y ∈ e.ray, d.V.chartAt d.u (realPt y) = pt (N28_4Fin.pos (E e) d.u (T y)) := by
  obtain ⟨m, n, w1, w2⟩ := wall_idx hE
  obtain ⟨τ, σ, hW⟩ := lens_wall S.walls (hE .right).1 (hE .left).1 w1 w2
  have hch : ∀ y : ℝ, d.V.chartAt d.u (realPt y) = pt (Complex.exp (d.V.liftMap (y : ℝ)) + d.u) := fun y =>
    N50_2Fin.chart_cl S.walls.1.1 S.cpt _ (N7_3Fin.realPt_mem y)
  cases e with
  | left =>
    have r2 : Side.left.ray = Iio 0 := ext fun x => mem_ray.2
    refine ⟨σ, r2 ▸ hW.lc, ?_, fun y hy => ?_⟩
    · rw [r2]; intro y hy y' hy' h
      have := hW.la hy hy' h
      show (-1 : ℝ) * σ y < (-1) * σ y'; linarith
    · rw [hch y, hW.left y (mem_ray.2.1 hy)]
      exact congrArg pt (N31_6Fin.exp_line (hE .left).1 _ _)
  | right =>
    have r1 : Side.right.ray = Ioi 0 := ext fun x => mem_ray.1
    refine ⟨τ, r1 ▸ hW.rc, ?_, fun y hy => ?_⟩
    · rw [r1]; intro y hy y' hy' h
      have := hW.rm hy hy' h
      show (1 : ℝ) * τ y < 1 * τ y'; linarith
    · rw [hch y, hW.right y (mem_ray.1.1 hy)]
      exact congrArg pt (N31_6Fin.exp_line (hE .right).1 _ _)

/-- The outward map to the half-plane of the lower disk. -/
def Phi (d : Host) : SphereMap := exchange ∘ toV d ∘ exchange

theorem outD_Phi (d : Host) : outD d = d.V.chartAt d.u ∘ Phi d := rfl

theorem phi_inc (S : N50_2Fin.Site d) (R : resolved d) : Inc (Phi d) := by
  obtain ⟨c1, c2, c3⟩ := N50_2Fin.toV_cont S R
  have hh := R.2.2.2.2.2.2.2.2.2.1.1
  have hv : ∀ {w : ℂ}, w ∈ H → toV d (pt w) = pt (N48_2Fin.Fc (cut d) (w + (driver d : ℂ))) := fun {w} hw => by
    obtain ⟨v, -, e⟩ := c3 (show pt w ∈ half from ⟨w, hw, rfl⟩)
    show _ = pt (value (toV d (pt w)))
    rw [← e]; rfl
  refine ⟨N17_2Rev.continuous_exchange.comp_continuousOn (c1.comp N17_2Rev.continuous_exchange.continuousOn fun p hp => exch_cl hp),
    fun p hp => exch_up (c3 (exch_up hp)), fun p hp q hq h => ?_, ?_⟩
  · have h1 : toV d (exchange p) = toV d (exchange q) := by
      have := congrArg exchange h
      rwa [show exchange (Phi d p) = toV d (exchange p) from exch_exch _, show exchange (Phi d q) = toV d (exchange q) from exch_exch _] at this
    obtain ⟨p', hp', e⟩ := exch_up hp
    obtain ⟨q', hq', e'⟩ := exch_up hq
    rw [← e, ← e', hv hp', hv hq'] at h1
    have h2 := S.bdd.conf.2.injOn (H_real hp' _) (H_real hq' _) (OnePoint.coe_injective h1)
    have h3 : exchange p = exchange q := by rw [← e, ← e', add_right_cancel h2]
    have := congrArg exchange h3
    rwa [exch_exch, exch_exch] at this
  · have h1 : DifferentiableOn ℂ (Ji ∘ (fun w => N48_2Fin.Fc (cut d) (w + (driver d : ℂ))) ∘ Ji) H := by
      have h2 : DifferentiableOn ℂ (fun w => N48_2Fin.Fc (cut d) (w + (driver d : ℂ))) H :=
        S.bdd.conf.1.comp (differentiableOn_id.add_const _) fun w hw => H_real hw _
      exact Ji_diff.comp (h2.comp Ji_diff Ji_map) fun w hw => N48_2Fin.Fc_mem S.bdd (H_real (Ji_map hw) _)
    refine h1.congr fun w hw => ?_
    show value (exchange (toV d (exchange (pt w)))) = _
    rw [show exchange (pt w) = pt (Ji w) from N6_3.exchange_pt (N43_5Fin.ne_zero_of_H hw), hv (Ji_map hw),
      N6_3.exchange_pt (N43_5Fin.ne_zero_of_H (N48_2Fin.Fc_mem S.bdd (H_real (Ji_map hw) _)))]
    rfl

theorem inc_shift {Ψ : SphereMap} (h : Inc Ψ) (y : ℝ) : Inc (Ψ ∘ translate (y : ℂ)) := by
  have h1 : Continuous (translate (y : ℂ)) := N34_5Fin.continuous_translate' _
  have h2 : MapsTo (translate (y : ℂ)) half half := by rintro _ ⟨w, hw, rfl⟩; exact ⟨w + (y : ℂ), H_real hw y, rfl⟩
  refine ⟨h.cont.comp h1.continuousOn (h2.closure h1), h.up.comp h2, h.inj.comp ?_ h2, ?_⟩
  · rintro _ ⟨w, -, rfl⟩ _ ⟨w', -, rfl⟩ e
    exact congrArg pt (add_right_cancel (OnePoint.coe_injective (show pt (w + y) = pt (w' + y) from e)))
  · exact h.diff.comp (differentiableOn_id.add_const _) fun w hw => H_real hw _

theorem inv_aux {a t : ℝ} (ha : 0 ≤ a) (ht : 0 < t) (h : a ≠ 0 → t < a⁻¹) : a < t⁻¹ := by
  by_cases h0 : a = 0
  · rw [h0]; exact inv_pos.2 ht
  · exact (lt_inv_comm₀ (lt_of_le_of_ne ha (Ne.symm h0)) ht).2 (h h0)

/-- **The outward map on the old shores.** -/
theorem phi_old (S : N50_2Fin.Site d) (he : Dep (depth d)) {e : Side} {x : ℝ} (h0 : 0 < e.sign * x)
    (h1 : ft (depth d) e ≠ pole → e.sign * x < e.sign * pos (depth d) e) : ∃ p : ℝ, Phi d (realPt x) = realPt p ∧ p ∈ e.ray := by
  have hx : x ≠ 0 := fun h => by rw [h, mul_zero] at h0; exact lt_irrefl _ h0
  have h2 : e.opp.sign * (cut d).endImage e.opp < e.opp.sign * (-x⁻¹ + driver d) := by
    have h3 : e.opp.sign * depth d e.opp < e.opp.sign * (-x⁻¹) := by
      have h5 : depth d e.opp ≠ 0 → e.sign * x < e.sign * pos (depth d) e := fun h => h1 fun h' => h ((ft_pole e).1 h')
      rw [pos_eq] at h5
      cases e with
      | left =>
        have h6 := inv_aux (a := depth d .right) (t := -x) he.right (by have : 0 < (-1 : ℝ) * x := h0; linarith) fun h => by
          have : (-1 : ℝ) * x < (-1) * -(depth d .right)⁻¹ := h5 h
          linarith
        rw [inv_neg] at h6
        show (1 : ℝ) * depth d .right < 1 * _; linarith
      | right =>
        have h6 := inv_aux (a := -depth d .left) (t := x) (by linarith [he.left]) (by have : 0 < (1 : ℝ) * x := h0; linarith) fun h => by
          have : (1 : ℝ) * x < 1 * -(depth d .left)⁻¹ := h5 fun h' => h (by rw [show depth d .left = 0 from h', neg_zero])
          rw [inv_neg]; linarith
        show (-1 : ℝ) * depth d .left < (-1) * _; linarith
    have h4 : depth d e.opp = (cut d).endImage e.opp - driver d := rfl
    rw [h4, mul_sub] at h3; rw [mul_add]; linarith
  obtain ⟨p, p1, -, p3, -⟩ := N48_2Fin.out_pos S.bdd h2
  have hp : p ≠ 0 := fun h => by rw [h, mul_zero] at p3; exact lt_irrefl _ p3
  refine ⟨-p⁻¹, ?_, ?_⟩
  · show exchange ((cut d).hydroChart (translate (driver d) (exchange (realPt x)))) = _
    rw [N9_4Fin.exch_real hx, N7_3Fin.translate_realPt, S.bdd.f_line, p1]
    exact N9_4Fin.exch_real hp
  · cases e with
    | left =>
      have h5 : 0 < p := by have : 0 < (1 : ℝ) * p := p3; linarith
      have := inv_pos.2 h5
      exact mem_ray.2.2 (by linarith)
    | right =>
      have h5 : p < 0 := by have : 0 < (-1 : ℝ) * p := p3; linarith
      have := inv_lt_zero.2 h5
      exact mem_ray.1.2 (by linarith)

end IGBlueprint.Lib.N63_1Fin
