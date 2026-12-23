import IGBlueprint.Lib.N25_6FinRed
import IGBlueprint.Lib.N22_1FinExit
import IGBlueprint.Lib.N23_1FinStop

/-!
# Node 25.6: the stopped path of the exit ray

`edge_eq`: if the outer cap is mapped into the exit window, the ray seen from the time `s` reaches the
inner edge before the exit, so the stopped path of the plane ray is that of the ray stopped at the
exit.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Topology Metric TopologicalSpace
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N25_6Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N24_1Fin
open IGBlueprint.Lib.N4_1Chain (clos)
open IGBlueprint.Lib.N22_1Fin (Leaves SamePast)

theorem toEdge_congr {o : Opening} {N : Nest} {r r' : Radial} {T : ℝ≥0}
    (heq : ∀ t ≤ T, r.tip t = r'.tip t)
    (hin : pt (o.inv (r.tip (o.exitClock N r))) ∈ N.inner.edge.trace) (hT : o.exitClock N r ≤ T) :
    o.toEdge N r = o.toEdge N r' := by
  set c := o.exitClock N r with hc
  have hc' : o.exitClock N r' = c := by
    refine le_antisymm (csInf_le' ?_) (le_csInf ⟨c, ?_⟩ fun t ht => ?_)
    · show pt (o.inv (r'.tip c)) ∈ N.inner.edge.trace
      rw [← heq c hT]; exact hin
    · show pt (o.inv (r'.tip c)) ∈ N.inner.edge.trace
      rw [← heq c hT]; exact hin
    · by_contra hlt
      have hlt : t < c := not_le.1 hlt
      refine notMem_of_lt_csInf' (hc ▸ hlt) ?_
      show pt (o.inv (r.tip t)) ∈ N.inner.edge.trace
      rw [heq t (hlt.le.trans hT)]; exact ht
  unfold Opening.toEdge
  rw [hc', ← hc]
  refine N23_1Fin.ofFun_congr fun u => ?_
  have hu : ((c : ℝ) * (u : ℝ)).toNNReal ≤ c := by
    rw [Real.toNNReal_le_iff_le_coe]
    exact mul_le_of_le_one_right c.coe_nonneg u.2.2
  show pt (o.inv (r.tip _)) = pt (o.inv (r'.tip _))
  rw [heq _ (hu.trans hT)]

/-- The tips of the inward path of a turned ray stopped at `T`. -/
theorem tip_stopped {a : PlaneRay} (l : ℤ) {s T : ℝ} {t : ℝ≥0} (ht : s + t ≤ T) :
    (a.inward s).tip t = (((a.addIndex l).absolute T).inward s).tip t := by
  have hW : ∀ v ∈ Icc (0 : ℝ≥0) t, (a.inward s).W v = (((a.addIndex l).absolute T).inward s).W v := by
    intro v hv
    have h1 : s + (v : ℝ) ≤ T := by
      have : (v : ℝ) ≤ t := NNReal.coe_le_coe.2 hv.2
      linarith
    have h2 : s ≤ T := by linarith [v.coe_nonneg]
    rw [← N26_1Fin.inward_addIndex a l s]
    show (a.addIndex l).w s - ((a.addIndex l).U (s + v) - (a.addIndex l).U s) =
      ((a.addIndex l).absolute T).w s - (((a.addIndex l).absolute T).U (s + v) -
        ((a.addIndex l).absolute T).U s)
    have e : ∀ u ≤ T, ((a.addIndex l).absolute T).U u = (a.addIndex l).U u := fun u hu => by
      show (a.addIndex l).U (min T u) = _
      rw [min_eq_right hu]
    unfold PlaneRay.w
    rw [e _ h1, e _ h2]
  exact (N30_1PastRadial.radial_congr_past hW).2.2.2

/-- **The stopped path of the plane ray and of the exit ray agree.** -/
theorem edge_eq {t : Tube.Tub} {N : Nest} {a : PlaneRay} {s : ℝ} {V : Window} {l : ℤ} (g : Tube.Ge t)
    (hN : N.valid) (hE : t.E = pt ⁻¹' N.inner.edge.trace) (hK : t.K = clos N.inner)
    (ha : a.generated) (hr : Tube.Rg t (a.inward s)) (hl : Leaves V a) (hs : s ≤ a.exitTime V)
    (hm : MapsTo (localCoord (a.inv s) ∘ t.f) (closure (points N.outer.inside)) (points V)) :
    t.toEdge N (a.inward s) = t.toEdge N (((a.addIndex l).exitRay V).inward s) := by
  have hz := g.z_pos
  have e : t.exitClock N (a.inward s) = t.time (a.inward s) := by
    unfold Opening.exitClock Tube.Tub.time
    rw [hE]; rfl
  obtain ⟨-, -, hin, -⟩ := hr.exit_spec g
  set T0 : ℝ≥0 := ⟨a.exitTime V - s, sub_nonneg.2 hs⟩ with hT0
  have hsT : s + (T0 : ℝ) = a.exitTime V := by
    show s + (a.exitTime V - s) = _; ring
  have hle : t.time (a.inward s) ≤ T0 := by
    by_contra hlt
    have hlt : T0 < t.time (a.inward s) := not_le.1 hlt
    obtain ⟨hne, hmem⟩ := hr.tips g le_rfl T0 hlt.le
    have hstep := ((ha (s + T0)).2.2.2 s (by linarith [T0.coe_nonneg])).2.2.2 T0 le_rfl
    have h1 : a.inv s (pt ((a.inward s).tip T0)) = pt (a.η (s + T0)) := hstep.2.1
    rw [hK] at hmem
    have hw : t.inv ((a.inward s).tip T0) ∈ closure (points N.outer.inside) := by
      rw [← clos_eq_closure]
      exact clos_mono hN.2.2.2.2 (clos_mono hN.2.2.2.1 hmem)
    have h2 := hm hw
    have h3 : (localCoord (a.inv s) ∘ t.f) (t.inv ((a.inward s).tip T0)) = a.η (s + T0) := by
      show value (a.inv s (pt (t.f (t.inv ((a.inward s).tip T0))))) = _
      rw [show t.f (t.inv ((a.inward s).tip T0)) = (a.inward s).tip T0 from f_inv hz hne, h1]; rfl
    rw [h3, hsT] at h2
    exact hl.1 h2
  refine toEdge_congr (T := T0) (fun v hv => ?_) ?_ (e ▸ hle)
  · refine tip_stopped l ?_
    have : (v : ℝ) ≤ T0 := NNReal.coe_le_coe.2 hv
    show s + (v : ℝ) ≤ (a.addIndex l).exitTime V
    rw [N22_1Fin.exitTime_addIndex]
    linarith
  · rw [e]
    rw [hE] at hin
    exact hin

end IGBlueprint.Lib.N25_6Fin
