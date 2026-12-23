import IGBlueprint.Lib.N63_3FinPfx
import IGBlueprint.Lib.N63_1FinFnl

/-!
# Node 63.3: the bank up to the switch is a plane ray

`act_host`: the lifted arm of a clean host is in the closed half-plane. `Ctx.pre_cl`: the bank up to the switch is in the image of the closed half-plane under
the chart of the upper disk, so `d.outC (qr d s T)` is the plane curve `pre d s` (`Ctx.out_qr`). `Rct.old_plane`: near each time before the switch the bank
is the ray of the second label.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N63_3Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N28_4Fin (Nice crv)
open IGBlueprint.Lib.N63_1Fin (outC_cont exch_cl)

variable {d : Host} {s : Side}

/-- **The lifted arm of a clean host** is in the closed half-plane. -/
theorem act_host (I : Inp) : Every fun d => ∀ s, (N63_1Fin.arm d s).trace ⊆ closure half := by
  intro K z L R hK hR
  filter_upwards [N50_2Fin.bandForm I K z L R hK hR, N50_2Fin.pathStep I K z L R hK hR, N50_2Fin.siteStep I K z L R hK hR,
    N50_2Fin.resStep I K z L R hK hR] with x h1 h2 h3 h4 i j hc s
  obtain ⟨F, C, hF⟩ := N50_2Fin.covStep _ hK hc (h3 i j hc) (h4 i j hc)
  obtain ⟨Z, hZ⟩ := h1 i j hc F C hF (h2 i j hc F C hF)
  have S := h3 i j hc
  have hbk := N63_1Fin.banks_of hZ.bnd.shape
  have hcl : ∀ x ∈ (Z s).trace, x ∈ Z.closed := N47_2Fin.walk_closed s
  have hoc' := hZ.bnd.shape.2.2.2.2
  have k1 : ContinuousOn (coverOut (hst K z L R x i j).q) (Z s).trace := N17_2Rev.continuous_exchange.comp_continuousOn
    (((N59_2Fin.continuous_diskToHalf _ S.q_mem).comp_continuousOn hoc'.2.1).mono hcl)
  show ((geometricBanks _ .bare (hst K z L R x i j).q (hst K z L R x i j).g s).map (coverOut (hst K z L R x i j).q)).trace ⊆ _
  rw [show geometricBanks (hst K z L R x i j).K .bare (hst K z L R x i j).q (hst K z L R x i j).g = Z from hbk, N62_6Fin.trace_map' k1]
  rintro _ ⟨x', hx, rfl⟩
  obtain ⟨p, hp, e⟩ := N63_7Fin.cov_le _ (hoc'.1.2.2.1 (hcl x' hx))
  show exchange (diskToHalf _ (coverDisk _ x')) ∈ _
  rw [e]; exact exch_cl (N47_2Fin.dth_mem S.q_mem hp)

namespace Ctx

variable (C : Ctx d)
include C

/-- **The bank up to the switch** is in the image of the closed half-plane. -/
theorem pre_cl (h : (N63_1Fin.arm d s).trace ⊆ closure half) : (pre d s).trace ⊆ d.outC '' closure half := by
  obtain ⟨-, -, -, h1, -, h2⟩ := C.fol s
  have h3 : (N63_1Fin.actualArm d s).trace ⊆ d.outC '' closure half := by
    show ((N63_1Fin.arm d s).map d.outC).trace ⊆ _
    rw [N62_6Fin.trace_map' ((outC_cont C.X).mono h)]; exact image_mono h
  have h4 : (finalArc d s).trace ⊆ closure half := by
    by_cases hs : active d s
    · obtain ⟨-, -, h5⟩ := (C.two s).2.2
      exact (h5 hs).2.2.2.2.2.1
    · have : finalArc d s = Curve.const pole := ite_eq_right hs
      rw [this]
      rw [DefectA06.trace_const]
      exact singleton_subset_iff.2 N17_2Chart.pole_mem
  have h5 : (pre d s).finish = ((finalArc d s).map (outD d)).start := by
    rw [N62_6Fin.start_map' ((N63_1Fin.outD_cont C.R).mono h4), (C.two s).2.2.1]; exact h1
  refine Subset.trans ?_ h3
  rw [h2]
  show _ ⊆ ((pre d s).join _).trace
  rw [N7_3Fin.trace_join h5]
  exact subset_union_left

/-- The bank in the plane. -/
theorem out_qr (h : (N63_1Fin.arm d s).trace ⊆ closure half) {T : ℝ} (hT : T ∈ Icc (0 : ℝ) 1) : d.outC (qr d s T) = (pre d s).run T := by
  unfold qr
  rw [ite_eq_left hT.2]
  exact (out_inv (C.pre_cl h ⟨T, hT, rfl⟩)).2

end Ctx

/-- **Before the switch the bank is the ray of the second label.** -/
theorem Rct.old_plane {E : ℕ → Side → PlaneRay} (Q : Rct d E) (h : (N63_1Fin.arm d s).trace ⊆ closure half) {T : ℝ} (hT : T ∈ Ioo (0 : ℝ) 1) :
    Plane d s (qr d s) T := by
  have C := Q.C
  obtain ⟨h0, -, -, h1, h2, -⟩ := C.fol s
  have hR := Q.ridge d.j s
  have harm : d.b.arm d.j s = crv (N28_4Fin.pos (E d.j s) (d.b.label d.j)) (d.b.label d.j) := by
    obtain ⟨nE, n, hn⟩ := Q.rays d.j s
    show planeBranch _ (d.b.ray d.j s) = _
    rw [hn]; exact N48_1Fin.branch_eq nE n
  rw [harm] at h2
  have hne : (pre d s).start ≠ (pre d s).finish := by
    obtain ⟨φ, -, hφ⟩ := phi_foot C Q.edg s
    have hj : (Classical.epsilon (follows d s)).finish = ((oldSide d s).map (outD d)).start := by
      obtain ⟨-, o2, -, o4⟩ := N63_1Fin.olS_ok C.dep s
      rw [N62_6Fin.start_map' (c := oldSide d s) ((N63_1Fin.outD_cont C.R).mono o4), (C.fol s).2.1, show (oldSide d s).start = pt 0 from o2]
      show d.V.chartAt d.u (exchange pole) = d.V.chartAt d.u (N63_1Fin.Phi d (pt 0))
      rw [N63_1Fin.phi_zero C.R, N17_2Ends.exchange_pole]
    have e1 : (pre d s).start = pt d.u := (N43_3Fin.join_start hj).trans h0
    rw [e1, C.pre_finish]
    show pt d.u ≠ d.V.chartAt d.u (N63_1Fin.Phi d (foot d s))
    rw [hφ, N50_2Fin.chart_cl C.S.walls.1.1 C.S.cpt _ (N7_3Fin.realPt_mem φ)]
    intro e
    have := OnePoint.coe_injective e
    exact Complex.exp_ne_zero _ (left_eq_add.1 (this.trans (add_comm _ _)))
  obtain ⟨σ, c1, c2, c3⟩ := pfx_run hR h2 hne
  have hsub : Icc (T/2) ((T+1)/2) ⊆ Ioc (0 : ℝ) 1 := fun x hx => ⟨lt_of_lt_of_le (half_pos hT.1) hx.1,
    hx.2.trans (by linarith [hT.2])⟩
  obtain ⟨a1, a2⟩ := inc_out (f := d.outC ∘ qr d s) c1 c2 (fun r hr => (C.out_qr h ⟨hr.1.le, hr.2⟩).trans (c3 r hr)) hsub
    (half_lt_self hT.1) (by linarith [hT.2])
  have hPs : Ps (ray d d.j s) = fun t => pt (N28_4Fin.pos (E d.j s) (d.b.label d.j) t) := funext fun r => Q.ps_eq d.j s r
  exact ⟨d.j, σ T, ⟨Q.loc d.j s _, by rw [hPs]; exact a1⟩, by rw [hPs]; exact a2⟩

end IGBlueprint.Lib.N63_3Fin
