import IGBlueprint.Lib.N78_MxyMea
import IGBlueprint.Lib.N78_SlnFinExi
import IGBlueprint.Lib.N77_5FinPrdFlwCut
import IGBlueprint.Lib.N78_BaxLen
import IGBlueprint.Lib.N78_MxpCSta
import IGBlueprint.Lib.N49_5FinLog

/-!
# Node 78.1, `cx_mass`, `LandStep`: the boundary line of the lens is a piece of the moving path

`piece_look`: the image under `look l` of the traversal of the lens `l` is a piece of the path.
`exists_time`: so the time on the path of a point of the traversal is a monotone function onto an interval.
`proj_look`: away from the two ends `l.project` and `look l` are the same map.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N78_Mza

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N78_Mxy (look)
open IGBlueprint.Lib.N77_5Second (Span exists_span)
open IGBlueprint.Lib.N77_5FinPrd (lensMap)

attribute [-instance] IGBlueprint.curveTopology

variable {b : Passage} {X M : Curve} {l : Lens}

theorem look_lens {z : Sph} (hz : z ∈ closure half) : look l z = lensMap l z := ite_eq_left hz

/-- **The traversal, seen in the plane, is a piece of the path.** -/
theorem piece_look (hb : b.lifts M) (hv : l.valid) (hx : l.crosses b.packedLine) (hX : l.traversal b.packedLine = X) (hXs : X.trace ⊆ closure half) :
    ∃ s t : ℝ, 0 ≤ s ∧ s < t ∧ t ≤ 1 ∧ X.map (look l) = M.part s t := by
  obtain ⟨p, q, S⟩ := exists_span hv hb.1 hx.1
  obtain ⟨φ, ψ, hc⟩ := N77_5FinFst.Len.exists_clk hb
  have h1 := N77_5FinPrd.Flw.piece_map hb.1 hv hx S
  have h2 := N78_SlnFin.mid_eq (F := N77_5FinFst.Len.ex b) (G := M.run) hc.mono hc.cφ (N17_2Window.continuous_run M).continuousOn
    hc.mφ (fun x hx => (hc.run x hx).symm) S.s0 S.t1 S.lt.le
  refine ⟨φ p, φ q, (hc.mφ S.s0).1, hc.mono S.s0 S.t1 S.lt, (hc.mφ S.t1).2, ?_⟩
  rw [N60_4Fin.map_congr (f := look l) (g := lensMap l) fun x hx => look_lens (hXs hx), ← hX, h1]
  exact h2

/-- **The time on the path.** -/
theorem exists_time (hM : M.start ≠ M.finish) {f : SphereMap} (hf : ContinuousOn f X.trace) {s t : ℝ} (h0 : 0 ≤ s) (hst : s < t) (h1 : t ≤ 1)
    (h : X.map f = M.part s t) : ∃ g : ℝ → ℝ, MonotoneOn g (Icc 0 1) ∧ MapsTo g (Icc 0 1) (Icc s t) ∧ (∀ v ∈ Icc s t, ∃ u ∈ Icc (0:ℝ) 1, g u = v) ∧
      ∀ u ∈ Icc (0:ℝ) 1, f (X.run u) = M.run (g u) := by
  obtain ⟨φ, f1, f2, f3, f4, f5, -⟩ := N78_MxpB.ThroughMap.map_clock hf
  have hI : ∀ v ∈ Icc (0:ℝ) 1, s + (t - s) * v ∈ Icc s t := fun v hv => ⟨by nlinarith [hv.1], by nlinarith [hv.2]⟩
  have hs : Icc s t ⊆ Icc (0:ℝ) 1 := Icc_subset_Icc h0 h1
  obtain ⟨φ', c⟩ := N62_7Fin.exists_clocked (F := fun v => M.run (s + (t - s) * v))
    ((N1_2.continuousOn_run M).comp (by fun_prop) fun v hv => hs (hI v hv))
  have hstr : StrictMonoOn φ' (Icc 0 1) := by
    refine c.strict fun a b ha hab hb => ?_
    have ha' : a ∈ Icc (0:ℝ) 1 := ⟨ha, hab.le.trans hb⟩
    have hb' : b ∈ Icc (0:ℝ) 1 := ⟨ha.trans hab.le, hb⟩
    have hts : 0 < t - s := by linarith
    obtain ⟨r, hr, hr'⟩ := N49_5Fin.run_moves hM (hs (hI a ha')).1 (by nlinarith : s + (t - s) * a < s + (t - s) * b) (hs (hI b hb')).2
    refine ⟨(r - s) / (t - s), ⟨(le_div_iff₀ hts).2 (by linarith [hr.1]), (div_le_iff₀ hts).2 (by linarith [hr.2])⟩, ?_⟩
    show M.run (s + (t - s) * ((r - s) / (t - s))) ≠ _
    rw [mul_div_cancel₀ _ hts.ne', add_sub_cancel]; exact hr'
  have hon : ∀ u ∈ Icc (0:ℝ) 1, ∃ v ∈ Icc (0:ℝ) 1, φ' v = φ u := fun u hu => c.surj (f2 hu)
  choose! w hw hw' using hon
  refine ⟨fun u => s + (t - s) * w u, fun u hu v hv huv => ?_, fun u hu => hI _ (hw u hu), fun v hv => ?_, fun u hu => ?_⟩
  · have h2 : w u ≤ w v := (hstr.le_iff_le (hw u hu) (hw v hv)).1 (by rw [hw' u hu, hw' v hv]; exact f1 hu hv huv)
    show s + (t - s) * w u ≤ s + (t - s) * w v
    nlinarith
  · have h2 : (v - s) / (t - s) ∈ Icc (0:ℝ) 1 := ⟨div_nonneg (by linarith [hv.1]) (by linarith), (div_le_one (by linarith)).2 (by linarith [hv.2])⟩
    obtain ⟨u, hu, e⟩ := f4 _ (c.maps h2)
    refine ⟨u, hu, ?_⟩
    have h3 : w u = (v - s) / (t - s) := hstr.injOn (hw u hu) h2 (by rw [hw' u hu, e])
    show s + (t - s) * w u = v
    rw [h3, mul_div_cancel₀ _ (by linarith)]; ring
  · rw [← f5 u hu, h, ← hw' u hu]
    exact c.run _ (hw u hu)

/-- **Away from the ends `l.project` is `look l`.** -/
theorem proj_look {a c : Passage} (ha : a.line) (hc : c.line) (hl : l.incident a c) {q : Sph} (hq : q ∈ closure half) (h0 : q ≠ pt 0) (h1 : q ≠ pole) :
    atInfinity l.project q = look l q := by
  have hv := hl.1
  rw [look, ite_eq_left hq]
  induction q using OnePoint.rec with
  | infty => exact absurd rfl h1
  | coe z =>
    have h0 : ∃ w, l.chart (pt z) = packed w := by
      by_cases hz : 0 < z.im
      · exact ⟨_, (N78_SlnFin.chart_point hv hz).2⟩
      · have hz0 : 0 ≤ z.im := N10_7.im_nonneg_of_mem_closure_half hq
        have h5 : z = (z.re : ℂ) := Complex.ext rfl (by simp; linarith)
        have h6 : z.re ≠ 0 := fun h => h0 (by rw [h5, h]; rfl)
        obtain ⟨w, hw⟩ := N78_Bax.wall_packed ha hc hl h6
        exact ⟨w, by rw [← hw, h5]; rfl⟩
    obtain ⟨w, hw⟩ := h0
    show pt (Complex.exp (unpack (l.chart (pt z)))) = expPacked (l.chart (pt z))
    rw [hw, N34_3.expPacked_packed_gap, N29_5.unpack_packed]

end IGBlueprint.Lib.N78_Mza
