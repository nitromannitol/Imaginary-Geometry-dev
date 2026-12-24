import IGBlueprint.Lib.N78_MuaPku
import IGBlueprint.Lib.N78_MuaReg
import IGBlueprint.Lib.N78_MwbGeo

/-!
# Node 78.1, turns of pockets: where the path side meets the bank

`disk_map`: the chart of a marked region of the strip in the plane. `path_time`: a point of the path side is passed before the leave. `trap`: hence it lies on
the same side of the leave as the bank side of the pocket (the rest of the path, from the leave to the outer edge, separates the strip).
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N78_Mua

open IGBlueprint IGBlueprint.Lib.N78_Mhd IGBlueprint.Lib.N29_1 IGBlueprint.Lib.N29_5Fin
open IGBlueprint.E3 (HeldPath)
open IGBlueprint.Lib.N79_1RulHld (Arm Tame pt_emb exists_pt closure_pt preconn_pt)
open IGBlueprint.Lib.N79_1Cross (ext)
open IGBlueprint.Lib.N79_1Rul (chart_strip chart_inj chart_cont chart_zero chart_image)

variable {I : AnnularCut} {A : Curve} {D : Chamber} {r : Bool}

/-- The chart of a marked region in the plane. -/
theorem disk_map (hD : D.marked) (hs : D.U ⊆ I.strip) :
    DifferentiableOn ℂ (localCoord D.chart) H ∧ InjOn (localCoord D.chart) H ∧
      ∀ z ∈ H, D.chart (pt z) = pt (localCoord D.chart z) ∧ pt (localCoord D.chart z) ∈ D.U ∧ localCoord D.chart z ∈ I.openStrip := by
  have hc := (chart_strip hD).1.1.1
  have hU : ∀ z ∈ H, ∃ u ∈ I.openStrip, D.chart (pt z) = pt u ∧ pt u ∈ D.U := fun z hz => by
    have h1 : D.chart (pt z) ∈ D.U := hc.2.2.1.mapsTo ⟨z, hz, rfl⟩
    obtain ⟨u, hu, e⟩ := hs h1
    exact ⟨u, hu, e.symm, by rw [e]; exact h1⟩
  have hv : ∀ z ∈ H, D.chart (pt z) = pt (localCoord D.chart z) ∧ pt (localCoord D.chart z) ∈ D.U ∧ localCoord D.chart z ∈ I.openStrip := fun z hz => by
    obtain ⟨u, h1, h2, h3⟩ := hU z hz
    have : localCoord D.chart z = u := by show value (D.chart (pt z)) = u; rw [h2]; rfl
    rw [this]; exact ⟨h2, h3, h1⟩
  refine ⟨fun z hz => (hc.2.2.2.2 z ⟨z, hz, rfl⟩ (by rw [(hv z hz).1]; exact OnePoint.coe_ne_infty _)).differentiableWithinAt, fun z hz w hw e => ?_, hv⟩
  exact OnePoint.coe_injective (hc.2.2.1.injOn ⟨z, hz, rfl⟩ ⟨w, hw, rfl⟩ ((hv z hz).1.trans ((congrArg pt e).trans (hv w hw).1.symm)))

/-- The chart at a real point with a finite image. -/
theorem disk_lim (hD : D.marked) {x : ℝ} {w : ℂ} (h : D.chart (realPt x) = pt w) : Tendsto (localCoord D.chart) (𝓝[H] (x : ℂ)) (𝓝 w) := by
  have h1 : Tendsto (fun z : ℂ => D.chart (pt z)) (𝓝[H] (x : ℂ)) (𝓝 (pt w)) := by
    rw [← h]
    refine ((chart_cont hD) (realPt x) (real_mem x)).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨?_, eventually_nhdsWithin_of_forall fun z hz => ?_⟩)
    · exact (OnePoint.continuous_coe.tendsto _).mono_left nhdsWithin_le_nhds
    · exact subset_closure ⟨z, hz, rfl⟩
  exact ((N74_1Full.continuousAt_value' w).tendsto.comp h1)

theorem pole_atBot : Tendsto (fun x : ℝ => realPt x) atBot (𝓝 pole) := by
  have h1 : Tendsto (fun x : ℝ => (x : ℂ)) atBot (coclosedCompact ℂ) := by
    rw [coclosedCompact_eq_cocompact, ← Metric.cobounded_eq_cocompact, ← tendsto_norm_atTop_iff_cobounded]
    refine tendsto_abs_atBot_atTop.congr fun x => ?_
    rw [Complex.norm_real, Real.norm_eq_abs]
  exact (OnePoint.tendsto_coe_infty (X := ℂ)).comp h1

/-- The end of the chart. -/
theorem leave_lim (hD : D.marked) {l : Filter ℝ} (hl : Tendsto (fun x : ℝ => realPt x) l (𝓝 pole)) :
    Tendsto (fun x : ℝ => D.chart (realPt x)) l (𝓝 D.leave) := by
  have h1 := ((chart_cont hD) pole N4_5.pole_mem_closure_half).tendsto.comp
    (tendsto_nhdsWithin_iff.2 ⟨hl, Eventually.of_forall fun x => real_mem x⟩)
  rwa [(chart_strip hD).1.2.2] at h1

/-- **A point of the path side is passed before the leave.** -/
theorem path_time (hP : E3.Pocket I A r D) (hS : (lift A r).Simple) {ξ : ℝ} (hξ : 0 < ξ) {t s : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (hs : s ∈ Icc (0 : ℝ) 1)
    (hl : (lift A r).run t = D.leave) (hx : (lift A r).run s = D.chart (realPt (if r then -ξ else ξ))) : s < t := by
  obtain ⟨-, hD, -, -, h5, h6, h7, h8⟩ := pocket_iff.1 hP
  set E := lift A r with hE
  let c : unitInterval → Sph := fun v => D.chart (realPt (if r then -((v : ℝ) * ξ) else (v : ℝ) * ξ))
  have hw : ∀ x : ℝ, realPt x ∈ closure half := real_mem
  have hcc : Continuous c := by
    refine (chart_cont hD).comp_continuous (OnePoint.continuous_coe.comp (Complex.continuous_ofReal.comp ?_)) fun v => hw _
    cases r <;> simp <;> fun_prop
  have c0 : c 0 = D.enter := by
    show D.chart (realPt _) = _
    rw [← chart_zero hD]
    cases r <;> simp [realPt]
  have hcE : ∀ v, c v ∈ range E.rep := fun v => by
    rw [← N7_1C.trace_eq_range]
    rcases v.2.1.eq_or_lt with h | h
    · rw [show v = 0 from Subtype.ext h.symm, c0]; exact h5.1
    · exact (h8 _ (mul_pos h hξ)).2
  choose f hf using hcE
  have hqe : Topology.IsClosedEmbedding E.rep := E.rep.continuous.isClosedEmbedding (N7_1C.injective_rep hS)
  have hfc : Continuous f := by
    rw [hqe.isEmbedding.continuous_iff, show E.rep ∘ f = c from funext hf]; exact hcc
  have hfr : ∀ v, E.run (f v) = c v := fun v => by rw [N17_2Chart.run_coe]; exact hf v
  have hte : E.firstTime {D.leave} = t := by
    rw [← hl]; exact ExtWangWuLevel.firstTime_run hS ⟨t, ht⟩
  have h0 : (f 0 : ℝ) < t := by
    rw [← hte, ← ExtWangWuLevel.firstTime_run hS (f 0), hfr, c0]; exact h7
  have h1 : (f 1 : ℝ) = s := hS (f 1).2 hs (by
    rw [hfr, hx]
    show D.chart (realPt _) = _
    simp)
  by_contra hn
  obtain ⟨v, hv⟩ := mem_range_of_exists_le_of_exists_ge (c := t) (continuous_subtype_val.comp hfc) ⟨0, h0.le⟩ ⟨1, by
    show t ≤ (f 1 : ℝ); rw [h1]; exact not_lt.1 hn⟩
  have hv : (f v : ℝ) = t := hv
  have h2 := hfr v
  rw [hv, hl, ← (chart_strip hD).1.2.2] at h2
  exact OnePoint.infty_ne_coe _ (chart_inj hD N4_5.pole_mem_closure_half (hw _) h2)

/-- The lift of the path which bounds the pocket, as an arm. -/
theorem lift_arm (h : Hold I A) (r : Bool) : ∃ e Y, Arm (lift A r) e I.modulus Y := by
  obtain ⟨y, P⟩ := h.arm
  cases r
  · exact ⟨_, _, P.shift (-1)⟩
  · exact ⟨_, _, P⟩

/-- **The path side meets the bank on the same side of the leave as the bank side.** -/
theorem trap (h : Hold I A) (hP : E3.Pocket I A r D) {b y v ξ : ℝ} (hb : D.leave = pt ((b : ℂ) * Complex.I)) (hy : y ∈ side D r) (hξ : 0 < ξ)
    (hv : D.chart (realPt (if r then -ξ else ξ)) = pt ((v : ℂ) * Complex.I)) : (b < y ↔ b < v) ∧ (y < b ↔ v < b) := by
  obtain ⟨hc, hD, hg, -, h5, h6, h7, h8⟩ := pocket_iff.1 hP
  obtain ⟨e, Y, Q⟩ := lift_arm h r
  obtain ⟨t, ht, htl⟩ := h6.1
  obtain ⟨s, hs, hsv⟩ := (h8 ξ hξ).2
  have hst := path_time hP Q.simple hξ ht hs htl hsv
  have ht1 : t < 1 := lt_of_le_of_ne ht.2 fun h1 => by
    have h2 : (lift A r).run 1 = _ := Q.finish
    rw [h1, h2, hb] at htl
    have := congrArg Complex.re (pt_emb.injective htl)
    simp at this; exact Q.wide.ne' this
  have R := N78_Mwb.arm_rest Q ⟨ht.1, ht1⟩ (htl.trans hb)
  have htr := N15_1.trace_part (lift A r) ht.1 ht1.le le_rfl
  have hsub : ((lift A r).part t 1).trace ⊆ (lift A r).trace := by
    rw [htr]; exact image_mono (Icc_subset_Icc_left ht.1)
  -- the two points are off the rest
  have ny : pt ((y : ℂ) * Complex.I) ∉ ((lift A r).part t 1).trace := fun h1 => by
    have h2 := side_off (cleanBank I A) hP hy
    have h3 := hsub h1
    cases r
    · exact h2.2 h3
    · exact h2.1 h3
  have nv : pt ((v : ℂ) * Complex.I) ∉ ((lift A r).part t 1).trace := fun h1 => by
    rw [htr] at h1
    obtain ⟨w, hw, h1⟩ := h1
    have := Q.simple ⟨ht.1.trans hw.1, hw.2⟩ hs (h1.trans (hv.symm.trans hsv.symm))
    linarith [hw.1]
  have start : pt ((b : ℂ) * Complex.I) ∈ ((lift A r).part t 1).trace := R.start ▸ ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩
  -- the region is on one side of the rest
  obtain ⟨o1, o2, hd, hcov, -⟩ := R.proper.sides
  set W : Set ℂ := pt ⁻¹' D.U with hW
  have hDW : D.U = pt '' W := by
    refine Subset.antisymm (fun x hx => ?_) (image_preimage_subset _ _)
    obtain ⟨z, -, e⟩ := pocket_strip hP hx
    exact ⟨z, by show pt z ∈ D.U; rw [e]; exact hx, e⟩
  have hWp : IsPreconnected W := by
    rw [← preconn_pt, ← hDW]
    obtain ⟨z, -, e⟩ := hc
    rw [e]; exact isPreconnected_connectedComponentIn
  have hWs : W ⊆ upSet (ext ((lift A r).part t 1)) ∪ downSet (ext ((lift A r).part t 1)) := fun z hz => by
    rw [hcov]
    intro h1
    have h2 := pocket_strip hP hz
    obtain ⟨u, hu, e⟩ := h2
    have hu : z.re ∈ Ioo 0 I.modulus := pt_emb.injective e ▸ hu
    rcases R.range_iff.1 h1 with h3 | h3 | h3
    · linarith [h3.1, hu.1]
    · exact Set.disjoint_left.1 (h.gap_off r hg) hz (hsub h3)
    · linarith [h3.1, hu.2]
  have cy : (y : ℂ) * Complex.I ∈ closure W := closure_pt.1 (hDW ▸ side_closure hP hy)
  have cv : (v : ℂ) * Complex.I ∈ closure W := closure_pt.1 (hDW ▸ hv ▸ mark_mem hD _)
  have key : ∀ {a c : ℝ}, pt ((a : ℂ) * Complex.I) ∉ ((lift A r).part t 1).trace → pt ((c : ℂ) * Complex.I) ∉ ((lift A r).part t 1).trace →
      (a : ℂ) * Complex.I ∈ closure W → (c : ℂ) * Complex.I ∈ closure W → b < a → ¬ c < b := fun {a c} na nc ca cc h1 h2 => by
    obtain ⟨z, hz, hz'⟩ := mem_closure_iff.1 ca _ o1 (base_up R h1 na)
    obtain ⟨w, hw, hw'⟩ := mem_closure_iff.1 cc _ o2 (base_down R h2 nc)
    obtain ⟨u, hu, hu1, hu2⟩ := hWp _ _ o1 o2 hWs ⟨z, hz', hz⟩ ⟨w, hw', hw⟩
    exact Set.disjoint_left.1 hd hu1 hu2
  have yb : y ≠ b := fun e => ny (e ▸ start)
  have vb : v ≠ b := fun e => nv (e ▸ start)
  refine ⟨⟨fun h1 => ?_, fun h1 => ?_⟩, fun h1 => ?_, fun h1 => ?_⟩
  · exact lt_of_le_of_ne (not_lt.1 (key ny nv cy cv h1)) vb.symm
  · exact lt_of_le_of_ne (not_lt.1 (key nv ny cv cy h1)) yb.symm
  · exact lt_of_le_of_ne (not_lt.1 fun h2 => key nv ny cv cy h2 h1) vb
  · exact lt_of_le_of_ne (not_lt.1 fun h2 => key ny nv cy cv h2 h1) yb

end IGBlueprint.Lib.N78_Mua
