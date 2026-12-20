import IGBlueprint.Lib.N14_1OpeningMatch
import IGBlueprint.Lib.N14_1PocketTransition

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric

namespace IGBlueprint.Lib.N14_1
open IGBlueprint

/-- Reading a genuine free-side pocket word preserves the initial
cumulative of its physical outside word, including at the origin itself. -/
theorem pocket_read_initial_cum {c : Curve} {p : Pocket} (hp : p.ofChord c)
    (hp0 : p.entry = pt 0) {w v : Word} {b : ℝ} (hread : p.readsWord w v b) :
    v.cum p.side 0 = w.cum p.side 0 := by
  have hchart := hp.2.2.2.2.1
  have hrp : Continuous realPt := OnePoint.continuous_coe.comp Complex.continuous_ofReal
  have hchartR : Continuous (p.chart ∘ realPt) :=
    hchart.1.1.2.comp_continuous hrp N9_8.realPt_mem_closure_half
  have hval0 : ContinuousAt value (p.chart (realPt 0)) := by
    change ContinuousAt value (p.entry)
    rw [hp0]
    exact SphereRiemann.continuousAt_value 0
  have hcont : ContinuousAt p.atReal 0 := by
    have hv' : ContinuousAt (fun x => value (p.chart (realPt x))) 0 :=
      hval0.comp (f := p.chart ∘ realPt) hchartR.continuousAt
    exact Complex.continuous_re.continuousAt.comp hv'
  have h0 : p.atReal 0 = 0 := by
    change (value p.entry).re = 0
    rw [hp0]; rfl
  let a := fun r : ℝ => |p.atReal (p.side.sign*r)|
  have hlin : Tendsto (fun r : ℝ => p.side.sign*r) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have h : Continuous (fun r : ℝ => p.side.sign*r) := continuous_const.mul continuous_id
    simpa only [mul_zero] using (h.tendsto 0).mono_left nhdsWithin_le_nhds
  have hlim : Tendsto a (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have he := (continuous_abs.continuousAt.comp hcont).tendsto.comp hlin
    simpa only [a,Function.comp_def,h0,abs_zero] using he
  have hxr (r : ℝ) (hr : 0 < r) : p.side.sign*r ∈ p.side.ray := by
    change 0 < p.side.sign*(p.side.sign*r)
    rw [← mul_assoc,N4_5G.sign_sq,one_mul]
    exact hr
  have hpos : ∀ᶠ r in 𝓝[>] (0 : ℝ), a r ∈ Ioi 0 := by
    filter_upwards [self_mem_nhdsWithin] with r hr
    have hbase : p.chart (realPt (p.side.sign*r)) ∈ p.base := ⟨_,⟨_,hxr r hr,rfl⟩,rfl⟩
    obtain ⟨y,hy,he⟩ := hp.2.2.2.2.2.1 hbase
    have hvalue : p.atReal (p.side.sign*r) = y := by
      unfold Pocket.atReal
      rw [← he]; rfl
    have hy0 : y ≠ 0 := by intro h; rw [h] at hy; simp [Side.ray] at hy
    change 0 < a r
    dsimp [a]
    rw [hvalue]; exact abs_pos.2 hy0
  have hlim' : Tendsto a (𝓝[>] (0 : ℝ)) (𝓝[>] 0) := tendsto_nhdsWithin_iff.2 ⟨hlim,hpos⟩
  have hposr : ∀ᶠ r in 𝓝[>] (0 : ℝ), r ∈ Ioi (0 : ℝ) := self_mem_nhdsWithin
  obtain ⟨r,hr,hv,hw⟩ := (hposr.and
    ((eventually_cum_zero v p.side).and (hlim'.eventually (eventually_cum_zero w p.side)))).exists
  have hsabs : |p.side.sign| = 1 := by cases h : p.side <;> simp [h,Side.sign]
  have hEq := hread.2.2 (p.side.sign*r) (hxr r hr)
  rw [abs_mul,hsabs,one_mul,abs_of_pos hr] at hEq
  change v.cum p.side r = w.cum p.side (a r) at hEq
  exact hv.symm.trans (hEq.trans hw)

/-- If the physical outside words have the same two initial readings,
the actual pocket words also have the same initial readings on both rays. -/
theorem pocket_initial_cums_match {c d : Curve} {p q : Pocket}
    (hp : p.ofChord c) (hq : q.ofChord d) (hp0 : p.entry = pt 0) (hq0 : q.entry = pt 0)
    (hs : p.side = q.side) {w v u u' : Word} {b : ℝ}
    (hread : p.readsWord w u b) (hread' : q.readsWord v u' b)
    (hWV : ∀ s, w.cum s 0 = v.cum s 0) : ∀ s, u.cum s 0 = u'.cum s 0 := by
  intro s
  by_cases he : s = p.side
  · rw [he,pocket_read_initial_cum hp hp0 hread,hs,pocket_read_initial_cum hq hq0 hread']
    exact hWV _
  · have he' : s = p.side.opp := by cases s <;> cases h : p.side <;> simp_all [Side.opp]
    rw [he',hread.2.1 0 le_rfl,hs,hread'.2.1 0 le_rfl]

end IGBlueprint.Lib.N14_1
