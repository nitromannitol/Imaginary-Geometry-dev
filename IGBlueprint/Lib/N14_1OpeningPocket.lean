import IGBlueprint.Lib.N14_1OpeningTrace
import IGBlueprint.Lib.N14_1PocketUnique
import IGBlueprint.Lib.N6_3Nest

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric

namespace IGBlueprint.Lib.N14_1
open IGBlueprint

attribute [local instance] CurveBorel.sphMetric

/-- An entire sufficiently small upper half-ball at a finite point of the
free base belongs to the specified physical pocket. -/
theorem half_ball_subset_pocket {c : Curve} {p : Pocket} (hp : p.ofChord c)
    {y : ℝ} (hy : realPt y ∈ p.base) :
    ∃ r > 0, ball (y : ℂ) r ∩ H ⊆ points p.dom := by
  have hyoff : realPt y ∉ c.trace := fun h => Set.disjoint_left.1 hp.2.2.2.2.2.2.1 hy h
  obtain ⟨r,hr,hB⟩ := near_ball hyoff
  obtain ⟨z,hzB,hzH,hzp⟩ := pocket_near_base hp hy r hr
  let V := ball (y : ℂ) r ∩ H
  have hV : IsPreconnected V := ((convex_ball _ _).inter
    (convex_halfSpace_gt Complex.imLm.isLinear 0)).isPreconnected
  have hzV : z ∈ V := ⟨hzB,hzH⟩
  obtain ⟨a,ha,he⟩ := hp.2.2.2.1
  have haz : connectedComponentIn (H \ c.finiteTrace) a =
      connectedComponentIn (H \ c.finiteTrace) z := connectedComponentIn_eq (he ▸ hzp)
  exact ⟨r,hr,by rw [he,haz]; exact hV.subset_connectedComponentIn hzV hB⟩

/-- A connected local domain staying off a holder's trace and reaching its
free base must lie in the genuine free-side pocket. -/
theorem preconnected_subset_pocket {c : Curve} {p : Pocket} (hp : p.ofChord c)
    {V : Set ℂ} (hV : IsPreconnected V) (havoid : V ⊆ H \ c.finiteTrace)
    {y : ℝ} (hy : realPt y ∈ p.base) (hcl : (y : ℂ) ∈ closure V) : V ⊆ points p.dom := by
  obtain ⟨r,hr,hB⟩ := half_ball_subset_pocket hp hy
  obtain ⟨z,hz,hdist⟩ := Metric.mem_closure_iff.1 hcl r hr
  have hzp : z ∈ points p.dom := hB ⟨by rw [Metric.mem_ball,dist_comm]; exact hdist,(havoid hz).1⟩
  obtain ⟨a,ha,he⟩ := hp.2.2.2.1
  have haz : connectedComponentIn (H \ c.finiteTrace) a =
      connectedComponentIn (H \ c.finiteTrace) z := connectedComponentIn_eq (he ▸ hzp)
  rw [he,haz]
  exact hV.subset_connectedComponentIn hz havoid

/-- The conformal image of a small half-disk is a connected common launch
region in the pockets of two holders with the same local trace and free
base. Its chart radius may depend on the actual holder curves. -/
theorem exists_common_pocket_cap {c d : Curve} {p q : Pocket}
    (hp : p.ofChord c) (hq : q.ofChord d) (hentry : p.entry = pt 0)
    (hbase : p.base = q.base) {r : ℝ} (hr : 0 < r)
    (htrace : c.trace ∩ ball (pt 0) r = d.trace ∩ ball (pt 0) r) :
    ∃ ρ > 0, localCoord p.chart '' halfDisk ρ ⊆ points q.dom := by
  have hchart := hp.2.2.2.2.1
  have hcont : ContinuousWithinAt (fun z : ℂ => p.chart (pt z)) {z : ℂ | 0 ≤ z.im} 0 :=
    (hchart.1.1.2 (pt 0) N17_2Chart.pt_zero_mem).comp
      OnePoint.continuous_coe.continuousWithinAt (fun z hz => mem_closure_half_of_im hz)
  obtain ⟨ρ,hρ,hsmall⟩ := Metric.continuousWithinAt_iff.1 hcont r hr
  let V := localCoord p.chart '' halfDisk ρ
  obtain ⟨hd,hm,hi,himg,ha⟩ := N4_5J.pocket_facts hp
  have hDH : halfDisk ρ ⊆ H := fun z hz => (N26_2.mem_halfDisk.1 hz).1
  have hV : IsPreconnected V := ((convex_halfSpace_gt Complex.imLm.isLinear 0).inter
    (convex_ball 0 ρ)).isPreconnected.image _ (hd.continuousOn.mono hDH)
  have hVp : V ⊆ points p.dom := himg ▸ image_mono hDH
  have havoid : V ⊆ H \ d.finiteTrace := by
    intro z hz
    obtain ⟨a,haD,rfl⟩ := hz
    have haH := hDH haD
    have hj : p.chart (pt a) ∈ onSphere p.dom := hchart.1.1.1.2.2.1.mapsTo ⟨a,haH,rfl⟩
    obtain ⟨b,hbp,hb⟩ := hj
    have hloc : localCoord p.chart a = b := by change value (p.chart (pt a)) = b; rw [← hb]; rfl
    have hzB : p.chart (pt a) ∈ ball (pt 0) r := by
      rw [Metric.mem_ball,← hentry]
      exact hsmall (show a ∈ {z : ℂ | 0 ≤ z.im} from (show 0 < a.im from haH).le) (N26_2.mem_halfDisk.1 haD).2
    rw [hloc]
    have hbavoid : b ∈ H \ c.finiteTrace :=
      (show points p.dom ⊆ H \ c.finiteTrace from by
        obtain ⟨x,hx,he⟩ := hp.2.2.2.1
        rw [he]; exact connectedComponentIn_subset _ _) hbp
    refine ⟨hbavoid.1,fun he => hbavoid.2 ?_⟩
    change pt b ∈ d.trace at he
    have ht : pt b ∈ d.trace ∩ ball (pt 0) r := ⟨he,hb ▸ hzB⟩
    exact (htrace.symm ▸ ht).1
  let x : ℝ := p.side.sign*(ρ/2)
  have hx : x ∈ p.side.ray := by cases h : p.side <;> simp [x,h,Side.ray,Side.sign] <;> linarith
  have hxρ : ‖(x : ℂ)‖ < ρ := by cases h : p.side <;> simp [x,h,Side.sign,Complex.norm_real,abs_of_pos hρ,abs_of_nonneg hρ.le] <;> linarith
  have hxbase : p.chart (realPt x) ∈ p.base := ⟨realPt x,⟨x,hx,rfl⟩,rfl⟩
  have hybase := hp.2.2.2.2.2.1 hxbase
  obtain ⟨y,hy,hxy⟩ := hybase
  have hyq : realPt y ∈ q.base := by rw [hxy,← hbase]; exact hxbase
  have hval : localCoord p.chart (x : ℂ) = (y : ℂ) := by
    change value (p.chart (realPt x)) = _
    rw [← hxy]; rfl
  have hc₁ : ContinuousWithinAt p.chart (closure half) (pt (x : ℂ)) :=
    hchart.1.1.2 (realPt x) (N9_8.realPt_mem_closure_half x)
  have hc₂ : ContinuousWithinAt pt {z : ℂ | 0 ≤ z.im} (x : ℂ) :=
    OnePoint.continuous_coe.continuousWithinAt
  have hc₃ : ContinuousWithinAt (fun z : ℂ => p.chart (pt z)) {z : ℂ | 0 ≤ z.im} (x : ℂ) :=
    hc₁.comp hc₂ (fun z hz => mem_closure_half_of_im hz)
  have hc₄ : ContinuousAt value (p.chart (realPt x)) := by
    rw [← hxy]; exact SphereRiemann.continuousAt_value _
  have hc₅ : ContinuousWithinAt (localCoord p.chart) {z : ℂ | 0 ≤ z.im} (x : ℂ) :=
    ContinuousAt.comp_continuousWithinAt (f := fun z : ℂ => p.chart (pt z)) hc₄ hc₃
  have hcx : ContinuousWithinAt (localCoord p.chart) H (x : ℂ) :=
    hc₅.mono (fun z hz => le_of_lt (show 0 < z.im from hz))
  have hlim : Tendsto (localCoord p.chart) (𝓝[H] (x : ℂ)) (𝓝 (y : ℂ)) := by rw [← hval]; exact hcx
  haveI : (𝓝[H] (x : ℂ)).NeBot := by
    apply mem_closure_iff_nhdsWithin_neBot.1
    change (x : ℂ) ∈ closure QuantumZipper.H
    rw [QuantumZipper.CA.Car.closure_H_eq_Hbar]
    simp [QuantumZipper.Hbar]
  have hnear : ∀ᶠ a in 𝓝[H] (x : ℂ), a ∈ halfDisk ρ := by
    have hh := nhdsWithin_le_nhds (s := H) (a := (x : ℂ))
      (Metric.ball_mem_nhds (x : ℂ) (ε := ρ - ‖(x : ℂ)‖) (sub_pos.2 hxρ))
    filter_upwards [hh,self_mem_nhdsWithin] with a ha haH
    refine N26_2.mem_halfDisk.2 ⟨haH,?_⟩
    rw [Metric.mem_ball,dist_eq_norm] at ha
    rw [Metric.mem_ball,dist_zero_right]
    calc
      ‖a‖ = ‖a - (x : ℂ) + (x : ℂ)‖ := by rw [sub_add_cancel]
      _ ≤ ‖a - (x : ℂ)‖ + ‖(x : ℂ)‖ := norm_add_le _ _
      _ < ρ := by linarith
  have hycl : (y : ℂ) ∈ closure V := by
    refine Metric.mem_closure_iff.2 fun ε hε => ?_
    obtain ⟨a,ha,hb⟩ := (hnear.and (hlim.eventually (Metric.ball_mem_nhds _ hε))).exists
    exact ⟨localCoord p.chart a,⟨a,ha,rfl⟩,(dist_comm _ _).trans_lt hb⟩
  exact ⟨ρ,hρ,preconnected_subset_pocket hq hV havoid hyq hycl⟩

end IGBlueprint.Lib.N14_1
