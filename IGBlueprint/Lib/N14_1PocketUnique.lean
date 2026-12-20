import IGBlueprint.Lib.N14_1Right
import IGBlueprint.Lib.N4_5J

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric

namespace IGBlueprint.Lib.N14_1
open IGBlueprint

/-- Every finite point of the genuine base is approached from inside the
pocket's physical domain. -/
theorem pocket_near_base {c : Curve} {p : Pocket} (hp : p.ofChord c) {y : ℝ}
    (hy : realPt y ∈ p.base) :
    ∀ r > 0, ∃ z ∈ ball (y : ℂ) r, 0 < z.im ∧ z ∈ points p.dom := by
  obtain ⟨_,⟨x,hx,rfl⟩,hxy⟩ := hy
  have hchart := hp.2.2.2.2.1
  have hval : localCoord p.chart (x : ℂ) = (y : ℂ) := by
    change value (p.chart (realPt x)) = _
    rw [hxy]
    rfl
  have h₁ : ContinuousWithinAt p.chart (closure half) (pt (x : ℂ)) :=
    hchart.1.1.2 (realPt x) (N9_8.realPt_mem_closure_half x)
  have h₂ : ContinuousWithinAt pt {z : ℂ | 0 ≤ z.im} (x : ℂ) :=
    OnePoint.continuous_coe.continuousWithinAt
  have hchart' : ContinuousWithinAt (fun z : ℂ => p.chart (pt z)) {z : ℂ | 0 ≤ z.im} (x : ℂ) :=
    h₁.comp h₂ (fun z hz => mem_closure_half_of_im hz)
  have hvalcont : ContinuousAt value (p.chart (realPt x)) := by
    rw [hxy]
    exact SphereRiemann.continuousAt_value _
  have hcont : ContinuousWithinAt (localCoord p.chart) {z : ℂ | 0 ≤ z.im} (x : ℂ) :=
    ContinuousAt.comp_continuousWithinAt (f := fun z : ℂ => p.chart (pt z)) hvalcont hchart'
  have hlim : Tendsto (localCoord p.chart) (𝓝[QuantumZipper.H] (x : ℂ)) (𝓝 (y : ℂ)) :=
    by rw [← hval]; exact hcont.mono (fun z hz => le_of_lt (show 0 < z.im from hz))
  haveI : (𝓝[QuantumZipper.H] (x : ℂ)).NeBot := by
    apply mem_closure_iff_nhdsWithin_neBot.1
    rw [QuantumZipper.CA.Car.closure_H_eq_Hbar]
    simp [QuantumZipper.Hbar]
  obtain ⟨hd,hm,hi,himg,ha⟩ := N4_5J.pocket_facts hp
  intro r hr
  obtain ⟨z,hz,hzH⟩ := ((hlim.eventually (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr))).and
    self_mem_nhdsWithin).exists
  exact ⟨localCoord p.chart z,hz,hm hzH,himg ▸ mem_image_of_mem _ hzH⟩

/-- The full pocket on one untouched side has a unique physical component,
independently of the choice of its conformal chart. -/
theorem pocket_dom_unique {c : Curve} (hc : N4_5I.Good c) {s : Side}
    (hav : Disjoint c.realTrace s.ray) {p q : Pocket}
    (hp : p.ofChord c) (hq : q.ofChord c) (hps : p.side = s) (hqs : q.side = s) :
    p.dom = q.dom := by
  let y := s.sign
  have hy : y ∈ s.ray := by cases s <;> norm_num [y,Side.ray,Side.sign]
  have hyoff : realPt y ∉ c.trace := fun h => Set.disjoint_left.1 hav h hy
  have hbasep := base_eq hc hav hp hps
  have hbaseq := base_eq hc hav hq hqs
  have hyP : realPt y ∈ p.base := by rw [hbasep]; exact ⟨y,hy,rfl⟩
  have hyQ : realPt y ∈ q.base := by rw [hbaseq]; exact ⟨y,hy,rfl⟩
  obtain ⟨r,hr,hB⟩ := near_ball hyoff
  obtain ⟨u,hu,huH,hup⟩ := pocket_near_base hp hyP r hr
  obtain ⟨v,hv,hvH,hvq⟩ := pocket_near_base hq hyQ r hr
  let B := ball (y : ℂ) r ∩ {w : ℂ | 0 < w.im}
  have hBc : IsPreconnected B :=
    ((convex_ball _ _).inter (convex_halfSpace_gt Complex.imLm.isLinear 0)).isPreconnected
  have huB : u ∈ B := ⟨hu,huH⟩
  have hvB : v ∈ B := ⟨hv,hvH⟩
  have huv := hBc.subset_connectedComponentIn huB hB hvB
  obtain ⟨a,ha,hpa⟩ := hp.2.2.2.1
  obtain ⟨b,hb,hqb⟩ := hq.2.2.2.1
  have hpu : connectedComponentIn (H \ c.finiteTrace) a = connectedComponentIn (H \ c.finiteTrace) u :=
    connectedComponentIn_eq (hpa ▸ hup)
  have hqv : connectedComponentIn (H \ c.finiteTrace) b = connectedComponentIn (H \ c.finiteTrace) v :=
    connectedComponentIn_eq (hqb ▸ hvq)
  have hdom : points p.dom = points q.dom := by
    rw [hpa,hqb,hpu,hqv,connectedComponentIn_eq huv]
  exact SetLike.coe_injective hdom

end IGBlueprint.Lib.N14_1
