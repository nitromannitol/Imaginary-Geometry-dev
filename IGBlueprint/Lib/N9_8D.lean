import IGBlueprint.Lib.N9_8
import IGBlueprint.Lib.N17_2Comp
import IGBlueprint.Lib.N17_2Glue
import IGBlueprint.Lib.N17_2Window
import IGBlueprint.Lib.N1_1Curve

/-!
# Node 9.8: the two strip sides are disjoint when both incident pockets exist

`ispec c x` is the property chosen by `incident c x` (same body). If it has a witness at
`x = -1` and at `x = 1`, the two chosen pockets have disjoint domains (`disjoint_dom`), hence the
two strip sides are disjoint (`disjoint_sSide`).

The pocket at `-1` lies on the left (`side_left`). The point `realPt 1` is in the closure of the
domain of the pocket at `1` (its base), but not in the closure of the domain of the pocket at
`-1` (`not_mem_closure`): that closure is the image of `closure half` under the chart, whose
boundary values are the left base, the arc of the curve and the two ends of the arc.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology

namespace IGBlueprint.Lib.N9_8

open IGBlueprint

/-- The property chosen by `incident c x` (same body). -/
def ispec (c : Curve) (x : ℝ) (p : Pocket) : Prop :=
  p.ofChord c ∧ realPt x ∈ p.base ∧
    p.chart (realPt p.side.sign) = realPt x ∧
    (∀ z ∉ closure half, p.chart z = pole) ∧ ∀ z ∉ IGBlueprint.H, p.arg z = 0

theorem incident_spec {c : Curve} {x : ℝ} (h : ∃ p, ispec c x p) : ispec c x (incident c x) :=
  Classical.epsilon_spec h

theorem run_mem_trace (c : Curve) (t : ℝ) : c.run t ∈ c.trace := by
  rw [N17_2Window.run_eq]
  exact N17_2Chart.rep_mem_trace c _

theorem isClosed_trace (c : Curve) : IsClosed c.trace :=
  (isCompact_Icc.image (N17_2Window.continuous_run c)).isClosed

theorem openTrace_part_subset (c : Curve) (a b : ℝ) : (c.part a b).openTrace ⊆ c.trace := by
  have h1 : (c.part a b).openTrace ⊆ (c.part a b).trace :=
    image_mono (Ioo_subset_Icc_self : Ioo (0 : ℝ) 1 ⊆ Icc 0 1)
  refine h1.trans ?_
  rw [N17_2Glue.part_eq]
  exact N17_2Comp.trace_ofRaw_subset (isClosed_trace c) fun u => by
    rw [N17_2Glue.partRaw_apply]
    exact run_mem_trace c _

theorem realPt_mem_closure_half (r : ℝ) : realPt r ∈ closure half := by
  have hH : closure QuantumZipper.H = QuantumZipper.Hbar := Complex.closure_setOfPred_lt_im 0
  have hr : (r : ℂ) ∈ closure QuantumZipper.H := by
    rw [hH]
    show (0 : ℝ) ≤ (r : ℂ).im
    simp
  exact mem_closure_image OnePoint.continuous_coe.continuousAt hr

theorem realPt_injective : Function.Injective realPt := fun x y h =>
  Complex.ofReal_injective (OnePoint.coe_injective h)

theorem mem_physicalRay {s : Side} {r : ℝ} : realPt r ∈ s.physicalRay ↔ 0 < s.sign * r := by
  constructor
  · rintro ⟨u, hu, h⟩
    rw [← realPt_injective h]
    exact hu
  · intro h
    exact ⟨r, h, rfl⟩

theorem dom_subset {c : Curve} {p : Pocket} (hp : p.ofChord c) :
    points p.dom ⊆ IGBlueprint.H \ c.finiteTrace := by
  obtain ⟨z, -, hz⟩ := hp.2.2.2.1
  rw [hz]
  exact connectedComponentIn_subset _ _

theorem image_half {c : Curve} {p : Pocket} (hp : p.ofChord c) :
    p.chart '' half = onSphere p.dom :=
  hp.2.2.2.2.1.1.1.1.2.2.1.image_eq

/-- The domain closure misses the positive axis off the curve, for a left pocket. -/
theorem not_mem_closure {c : Curve} {p : Pocket} (hp : p.ofChord c) (hside : p.side = .left)
    {y : ℝ} (hy : 0 < y) (hyt : realPt y ∉ c.trace) : realPt y ∉ closure (onSphere p.dom) := by
  have hchart := hp.2.2.2.2.1
  have hbase := hp.2.2.2.2.2.1
  have hbank := hp.2.2.2.2.2.2.2.1
  have hK : IsCompact (p.chart '' closure half) :=
    isClosed_closure.isCompact.image_of_continuousOn hchart.1.1.2
  have hsub : closure (onSphere p.dom) ⊆ p.chart '' closure half := by
    rw [← image_half hp]
    exact closure_minimal (image_mono subset_closure) hK.isClosed
  intro hmem
  obtain ⟨w, hw, hwy⟩ := hsub hmem
  induction w using OnePoint.rec with
  | infty =>
    apply hyt
    have h2 : p.chart pole = c.run p.last := hchart.1.2.2
    rw [← hwy]
    show p.chart pole ∈ c.trace
    rw [h2]
    exact run_mem_trace c _
  | coe z =>
    have hz : 0 ≤ z.im := N1_1.mem_closure_half hw
    rcases hz.lt_or_eq with him | him
    · have h1 : p.chart (pt z) ∈ onSphere p.dom := by
        rw [← image_half hp]
        exact mem_image_of_mem _ (N17_2Chart.mem_half.2 him)
      obtain ⟨u, hu, hu'⟩ := h1
      have hu2 := (dom_subset hp hu).1
      have hu3 : pt u = pt (y : ℂ) := hu'.trans hwy
      rw [OnePoint.coe_injective hu3] at hu2
      have : (0 : ℝ) < (y : ℂ).im := hu2
      simp at this
    · have hzr : z = ((z.re : ℝ) : ℂ) := Complex.ext (by simp) (by simp [← him])
      have hpz : (↑z : OnePoint ℂ) = realPt z.re := by
        show pt z = pt ((z.re : ℝ) : ℂ)
        rw [← hzr]
      rw [hpz] at hwy
      rcases lt_trichotomy z.re 0 with hr | hr | hr
      · have h1 : p.chart (realPt z.re) ∈ p.base := by
          show p.chart (realPt z.re) ∈ p.chart '' p.side.physicalRay
          refine mem_image_of_mem _ (mem_physicalRay.2 ?_)
          rw [hside]
          show 0 < -1 * z.re
          linarith
        rw [hwy] at h1
        have h2 := hbase h1
        rw [mem_physicalRay, hside] at h2
        have h3 : 0 < -1 * y := h2
        linarith
      · apply hyt
        have h2 : p.chart (pt 0) = c.run p.first := hchart.1.2.1
        rw [← hwy, hr]
        show p.chart (pt ((0 : ℝ) : ℂ)) ∈ c.trace
        rw [Complex.ofReal_zero, h2]
        exact run_mem_trace c _
      · apply hyt
        have h1 : p.chart (realPt z.re) ∈ bank p.chart p.side.opp := by
          refine mem_image_of_mem _ (mem_physicalRay.2 ?_)
          rw [hside]
          show 0 < 1 * z.re
          linarith
        rw [hbank] at h1
        rw [← hwy]
        exact openTrace_part_subset c _ _ h1

theorem side_left {c : Curve} {p : Pocket} (hp : ispec c (-1) p) : p.side = .left := by
  have h := mem_physicalRay.1 (hp.1.2.2.2.2.2.1 hp.2.1)
  cases hs : p.side with
  | left => rfl
  | right =>
    rw [hs] at h
    have h' : 0 < (1 : ℝ) * -1 := h
    norm_num at h'

theorem mem_closure_dom {c : Curve} {q : Pocket} (hq : ispec c 1 q) :
    realPt 1 ∈ closure (onSphere q.dom) := by
  obtain ⟨r, ⟨u, -, rfl⟩, hr⟩ := hq.2.1
  rw [← image_half hq.1, ← hr]
  exact hq.1.2.2.2.2.1.1.1.2.image_closure
    (mem_image_of_mem _ (realPt_mem_closure_half u))

/-- The pockets at `-1` and `1` have disjoint domains. -/
theorem disjoint_dom {c : Curve} {p q : Pocket} (hp : ispec c (-1) p) (hq : ispec c 1 q) :
    Disjoint (points p.dom) (points q.dom) := by
  have hne : points p.dom ≠ points q.dom := by
    intro h
    have h1 : realPt 1 ∉ c.trace := fun ht =>
      Set.disjoint_left.1 hq.1.2.2.2.2.2.2.1 hq.2.1 ht
    apply not_mem_closure hp.1 (side_left hp) one_pos h1
    have h2 := mem_closure_dom hq
    unfold onSphere at h2 ⊢
    rwa [h]
  rw [Set.disjoint_left]
  intro z hzp hzq
  apply hne
  obtain ⟨a, -, ha⟩ := hp.1.2.2.2.1
  obtain ⟨b, -, hb⟩ := hq.1.2.2.2.1
  rw [ha] at hzp ⊢
  rw [hb] at hzq ⊢
  rw [connectedComponentIn_eq hzp, connectedComponentIn_eq hzq]

/-- The two strip sides are disjoint when both incident pockets exist. -/
theorem disjoint_sSide {c : Curve} (h1 : ∃ p, ispec c (-1) p) (h2 : ∃ p, ispec c 1 p) :
    Disjoint (sSide c .left) (sSide c .right) := by
  have hd := disjoint_dom (incident_spec h1) (incident_spec h2)
  rw [Set.disjoint_left]
  intro z hz1 hz2
  exact Set.disjoint_left.1 hd hz1.2 hz2.2

/-- The almost sure disjointness of the strip sides, from the almost sure existence of the two
incident pockets. -/
theorem ae_disjoint {ν : Measure Curve}
    (h : ∀ᵐ c ∂ν, (∃ p, ispec c (-1) p) ∧ ∃ p, ispec c 1 p) :
    ∀ᵐ c ∂ν, Disjoint (sSide c .left) (sSide c .right) :=
  h.mono fun _ hc => disjoint_sSide hc.1 hc.2

end IGBlueprint.Lib.N9_8
