import IGBlueprint.Lib.N53_4FinVwA
import IGBlueprint.Lib.N45_1Fin
import IGBlueprint.Lib.N46_3FinChn

/-!
# Node 53.4: two charts of one domain

`chart_uniq`: the normalized chart and its capacity are unique. `Seen`: a disk view `o` of the domain of a lift `d` at the physical time `t₀`:
its time is the capacity time, its chart is the chart of 45.1, and the impressions agree.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric MeasureTheory
open scoped Real NNReal Classical

namespace IGBlueprint.Lib.N53_4Fin
open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N45_1Fin (Chart lg bd time_phys phys_time points_dom chart)

variable {U : Window} {s s' : ℝ} {f g : SphereMap}

/-- **The normalized chart and its capacity are unique.** -/
theorem chart_uniq (h : Chart U s f) (h' : Chart U s' g) : s = s' ∧ (∀ z ∈ closure D, f (pt z) = g (pt z)) ∧ lg f s = lg g s' := by
  obtain rfl := N34_5Fin.lvl_eq h.norm h'.norm
  have h1 : ∀ z ∈ D, f (pt z) = g (pt z) := fun z hz => N46_3Fin.chart_same h'.norm h.norm hz
  have h2 : ∀ z ∈ closure D, f (pt z) = g (pt z) := fun z hz =>
    (show EqOn (fun z => f (pt z)) (fun z => g (pt z)) D from h1).of_subset_closure h.cont_pt h'.cont_pt subset_closure subset_rfl hz
  refine ⟨rfl, h2, ?_⟩
  have h3 : ∀ z ∈ D, localCoord f z = localCoord g z := fun z hz => congrArg value (h1 z hz)
  have h4 : deriv (localCoord f) 0 = deriv (localCoord g) 0 := by rw [h.norm.2.2, h'.norm.2.2]
  unfold lg logRatio logAt
  congr 1
  funext k
  refine propext (and_congr Iff.rfl (and_congr Iff.rfl (forall₂_congr fun z hz => ?_)))
  show _ = (if z = 0 then deriv (localCoord f) 0 else localCoord f z / z) ↔ _ = (if z = 0 then deriv (localCoord g) 0 else localCoord g z / z)
  rw [h4, h3 z hz]

/-- The view `o` of the domain at the physical time `t₀`. -/
structure Seen (d : InwardLift) (o : OuterView) (U : Window) (t₀ : ℝ) : Prop where
  phys : d.phys o.time = t₀
  region : win (d.regionAt o.time) = U
  chart : Chart U o.time o.f
  same : ∀ z ∈ closure D, d.f o.time (pt z) = o.f (pt z)
  imp : ∀ x, o.impression x = if o.f (cpt x) = pole then pt 1 else packed (d.impression o.time x)

theorem seen_of {d : InwardLift} (hd : d.valid) (hc : d.clock) {o : OuterView} {t₀ : ℝ} (hU : points U = d.dom t₀) (h : normalizedDisk U o.time o.f)
    (h' : ContinuousOn o.f (closure disc)) : Seen d o U t₀ := by
  have h0 : Chart U o.time o.f := ⟨h, h'⟩
  have hW : win (d.dom t₀) = U := TopologicalSpace.Opens.ext (by
    show points (win (d.dom t₀)) = points U
    rw [points_dom hd, hU])
  have h1 := chart hc (d.time t₀)
  have h2 : d.regionAt (d.time t₀) = d.dom t₀ := by unfold InwardLift.regionAt; rw [phys_time hc]
  rw [h2, hW] at h1
  obtain ⟨e1, e2, e3⟩ := chart_uniq h1 h0
  rw [e1] at e2 e3 h2
  refine ⟨by rw [← e1, phys_time hc], by rw [h2, hW], h0, e2, fun x => ?_⟩
  unfold OuterView.impression
  by_cases hp : o.f (cpt x) = pole
  · rw [ite_eq_left hp, ite_eq_left hp]
  · rw [ite_eq_right hp, ite_eq_right hp]
    congr 1
    show _ = (x : ℂ) * Complex.I + limUnder (𝓝[D] (cis x)) (lg (d.f o.time) o.time)
    rw [e3]; rfl

end IGBlueprint.Lib.N53_4Fin
