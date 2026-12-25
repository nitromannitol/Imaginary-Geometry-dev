import MoT.S03A2G

/-!
# A2.

The text: "Local harmonic or continuous additions pass through convergence in probability by local uniform convergence of their
regularizations." "A continuous addition `u` (extending continuously to the edge for length) multiplies the measures by `exp (λu)`,
including random additions." "Use the limit when it exists. These assertions are unchanged by continuous additions."

The event is one for all `u`, so `u` may be random (chosen from the field).

`area_class` and `edge_class` use the statements `S03A1B.fields_area` and `S03A1B.fields_edge` (piece 3.A1b); the other theorems
are deterministic and use nothing open.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S03A2

open MoT.Anc MoT.S03A1B

/-- **For one field, area** (deterministic): the event of 3.A1b gives the rule. -/
theorem area_event {γ : ℝ} {U : Window} {h : Fld U} (H : AreaEvent γ h) : AreaWeyl γ h :=
  have G : AreaGood γ h := H.good
  ⟨G, fun _ hu => (area_weyl G hu).1, fun _ hu => (area_weyl G hu).2⟩

/-- **For one field, length** (deterministic). -/
theorem edge_event {γ : ℝ} {U : Window} {J : Set ℝ} {h : Fld U} (hJ : FlatEdge U J) (H : EdgeEvent γ J h) :
    EdgeWeyl γ J h :=
  ⟨H, fun _ hu => (edge_weyl hJ H hu).1, fun _ hu => (edge_weyl hJ H hu).2⟩

/-- **Local, area** (deterministic): the good event passes to every open `V ⊆ U`, and the area of `h|_V` is the area of `h` on `V`. -/
theorem area_local {γ : ℝ} {U V : Window} (hVU : V ≤ U) {h : Fld U} (H : AreaGood γ h) :
    AreaGood γ (restrictField V h) ∧ qArea γ (restrictField V h) = (qArea γ h).restrict (points V) := area_loc hVU H

/-- **Local, length** (deterministic). -/
theorem edge_local {γ : ℝ} {U V : Window} {I J : Set ℝ} (hVU : V ≤ U) (hI : FlatEdge V I) (hIJ : I ⊆ J) {h : Fld U}
    (H : EdgeEvent γ J h) :
    EdgeEvent γ I (restrictField V h) ∧ edgeLen γ I (restrictField V h) = (edgeLen γ J h).restrict I := edge_loc hVU hI hIJ H

/-- The area is the limit along dyadic circles, DMS (1.1). -/
theorem AreaGood.circles {γ : ℝ} {U : Window} {h : Fld U} (H : AreaGood γ h) : qArea γ h = areaLimit γ h := area_circles H

/-- **A2, area.** For every law of the class (locally a GFF plus a continuous function), almost every field has limits for the area, and
so has `h + u` for all continuous `u` at once, with `μ_{h+u} = e^{γu} μ_h`. -/
theorem area_class {γ : ℝ} (hγ : γ ∈ Ioo 0 2) (U : Window) (μ : Measure (Fld U)) (hμ : LocGFF U μ) :
    ∀ᵐ h ∂μ, AreaWeyl γ h := by
  obtain ⟨z, r, hz, hc, hd⟩ := hμ
  have hW : ∀ i, ballW (z i) (r i) ≤ U := fun i => Metric.ball_subset_closedBall.trans (hz i)
  have h1 : ∀ i, ∀ᵐ h ∂μ, AreaGood γ (restrictField (ballW (z i) (r i)) h) := fun i =>
    ae_of_ae_map (Lib.N2_3R.measurable_restrictField (hW i)).aemeasurable (dom_area hγ (hd i))
  filter_upwards [ae_all_iff.2 h1] with h hh
  have G := area_glue hW hc hh
  exact ⟨G, fun _ hu => (area_weyl G hu).1, fun _ hu => (area_weyl G hu).2⟩

/-- **A2, length** on a flat free edge `J`, with `ν_{h+u} = e^{γu/2} ν_h` for all `u` which are continuous up to the edge. -/
theorem edge_class {γ : ℝ} (hγ : γ ∈ Ioo 0 2) (U : Window) (J : Set ℝ) (μ : Measure (Fld U)) (hJ : FlatEdge U J)
    (hμ : LocGFFEdge U J μ) : ∀ᵐ h ∂μ, EdgeWeyl γ J h := by
  obtain ⟨x, r, hW, hc, hd⟩ := hμ
  have h1 : ∀ i, ∀ᵐ h ∂μ, EdgeEvent γ (Ioo (x i - r i) (x i + r i)) (restrictField (halfBallW (x i) (r i)) h) := fun i =>
    ae_of_ae_map (Lib.N2_3R.measurable_restrictField (hW i)).aemeasurable (dom_edge hγ (hd i))
  filter_upwards [ae_all_iff.2 h1] with h hh
  exact edge_event hJ (edge_glue hJ hW (fun i => flat_half _ _) hc hh)

end MoT.S03A2
