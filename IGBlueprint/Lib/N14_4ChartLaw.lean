import IGBlueprint.Lib.N14_4Coarsen
import IGBlueprint.Lib.GivenOutput
import IGBlueprint.Lib.N14_1Det

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology

namespace IGBlueprint.Lib.N14_4

open IGBlueprint N17_2Chart N14_1

/-- Borel reading by a chart on the compact set carrying the curves. -/
def mapOnTrace (K : Set Sph) (f : SphereMap) : Curve → Curve := by
  classical
  exact {c | c.trace ⊆ K}.piecewise (fun c => c.map f) id

theorem mapOnTrace_apply {K : Set Sph} {f : SphereMap} {c : Curve}
    (hc : c.trace ⊆ K) : mapOnTrace K f c = c.map f := by
  classical
  exact Set.piecewise_eq_of_mem _ _ _ hc

theorem measurable_mapOnTrace {K : Set Sph} (hK : IsCompact K) {f : SphereMap}
    (hf : ContinuousOn f K) : Measurable (mapOnTrace K f) := by
  classical
  exact ContinuousOn.measurable_piecewise (continuousOn_map hK hf)
    continuous_id.continuousOn (isClosed_traceIn hK.isClosed).measurableSet

/-- Applying a measurable change of coordinates to each of the two observations
pushes the conditional kernel forward, provided the first observation can still
be recovered almost surely from its new coordinates. -/
theorem given_transform {Ω X Y X' Y' : Type} [MeasurableSpace Ω] [StandardBorelSpace Ω]
    [MeasurableSpace X] [StandardBorelSpace X] [MeasurableSpace X'] [StandardBorelSpace X']
    [MeasurableSpace Y] [MeasurableSpace Y'] [StandardBorelSpace Y'] [Nonempty Y']
    {P : Measure Ω} [IsFiniteMeasure P] {F : Ω → X} {G : Ω → Y}
    (hF : Measurable F) (hG : Measurable G) {K : X → Measure Y}
    (h : Given P F G K) {A : X → X'} {B : X' → X} {C : Y → Y'}
    (hA : Measurable A) (hC : Measurable C) (hBA : ∀ᵐ ω ∂P, B (A (F ω)) = F ω) :
    Given P (A ∘ F) (C ∘ G) (fun x' => (K (B x')).map C) := by
  have hK := N29_2.given_comp_output h hC
  have hEq : ∀ᵐ x ∂P.map F, (K x).map C = (K (B (A x))).map C :=
    AeFactor.ae_map_of_ae hF (hBA.mono fun ω h => by rw [h])
  have hK' := N14_1.given_kernel_congr hK hEq
  exact given_coarsen hF (hC.comp hG) hA hK'

/-- The compact inverse of a strip chart recovers a curve in the closed half-plane,
and the forward chart recovers curves carried by the compact image. -/
theorem mapOnTrace_inverse {f : SphereMap} {U : Region} {x y : Sph}
    (hf : StripChart f U x y) :
    let K := closure half
    let L := f '' K
    let g := InverseOn f K
    (∀ c : Curve, c.trace ⊆ K → mapOnTrace L g (mapOnTrace K f c) = c) ∧
    (∀ c : Curve, c.trace ⊆ L → mapOnTrace K f (mapOnTrace L g c) = c) := by
  intro K L g
  have hK : IsCompact K := isClosed_closure.isCompact
  have hfc : ContinuousOn f K := hf.1.1.2
  have hL : IsCompact L := hK.image_of_continuousOn hfc
  have hgc : ContinuousOn g L := continuousOn_inverseOn hK hfc hf.2
  have hfm : MapsTo f K L := fun _ h => mem_image_of_mem _ h
  have hgm : MapsTo g L K := fun _ h => (inverseOn_spec h).1
  refine ⟨fun c hc => ?_, fun c hc => ?_⟩
  · rw [mapOnTrace_apply hc,
      mapOnTrace_apply (N17_2Comp.trace_map_subset hK hc hfc hfm hL.isClosed),
      map_map hK hL hc hfc hfm hgc]
    calc
      c.map (g ∘ f) = c.map id := N17_2Chart.map_congr (f := g ∘ f) (g := id) hc
        (fun q hq => hf.2 (inverseOn_spec (hfm hq)).1 hq (inverseOn_spec (hfm hq)).2)
      _ = c := N1_1.map_id c

  · rw [mapOnTrace_apply hc,
      mapOnTrace_apply (N17_2Comp.trace_map_subset hL hc hgc hgm hK.isClosed),
      map_map hL hK hc hgc hgm hfc]
    calc
      c.map (f ∘ g) = c.map id := N17_2Chart.map_congr (f := f ∘ g) (g := id) hc
        (fun q hq => (inverseOn_spec hq).2)
      _ = c := N1_1.map_id c


end IGBlueprint.Lib.N14_4
