import IGBlueprint.Lib.N77_3FinUni
import IGBlueprint.Lib.N77_3FinPull

/-!
# Node 77.3: the domain between two retained paths

`dom_make`: the chart after the first path, and the chart after the second path read in the first chart, give the chart of
the domain with both tips on its boundary. `Dom.up`: a boundary value in the open half-plane is on a retained path.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped Classical Real

namespace IGBlueprint.Lib.N77_3Fin

open IGBlueprint
open IGBlueprint.Lib.N13_1Fin (Sem Fine kor_shut kor_zero kor_pole kor_half exch_half)
open IGBlueprint.Lib.N7_3Fin (map_facts)
open IGBlueprint.Lib.N17_2Chart (mem_half pt_zero_mem pole_mem)

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable
attribute [-instance] curveTopology

namespace Sup

/-- A component is closed in the open set. -/
theorem comp_shut {A U : Set Sph} (hU : IsComp A U) {p : Sph} (hp : p ∈ closure U) (hA : p ∈ A) : p ∈ U := by
  obtain ⟨z, hz, rfl⟩ := hU
  have h1 : IsPreconnected (insert p (connectedComponentIn A z)) :=
    isPreconnected_connectedComponentIn.subset_closure (subset_insert _ _) (insert_subset hp subset_closure)
  exact h1.subset_connectedComponentIn (mem_insert_of_mem _ (mem_connectedComponentIn hz))
    (insert_subset hA (connectedComponentIn_subset _ _)) (mem_insert _ _)

/-- Points with values in the domain are in the open half-plane. -/
theorem fine_up {f : SphereMap} (hf : Fine f) {A : Set Sph} (hU : IsComp A (f '' half)) {p : Sph} (hp : p ∈ closure half)
    (hA : f p ∈ A) : p ∈ half := by
  have h1 : f p ∈ closure (f '' half) := hf.cont.image_closure ⟨p, hp, rfl⟩
  obtain ⟨y, hy, e⟩ := comp_shut hU h1 hA
  rw [hf.sg p hp y (kor_half hy) e.symm]
  exact hy

/-- **The domain between two paths.** -/
theorem dom_make {b d : Curve} {U U' : Set Sph} {f h : SphereMap} (hf : Fine f) (hh : Fine h)
    (hU : IsComp (half \ b.trace) U) (hfU : ChordChart f U b.finish pole) (hdc : d.trace ⊆ closure half)
    (hU' : IsComp (half \ d.trace) U') (hhU : ChordChart h U' d.finish pole) :
    Dom (b, d.map (f ∘ exchange)) (f ∘ exchange ∘ h ∘ exchange) := by
  set g : SphereMap := f ∘ exchange with hg
  have hgf : Fine g := hf.comp Fine.exch
  have hU1 : g '' half = U := by rw [hg, image_comp, exch_half]; exact hfU.1.1.2.2.1.image_eq
  have hU2 : h '' half = U' := hhU.1.1.2.2.1.image_eq
  obtain ⟨-, e2, e3⟩ := map_facts hdc hgf.cont
  have hk : kept (b, d.map g) = b.trace ∪ g '' d.trace := by unfold kept; rw [e3]
  have him : (f ∘ exchange ∘ h ∘ exchange) '' half = g '' U' := by
    rw [show f ∘ exchange ∘ h ∘ exchange = g ∘ (h ∘ exchange) from rfl, image_comp g, image_comp h, exch_half, hU2]
  have hUs : U ⊆ half \ b.trace := by obtain ⟨z, -, rfl⟩ := hU; exact connectedComponentIn_subset _ _
  have hUs' : U' ⊆ half \ d.trace := by obtain ⟨z, -, rfl⟩ := hU'; exact connectedComponentIn_subset _ _
  have hmem : ∀ x ∈ U', g x ∈ half \ (b.trace ∪ g '' d.trace) := fun x hx => by
    have h1 := hUs' hx
    have h2 : g x ∈ g '' half \ g '' d.trace := by rw [← hgf.image_sdiff hdc]; exact ⟨x, h1, rfl⟩
    have h3 := hUs (hU1 ▸ h2.1)
    exact ⟨h3.1, fun h => h.elim h3.2 h2.2⟩
  refine ⟨hgf.comp (hh.comp Fine.exch), ?_, ?_, ?_⟩
  · rw [him, hk]
    obtain ⟨z, hz, eU⟩ := id hU'
    have hzU : z ∈ U' := eU ▸ mem_connectedComponentIn hz
    refine ⟨g z, hmem z hzU, subset_antisymm ?_ ?_⟩
    · have h1 : IsPreconnected (g '' U') := by
        refine IsPreconnected.image (eU ▸ isPreconnected_connectedComponentIn) _ (hgf.cont.mono ?_)
        exact (hUs'.trans sdiff_subset).trans subset_closure
      refine h1.subset_connectedComponentIn ⟨z, hzU, rfl⟩ ?_
      rintro _ ⟨x, hx, rfl⟩
      exact hmem x hx
    · set C := connectedComponentIn (half \ (b.trace ∪ g '' d.trace)) (g z) with hC
      have hCs : C ⊆ half \ (b.trace ∪ g '' d.trace) := connectedComponentIn_subset _ _
      have hCc : IsPreconnected C := isPreconnected_connectedComponentIn
      have hzC : g z ∈ C := mem_connectedComponentIn (hmem z hzU)
      have hCU : C ⊆ U := by
        obtain ⟨y, -, eY⟩ := id hU
        have h2 : g z ∈ U := hU1 ▸ ⟨z, (hUs' hzU).1, rfl⟩
        rw [eY] at h2 ⊢
        rw [connectedComponentIn_eq h2]
        exact hCc.subset_connectedComponentIn hzC (hCs.trans (sdiff_subset_sdiff_right subset_union_left))
      have h3 := preimage_conn hgf.toSem hCc (hU1 ▸ hCU)
      have h4 : half ∩ g ⁻¹' C ⊆ U' := by
        have h5 : z ∈ half ∩ g ⁻¹' C := ⟨(hUs' hzU).1, hzC⟩
        rw [eU]
        refine h3.subset_connectedComponentIn h5 fun x hx => ⟨hx.1, fun hxd => ?_⟩
        exact (hCs hx.2).2 (.inr ⟨x, hxd, rfl⟩)
      intro p hp
      obtain ⟨x, hx, rfl⟩ := hU1.ge (hCU hp)
      exact ⟨x, h4 ⟨hx, hp⟩, rfl⟩
  · show f (exchange (h (exchange (pt 0)))) = b.finish
    rw [N7_1C.exchange_zero, hhU.2.2, N17_2Ends.exchange_pole, hfU.2.1]
  · show f (exchange (h (exchange pole))) = (d.map g).finish
    rw [N17_2Ends.exchange_pole, hhU.2.1, e2]
    rfl

end Sup

end IGBlueprint.Lib.N77_3Fin
