import InteractingSLE.Spec.ZhanGT4.FrozenMeas

/-! A random continuous image which is a half-plane hull has a
measurable mapping-out function and spatial derivatives. Applied to
the original-time passive chart, this avoids reading the retargeted
driver at an inverse random clock. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology Complex MeasureTheory
open InteractingSLE QuantumZipper ConformalImage
namespace IGBlueprint.Lib.N4_1

theorem measurable_image_mapOut {Ω : Type} [MeasurableSpace Ω] {G : Set Ω} (hG : MeasurableSet G)
    {A : Set ℂ} {ψ : Ω → ℂ → ℂ} (hψm : ∀ z ∈ A, Measurable (G.indicator fun ω => ψ ω z))
    (hψc : ∀ ω ∈ G, ContinuousOn (ψ ω) A) (hE : ∀ ω ∈ G, IsHPHull (ψ ω '' A)) :
    (∀ z : ℂ, MeasurableSet {ω | ω ∈ G ∧ z ∈ H \ ψ ω '' A}) ∧
      ∀ (k : ℕ) (z : ℂ), Measurable ({ω | ω ∈ G ∧ z ∈ H \ ψ ω '' A}.indicator fun ω =>
        deriv^[k] (mapOut (ψ ω '' A)) z) := by
  classical
  let K := fun ω : Ω => if ω ∈ G then closure (ψ ω '' A) else ∅
  have hK := ZhanGT4.isDyadicHitMeasurable_closure_image hG hψm hψc
  have hKc : ∀ ω, IsCompact (K ω) := by
    intro ω
    by_cases hω : ω ∈ G
    · simpa [K,hω] using (hE ω hω).2.1.isCompact_closure
    · simp [K,hω]
  have hKp : ∀ ω, IsPreconnected (K ω ∪ Restart.lowerHalf) := by
    intro ω
    by_cases hω : ω ∈ G
    · have h := (hE ω hω).isPreconnected_union_lowerHalf.closure
      rw [closure_union,InteractingSLE.isClosed_lowerHalf.closure_eq] at h
      simpa only [K,hω,if_pos,Restart.lowerHalf] using h
    · simpa [K,hω,Restart.lowerHalf] using InteractingSLE.isPreconnected_lowerHalf
  have hfill : ∀ ω ∈ G, fillH (K ω) = ψ ω '' A := by
    intro ω hω
    simp only [K,hω,if_pos]
    have he : fillH (closure (ψ ω '' A)) = fillH (ψ ω '' A) := fillH_congr (by rw [closure_closure])
    exact he.trans (hE ω hω).fillH_eq
  have hdom : ∀ z : ℂ, MeasurableSet {ω | ω ∈ G ∧ z ∈ H \ ψ ω '' A} := by
    intro z
    have he : {ω | ω ∈ G ∧ z ∈ H \ ψ ω '' A} = G ∩ {ω | z ∈ H \ fillH (K ω)} := by
      ext ω
      by_cases hω : ω ∈ G <;> simp [hω,hfill]
    rw [he]
    exact hG.inter (Restart.measurableSet_mem_H_diff_fillH hK hKc z)
  have hmap : ∀ z : ℂ, Measurable ({ω | ω ∈ G ∧ z ∈ H \ ψ ω '' A}.indicator fun ω => mapOut (ψ ω '' A) z) := by
    intro z
    have he : ({ω | ω ∈ G ∧ z ∈ H \ ψ ω '' A}.indicator fun ω => mapOut (ψ ω '' A) z) =
        G.indicator ({ω | z ∈ H \ fillH (K ω)}.indicator fun ω => mapOut (fillH (K ω)) z) := by
      funext ω
      by_cases hω : ω ∈ G
      · rw [indicator_of_mem hω]
        by_cases hz : z ∈ H \ ψ ω '' A
        · rw [indicator_of_mem (show ω ∈ {ω | ω ∈ G ∧ z ∈ H \ ψ ω '' A} from ⟨hω,hz⟩),
            indicator_of_mem (show ω ∈ {ω | z ∈ H \ fillH (K ω)} by rwa [mem_ofPred_eq,hfill ω hω]),hfill ω hω]
        · rw [indicator_of_notMem (fun h => hz h.2),indicator_of_notMem (show ω ∉ {ω | z ∈ H \ fillH (K ω)} by rw [mem_ofPred_eq,hfill ω hω];exact hz)]
      · rw [indicator_of_notMem (fun h => hω h.1),indicator_of_notMem hω]
    rw [he]
    exact (Restart.measurable_indicator_mapOut hK hKc hKp z).indicator hG
  exact ⟨hdom,fun k z => ZhanGT4.measurable_indicator_iterDeriv (fun ω hω => (hE ω hω).2.2.1)
    hdom (fun ω hω => (ConformalImage.isMapOut_mapOut (hE ω hω)).1.1) hmap k z⟩

end IGBlueprint.Lib.N4_1

#print axioms IGBlueprint.Lib.N4_1.measurable_image_mapOut
