import IGBlueprint.Lib.N4_6BankStrip

/-! A future arc in a physical window cannot switch receiving components
through the cleared forward real bank. This argument permits any number of
real contacts, including an accumulation of excursion landing ends. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Complex Metric

namespace IGBlueprint.Lib.N4_6StayComponent

open QuantumZipper (Hbar)

/-- A component of an open planar set is relatively closed in that set. -/
theorem mem_component_of_mem_closure {U : Set ℂ} (hU : IsOpen U) {a z : ℂ}
    (hz : z ∈ closure (connectedComponentIn U a)) (hzU : z ∈ U) : z ∈ connectedComponentIn U a := by
  let L := connectedComponentIn U a
  let E := connectedComponentIn U z
  have hzE : z ∈ E := mem_connectedComponentIn hzU
  obtain ⟨w,hwE,hwL⟩ := mem_closure_iff.1 hz E hU.connectedComponentIn hzE
  have h1 := connectedComponentIn_eq hwE
  have h2 := connectedComponentIn_eq hwL
  rw [h2,h1.symm]
  exact hzE

/-- If a connected observed future consists of interior points in a local
trace complement and real points on its single forward collar, it stays in
the closure of the selected component once it has entered it. -/
theorem stays_component {U : Set ℂ} (hU : IsOpen U) {a : ℂ} {J : Set ℝ}
    (hJ : ∀ y ∈ J, ∃ ε > 0, ball (y : ℂ) ε ∩ QuantumZipper.H ⊆ connectedComponentIn U a)
    {S : Set ℂ} (hS : IsPreconnected S) (hSH : S ⊆ Hbar)
    (hdom : S ⊆ U ∪ Complex.ofReal '' J) (hstart : (S ∩ closure (connectedComponentIn U a)).Nonempty) :
    S ⊆ closure (connectedComponentIn U a) := by
  let L := connectedComponentIn U a
  let F := closure L
  let W := L ∪ ⋃₀ {O : Set ℂ | IsOpen O ∧ O ∩ Hbar ⊆ F}
  have hWo : IsOpen W := hU.connectedComponentIn.union (isOpen_sUnion fun O hO => hO.1)
  have hWF : W ∩ Hbar ⊆ F := by
    rintro z ⟨hz,hzH⟩
    rcases hz with hL | ⟨O,hO,hzO⟩
    · exact subset_closure hL
    · exact hO.2 ⟨hzO,hzH⟩
  have hSW : S ⊆ W ∪ Fᶜ := by
    intro z hz
    by_cases hzF : z ∈ F
    · apply Or.inl
      rcases hdom hz with hzU | ⟨y,hy,rfl⟩
      · exact Or.inl (mem_component_of_mem_closure hU hzF hzU)
      · obtain ⟨ε,hε,hsub⟩ := hJ y hy
        have hcl : ball (y : ℂ) ε ∩ Hbar ⊆ F := by
          rw [← InteractingSLE.closure_H]
          exact (isOpen_ball.inter_closure).trans (closure_mono hsub)
        exact Or.inr ⟨ball (y : ℂ) ε,⟨isOpen_ball,hcl⟩,mem_ball_self hε⟩
    · exact Or.inr hzF
  have hdis : S ∩ (W ∩ Fᶜ) = ∅ := by
    ext z
    exact ⟨fun hz => hz.2.2 (hWF ⟨hz.2.1,hSH hz.1⟩),False.elim⟩
  rcases (isPreconnected_iff_subset_of_disjoint.1 hS) W Fᶜ hWo isClosed_closure.isOpen_compl hSW hdis with hW | hF
  · exact fun z hz => hWF ⟨hW hz,hSH hz⟩
  · obtain ⟨z,hz1,hz2⟩ := hstart
    exact (hF hz1 hz2).elim

/-- The same result for the image of a continuous observed clock interval. -/
theorem continuation_in_component {U : Set ℂ} (hU : IsOpen U) {a : ℂ} {J : Set ℝ}
    (hJ : ∀ y ∈ J, ∃ ε > 0, ball (y : ℂ) ε ∩ QuantumZipper.H ⊆ connectedComponentIn U a)
    {γ : ℝ → ℂ} {u t : ℝ} (hut : u ≤ t) (hc : ContinuousOn γ (Icc u t))
    (hH : MapsTo γ (Icc u t) Hbar) (hdom : MapsTo γ (Icc u t) (U ∪ Complex.ofReal '' J))
    (hstart : γ u ∈ closure (connectedComponentIn U a)) :
    MapsTo γ (Icc u t) (closure (connectedComponentIn U a)) := by
  intro z hz
  exact stays_component hU hJ (isPreconnected_Icc.image _ hc) (image_subset_iff.2 hH)
    (image_subset_iff.2 hdom) ⟨γ u,⟨u,⟨le_rfl,hut⟩,rfl⟩,hstart⟩ ⟨z,hz,rfl⟩

end IGBlueprint.Lib.N4_6StayComponent
