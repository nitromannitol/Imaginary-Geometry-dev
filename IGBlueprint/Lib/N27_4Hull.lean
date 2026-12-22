import InteractingSLE.Foundations.Loewner.HullBasic

/-! # Node 27.4: two membership forms for filled hulls -/

set_option autoImplicit false
open Set

namespace IGBlueprint.Lib.N27_4

theorem mem_fillH_of_mem {A : Set ℂ} {z : ℂ} (hz : z ∈ QuantumZipper.H) (h : z ∈ A) :
    z ∈ InteractingSLE.fillH A :=
  ⟨hz, Or.inl (subset_closure h)⟩

theorem inter_subset_fillH {A : Set ℂ} : QuantumZipper.H ∩ A ⊆ InteractingSLE.fillH A :=
  fun _ h => mem_fillH_of_mem h.1 h.2

end IGBlueprint.Lib.N27_4
