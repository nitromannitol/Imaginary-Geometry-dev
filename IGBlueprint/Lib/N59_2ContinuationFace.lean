import IGBlueprint.Geometry

set_option autoImplicit false
noncomputable section
open Set Topology
namespace IGBlueprint.Lib.N59_2

/-- A simple continuation to the pole avoiding the cut away from its initial
point lies in the closure of the face incident on the pole. -/
theorem continuation_face {C Y : Curve} {P Q : Region}
    (hSides : ∀ S : Region, IsPreconnected S → S⊆closure half\C.trace →
      S⊆closure P ∨ S⊆closure Q)
    (hI : closure P∩closure Q⊆C.trace) (hPole : pole∉C.trace) (hP : pole∈closure P)
    (hYc : Continuous Y.run) (hY : Y.Simple) (h0 : Y.start=C.finish)
    (h1 : Y.finish=pole) (hYhalf : Y.trace⊆closure half)
    (hjoin : C.trace∩Y.trace={C.finish}) : Y.trace⊆closure P := by
  let S := Y.run '' Ioc 0 1
  have hSc : IsPreconnected S := isPreconnected_Ioc.image _ hYc.continuousOn
  have hST : S⊆Y.trace := image_mono Ioc_subset_Icc_self
  have hS : S⊆closure half\C.trace := by
    intro z hz
    refine ⟨hYhalf (hST hz),?_⟩
    intro hc
    have he : z=C.finish := by
      have h : z∈C.trace∩Y.trace := ⟨hc,hST hz⟩
      rw [hjoin] at h
      exact h
    obtain ⟨t,ht,rfl⟩ := hz
    have ht0 : t=0 := hY (Ioc_subset_Icc_self ht) (by simp [unitInterval]) (he.trans h0.symm)
    exact (ne_of_gt ht.1) ht0
  have hSp : pole∈S := ⟨1,⟨zero_lt_one,le_rfl⟩,h1⟩
  have hSP : S⊆closure P := by
    rcases hSides S hSc hS with h|h
    · exact h
    · exact False.elim (hPole (hI ⟨hP,h hSp⟩))
  have ht : Y.trace⊆closure S := by
    change Y.run '' Icc 0 1⊆closure S
    rw [←closure_Ioc (zero_ne_one:(0:ℝ)≠1)]
    exact hYc.continuousOn.image_closure
  exact ht.trans (closure_minimal hSP isClosed_closure)

end IGBlueprint.Lib.N59_2
