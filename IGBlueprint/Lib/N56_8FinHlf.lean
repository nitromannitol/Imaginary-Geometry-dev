import IGBlueprint.Lib.N56_8FinDefs
import IGBlueprint.Lib.N43_2FinCtc

/-!
# Node 56.8: contacts of two rays of the half-plane field

`half_of_plane`: the local dimension at the contacts of two plane rays passes to the rays of the half-plane field. The rays are copied
level by level (`N43_2Fin.copy_plane`), and `Ans` only depends on the germs.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Real

namespace IGBlueprint.Lib.N56_8Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N28_4Fin IGBlueprint.Lib.N43_2Fin

theorem half_of_plane (hP : PlaneStep) : HalfStep := by
  intro b θ φ z w hb hz hw
  have hk := flowing_two
  obtain ⟨F, hF⟩ : ∃ F, PlaneVersion (sd 2) F := (graph28_3 N29_12Fin.frozen27_5 N28_2Proof.n28_2 hk).2.1
  have h1 := copy_plane (ι := Bool) hk hF hb (fun i => if i then z else w) (fun i => if i then θ else φ)
    (fun i => by cases i <;> simpa) (hP F hF θ φ z w)
  filter_upwards [h1, ae_fine_half (θ := θ) hk hb hz, ae_fine_half (θ := φ) hk hb hw] with h h2 h3 h4 s hs t ht hst
  obtain ⟨n₁, hn₁⟩ := before_exit hz h3 hs
  obtain ⟨n₂, hn₂⟩ := before_exit hw h4 ht
  obtain ⟨g, hg, -, h5⟩ := h2 (max n₁ n₂)
  obtain ⟨z1, a1⟩ := hn₁ _ (le_max_left _ _)
  obtain ⟨w1, a2⟩ := hn₂ _ (le_max_right _ _)
  obtain ⟨T, -, -, b2, b3⟩ := h5 true z1
  obtain ⟨T', -, -, c2, c3⟩ := h5 false w1
  simp only [ite_true] at b2 b3
  simp only [Bool.false_eq_true, ite_false] at c2 c3
  have d1 := a1 T b2
  have d2 := a2 T' c2
  have h6 := hg s t (by rw [← b3 s d1.le, ← c3 t d2.le]; exact hst)
  exact h6.germ (germ_of_eq ((gt_mem_nhds d1).mono fun r hr => b3 r (le_of_lt hr)))
    (germ_of_eq ((gt_mem_nhds d2).mono fun r hr => c3 r (le_of_lt hr)))

end IGBlueprint.Lib.N56_8Fin
