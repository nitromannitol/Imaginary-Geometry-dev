import InteractingSLE.Foundations.Topology.ThetaCurve

/-! In the finite-observation reduction, erasing initial pieces inside retained enclosing
loops leaves every exterior complementary face unchanged. -/

set_option autoImplicit false

open Set Topology
open LQGMetric.JordanMap (IsJordanCurve)
open InteractingSLE.WangWu (jordanIn jordanOut disjoint_jordanIn_jordanOut)

namespace IGBlueprint.Lib.N30_1EnclosingLoops

/-- A face exterior to all retained Jordan loops is unaffected by removing any subset of
the traversals lying inside those loops. -/
theorem connectedComponentIn_eq_of_remove_enclosed {ι : Type*} {V K K' : Set ℂ} {z : ℂ}
    (J : ι → Set ℂ) (hJ : ∀ i, IsJordanCurve (J i)) (hkeep : K' ⊆ K)
    (hloops : ∀ i, J i ⊆ K') (hremoved : K \ K' ⊆ ⋃ i, jordanIn (J i))
    (hz : z ∈ V \ K') (hout : ∀ i, z ∈ jordanOut (J i)) :
    connectedComponentIn (V \ K) z = connectedComponentIn (V \ K') z := by
  let C := connectedComponentIn (V \ K') z
  have hzC : z ∈ C := mem_connectedComponentIn hz
  have hCpre : IsPreconnected C := isPreconnected_connectedComponentIn
  have hCout : ∀ i, C ⊆ jordanOut (J i) := by
    intro i
    have hCJ : Disjoint C (J i) := by
      rw [disjoint_left]
      intro x hx hxi
      exact (connectedComponentIn_subset _ _ hx).2 (hloops i hxi)
    exact InteractingSLE.WangWu.IsPreconnected.subset_jordanOut (hJ i) hCpre hCJ
      ⟨z, hzC, hout i⟩
  have hCK : C ⊆ V \ K := by
    intro x hx
    have hxV := connectedComponentIn_subset _ _ hx
    refine ⟨hxV.1, fun hxK => ?_⟩
    obtain ⟨i, hi⟩ := mem_iUnion.mp (hremoved ⟨hxK, hxV.2⟩)
    exact disjoint_left.mp (disjoint_jordanIn_jordanOut (J i)) hi (hCout i hx)
  have hV : V \ K ⊆ V \ K' := fun _ hx => ⟨hx.1, fun hk => hx.2 (hkeep hk)⟩
  exact (connectedComponentIn_mono z hV).antisymm (hCpre.subset_connectedComponentIn hzC hCK)

end IGBlueprint.Lib.N30_1EnclosingLoops
