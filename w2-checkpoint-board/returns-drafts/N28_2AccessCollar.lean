import IGBlueprint.Lib.N28_2PolygonalWindows
import Mathlib.Topology.Connected.LocallyPathConnected

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric

namespace IGBlueprint.Lib.N28_2
open IGBlueprint

/-- Three prescribed access points in one open component admit a
compact connected union of two access paths.
The whole access admits one buffered finite rational collar
avoiding all closed obstacles excluded by the ambient component. -/
theorem three_point_access_collar {U : Window} {z : ℕ→ℂ} (hz : denseList U z)
    {A : Set ℂ} (ho : IsOpen A) (hc : IsConnected A) (hAU : A⊆points U)
    {x y w : ℂ} (hx : x∈A) (hy : y∈A) (hw : w∈A) :
    ∃ F : Finset (ℕ×ℚ),
      let V := win (⋃ i∈F,ball (z i.1) (i.2:ℝ))
      x∈points V ∧ y∈points V ∧ w∈points V ∧
      insideCompactly V U ∧ closure (points V)⊆A ∧ IsConnected (points V) := by
  have hp := ho.isConnected_iff_isPathConnected.1 hc
  obtain ⟨p,hpA⟩ := hp.joinedIn x hx y hy
  obtain ⟨q,hqA⟩ := hp.joinedIn x hx w hw
  let K := range p∪range q
  have hKc : IsCompact K :=
    (isCompact_range p.continuous).union (isCompact_range q.continuous)
  have hxp : x∈range p := ⟨0,by simp⟩
  have hxq : x∈range q := ⟨0,by simp⟩
  have hyK : y∈K := Or.inl ⟨1,by simp⟩
  have hwK : w∈K := Or.inr ⟨1,by simp⟩
  have hKconn : IsConnected K := IsConnected.union ⟨x,hxp,hxq⟩
    (isConnected_range p.continuous) (isConnected_range q.continuous)
  have hKA : K⊆A := union_subset (range_subset_iff.2 hpA) (range_subset_iff.2 hqA)
  obtain ⟨F,_,hKV,hVU,hVA,_,hVc⟩ :=
    finite_list_window hz hKc hKconn ho hKA (hKA.trans hAU)
  exact ⟨F,hKV (Or.inl hxp),hKV hyK,hKV hwK,hVU,hVA,hVc⟩

end IGBlueprint.Lib.N28_2
