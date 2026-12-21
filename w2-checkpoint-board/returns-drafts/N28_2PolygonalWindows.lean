import IGBlueprint.Lib.N28_2CountableWindows

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Bornology
open LQGMetric

namespace IGBlueprint.Lib.N28_2
open IGBlueprint

/-- Finite unions of disks with prescribed dense-list centers and
rational radii give a countable family of buffered connected windows
around any compact connected physical subarc or union of subarcs.
If a larger open set has a chosen logarithm sheet, these windows
preserve that same sheet. -/
theorem finite_list_window {U : Window} {z : ℕ → ℂ} (hz : denseList U z)
    {K A : Set ℂ} (hK : IsCompact K) (hConn : IsConnected K) (hA : IsOpen A)
    (hKA : K ⊆ A) (hKU : K ⊆ points U) :
    ∃ F : Finset (ℕ × ℚ),
      let V := win (⋃ i ∈ F, ball (z i.1) (i.2 : ℝ))
      (∀ i ∈ F, 0 < i.2) ∧ K ⊆ points V ∧ insideCompactly V U ∧
      closure (points V) ⊆ A ∧ Greenian V ∧ IsConnected (points V) := by
  classical
  let I := {i : ℕ × ℚ // 0 < i.2 ∧ (K ∩ ball (z i.1) (i.2 : ℝ)).Nonempty ∧
    closedBall (z i.1) (i.2 : ℝ) ⊆ A ∩ points U}
  let B (i : I) := ball (z i.1.1) (i.1.2 : ℝ)
  have hcover : K ⊆ ⋃ i : I, B i := by
    intro x hx
    obtain ⟨i,r,hr,hmem,hsub⟩ := exists_buffered_list_disk hz (hKU hx) (hA.mem_nhds (hKA hx))
    exact mem_iUnion.2 ⟨⟨(i,r),hr,⟨x,hx,hmem⟩,hsub⟩,hmem⟩
  obtain ⟨S,hS⟩ := hK.elim_finite_subcover B (fun _ => isOpen_ball) hcover
  let F := S.image Subtype.val
  let V := win (⋃ i ∈ F, ball (z i.1) (i.2 : ℝ))
  have hV : points V = ⋃ i ∈ F, ball (z i.1) (i.2 : ℝ) :=
    (isOpen_biUnion fun _ _ => isOpen_ball).interior_eq
  have hFdata (i : ℕ × ℚ) (hi : i ∈ F) :
      0 < i.2 ∧ (K ∩ ball (z i.1) (i.2 : ℝ)).Nonempty ∧
      closedBall (z i.1) (i.2 : ℝ) ⊆ A ∩ points U := by
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.1 hi
    exact j.2
  have hKV : K ⊆ points V := by
    intro x hx
    obtain ⟨i,hi,hm⟩ := mem_iUnion₂.1 (hS hx)
    rw [hV]
    exact mem_iUnion₂.2 ⟨i.1,Finset.mem_image.2 ⟨i,hi,rfl⟩,hm⟩
  have hcl : closure (points V) = ⋃ i ∈ F, closedBall (z i.1) (i.2 : ℝ) := by
    rw [hV,Finset.closure_biUnion]
    apply iUnion_congr fun i => iUnion_congr fun hi => ?_
    exact closure_ball _ (ne_of_gt (by exact_mod_cast (hFdata i hi).1))
  have hclsub : closure (points V) ⊆ A ∩ points U := by
    rw [hcl]
    exact iUnion₂_subset fun i hi => (hFdata i hi).2.2
  have hcomp : IsCompact (closure (points V)) := by
    rw [hcl]
    exact F.finite_toSet.isCompact_biUnion fun _ _ => isCompact_closedBall _ _
  have hPre : IsPreconnected (points V) := by
    obtain ⟨x,hx⟩ := hConn.nonempty
    apply isPreconnected_of_forall x
    intro y hy
    rw [hV] at hy
    obtain ⟨i,hi,hyi⟩ := mem_iUnion₂.1 hy
    have hB : ball (z i.1) (i.2 : ℝ) ⊆ points V := by
      intro y hy
      rw [hV]
      exact mem_iUnion₂.2 ⟨i,hi,hy⟩
    exact ⟨K ∪ ball (z i.1) (i.2 : ℝ),union_subset hKV hB,
      Or.inl hx,Or.inr hyi,hConn.isPreconnected.union' (hFdata i hi).2.1 (convex_ball _ _).isPreconnected⟩
  exact ⟨F,fun i hi => (hFdata i hi).1,hKV,⟨hcomp,hclsub.trans inter_subset_right⟩,
    hclsub.trans inter_subset_left,⟨hConn.nonempty.mono hKV,zbAdmissible_of_isBounded (hcomp.isBounded.subset subset_closure)⟩,
    ⟨hConn.nonempty.mono hKV,hPre⟩⟩

end IGBlueprint.Lib.N28_2
