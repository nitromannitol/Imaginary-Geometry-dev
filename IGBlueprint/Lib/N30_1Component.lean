import IGBlueprint.Schedules
import IGBlueprint.Lib.SphereTopology

/-! The complementary components of a face meet the original closed set. -/

set_option autoImplicit false
noncomputable section

open Set Topology

namespace IGBlueprint.Lib.N30_1Component

theorem isOpen_window_diff_schedule {n m : ℕ} {U V : Window} (hVU : points V ⊆ points U)
    (z : Fin n → ℂ) (γ : Fin n → Ray) (s : Schedule n m) :
    IsOpen (points V \ Schedule.union U z γ s) := by
  unfold Schedule.union
  have heq : ∀ S : Set ℂ, points V \ (points U ∩ S) = points V ∩ Sᶜ := by
    intro S
    ext w
    exact ⟨fun ⟨hv, hn⟩ => ⟨hv, fun hs => hn ⟨hVU hv, hs⟩⟩,
      fun ⟨hv, hn⟩ => ⟨hv, fun hs => hn hs.2⟩⟩
  rw [heq]
  exact V.isOpen.inter isClosed_closure.isOpen_compl

section Topology

variable {X : Type} [TopologicalSpace X] [LocallyConnectedSpace X]
variable {O A : Set X}

/-- A component of the complement of an open face contains a point of the original closed
set. For a point in a different face, its closure stays off the chosen face and reaches the
original closed set. -/
theorem component_compl_meets [PreconnectedSpace X] (hO : IsOpen O) (hA : IsComp O A)
    {C : Set X} (hC : IsComp Aᶜ C) : (C ∩ Oᶜ).Nonempty := by
  obtain ⟨a, haO, rfl⟩ := hA
  obtain ⟨c, hcA, rfl⟩ := hC
  by_cases hcO : c ∈ O
  · let B := connectedComponentIn O c
    have hcB : c ∈ B := mem_connectedComponentIn hcO
    have hB : Disjoint B (connectedComponentIn O a) := by
      refine disjoint_left.mpr fun y hyB hyA => hcA ?_
      have heq : B = connectedComponentIn O a :=
        (connectedComponentIn_eq hyB).trans (connectedComponentIn_eq hyA).symm
      exact heq ▸ hcB
    have hBcl : closure B ⊆ (connectedComponentIn O a)ᶜ :=
      closure_minimal (disjoint_left.mp hB) hO.connectedComponentIn.isClosed_compl
    have hBne : B ≠ univ := by
      intro heq
      have haB : a ∈ B := heq.symm ▸ mem_univ a
      exact (disjoint_left.mp hB) haB (mem_connectedComponentIn haO)
    obtain ⟨y, hy⟩ := nonempty_frontier_iff.mpr ⟨⟨c, hcB⟩, hBne⟩
    exact ⟨y, isPreconnected_connectedComponentIn.closure.subset_connectedComponentIn
      (subset_closure hcB) hBcl (frontier_subset_closure hy),
      SphereTopology.frontier_subset_compl_of_isComp hO ⟨c, hcO, rfl⟩ hy⟩
  · exact ⟨c, mem_connectedComponentIn hcA, hcO⟩

/-- When the original closed set is covered by finitely many nonempty preconnected sets, the
complementary components of each face are indexed by points in those sets. Each component
contains an entire set of the cover. -/
theorem componentsOf_compl_eq_range [PreconnectedSpace X] {ι : Type*}
    (hO : IsOpen O) (hA : IsComp O A) (K : ι → Set X) (p : ι → X) (hp : ∀ i, p i ∈ K i)
    (hK : ∀ i, IsPreconnected (K i)) (hcover : Oᶜ = ⋃ i, K i) :
    componentsOf Aᶜ = range (fun i => connectedComponentIn Aᶜ (p i)) ∧
      ∀ C ∈ componentsOf Aᶜ, ∃ i, K i ⊆ C := by
  have hAO : A ⊆ O := SphereTopology.isComp_subset hA
  have hKA : ∀ i, K i ⊆ Aᶜ := fun i x hx =>
    compl_subset_compl.mpr hAO (hcover.symm ▸ mem_iUnion.mpr ⟨i, hx⟩)
  have hrep : ∀ C ∈ componentsOf Aᶜ, ∃ i, K i ⊆ C ∧
      C = connectedComponentIn Aᶜ (p i) := by
    intro C hC
    obtain ⟨y, hyC, hyO⟩ := component_compl_meets hO hA hC
    obtain ⟨i, hi⟩ := mem_iUnion.mp (hcover ▸ hyO)
    obtain ⟨c, _, rfl⟩ := hC
    have hsub : K i ⊆ connectedComponentIn Aᶜ c :=
      (connectedComponentIn_eq hyC).symm ▸ (hK i).subset_connectedComponentIn hi (hKA i)
    exact ⟨i, hsub, connectedComponentIn_eq (hsub (hp i))⟩
  refine ⟨?_, fun C hC => let ⟨i, hi, _⟩ := hrep C hC; ⟨i, hi⟩⟩
  ext C
  constructor
  · intro hC
    obtain ⟨i, _, hi⟩ := hrep C hC
    exact ⟨i, hi.symm⟩
  · rintro ⟨i, rfl⟩
    exact ⟨p i, hKA i (hp i), rfl⟩

omit [LocallyConnectedSpace X] in
/-- Cutting a window by a closed set gives the same interior faces as cutting the
ambient space by that set together with the window's frontier. -/
theorem isComp_compl_frontier_union {V K : Set X} (hV : IsOpen V) (hK : IsClosed K)
    (hA : IsComp (V \ K) A) : IsComp (frontier V ∪ K)ᶜ A := by
  obtain ⟨a, ha, rfl⟩ := hA
  have haF : a ∈ (frontier V ∪ K)ᶜ := by
    rw [hV.frontier_eq]
    rintro (⟨_, haV⟩ | haK)
    · exact haV ha.1
    · exact ha.2 haK
  refine ⟨a, haF, subset_antisymm ?_ ?_⟩
  · refine isPreconnected_connectedComponentIn.subset_connectedComponentIn
      (mem_connectedComponentIn ha) ?_
    rw [hV.frontier_eq]
    rintro x hx (⟨_, hnV⟩ | hK')
    · exact hnV (connectedComponentIn_subset _ _ hx).1
    · exact (connectedComponentIn_subset _ _ hx).2 hK'
  · let C := connectedComponentIn (frontier V ∪ K)ᶜ a
    have hsub : C ⊆ V \ K ∪ ((closure V)ᶜ \ K) := by
      intro x hx
      have hxF := connectedComponentIn_subset _ _ hx
      have hxK : x ∉ K := fun h => hxF (Or.inr h)
      by_cases hxV : x ∈ V
      · exact Or.inl ⟨hxV, hxK⟩
      · exact Or.inr ⟨fun hxC => hxF (Or.inl (hV.frontier_eq.symm ▸ ⟨hxC, hxV⟩)), hxK⟩
    have hdis : Disjoint (V \ K) ((closure V)ᶜ \ K) :=
      disjoint_left.mpr fun _ hx hy => hy.1 (subset_closure hx.1)
    have hCa : a ∈ C := mem_connectedComponentIn haF
    have hCV := isPreconnected_connectedComponentIn.subset_left_of_subset_union
      (hV.sdiff hK) (isClosed_closure.isOpen_compl.sdiff hK) hdis hsub ⟨a, hCa, ha⟩
    exact isPreconnected_connectedComponentIn.subset_connectedComponentIn hCa hCV

end Topology
end IGBlueprint.Lib.N30_1Component
