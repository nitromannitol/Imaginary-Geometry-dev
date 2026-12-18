import IGBlueprint.Lib.N30_1CommonBanks
import IGBlueprint.Lib.N30_1IsolatedExceptions

/-! The finite-exception conclusion admits common recorded intervals.
Away from the finite exceptional pairwise contacts, every other arc
either agrees locally with the chosen bank or has positive clearance. -/

set_option autoImplicit false
noncomputable section

open Set Topology
open InteractingSLE.Foundations.ThetaCurve

namespace IGBlueprint.Lib.N30_1CoincidentExceptions

/-- Pairwise local coincidence off finite physical sets suffices for
a finite-exception chart for each face of a finite arc union. -/
theorem finiteExceptions_of_pairwise_coincidence {n : ℕ} {c : Fin n → Curve}
    {V : Window} (hV : smoothBoundary V) (w : Fin n → ℝ → ℂ)
    (hwc : ∀ i, ContinuousOn (w i) (Icc 0 1)) (hwi : ∀ i, InjOn (w i) (Icc 0 1))
    (hwV : ∀ i, arc (w i) ⊆ closure (points V))
    (hpair : ∀ i j : Fin n, ∃ E : Set ℂ, E.Finite ∧
      ∀ p ∈ arc (w i) ∩ arc (w j), p ∉ E →
        ∃ N : Set ℂ, IsOpen N ∧ p ∈ N ∧ ∀ z ∈ N, z ∈ arc (w i) ↔ z ∈ arc (w j))
    (hrecord : ∀ i s t, 0 ≤ s → s < t → t ≤ 1 →
      ((c i).part s t).Simple ∧
      pt ⁻¹' ((c i).part s t).openTrace = arcInt (N30_1Disk.sub (w i) s t))
    {A O : Set ℂ} {F : SphereMap} (hA : IsComp (points V \ ⋃ i, arc (w i)) A)
    (hAc : IsCompact (closure A)) (hO : circularDomain O) (hF : Extended F (pt '' O) (pt '' A)) :
    finiteExceptions c V A := by
  choose E hE hloc using hpair
  let K := ⋃ i, arc (w i)
  let B := (⋃ i, {w i 0,w i 1}) ∪ ⋃ i, ⋃ j, E i j
  have hB : B.Finite := (Set.finite_iUnion fun i => finite_insert.mpr (finite_singleton _)).union
    (Set.finite_iUnion fun i => Set.finite_iUnion fun j => hE i j)
  have hK : IsClosed K := isClosed_iUnion_of_finite fun i =>
    (isCompact_Icc.image_of_continuousOn (hwc i)).isClosed
  have hA' := N30_1Component.isComp_compl_frontier_union V.isOpen hK hA
  have hfr : frontier A ⊆ frontier (points V) ∪ K := by
    change frontier A ⊆ frontier (V : Set ℂ) ∪ K
    simpa only [compl_compl] using SphereTopology.frontier_subset_compl_of_isComp
      (isClosed_frontier.union hK).isOpen_compl hA'
  refine N30_1IsolatedExceptions.finiteExceptions_of_local_banks hV w hwc hwi hrecord
    hA hAc hO hF hB ?_
  intro p hp hpV hpB
  obtain ⟨i,hip⟩ := mem_iUnion.1 ((hfr hp).resolve_left hpV)
  have hnot0 : p ≠ w i 0 := fun he => hpB (Or.inl (mem_iUnion.2 ⟨i,Or.inl he⟩))
  have hnot1 : p ≠ w i 1 := fun he => hpB (Or.inl (mem_iUnion.2 ⟨i,Or.inr he⟩))
  have hi : IsArcFrom (w i) (w i 0) (w i 1) := ⟨hwc i,hwi i,rfl,rfl⟩
  have hpInt := (hi.mem_arc hip).resolve_right (fun h => h.elim hnot0 hnot1)
  have hpV' : p ∈ points V := by
    by_contra hn
    exact hpV (V.isOpen.frontier_eq.symm ▸ ⟨hwV i hip,hn⟩)
  have hNj (j : Fin n) : ∃ N : Set ℂ, IsOpen N ∧ p ∈ N ∧
      ∀ z ∈ N, z ∈ arc (w j) → z ∈ arc (w i) := by
    by_cases hpj : p ∈ arc (w j)
    · have hpE : p ∉ E i j := fun h => hpB (Or.inr (mem_iUnion.2 ⟨i,mem_iUnion.2 ⟨j,h⟩⟩))
      obtain ⟨N,hNo,hpN,hNe⟩ := hloc i j p ⟨hip,hpj⟩ hpE
      exact ⟨N,hNo,hpN,fun z hz => (hNe z hz).2⟩
    · exact ⟨(arc (w j))ᶜ,((isCompact_Icc.image_of_continuousOn (hwc j)).isClosed).isOpen_compl,
        hpj,fun z hz hz' => (hz hz').elim⟩
  choose N hNo hpN hN using hNj
  let U := points V ∩ ⋂ j, N j
  refine ⟨i,hpInt,U,V.isOpen.inter (isOpen_iInter_of_finite hNo),
    ⟨hpV',mem_iInter.2 hpN⟩,inter_subset_left,?_⟩
  intro z hz
  constructor
  · rintro hzK
    obtain ⟨j,hj⟩ := mem_iUnion.1 hzK
    exact hN j z (mem_iInter.1 hz.2 j) hj
  · exact fun hz' => mem_iUnion.2 ⟨i,hz'⟩

end IGBlueprint.Lib.N30_1CoincidentExceptions
