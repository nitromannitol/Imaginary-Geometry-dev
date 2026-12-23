import IGBlueprint.Lib.N57_2FinGlv
import IGBlueprint.Lib.N57_2FinSep

/-!
# Node 57.2: closed bands

A band is closed (`band_closed`). `trunc_ordered`: the band cut at a separating point has a connected complement.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section

open Set Filter Topology

namespace IGBlueprint.Lib.N57_2Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N47_2Fin

local notation "I" => unitInterval

variable {Z T : BankPair} {G : Set Chamber} {X X' : Curve} {a : ℝ} {w z : Sph} {C : Chamber}

theorem family_closed {T : Region} {A : Set Chamber} (hA : A ⊆ Z.disks) (hT : IsClosed T) (hf : ∀ C ∈ A, frontier C.U ⊆ T) :
    IsClosed ((⋃ C ∈ A, C.U) ∪ T) := by
  rw [← isOpen_compl_iff, isOpen_iff_forall_mem_open]
  intro x hx
  obtain ⟨O, h1, h2, h3⟩ := nbhd hA hT hf (fun h => hx (Or.inr h)) fun C hC h => hx (Or.inl (mem_iUnion₂.2 ⟨C, hC, h⟩))
  refine ⟨O, fun y hy hy' => ?_, h1, h2⟩
  rcases hy' with h4 | h4
  · obtain ⟨C, hC, h5⟩ := mem_iUnion₂.1 h4
    exact (h3 y hy).2 C hC h5
  · exact (h3 y hy).1 h4

theorem rim_closed (Z : BankPair) : IsClosed Z.rim := (N9_8.isClosed_trace _).union (N9_8.isClosed_trace _)

theorem band_closed (Z : BankPair) : IsClosed Z.closed := family_closed Subset.rfl (rim_closed Z) fun _ hC => front_rim hC

/-- A component of an open set contains the points which are adherent to it. -/
theorem comp_adh {A : Set Sph} {p q : Sph} (h : q ∈ closure (connectedComponentIn A p)) (hq : q ∈ A) (hp : p ∈ A) :
    q ∈ connectedComponentIn A p := by
  have h1 : IsPreconnected (insert q (connectedComponentIn A p)) :=
    isPreconnected_connectedComponentIn.subset_closure (subset_insert _ _) (insert_subset h subset_closure)
  exact h1.subset_connectedComponentIn (Or.inr (mem_connectedComponentIn hp)) (insert_subset hq (connectedComponentIn_subset _ _)) (Or.inl rfl)

/-- **The band cut at a separating point is a band.** -/
theorem trunc_ordered (h : Z.ordered X) (t : Trunc Z T X X' a) : T.ordered X' ∧ T.disks = late Z.disks X a ∧ T.closed ⊆ Z.closed := by
  have hP := pre_of_ordered h
  have hT := pre_trunc hP t
  have hd := disks_eq hT
  have hrim : T.rim ⊆ Z.rim := union_subset_union (trunc_sub hP t _) (trunc_sub hP t _)
  have hdZ : T.disks ⊆ Z.disks := fun C hC => (hd ▸ hC : C ∈ late Z.disks X a).1
  have hsub : T.closed ⊆ Z.closed := union_subset_union (biUnion_subset_biUnion_left hdZ) hrim
  refine ⟨ordered_of hT (band_closed T) ?_, hd, hsub⟩
  have hcon := h.2.2.2.2.2.2.2.2.2.2.2.1
  have hfr := h.2.2.2.2.2.2.2.2.2.2.2.2
  obtain ⟨q, hq⟩ := hcon.nonempty
  have hsub' : Z.closedᶜ ⊆ T.closedᶜ := compl_subset_compl.2 hsub
  refine ⟨⟨q, hsub' hq⟩, isPreconnected_of_forall q fun p hp => ?_⟩
  suffices hqp : q ∈ connectedComponentIn T.closedᶜ p from
    ⟨_, connectedComponentIn_subset _ _, hqp, mem_connectedComponentIn hp, isPreconnected_connectedComponentIn⟩
  set V := connectedComponentIn T.closedᶜ p with hV
  have hVo : IsOpen V := (band_closed T).isOpen_compl.connectedComponentIn
  have hpV : p ∈ V := mem_connectedComponentIn hp
  by_cases hm : (V ∩ Z.closedᶜ).Nonempty
  · obtain ⟨v, hv, hv'⟩ := hm
    have h1 := hcon.isPreconnected.subset_connectedComponentIn hv' hsub'
    rw [← connectedComponentIn_eq hv] at h1
    exact h1 hq
  exfalso
  have hVZ : V ⊆ Z.closed := fun v hv => by_contra fun h1 => hm ⟨v, hv, h1⟩
  have hVr : ∀ v ∈ V, v ∉ Z.rim := fun v hv h1 => by
    rw [← hfr] at h1
    exact h1.2 (interior_maximal hVZ hVo hv)
  obtain ⟨C, hC, hpC⟩ := mem_iUnion₂.1 ((hVZ hpV).resolve_right (hVr p hpV))
  have hCT : C ∉ T.disks := fun h1 => hp (Or.inl (mem_iUnion₂.2 ⟨C, h1, hpC⟩))
  have hCU : C.U ⊆ T.closedᶜ := by
    intro v hv hv'
    rcases hv' with h1 | h1
    · obtain ⟨B, hB, hvB⟩ := mem_iUnion₂.1 h1
      exact disjoint_left.1 (hP.apart C hC B (hdZ hB) fun e => hCT (e ▸ hB)) hv hvB
    · exact disjoint_left.1 (disk_rim h hC) hv (hrim h1)
  have hCV : C.U ⊆ V := (disk_conn hC).isPreconnected.subset_connectedComponentIn hpC hCU
  obtain ⟨l, hl, e, he, hle, e1, e2, e3⟩ := edge_times (h.1 .left).1 hC
  have hu : (l + e) / 2 ∈ Ioo l e := ⟨by linarith, by linarith⟩
  set w := (Z .left).run ((l + e) / 2) with hw
  have hwe : w ∈ (Z.across C .left).openTrace := e3 ▸ mem_image_of_mem _ hu
  have hwz : w ∈ (Z .left).trace := across_sub hC (open_sub _ hwe)
  have hwn := edge_free (fun s => (h.1 s).1) h.2.1 hC hwe
  have hwT : w ∉ T.closed := by
    rintro (h1 | h1)
    · obtain ⟨B, hB, hvB⟩ := mem_iUnion₂.1 h1
      exact disjoint_left.1 (disk_rim h (hdZ hB)) hvB (Or.inl hwz)
    · have hwl : w ∈ (T .left).trace := by
        rcases h1 with h1 | h1
        · exact h1
        · exact absurd ⟨hwz, trunc_sub hP t _ h1⟩ hwn
      obtain ⟨B, ⟨hB, h2⟩, -⟩ := hT.edge .left w ⟨hwl, fun hc => hwn ((contacts_iff hP t).1 hc).1⟩
      rw [trunc_across hP t hB] at h2
      exact hCT (hd ▸ (edge_unique (fun s => (h.1 s).1) h.2.1 hC hB.1 hwe h2 ▸ hB))
  exact hVr w (comp_adh (closure_mono hCV (frontier_subset_closure (across_open hC hwe))) hwT hp) (Or.inl hwz)

/-- **The filled path in the cover.** -/
theorem fill_cover {F T : Set Sph} (hF : IsClosed F) (hc : IsPreconnected Fᶜ) (hp : north (-1) ∉ F) (hT : T ⊆ F) (hfr : frontier F ⊆ T) :
    F = coverFill T := by
  have hpT : north (-1) ∈ Tᶜ := fun h => hp (hT h)
  apply compl_injective
  unfold coverFill
  rw [compl_compl]
  refine Subset.antisymm (hc.subset_connectedComponentIn hp (compl_subset_compl.2 hT)) ?_
  refine N14_1.subset_of_frontier isPreconnected_connectedComponentIn hF.isOpen_compl (fun x hx h => ?_)
    ⟨_, mem_connectedComponentIn hpT, hp⟩
  rw [frontier_compl] at h
  exact connectedComponentIn_subset _ _ hx (hfr h)

end IGBlueprint.Lib.N57_2Fin
