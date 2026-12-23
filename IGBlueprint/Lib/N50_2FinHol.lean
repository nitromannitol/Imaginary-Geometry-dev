import IGBlueprint.Lib.N50_2FinArc
import IGBlueprint.Lib.N57_2FinIs
import IGBlueprint.Lib.N64_5FinImg

/-!
# Node 50.2: a band in the closed half-plane has no holes

`pre_conn`: the complement of a band in the closed half-plane is connected. `is_of`: hence such a band is a pair of banks (`Is`).
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric

namespace IGBlueprint.Lib.N50_2Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N47_2Fin

local notation "I" => unitInterval

variable {Z : BankPair} {G : Set Chamber} {X : Curve} {C : Chamber}

/-- The arcs of the two banks between the ends of a disk are in the closed disk. -/
theorem disk_arcs (h : Pre Z G X) (hC : C ∈ G) (s : Side) : ∃ l ∈ I, ∃ e ∈ I, l < e ∧ (Z s).run l = C.leave ∧ (Z s).run e = C.enter ∧
    (Z s).run '' Icc l e ⊆ closure C.U ∧ (Z.across C s).openTrace = (Z s).run '' Ioo l e := by
  have hD := h.fit hC
  obtain ⟨l, hl, e, he, hle, e1, e2, e3⟩ := edge_times (h.walk s).1 hD
  refine ⟨l, hl, e, he, hle, e1, e2, ?_, e3⟩
  have h1 : (Z s).run '' Ioo l e ⊆ closure C.U := e3 ▸ (across_open hD).trans frontier_subset_closure
  have h2 : MapsTo (Z s).run (closure (Ioo l e)) (closure C.U) := by
    have := (show MapsTo (Z s).run (Ioo l e) (closure C.U) from fun t ht => h1 ⟨t, ht, rfl⟩).closure (N17_2Window.continuous_run (Z s))
    rwa [isClosed_closure.closure_eq] at this
  rw [closure_Ioo hle.ne] at h2
  exact h2.image_subset

/-- **No holes.** -/
theorem pre_conn (h : Pre Z G X) (hs : Z.closed ⊆ closure half) : IsConnected Z.closedᶜ := by
  have hsouth : north (-1) ∉ Z.closed := fun h1 => N57_2Fin.south_out (hs h1)
  have hrim : Z.rim ⊆ Z.closed := subset_union_right
  have hw := fun s => (h.walk s).1
  refine ⟨⟨_, hsouth⟩, isPreconnected_of_forall (north (-1)) fun x hx => ?_⟩
  have key : north (-1) ∈ connectedComponentIn Z.rimᶜ x := by
    have hft : ∀ s, ∀ t ∈ I, (Z s).firstTime {(Z s).run t} = t := fun s t ht => N15_1.firstTime_run (hw s) ht
    refine two_arcs (hw .left) (hw .right) ((h.walk .left).2.1.trans (h.walk .right).2.1.symm) ((h.walk .left).2.2.trans (h.walk .right).2.2.symm)
      (fun a ha a' ha' b hb b' hb' e e' hab => ?_) (fun h1 => hx (hrim h1)) (fun h1 => hsouth (hrim h1))
      fun p hp q hq p' hp' q' hq' hpq e e' hfree => ?_
    · have c1 : (Z .left).run a ∈ Z.contacts := ⟨⟨a, ha, rfl⟩, ⟨a', ha', e.symm⟩⟩
      have c2 : (Z .left).run b ∈ Z.contacts := ⟨⟨b, hb, rfl⟩, ⟨b', hb', e'.symm⟩⟩
      have h1 := (h.order _ c1 _ c2).1 ⟨c1.1, c2.1, by rw [hft _ a ha, hft _ b hb]; exact hab⟩
      have h2 := h1.2.2
      rwa [e, e', hft _ a' ha', hft _ b' hb'] at h2
    · obtain ⟨m, hm⟩ := exists_between hpq
      have hmI : m ∈ I := ⟨hp.1.trans hm.1.le, hm.2.le.trans hq.2⟩
      obtain ⟨C, ⟨hC, hmC⟩, -⟩ := h.edge .left _ ⟨⟨m, hmI, rfl⟩, fun hc => hfree m hm hc.2⟩
      have hD := h.fit hC
      have hcl : closure C.U ⊆ Z.closed := disk_closed hD
      obtain ⟨f, hf, -⟩ := hD.2.2.2
      obtain ⟨l, hl, r, hr, hlr, e1, e2, e3, e4⟩ := disk_arcs h hC .left
      obtain ⟨l', hl', r', hr', hlr', e1', e2', e3', -⟩ := disk_arcs h hC .right
      rw [e4] at hmC
      obtain ⟨m', hm', em⟩ := hmC
      have hmm : m' = m := hw .left ⟨hl.1.trans hm'.1.le, hm'.2.le.trans hr.2⟩ hmI em
      subst hmm
      have cl : (Z .left).run l ∈ (Z .right).trace := by rw [e1]; exact hD.2.1.2
      have cr : (Z .left).run r ∈ (Z .right).trace := by rw [e2]; exact hD.1.2
      have k1 : l ≤ p := not_lt.1 fun hn => hfree l ⟨hn, hm'.1.trans hm.2⟩ cl
      have k2 : q ≤ r := not_lt.1 fun hn => hfree r ⟨hm.1.trans hm'.2, hn⟩ cr
      -- the same on the right bank
      have ord : ∀ a ∈ I, ∀ a' ∈ I, ∀ b ∈ I, ∀ b' ∈ I, (Z .left).run a = (Z .right).run a' → (Z .left).run b = (Z .right).run b' → a ≤ b → a' ≤ b' := by
        intro a ha a' ha' b hb b' hb' e e' hab
        have c1 : (Z .left).run a ∈ Z.contacts := ⟨⟨a, ha, rfl⟩, ⟨a', ha', e.symm⟩⟩
        have c2 : (Z .left).run b ∈ Z.contacts := ⟨⟨b, hb, rfl⟩, ⟨b', hb', e'.symm⟩⟩
        have h1 := (h.order _ c1 _ c2).1 ⟨c1.1, c2.1, by rw [hft _ a ha, hft _ b hb]; exact hab⟩
        have h2 := h1.2.2
        rwa [e, e', hft _ a' ha', hft _ b' hb'] at h2
      have k1' : l' ≤ p' := ord l hl l' hl' p hp p' hp' (e1.trans e1'.symm) e k1
      have k2' : q' ≤ r' := ord q hq q' hq' r hr r' hr' e' (e2.trans e2'.symm) k2
      exact ⟨closure C.U, fun h1 => hx (hcl h1), fun h1 => hsouth (hcl h1), N64_5Fin.strip_compl hf fun h1 => hsouth (hcl h1),
        (image_mono (Icc_subset_Icc k1 k2)).trans e3, (image_mono (Icc_subset_Icc k1' k2')).trans e3'⟩
  -- the component does not meet the disks
  refine ⟨connectedComponentIn Z.rimᶜ x, fun w hw hwc => ?_, key, mem_connectedComponentIn fun h1 => hx (hrim h1), isPreconnected_connectedComponentIn⟩
  have hwr := connectedComponentIn_subset _ _ hw
  rcases hwc with h1 | h1
  · obtain ⟨C, hC, hwC⟩ := mem_iUnion₂.1 h1
    have hU : IsOpen C.U := by obtain ⟨f, hf, -⟩ := hC.2.2.2; exact hf.1.1.1.2.1.1
    have h2 : connectedComponentIn Z.rimᶜ x ⊆ C.U := by
      refine isPreconnected_connectedComponentIn.subset_of_closure_inter_subset hU ⟨w, hw, hwC⟩ fun v hv => ?_
      by_contra hn
      exact connectedComponentIn_subset _ _ hv.2 (front_rim hC (by rw [hU.frontier_eq]; exact ⟨hv.1, hn⟩))
    exact hsouth (.inl (mem_iUnion₂.2 ⟨C, hC, h2 key⟩))
  · exact hwr h1

/-- **A band in the half-plane is a pair of banks.** -/
theorem is_of (h : Pre Z G X) (hs : Z.closed ⊆ closure half) (hd : ∀ C ∈ G, C.U ⊆ half) : N57_2Fin.Is Z X :=
  ⟨ordered_of h (N57_2Fin.band_closed Z) (pre_conn h hs), hs, by rw [disks_eq h]; exact hd⟩

end IGBlueprint.Lib.N50_2Fin
