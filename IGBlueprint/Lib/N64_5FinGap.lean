import IGBlueprint.Lib.N64_5FinSem

/-!
# Node 64.5: the region between two bands

* `gap`: the region bounded by two arcs of walks, on the other side than a given point.
* `touch`: an open part of the union of a band and a closed set meets the disk at an edge.
* `rim_out`: a free boundary point of the band is not inside of the union.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology

namespace IGBlueprint.Lib.N64_5Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N47_2Fin (mem0 mem1 run_mem prec_iff contact_of contact_on disk_closed across_open)
open IGBlueprint.Lib.N57_2Fin (disk_open disk_conn rim_of of_rim band_closed)

local notation "I" => unitInterval

variable {Z : BankPair} {c d : Curve} {l e o g : ℝ} {q x : Sph} {σ s : Side} {B : Chamber} {M U V : Set Sph}

/-- **The region between two arcs.** -/
theorem gap (hc : c.Simple) (hd : d.Simple) (hl : l ∈ I) (he : e ∈ I) (ho : o ∈ I) (hg : g ∈ I) (hle : l < e) (hog : o < g) (e1 : c.run l = d.run o)
    (e2 : c.run e = d.run g) (hdis : ∀ t ∈ Ioo l e, ∀ u ∈ Ioo o g, c.run t ≠ d.run u) (hq : q ∉ c.run '' Icc l e) (hq' : q ∉ d.run '' Icc o g) :
    ∃ (U V : Region) (f : SphereMap), IsRegion U ∧ IsRegion V ∧ Disjoint U V ∧ q ∈ V ∧ U ∪ V = (c.run '' Icc l e ∪ d.run '' Icc o g)ᶜ ∧
      frontier U = c.run '' Icc l e ∪ d.run '' Icc o g ∧ StripChart f U (c.run l) (c.run e) ∧
      ((bank f .left = c.run '' Ioo l e ∧ bank f .right = d.run '' Ioo o g) ∨ (bank f .left = d.run '' Ioo o g ∧ bank f .right = c.run '' Ioo l e)) := by
  obtain ⟨φ, P⟩ := Trk.of_part hc hl he hle
  obtain ⟨φ', P'⟩ := Trk.of_part hd ho hg hog
  have ta : (c.part l e).trace = c.run '' Icc l e := by have := P.imageC; rwa [image_id] at this
  have tb : (d.part o g).trace = d.run '' Icc o g := by have := P'.imageC; rwa [image_id] at this
  have oa : (c.part l e).openTrace = c.run '' Ioo l e := by have := P.image; rwa [image_id] at this
  have ob : (d.part o g).openTrace = d.run '' Ioo o g := by have := P'.image; rwa [image_id] at this
  have hloop : Loop (c.part l e) (d.part o g) := by
    refine ⟨N4_5B.simple_part hc hl.1 hle he.2, N4_5B.simple_part hd ho.1 hog hg.2, ?_, ?_, ?_⟩
    · rw [N60_4Fin.part_start, N60_4Fin.part_start, e1]
    · rw [N60_4Fin.part_finish, N60_4Fin.part_finish, e2]
    · rw [oa, ob, disjoint_left]
      rintro _ ⟨t, ht, rfl⟩ ⟨u, hu, e⟩
      exact hdis t ht u hu e.symm
  obtain ⟨U, V, hU, hV, hdd, hqV, hun⟩ := two_sides (p := q) hloop (by rwa [ta]) (by rwa [tb])
  have hoff : Disjoint U ((c.part l e).trace ∪ (d.part o g).trace) := disjoint_left.2 fun x hx h1 => by
    have h2 : x ∈ U ∪ V := Or.inl hx
    rw [hun] at h2; exact h2 h1
  obtain ⟨hfr, f, hf, hb⟩ := strip_sides hloop hU (side_front hU.1 hV.1 hdd hun) hoff (fun h1 => disjoint_left.1 hdd h1 hqV) (by rwa [ta]) (by rwa [tb])
  rw [N60_4Fin.part_start, N60_4Fin.part_finish] at hf
  rw [ta, tb] at hun hfr
  rw [oa, ob] at hb
  exact ⟨U, V, f, hU, hV, hdd, hqV, hun, hfr, hf, hb⟩

/-- An open part of the union meets the disk at an edge. -/
theorem touch (h : Weak Z) (hM : IsClosed M) (hB : B ∈ Z.disks) (hx : x ∈ (Z.across B s).openTrace) (hxM : x ∉ M) (hU : IsOpen U)
    (hxU : x ∈ closure U) (hsub : U ⊆ Z.closed ∪ M) : (U ∩ B.U).Nonempty := by
  obtain ⟨O, hO, hxO, h1⟩ := h.near_edge hB hx
  obtain ⟨v, ⟨h2, h3⟩, h4⟩ := _root_.mem_closure_iff.1 hxU _ (hO.inter hM.isOpen_compl) ⟨hxO, hxM⟩
  exact _root_.mem_closure_iff.1 (h1 ⟨(hsub h4).resolve_right h3, h2⟩) U hU h4

theorem absorb (hB : B ∈ Z.disks) (hU : IsOpen U) (hV : IsOpen V) (hd : Disjoint U V) (hun : B.U ⊆ U ∪ V) (hm : (U ∩ B.U).Nonempty) : B.U ⊆ U := by
  refine (disk_conn hB).isPreconnected.subset_left_of_subset_union hU hV hd hun ?_
  rwa [inter_comm]

/-- A boundary point of the band off the closed set is not in an open part of the union. -/
theorem rim_out (h : Weak Z) (hu : Z.closed ≠ univ) (hM : IsClosed M) (hx : x ∈ Z.rim) (hxM : x ∉ M) (hU : IsOpen U) (hsub : U ⊆ Z.closed ∪ M) : x ∉ U := by
  intro h1
  have h2 : x ∈ closure Z.closedᶜ := by
    have := h.front hu
    rw [frontier_eq_closure_inter_closure] at this
    exact (this ▸ hx : x ∈ closure Z.closed ∩ closure Z.closedᶜ).2
  obtain ⟨v, ⟨h3, h4⟩, h5⟩ := _root_.mem_closure_iff.1 h2 _ (hU.inter hM.isOpen_compl) ⟨h1, hxM⟩
  exact (hsub h3).elim h5 h4

/-- The order of the contacts in the clocks of the two walks. -/
theorem Weak.clock (h : Weak Z) (σ : Side) {t t' u u' : ℝ} (ht : t ∈ I) (ht' : t' ∈ I) (hu : u ∈ I) (hu' : u' ∈ I) (e : (Z σ).run t = (Z σ.opp).run u)
    (e' : (Z σ).run t' = (Z σ.opp).run u') : t ≤ t' ↔ u ≤ u' := by
  have c1 : (Z σ).run t ∈ Z.contacts := (con_iff σ _).2 ⟨run_mem _ ht, e ▸ run_mem _ hu⟩
  have c2 : (Z σ).run t' ∈ Z.contacts := (con_iff σ _).2 ⟨run_mem _ ht', e' ▸ run_mem _ hu'⟩
  rw [← prec_iff (h.simple σ) ht ht', ← prec_iff (h.simple σ.opp) hu hu', ← e, ← e']
  exact ⟨fun h1 => h.side c1 c2 h1, fun h1 => h.side c1 c2 h1⟩

/-- The disks do not meet the walks (second form). -/
theorem Weak.off_rim (h : Weak Z) (hB : B ∈ Z.disks) (hx : x ∈ Z.rim) : x ∉ B.U := fun h1 => disjoint_left.1 (h.clean hB) h1 hx

end IGBlueprint.Lib.N64_5Fin
