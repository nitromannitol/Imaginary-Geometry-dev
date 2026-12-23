import IGBlueprint.Lib.N64_5FinImg

/-!
# Node 68.1: a region with a chart is the interior of its closure

`strip_int`: the boundary of the region is a Jordan curve, so every point of it is a boundary point of the outer side as well.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped Real Classical

namespace IGBlueprint.Lib.N68_1Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N64_5Fin (ray_curve strip_compl strip_sides Loop pole_not_half Trk Trk.of_map two_sides)
open IGBlueprint.Lib.N47_2Fin (mem0 mem1 run_mem prec_iff edge_times edge_free across_sub open_sub contact_of contact_on disk_closed across_open strip_after outside_near real_cl)
open IGBlueprint.Lib.N57_2Fin (disk_open disk_conn rim_of of_rim band_closed)
open IGBlueprint.Lib.N38_1Fin (frontier_strip)

local notation "I" => unitInterval


variable {f F : SphereMap} {U : Region} {x y p : Sph}

/-- The boundary of a region with a chart is a loop. -/
theorem strip_loop (hf : StripChart f U x y) : ∃ a b : Curve, Loop a b ∧ a.trace ∪ b.trace = frontier U := by
  obtain ⟨a, sa, a0, a1, ao⟩ := ray_curve .left
  obtain ⟨b, sb, b0, b1, bo⟩ := ray_curve .right
  have hsplit : ∀ c : Curve, c.trace = insert c.start (insert c.finish c.openTrace) := fun c => by
    apply Subset.antisymm
    · rintro _ ⟨t, ht, rfl⟩
      rcases ht.1.eq_or_lt with h1 | h1
      · exact Or.inl (h1 ▸ rfl)
      rcases ht.2.eq_or_lt with h2 | h2
      · exact Or.inr (Or.inl (h2 ▸ rfl))
      · exact Or.inr (Or.inr ⟨t, ⟨h1, h2⟩, rfl⟩)
    · rintro z (rfl | rfl | h1)
      · exact run_mem _ mem0
      · exact run_mem _ mem1
      · exact open_sub _ h1
  have hfro : a.trace ∪ b.trace = frontier half := by
    rw [hsplit a, hsplit b, a0, a1, b0, b1, ao, bo]
    ext z
    constructor
    · have hf0 : pt 0 ∈ frontier half := N7_3Fin.realPt_zero ▸ N47_2Fin.realPt_front 0
      have hfp : pole ∈ frontier half := by rw [N1_1.isOpen_half.frontier_eq]; exact ⟨N17_2Chart.pole_mem, pole_not_half⟩
      have hfr : ∀ s : Side, s.physicalRay ⊆ frontier half := by
        rintro s _ ⟨r, -, rfl⟩; exact N47_2Fin.realPt_front r
      rintro ((h1 | h1 | h1) | (h1 | h1 | h1))
      · rw [h1]; exact hf0
      · rw [h1]; exact hfp
      · exact hfr _ h1
      · rw [h1]; exact hf0
      · rw [h1]; exact hfp
      · exact hfr _ h1
    · intro h1
      rcases N17_2Far.frontier_half_cases h1 with h2 | ⟨r, rfl⟩
      · exact Or.inl (Or.inr (Or.inl h2))
      · rcases lt_trichotomy r 0 with h3 | h3 | h3
        · exact Or.inl (Or.inr (Or.inr (N9_8.mem_physicalRay.2 (by simp [Side.sign]; exact h3))))
        · subst h3; exact Or.inl (Or.inl N7_3Fin.realPt_zero)
        · exact Or.inr (Or.inr (Or.inr (N9_8.mem_physicalRay.2 (by simp [Side.sign]; exact h3))))
  have hcl : frontier half ⊆ closure half := frontier_subset_closure
  have ha : a.trace ⊆ closure half := fun z hz => hcl (hfro ▸ Or.inl hz)
  have hb : b.trace ⊆ closure half := fun z hz => hcl (hfro ▸ Or.inr hz)
  obtain ⟨χa, Ta⟩ := Trk.of_map sa (hf.1.1.2.mono ha) (hf.2.mono ha)
  obtain ⟨χb, Tb⟩ := Trk.of_map sb (hf.1.1.2.mono hb) (hf.2.mono hb)
  have tra : (a.map f).trace = f '' a.trace := Ta.imageC
  have trb : (b.map f).trace = f '' b.trace := Tb.imageC
  have ora : (a.map f).openTrace = f '' a.openTrace := Ta.image
  have orb : (b.map f).openTrace = f '' b.openTrace := Tb.image
  have simp' : ∀ {c d : Curve} {χ : ℝ → ℝ}, c.Simple → c.trace ⊆ closure half → Trk f c 0 1 d 0 1 χ → d.Simple := fun {c d χ} hc hsub T t ht t' ht' e => by
    obtain ⟨r, hr, rfl⟩ := T.surj ht
    obtain ⟨r', hr', rfl⟩ := T.surj ht'
    rw [T.run _ hr, T.run _ hr'] at e
    rw [hc hr hr' (hf.2 (hsub (run_mem _ hr)) (hsub (run_mem _ hr')) e)]
  have hloop : Loop (a.map f) (b.map f) := by
    refine ⟨simp' sa ha Ta, simp' sb hb Tb, ?_, ?_, ?_⟩
    · exact (Ta.runL.trans (congrArg f (a0.trans b0.symm))).trans Tb.runL.symm
    · exact (Ta.runR.trans (congrArg f (a1.trans b1.symm))).trans Tb.runR.symm
    · rw [ora, orb, disjoint_left]
      rintro _ ⟨u, hu, rfl⟩ ⟨v, hv, e⟩
      have := hf.2 (hb (open_sub _ hv)) (ha (open_sub _ hu)) e
      subst this
      rw [ao] at hu; rw [bo] at hv
      exact N9_3Fin.disj_rays _ hu hv
  have hJ : (a.map f).trace ∪ (b.map f).trace = frontier U := by rw [tra, trb, ← image_union, hfro, (frontier_strip hf).1]
  exact ⟨_, _, hloop, hJ⟩

/-- **A region with a chart is the interior of its closure.** -/
theorem strip_int (hf : StripChart f U x y) (hp : p ∉ closure U) : interior (closure U) ⊆ U := by
  obtain ⟨a, b, hl, hJ⟩ := strip_loop hf
  have hUo : IsOpen (U : Set Sph) := hf.1.1.1.2.1.1
  obtain ⟨v, hv⟩ : (U : Set Sph).Nonempty := hf.1.1.1.2.1.2.nonempty
  have hvJ : v ∉ frontier U := fun h => by rw [hUo.frontier_eq] at h; exact h.2 hv
  have hQ : IsRegion (closure U)ᶜ := ⟨isClosed_closure.isOpen_compl, ⟨p, hp⟩, strip_compl hf hp⟩
  have h1 := (strip_sides (p := v) hl hQ (by rw [hJ, frontier_compl]; exact frontier_closure_subset)
    (by rw [hJ, disjoint_left]; exact fun z hz h => hz (frontier_subset_closure h)) (fun h => h (subset_closure hv)) (fun h => hvJ (hJ ▸ Or.inl h))
    (fun h => hvJ (hJ ▸ Or.inr h))).1
  intro z hz
  by_contra hn
  have h2 : z ∈ frontier (closure U)ᶜ := by rw [h1, hJ, hUo.frontier_eq]; exact ⟨interior_subset hz, hn⟩
  rw [frontier_compl] at h2
  exact h2.2 hz

end IGBlueprint.Lib.N68_1Fin
