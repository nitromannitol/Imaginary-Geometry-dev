import IGBlueprint.Lib.N47_2FinCovPre

/-!
# Node 47.2: closed bands and their images

* `rim_front`, `ordered_of`, `fill_of`: a closed band with connected complement has the closing clauses, and it is the filled path.
* `pre_map`: the band goes over under an embedding which is conformal inside the disks.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric

namespace IGBlueprint.Lib.N47_2Fin

open IGBlueprint IGBlueprint.Lib

local notation "I" => unitInterval

variable {f Φ : SphereMap} {U : Region} {x y z w : Sph} {X : Curve} {s : Side} {Z : BankPair} {G : Set Chamber} {C : Chamber}

theorem closed_eq (h : Pre Z G X) : Z.closed = (⋃ C ∈ G, C.U) ∪ Z.rim := by
  unfold BankPair.closed BankPair.occupied; rw [disks_eq h]

theorem disk_closed (hC : C ∈ Z.disks) : closure C.U ⊆ Z.closed := by
  obtain ⟨f, hf, -⟩ := hC.2.2.2
  intro w hw
  by_cases h : w ∈ C.U
  · exact Or.inl (mem_biUnion hC h)
  · exact Or.inr (front_rim hC (by rw [hf.1.1.1.2.1.1.frontier_eq]; exact ⟨hw, h⟩))

theorem trace_closed (h : Pre Z G X) : X.trace ⊆ Z.closed := fun w hw => by
  by_cases hc : w ∈ Z.contacts
  · exact Or.inr (Or.inl hc.1)
  · obtain ⟨C, ⟨hC, h1, -⟩, -⟩ := h.inside w ⟨hw, hc⟩
    exact disk_closed (h.fit hC) h1

theorem rim_trace (h : Pre Z G X) : Z.rim ⊆ X.trace := union_subset (h.back .left).1 (h.back .right).1

/-- The points off the contacts are dense on a walk. -/
theorem free_dense (h : Pre Z G X) (hw : w ∈ (Z s).trace) : w ∈ closure ((Z s).trace \ Z.contacts) := by
  obtain ⟨t, ht, rfl⟩ := hw
  rw [_root_.mem_closure_iff]
  intro O hO hmem
  obtain ⟨δ, hδ, hb⟩ := Metric.isOpen_iff.1 (hO.preimage (N17_2Window.continuous_run (Z s))) t hmem
  obtain ⟨l, hl, e, he, hle, hsub⟩ : ∃ l ∈ I, ∃ e ∈ I, l < e ∧ Ioo l e ⊆ ball t δ := by
    rcases lt_or_ge t 1 with h1 | h1
    · refine ⟨t, ht, min 1 (t + δ), ⟨le_min zero_le_one (by linarith [ht.1]), min_le_left _ _⟩, lt_min h1 (by linarith), fun u hu => ?_⟩
      rw [mem_ball, Real.dist_eq, abs_lt]
      exact ⟨by linarith [hu.1], by linarith [hu.2, min_le_right 1 (t + δ)]⟩
    · have h2 : t = 1 := le_antisymm ht.2 h1
      refine ⟨max 0 (t - δ), ⟨le_max_left _ _, max_le zero_le_one (by linarith [ht.2])⟩, t, ht, max_lt (by linarith) (by linarith), fun u hu => ?_⟩
      rw [mem_ball, Real.dist_eq, abs_lt]
      exact ⟨by linarith [hu.1, le_max_right 0 (t - δ)], by linarith [hu.2]⟩
  obtain ⟨u, hu, hn⟩ := free_point (h.walk s).1 h.thin hl he hle
  exact ⟨_, hb (hsub hu), run_mem _ ⟨hl.1.trans hu.1.le, hu.2.le.trans he.2⟩, hn⟩

/-- **The frontier of a closed band.** -/
theorem rim_front (h : Pre Z G X) (hc : IsClosed Z.closed) (hu : Z.closed ≠ univ) : frontier Z.closed = Z.rim := by
  have hs := fun s => (h.walk s).1
  refine Subset.antisymm (fun w hw => ?_) ?_
  · rw [hc.frontier_eq] at hw
    refine hw.1.resolve_left fun h1 => hw.2 ?_
    obtain ⟨C, hC, hwC⟩ := mem_iUnion₂.1 h1
    obtain ⟨f, hf, -⟩ := hC.2.2.2
    exact interior_maximal (subset_closure.trans (disk_closed hC)) hf.1.1.1.2.1.1 hwC
  suffices key : ∀ s, (Z s).trace \ Z.contacts ⊆ frontier Z.closed by
    refine union_subset ?_ ?_ <;> exact fun w hw => closure_minimal (key _) isClosed_frontier (free_dense h hw)
  rintro s w ⟨hw, hwc⟩
  have hwcl : w ∈ Z.closed := Or.inr (by cases s; exacts [Or.inl hw, Or.inr hw])
  rw [hc.frontier_eq]
  refine ⟨hwcl, fun hin => ?_⟩
  obtain ⟨C, ⟨hCG, hwe⟩, huniq⟩ := h.edge s w ⟨hw, hwc⟩
  have hC := h.fit hCG
  obtain ⟨l, hl, e, he, hle, e1, e2, e3⟩ := edge_times (hs s) hC
  -- a connected neighbourhood which meets the rim only on the edge
  set R : Set Sph := (Z s.opp).trace ∪ ((Z s).run '' Icc 0 l ∪ (Z s).run '' Icc e 1) with hR
  have hrun := N17_2Window.continuous_run (Z s)
  have hRc : IsClosed R := (N9_8.isClosed_trace _).union
    ((isCompact_Icc.image hrun).isClosed.union (isCompact_Icc.image hrun).isClosed)
  have hrim : Z.rim ⊆ R ∪ (Z.across C s).openTrace := by
    have h1 : Z.rim = (Z s.opp).trace ∪ (Z s).trace := by cases s; exacts [union_comm _ _, rfl]
    rw [h1, e3]
    rintro v (hv | ⟨t, ht, rfl⟩)
    · exact Or.inl (Or.inl hv)
    rcases le_or_gt t l with h2 | h2
    · exact Or.inl (Or.inr (Or.inl ⟨t, ⟨ht.1, h2⟩, rfl⟩))
    rcases le_or_gt e t with h3 | h3
    · exact Or.inl (Or.inr (Or.inr ⟨t, ⟨h3, ht.2⟩, rfl⟩))
    · exact Or.inr ⟨t, ⟨h2, h3⟩, rfl⟩
  have hwR : w ∉ R := by
    have hwe' := hwe
    rw [e3] at hwe'
    obtain ⟨t, ht, rfl⟩ := hwe'
    have ht' : t ∈ I := ⟨hl.1.trans ht.1.le, ht.2.le.trans he.2⟩
    rintro (h1 | ⟨r, hr, h1⟩ | ⟨r, hr, h1⟩)
    · exact hwc (contact_of h1 hw (by cases s <;> decide))
    · exact ht.1.not_ge ((hs s ⟨hr.1, hr.2.trans hl.2⟩ ht' h1) ▸ hr.2)
    · exact ht.2.not_ge ((hs s ⟨he.1.trans hr.1, hr.2⟩ ht' h1) ▸ hr.1)
  set A : Set Sph := interior Z.closed \ R with hA
  have hAo : IsOpen A := isOpen_interior.sdiff hRc
  set O := connectedComponentIn A w with hO
  have hwO : w ∈ O := mem_connectedComponentIn ⟨hin, hwR⟩
  have hOo : IsOpen O := isOpen_comp hAo w
  have hOA : O ⊆ A := connectedComponentIn_subset _ _
  have hOrim : ∀ v ∈ O, v ∈ Z.rim → v ∈ (Z.across C s).openTrace := fun v hv h1 => (hrim h1).resolve_left (hOA hv).2
  obtain ⟨f, hf, hfb⟩ := hC.2.2.2
  have hCu : closure C.U ≠ univ := fun e => hu (eq_univ_of_univ_subset (e ▸ disk_closed hC))
  have hout : w ∈ closure (closure C.U)ᶜ := by
    rw [← hfb s] at hwe
    obtain ⟨_, ⟨t, -, rfl⟩, rfl⟩ := hwe
    exact outside_near hf hCu t
  obtain ⟨v, hvO, hvC⟩ := _root_.mem_closure_iff.1 hout O hOo hwO
  have hedge : (Z.across C s).openTrace ⊆ closure C.U := (across_open hC).trans frontier_subset_closure
  rcases interior_subset (hOA hvO).1 with h1 | h1
  · obtain ⟨B, hB, hvB⟩ := mem_iUnion₂.1 h1
    have hBG : B ∈ G := disks_eq h ▸ hB
    have hne : B ≠ C := fun e => hvC (e ▸ subset_closure hvB)
    obtain ⟨g, hg, -⟩ := hB.2.2.2
    have hBo := hg.1.1.1.2.1.1
    have hwB : w ∉ B.U := fun h1 => disjoint_left.1 ((h.apart B hBG C hCG hne).closure_right hBo) h1 (hedge hwe)
    have hfr : ∃ p ∈ O, p ∈ frontier B.U := by
      by_contra hn
      push Not at hn
      exact hwB (N14_1.subset_of_frontier isPreconnected_connectedComponentIn hBo hn ⟨v, hvO, hvB⟩ hwO)
    obtain ⟨p, hpO, hpB⟩ := hfr
    have hp1 := hOrim p hpO (front_rim hB hpB)
    have hpc := edge_free hs h.order hC hp1
    rcases front_cases hB hpB with rfl | rfl | ⟨s', h2⟩
    · exact hpc hB.2.1
    · exact hpc hB.1
    · have h3 := across_sub hB (open_sub _ h2)
      have h4 := across_sub hC (open_sub _ hp1)
      have : s' = s := by_contra fun h5 => hpc (contact_of h3 h4 h5)
      subst this
      exact hne ((h.edge s' p ⟨h3, hpc⟩).unique ⟨hBG, h2⟩ ⟨hCG, hp1⟩)
  · exact hvC (hedge (hOrim v hvO h1))

/-- **The closing clauses.** -/
theorem ordered_of (h : Pre Z G X) (hc : IsClosed Z.closed) (hn : IsConnected Z.closedᶜ) : Z.ordered X := by
  have hu : Z.closed ≠ univ := fun e => by
    obtain ⟨v, hv⟩ := hn.nonempty
    exact hv (e ▸ mem_univ v)
  have e := disks_eq h
  refine ⟨h.walk, h.order, h.thin, ?_, ?_, ?_, h.back, ?_, h.once, ?_, hc, hn, rim_front h hc hu⟩ <;> rw [e]
  exacts [h.edge, h.apart, h.tiled, h.prior, h.inside]

/-- **The closed band is the filled path.** -/
theorem fill_of (h : Pre Z G X) (hc : IsClosed Z.closed) (hn : IsConnected Z.closedᶜ) (hp : pole ∉ Z.closed) :
    planarFill X.trace = Z.closed :=
  fill_eq hc hn.isPreconnected hp (trace_closed h) (by
    rw [rim_front h hc fun e => hp (e ▸ mem_univ _)]; exact rim_trace h)

end IGBlueprint.Lib.N47_2Fin
