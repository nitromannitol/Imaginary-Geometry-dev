import IGBlueprint.Lib.N49_4FinVis

/-!
# Node 49.4: the births of the disks

`Chd c`: what is used of the chord: it ends at the pole, stays in the closure of the component at the pole, and visits each boundary point.
`Chd.free`: an unvisited boundary point is at the component of the pole. `Chd.born`: the cell of a cut is born at the time of the cut.
`Chd.born_time`, `Chd.born_cell`: a cell has one birth time, and two cells are not born at one time (49.3).
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology

namespace IGBlueprint.Lib.N49_4Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N1_1 (Lc Lc_part part_part)
open IGBlueprint.Lib.N36_2Fin (Past isClosed_past past_mono Sv Cell exists_cell isOpen_half sv_anti)
open IGBlueprint.Lib.N51_1Fin.Tre (Cut trace_past atPoint_sub atPoint_open atPoint_anti)

local notation "I" => unitInterval

/-- What is used of the chord. -/
structure Chd (c : Curve) : Prop where
  runs : N51_1Fin.Tre.Runs c pole
  start : c.start = pt 0
  sub : c.trace ⊆ closure half
  bd : frontier half ⊆ c.trace

variable {c : Curve} {s t : ℝ}

theorem pole_cl : pole ∈ closure half := frontier_subset_closure N17_2Far.pole_mem_frontier

theorem surv_eq (c : Curve) (hs : s ∈ I) : c.survivor half pole s = Sv (Past c s) pole := by
  show activeRegion half pole (c.part 0 s).trace = _
  rw [trace_past c hs]

theorem ico (h : s ∈ Ico (0:ℝ) 1) : s ∈ I := ⟨h.1, h.2.le⟩

/-- Two components which meet are equal. -/
theorem comp_eq {O U V : Set Sph} (hU : IsComp O U) (hV : IsComp O V) {x : Sph} (h1 : x ∈ U) (h2 : x ∈ V) : U = V := by
  obtain ⟨y, -, rfl⟩ := hU
  obtain ⟨z, -, rfl⟩ := hV
  exact (connectedComponentIn_eq h1).trans (connectedComponentIn_eq h2).symm

namespace Chd

theorem pole_off (h : Chd c) (hs : s < 1) : pole ∉ Past c s := by
  rintro ⟨r, hr, e⟩
  exact absurd (h.runs.1.2 r ⟨hr.1, hr.2.trans hs.le⟩ e) (hr.2.trans_lt hs).ne

theorem cell (h : Chd c) (hs : s < 1) : Cell (Past c s) pole (Sv (Past c s) pole) := exists_cell (isClosed_past c s) pole_cl (h.pole_off hs)

theorem comp (h : Chd c) (hs : s < 1) : IsComp (half \ Past c s) (Sv (Past c s) pole) := by
  obtain ⟨x, hx, e⟩ := (h.cell hs).comp
  exact ⟨x, (h.cell hs).sub hx, e⟩

/-- **After each time the chord stays in the closure of the component at the pole.** -/
theorem later (h : Chd c) (hs : s ∈ Ico (0:ℝ) 1) (ht : t ∈ Icc s 1) : c.run t ∈ closure (Sv (Past c s) pole) := by
  obtain ⟨W, w1, w2, w3, w4⟩ := h.runs.2 s hs
  refine closure_mono ?_ (w4 t ht)
  have hc := h.cell hs.2
  obtain ⟨N, n1, n2, n3⟩ := hc.near
  obtain ⟨p, hp, hpW⟩ := mem_closure_iff.1 w3 N n1 n2
  rw [hc.comp_eq (n3 ⟨hp, (w1 hpW).1⟩)]
  exact w2.subset_connectedComponentIn hpW w1

/-- **An unvisited point of the chord is at the component of the pole.** -/
theorem free (h : Chd c) (hs : s ∈ Ico (0:ℝ) 1) {v : Sph} (hv : v ∈ closure half) (hP : v ∉ Past c s) (hT : v ∈ c.trace) :
    Sv (Past c s) v = Sv (Past c s) pole := by
  obtain ⟨t, ht, rfl⟩ := hT
  have h1 : s ≤ t := by
    by_contra hn
    exact hP ⟨t, ⟨ht.1, (not_le.1 hn).le⟩, rfl⟩
  exact (h.cell hs.2).eq_of (isClosed_past c s) hv hP (h.later hs ⟨h1, ht.2⟩)

variable {q : ℂ} (h : Chd c) (ht : t ∈ Ico (0:ℝ) 1) (hc : Cut c (c.part 0 t) q)
include h ht hc

theorem pole_cut : pole ∉ closure ((c.part 0 t).atPoint q) := fun hp => by
  refine hc.no ⟨pole, ⟨N17_2Far.pole_mem_frontier, ?_⟩, hp⟩
  rw [trace_past c (ico ht)]; exact h.pole_off ht.2

omit h ht in
theorem front : frontier ((c.part 0 t).atPoint q) ⊆ (c.part 0 t).trace := by
  intro x hx
  by_contra hn
  have hxc : x ∈ closure ((c.part 0 t).atPoint q) := frontier_subset_closure hx
  rw [atPoint_open.frontier_eq] at hx
  have hxh : x ∈ closure half := closure_mono (atPoint_sub.trans sdiff_subset) hxc
  by_cases h1 : x ∈ half
  · obtain ⟨y, hy, hy'⟩ := mem_closure_iff.1 hxc _ (N49_3Fin.isOpen_off (c.part 0 t)).connectedComponentIn (mem_connectedComponentIn ⟨h1, hn⟩)
    refine hx.2 ?_
    rw [show (c.part 0 t).atPoint q = _ from (connectedComponentIn_eq hy').trans (connectedComponentIn_eq hy).symm]
    exact mem_connectedComponentIn ⟨h1, hn⟩
  · exact hc.no ⟨x, ⟨by rw [isOpen_half.frontier_eq]; exact ⟨hxh, h1⟩, hn⟩, hxc⟩

theorem ne_pole {x : Sph} (hx : x ∈ (c.part 0 t).atPoint q) : x ∉ Sv (Past c t) pole := fun hx' => by
  refine h.pole_cut ht hc ?_
  have e : (c.part 0 t).atPoint q = Sv (Past c t) pole := by
    refine comp_eq (O := half \ (c.part 0 t).trace) ⟨pt q, ⟨⟨q, hc.hq, rfl⟩, hc.off⟩, rfl⟩ ?_ hx hx'
    rw [trace_past c (ico ht)]; exact h.comp ht.2
  rw [e]; exact (h.cell ht.2).mem_closure

/-- **The chord does not enter the cell.** -/
theorem miss : Disjoint ((c.part 0 t).atPoint q) c.trace := by
  rw [disjoint_left]
  rintro _ hx ⟨r, hr, rfl⟩
  rcases le_total r t with h1 | h1
  · exact (atPoint_sub hx).2 (by rw [trace_past c (ico ht)]; exact ⟨r, ⟨hr.1, h1⟩, rfl⟩)
  · obtain ⟨y, hy, hy'⟩ := mem_closure_iff.1 (h.later ht ⟨h1, hr.2⟩) _ atPoint_open hx
    exact h.ne_pole ht hc hy hy'

theorem face : (c.part 0 t).atPoint q ∈ c.faces := by
  have h1 : pt q ∈ half \ c.trace := ⟨⟨q, hc.hq, rfl⟩, disjoint_left.1 (h.miss ht hc) hc.mem⟩
  refine ⟨pt q, h1, Subset.antisymm ?_ ?_⟩
  · exact isPreconnected_connectedComponentIn.subset_connectedComponentIn hc.mem fun x hx =>
      ⟨(atPoint_sub hx).1, disjoint_left.1 (h.miss ht hc) hx⟩
  · exact connectedComponentIn_mono _ fun x hx => ⟨hx.1, fun h' => hx.2 (N49_3Fin.trace_prefix ⟨t, ico ht, rfl⟩ h')⟩

/-- **Before the cut the cell lies in the component at the pole.** -/
theorem before (hs : s ∈ Ico (0:ℝ) t) : (c.part 0 t).atPoint q ⊆ c.survivor half pole s := by
  have hs1 : s ∈ Ico (0:ℝ) 1 := ⟨hs.1, hs.2.trans ht.2⟩
  have h0 : 0 < t := hs.1.trans_lt hs.2
  have hB : (c.part 0 s).StrictPrefix (c.part 0 t) := by
    have h1 : s / t ∈ Ico (0:ℝ) 1 := ⟨div_nonneg hs.1 h0.le, (div_lt_one h0).2 hs.2⟩
    have h2 := N51_1Fin.Tre.strict_part hc.len h1
    rwa [part_part c (ico ht) (ico h1), mul_div_cancel₀ _ h0.ne'] at h2
  obtain ⟨x, ⟨hx, hxB⟩, hxU⟩ := hc.yes _ hB
  have hxc : x ∈ closure half := frontier_subset_closure hx
  have eP := trace_past c (ico hs1)
  rw [eP] at hxB
  have hsub : (c.part 0 t).atPoint q ⊆ (c.part 0 s).atPoint q := atPoint_anti (N49_3Fin.trace_prefix hB.1) q
  refine hsub.trans ?_
  rw [surv_eq c (ico hs1), ← h.free hs1 hxc hxB (h.bd hx)]
  have hC := exists_cell (isClosed_past c s) hxc hxB
  obtain ⟨N, n1, n2, n3⟩ := hC.near
  obtain ⟨p, hp, hp'⟩ := mem_closure_iff.1 hxU N n1 n2
  refine (comp_eq (O := half \ Past c s) ⟨pt q, ?_, by rw [← eP]; rfl⟩ ?_ hp' (n3 ⟨hp, (atPoint_sub hp').1⟩)).subset
  · rw [← eP]; exact atPoint_sub (hsub hc.mem)
  · obtain ⟨y, hy, e⟩ := hC.comp
    exact ⟨y, hC.sub hy, e⟩

/-- **The cell is born at the time of the cut.** -/
theorem born : c.born ((c.part 0 t).atPoint q) t := by
  refine ⟨⟨lt_of_le_of_ne ht.1 fun e => ?_, ht.2⟩, h.face ht hc, ⟨pt q, ⟨⟨q, hc.hq, rfl⟩, hc.off⟩, rfl⟩, h.pole_cut ht hc, front hc,
    fun s hs => h.before ht hc hs⟩
  have h1 := hc.len
  rw [Lc_part c (ico ht), ← e, zero_mul] at h1
  exact lt_irrefl _ h1

omit ht hc

/-- **One birth time.** -/
theorem born_time {V : Set Sph} {t' : ℝ} (h1 : c.born V t) (h2 : c.born V t') : t = t' := by
  have key : ∀ {t t' : ℝ}, c.born V t → c.born V t' → ¬ t < t' := by
    intro t t' h1 h2 hlt
    have htI : t ∈ Ico (0:ℝ) 1 := ⟨h1.1.1.le, h1.1.2⟩
    have h3 := h2.2.2.2.2.2 t ⟨htI.1, hlt⟩
    rw [surv_eq c (ico htI)] at h3
    have h4 := h1.2.2.1
    obtain ⟨x, hx⟩ := N49_3Fin.face_ne h4
    refine h1.2.2.2.1 ?_
    have e : V = Sv (Past c t) pole := by
      refine comp_eq (O := half \ (c.part 0 t).trace) h4 ?_ hx (h3 hx)
      rw [trace_past c (ico htI)]; exact h.comp htI.2
    rw [e]; exact (h.cell htI.2).mem_closure
  exact le_antisymm (not_lt.1 (key h2 h1)) (not_lt.1 (key h1 h2))

/-- **Two cells are not born at one time.** -/
theorem born_cell {U V : Set Sph} (h1 : c.born U t) (h2 : c.born V t) : U = V := by
  by_contra hne
  have htI : t ∈ Ico (0:ℝ) 1 := ⟨h1.1.1.le, h1.1.2⟩
  have hS : c.splitLaw := N49_3Fin.splitLaw_of N49_3Fin.cutStep N49_3Fin.loseStep
    (by rw [h.start]; simpa using N17_2Far.pt_real_mem 0) h.sub
  have hB : ∀ B : Curve, B.StrictPrefix (c.part 0 t) → ∃ s ∈ Ico (0:ℝ) t, B = c.part 0 s := by
    rintro _ ⟨⟨r, hr, rfl⟩, hne⟩
    refine ⟨t * r, ⟨mul_nonneg htI.1 hr.1, ?_⟩, part_part c (ico htI) hr⟩
    refine mul_lt_of_lt_one_right h1.1.1 (lt_of_le_of_ne hr.2 fun e => hne ?_)
    rw [e, N1_1.part_zero_one]
  have hf : ∀ s ∈ Ico (0:ℝ) t, c.survivor half pole s ∈ (c.part 0 s).faces := fun s hs => by
    have hs1 : s ∈ Ico (0:ℝ) 1 := ⟨hs.1, hs.2.trans htI.2⟩
    rw [surv_eq c (ico hs1)]
    show IsComp (half \ (c.part 0 s).trace) _
    rw [trace_past c (ico hs1)]; exact h.comp hs1.2
  have hpr : ∀ {X Y : Set Sph}, (∀ s ∈ Ico (0:ℝ) t, X ⊆ c.survivor half pole s) → (∀ s ∈ Ico (0:ℝ) t, Y ⊆ c.survivor half pole s) →
      (c.part 0 t).predecessor X Y := fun hX hY B hB' => by
    obtain ⟨s, hs, rfl⟩ := hB B hB'
    exact ⟨_, hf s hs, union_subset (hX s hs) (hY s hs)⟩
  have hW : Sv (Past c t) pole ∈ (c.part 0 t).faces := by
    show IsComp (half \ (c.part 0 t).trace) _
    rw [trace_past c (ico htI)]; exact h.comp htI.2
  have hp := (h.cell htI.2).mem_closure
  rcases (hS _ ⟨t, ico htI, rfl⟩ U V ⟨h1.2.2.1, h2.2.2.1, hne, hpr h1.2.2.2.2.2 h2.2.2.2.2.2⟩).1 _ hW (hpr h1.2.2.2.2.2 fun s hs => by
    rw [surv_eq c ⟨hs.1, hs.2.le.trans htI.2.le⟩]
    exact sv_anti (isClosed_past c s) (isClosed_past c t) (past_mono c hs.2.le) pole_cl) with e | e
  · exact h1.2.2.2.1 (e ▸ hp)
  · exact h2.2.2.2.1 (e ▸ hp)

end Chd

end IGBlueprint.Lib.N49_4Fin
