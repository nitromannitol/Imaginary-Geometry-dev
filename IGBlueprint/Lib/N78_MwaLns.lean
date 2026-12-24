import IGBlueprint.Lib.N79_1RulPasDsk
import IGBlueprint.Lib.N78_Pockets
import IGBlueprint.Lib.N78_2SupportPast

/-!
# Node 78.1, `GlueStep`: the rooms between two lines

`lens`: a room is the inside of its two arcs. `apart`: the closure of a room meets the closure of a disjoint part of the gap only in contacts of the
two lines. `small`: near a contact the rooms are small.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Bornology
open InteractingSLE.WangWu (jordanIn)

namespace IGBlueprint.Lib.N78_Mwa

open IGBlueprint N29_1 N29_5Fin N79_1RulPas N78_Pockets

variable {F K : ℝ → ℂ} {M ρ σ s s' t : ℝ} {W V : Set ℂ}

/-- **A room is the inside of its two arcs.** -/
theorem lens (T : Two F K M ρ σ) (h : Room F K s s' W) :
    ∃ u u', N78_Pockets.Lens F K s s' u u' ∧ W = N78_Pockets.Lens.body F K s s' u u' := by
  have R := T.room_facts h
  obtain ⟨u, hu⟩ := R.fst
  obtain ⟨u', hu'⟩ := R.snd
  have L : N78_Pockets.Lens F K s s' u u' := ⟨T.pF, T.pK, T.below, hu.symm, hu'.symm, R.lt, R.free⟩
  refine ⟨u, u', L, ?_⟩
  have bG : N78_Pockets.Lens.body F K s s' u u' ⊆ Gap F K := fun z hz => ⟨L.above_low hz, L.below_high hz⟩
  obtain ⟨z, hz⟩ := L.nonempty
  have hsub := L.preconnected.subset_connectedComponentIn hz bG
  have c1 : F s ∈ closure (connectedComponentIn (Gap F K) z) :=
    closure_mono hsub (L.rim_closure (Or.inl ⟨s, ⟨le_rfl, R.lt.le⟩, rfl⟩))
  have c2 : F s' ∈ closure (connectedComponentIn (Gap F K) z) :=
    closure_mono hsub (L.rim_closure (Or.inl ⟨s', ⟨R.lt.le, le_rfl⟩, rfl⟩))
  have hW : N78_Pockets.Lens.body F K s s' u u' ⊆ W := by
    rcases T.region_cases (bG hz) with ⟨a, b, hR⟩ | hR
    · have R' := T.room_facts hR
      have hlt := R.lt
      have hlt' := R'.lt
      rcases R'.contact s c1 R.fst with rfl | rfl <;> rcases R'.contact s' c2 R.snd with rfl | rfl
      · exact absurd hlt (lt_irrefl _)
      · rw [Two.room_eq T.pK h hR]; exact hsub
      · exact absurd hlt hlt'.not_gt
      · exact absurd hlt (lt_irrefl _)
    · exact absurd R.lt (by rw [hR s c1 R.fst, hR s' c2 R.snd]; exact lt_irrefl _)
  refine Subset.antisymm (subset_inside R.pre (fun w hw => ?_) ⟨z, hW hz, hz⟩) hW
  rintro (⟨r, -, rfl⟩ | ⟨r, -, rfl⟩)
  · exact (range_notMem_sides T.pF r).1 (R.sub hw).1
  · exact (range_notMem_sides T.pK r).2 (R.sub hw).2

theorem lens_ball {f : ℝ → ℂ} (hf : ProperLine f) {a b x : ℝ} (hx : x ∈ Ioo a b) {C : Set ℂ} (hC : IsClosed C) (hxC : f x ∉ C) :
    ∃ r > 0, ∀ z ∈ ball (f x) r, z ∈ f '' Icc a b ∪ C ↔ z ∈ range f := by
  have h1 : IsClosed (f '' (Iic a ∪ Ici b) ∪ C) := (isClosedMap_of hf _ (isClosed_Iic.union isClosed_Ici)).union hC
  have h2 : f x ∈ (f '' (Iic a ∪ Ici b) ∪ C)ᶜ := by
    rintro (⟨y, hy, he⟩ | h)
    · have := hf.inj he; subst this
      rcases hy with hy | hy
      · exact absurd hx.1 (not_lt.2 hy)
      · exact absurd hx.2 (not_lt.2 hy)
    · exact hxC h
  obtain ⟨r, r0, hr⟩ := Metric.isOpen_iff.1 h1.isOpen_compl _ h2
  refine ⟨r, r0, fun z hz => ⟨?_, ?_⟩⟩
  · rintro (⟨y, -, rfl⟩ | h)
    · exact ⟨y, rfl⟩
    · exact absurd (Or.inr h) (hr hz)
  · rintro ⟨y, rfl⟩
    refine Or.inl ⟨y, ⟨?_, ?_⟩, rfl⟩
    · by_contra h; exact hr hz (Or.inl ⟨y, Or.inl (not_le.1 h).le, rfl⟩)
    · by_contra h; exact hr hz (Or.inl ⟨y, Or.inr (not_le.1 h).le, rfl⟩)

/-- **Two disjoint parts of the gap, one of them a room, touch only in contacts.** -/
theorem apart (T : Two F K M ρ σ) (h : Room F K s s' W) (hV : V ⊆ Gap F K) (hd : Disjoint V W) {x : ℂ} (hx : x ∈ closure W)
    (hx' : x ∈ closure V) : x ∈ range F ∩ range K := by
  obtain ⟨u, u', L, rfl⟩ := lens T h
  have hJ := L.jordan
  have sF := T.pF.sides
  have sK := T.pK.sides
  have hxW : x ∉ N78_Pockets.Lens.body F K s s' u u' := fun hW => by
    obtain ⟨y, hy, hy'⟩ := mem_closure_iff.1 hx' _ L.isOpen hW
    exact disjoint_left.1 hd hy' hy
  have hrim : x ∈ rim F K s s' u u' := by
    rw [← L.frontier_eq, L.isOpen.frontier_eq]; exact ⟨hx, hxW⟩
  by_contra hn
  rcases hrim with ⟨y, hy, rfl⟩ | ⟨y, hy, rfl⟩
  · have hyK : F y ∉ range K := fun h => hn ⟨⟨y, rfl⟩, h⟩
    have hy1 : y ∈ Ioo s s' := ⟨lt_of_le_of_ne hy.1 fun h => hyK (h ▸ ⟨u, L.fst.symm⟩), lt_of_le_of_ne hy.2 fun h => hyK (h ▸ ⟨u', L.snd.symm⟩)⟩
    obtain ⟨r, r0, hr⟩ := lens_ball T.pF hy1 (isClosedMap_of T.pK _ (isClosed_Icc (a := u) (b := u')))
      (fun ⟨z, _, hz⟩ => hyK ⟨z, hz⟩)
    obtain ⟨δ, δ0, hδ⟩ := side_in hJ sF.1 sF.2.1 sF.2.2.1 sF.2.2.2.1 (fun z hz => L.above_low hz) (Or.inl ⟨y, hy, rfl⟩)
      (T.pF.subset_closure_sides ⟨y, rfl⟩).2 r0 hr
    obtain ⟨z, hz, hz'⟩ := mem_closure_iff.1 hx' _ isOpen_ball (mem_ball_self δ0)
    exact disjoint_left.1 hd hz' (hδ ⟨hz, (hV hz').1⟩)
  · have hyF : K y ∉ range F := fun h => hn ⟨h, ⟨y, rfl⟩⟩
    have hy1 : y ∈ Ioo u u' := ⟨lt_of_le_of_ne hy.1 fun h => hyF (h ▸ ⟨s, L.fst⟩), lt_of_le_of_ne hy.2 fun h => hyF (h ▸ ⟨s', L.snd⟩)⟩
    obtain ⟨r, r0, hr⟩ := lens_ball T.pK hy1 (isClosedMap_of T.pF _ (isClosed_Icc (a := s) (b := s')))
      (fun ⟨z, _, hz⟩ => hyF ⟨z, hz⟩)
    obtain ⟨δ, δ0, hδ⟩ := side_in hJ sK.2.1 sK.1 sK.2.2.1.symm (by rw [union_comm]; exact sK.2.2.2.1) (fun z hz => L.below_high hz)
      (Or.inr ⟨y, hy, rfl⟩) (T.pK.subset_closure_sides ⟨y, rfl⟩).1 r0 (fun z hz => by rw [← hr z hz]; exact or_comm)
    obtain ⟨z, hz, hz'⟩ := mem_closure_iff.1 hx' _ isOpen_ball (mem_ball_self δ0)
    exact disjoint_left.1 hd hz' (hδ ⟨hz, (hV hz').2⟩)

theorem inverse_near {K : ℝ → ℂ} (hK : ProperLine K) (v : ℝ) {η : ℝ} (hη : 0 < η) :
    ∃ r > 0, ∀ u, K u ∈ ball (K v) r → u ∈ Ioo (v - η) (v + η) := by
  have h1 := isClosedMap_of hK _ (isOpen_Ioo (a := v - η) (b := v + η)).isClosed_compl
  obtain ⟨r, r0, hr⟩ := Metric.isOpen_iff.1 h1.isOpen_compl (K v) (by
    rintro ⟨u, hu, he⟩
    rw [hK.inj he] at hu
    exact hu ⟨by linarith, by linarith⟩)
  exact ⟨r, r0, fun u hu => by_contra fun h => hr hu ⟨u, h, rfl⟩⟩

/-- **Near a contact the rooms are small.** -/
theorem small (T : Two F K M ρ σ) (ht : F t ∈ range K) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ a b W, Room F K a b W → a ∈ Ioo (t - δ) (t + δ) → b ∈ Ioo (t - δ) (t + δ) → closure W ⊆ closedBall (F t) ε := by
  obtain ⟨v, hv⟩ := ht
  obtain ⟨η, η0, hη⟩ := Metric.continuous_iff.1 T.pK.cont v ε hε
  obtain ⟨r, r0, hr⟩ := inverse_near T.pK v η0
  obtain ⟨δ, δ0, hδ⟩ := Metric.continuous_iff.1 T.pF.cont t (min ε r) (lt_min hε r0)
  have near : ∀ {x : ℝ}, x ∈ Ioo (t - δ) (t + δ) → dist (F x) (F t) < min ε r := fun {x} hx =>
    hδ x (by rw [Real.dist_eq, abs_lt]; exact ⟨by linarith [hx.1], by linarith [hx.2]⟩)
  refine ⟨δ, δ0, fun a b W hR ha hb => ?_⟩
  obtain ⟨u, u', L, rfl⟩ := lens T hR
  have hu := hr u (by rw [← L.fst, hv]; exact (near ha).trans_le (min_le_right _ _))
  have hu' := hr u' (by rw [← L.snd, hv]; exact (near hb).trans_le (min_le_right _ _))
  refine IGBlueprint.Piece.past_convex L.isOpen (InteractingSLE.WangWu.isBounded_jordanIn L.jordan) ?_ (convex_closedBall (F t) ε) isClosed_closedBall
    ⟨F t, mem_closedBall_self hε.le⟩ (J := rim F K a b u u') ?_
  · exact InteractingSLE.WangWu.closure_jordanIn L.jordan
  · rintro _ (⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩)
    · exact ((near ⟨ha.1.trans_le hx.1, hx.2.trans_lt hb.2⟩).trans_le (min_le_left _ _)).le
    · rw [mem_closedBall, ← hv]
      refine (hη x ?_).le
      rw [Real.dist_eq, abs_lt]
      exact ⟨by linarith [hx.1, hu.1], by linarith [hx.2, hu'.2]⟩

end IGBlueprint.Lib.N78_Mwa
