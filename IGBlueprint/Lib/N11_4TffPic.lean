import IGBlueprint.Lib.N11_4TffGat

/-! # Node 11.4, the middle comparison: the common part in the picture

`Pic`: the domains `Ω₀`, `Ω₁` of the two chords, the flanks `F`, the hull `Hu`, the window `Wi` and the pictures `Φ` of three gates, the third one round the
hull. The part `V` of `Ω₀` which the gates cut off does not reach the hull (`Pic.off_hull`), so it is also the part of `Ω₁` which they cut off
(`Pic.same_part`). An arc which the first two gates do not stop stays in `V` or in the window (`Pic.arc`). -/

set_option autoImplicit false
open Set Filter Topology

noncomputable section

namespace IGBlueprint.Lib.N11_4Tff
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4Tfg

/-- The arcs of the first two gates. -/
def two (Φ : Fin 3 → ℂ → Sph) : Set Sph := ⋃ i : Fin 2, Φ i.castSucc '' transverse

/-- The arcs of the three gates. -/
def three (Φ : Fin 3 → ℂ → Sph) : Set Sph := ⋃ i, Φ i '' transverse

theorem three_eq (Φ : Fin 3 → ℂ → Sph) : three Φ = two Φ ∪ Φ 2 '' transverse := by
  ext p
  simp only [three, two, mem_iUnion, mem_union, Fin.exists_fin_succ, or_assoc]
  simp

/-- What is left of the half plane off the flanks and the third gate. -/
def rest (F : Set Sph) (Φ : Fin 3 → ℂ → Sph) : Set Sph := half \ (F ∪ Φ 2 '' transverse)

/-- The part which the three gates cut off, seen from `b`. -/
def part (Ω : Set Sph) (Φ : Fin 3 → ℂ → Sph) (b : Sph) : Set Sph := connectedComponentIn (Ω \ three Φ) b

/-- The part which the first two gates and the hull cut off. -/
def wide (Ω Hu : Set Sph) (Φ : Fin 3 → ℂ → Sph) (b : Sph) : Set Sph := connectedComponentIn (Ω \ (two Φ ∪ Hu)) b

/-- The situation in the picture. -/
structure Pic (Ω₀ Ω₁ F Hu Wi : Set Sph) (Φ : Fin 3 → ℂ → Sph) (b : Sph) : Prop where
  o₀ : IsOpen Ω₀
  c₀ : IsPreconnected Ω₀
  o₁ : IsOpen Ω₁
  off : Ω₀ ⊆ half \ F
  r₀ : ∀ i, Φ i '' rect ⊆ Ω₀
  rim : ∀ z ∈ withRails \ rect, Φ 2 z ∈ F
  cont : ∀ i, ContinuousOn (Φ i) withRails
  op : IsOpen (Φ 2 '' rect)
  inj : InjOn (Φ 2) withRails
  hcl : IsClosed Hu
  away : ∀ i : Fin 2, Disjoint (Φ i.castSucc '' withRails) Wi
  lev : Φ 2 '' withRails ⊆ Wi
  offH : Disjoint (Φ 2 '' withRails) Hu
  closes : Disjoint (closure (connectedComponentIn (rest F Φ) (Φ 2 ⟨-2, 1/2⟩))) Hu
  cap : connectedComponentIn (rest F Φ) (Φ 2 ⟨2, 1/2⟩) ⊆ Wi
  same : wide Ω₁ Hu Φ b = wide Ω₀ Hu Φ b
  base : b ∈ Ω₀ \ three Φ
  low : b ∉ Wi

namespace Pic
variable {Ω₀ Ω₁ F Hu Wi : Set Sph} {Φ : Fin 3 → ℂ → Sph} {b : Sph}

theorem tr_closed (H : Pic Ω₀ Ω₁ F Hu Wi Φ b) (i : Fin 3) : IsClosed (Φ i '' transverse) :=
  (trans_cpt.image_of_continuousOn ((H.cont i).mono trans_sub)).isClosed

theorem two_closed (H : Pic Ω₀ Ω₁ F Hu Wi Φ b) : IsClosed (two Φ) := isClosed_iUnion_of_finite fun i => H.tr_closed i.castSucc

theorem three_closed (H : Pic Ω₀ Ω₁ F Hu Wi Φ b) : IsClosed (three Φ) := isClosed_iUnion_of_finite H.tr_closed

theorem rim_off (H : Pic Ω₀ Ω₁ F Hu Wi Φ b) : ∀ z ∈ withRails \ rect, Φ 2 z ∉ Ω₀ := fun z hz k => (H.off k).2 (H.rim z hz)

theorem nea_rest (H : Pic Ω₀ Ω₁ F Hu Wi Φ b) : Φ 2 '' nea ⊆ rest F Φ := by
  rintro _ ⟨z, hz, rfl⟩
  have h := H.off (H.r₀ 2 ⟨z, hz.1, rfl⟩)
  refine ⟨h.1, fun k => k.elim h.2 ?_⟩
  rintro ⟨w, hw, e⟩
  exact nea_off hz (H.inj (trans_sub hw) (rect_sub hz.1) e ▸ hw)

theorem fa_rest (H : Pic Ω₀ Ω₁ F Hu Wi Φ b) : Φ 2 '' fa ⊆ rest F Φ := by
  rintro _ ⟨z, hz, rfl⟩
  have h := H.off (H.r₀ 2 ⟨z, hz.1, rfl⟩)
  refine ⟨h.1, fun k => k.elim h.2 ?_⟩
  rintro ⟨w, hw, e⟩
  exact fa_off hz (H.inj (trans_sub hw) (rect_sub hz.1) e ▸ hw)

theorem nea_comp (H : Pic Ω₀ Ω₁ F Hu Wi Φ b) : Φ 2 '' nea ⊆ connectedComponentIn (rest F Φ) (Φ 2 ⟨-2, 1/2⟩) :=
  (nea_conn.image _ ((H.cont 2).mono fun _ h => rect_sub h.1)).subset_connectedComponentIn ⟨_, mid_near, rfl⟩ H.nea_rest

theorem fa_comp (H : Pic Ω₀ Ω₁ F Hu Wi Φ b) : Φ 2 '' fa ⊆ connectedComponentIn (rest F Φ) (Φ 2 ⟨2, 1/2⟩) :=
  (fa_conn.image _ ((H.cont 2).mono fun _ h => rect_sub h.1)).subset_connectedComponentIn ⟨_, mid_far, rfl⟩ H.fa_rest

theorem off_rest (H : Pic Ω₀ Ω₁ F Hu Wi Φ b) {S : Set Sph} (hS : S ⊆ Ω₀ \ Φ 2 '' transverse) : S ⊆ rest F Φ := fun _ hp =>
  ⟨(H.off (hS hp).1).1, fun k => k.elim (H.off (hS hp).1).2 (hS hp).2⟩

theorem part_two : part Ω₀ Φ b ⊆ Ω₀ \ Φ 2 '' transverse := fun _ hp =>
  have h := connectedComponentIn_subset _ _ hp
  ⟨h.1, fun k => h.2 (mem_iUnion.2 ⟨2, k⟩)⟩

/-- **The common part lies on the near side of the third gate.** -/
theorem near_side (H : Pic Ω₀ Ω₁ F Hu Wi Φ b) : part Ω₀ Φ b ⊆ connectedComponentIn (rest F Φ) (Φ 2 ⟨-2, 1/2⟩) := by
  have hb : b ∈ Ω₀ \ Φ 2 '' transverse := ⟨H.base.1, fun k => H.base.2 (mem_iUnion.2 ⟨2, k⟩)⟩
  have hs := H.off_rest (connectedComponentIn_subset (Ω₀ \ Φ 2 '' transverse) b)
  have hY : IsPreconnected (connectedComponentIn (Ω₀ \ Φ 2 '' transverse) b) := isPreconnected_connectedComponentIn
  have h1 : b ∈ connectedComponentIn (rest F Φ) (Φ 2 ⟨-2, 1/2⟩) := by
    rcases sides H.o₀ H.c₀ H.op (H.r₀ 2) (H.tr_closed 2) H.rim_off hb with ⟨z, hz, k⟩ | ⟨z, hz, k⟩
    · rw [connectedComponentIn_eq (H.nea_comp ⟨z, hz, rfl⟩)]
      exact hY.subset_connectedComponentIn k hs (mem_connectedComponentIn hb)
    · refine absurd (H.cap ?_) H.low
      rw [connectedComponentIn_eq (H.fa_comp ⟨z, hz, rfl⟩)]
      exact hY.subset_connectedComponentIn k hs (mem_connectedComponentIn hb)
  rw [connectedComponentIn_eq h1]
  exact isPreconnected_connectedComponentIn.subset_connectedComponentIn (mem_connectedComponentIn H.base) (H.off_rest part_two)

/-- **The common part does not reach the hull.** -/
theorem off_hull (H : Pic Ω₀ Ω₁ F Hu Wi Φ b) : Disjoint (closure (part Ω₀ Φ b)) Hu := H.closes.mono_left (closure_mono H.near_side)

theorem part_wide (H : Pic Ω₀ Ω₁ F Hu Wi Φ b) : part Ω₀ Φ b ⊆ wide Ω₀ Hu Φ b := by
  refine isPreconnected_connectedComponentIn.subset_connectedComponentIn (mem_connectedComponentIn H.base) fun p hp => ?_
  have h := connectedComponentIn_subset _ _ hp
  refine ⟨h.1, fun k => k.elim (fun k => h.2 ?_) fun k => disjoint_left.1 H.off_hull (subset_closure hp) k⟩
  rw [three_eq]; exact Or.inl k

theorem part_right (H : Pic Ω₀ Ω₁ F Hu Wi Φ b) : part Ω₀ Φ b ⊆ Ω₁ := fun _ hp => by
  have h := H.part_wide hp
  rw [← H.same] at h
  exact (connectedComponentIn_subset _ _ h).1

/-- **The three gates cut off the same part of both domains.** -/
theorem same_part (H : Pic Ω₀ Ω₁ F Hu Wi Φ b) : part Ω₁ Φ b = part Ω₀ Φ b := by
  have : LocallyConnectedSpace Sph := inferInstance
  have hb := mem_connectedComponentIn H.base
  have hs : part Ω₀ Φ b ⊆ Ω₁ \ three Φ := fun p hp => ⟨H.part_right hp, (connectedComponentIn_subset _ _ hp).2⟩
  refine Subset.antisymm ?_ (isPreconnected_connectedComponentIn.subset_connectedComponentIn hb hs)
  have hO : IsOpen (part Ω₀ Φ b) := (H.o₀.sdiff H.three_closed).connectedComponentIn
  refine isPreconnected_connectedComponentIn.subset_of_closure_inter_subset hO ⟨b, mem_connectedComponentIn (hs hb), hb⟩ ?_
  rintro p ⟨hp, hp'⟩
  have h1 := connectedComponentIn_subset _ _ hp'
  have h2 : p ∈ Ω₁ \ (two Φ ∪ Hu) := ⟨h1.1, fun k => k.elim (fun k => h1.2 (by rw [three_eq]; exact Or.inl k))
    fun k => disjoint_left.1 H.off_hull hp k⟩
  have h3 : p ∈ wide Ω₁ Hu Φ b := comp_closed (H.o₁.sdiff (H.two_closed.union H.hcl))
    (closure_mono (H.part_wide.trans H.same.ge) hp) h2
  rw [H.same] at h3
  exact comp_closed (H.o₀.sdiff H.three_closed) hp ⟨(connectedComponentIn_subset _ _ h3).1, h1.2⟩

theorem tr_two (H : Pic Ω₀ Ω₁ F Hu Wi Φ b) : Disjoint (Φ 2 '' withRails) (two Φ) := by
  refine disjoint_left.2 fun p hp k => ?_
  obtain ⟨i, hi⟩ := mem_iUnion.1 k
  exact disjoint_left.1 (H.away i) (image_mono trans_sub hi) (H.lev hp)

/-- The third gate lies in the wide part. -/
theorem gate_wide (H : Pic Ω₀ Ω₁ F Hu Wi Φ b) (hn : Φ 2 '' nea ⊆ part Ω₀ Φ b) : Φ 2 '' rect ⊆ wide Ω₀ Hu Φ b := by
  have h1 := H.part_wide (hn ⟨_, mid_near, rfl⟩)
  rw [wide, connectedComponentIn_eq h1]
  refine (re_conv.isPreconnected.image _ ((H.cont 2).mono rect_sub)).subset_connectedComponentIn ⟨_, mid_near.1, rfl⟩ ?_
  rintro _ ⟨z, hz, rfl⟩
  have hz' : Φ 2 z ∈ Φ 2 '' withRails := ⟨z, rect_sub hz, rfl⟩
  exact ⟨H.r₀ 2 ⟨z, hz, rfl⟩, fun k => k.elim (disjoint_left.1 H.tr_two hz') (disjoint_left.1 H.offH hz')⟩

/-- The part which the first two gates cut off. -/
theorem wide_first (Ω Hu : Set Sph) (Φ : Fin 3 → ℂ → Sph) (b : Sph) : wide Ω Hu Φ b ⊆ connectedComponentIn (Ω \ two Φ) b :=
  connectedComponentIn_mono _ (sdiff_subset_sdiff_right subset_union_left)

/-- **An arc which the first two gates do not stop, off the third gate**, stays in the common part or in the window. -/
theorem arc (H : Pic Ω₀ Ω₁ F Hu Wi Φ b) (hn : Φ 2 '' nea ⊆ part Ω₀ Φ b) {T : Set Sph} (hT : IsPreconnected T)
    (hs : T ⊆ connectedComponentIn (Ω₀ \ two Φ) b) (ht : Disjoint T (Φ 2 '' transverse)) : T ⊆ part Ω₀ Φ b ∨ T ⊆ Wi := by
  have : LocallyConnectedSpace Sph := inferInstance
  rcases T.eq_empty_or_nonempty with rfl | ⟨y, hy⟩
  · exact Or.inl (empty_subset _)
  set U := connectedComponentIn (Ω₀ \ two Φ) b with hU
  have hUs : U ⊆ Ω₀ \ two Φ := connectedComponentIn_subset _ _
  have hTU : T ⊆ U \ Φ 2 '' transverse := fun p hp => ⟨hs hp, disjoint_left.1 ht hp⟩
  set Y := connectedComponentIn (U \ Φ 2 '' transverse) y with hY
  have hYs : Y ⊆ U \ Φ 2 '' transverse := connectedComponentIn_subset _ _
  have hTY : T ⊆ Y := hT.subset_connectedComponentIn hy hTU
  rcases sides (H.o₀.sdiff H.two_closed).connectedComponentIn isPreconnected_connectedComponentIn H.op
    ((H.gate_wide hn).trans (wide_first _ _ _ _)) (H.tr_closed 2) (fun z hz k => H.rim_off z hz (hUs k).1) (hTU hy) with
    ⟨z, hz, k⟩ | ⟨z, hz, k⟩
  · refine Or.inl (hTY.trans ?_)
    rw [part, connectedComponentIn_eq (hn ⟨z, hz, rfl⟩)]
    refine isPreconnected_connectedComponentIn.subset_connectedComponentIn k fun p hp => ⟨(hUs (hYs hp).1).1, ?_⟩
    rw [three_eq]
    exact fun k => k.elim (hUs (hYs hp).1).2 (hYs hp).2
  · refine Or.inr (hTY.trans (Subset.trans ?_ H.cap))
    rw [connectedComponentIn_eq (H.fa_comp ⟨z, hz, rfl⟩)]
    exact isPreconnected_connectedComponentIn.subset_connectedComponentIn k (H.off_rest fun p hp => ⟨(hUs (hYs hp).1).1, (hYs hp).2⟩)

end Pic

end IGBlueprint.Lib.N11_4Tff
