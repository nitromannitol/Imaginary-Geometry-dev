import IGBlueprint.Lib.N11_4SqhLnk

/-! # Node 11.4, the middle of a walk: the points of the new lines which correspond

Two links with one gate, one part `O` seen in both old chords. `both`: corresponding points of the new lines are both old, or both lie at one place of the end of the gate. -/

set_option autoImplicit false
open Set Filter Topology

noncomputable section

namespace IGBlueprint.Lib.N11_4Sqh
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4Sdm IGBlueprint.Lib.N11_4Scw

variable {k : ℝ} {g : ℂ → Sph} {far far' : Bool} {U U' : Region} {a b a' b' : ChordData} {T T' : Set Sph} {ψ ψ' : SphereMap} {G M G' M' : ℂ → Sph} {O J : Set Sph}

/-- The gate is seen as a whole, or not at all. -/
def Seen (g : ℂ → Sph) (J : Set Sph) (O : Region) : Prop := (g '' rect ⊆ O ∧ g '' long ⊆ J) ∨ Disjoint (g '' rect) O

theorem Gt.pic (W : Gt k g far a b ψ G M) (L : Lk k g far U a b T ψ G M) {z : ℂ} (hz : z ∈ rect) : b.f (M z) = g z := by
  have h1 := L.pic (W.mu hz)
  have h2 : ψ (M z) = G z := W.mp (N11_4Scw.rect_sub_long hz)
  have h3 : a.f (G z) = g z := W.gp (N11_4Scw.rect_sub_long hz)
  rw [← h1]; show a.f (ψ (M z)) = g z; rw [h2, h3]

theorem new_sub (L' : Lk k g far' U' a' b' T' ψ' G' M') (S' : See J a' T' O) (hU : O ∩ U = O ∩ U') : O ∩ U ⊆ b'.region := by
  rw [hU, L'.region]; exact fun p hp => ⟨hp.2, S'.sub hp.1⟩

theorem ch_new (L : Lk k g far U a b T ψ G M) (L' : Lk k g far' U' a' b' T' ψ' G' M') (S' : See J a' T' O) (hU : O ∩ U = O ∩ U')
    {w : Sph} (hw : w ∈ wn b (O ∩ U)) : ψ' (ch b b' w) = ch a a' (ψ w) := by
  obtain ⟨h1, h2⟩ := ch_spec (new_sub L' S' hU) hw
  obtain ⟨h3, h4⟩ := ch_spec S'.sub ((L.wn_iff hw.1).1 hw)
  refine L'.ea.1.2.2.1.injOn (L'.maps h1.1) h3.1 ?_
  have h5 : a'.f (ψ' (ch b b' w)) = b'.f (ch b b' w) := L'.pic h1.1
  have h6 : a.f (ψ w) = b.f w := L.pic hw.1
  rw [h5, h2, h4, h6]

theorem old_bot (L : Lk k g far U a b T ψ G M) {v x : ℝ} (h : Old ψ v x) (hn : (𝓝[wn b (O ∩ U)] realPt v).NeBot) : (𝓝[wn a O] realPt x).NeBot := by
  rw [← L.old_map h]; exact hn.map _

/-- Corresponding old points correspond in the old charts. -/
theorem old_go (L : Lk k g far U a b T ψ G M) (L' : Lk k g far' U' a' b' T' ψ' G' M') (S' : See J a' T' O) (hU : O ∩ U = O ∩ U')
    {v v' x x' : ℝ} (h : Old ψ v x) (h' : Old ψ' v' x') (ht : Tendsto (ch b b') (𝓝[wn b (O ∩ U)] realPt v) (𝓝 (realPt v'))) :
    Tendsto (ch a a') (𝓝[wn a O] realPt x) (𝓝 (realPt x')) := by
  rw [← L.old_map h, tendsto_map'_iff]
  have h1 : Tendsto (ψ' ∘ ch b b') (𝓝[wn b (O ∩ U)] realPt v) (𝓝 (realPt x')) := by
    rw [← h'.1.1]
    refine (L'.cont _ (real_cl v')).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨ht, ?_⟩)
    filter_upwards [self_mem_nhdsWithin] with w hw using subset_closure (ch_spec (new_sub L' S' hU) hw).1.1
  refine h1.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with w hw using ch_new L L' S' hU hw

/-- The places of the gate correspond in the new charts. -/
theorem end_go (L : Lk k g far U a b T ψ G M) (L' : Lk k g far' U' a' b' T' ψ' G' M') (S : See J a T O) (S' : See J a' T' O) (hs : g '' rect ⊆ O)
    {p : ℂ} (hp : p ∈ long) (h : -4 < p.re) : Tendsto (ch b b') (𝓝[wn b (O ∩ U)] M p) (𝓝 (M' p)) := by
  have W := L.gate (hs.trans S.sub)
  have W' := L'.gate (hs.trans S'.sub)
  refine nbr_lim W.mc W.mi W'.mc hp (W.mnbr hp h) inter_subset_left fun z hz => ?_
  show InverseOn b'.f half (b.f (M z)) = M' z
  rw [W.pic L hz, ← W'.pic L' hz]
  exact inv_eq L'.eb (W'.mu hz)

theorem rail_go (L : Lk k g far U a b T ψ G M) (L' : Lk k g far' U' a' b' T' ψ' G' M') (S : See J a T O) (S' : See J a' T' O) (hs : g '' rect ⊆ O)
    {p : ℂ} (hp : p ∈ long) (h : |p.re| < 4) : (𝓝[wn a O] G p).NeBot ∧ Tendsto (ch a a') (𝓝[wn a O] G p) (𝓝 (G' p)) := by
  have W := L.gate (hs.trans S.sub)
  have W' := L'.gate (hs.trans S'.sub)
  constructor
  · have h1 : G '' rect ⊆ wn a O := by
      rintro _ ⟨z, hz, rfl⟩
      refine ⟨W.gu hz, hs ⟨z, hz, ?_⟩⟩
      exact (W.gp (N11_4Scw.rect_sub_long hz)).symm
    have h2 : G p ∈ closure (G '' rect) :=
      (W.gc.mono (closure_minimal N11_4Scw.rect_sub_long N11_4Sqa.long_compact.isClosed)).image_closure ⟨p, N11_4Sqa.long_closure hp, rfl⟩
    exact mem_closure_iff_nhdsWithin_neBot.1 (closure_mono h1 h2)
  · refine nbr_lim W.gc W.gi W'.gc hp (W.gnbr hp h) inter_subset_left fun z hz => ?_
    have e1 : a.f (G z) = g z := W.gp (N11_4Scw.rect_sub_long hz)
    have e2 : a'.f (G' z) = g z := W'.gp (N11_4Scw.rect_sub_long hz)
    show InverseOn a'.f half (a.f (G z)) = G' z
    rw [e1, ← e2]
    exact inv_eq L'.ea (W'.gu hz)

theorem fin_long {y : ℝ} (hy : y ∈ Icc (0 : ℝ) 1) : (⟨4, y⟩ : ℂ) ∈ long := ⟨by norm_num, hy⟩

/-- An end point which is seen: the gate is seen. -/
theorem end_seen (L : Lk k g far U a b T ψ G M) (hs : Seen g J O) (hr : g '' rect ⊆ a.region) {p : ℂ} (hp : p ∈ long) (h : -4 < p.re)
    (hn : (𝓝[wn b (O ∩ U)] M p).NeBot) : g '' rect ⊆ O ∧ g '' long ⊆ J := by
  have W := L.gate hr
  obtain ⟨w, ⟨z, hz, rfl⟩, hw⟩ := hn.nonempty_of_mem (inter_mem (nhdsWithin_mono _ inter_subset_left (W.mnbr hp h)) self_mem_nhdsWithin)
  refine hs.resolve_right fun hd => disjoint_left.1 hd ⟨z, hz, rfl⟩ ?_
  rw [← W.pic L hz]; exact hw.2.1

/-- **Corresponding points of the new lines** are both old, or lie at one place of the end of the gate. -/
theorem both (L : Lk k g far U a b T ψ G M) (L' : Lk k g far' U' a' b' T' ψ' G' M') (S : See J a T O) (S' : See J a' T' O) (hU : O ∩ U = O ∩ U') (hs : Seen g J O)
    {v v' : ℝ} (hn : (𝓝[wn b (O ∩ U)] realPt v).NeBot) (ht : Tendsto (ch b b') (𝓝[wn b (O ∩ U)] realPt v) (𝓝 (realPt v'))) :
    ((g '' rect ⊆ O ∧ g '' long ⊆ J) ∧ ∃ y ∈ Icc (0 : ℝ) 1, M ⟨4, y⟩ = realPt v ∧ M' ⟨4, y⟩ = realPt v') ∨
      ((g '' rect ⊆ O → ∀ y ∈ Icc (0 : ℝ) 1, M ⟨4, y⟩ ≠ realPt v ∧ M' ⟨4, y⟩ ≠ realPt v') ∧ ∃ x x', Old ψ v x ∧ Old ψ' v' x') := by
  have h4 : (-4 : ℝ) < 4 := by norm_num
  rcases L.old v with ⟨hr, y, hy, e⟩ | ⟨hq, x, hx⟩
  · have h1 := end_seen (U := U) L hs hr (fin_long hy) h4 (e ▸ hn)
    refine .inl ⟨h1, y, hy, e, ?_⟩
    have h2 := end_go (U := U) L L' S S' h1.1 (fin_long hy) h4
    rw [e] at h2
    exact tendsto_nhds_unique h2 ht
  rcases L'.old v' with ⟨hr, y, hy, e⟩ | ⟨hq', x', hx'⟩
  · have h0 : ∀ᶠ w in 𝓝[wn b (O ∩ U)] realPt v, ch b b' w ∈ wn b' (O ∩ U') := by
      filter_upwards [self_mem_nhdsWithin] with w hw using hU ▸ (ch_spec (new_sub L' S' hU) hw).1
    have ht' : Tendsto (ch b b') (𝓝[wn b (O ∩ U)] realPt v) (𝓝[wn b' (O ∩ U')] realPt v') := tendsto_nhdsWithin_iff.2 ⟨ht, h0⟩
    have h1 := end_seen (U := U') L' hs hr (fin_long hy) h4 (e ▸ ht'.neBot)
    have h2 := end_go (U := U') L' L S' S h1.1 (fin_long hy) h4
    rw [e] at h2
    have h3 := h2.comp ht'
    have h5 : Tendsto (ch b' b ∘ ch b b') (𝓝[wn b (O ∩ U)] realPt v) (𝓝 (realPt v)) := by
      refine (tendsto_id.mono_left nhdsWithin_le_nhds).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with w hw using (ch_back L.eb (new_sub L' S' hU) hw).symm
    exact .inl ⟨h1, y, hy, tendsto_nhds_unique h3 h5, e⟩
  · exact .inr ⟨fun h y hy => ⟨hq (h.trans S.sub) y hy, hq' (h.trans S'.sub) y hy⟩, x, x', hx, hx'⟩

end IGBlueprint.Lib.N11_4Sqh
