import IGBlueprint.Lib.N30_4FinJoiE

/-!
# Node 30.4, `OneMoreJoin`: one contact, at a fixed sample

The last request goes on from the cut `tb` to the cut `v`. `grow_iff`: the new components. `wc_off`, `wc_win`:
the windows off a closed set. `ht_joined`: the components met by the ray are those joined in the limit of the
stages. `nn`: the number of requests which are not joined to the last one; it drops at a contact (`nn_lt`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N30_4FinJoi

open IGBlueprint IGBlueprint.Lib.N22_1Fin IGBlueprint.Lib.N25_1Fin IGBlueprint.Lib.N30_2Rec
  IGBlueprint.Lib.N30_2Meas IGBlueprint.Lib.N30_3Fin IGBlueprint.Lib.N30_3FinAdv
  IGBlueprint.Lib.N30_3FinTd IGBlueprint.Lib.N30_4Fin

variable {n m : ℕ} {Ω : Type} {d : Survey n} {r : SurveyRun d m Ω} {l : Ω → Fin n} {b c β : Ω → RayCut} {x : Ω}
  {tb v : ℝ}

/-- The requests of the two runs are active together. -/
theorem grow_active (hb : b x = .cut tb) (hβ : β x = .cut v) (i : Fin (m + 1)) :
    (snocRun r l β).active x i ↔ (snocRun r l b).active x i := by
  refine Fin.lastCases ?_ (fun i => ?_) i
  · rw [sn_active', sn_active', hb, hβ]; simp
  · rw [sn_active, sn_active]

theorem grow_anchor (i : Fin (m + 1)) : (snocRun r l β).anchor x i = (snocRun r l b).anchor x i := by
  refine Fin.lastCases ?_ (fun i => ?_) i
  · rw [sn_anchor', sn_anchor']
  · rw [sn_anchor, sn_anchor]

/-- **The components after the last ray has gone on.** -/
theorem grow_iff (H : Reg (snocRun r l b) x) (hb : b x = .cut tb) (hβ : β x = .cut v)
    (hv : Ray.live (around d.b.U (d.z (l x))) (r.γ x (l x)) v) (hbv : tb ≤ v) (i j : Fin (m + 1)) :
    (snocRun r l β).sameComponent x i j ↔ (snocRun r l b).sameComponent x i j ∨
      (Ht (snocRun r l b) x (Sn d.b.U (d.z (l x)) (r.γ x (l x)) v) i ∧
        Ht (snocRun r l b) x (Sn d.b.U (d.z (l x)) (r.γ x (l x)) v) j) := by
  have hg : Rg d.p (around d.b.U (d.z (l x))) (r.γ x (l x)) := H.rg (l x)
  have hB := sn_geo hg v
  have hU : (⋃ i, (snocRun r l β).pieces x i) =
      (⋃ i, (snocRun r l b).pieces x i) ∪ Sn d.b.U (d.z (l x)) (r.γ x (l x)) v := by
    rw [sn_union hβ, sn_union hb, union_assoc, union_eq_self_of_subset_left (sn_mono hg hv hbv)]
  have key : (snocRun r l β).sameComponent x i j ↔ (snocRun r l b).active x i ∧ (snocRun r l b).active x j ∧
      Cc ((snocRun r l b).pieces x) (Sn d.b.U (d.z (l x)) (r.γ x (l x)) v) ((snocRun r l b).anchor x i)
        ((snocRun r l b).anchor x j) := by
    unfold SurveyRun.sameComponent Cc
    rw [grow_active hb hβ, grow_active hb hβ, grow_anchor (b := b) (β := β) i, grow_anchor (b := b) (β := β) j, hU]
  rw [key]
  constructor
  · rintro ⟨hi, hj, h⟩
    rcases (comp_add H.pcs hB.1.isClosed hB.2.1.isPreconnected ((active_iff H i).1 hi) ((active_iff H j).1 hj)).1 h with h | h
    · exact Or.inl ((sc_iff i j).2 ⟨hi, hj, h⟩)
    · exact Or.inr ⟨(ht_iff H _ hi).2 h.1, (ht_iff H _ hj).2 h.2⟩
  · intro h
    have hij : (snocRun r l b).active x i ∧ (snocRun r l b).active x j := by
      rcases h with h | ⟨⟨_, h1, -⟩, _, h2, -⟩
      · exact ⟨h.1, h.2.1⟩
      · exact ⟨h1.1, h2.1⟩
    refine ⟨hij.1, hij.2, (comp_add H.pcs hB.1.isClosed hB.2.1.isPreconnected ((active_iff H i).1 hij.1)
      ((active_iff H j).1 hij.2)).2 ?_⟩
    rcases h with h | h
    · exact Or.inl ((sc_iff i j).1 h).2.2
    · exact Or.inr ⟨(ht_iff H _ hij.1).1 h.1, (ht_iff H _ hij.2).1 h.2⟩

/-- The last request is met. -/
theorem ht_last (H : Reg (snocRun r l b) x) (hb : b x = .cut tb) (v : ℝ) :
    Ht (snocRun r l b) x (Sn d.b.U (d.z (l x)) (r.γ x (l x)) v) (Fin.last m) := by
  have hg : Rg d.p (around d.b.U (d.z (l x))) (r.γ x (l x)) := H.rg (l x)
  refine ⟨Fin.last m, (sc_self H _).2 (by rw [sn_active', hb]; simp), d.z (l x), ?_, (sn_geo hg v).2.2⟩
  rw [sn_piece hb]; exact (sn_geo hg tb).2.2

/-! ### The other components -/

/-- The pieces which are not joined to the last request. -/
def Oth (r : SurveyRun d (m + 1) Ω) (x : Ω) : Set ℂ :=
  ⋃ i, ⋃ (_ : r.active x i ∧ ¬ r.sameComponent x i (Fin.last m)), r.pieces x i

theorem oth_closed {r : SurveyRun d (m + 1) Ω} (H : Reg r x) : IsClosed (Oth r x) :=
  isClosed_iUnion_of_finite fun i => isClosed_iUnion_of_finite fun _ => H.pcs.closed i

theorem oth_last {r : SurveyRun d (m + 1) Ω} (H : Reg r x) : Disjoint (r.pieces x (Fin.last m)) (Oth r x) := by
  refine disjoint_left.2 fun y hy hyO => ?_
  obtain ⟨i, hi, hyi⟩ := mem_iUnion₂.1 hyO
  exact hi.2 (sc_of H hyi hy)

section Windows

variable {W : ℕ → Fin n → Window} {G : ℕ → Set Ω} {tc : ℝ} {O : Set ℂ}

/-- Up to the cut at the exit of a window the ray stays in the closed window. -/
theorem wc_off (hg : ∀ i, Rg d.p (around d.b.U (d.z i)) (r.γ x i)) (hW : ∀ k i, exitWindow (W k i) (around d.b.U (d.z i)))
    (hc : c x = .cut tc) (hv : Ray.live (around d.b.U (d.z (l x))) (r.γ x (l x)) tc) {k : ℕ}
    (hG : x ∈ G k → Disjoint (shut (d.z (l x)) (W k (l x))) O) (hk : wc r l W c (G k) k x ≠ .seed) :
    Disjoint ((wc r l W c (G k) k x).pointsSeen d.b.U (d.z (l x)) (r.γ x (l x))) O := by
  unfold wc at hk ⊢
  split_ifs at hk ⊢ with h
  · refine (hG h).mono_left ?_
    have h1 : min (tcv (c x)) (ex d.b.U d.z W (r.γ x) (l x) k) ≤ tc := by rw [hc]; exact min_le_left _ _
    exact seen_sub_closure (hg (l x)) (hW k (l x)) (live_mono hv h1) (min_le_right _ _)
  · exact absurd rfl hk

/-- A time before which the ray is off `O` comes before the exit of one of the windows. -/
theorem wc_win (hg : ∀ i, Rg d.p (around d.b.U (d.z i)) (r.γ x i)) (hz : d.z (l x) ∈ points d.b.U)
    (hW : ∀ k i, exitWindow (W k i) (around d.b.U (d.z i)))
    (hF : ∀ (i : Fin n) (K O : Set ℂ), IsCompact K → IsConnected K → (0 : ℂ) ∈ K → K ⊆ points (around d.b.U (d.z i)) →
      IsClosed O → Disjoint K O → ∃ k, K ⊆ points (W k i) ∧ Disjoint (closure (points (W k i))) O)
    (hc : c x = .cut tc) (hv : Ray.live (around d.b.U (d.z (l x))) (r.γ x (l x)) tc) (hO : IsClosed O)
    (hG : ∀ k, Disjoint (shut (d.z (l x)) (W k (l x))) O → x ∈ G k) {s : ℝ} (hs : s ≤ tc)
    (hd : Disjoint (Sn d.b.U (d.z (l x)) (r.γ x (l x)) s) O) :
    ∃ k, wc r l W c (G k) k x ≠ .seed ∧ s ≤ tcv (wc r l W c (G k) k x) := by
  have h0 := hg (l x)
  have hls := live_mono hv hs
  obtain ⟨K, hK⟩ := id hls
  have e := sn_level h0 hK
  have hA := h0.adm K
  obtain ⟨k, h1, h2⟩ := hF (l x) ((r.γ x (l x) K).trace s) ((· + d.z (l x)) ⁻¹' O)
    (isCompact_trace' hA.continuous_η hA.tendsto s) (trace_isConnected hA.tendsto hA.continuous_η.continuousOn)
    (mem_insert _ _) (fun w hw => mem_around.2 (sn_sub h0 hz hls (e ▸ mem_image_of_mem _ hw)))
    (hO.preimage (continuous_id.add continuous_const))
    (disjoint_left.2 fun w hw hwO => disjoint_left.1 hd (e ▸ mem_image_of_mem _ hw) hwO)
  have hk : x ∈ G k := hG k (disjoint_left.2 (by
    rintro _ ⟨w, hw, rfl⟩ hwO
    exact disjoint_left.1 h2 hw hwO))
  have h3 : s < ex d.b.U d.z W (r.γ x) (l x) k :=
    (seen_sub_iff h0 (hW k (l x)) hls).1 (show Sn d.b.U (d.z (l x)) (r.γ x (l x)) s ⊆ _ by rw [e]; exact image_mono h1)
  refine ⟨k, ?_⟩
  unfold wc
  rw [ite_eq_left hk]
  exact ⟨by simp, le_min (by rw [hc]; exact hs) h3.le⟩

end Windows

/-! ### Contact in the limit of the stages -/

/-- **The components met by the ray are those joined in the limit.** -/
theorem ht_joined (H : Reg (snocRun r l b) x) (hb : b x = .cut tb)
    {A : ℕ → Ω → RayCut} (g : Advances (snocRun r l b))
    (hA : ∀ q, A q x ≠ .seed → (A q x).pointsSeen d.b.U (d.z (l x)) (r.γ x (l x)) ⊆ Sn d.b.U (d.z (l x)) (r.γ x (l x)) v)
    (hcl : Sn d.b.U (d.z (l x)) (r.γ x (l x)) v ⊆ closure (Sn d.b.U (d.z (l x)) (r.γ x (l x)) tb ∪
      ⋃ q, ⋃ (_ : A q x ≠ .seed), (A q x).pointsSeen d.b.U (d.z (l x)) (r.γ x (l x))))
    (hp : ∀ i, (snocRun r l b).active x i → ∀ y, y ∈ ⋃ t, g.plates x t i ↔
      (∃ i', ((snocRun r l b).s x i').label = ((snocRun r l b).s x i).label ∧ y ∈ (snocRun r l b).pieces x i') ∨
      (((snocRun r l b).s x i).label = l x ∧ ∃ q, A q x ≠ .seed ∧
        y ∈ (A q x).pointsSeen d.b.U (d.z (l x)) (r.γ x (l x)))) (i : Fin (m + 1)) :
    Ht (snocRun r l b) x (Sn d.b.U (d.z (l x)) (r.γ x (l x)) v) i ↔ (snocRun r l b).sameComponent x i (Fin.last m) ∨
      ∃ i', g.joined x (Fin.last m) i' ∧ (snocRun r l b).sameComponent x i i' := by
  have hg : Rg d.p (around d.b.U (d.z (l x))) (r.γ x (l x)) := H.rg (l x)
  have hl : ((snocRun r l b).s x (Fin.last m)).label = l x := by rw [snoc_last]
  have hlast : (snocRun r l b).active x (Fin.last m) := by rw [sn_active', hb]; simp
  have hB := sn_geo hg v
  have hanch : ∀ {i'}, (snocRun r l b).active x i' → (snocRun r l b).anchor x i' ∈ (snocRun r l b).pieces x i' :=
    fun h => (H.pcs.conn _ ((active_iff H _).1 h)).2
  constructor
  · rintro ⟨i', h1, y, hy, hyB⟩
    refine Or.inr ⟨i', ⟨hlast, h1.2.1, y, ⟨piece_sub H i' hy, ?_⟩, subset_closure ?_⟩, h1⟩
    · refine closure_mono ?_ (hcl hyB)
      rintro w (hw | hw)
      · exact (hp _ hlast w).2 (Or.inl ⟨Fin.last m, rfl, by rw [sn_piece hb]; exact hw⟩)
      · obtain ⟨q, hq, hw⟩ := mem_iUnion₂.1 hw
        exact (hp _ hlast w).2 (Or.inr ⟨hl, q, hq, hw⟩)
    · exact (hp _ h1.2.1 y).2 (Or.inl ⟨i', rfl, hy⟩)
  · rintro (h1 | ⟨i', ⟨-, hi', y, ⟨-, hy1⟩, hy2⟩, h1⟩)
    · obtain ⟨i', h2, h3⟩ := ht_last H hb v
      exact ⟨i', sc_trans h1 h2, h3⟩
    have hcs : ∀ a : Fin n, IsClosed (⋃ i'', ⋃ (_ : ((snocRun r l b).s x i'').label = a), (snocRun r l b).pieces x i'') :=
      fun a => isClosed_iUnion_of_finite fun i'' => isClosed_iUnion_of_finite fun _ => H.pcs.closed i''
    have h2 : y ∈ (⋃ i'', ⋃ (_ : ((snocRun r l b).s x i'').label = l x), (snocRun r l b).pieces x i'') ∪
        Sn d.b.U (d.z (l x)) (r.γ x (l x)) v := by
      refine closure_minimal ?_ ((hcs _).union hB.1.isClosed) hy1
      intro w hw
      rcases (hp _ hlast w).1 hw with ⟨i'', h3, h4⟩ | ⟨-, q, hq, h4⟩
      · exact Or.inl (mem_iUnion₂.2 ⟨i'', h3.trans hl, h4⟩)
      · exact Or.inr (hA q hq h4)
    by_cases hil : ((snocRun r l b).s x i').label = l x
    · refine ⟨i', h1, _, hanch hi', ?_⟩
      show d.z ((snocRun r l b).s x i').label ∈ _
      rw [hil]; exact hB.2.2
    · have h3 : y ∈ ⋃ i'', ⋃ (_ : ((snocRun r l b).s x i'').label = ((snocRun r l b).s x i').label),
          (snocRun r l b).pieces x i'' := by
        refine closure_minimal ?_ (hcs _) hy2
        intro w hw
        rcases (hp _ hi' w).1 hw with ⟨i'', h3, h4⟩ | ⟨h3, -⟩
        · exact mem_iUnion₂.2 ⟨i'', h3, h4⟩
        · exact absurd h3 hil
      obtain ⟨i'', h4, h5⟩ := mem_iUnion₂.1 h3
      have h6 : (snocRun r l b).sameComponent x i' i'' := by
        have e : (snocRun r l b).anchor x i'' = (snocRun r l b).anchor x i' := congrArg d.z h4
        exact sc_of H (hanch hi') (e ▸ hanch ((active_iff H i'').2 ⟨y, h5⟩))
      rcases h2 with h2 | h2
      · obtain ⟨k, h7, h8⟩ := mem_iUnion₂.1 h2
        refine ⟨k, sc_trans (sc_trans h1 h6) (sc_of H h5 h8), _, hanch ((active_iff H k).2 ⟨y, h8⟩), ?_⟩
        show d.z ((snocRun r l b).s x k).label ∈ _
        rw [h7]; exact hB.2.2
      · exact ⟨i'', sc_trans h1 h6, y, h5, h2⟩

/-! ### The number of requests which are not joined to the last one -/

/-- The number of active requests which are not in the component of the last one. -/
def nn (r : SurveyRun d m Ω) (l : Ω → Fin n) (b : Ω → RayCut) (x : Ω) : ℕ :=
  (Finset.univ.filter fun i : Fin m => r.active x i ∧ ¬ (snocRun r l b).sameComponent x i.castSucc (Fin.last m)).card

/-- **At a contact the number drops.** -/
theorem nn_lt (H : Reg (snocRun r l b) x) (hb : b x = .cut tb) (hβ : β x = .cut v)
    (hv : Ray.live (around d.b.U (d.z (l x))) (r.γ x (l x)) v) (hbv : tb ≤ v)
    (h : ¬ Disjoint (Sn d.b.U (d.z (l x)) (r.γ x (l x)) v) (Oth (snocRun r l b) x)) : nn r l β x < nn r l b x := by
  obtain ⟨y, hy, hyO⟩ := not_disjoint_iff.1 h
  obtain ⟨i, hi, hyi⟩ := mem_iUnion₂.1 hyO
  have hlast : (snocRun r l b).active x (Fin.last m) := by rw [sn_active', hb]; simp
  have hne : i ≠ Fin.last m := fun e => by subst e; exact hi.2 ((sc_self H _).2 hlast)
  obtain ⟨j, rfl⟩ := Fin.exists_castSucc_eq.2 hne
  have hG := fun i => grow_iff H hb hβ hv hbv i (Fin.last m)
  refine Finset.card_lt_card (Finset.ssubset_iff_of_subset (fun i h => ?_) |>.2 ⟨j, ?_, ?_⟩)
  · rw [Finset.mem_filter] at h ⊢
    exact ⟨h.1, h.2.1, fun h1 => h.2.2 ((hG _).2 (Or.inl h1))⟩
  · exact Finset.mem_filter.2 ⟨Finset.mem_univ _, (sn_active j).1 hi.1, hi.2⟩
  · intro h1
    refine (Finset.mem_filter.1 h1).2.2 ((hG _).2 (Or.inr ⟨⟨_, (sc_self H _).2 hi.1, y, hyi, hy⟩, ht_last H hb v⟩))

end IGBlueprint.Lib.N30_4FinJoi
