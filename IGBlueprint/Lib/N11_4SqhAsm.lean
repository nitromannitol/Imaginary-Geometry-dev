import IGBlueprint.Lib.N11_4SqhReg

/-! # Node 11.4, the middle of a walk: `LocStepF`, `SealStepF` from the links

`KeepStep`: what is left of a chord after a part of the stroke. `LinkStep`: for each part of the stroke the old chord and the chord with the gate shut are linked.
`locStepF_of`, `sealStepF_of`: these two give the two steps. -/

set_option autoImplicit false
open Set Filter Topology

noncomputable section

namespace IGBlueprint.Lib.N11_4Sqh
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4Sdm IGBlueprint.Lib.N11_4Scw
open IGBlueprint.Lib.N11_4Sqc (Whole)

/-- What is left (`a`) of the chord `d`, with the rest `T` of the stroke. -/
structure Kept (d a : ChordData) (T : Set Sph) : Prop where
  ext : Extended a.f half a.region
  up : a.region ⊆ half
  sub : a.region ⊆ d.region
  thin : ∀ x y : ℝ, x < y → ∃ z ∈ Ioo x y, a.f (realPt z) ∉ T

/-- **What is left of a chord** after a part of the stroke. -/
def KeepStep : Prop := ∀ (d : ChordData) (σ : Curve), d.good → Run d σ →
  (∀ a, AfterPart d σ a → Kept d a ∅) ∧ ∀ a τ, CutAt d σ a τ → τ.trace ⊆ σ.trace ∧ Kept d a τ.trace

/-- **After each part of the stroke** the old chord and the chord with the gate shut are linked. -/
def LinkStep : Prop := ∀ (k : ℝ) (N : ℕ) (B δ : ℝ) (far : Bool) (g : ℂ → Sph) (E : Comparison 1), ordinary k → 0 < δ → Comparison.validW E N B δ → Shut far δ g E →
  ∀ σ, Run E.before.d σ → Disjoint σ.trace (g '' long) → Firm E.before.d σ →
    (∀ a, AfterPart E.before.d σ a → (g '' rect ⊆ a.region ∨ Disjoint (g '' rect) a.region) ∧
      ∃ b, AfterPart E.alt.d σ b ∧ ∃ ψ G M, Lk k g far E.alt.d.region a b ∅ ψ G M) ∧
    ∀ a τ, CutAt E.before.d σ a τ → (g '' rect ⊆ a.region ∨ Disjoint (g '' rect) a.region) ∧
      ∃ b, CutAt E.alt.d σ b τ ∧ ∃ ψ G M, Lk k g far E.alt.d.region a b τ.trace ψ G M

section
variable {k : ℝ} {g : ℂ → Sph} {far : Bool} {U U' : Region} {a b a' b' d : ChordData} {T T' : Set Sph} {ψ ψ' : SphereMap} {G M G' M' : ℂ → Sph} {c : Sph} {r : ℝ}

theorem rect_ne (g : ℂ → Sph) : (g '' rect).Nonempty := ⟨_, _, N11_4Scw.rCenter_rect, rfl⟩

/-- A chord is linked with itself. -/
theorem Lk.self (K : Kept d a T) (hg : Disjoint (g '' rect) a.region) : Lk k g far univ a a T id (fun _ => pole) (fun _ => pole) := by
  have hn : ¬ g '' rect ⊆ a.region := fun h => by
    obtain ⟨p, hp⟩ := rect_ne g
    exact disjoint_left.1 hg hp (h hp)
  have o : ∀ v : ℝ, Now id v v := fun v => ⟨rfl, fun N hN => by rwa [image_id]⟩
  exact ⟨K.ext, K.up, K.ext, K.up, continuousOn_id, injOn_id _, fun _ h => h, fun _ _ => rfl, rfl, (univ_inter _).symm,
    fun v => .inr ⟨fun h => absurd h hn, v, o v, Eventually.of_forall fun v' => ⟨v', o v'⟩⟩,
    fun v w x y h h' hl => by rwa [← rp_inj h, ← rp_inj h'], fun v x h _ _ => by rw [rp_inj h.1.1],
    fun v x h h1 h2 => absurd (rp_inj h.1.1 ▸ h2) h1, K.thin, fun h => absurd h hn⟩

theorem seen_of (hw : Whole g c r) (hg : g '' rect ⊆ a.region ∨ Disjoint (g '' rect) a.region) (hc : ContinuousOn g long) (hT : Disjoint T (g '' long)) :
    Seen g (interior (band (level c) r)) (seenOf (a.region \ T) c r) := by
  have hs : seenOf (a.region \ T) c r ⊆ (a.region \ T) ∩ band (level c) r := connectedComponentIn_subset _ _
  have hl : g '' rect ⊆ g '' long := image_mono N11_4Scw.rect_sub_long
  rcases hw with hw | hw
  · rcases hg with hg | hg
    · by_cases h : (g '' rect ∩ seenOf (a.region \ T) c r).Nonempty
      · obtain ⟨p, hp, hp'⟩ := h
        refine .inl ⟨?_, hw⟩
        have e : seenOf (a.region \ T) c r = connectedComponentIn ((a.region \ T) ∩ band (level c) r) p := connectedComponentIn_eq hp'
        rw [e]
        exact (rect_pre.image _ (hc.mono N11_4Scw.rect_sub_long)).subset_connectedComponentIn hp fun q hq =>
          ⟨⟨hg hq, fun h => disjoint_left.1 hT h (hl hq)⟩, interior_subset (hw (hl hq))⟩
      · exact .inr (disjoint_iff_inter_eq_empty.2 (not_nonempty_iff_eq_empty.1 h))
    · exact .inr (hg.mono_right fun p hp => (hs hp).1.1)
  · exact .inr ((hw.mono_left hl).mono_right fun p hp => (hs hp).2)

/-- **The transfer**, for one pair of links. -/
theorem core (L : Lk k g far U a b T ψ G M) (L' : Lk k g far U' a' b' T' ψ' G' M') (hT : IsClosed T) (hT' : IsClosed T')
    (same : seenOf (a.region \ T) c r = seenOf (a'.region \ T') c r) (hc : c ∈ seenOf (a.region \ T) c r) (hcU : c ∈ U) (hcU' : c ∈ U')
    (hconn : IsPreconnected (seenOf (a.region \ T) c r ∩ U)) (hU : seenOf (a.region \ T) c r ∩ U = seenOf (a.region \ T) c r ∩ U')
    (hs : Seen g (interior (band (level c) r)) (seenOf (a.region \ T) c r)) (hm : ∀ p ∈ closure (seenOf (a.region \ T) c r), p ∈ T ↔ p ∈ T')
    (rim : SameRim k c r (seenOf (a.region \ T) c r) a a') :
    c ∈ seenOf (b.region \ T) c r ∧ seenOf (b.region \ T) c r = seenOf (b'.region \ T') c r ∧ seenOf (b.region \ T) c r = seenOf (a.region \ T) c r ∩ U ∧
      SameRim k c r (seenOf (b.region \ T) c r) b b' ∧ (SameSide c r (seenOf (a.region \ T) c r) a a' → SameSide c r (seenOf (b.region \ T) c r) b b') := by
  have S : See (interior (band (level c) r)) a T (seenOf (a.region \ T) c r) := see_of hT
  have S' : See (interior (band (level c) r)) a' T' (seenOf (a.region \ T) c r) := by rw [same]; exact see_of hT'
  have e1 : seenOf (b.region \ T) c r = seenOf (a.region \ T) c r ∩ U := by
    rw [L.region, inter_sdiff_assoc]; exact seen_cut hconn hc hcU
  have e2 : seenOf (b'.region \ T') c r = seenOf (a.region \ T) c r ∩ U := by
    rw [L'.region, inter_sdiff_assoc, hU, same]
    exact seen_cut (by rw [← same, ← hU]; exact hconn) (same ▸ hc) hcU'
  rw [e1, e2]
  exact ⟨⟨hc, hcU⟩, rfl, rfl, ⟨rimH L L' S S' isOpen_interior hU hs hm rim.1, rimO L L' S S' hU hs rim.2⟩, fun h => sideS L L' S S' hU hs h⟩

theorem trace_cl (c : Curve) : IsClosed c.trace := (N19_2.isCompact_trace c).isClosed

end

variable (hK : KeepStep) (hL : LinkStep)
include hK hL

theorem locStepF_of : LocStepF := by
  intro k N B δ far g E E' hk hδ hv hv' hs hs' _ σ σ' hσ hσ' hd hd' hf hf' c hc hc' r hr hw tw
  obtain ⟨K1, K2⟩ := hK _ σ (good_of hv false) hσ
  obtain ⟨K1', K2'⟩ := hK _ σ' (good_of hv' false) hσ'
  obtain ⟨L1, L2⟩ := hL k N B δ far g E hk hδ hv hs σ hσ hd hf
  obtain ⟨L1', L2'⟩ := hL k N B δ far g E' hk hδ hv' hs' σ' hσ' hd' hf'
  cases tw with
  | rest a a' h h' mem same off off' rim =>
    obtain ⟨w, b, hb, ψ, G, M, L⟩ := L1 a h
    obtain ⟨w', b', hb', ψ', G', M', L'⟩ := L1' a' h'
    have hsn := seen_of (T := ∅) hw w hs.cuts.cont (empty_disjoint _)
    rw [← sdiff_empty (s := a.region)] at mem same off off' rim
    rw [← sdiff_empty (s := a'.region)] at same
    have hD : seenOf (a.region \ ∅) c r ⊆ E.before.d.region := fun p hp => (K1 a h).sub (connectedComponentIn_subset _ _ hp).1.1
    have hD' : seenOf (a.region \ ∅) c r ⊆ E'.before.d.region := fun p hp => (K1' a' h').sub (connectedComponentIn_subset _ _ (same ▸ hp)).1.1
    have hg := hsn.imp And.left id
    obtain ⟨r1, r2, r3, r4, -⟩ := core L L' isClosed_empty isClosed_empty same mem hc hc' (cap_conn hv hs seen_conn hD hg mem hc).1
      (cap_same hv hs hv' hs' seen_conn hD hD' hg mem hc hc') hsn (fun _ _ => Iff.rfl) rim
    have o : seenOf (b.region \ ∅) c r ⊆ seenOf (a.region \ ∅) c r := r3 ▸ inter_subset_left
    simp only [sdiff_empty] at r1 r2 r4 o off off'
    exact .rest b b' hb hb' r1 r2 (off.mono_left o) (off'.mono_left o) r4
  | strands a a' τ τ' h h' mem same rim side arcs =>
    obtain ⟨w, b, hb, ψ, G, M, L⟩ := L2 a τ h
    obtain ⟨w', b', hb', ψ', G', M', L'⟩ := L2' a' τ' h'
    have hsn := seen_of (T := τ.trace) hw w hs.cuts.cont (hd.mono_left (K2 a τ h).1)
    have hD : seenOf (a.region \ τ.trace) c r ⊆ E.before.d.region := fun p hp => (K2 a τ h).2.sub (connectedComponentIn_subset _ _ hp).1.1
    have hD' : seenOf (a.region \ τ.trace) c r ⊆ E'.before.d.region := fun p hp => (K2' a' τ' h').2.sub (connectedComponentIn_subset _ _ (same ▸ hp)).1.1
    have hg := hsn.imp And.left id
    obtain ⟨r1, r2, r3, r4, r5⟩ := core L L' (trace_cl _) (trace_cl _) same mem hc hc' (cap_conn hv hs seen_conn hD hg mem hc).1
      (cap_same hv hs hv' hs' seen_conn hD hD' hg mem hc hc') hsn (OrderedMatch.mem arcs) rim
    exact .strands b b' τ τ' hb hb' r1 r2 r4 (r5 side) (OrderedMatch.anti arcs (closure_mono (r3 ▸ inter_subset_left)))

theorem sealStepF_of : SealStepF := by
  intro k N B δ far g E d' hk hδ hv hd' hs hg' σ σ' hσ hσ' hd hf c hc r hr
  obtain ⟨K1, K2⟩ := hK _ σ (good_of hv false) hσ
  obtain ⟨K1', K2'⟩ := hK _ σ' hd' hσ'
  obtain ⟨L1, L2⟩ := hL k N B δ far g E hk hδ hv hs σ hσ hd hf
  have hl : Disjoint (g '' rect) d'.region := hg'.symm.mono_left (image_mono N11_4Scw.rect_sub_long)
  constructor
  · intro tw
    cases tw with
    | rest a a' h h' mem same off off' rim =>
      obtain ⟨w, b, hb, ψ, G, M, L⟩ := L1 a h
      have L' := Lk.self (k := k) (g := g) (far := far) (K1' a' h') (hl.mono_right (K1' a' h').sub)
      rw [← sdiff_empty (s := a.region)] at mem same off off' rim
      rw [← sdiff_empty (s := a'.region)] at same
      have hD : seenOf (a.region \ ∅) c r ⊆ E.before.d.region := fun p hp => (K1 a h).sub (connectedComponentIn_subset _ _ hp).1.1
      have hD' : seenOf (a.region \ ∅) c r ⊆ d'.region := fun p hp => (K1' a' h').sub (connectedComponentIn_subset _ _ (same ▸ hp)).1.1
      have hg : Disjoint (g '' rect) (seenOf (a.region \ ∅) c r) := hl.mono_right hD'
      have hin := (cap_conn hv hs seen_conn hD (.inr hg) mem hc).2 hg
      obtain ⟨r1, r2, r3, r4, -⟩ := core L L' isClosed_empty isClosed_empty same mem hc (mem_univ _) (cap_conn hv hs seen_conn hD (.inr hg) mem hc).1
        (by rw [inter_univ, inter_eq_left.2 hin]) (.inr hg) (fun _ _ => Iff.rfl) rim
      have o : seenOf (b.region \ ∅) c r ⊆ seenOf (a.region \ ∅) c r := r3 ▸ inter_subset_left
      simp only [sdiff_empty] at r1 r2 r4 o off off'
      exact .rest b a' hb h' r1 r2 (off.mono_left o) (off'.mono_left o) r4
    | strands a a' τ τ' h h' mem same rim side arcs =>
      obtain ⟨w, b, hb, ψ, G, M, L⟩ := L2 a τ h
      have L' := Lk.self (k := k) (g := g) (far := far) (K2' a' τ' h').2 (hl.mono_right (K2' a' τ' h').2.sub)
      have hD : seenOf (a.region \ τ.trace) c r ⊆ E.before.d.region := fun p hp => (K2 a τ h).2.sub (connectedComponentIn_subset _ _ hp).1.1
      have hD' : seenOf (a.region \ τ.trace) c r ⊆ d'.region := fun p hp => (K2' a' τ' h').2.sub (connectedComponentIn_subset _ _ (same ▸ hp)).1.1
      have hg : Disjoint (g '' rect) (seenOf (a.region \ τ.trace) c r) := hl.mono_right hD'
      have hin := (cap_conn hv hs seen_conn hD (.inr hg) mem hc).2 hg
      obtain ⟨r1, r2, r3, r4, r5⟩ := core L L' (trace_cl _) (trace_cl _) same mem hc (mem_univ _) (cap_conn hv hs seen_conn hD (.inr hg) mem hc).1
        (by rw [inter_univ, inter_eq_left.2 hin]) (.inr hg) (OrderedMatch.mem arcs) rim
      exact .strands b a' τ τ' hb h' r1 r2 r4 (r5 side) (OrderedMatch.anti arcs (closure_mono (r3 ▸ inter_subset_left)))
  · intro tw
    cases tw with
    | rest a' a h' h mem same off' off rim =>
      obtain ⟨w, b, hb, ψ, G, M, L⟩ := L1 a h
      have L' := Lk.self (k := k) (g := g) (far := far) (K1' a' h') (hl.mono_right (K1' a' h').sub)
      rw [← sdiff_empty (s := a'.region)] at mem same off off' rim
      rw [← sdiff_empty (s := a.region)] at same
      have hD : seenOf (a'.region \ ∅) c r ⊆ E.before.d.region := fun p hp => (K1 a h).sub (connectedComponentIn_subset _ _ (same ▸ hp)).1.1
      have hD' : seenOf (a'.region \ ∅) c r ⊆ d'.region := fun p hp => (K1' a' h').sub (connectedComponentIn_subset _ _ hp).1.1
      have hg : Disjoint (g '' rect) (seenOf (a'.region \ ∅) c r) := hl.mono_right hD'
      have hin := (cap_conn hv hs seen_conn hD (.inr hg) mem hc).2 hg
      obtain ⟨r1, r2, r3, r4, -⟩ := core L' L isClosed_empty isClosed_empty same mem (mem_univ _) hc (by rw [inter_univ]; exact seen_conn)
        (by rw [inter_univ, inter_eq_left.2 hin]) (.inr hg) (fun _ _ => Iff.rfl) rim
      have o : seenOf (a'.region \ ∅) c r ⊆ seenOf (a'.region \ ∅) c r := Subset.rfl
      simp only [sdiff_empty] at r1 r2 r4 off off'
      exact .rest a' b h' hb r1 r2 off' off r4
    | strands a' a τ' τ h' h mem same rim side arcs =>
      obtain ⟨w, b, hb, ψ, G, M, L⟩ := L2 a τ h
      have L' := Lk.self (k := k) (g := g) (far := far) (K2' a' τ' h').2 (hl.mono_right (K2' a' τ' h').2.sub)
      have hD : seenOf (a'.region \ τ'.trace) c r ⊆ E.before.d.region := fun p hp => (K2 a τ h).2.sub (connectedComponentIn_subset _ _ (same ▸ hp)).1.1
      have hD' : seenOf (a'.region \ τ'.trace) c r ⊆ d'.region := fun p hp => (K2' a' τ' h').2.sub (connectedComponentIn_subset _ _ hp).1.1
      have hg : Disjoint (g '' rect) (seenOf (a'.region \ τ'.trace) c r) := hl.mono_right hD'
      have hin := (cap_conn hv hs seen_conn hD (.inr hg) mem hc).2 hg
      obtain ⟨r1, r2, r3, r4, r5⟩ := core L' L (trace_cl _) (trace_cl _) same mem (mem_univ _) hc (by rw [inter_univ]; exact seen_conn)
        (by rw [inter_univ, inter_eq_left.2 hin]) (.inr hg) (OrderedMatch.mem arcs) rim
      exact .strands a' b τ' τ h' hb r1 r2 r4 (r5 side) arcs

end IGBlueprint.Lib.N11_4Sqh
