import IGBlueprint.Lib.N77_5FinPrdFlwClk
import IGBlueprint.Lib.N77_5FinPrdFlwBig
import IGBlueprint.Lib.N77_2FinNlw

/-!
# 77.5, the law given the first path: the ends of the big lens

`stub_inner`, `stub_outer`: the stubs are the pieces of the lift before `α` and after `β`. `inner_same`, `outer_same`: on them the lifts
of two held paths are the same line on another clock, after a shift of the sheet. The entry of the big lens is the last contact of the
lift with its next sheet before `α`, the exit the first one after `β` (`entry_same`, `exit_same`), so they are the same: `endStep`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped Real

namespace IGBlueprint.Lib.N77_5FinPrd.Flw

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N77_5FinPrd IGBlueprint.Lib.N29_5Fin
open IGBlueprint.Lib.N77_5Second (Span exists_span between_span triple_of arc_mid mem_closure_packed line_translate arc_inj openTrace_closure)

local notation "𝕀" => unitInterval

variable {a b a' b' : Passage} {A D X Y X' Y' : Curve} {l l' : Lens} {α β α' β' s t s' t' p q p' q' : ℝ}

theorem gg_deck (n : ℤ) {u : ℝ} (hu : u ∈ 𝕀) : gg (a.translate n) u = gg a u := by
  rcases Icc_cases hu with rfl | rfl | h
  · rw [gg_zero, gg_zero]
  · rw [gg_one, gg_one]
  · rw [gg_mid h, gg_mid h]
    exact congrArg pt (N77_5Tips.exp_deck n _)

theorem Win.deck (W : Win A D X a α β) (n : ℤ) : Win A D X (a.translate n) α β where
  lifts := N77_2Fin.trans_lifts W.lifts n
  hα := W.hα
  hβ := W.hβ
  lt := W.lt
  tipA := by rw [gg_deck n (Ioo_subset_Icc_self W.hα)]; exact W.tipA
  tipD := by rw [gg_deck n (Ioo_subset_Icc_self W.hβ)]; exact W.tipD
  inner u hu := by rw [gg_deck n hu]; exact W.inner u hu
  outer u hu := by rw [gg_deck n hu]; exact W.outer u hu
  split u hu v hv := by rw [gg_deck n hu, gg_deck n hv]; exact W.split u hu v hv

theorem Win.uniqA (W : Win A D X a α β) {u : ℝ} (hu : u ∈ 𝕀) (e : gg a u = A.finish) : u = α := by
  have hαI : α ∈ 𝕀 := Ioo_subset_Icc_self W.hα
  rw [← W.tipA] at e
  rcases lt_trichotomy u α with h | h | h
  · exact (W.split u hu α hαI h e).elim (fun h => absurd h (lt_irrefl _)) fun h2 => absurd (h2.trans h) (not_lt.2 W.lt.le)
  · exact h
  · exact (W.split α hαI u hu h e.symm).elim (fun h2 => absurd h2 (not_lt.2 h.le)) fun h2 => absurd h2 (not_lt.2 W.lt.le)

theorem Win.uniqD (W : Win A D X a α β) {u : ℝ} (hu : u ∈ 𝕀) (e : gg a u = D.start) : u = β := by
  have hβI : β ∈ 𝕀 := Ioo_subset_Icc_self W.hβ
  rw [← W.tipD] at e
  rcases lt_trichotomy u β with h | h | h
  · exact (W.split u hu β hβI h e).elim (fun h2 => absurd h2 (not_lt.2 W.lt.le)) fun h2 => absurd h2 (not_lt.2 h.le)
  · exact h
  · exact (W.split β hβI u hu h e.symm).elim (fun h2 => absurd (W.lt.trans h) (not_lt.2 h2.le)) fun h => absurd h (lt_irrefl _)

/-- The inner stub is the piece before `α`. -/
theorem stub_inner (W : Win A D X a α β) (hA : A.Prefix X) : A = piece a 0 α := by
  obtain ⟨r, hr, e⟩ := hA
  obtain ⟨σ, c, m, z0, z1, mp, sj, k⟩ := clock W.lifts
  obtain ⟨u, hu, rfl⟩ := sj hr
  have hs : Icc 0 u ⊆ 𝕀 := Icc_subset_Icc le_rfl hu.2
  have h1 := N47_2Fin.part_of hu.1 (c.mono hs) (m.monotoneOn.mono hs) fun t ht => k t (hs ht)
  rw [z0, e] at h1
  have h2 : gg a u = A.finish := by rw [← k u hu, ← e, N31_6.finish_part]
  rw [← W.uniqA hu h2]
  exact h1

/-- The outer stub is the piece after `β`. -/
theorem stub_outer (W : Win A D X a α β) (hD : D.rev.Prefix X.rev) : D = piece a β 1 := by
  obtain ⟨r, hr, e⟩ := hD
  obtain ⟨G, hG, hGv⟩ := gg_raw W.lifts
  have hXr : X.rev = Curve.ofRaw (N17_2Rev.revRaw G) := by rw [hG, N17_2Rev.rev_ofRaw]
  have hv : ∀ u : 𝕀, N17_2Rev.revRaw G u = gg a (1 - u) := fun u => by rw [N17_2Rev.revRaw_apply, hGv]; rfl
  obtain ⟨E, h1, h2, h3, h4, h5⟩ := N30_1RawClock.exists_raw_clock (p := N17_2Rev.revRaw G) fun u v huv => by
    by_contra hn
    push Not at hn
    have huv' : (u:ℝ) < v := huv
    obtain ⟨x, hx, hne⟩ := gg_move W.lifts (u := 1 - v) (v := 1 - u) (by linarith [v.2.2]) (by linarith [u.2.1]) (by linarith)
    have k1 := hn ⟨1 - x, by linarith [hx.2, u.2.1], by linarith [hx.1, v.2.2]⟩ ⟨by show (u:ℝ) ≤ 1 - x; linarith [hx.2], by show 1 - x ≤ (v:ℝ); linarith [hx.1]⟩
    have k2 := hn v ⟨huv.le, le_rfl⟩
    rw [hv, hv] at k1 k2
    refine hne ?_
    rw [k2, ← k1]; congr 1; show x = 1 - (1 - x); ring
  let z : 𝕀 := E.symm ⟨r, hr⟩
  have hz : (E z : ℝ) = r := congrArg Subtype.val (E.apply_symm_apply ⟨r, hr⟩)
  have he : ∀ u (hu : u ∈ 𝕀), projIcc 0 1 zero_le_one u = ⟨u, hu⟩ := fun u hu => projIcc_of_mem _ hu
  have hs : Icc 0 (z:ℝ) ⊆ 𝕀 := Icc_subset_Icc le_rfl z.2.2
  have k := N47_2Fin.part_of (d := X.rev) (G := fun t => gg a (1 - t)) (σ := fun u => E (projIcc 0 1 zero_le_one u)) (a := 0) (b := z) z.2.1
    (by fun_prop) (fun u hu v hv huv => h1.monotone (monotone_projIcc _ huv)) fun u hu => by
      rw [he u (hs hu), hXr, h5, hv]
  have q0 : ((E (projIcc 0 1 zero_le_one (0:ℝ)) : 𝕀) : ℝ) = 0 := by rw [he 0 ⟨le_rfl, zero_le_one⟩]; exact congrArg Subtype.val h3
  have q1 : ((E (projIcc 0 1 zero_le_one (z:ℝ)) : 𝕀) : ℝ) = r := by rw [he z z.2]; exact hz
  rw [q0, q1, e] at k
  have hc : Continuous fun s : 𝕀 => gg a (1 - (0 + ((z:ℝ) - 0) * s)) := by
    refine (gg_cont W.lifts).comp_continuous (by fun_prop) fun s => ?_
    have h6 := aff_mem le_rfl z.2.1 z.2.2 s.2
    exact ⟨by linarith [h6.2], by linarith [h6.1]⟩
  have k' : D.rev = Curve.ofRaw ⟨_, hc⟩ := k.trans (N1_2.ofFun_eq_ofRaw fun s => rfl)
  have hDD : D = piece a (1 - z) 1 := by
    rw [← N14_1.rev_rev_curve D, k', N17_2Rev.rev_ofRaw]
    refine (N1_2.ofFun_eq_ofRaw fun s => ?_).symm
    rw [N17_2Rev.revRaw_apply]
    show gg a (1 - (0 + ((z:ℝ) - 0) * (1 - s))) = gg a (1 - z + (1 - (1 - z)) * s)
    congr 1; ring
  have hzI : 1 - (z:ℝ) ∈ 𝕀 := ⟨by linarith [z.2.2], by linarith [z.2.1]⟩
  have h7 : gg a (1 - z) = D.start := by
    rw [← N31_6.finish_rev, ← e, N31_6.finish_part, ← hz, hXr, h5, hv]
  rw [W.uniqD hzI h7] at hDD
  exact hDD

theorem inner_same (W : Win A D X a α β) (W' : Win A D X' a' α' β') (hA : A.Prefix X) (hA' : A.Prefix X') :
    ∃ (n : ℤ) (κ : ℝ → ℝ), Same (a.translate n) a' κ 0 α 0 α' :=
  same_of W.lifts W'.lifts le_rfl W.hα.1 W.hα.2.le le_rfl W'.hα.1 W'.hα.2.le ((stub_inner W hA).symm.trans (stub_inner W' hA'))

theorem outer_same (W : Win A D X a α β) (W' : Win A D X' a' α' β') (hD : D.rev.Prefix X.rev) (hD' : D.rev.Prefix X'.rev) :
    ∃ (n : ℤ) (κ : ℝ → ℝ), Same (a.translate n) a' κ β 1 β' 1 :=
  same_of W.lifts W'.lifts W.hβ.1.le W.hβ.2 le_rfl W'.hβ.1.le W'.hβ.2 le_rfl ((stub_outer W hD).symm.trans (stub_outer W' hD'))

/-- The next sheets agree in the same way. -/
theorem Same.next {κ : ℝ → ℝ} {u₀ u₁ v₀ v₁ : ℝ} (S : Same a a' κ u₀ u₁ v₀ v₁) (h0 : 0 ≤ u₀) (h1 : u₁ ≤ 1) (k0 : 0 ≤ v₀) (k1 : v₁ ≤ 1) {u : ℝ}
    (hu : u ∈ Icc u₀ u₁) : lineArc (a'.translate 1).pos (κ u) = lineArc (a.translate 1).pos u := by
  have hk := S.maps hu
  have e := S.arc u hu
  rcases gg_type (a := a) (a' := a') ⟨h0.trans hu.1, hu.2.trans h1⟩ ⟨k0.trans hk.1, hk.2.trans k1⟩ (by unfold gg; rw [e]) with h | h | h
  · rw [h.2, h.1, lineArc_zero, lineArc_zero]
  · rw [h.2, h.1, lineArc_one, lineArc_one]
  · rw [lineArc_mid h.2, lineArc_mid h.1] at e ⊢
    exact congrArg (fun w => pk (N36_2Fin.dH 1 w)) (pk_injective e)

/-- The open wall of a lens does not meet the other line. -/
theorem no_inside (h : orderedLifts a b (X, Y)) (hl : l.incident a (a.translate 1)) (w : Walls a l s t s' t') {x u : ℝ} (hx : x ∈ Ioo s t)
    (hu : u ∈ 𝕀) : lineArc a.pos x ≠ lineArc (a.translate 1).pos u := by
  intro e
  have ha := h.1.1
  have hxI : x ∈ Ioo (0 : ℝ) 1 := ⟨w.one.s0.1.trans_lt hx.1, hx.2.trans_le w.one.t1.2⟩
  have hcl : pt (lineArc a.pos x) ∈ closure l.room := by
    have h1 : (a.packedLine.between l.entry l.exit).openTrace ⊆ closure l.room := by rw [hl.2.2.2.2.1]; exact openTrace_closure hl.1 _
    refine h1 ?_
    rw [(between_span ha w.one).2]
    exact ⟨_, ⟨x, hx, rfl⟩, rfl⟩
  have huI : u ∈ Ioo (0:ℝ) 1 := mem_Ioo_of_Diam hu (e ▸ lineArc_mem hxI)
  rw [lineArc_mid hxI, lineArc_mid huI] at e
  rw [arc_mid hxI] at hcl
  have h1 := N34_4.pinch_is_end l a _ ha (line_translate ha 1) hl (triple_of h).2.1 (a.pos (lt x)) (mem_closure_packed.1 hcl) ⟨_, rfl⟩
    ⟨lt u, (pk_injective e).symm⟩
  rw [← arc_mid hxI] at h1
  rcases h1 with h1 | h1
  · rw [w.one.entry] at h1; exact hx.1.ne' (arc_inj ha (Ioo_subset_Icc_self hxI) w.one.s0 h1)
  · rw [w.one.exit] at h1; exact hx.2.ne (arc_inj ha (Ioo_subset_Icc_self hxI) w.one.t1 h1)

/-- **The entry of the big lens is seen on the inner stub.** -/
theorem entry_same {u v u' v' : ℝ} {κ : ℝ → ℝ} (h : orderedLifts a b (X, Y)) (h' : orderedLifts a' b' (X', Y')) (hl : l.incident a (a.translate 1))
    (hl' : l'.incident a' (a'.translate 1)) (hα : α ≤ 1) (hα' : α' ≤ 1) (w : Walls a l s t s' t') (w' : Walls a' l' u v u' v')
    (h1 : s < α ∧ s' < α ∧ α < t) (h2 : u < α' ∧ u' < α' ∧ α' < v) (S : Same a a' κ 0 α 0 α') : κ s = u := by
  have ms : s ∈ Icc 0 α := ⟨w.one.s0.1, h1.1.le⟩
  have ms' : s' ∈ Icc 0 α := ⟨w.two.s0.1, h1.2.1.le⟩
  have hα0 : 0 ≤ α := ms.1.trans ms.2
  have hα0' : 0 ≤ α' := w'.one.s0.1.trans h2.1.le
  have mα : α ∈ Icc 0 α := ⟨hα0, le_rfl⟩
  refine le_antisymm ?_ ?_
  · by_contra hn
    rw [not_le] at hn
    have k1 : κ s < v := (S.mono ms mα h1.1).trans (S.last ▸ h2.2.2)
    refine no_inside h' hl' w' ⟨hn, k1⟩ (u := κ s') ⟨(S.maps ms').1, (S.maps ms').2.trans hα'⟩ ?_
    rw [S.arc s ms, S.next le_rfl hα le_rfl hα' ms']
    exact OnePoint.coe_injective w.entry
  · obtain ⟨r, hr, e⟩ := S.surj (show u ∈ Icc 0 α' from ⟨w'.one.s0.1, h2.1.le⟩)
    obtain ⟨r', hr', e'⟩ := S.surj (show u' ∈ Icc 0 α' from ⟨w'.two.s0.1, h2.2.1.le⟩)
    rw [← e]
    refine S.mono.monotoneOn hr ms ?_
    by_contra hn
    rw [not_le] at hn
    refine no_inside h hl w ⟨hn, hr.2.trans_lt h1.2.2⟩ (u := r') ⟨hr'.1, hr'.2.trans hα⟩ ?_
    rw [← S.arc r hr, ← S.next le_rfl hα le_rfl hα' hr', e, e']
    exact OnePoint.coe_injective w'.entry

/-- **The exit of the big lens is seen on the outer stub.** -/
theorem exit_same {u v u' v' : ℝ} {κ : ℝ → ℝ} (h : orderedLifts a b (X, Y)) (h' : orderedLifts a' b' (X', Y')) (hl : l.incident a (a.translate 1))
    (hl' : l'.incident a' (a'.translate 1)) (hβ : 0 ≤ β) (hβ' : 0 ≤ β') (w : Walls a l s t s' t') (w' : Walls a' l' u v u' v')
    (h1 : β < t ∧ β < t' ∧ s < β) (h2 : β' < v ∧ β' < v' ∧ u < β') (S : Same a a' κ β 1 β' 1) : κ t = v := by
  have ms : t ∈ Icc β 1 := ⟨h1.1.le, w.one.t1.2⟩
  have ms' : t' ∈ Icc β 1 := ⟨h1.2.1.le, w.two.t1.2⟩
  have mβ : β ∈ Icc β 1 := ⟨le_rfl, ms.1.trans ms.2⟩
  refine le_antisymm ?_ ?_
  · obtain ⟨r, hr, e⟩ := S.surj (show v ∈ Icc β' 1 from ⟨h2.1.le, w'.one.t1.2⟩)
    obtain ⟨r', hr', e'⟩ := S.surj (show v' ∈ Icc β' 1 from ⟨h2.2.1.le, w'.two.t1.2⟩)
    rw [← e]
    refine S.mono.monotoneOn ms hr ?_
    by_contra hn
    rw [not_le] at hn
    refine no_inside h hl w ⟨h1.2.2.trans_le hr.1, hn⟩ (u := r') ⟨hβ.trans hr'.1, hr'.2⟩ ?_
    rw [← S.arc r hr, ← S.next hβ le_rfl hβ' le_rfl hr', e, e']
    exact OnePoint.coe_injective w'.exit
  · by_contra hn
    rw [not_le] at hn
    have k1 : u < κ t := h2.2.2.trans (S.first ▸ S.mono mβ ms h1.1)
    refine no_inside h' hl' w' ⟨k1, hn⟩ (u := κ t') ⟨hβ'.trans (S.maps ms').1, (S.maps ms').2⟩ ?_
    rw [S.arc t ms, S.next hβ le_rfl hβ' le_rfl ms']
    exact OnePoint.coe_injective w.exit

end IGBlueprint.Lib.N77_5FinPrd.Flw
