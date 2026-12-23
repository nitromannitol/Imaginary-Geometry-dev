import IGBlueprint.Lib.N77_5FinPrdFlwCrv
import IGBlueprint.Lib.N77_5FinPrdFlwBig
import IGBlueprint.Lib.N77_5FinPrdCor

/-!
# 77.5, the law given the first path: the second path is cut at the two ends of the big lens

`piece_map`: the piece of the lift of `Y` in a lens, seen through the lens. `contact`: a place where `Y` meets `X` is a contact of the
lift of `Y` with the lift of `X` or with its next sheet. `big_cut`: the last visit of `Y` to the first end of the big lens is the entry
of its lift into the lens, the first visit to the second end is the exit. `cutStep`: hence the exterior part is the piece in the big lens.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped Real

namespace IGBlueprint.Lib.N77_5FinPrd.Flw

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N77_5FinPrd IGBlueprint.Lib.N29_5Fin
open IGBlueprint.Lib.N77_5Second (Span exists_span span_room between_span triple_of)

local notation "𝕀" => unitInterval

variable {a b : Passage} {A D X Y : Curve} {l : Lens} {p q : ℝ}

/-- **The piece in a lens, seen through the lens.** -/
theorem piece_map (hb : b.line) (hv : l.valid) (hx : l.crosses b.packedLine) (S : Span l b p q) :
    (l.traversal b.packedLine).map (lensMap l) = Curve.ofFun fun s => gg b (p + (q - p) * s) := by
  have hb' := pl' hb
  have htr : (b.packedLine.between l.entry l.exit).trace ⊆ closure l.room := by rw [hx.2.1]; exact inter_subset_right
  have hPk : (b.packedLine.between l.entry l.exit).trace ⊆ Pk := by
    rw [hx.2.1]; exact inter_subset_left.trans (line_sub (N77_5Tips.properLine_of_line hb))
  have hE : ContinuousOn expPacked Pk := by
    have h := N34_3.continuousOn_expPacked_gap univ
    rwa [image_univ] at h
  have hinv : ∀ x ∈ (b.packedLine.between l.entry l.exit).trace, l.chart (InverseOn l.chart (closure half) x) = x := fun x hx' => by
    obtain ⟨z, hz, rfl⟩ := hv.2.2.2.1.surjOn (htr hx')
    rw [N6_4Fin.inverseOn_eq hv.2.2.2.1.injOn hz]
  have hmap : MapsTo (InverseOn l.chart (closure half)) (b.packedLine.between l.entry l.exit).trace (closure half) := fun x hx' => by
    obtain ⟨z, hz, rfl⟩ := hv.2.2.2.1.surjOn (htr hx')
    rw [N6_4Fin.inverseOn_eq hv.2.2.2.1.injOn hz]; exact hz
  have hc1 := (N29_8Prop.continuousOn_inverse hv).mono htr
  have hc2 : ContinuousOn (lensMap l) (InverseOn l.chart (closure half) '' (b.packedLine.between l.entry l.exit).trace) := by
    refine hE.comp (hv.2.2.1.mono (image_subset_iff.2 hmap)) ?_
    rintro _ ⟨x, hx', rfl⟩
    rw [hinv x hx']; exact hPk hx'
  unfold Lens.traversal
  rw [N60_4Fin.map_comp hc1 hc2, N60_4Fin.map_congr (f := lensMap l ∘ InverseOn l.chart (closure half)) (g := expPacked) fun x hx' => congrArg expPacked (hinv x hx')]
  obtain ⟨φ, hφ⟩ := packed_par hb'
  have hI : Icc p q ⊆ 𝕀 := Icc_subset_Icc S.s0.1 S.t1.2
  rw [S.entry, S.exit, N29_8Prop.par_between_map hφ S.s0 S.t1 S.lt (hE.mono ?_)]
  · rfl
  · rintro _ ⟨u, hu, rfl⟩
    refine line_sub (N77_5Tips.properLine_of_line hb) ?_
    rw [packed_trace hb']
    exact ⟨_, ⟨u, hI hu, rfl⟩, rfl⟩

/-- **A contact of the second path with the first one is a contact of the lifts.** -/
theorem contact (h : orderedLifts a b (X, Y)) {u : ℝ} (hu : u ∈ Ioo (0:ℝ) 1) {z : ℂ} (hz : z ≠ 0) (e : gg b u = pt z) (hX : pt z ∈ X.trace) :
    ∃ v ∈ Ioo (0:ℝ) 1, gg a v = gg b u ∧ (lineArc a.pos v = lineArc b.pos u ∨ lineArc (a.translate 1).pos v = lineArc b.pos u) := by
  have ha := N77_5Tips.properLine_of_line h.1.1
  obtain ⟨s, hs⟩ := N77_5Tips.mem_trace_lift ha h.1.2 hz hX
  rw [gg_mid hu] at e
  obtain ⟨n, hn⟩ := deck_of_exp (hs.trans (OnePoint.coe_injective e).symm).symm
  have h1 := near_level ha (N77_5Tips.ordered_of h) (n := n) (w := b.pos (lt u)) ⟨s, hn.symm⟩ ⟨lt u, rfl⟩
  rcases h1 with ⟨r, hr⟩ | ⟨r, hr⟩
  · obtain ⟨v, hv, rfl⟩ := N29_5Fin.exists_lt r
    refine ⟨v, hv, ?_, .inl ?_⟩
    · rw [gg_mid hv, gg_mid hu, hr]
    · rw [lineArc_mid hv, lineArc_mid hu, hr]
  · obtain ⟨v, hv, rfl⟩ := N29_5Fin.exists_lt r
    refine ⟨v, hv, ?_, .inr ?_⟩
    · rw [← gg_next (Ioo_subset_Icc_self hv), gg_mid hv, gg_mid hu, hr]
    · rw [lineArc_mid hv, lineArc_mid hu, hr]

/-- **The two cuts of the second path.** -/
theorem big_cut (hd : Disjoint (innerFill A) (outerFill D)) (hh : Held A D X) (hl : BigLens A X l) (hn : Nice X Y l) :
    ∃ p q, Span l (relativeLift (heldLift X) Y) p q ∧ gg (relativeLift (heldLift X) Y) p = lensMap l (pt 0) ∧
      gg (relativeLift (heldLift X) Y) q = lensMap l pole ∧
      (∀ u ∈ 𝕀, gg (relativeLift (heldLift X) Y) u = lensMap l (pt 0) → u ≤ p) ∧
      ∀ u ∈ 𝕀, gg (relativeLift (heldLift X) Y) u = lensMap l pole → q ≤ u := by
  obtain ⟨h, hN⟩ := hn
  obtain ⟨hl, hA⟩ := hl
  obtain ⟨α, β, W⟩ := win_exists hd hh h.1
  have hcr := (N77_1Fin.clauses h).2.2.1 l hl
  have hc := N77_2Fin.core_of_ordered h
  unfold line at hN
  set a := heldLift X
  set b := relativeLift a Y
  have ha : a.line := h.1.1
  have hb : b.line := h.2.1.1
  obtain ⟨s, t, s', t', w⟩ := walls_exist ha hl
  obtain ⟨⟨b1, b2⟩, b3, b4⟩ := big_spans W h hl hA w
  obtain ⟨p, q, S⟩ := exists_span hl.1 hb hcr.1
  have hαβ := W.lt
  have es : lensMap l (pt 0) = gg a s := congrArg expPacked w.one.entry
  have et : lensMap l pole = gg a t := congrArg expPacked w.one.exit
  have ep : lensMap l (pt 0) = gg b p := congrArg expPacked S.entry
  have eq : lensMap l pole = gg b q := congrArg expPacked S.exit
  have hst : gg a s ≠ gg a t := fun e => (W.split s w.one.s0 t w.one.t1 w.one.lt e).elim
    (fun h => not_lt.2 (hαβ.trans b2).le h) fun h => not_lt.2 (b1.trans hαβ).le h
  -- inside the lens
  have hin : ∀ u ∈ Icc p q, (gg b u = lensMap l (pt 0) ∨ gg b u = lensMap l pole) → u = p ∨ u = q := by
    intro u hu he
    have hI : u ∈ 𝕀 := ⟨S.s0.1.trans hu.1, hu.2.trans S.t1.2⟩
    have hm : pt (lineArc b.pos u) ∈ (b.packedLine.between l.entry l.exit).trace := by
      rw [(between_span hb S).1]; exact ⟨_, ⟨u, hu, rfl⟩, rfl⟩
    have htr : (b.packedLine.between l.entry l.exit).trace ⊆ closure l.room := by rw [hcr.2.1]; exact inter_subset_right
    obtain ⟨z, hz, e⟩ := hl.1.2.2.2.1.surjOn (htr hm)
    have hz' : z ∈ (l.traversal b.packedLine).trace := by
      unfold Lens.traversal
      have hF : ContinuousOn (InverseOn l.chart (closure half) ∘ (b.packedLine.between l.entry l.exit).run) 𝕀 :=
        ((N29_8Prop.continuousOn_inverse hl.1).mono htr).comp (N5_2Fin.continuousOn_run _) fun r hr => ⟨r, hr, rfl⟩
      rw [show (b.packedLine.between l.entry l.exit).map (InverseOn l.chart (closure half)) = Curve.ofFun _ from rfl, N5_2.trace_ofFun hF, image_comp]
      exact ⟨_, hm, by rw [← e, N6_4Fin.inverseOn_eq hl.1.2.2.2.1.injOn hz]⟩
    have hlz : lensMap l z = gg b u := congrArg expPacked e
    rcases hN z hz' (by rw [hlz]; exact he) with rfl | rfl
    · exact .inl (N77_5Second.arc_inj hb hI S.s0 (by rw [← e]; exact S.entry))
    · exact .inr (N77_5Second.arc_inj hb hI S.t1 (by rw [← e]; exact S.exit))
  have hen : lineArc a.pos s = lineArc b.pos p := OnePoint.coe_injective (w.one.entry.symm.trans S.entry)
  have hen' : lineArc (a.translate 1).pos s' = lineArc b.pos p := OnePoint.coe_injective (w.two.entry.symm.trans S.entry)
  have hex : lineArc a.pos t = lineArc b.pos q := OnePoint.coe_injective (w.one.exit.symm.trans S.exit)
  have hex' : lineArc (a.translate 1).pos t' = lineArc b.pos q := OnePoint.coe_injective (w.two.exit.symm.trans S.exit)
  have hlo := fun {s s' t t' : ℝ} => contact_lt_iff (s := s) (s' := s') (t := t) (t' := t') hc.lf hc.lg hc.lo
  have hhi := fun {s s' t t' : ℝ} => contact_lt_iff (s := s) (s' := s') (t := t) (t' := t') hc.lg (N77_2Fin.proper_deck hc.lf 1) hc.hi
  refine ⟨p, q, S, ep.symm, eq.symm, fun u hu he => ?_, fun u hu he => ?_⟩
  · by_contra hpu
    rw [not_le] at hpu
    by_cases huq : u ≤ q
    · rcases hin u ⟨hpu.le, huq⟩ (.inl he) with rfl | rfl
      · exact lt_irrefl _ hpu
      · exact hst (by rw [← es, ← et, ← he, eq])
    rw [not_le] at huq
    have hs1 : s ∈ Ioo (0:ℝ) 1 ∨ s = 0 := (Icc_cases w.one.s0).elim .inr fun h => .inl (h.resolve_left fun h => by linarith [w.one.lt, w.one.t1.2])
    have hu0 : 0 < u := S.t1.1.trans_lt huq
    have hu1 : u ∈ Ioo (0:ℝ) 1 := by
      refine ⟨hu0, hu.2.lt_of_ne ?_⟩
      rintro rfl
      rw [gg_one, es] at he
      rcases hs1 with h1 | rfl
      · rw [gg_mid h1] at he; exact OnePoint.infty_ne_coe _ he
      · rw [gg_zero] at he; exact OnePoint.infty_ne_coe _ he
    have hX : gg b u ∈ X.trace := by rw [he]; exact (ends_mem h.1 hl).1
    rw [gg_mid hu1] at hX
    obtain ⟨v, hv, e1, e2⟩ := contact h hu1 (Complex.exp_ne_zero _) (gg_mid hu1) hX
    have hvα : v < α := by
      have e3 : gg a v = gg a s := by rw [e1, he, es]
      rcases lt_trichotomy v s with h1 | h1 | h1
      · exact h1.trans b1
      · exact h1 ▸ b1
      · exact (W.split s w.one.s0 v (Ioo_subset_Icc_self hv) h1 e3.symm).elim id fun h2 => absurd h2 (not_lt.2 (b1.trans hαβ).le)
    rcases e2 with e2 | e2
    · exact not_lt.2 huq.le ((hlo (Ioo_subset_Icc_self hv) hu w.one.t1 S.t1 e2 hex).1 (hvα.trans (hαβ.trans b2)))
    · exact not_lt.2 huq.le ((hhi hu (Ioo_subset_Icc_self hv) S.t1 w.two.t1 e2.symm hex'.symm).2 (hvα.trans (hαβ.trans b4)))
  · by_contra huq
    rw [not_le] at huq
    by_cases hpu : p ≤ u
    · rcases hin u ⟨hpu, huq.le⟩ (.inr he) with rfl | rfl
      · exact hst (by rw [← es, ← et, ← he, ep])
      · exact lt_irrefl _ huq
    rw [not_le] at hpu
    have ht1 : t ∈ Ioo (0:ℝ) 1 ∨ t = 1 :=
      (Icc_cases w.one.t1).elim (fun h => by linarith [w.one.lt, w.one.s0.1]) fun h => h.elim .inr .inl
    have hu1 : u ∈ Ioo (0:ℝ) 1 := by
      refine ⟨hu.1.lt_of_ne ?_, hpu.trans_le S.s0.2⟩
      rintro rfl
      rw [gg_zero, et] at he
      rcases ht1 with h1 | rfl
      · rw [gg_mid h1] at he; exact Complex.exp_ne_zero _ (OnePoint.coe_injective he).symm
      · rw [gg_one] at he; exact OnePoint.infty_ne_coe _ he.symm
    have hX : gg b u ∈ X.trace := by rw [he]; exact (ends_mem h.1 hl).2
    rw [gg_mid hu1] at hX
    obtain ⟨v, hv, e1, e2⟩ := contact h hu1 (Complex.exp_ne_zero _) (gg_mid hu1) hX
    have hvβ : β < v := by
      have e3 : gg a v = gg a t := by rw [e1, he, et]
      rcases lt_trichotomy v t with h1 | h1 | h1
      · exact (W.split v (Ioo_subset_Icc_self hv) t w.one.t1 h1 e3).elim (fun h2 => absurd h2 (not_lt.2 (hαβ.trans b2).le)) id
      · exact h1 ▸ b2
      · exact b2.trans h1
    rcases e2 with e2 | e2
    · exact not_lt.2 hpu.le ((hlo w.one.s0 S.s0 (Ioo_subset_Icc_self hv) hu hen e2).1 (b1.trans (hαβ.trans hvβ)))
    · exact not_lt.2 hpu.le ((hhi S.s0 w.two.s0 hu (Ioo_subset_Icc_self hv) hen'.symm e2.symm).2 (b3.trans (hαβ.trans hvβ)))

/-- **4. Cut.** -/
theorem cutStep : CutStep := by
  intro A D X Y l hd hh hl hn
  obtain ⟨p, q, S, e1, e2, h1, h2⟩ := big_cut hd hh hl hn
  have hb := hn.1.2.1
  rw [(cut_curve hb S.s0 S.t1 S.lt.le e1 e2 h1 h2).1]
  exact (piece_map hb.1 hl.1.1 ((N77_1Fin.clauses hn.1).2.2.1 l hl.1) S).symm

end IGBlueprint.Lib.N77_5FinPrd.Flw
