import IGBlueprint.Lib.N11_4SchDet
import IGBlueprint.Lib.N11_4SglSea
import IGBlueprint.Lib.N11_4ShhUnq
import IGBlueprint.Lib.N11_4SglStr

/-! # Node 11.4, the middle of a walk, `MarkStep`: a walk along the path of a cursor comes to this cursor

`exists_launch`: **if a nice pass goes along the path of a cursor of `Runs` with a ready word, then one of its own cursors has this path**. -/

set_option autoImplicit false
open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Classical

noncomputable section

namespace IGBlueprint.Lib.N11_4Shl
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N7_3Fin IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4Sdg IGBlueprint.Lib.N11_4Sgd IGBlueprint.Lib.N11_4Sda
open IGBlueprint.Lib.N11_4Sgl IGBlueprint.Lib.N11_4Sch
open IGBlueprint.Lib.StrongMarkov (segWord segChart)

variable {k : ℝ} {t : Side} {w : Wall} {h : HField} {n : ℕ} {φ : SphereMap}

/-- A beginning is read from the picture. -/
theorem prefix_unmap {f : SphereMap} (hf : ContinuousOn f (closure half)) (hi : InjOn f (closure half)) {c c' : Curve} (hc : c.trace ⊆ closure half)
    (hc' : c'.trace ⊆ closure half) (h : (c.map f).Prefix (c'.map f)) : c.Prefix c' := by
  have hg : ContinuousOn (InverseOn f (closure half)) (f '' closure half) := N14_1.continuousOn_inverseOn half_cpt hf hi
  have hL := half_cpt.image_of_continuousOn hf
  have key : ∀ a : Curve, a.trace ⊆ closure half → (a.map f).map (InverseOn f (closure half)) = a := fun a ha => by
    rw [N17_2Chart.map_map half_cpt hL ha hf (mapsTo_image f _) hg, N17_2Chart.map_congr (g := id) ha fun q hq => ?_]
    · exact N1_1.map_id a
    · have h1 := N14_1.inverseOn_spec (f := f) (K := closure half) ⟨q, hq, rfl⟩
      exact hi h1.1 hq h1.2
  rw [← key c hc, ← key c' hc']
  refine N11_1Rep.prefix_map h (hg.mono ?_)
  rw [(map_facts hc' hf).2.2]; exact image_mono hc'

theorem simple_pic {c : Curve} {f : SphereMap} (hs : c.Simple) (hc : c.trace ⊆ closure half) (hf : ContinuousOn f (closure half)) (hi : InjOn f (closure half)) :
    (c.map f).Simple := N6_4Fin.simple_map_on hs hc hf hi

/-- A common first part can be dropped. -/
theorem cancel_simple {p a b : Curve} (ha : p.finish = a.start) (hb : p.finish = b.start) (sa : a.Simple) (sb : b.Simple) (h : (p.join a).Prefix (p.join b)) :
    a.Prefix b := by
  obtain ⟨s, hs, e⟩ := N11_4Shh.drop ha sa h
  rw [N11_4Shh.after_nc hb ((N11_4Shh.simple_nt sb).mono (by rw [trace_join hb]; exact subset_union_right))] at e
  exact ⟨s, hs, e⟩

/-! ### The next cursor -/

theorem next_act (hd : (pc k t w h n).done = false) (hr : (pc k t w h n).w.ready) (hl : (sg k t w h n).life < ⊤) :
    pc k t w h (n + 1) = nextC k (pc k t w h n) (sg k t w h n) := by
  have e : pc k t w h (n + 1) = (pc k t w h n).step k t := cursor_succ (upPass k t w h) n
  rw [e]
  unfold Cursor.step
  rw [hd]
  simp only [Bool.false_eq_true, ite_false, hr, ite_true]
  unfold Cursor.activeStep
  simp only [hl.ne, ite_false]
  rfl

theorem next_conn (hd : (pc k t w h n).done = false) (hr : ¬(pc k t w h n).w.ready) :
    pc k t w h (n + 1) = (pc k t w h n).connect k t := by
  have e : pc k t w h (n + 1) = (pc k t w h n).step k t := cursor_succ (upPass k t w h) n
  rw [e]
  unfold Cursor.step
  rw [hd]
  simp only [Bool.false_eq_true, ite_false, hr]

/-- A way after a piece of the pass. -/
theorem way_step {c : Cursor} {q R : Curve} {Z Z' : SphereMap} (hT : Trav t c.chart c.past) (hq : Trav t Z q) (e : EqOn Z Z' (closure half)) (hR : Walk t R) :
    (c.past.join (q.map c.chart)).join (R.map (c.chart ∘ Z)) = c.past.join ((q.join (R.map Z')).map c.chart) := by
  have K : IsCompact (closure half) := isClosed_closure.isCompact
  have hl := link hq hR
  have m := map_facts hR.sub hq.emb.cont
  have sub : (R.map Z).trace ⊆ closure half := by rw [m.2.2]; rintro _ ⟨p, hp, rfl⟩; exact hq.emb.maps (hR.sub hp)
  have f1 := map_facts hq.walk.sub hT.emb.cont
  have f2 := map_facts sub hT.emb.cont
  rw [← N17_2Chart.map_congr hR.sub e, N8_2Fin.map_join' hl hq.walk.sub sub hT.emb.cont,
    ← N17_2Chart.map_map K K hR.sub hq.emb.cont hq.emb.maps hT.emb.cont]
  exact N8_2Fin.join_assoc' (link hT hq.walk) (by rw [f1.2.1, f2.1, hl])

/-- **The pass draws the way of `Rs`.** -/
theorem cover (hk : ordinary k) (hw : w.valid) (hN : Nice k t w h) {v v' : Word} {R : Curve} {ζ : SphereMap} (H : Rs k t v R ζ v') :
    ∀ n, (pc k t w h n).done = false → (pc k t w h n).w = v → ((pc k t w h n).past.join (R.map (pc k t w h n).chart)).Prefix (upPass k t w h).arc →
      ∃ m, (pc k t w h m).done = false ∧ (pc k t w h m).w.ready ∧ (pc k t w h m).past = (pc k t w h n).past.join (R.map (pc k t w h n).chart) := by
  induction H with
  | stop v hr =>
    intro n hd e _
    have S := hN.st hk hw hd
    refine ⟨n, hd, e ▸ hr, ?_⟩
    rw [map_const, ← S.trav.tip, N42_1Fin.join_const]
  | act v q R ζ v' hr hq hR ih =>
    intro n hd e hp
    subst e
    have S := hN.st hk hw hd
    have hF := hN.fit n hd hr
    have T := S.trav
    have WR := rs_walk hR
    set c := pc k t w h n with hc
    set a := sg k t w h n with ha
    -- both strokes begin the rest of the pass
    have p1 : (c.past.join (q.map c.chart)).Prefix (upPass k t w h).arc := by
      refine StrongMarkov.prefix_trans ?_ hp
      rw [← way_step (Z := segChart q) T hq.trav (fun _ _ => rfl) WR.1]
      refine N10_9Fin.prefix_join ?_
      have f1 := map_facts hq.trav.walk.sub T.emb.cont
      have f2 := map_facts WR.1.sub (T.emb.cont.comp hq.trav.emb.cont hq.trav.emb.maps)
      rw [N1_1.join_finish _ _ (link T hq.trav.walk), f1.2.1, f2.1, WR.1.start, hq.trav.tip]; rfl
    have p2 : (c.past.join (a.path.map c.chart)).Prefix (upPass k t w h).arc := by
      rw [← past_next hd hr]; exact past_arc hN hk hw _
    have lq := link T hq.trav.walk
    have la := link T hF.walk
    have sq : (q.map c.chart).Simple := simple_pic hq.simple hq.trav.walk.sub T.emb.cont T.emb.inj
    have sa : (a.path.map c.chart).Simple := simple_pic hF.simple hF.walk.sub T.emb.cont T.emb.inj
    have cmp : q.Prefix a.path ∨ a.path.Prefix q := by
      obtain ⟨s, hs, e1⟩ := p1
      obtain ⟨s', hs', e2⟩ := p2
      rcases le_total s s' with hl | hl
      · refine Or.inl (prefix_unmap T.emb.cont T.emb.inj hq.trav.walk.sub hF.walk.sub (cancel_simple lq la sq sa ?_))
        rw [← e1, ← e2]; exact N63_6Fin.part_part' _ hs' hs hl
      · refine Or.inr (prefix_unmap T.emb.cont T.emb.inj hF.walk.sub hq.trav.walk.sub (cancel_simple la lq sa sq ?_))
        rw [← e1, ← e2]; exact N63_6Fin.part_part' _ hs hs' hl
    have dq := hN.dead n hd hr
    have hlt : a.life < ⊤ := by
      refine lt_top_iff_ne_top.2 fun hl => ?_
      have hf := (end_pole hN hk hw hd hr).1 hl
      have h1 : q.Prefix a.path := by
        refine prefix_unmap T.emb.cont T.emb.inj hq.trav.walk.sub hF.walk.sub (cancel_simple lq la sq sa ?_)
        rw [← past_next hd hr, ← arc_top hN hk hw hd hr hl]; exact p1
      have h2 := dq ⟨prefix_sub h1 (finish_mem _), hq.fin⟩
      rw [mem_singleton_iff, hf] at h2
      obtain ⟨r, -, -, e⟩ := hq.fin
      rw [h2] at e; exact OnePoint.infty_ne_coe _ e
    have fa := dead_end hk S hF hlt
    obtain ⟨hs, e1, e2⟩ := strike_of hF hlt fa dq
    have eq : q = a.path := by
      rcases cmp with h1 | h1
      · exact strike_unique hq hs hF.simple h1 (N11_4Strokes.prefix_refl _)
      · exact strike_unique hq hs hq.simple (N11_4Strokes.prefix_refl _) h1
    have en := next_act hd hr hlt
    have hd' : (pc k t w h (n + 1)).done = false := by rw [en]; rfl
    have ew : (pc k t w h (n + 1)).w = segWord c.w q := by rw [en, eq]; exact e1
    have ep : (pc k t w h (n + 1)).past.join (R.map (pc k t w h (n + 1)).chart) = c.past.join ((q.join (R.map (segChart q))).map c.chart) := by
      rw [en, eq]
      exact way_step T (trav_congr hs.trav e2.symm) e2 WR.1
    obtain ⟨m, a1, a2, a3⟩ := ih (n + 1) hd' ew (by rw [ep]; exact hp)
    exact ⟨m, a1, a2, a3.trans ep⟩
  | conn v R ζ v' hr hE hR ih =>
    intro n hd e hp
    subst e
    have S := hN.st hk hw hd
    have WR := rs_walk hR
    set c := pc k t w h n with hc
    have T := (trav_translate (mark_pos hE)).1
    have en : pc k t w h (n + 1) = ⟨c.chart ∘ translate (nextMark c.w t : ℂ), c.w.atNewRoot k (nextMark c.w t),
        pullAdd hWin (fun z => z + (nextMark c.w t : ℂ)) (fun _ => 0) c.h, c.past.join ((linePiece 0 (nextMark c.w t)).map c.chart), false⟩ := by
      rw [next_conn hd hr]
      unfold Cursor.connect
      exact ite_eq_right hE
    have ep : (pc k t w h (n + 1)).past.join (R.map (pc k t w h (n + 1)).chart) =
        c.past.join (((linePiece 0 (nextMark c.w t)).join (R.map (translate (nextMark c.w t : ℂ)))).map c.chart) := by
      rw [en]
      exact way_step S.trav T (fun _ _ => rfl) WR.1
    obtain ⟨m, a1, a2, a3⟩ := ih (n + 1) (by rw [en]) (by rw [en]) (by rw [ep]; exact hp)
    exact ⟨m, a1, a2, a3.trans ep⟩

/-- Two cursors before a stroke have different paths. -/
theorem past_ne (hk : ordinary k) (hw : w.valid) (hN : Nice k t w h) {m : ℕ} (hd : (pc k t w h n).done = false) (hr : (pc k t w h n).w.ready) (hnm : n < m) :
    (pc k t w h n).past ≠ (pc k t w h m).past := fun e => by
  have S := (hN.st hk hw hd).trav
  have hF := hN.fit n hd hr
  have h1 := past_grow hN hk hw (show n + 1 ≤ m from hnm)
  rw [past_next hd hr, ← e] at h1
  exact N11_4Shh.no_back (link S hF.walk) (simple_pic hF.simple hF.walk.sub S.emb.cont S.emb.inj) h1

/-- The path of a live cursor is in the closed half-plane. -/
theorem past_sub (hk : ordinary k) (hw : w.valid) (hN : Nice k t w h) (n : ℕ) : (pc k t w h n).past.trace ⊆ closure half :=
  (prefix_sub (past_arc hN hk hw n)).trans (arc_sub hN hk hw)

theorem pic_ne (hk : ordinary k) (hw : w.valid) (hφ : Cht φ) (hN : Nice k t w h) {m : ℕ} (hd : (pc k t w h n).done = false) (hr : (pc k t w h n).w.ready)
    (hd' : (pc k t w h m).done = false) (hr' : (pc k t w h m).w.ready) (e : (pc k t w h n).past.map φ = (pc k t w h m).past.map φ) : n = m := by
  have cφ : ContinuousOn φ (closure half) := by obtain ⟨V, hV, -⟩ := hφ.ext; exact hV.2
  have e1 := map_inj_curve cφ hφ.inj (past_sub hk hw hN n) (past_sub hk hw hN m) e
  rcases lt_trichotomy n m with h1 | h1 | h1
  · exact absurd e1 (past_ne hk hw hN hd hr h1)
  · exact h1
  · exact absurd e1.symm (past_ne hk hw hN hd' hr' h1)

/-- **A nice pass which goes along the path of a cursor with a ready word comes to a cursor with this path.** -/
theorem exists_launch (hk : ordinary k) (hw : w.valid) (hφ : Cht φ) (hN : Nice k t w h) {c : Cursor} (H : N11_4Sdg.Runs k t w c) (hr : c.w.ready)
    (hp : (strokePath φ c).Prefix ((upPass k t w h).arc.map φ)) :
    ∃ m, (pc k t w h m).done = false ∧ (pc k t w h m).w.ready ∧ (pc k t w h m).past.map φ = strokePath φ c := by
  have cφ : ContinuousOn φ (closure half) := by obtain ⟨V, hV, -⟩ := hφ.ext; exact hV.2
  obtain ⟨h', S⟩ := runs_st hk hw H
  have hp' : c.past.Prefix (upPass k t w h).arc := prefix_unmap cφ hφ.inj S.trav.walk.sub (arc_sub hN hk hw) hp
  obtain ⟨ζ, R, -⟩ := past_rs hk hw H hr
  have e : (pc k t w h 0).past.join (c.past.map (pc k t w h 0).chart) = c.past := by
    show (Curve.const (pt 0)).join (c.past.map id) = c.past
    rw [N33_1Fin.map_id_curve]
    rcases S.trav.simple with s | e
    · rw [← S.trav.walk.start, const_join s]
    · rw [e]
      have := N42_1Fin.join_const (Curve.const (pt 0))
      rwa [show (Curve.const (pt 0)).finish = pt 0 from const_run _ ⟨zero_le_one, le_rfl⟩] at this
  obtain ⟨m, a1, a2, a3⟩ := cover hk hw hN R 0 rfl rfl (by rw [e]; exact hp')
  exact ⟨m, a1, a2, by rw [a3, e]; rfl⟩

end IGBlueprint.Lib.N11_4Shl
