import IGBlueprint.Lib.N11_4SgdTop
import IGBlueprint.Lib.N42_1FinOrder

/-! # Node 11.4, the middle of a walk: the path determines the cursor at the start of a stroke

`Rs k t w R ζ w'`: from a cursor with the word `w` the pass draws the path `R` by whole strokes and ways along the wall, up to a cursor with the ready word
`w'`; `ζ` is its chart, seen from the first cursor. As `N11_4Sgd.Rest`, without a stroke under way. `launch_det`: **two cursors of `Runs` with ready
words and the same path have the same word and chart**. -/

set_option autoImplicit false
open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Classical

noncomputable section

namespace IGBlueprint.Lib.N11_4Sch
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N7_3Fin IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4Sdg IGBlueprint.Lib.N11_4Sgd IGBlueprint.Lib.N11_4Sda
open IGBlueprint.Lib.StrongMarkov (segWord segChart)

variable {k : ℝ} {t : Side} {w w' w₁ w₂ : Word} {u : Wall} {q R R' P : Curve} {f ζ ζ₁ ζ₂ φ : SphereMap} {c c' : Cursor}

/-- The way of a pass up to the start of a stroke. -/
inductive Rs (k : ℝ) (t : Side) : Word → Curve → SphereMap → Word → Prop
  | stop (w : Word) : w.ready → Rs k t w (Curve.const (pt 0)) id w
  | act (w : Word) (q R : Curve) (ζ : SphereMap) (w' : Word) : w.ready → Strike t w q → Rs k t (segWord w q) R ζ w' →
      Rs k t w (q.join (R.map (segChart q))) (segChart q ∘ ζ) w'
  | conn (w : Word) (R : Curve) (ζ : SphereMap) (w' : Word) : ¬w.ready → w.sites t ∩ t.ray ≠ ∅ →
      Rs k t (w.atNewRoot k (nextMark w t)) R ζ w' →
      Rs k t w ((linePiece 0 (nextMark w t)).join (R.map (translate (nextMark w t : ℂ)))) (translate (nextMark w t : ℂ) ∘ ζ) w'

/-- A walk which is a point or simple. -/
def Wk (t : Side) (R : Curve) : Prop := Walk t R ∧ (R.Simple ∨ R = Curve.const (pt 0))

theorem const_run (q : Sph) {s : ℝ} (hs : s ∈ unitInterval) : (Curve.const q).run s = q := by
  have := mem_image_of_mem (Curve.const q).run hs
  rwa [show (Curve.const q).run '' unitInterval = {q} from DefectA06.trace_const q] at this

theorem const_start (q : Sph) : (Curve.const q).start = q := const_run q ⟨le_rfl, zero_le_one⟩

theorem const_ns (q : Sph) : ¬(Curve.const q).Simple := fun h =>
  zero_ne_one (h ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ ((const_run q ⟨le_rfl, zero_le_one⟩).trans (const_run q ⟨zero_le_one, le_rfl⟩).symm))

theorem wk_const (t : Side) : Wk t (Curve.const (pt 0)) := by
  refine ⟨⟨const_start _, ?_, ?_⟩, Or.inr rfl⟩
  · rw [DefectA06.trace_const]; rintro _ rfl; rw [← realPt_zero]; exact realPt_mem 0
  · rw [DefectA06.trace_const, disjoint_singleton_left]
    rintro ⟨r, hr, h⟩
    rw [← realPt_zero] at h
    have := realPt_inj h
    subst this
    exact absurd hr (by cases t <;> simp [Side.opp, Side.ray])

theorem map_const (f : SphereMap) (q : Sph) : (Curve.const q).map f = Curve.const (f q) :=
  N10_10Fin.map_const fun p hp => by rw [DefectA06.trace_const] at hp; rw [hp]

theorem link' (h : Trav t f P) (hR : Wk t R) : P.finish = (R.map f).start := link h hR.1

/-- One piece more. -/
theorem wk_ext (h : Trav t f P) (sP : P.Simple) (hR : Wk t R) : Walk t (P.join (R.map f)) ∧ (P.join (R.map f)).Simple := by
  rcases hR.2 with s | rfl
  · have e := h.ext hR.1 s; exact ⟨e.2.1, e.1⟩
  · rw [map_const, ← h.tip, N42_1Fin.join_const]; exact ⟨h.walk, sP⟩

theorem rs_walk (h : Rs k t w R ζ w₁) : Wk t R := by
  induction h with
  | stop w _ => exact wk_const t
  | act w q R ζ w' _ hq _ ih => have h := wk_ext hq.trav hq.simple ih; exact ⟨h.1, Or.inl h.2⟩
  | conn w R ζ w' _ hE _ ih => have T := trav_translate (mark_pos hE); have h := wk_ext T.1 T.2.1 ih; exact ⟨h.1, Or.inl h.2⟩

theorem wk_inj (hc : ContinuousOn f (closure half)) (hi : InjOn f (closure half)) (hR : Wk t R) (hR' : Wk t R') (h : R.map f = R'.map f) : R = R' := by
  have e : f '' R.trace = f '' R'.trace := by rw [← (map_facts hR.1.sub hc).2.2, ← (map_facts hR'.1.sub hc).2.2, h]
  have e' := (hi.image_eq_image_iff hR.1.sub hR'.1.sub).1 e
  have pt_of : ∀ {R : Curve}, R.Simple → R.trace ≠ {pt 0} := fun {R} s e => by
    have h1 : ∀ r ∈ unitInterval, R.run r = pt 0 := fun r hr => (e ▸ mem_image_of_mem R.run hr : R.run r ∈ ({pt 0} : Set Sph))
    exact zero_ne_one (s ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ ((h1 0 ⟨le_rfl, zero_le_one⟩).trans (h1 1 ⟨zero_le_one, le_rfl⟩).symm))
  rcases hR.2 with s | rfl <;> rcases hR'.2 with s' | rfl
  · exact map_inj hc hi hR.1 hR'.1 s s' h
  · rw [DefectA06.trace_const] at e'; exact absurd e' (pt_of s)
  · rw [DefectA06.trace_const] at e'; exact absurd e'.symm (pt_of s')
  · rfl

theorem wk_cancel (h : Trav t f P) (sP : P.Simple) (hR : Wk t R) (hR' : Wk t R') (e : P.join (R.map f) = P.join (R'.map f)) : R = R' := by
  have h1 := N10_7.after_join_simple (link' h hR) (Or.inr sP) (Or.inr (wk_ext h sP hR).2)
  have h2 := N10_7.after_join_simple (link' h hR') (Or.inr sP) (Or.inr (wk_ext h sP hR').2)
  exact wk_inj h.emb.cont h.emb.inj hR hR' (h1.symm.trans ((congrArg (fun c => Curve.after c P) e).trans h2))

/-- **The path determines chart and word.** -/
theorem rs_det (h : Rs k t w R ζ₁ w₁) : ∀ {R' : Curve} {ζ₂ : SphereMap} {w₂ : Word}, Rs k t w R' ζ₂ w₂ → R = R' → ζ₁ = ζ₂ ∧ w₁ = w₂ := by
  induction h with
  | stop w hr =>
    intro R' ζ₂ w₂ h' e
    cases h' with
    | stop => exact ⟨rfl, rfl⟩
    | act => rename_i _ hq h2; exact absurd (e ▸ (wk_ext hq.trav hq.simple (rs_walk h2)).2) (const_ns _)
    | conn => rename_i hn _ _; exact absurd hr hn
  | act w q R ζ w' hr hq h1 ih =>
    intro R' ζ₂ w₂ h' e
    have W := rs_walk h1
    have S := (wk_ext hq.trav hq.simple W).2
    cases h' with
    | stop => exact absurd (e ▸ S) (const_ns _)
    | act =>
      rename_i hq' h2
      have W' := rs_walk h2
      have p := N10_9Fin.prefix_join (link' hq.trav W)
      have p' := N10_9Fin.prefix_join (link' hq'.trav W')
      rw [← e] at p'
      have eq := strike_unique hq hq' S p p'
      subst eq
      obtain ⟨e1, e2⟩ := ih h2 (wk_cancel hq.trav hq.simple W W' e)
      exact ⟨by rw [e1], e2⟩
    | conn => rename_i hn _ _; exact absurd hr hn
  | conn w R ζ w' hn hE h1 ih =>
    intro R' ζ₂ w₂ h' e
    have W := rs_walk h1
    cases h' with
    | stop => rename_i hr; exact absurd hr hn
    | act => rename_i hr _ _; exact absurd hr hn
    | conn =>
      rename_i h2
      have W' := rs_walk h2
      have T := trav_translate (mark_pos hE)
      obtain ⟨e1, e2⟩ := ih h2 (wk_cancel T.1 T.2.1 W W' e)
      exact ⟨by rw [e1], e2⟩

/-- **A cursor of the pass and the way from there give the way from the beginning.** -/
theorem run_rs (hk : ordinary k) (hu : u.valid) (H : N11_4Sdg.Runs k t u c) : ∃ ζ₀ : SphereMap, EqOn c.chart ζ₀ (closure half) ∧
    ∀ (R : Curve) (ζ : SphereMap) (w' : Word), Rs k t c.w R ζ w' → Rs k t (passWord k t u) (c.past.join (R.map c.chart)) (ζ₀ ∘ ζ) w' := by
  have K : IsCompact (closure half) := isClosed_closure.isCompact
  have step : ∀ {c : Cursor} {q R : Curve} {Z Z' : SphereMap}, Trav t c.chart c.past → Trav t Z q → EqOn Z Z' (closure half) → Walk t R →
      (c.past.join (q.map c.chart)).join (R.map (c.chart ∘ Z)) = c.past.join ((q.join (R.map Z')).map c.chart) := by
    intro c q R Z Z' hT hq e hR
    have hl := link hq hR
    have m := map_facts hR.sub hq.emb.cont
    have sub : (R.map Z).trace ⊆ closure half := by rw [m.2.2]; rintro _ ⟨p, hp, rfl⟩; exact hq.emb.maps (hR.sub hp)
    have f1 := map_facts hq.walk.sub hT.emb.cont
    have f2 := map_facts sub hT.emb.cont
    rw [← N17_2Chart.map_congr hR.sub e, N8_2Fin.map_join' hl hq.walk.sub sub hT.emb.cont,
      ← N17_2Chart.map_map K K hR.sub hq.emb.cont hq.emb.maps hT.emb.cont]
    exact N8_2Fin.join_assoc' (link hT hq.walk) (by rw [f1.2.1, f2.1, hl])
  induction H with
  | zero h =>
    refine ⟨id, fun _ _ => rfl, fun R ζ w' hR => ?_⟩
    have W := rs_walk hR
    show Rs k t _ ((Curve.const (pt 0)).join (R.map id)) ζ w'
    have e : (Curve.const (pt 0)).join (R.map id) = R := by
      rw [N33_1Fin.map_id_curve]
      rcases W.2 with s | rfl
      · rw [← W.1.start, const_join s]
      · have := N42_1Fin.join_const (Curve.const (pt 0))
        rwa [show (Curve.const (pt 0)).finish = pt 0 from const_run _ ⟨zero_le_one, le_rfl⟩] at this
    rw [e]; exact hR
  | act c a hc hr _ hF hl h1 h2 ih =>
    obtain ⟨ζ₀, e0, ih⟩ := ih
    obtain ⟨h, S⟩ := runs_st hk hu hc
    obtain ⟨hq, e1, e2⟩ := strike_of hF hl h1 h2
    have hZ := trav_congr hq.trav e2.symm
    refine ⟨ζ₀ ∘ segChart a.path, fun p hp => ?_, fun R ζ w' hR => ?_⟩
    · show c.chart (a.zipChart _ p) = ζ₀ (segChart a.path p)
      rw [e2 hp]; exact e0 (hq.trav.emb.maps hp)
    · have hR' : Rs k t (a.reword c.w a.life.toNNReal) R ζ w' := hR
      rw [e1] at hR'
      show Rs k t _ ((c.past.join (a.path.map c.chart)).join (R.map (c.chart ∘ a.zipChart a.life.toNNReal))) _ w'
      rw [step S.trav hZ e2 (rs_walk hR).1]
      exact ih _ _ _ (Rs.act _ _ _ _ _ hr hq hR')
  | conn c hc hr hE ih =>
    obtain ⟨ζ₀, e0, ih⟩ := ih
    obtain ⟨h, S⟩ := runs_st hk hu hc
    have T := (trav_translate (mark_pos hE)).1
    have e : c.connect k t = ⟨c.chart ∘ translate (nextMark c.w t : ℂ), c.w.atNewRoot k (nextMark c.w t),
        pullAdd hWin (fun z => z + (nextMark c.w t : ℂ)) (fun _ => 0) c.h, c.past.join ((linePiece 0 (nextMark c.w t)).map c.chart), false⟩ := by
      unfold Cursor.connect
      exact ite_eq_right hE
    rw [e]
    refine ⟨ζ₀ ∘ translate (nextMark c.w t : ℂ), fun p hp => e0 (T.emb.maps hp), fun R ζ w' hR => ?_⟩
    show Rs k t _ ((c.past.join ((linePiece 0 (nextMark c.w t)).map c.chart)).join (R.map (c.chart ∘ translate (nextMark c.w t : ℂ)))) _ w'
    rw [step S.trav T (fun _ _ => rfl) (rs_walk hR).1]
    exact ih _ _ _ (Rs.conn _ _ _ _ hr hE hR)

/-- The path of a cursor with a ready word, from the beginning. -/
theorem past_rs (hk : ordinary k) (hu : u.valid) (H : N11_4Sdg.Runs k t u c) (hr : c.w.ready) :
    ∃ ζ : SphereMap, Rs k t (passWord k t u) c.past ζ c.w ∧ EqOn c.chart ζ (closure half) := by
  obtain ⟨h, S⟩ := runs_st hk hu H
  obtain ⟨ζ, e, F⟩ := run_rs hk hu H
  refine ⟨ζ, ?_, e⟩
  have := F _ _ _ (Rs.stop c.w hr)
  rwa [map_const, ← S.trav.tip, N42_1Fin.join_const] at this

/-- **The path determines the cursor at the start of a stroke.** -/
theorem launch_det (hk : ordinary k) (hu : u.valid) (hφ : Cht φ) (H : N11_4Sdg.Runs k t u c) (hr : c.w.ready) (H' : N11_4Sdg.Runs k t u c')
    (hr' : c'.w.ready) (e : strokePath φ c = strokePath φ c') : EqOn c.chart c'.chart (closure half) ∧ c.w = c'.w := by
  have cφ : ContinuousOn φ (closure half) := by obtain ⟨V, hV, -⟩ := hφ.ext; exact hV.2
  obtain ⟨ζ, h1, h2⟩ := past_rs hk hu H hr
  obtain ⟨ζ', h1', h2'⟩ := past_rs hk hu H' hr'
  obtain ⟨e1, e2⟩ := rs_det h1 h1' (wk_inj cφ hφ.inj (rs_walk h1) (rs_walk h1') e)
  subst e1
  exact ⟨h2.trans h2'.symm, e2⟩

end IGBlueprint.Lib.N11_4Sch
