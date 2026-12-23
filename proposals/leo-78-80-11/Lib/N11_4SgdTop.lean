import IGBlueprint.Lib.N11_4SgdRun

/-! # Node 11.4, the walk side: `DetStep`

`strike_of`: a stage which fits gives a whole stroke; word and chart after it are read off its path. `run_rest`: a cursor of `Runs`, with the rest of its pass, gives
the rest of the pass from the beginning. `detStep`: **part 4**: the path up to the gate determines the chart, the word and the path back. -/

set_option autoImplicit false
open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Classical

noncomputable section

namespace IGBlueprint.Lib.N11_4Sgd
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N7_3Fin IGBlueprint.Lib.N11_4Sdg IGBlueprint.Lib.N11_4Sda IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4Sde
open IGBlueprint.Lib.StrongMarkov (segWord segChart)

variable {k : ℝ} {t : Side} {w w' : Word} {u : Wall} {a : Stage} {c : Cursor} {P b R : Curve} {f g : SphereMap}

theorem emb_congr (h : Emb f) (e : EqOn f g (closure half)) : Emb g where
  cont := h.cont.congr e.symm
  inj := h.inj.congr e
  inf := (e N17_2Chart.pole_mem).symm.trans h.inf
  up := fun p hp => e (subset_closure hp) ▸ h.up hp
  diff := h.diff.congr fun z hz => by
    show value (g (pt z)) = value (f (pt z))
    rw [e (subset_closure ⟨z, hz, rfl⟩)]

theorem trav_congr (h : Trav t f P) (e : EqOn f g (closure half)) : Trav t g P := by
  refine ⟨h.walk, h.simple, emb_congr h.emb e, ?_, ?_, ?_⟩
  · obtain ⟨r, h1, h2⟩ := h.real
    exact ⟨r, fun x hx => (e (realPt_mem x)).symm.trans (h1 x hx), h2⟩
  · rw [← h.left]; exact image_congr fun p hp => (e (shut_sub t hp)).symm
  · rw [h.tip]; exact e (realPt_zero ▸ realPt_mem 0)

/-- **A stage which fits gives a whole stroke.** -/
theorem strike_of (hF : Fit t w a) (hl : a.life < ⊤) (h1 : a.path.finish ∈ dead t w) (h2 : a.path.trace ∩ dead t w ⊆ {a.path.finish}) :
    Strike t w a.path ∧ a.reword w a.life.toNNReal = segWord w a.path ∧ EqOn (a.zipChart a.life.toNNReal) (segChart a.path) (closure half) := by
  obtain ⟨x, hX, -, -⟩ := hF.stop_at hl
  have D := hF.dies hl
  have hlT : a.life = a.life.toNNReal := (ENNReal.coe_toNNReal hl.ne).symm
  obtain ⟨η, hη, F⟩ := exists_ext w hF.cont hF.zero hF.gen hlT D.frozen
  have hc : Continuous η := N2_5.continuous_eta_of_generated F.good.1
  have hs : (longer w a η).segment a.life.toNNReal = a.path := longer_segment hF.gen D.pos hlT hc hη
  have e1 := StrongMarkov.reword_eq_segWord w F.good (N11_3Fin.wordM_of_fine F) D.pos
  have e2 := StrongMarkov.segChart_spec F.good D.pos
  rw [hs, longer_reword D.right D.left] at e1
  rw [hs, longer_zipChart] at e2
  exact ⟨⟨trav_congr hX.trav e2.symm, hF.simple, h1, h2⟩, e1, e2.symm⟩

/-- **A cursor of the pass and the rest from there give the rest from the beginning.** -/
theorem run_rest (hk : ordinary k) (hu : u.valid) (H : N11_4Sdg.Runs k t u c) : ∃ ζ₀ : SphereMap, EqOn c.chart ζ₀ (closure half) ∧
    ∀ (R : Curve) (ζ : SphereMap) (w' : Word) (b : Curve), Rest k t c.w R ζ w' b →
      Rest k t (passWord k t u) (c.past.join (R.map c.chart)) (ζ₀ ∘ ζ) w' b := by
  have K : IsCompact (closure half) := isClosed_closure.isCompact
  -- one more step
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
    refine ⟨id, fun _ _ => rfl, fun R ζ w' b hR => ?_⟩
    have W := rest_walk hR
    show Rest k t _ ((Curve.const (pt 0)).join (R.map id)) ζ w' b
    rw [N33_1Fin.map_id_curve, ← W.1.start, const_join W.2]
    exact hR
  | act c a hc hr _ hF hl h1 h2 ih =>
    obtain ⟨ζ₀, e0, ih⟩ := ih
    obtain ⟨h, S⟩ := runs_st hk hu hc
    obtain ⟨hq, e1, e2⟩ := strike_of hF hl h1 h2
    have hZ := trav_congr hq.trav e2.symm
    refine ⟨ζ₀ ∘ segChart a.path, fun p hp => ?_, fun R ζ w' b hR => ?_⟩
    · show c.chart (a.zipChart _ p) = ζ₀ (segChart a.path p)
      rw [e2 hp]; exact e0 (hq.trav.emb.maps hp)
    · have hR' : Rest k t (a.reword c.w a.life.toNNReal) R ζ w' b := hR
      rw [e1] at hR'
      show Rest k t _ ((c.past.join (a.path.map c.chart)).join (R.map (c.chart ∘ a.zipChart a.life.toNNReal))) _ w' b
      rw [step S.trav hZ e2 (rest_walk hR).1]
      exact ih _ _ _ _ (Rest.act _ _ _ _ _ _ hr hq hR')
  | conn c hc hr hE ih =>
    obtain ⟨ζ₀, e0, ih⟩ := ih
    obtain ⟨h, S⟩ := runs_st hk hu hc
    have T := (trav_translate (mark_pos hE)).1
    have e : c.connect k t = ⟨c.chart ∘ translate (nextMark c.w t : ℂ), c.w.atNewRoot k (nextMark c.w t),
        pullAdd hWin (fun z => z + (nextMark c.w t : ℂ)) (fun _ => 0) c.h, c.past.join ((linePiece 0 (nextMark c.w t)).map c.chart), false⟩ := by
      unfold Cursor.connect
      exact ite_eq_right hE
    rw [e]
    refine ⟨ζ₀ ∘ translate (nextMark c.w t : ℂ), fun p hp => e0 (T.emb.maps hp), fun R ζ w' b hR => ?_⟩
    show Rest k t _ ((c.past.join ((linePiece 0 (nextMark c.w t)).map c.chart)).join (R.map (c.chart ∘ translate (nextMark c.w t : ℂ)))) _ w' b
    rw [step S.trav T (fun _ _ => rfl) (rest_walk hR).1]
    exact ih _ _ _ _ (Rest.conn _ _ _ _ _ hr hE hR)

variable {A : Scheme} {Φ : Strand A} {φ : SphereMap} {z : Curve} {d : ChordData}

/-- The path up to the gate is the picture of the rest from the beginning. -/
theorem under_rest (hk : ordinary Φ.k) (hu : u.valid) (hφ : Cht φ) (H : Under t u φ Φ P c z b d) : ∃ (Q : Curve) (ζ : SphereMap),
    Rest Φ.k t (passWord Φ.k t u) Q ζ c.w b ∧ P = Q.map φ ∧ EqOn c.chart ζ (closure half) := by
  have K : IsCompact (closure half) := isClosed_closure.isCompact
  have cφ : ContinuousOn φ (closure half) := by obtain ⟨V, hV, -⟩ := hφ.ext; exact hV.2
  obtain ⟨h, S⟩ := runs_st hk hu H.runs
  have I := H.back.inner
  have W : Walk t b := ⟨I.2.1, H.back.sub, H.off⟩
  obtain ⟨ζ, e, F⟩ := run_rest hk hu H.runs
  refine ⟨c.past.join (b.map c.chart), ζ, F b id c.w b (Rest.stop _ _ H.stroke.ready W H.back.simple H.live), ?_, e⟩
  -- the last piece of the path
  have hz : z = b.map (φ ∘ c.chart) := by
    have dc : ∀ x : ℝ, Continuous (dilation (Real.exp x)) := fun x => N17_2Rev.continuous_dilation (Real.exp_pos _)
    have h1 := H.back.img
    rw [N14_4.mapOnTrace_apply H.back.sub] at h1
    have h2 : b.map (dilation (Real.exp (-(Φ.J₁.e.sign * ht Φ))) ∘ (φ ∘ c.chart)) = zoomEnd Φ.J₁.e (ht Φ) z := h1
    rw [← N17_2Chart.map_map K isCompact_univ H.back.sub (cφ.comp S.trav.emb.cont S.trav.emb.maps) (mapsTo_univ _ _) (dc _).continuousOn] at h2
    have h3 : zoomEnd Φ.J₁.e (ht Φ) (b.map (φ ∘ c.chart)) = zoomEnd Φ.J₁.e (ht Φ) z := h2
    rw [← N11_4ProtectedStroke.zoom_cancel_neg Φ.J₁.e (ht Φ) z, ← h3, N11_4ProtectedStroke.zoom_cancel_neg]
  have m := map_facts W.sub S.trav.emb.cont
  have sub : (b.map c.chart).trace ⊆ closure half := by rw [m.2.2]; rintro _ ⟨p, hp, rfl⟩; exact S.trav.emb.maps (W.sub hp)
  rw [H.stroke.path, hz, N8_2Fin.map_join' (link S.trav W) S.trav.walk.sub sub cφ,
    N17_2Chart.map_map K K W.sub S.trav.emb.cont S.trav.emb.maps cφ]
  rfl

/-- **Part 4.** The path up to the gate determines the stroke. -/
theorem detStep : DetStep := by
  intro A Φ hk t w φ hw hφ P c z b d c' z' b' d' H H'
  have cφ : ContinuousOn φ (closure half) := by obtain ⟨V, hV, -⟩ := hφ.ext; exact hV.2
  obtain ⟨Q, ζ, h1, h2, h3⟩ := under_rest hk hw hφ H
  obtain ⟨Q', ζ', h1', h2', h3'⟩ := under_rest hk hw hφ H'
  have W := rest_walk h1
  have W' := rest_walk h1'
  obtain ⟨e1, e2, e3⟩ := rest_det h1 h1' (map_inj cφ hφ.inj W.1 W'.1 W.2 W'.2 (h2.symm.trans h2'))
  subst e1
  exact ⟨h3.trans h3'.symm, e2, e3⟩

end IGBlueprint.Lib.N11_4Sgd
