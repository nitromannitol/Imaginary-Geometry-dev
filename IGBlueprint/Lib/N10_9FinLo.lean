import IGBlueprint.Lib.N10_9FinLeg

/-!
# Node 10.9: patterns of the shield are patterns of the sample
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric MeasureTheory
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N10_9Fin

open IGBlueprint IGBlueprint.Lib.N10_7Fin
open IGBlueprint.Lib.N3_2 (exchange_exchange)
open IGBlueprint.Lib.N7_3Fin
open IGBlueprint.Lib.N9_3Fin (Cht pieceOf Rim rim_sub cht_exchange)
open IGBlueprint.Lib.N10_8Fin (high_exch low_exch high_mono low_mono zp_zp)

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable
  PathMeasurable.sph_borel
attribute [-instance] curveTopology

local notation "I" => unitInterval

variable {r : SideRun} {e : End} {h : HField} {i : Leg} {d ε : ℝ}

/-- The pattern pulled back by the turn. -/
def Jp (b : Bool) (O : Set Tr) : Set Tr := {x | (Jb b x.1, Jb b x.2.1, Jb b x.2.2) ∈ O}

/-- The shield of a run is a simple chord. -/
theorem shield_simple (H : RunOK r e h) (hM : Middle r.M) :
    halfChord (shield (r.all h)) ∧ (shield (r.all h)).Simple := by
  have g : ∀ b, (psg r h b).good := fun b => by
    obtain ⟨m, m0, m1⟩ := exists_end (H.ord b) (H.val b) (H.reg b)
    exact (end_at (H.ord b) (H.val b) (H.reg b) m0 m1).1
  have := safe_of_good hM (s := r.s) (p := r.up h) rfl (g false) (g true)
  exact ⟨this.2.1, N14_1.simple_rev this.2.2.2.1⟩

/-- The piece, turned upwards, is a simple curve that ends or starts at the tip. -/
theorem piece_simple (H : RunOK r e h) (hg : Sgl r e h i) : ((r.piece h i).map (Jb i.1)).trace = Jb i.1 '' (r.piece h i).trace ∧
    ((r.piece h i).map (Jb i.1)).Simple ∧
    (if eB i.1 e = .bottom then ((r.piece h i).map (Jb i.1)).start else ((r.piece h i).map (Jb i.1)).finish) =
      tip (eB i.1 e) := by
  obtain ⟨b, n⟩ := i
  have h1 := piece_rel (H.ord b) (H.val b) (H.reg b) hg.run
  have hT := (st_all (H.ord b) (H.val b) (H.reg b) n hg.run).1.trav
  obtain ⟨hw, hws⟩ := N12_1Fin.piece_walk (H.ord b) (H.val b) (H.reg b) hg.run
  have h2 := map_facts hw.sub hT.emb.cont
  have hs2 := simple_map hws hw.sub hT.emb.cont hT.emb.inj
  have hsub : ((pieceOf (psg r h b).k (psg r h b).side ((psg r h b).cursor n)).map
      ((psg r h b).cursor n).chart).trace ⊆ closure half := by
    rw [h2.2.2]; exact image_subset_iff.2 fun q hq => hT.emb.maps (hw.sub hq)
  have hF := H.frame_cht b
  have h3 := map_facts hsub hF.cont
  have hs3 := simple_map hs2 hsub hF.cont hF.inj
  have e1 : r.piece h (b, n) = ((pieceOf (psg r h b).k (psg r h b).side ((psg r h b).cursor n)).map
      ((psg r h b).cursor n).chart).map (r.frame h (b, 0)) := by
    show (((psg r h b).cursor (n + 1)).past.after ((psg r h b).cursor n).past).map (r.frame h (b, 0)) = _
    rw [h1]
  have hsub3 : (r.piece h (b, n)).trace ⊆ closure half := by
    rw [e1, h3.2.2]; exact image_subset_iff.2 fun q hq => hF.maps (hsub hq)
  rw [← e1] at hs3 h3
  have h4 := map_facts hsub3 (cht_Jb b).cont
  refine ⟨h4.2.2, simple_map hs3 hsub3 (cht_Jb b).cont (cht_Jb b).inj, ?_⟩
  have ht := frame_tip H b
  by_cases ha : Leg.away (b, n) e
  · have he : eB b e = .bottom := by unfold eB; rw [ite_eq_left ((away_iff _ _).1 ha)]
    have hn : n = 0 := hg.away ha
    subst hn
    show (if eB b e = .bottom then _ else _) = tip (eB b e)
    rw [he] at ht ⊢
    rw [ite_eq_left rfl, h4.1, h3.1, h2.1, hw.start]
    exact ht
  · have he : eB b e = .top := by unfold eB; rw [ite_eq_right fun h => ha ((away_iff _ _).2 h)]
    show (if eB b e = .bottom then _ else _) = tip (eB b e)
    rw [he] at ht ⊢
    rw [ite_eq_right (by decide), h4.2.1, h3.2.1, h2.2.1]
    have hp : (pieceOf (psg r h b).k (psg r h b).side ((psg r h b).cursor n)).finish = pole := by
      unfold pieceOf
      rw [ite_eq_left hg.rdy]
      exact StrongMarkov.path_finish' (H.reg _ n hg.run hg.rdy).gen (hg.into ha)
    rw [hp, hT.emb.inf]
    exact ht

/-- **Patterns of the shield are patterns of the image of the sample.** -/
theorem leg_occ (H : RunOK r e h) (hM : Middle r.M) (hg : Sgl r e h i) (hs : r.single e d h i) {T : TailPlan}
    {w : Curve} (hw : w.trace ⊆ closure half)
    (hv : let c := w.map (T.chart r e i h)
      SameEndVisits (e.near d) (r.activeOut h i e) (if i.away e then c else c.rev)) {ℓ g : ℝ} (hg0 : 0 ≤ g)
    (hd : d + g + 1 ≤ (eB i.1 e).sign * ℓ) {O : Set Tr}
    (hO : ∀ x ∈ O, x.1 ∈ (eB i.1 e).near ((eB i.1 e).sign * ℓ + g) ∧ x.2.1 ∈ (eB i.1 e).near ((eB i.1 e).sign * ℓ + g) ∧
      x.2.2 ∈ (eB i.1 e).near ((eB i.1 e).sign * ℓ + g))
    (ho : Occ (cb i.1 (shield (r.all h))).rep O) :
    Occ (Up T r e i h ∘ w.rep) O ∨ Occ (Up T r e i h ∘ w.rep) (Rt ℓ g) := by
  obtain ⟨hz, -⟩ := up_facts H hg T
  have hchart : ContinuousOn (T.chart r e i h) (closure half) := by
    have h1 := (Jb_cont i.1).comp_continuousOn hz.cont
    refine h1.congr fun q _ => ?_
    exact (Jb_Jb _ _).symm
  obtain ⟨h5, hPs, hPt⟩ := piece_simple H hg
  -- from the piece to the sample
  have key : ∀ {O' : Set Tr}, (∀ x ∈ O', x.1 ∈ (eB i.1 e).near d ∧ x.2.1 ∈ (eB i.1 e).near d ∧ x.2.2 ∈ (eB i.1 e).near d) →
      Occ ((r.piece h i).map (Jb i.1)).rep O' → Occ (Up T r e i h ∘ w.rep) O' := fun {O'} hO' ho' => by
    rw [occ_mapc _ (Jb_cont _)] at ho'
    have h1 : Occ (r.piece h i).rep (Jp i.1 O') := ho'
    have hJ : ∀ x ∈ Jp i.1 O', x.1 ∈ e.near d ∧ x.2.1 ∈ e.near d ∧ x.2.2 ∈ e.near d := fun x hx => by
      obtain ⟨a, b, c⟩ := hO' _ hx
      have k1 : ∀ q, Jb i.1 q ∈ (eB i.1 e).near d → q ∈ e.near d := fun q hq => by
        rwa [← Jb_near, Jb_Jb] at hq
      exact ⟨k1 _ a, k1 _ b, k1 _ c⟩
    suffices h2 : Occ (w.map (T.chart r e i h)).rep (Jp i.1 O') by
      rw [occ_map hw hchart] at h2
      exact h2
    unfold SideRun.activeOut at hv
    by_cases ha : i.away e
    · simp only [ha, ite_true] at hv
      exact sev_occ hv hJ h1
    · simp only [ha, ite_false] at hv
      rw [← Rr_Rr (Jp i.1 O'), ← occ_rev] at h1 ⊢
      exact sev_occ hv (fun x hx => by obtain ⟨a, b, c⟩ := hJ _ hx; exact ⟨c, b, a⟩) h1
  have hdg : d < (eB i.1 e).sign * ℓ - g := by linarith
  by_cases hr : Occ ((r.piece h i).map (Jb i.1)).rep (Rt ℓ g)
  · refine Or.inr (occ_mono inter_subset_left (key ?_ (occ_rw (ContinuousMap.continuous _) hg0 (η := 1 / 2) (by norm_num) hr)))
    have k1 : ∀ p, p ∈ {p | high (ℓ - g - 1 / 2) p ∧ low (ℓ + g + 1 / 2) p} → p ∈ (eB i.1 e).near d := fun p hp => by
      rcases h2 : eB i.1 e with _ | _
      · rw [h2] at hd
        have : End.bottom.sign = -1 := rfl
        rw [this] at hd
        exact low_mono (by linarith) hp.2
      · rw [h2] at hd
        have : End.top.sign = 1 := rfl
        rw [this] at hd
        exact near_top.2 (high_mono (by linarith) hp.1)
    exact fun x hx => ⟨k1 _ hx.2.1, k1 _ hx.2.2.1, k1 _ hx.2.2.2⟩
  · refine Or.inl (key (fun x hx => ?_) ?_)
    · obtain ⟨a, b, c⟩ := hO x hx
      exact ⟨near_mono (by linarith) a, near_mono (by linarith) b, near_mono (by linarith) c⟩
    · obtain ⟨s1, s2⟩ := shield_simple H hM
      refine end_order (eB i.1 e) (cb_half _ s1) (cb_simple _ s2) hPs hPt (d := d) ?_ hg0 hdg hr hO ho
      rw [trace_cb, h5, Jb_inter, Jb_inter, hs.2.2.2.1]

end IGBlueprint.Lib.N10_9Fin
