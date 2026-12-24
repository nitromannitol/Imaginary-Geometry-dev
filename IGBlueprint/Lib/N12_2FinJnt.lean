import IGBlueprint.Lib.N12_2FinJntA
import IGBlueprint.Lib.N63_6FinCut
import IGBlueprint.Lib.N12_1FinPat
import IGBlueprint.Lib.N8_2FinJn

/-!
# Node 12.2: restoring the ends

`joinStep`: two outputs with the same ends. If they agree near the ends, the restored paths do (`mat_restore`; the second passes are stored
reversed, `mat_back`); if the parts up to the first exits from small balls agree, so do those of the restored middles (`thr_restore`).
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped Classical

namespace IGBlueprint.Lib.N12_2Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N12_1Fin (Mat through_eq_self through_hits)
open IGBlueprint.Lib.N31_6 (start_rev finish_rev start_join finish_join)

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable CurveMeas.sph_borel
attribute [-instance] curveTopology

variable {c d A E : Curve} {a : Ends} {F : Set Sph}

/-! ### The first exit -/

theorem thr_join (hc : c.finish = E.start) (hd : d.finish = E.start) (hF : IsClosed F) (h : c.through F = d.through F) :
    (c.join E).through F = (d.join E).through F := by
  by_cases h1 : Disjoint c.trace F
  · by_cases h2 : Disjoint d.trace F
    · rw [through_eq_self h1, through_eq_self h2] at h
      rw [h]
    · exact absurd h1 (by rw [← through_eq_self h1, h]; exact through_hits hF h2)
  · by_cases h2 : Disjoint d.trace F
    · exact absurd h2 (by rw [← through_eq_self h2, ← h]; exact through_hits hF h1)
    · rw [N63_6Fin.join_through_out hc hF h1, N63_6Fin.join_through_out hd hF h2, h]

theorem thr_pre (hc : A.finish = c.start) (hd : A.finish = d.start) (hF : IsClosed F) (h : c.through F = d.through F) :
    (A.join c).through F = (A.join d).through F := by
  by_cases h1 : Disjoint A.trace F
  · rw [N63_6Fin.join_through_in hc hF h1, N63_6Fin.join_through_in hd hF h1, h]
  · rw [N63_6Fin.join_through_out hc hF h1, N63_6Fin.join_through_out hd hF h1]

/-- The first exit after both ends are added. -/
theorem thr_two (hc : A.finish = c.start) (hd : A.finish = d.start) (hc' : c.finish = E.start) (hd' : d.finish = E.start)
    (hF : IsClosed F) (h : c.through F = d.through F) : (A.join (c.join E)).through F = (A.join (d.join E)).through F :=
  thr_pre (by rw [start_join hc', hc]) (by rw [start_join hd', hd]) hF (thr_join hc' hd' hF h)

/-! ### The restored curve -/

theorem fit_in (h : Fits c a) : ((a .bottom).join c).finish = (a .top).rev.start := by
  rw [finish_join h.1, start_rev, h.2]

theorem restore_assoc (h : Fits c a) : restoreCurve c a = (a .bottom).join (c.join (a .top).rev) :=
  N8_2Fin.join_assoc' h.1 (by rw [start_rev, h.2])

theorem restore_pieces (h : Fits c a) (hs : (restoreCurve c a).Simple) :
    SC ((a .bottom).join c) ∧ SC (a .bottom) ∧ SC c ∧ SC (a .top) := by
  obtain ⟨h1, h2⟩ := SC.pieces (fit_in h) (.inl hs)
  obtain ⟨h3, h4⟩ := h1.pieces h.1
  exact ⟨h1, h3, h4, N6_5Fin.rev_rev (a .top) ▸ h2.rev⟩

theorem restore_rev (h : Fits c a) (hs : (restoreCurve c a).Simple) :
    (restoreCurve c a).rev = (a .top).join (c.rev.join (a .bottom).rev) := by
  show (((a .bottom).join c).join (a .top).rev).rev = _
  rw [rev_join_sc (fit_in h) (.inl hs), rev_join_sc h.1 (restore_pieces h hs).1, N6_5Fin.rev_rev]

theorem fits_start (hc : Fits c a) (hd : Fits d a) : c.start = d.start := hc.1.symm.trans hd.1

theorem fits_finish (hc : Fits c a) (hd : Fits d a) : c.finish = d.finish := hc.2.symm.trans hd.2

theorem ste_restore (n : ℕ) (hc : Fits c a) (hd : Fits d a) (sc : (restoreCurve c a).Simple) (sd : (restoreCurve d a).Simple)
    (h : ste n c = ste n d) : ste n (restoreCurve c a) = ste n (restoreCurve d a) := by
  obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h
  have cl : ∀ x : Sph, IsClosed (sBall x (1 / ((n : ℝ) + 1)))ᶜ := fun x => N6_3.isClosed_outside _ _
  refine Prod.ext ?_ ?_
  · show (restoreCurve c a).through _ = (restoreCurve d a).through _
    rw [restore_assoc hc, restore_assoc hd]
    exact thr_two hc.1 hd.1 (by rw [start_rev, hc.2]) (by rw [start_rev, hd.2]) (cl _) h1
  · show (restoreCurve c a).rev.through _ = (restoreCurve d a).rev.through _
    rw [restore_rev hc sc, restore_rev hd sd]
    exact thr_two (by rw [start_rev, hc.2]) (by rw [start_rev, hd.2]) (by rw [finish_rev, start_rev, hc.1])
      (by rw [finish_rev, start_rev, hd.1]) (cl _) h2

/-! ### Matchings -/

/-- **A matching of the records** gives a matching of the restored curves. -/
theorem mat_restore {H : ℝ} (hc : Fits c a) (hd : Fits d a) (sc : (restoreCurve c a).Simple) (sd : (restoreCurve d a).Simple)
    (h : Mat H c d) : Mat H (restoreCurve c a) (restoreCurve d a) := by
  have e1 := fits_start hc hd
  have e2 := fits_finish hc hd
  refine mat_join (fit_in hc) (fit_in hd) (.inl sc) (.inl sd) ?_ Iff.rfl ?_ (mat_refl H _)
  · rw [start_join hc.1, start_join hd.1, finish_join hc.1, finish_join hd.1, e2]
  · exact mat_join hc.1 hd.1 (restore_pieces hc sc).1 (restore_pieces hd sd).1 Iff.rfl (by rw [e1, e2]) (mat_refl H _) h

/-- The same for paths which are stored reversed. -/
theorem mat_back {H : ℝ} (hc : Fits c.rev a) (hd : Fits d.rev a) (sc : (restoreCurve c.rev a).Simple)
    (sd : (restoreCurve d.rev a).Simple) (h : Mat H c d) : Mat H (restoreCurve c.rev a).rev (restoreCurve d.rev a).rev := by
  have e1 := fits_start hc hd
  have e2 := fits_finish hc hd
  rw [start_rev, start_rev] at e1
  rw [finish_rev, finish_rev] at e2
  have s1 : SC c := N6_5Fin.rev_rev c ▸ (restore_pieces hc sc).2.2.1.rev
  have s2 : SC d := N6_5Fin.rev_rev d ▸ (restore_pieces hd sd).2.2.1.rev
  exact (mat_restore hc hd sc sd (mat_rev_sc s1 s2 (by rw [e1, e2]) h)).rev sc sd

/-- **Restoring the ends** keeps what is known near the ends. -/
theorem joinStep : JoinStep := by
  intro z t r hz ht
  obtain ⟨⟨hz1, hz2⟩, fz, gz⟩ := hz
  obtain ⟨⟨ht1, ht2⟩, ft, gt⟩ := ht
  refine ⟨fun n h => ste_restore n fz ft hz2.2.1 ht2.2.1 (congrArg (fun x : SteO => x.2.2) h), fun H _ h => ?_⟩
  have rv : ∀ {c : Curve}, c.rev.Simple → c.Simple := fun {c} h => N6_5Fin.rev_rev c ▸ N14_1.simple_rev h
  have b1 : (restoreCurve z.1.1.2.rev (r.1 .left false)).Simple := rv (rv hz1.1.2.1)
  have b2 : (restoreCurve t.1.1.2.rev (r.1 .left false)).Simple := rv (rv ht1.1.2.1)
  have b3 : (restoreCurve z.1.2.2.rev (r.1 .right false)).Simple := rv (rv hz1.2.2.1)
  have b4 : (restoreCurve t.1.2.2.rev (r.1 .right false)).Simple := rv (rv ht1.2.2.1)
  obtain ⟨⟨⟨m1, m2⟩, m3, m4⟩, m5⟩ := h
  exact ⟨⟨⟨mat_restore (gz .left true) (gt .left true) hz1.1.1.1 ht1.1.1.1 m1, mat_back (gz .left false) (gt .left false) b1 b2 m2⟩,
    mat_restore (gz .right true) (gt .right true) hz1.2.1.1 ht1.2.1.1 m3, mat_back (gz .right false) (gt .right false) b3 b4 m4⟩,
    mat_restore fz ft hz2.2.1 ht2.2.1 m5⟩

end IGBlueprint.Lib.N12_2Fin
