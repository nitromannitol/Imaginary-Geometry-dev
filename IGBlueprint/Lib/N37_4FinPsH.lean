import IGBlueprint.Lib.N37_4FinPsG
import IGBlueprint.Lib.StrongMarkovPrefix

/-!
# Node 37.4: the second ray runs through the faces in their order

`Two.passes`: the properties `Passes` of the second ray, from the deterministic properties `Two` of the pair.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped Classical

namespace IGBlueprint.Lib.N37_4Fin
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N25_6Fin
open IGBlueprint.Lib.N28_2Fin (low_alive)
open IGBlueprint.Lib.StrongMarkov (prefix_trans)

variable {U C V : Window} {a q : Ray} {s t u σ σ' : ℝ} {w w' v : ℝ × ℝ} {d b : SlitFace} {p : Seed}

namespace Two
variable (H : Two U a q)
include H

theorem ord_visits (hd : d.valid p U a) : OrdConnected (Ray.visitTimes U q d.C) := by
  refine ⟨fun s hs t ht x hx => ?_⟩
  obtain ⟨-, h2, -⟩ := (H.visit_iff hd).1 hs
  obtain ⟨h1', -, h3'⟩ := (H.visit_iff hd).1 ht
  refine (H.visit_iff hd).2 ⟨low_alive h1' hx.2, fun u hu => ?_, fun v hv σ hσ => h3' v hv σ (hσ.trans_le hx.2)⟩
  obtain ⟨σ, h4, h5⟩ := h2 u hu
  exact ⟨σ, h4.trans hx.1, h5⟩

omit H in
theorem entry_le (ht : t ∈ Ray.visitTimes U q C) : ∀ s, entry U q C = some s → s ≤ t := fun s hs => by
  obtain ⟨hb, rfl⟩ := of_entry hs
  exact csInf_le hb ht

/-- **The cuts are visits.** -/
theorem upto_visit (hd : d.valid p U a) (he : Enters U q d.C) (n : ℕ) : upto U q d.C n ∈ Ray.visitTimes U q d.C := by
  by_cases hl : Leaves U q d.C
  · have hu : upto U q d.C n = sSup (Ray.visitTimes U q d.C) := ite_eq_left hl
    obtain ⟨m, hm⟩ := hl
    rw [hu, hm.csSup_eq]; exact hm.1
  · obtain ⟨h1, -, h3⟩ := upto_stays (n := n) H.fine he hl
    refine (H.visit_iff hd).2 ⟨h1, fun u hu => ?_, fun v hv σ _ hh => hl ((H.leaves_iff hd).2 ⟨v, hv, σ, hh⟩)⟩
    obtain ⟨σ, hσ⟩ := (H.enters_iff hd).1 he u hu
    have hb : σ ∈ lowerBounds (Ray.visitTimes U q d.C) := fun t ht => by
      obtain ⟨σ', h4, h5⟩ := ((H.visit_iff hd).1 ht).2.1 u hu
      exact (H.hit_unique hσ h5).trans_le h4
    exact ⟨σ, (le_csInf (he.mono inFace_visit) hb).trans (h3 _ (entry_some ⟨σ, hb⟩)), hσ⟩

/-- **The cuts exhaust the visits.** -/
theorem upto_cofinal (he : Enters U q C) (ht : t ∈ Ray.visitTimes U q C) : ∃ n, t ≤ upto U q C n := by
  by_cases hl : Leaves U q C
  · have hu : upto U q C 0 = sSup (Ray.visitTimes U q C) := ite_eq_left hl
    obtain ⟨m, hm⟩ := hl
    exact ⟨0, by rw [hu, hm.csSup_eq]; exact hm.2 ht⟩
  · obtain ⟨n, hn⟩ := H.fine.walks.level ht.2
    exact ⟨n, (le_of_lt hn).trans (upto_stays (n := n) H.fine he hl).2.1⟩

theorem upto_mono (he : Enters U q C) {i j : ℕ} (hij : i ≤ j) : upto U q C i ≤ upto U q C j := by
  unfold upto
  split_ifs with hl hb
  · exact le_rfl
  · obtain ⟨n, hn⟩ := H.fine.walks.level (inf_alive he hb)
    refine csInf_le_csInf ⟨sInf (Ray.visitTimes U q C), fun t ht => ht.1⟩ ⟨Ray.endTime U q (max j n), ?_, N25_6Fin.endTime_alive _, ?_⟩ fun t ht =>
      ⟨ht.1, ht.2.1, fun h => ht.2.2 (exh_mono H.fine hij h)⟩
    · exact (le_of_lt hn).trans (H.fine.walks.past (le_max_right j n)).1
    · rw [N27_6Fin.atPoint_zero]
      exact fun h => at_exit H.fine (exh_mono H.fine (le_max_left j n) h)
  · exact (H.fine.walks.past hij).1

theorem pieces_prefix (ht : t ∈ Ray.visitTimes U q d.C) (hst : s ≤ t)
    (hs : ∀ u, entry U q d.C = some u → u ≤ s) :
    (Ray.betweenCuts U q (entry U q d.C) s).Prefix (Ray.betweenCuts U q (entry U q d.C) t) :=
  cut_prefix H.fine ht.2 hst hs

/-- **The response records the face.** -/
theorem records (hd : d.valid p U a) (he : Enters U q d.C) : Ray.recordsFace U q d.C (resp U q d.C) := by
  refine ⟨H.ord_visits hd, ⟨fun h => of_decide_eq_true h, fun h => decide_eq_true h⟩, Subset.antisymm ?_ ?_⟩
  · rintro c ⟨i, hi⟩
    exact ⟨_, H.upto_visit hd he i, hi⟩
  · rintro c ⟨t, ht, hc⟩
    obtain ⟨n, hn⟩ := H.upto_cofinal he ht
    exact ⟨n, prefix_trans hc (H.pieces_prefix (H.upto_visit hd he n) hn (entry_le ht))⟩

/-- **The end of a finished visit.** -/
theorem ends (hd : d.valid p U a) (he : Enters U q d.C) (hl : Leaves U q d.C) :
    ∃ v, d.closes = some v ∧ ∃ b, (resp U q d.C).endsAt b ∧ b.finish = pt (Ray.atPoint U 0 a v.1) := by
  obtain ⟨v, hv, σ, hh⟩ := (H.leaves_iff hd).1 hl
  have hu : ∀ n, upto U q d.C n = σ := fun n => by
    have : upto U q d.C n = sSup (Ray.visitTimes U q d.C) := ite_eq_left hl
    rw [this, (H.greatest hd hv hh).csSup_eq]
  refine ⟨v, hv, (resp U q d.C).pieces 0, ⟨decide_eq_true hl, ⟨0, prefix_refl _⟩, ?_⟩, ?_⟩
  · rintro c ⟨i, hi⟩
    have h1 : (resp U q d.C).pieces i = (resp U q d.C).pieces 0 := by
      show Ray.betweenCuts U q _ (upto U q d.C i) = Ray.betweenCuts U q _ (upto U q d.C 0)
      rw [hu, hu]
    rwa [h1] at hi
  · have h1 := H.upto_visit hd he 0
    refine (cut_finish H.fine h1.2 (entry_le h1)).trans ?_
    have hp := (hd.2.2.1 v hv).1
    rw [hu, N27_6Fin.atPoint_zero]
    show pt (posAt U q σ) = pt (posAt U a v.1)
    rw [← H.fine.walks.exp_logPath hh.1 (H.fine.ne_zero hh.1), hh.2, H.r.fine.walks.exp_logPath hp.1 (H.r.fine.ne_zero hp.1)]

/-- **The response is valid.** -/
theorem resp_valid (hd : d.valid p U a) (he : Enters U q d.C) : (resp U q d.C).valid U := by
  refine ⟨fun n m hnm => ?_, fun n => ?_, ?_⟩
  · exact H.pieces_prefix (H.upto_visit hd he m) (H.upto_mono he hnm) (entry_le (H.upto_visit hd he n))
  · have h1 := H.upto_visit hd he n
    have h2 := cut_trace H.fine h1.2 (entry_le h1)
    refine ⟨fun z hz => ?_, fun h => ?_⟩
    · rcases h2 hz with h3 | ⟨r, hr, h3⟩
      · rw [OnePoint.coe_injective h3]; exact H.r.zero
      · rw [← OnePoint.coe_injective h3]; exact H.fine.walks.pos_mem (low_alive h1.2 hr)
    · rcases h2 h with h3 | ⟨r, -, h3⟩
      · exact OnePoint.coe_ne_infty _ h3.symm
      · exact OnePoint.coe_ne_infty _ h3
  · by_cases hl : Leaves U q d.C
    · have h1 : (resp U q d.C).closed = true := decide_eq_true hl
      rw [ite_eq_left h1]
      obtain ⟨-, -, b, hb, -⟩ := H.ends hd he hl
      exact ⟨b, hb⟩
    · have h1 : ¬ (resp U q d.C).closed = true := fun h => hl (of_decide_eq_true h)
      rw [ite_eq_right h1]
      intro K hKU hK
      obtain ⟨T, hT, h2⟩ := H.esc K hKU hK
      obtain ⟨n, hn⟩ := H.fine.walks.level hT
      refine ⟨n, fun j hj => disjoint_left.2 fun z hz hzK => ?_⟩
      have h3 := H.upto_visit hd he n
      have h4 := H.upto_visit hd he j
      obtain ⟨r, hr, h5⟩ := cut_after H.fine h4.2 (H.upto_mono he hj) (entry_le h3) hz
      refine h2 r (low_alive h4.2 hr.2) ?_ (by rw [OnePoint.coe_injective h5]; exact hzK)
      exact (hn.trans_le (upto_stays (n := n) H.fine he hl).2.1).trans_le hr.1

/-- **Before a face which is not entered there is a face which is entered and not left.** -/
theorem stuck {D₀ : Window → SlitFace} (hD : SlitFace.decomposition p U a D₀) (hC : Face U a C) (hn : ¬ Enters U q C) :
    ∃ V, Face U a V ∧ (D₀ V).inOrder (D₀ C) ∧ Enters U q V ∧ ¬ Leaves U q V := by
  have hd := face_valid hD hC
  have hdC := face_C hD hC
  have hn' : ¬ Enters U q (D₀ C).C := by rwa [hdC]
  rw [H.enters_iff hd] at hn'
  push Not at hn'
  obtain ⟨u, hu, hnu⟩ := hn'
  obtain ⟨T, hT, hoff⟩ := H.end_off (hd.2.1 u hu) hnu
  obtain ⟨t₀, ht₀, hTt⟩ := H.later hT
  have ho : IsOpen (points U \ Ray.rangeAt U 0 a) := H.r.open_off
  have hA : ∀ t ∈ Alive U q, T < t → posAt U q t ∈ points U \ Ray.rangeAt U 0 a := fun t ht h => ⟨H.fine.walks.pos_mem ht, hoff t ht h⟩
  set V : Window := ⟨connectedComponentIn (points U \ Ray.rangeAt U 0 a) (posAt U q t₀), ho.connectedComponentIn⟩ with hVd
  have hV : Face U a V := ⟨_, hA t₀ ht₀ hTt, rfl⟩
  have hin : ∀ t ∈ Alive U q, T < t → t ∈ Ray.inFace U q V := by
    intro t ht h
    refine mem_inFace.2 ⟨ht, ?_⟩
    have hsub : posAt U q '' uIcc t₀ t ⊆ points U \ Ray.rangeAt U 0 a := by
      rintro _ ⟨r, hr, rfl⟩
      exact hA r (low_alive (live_max ht₀ ht) hr.2) (lt_of_lt_of_le (lt_min hTt h) hr.1)
    have hpc : IsPreconnected (posAt U q '' uIcc t₀ t) := isPreconnected_uIcc.image _ fun r hr =>
      (H.fine.walks.continuousAt_pos (low_alive (live_max ht₀ ht) hr.2)).continuousWithinAt
    exact hpc.subset_connectedComponentIn (mem_image_of_mem _ left_mem_uIcc) hsub (mem_image_of_mem _ right_mem_uIcc)
  have heV : Enters U q V := ⟨t₀, hin t₀ ht₀ hTt⟩
  have hlV : ¬ Leaves U q V := by
    rintro ⟨m, hm⟩
    have h1 : t₀ ≤ m := hm.2 (inFace_visit (hin t₀ ht₀ hTt))
    obtain ⟨t, ht, hmt⟩ := H.later hm.1.2
    exact absurd (hm.2 (inFace_visit (hin t ht (hTt.trans_le (h1.trans hmt.le))))) (not_le.2 hmt)
  refine ⟨V, hV, ?_, heV, hlV⟩
  rcases hD.2 V C hV hC (fun h => hn (h ▸ heV)) with h | h
  · exact h
  · exfalso
    have hVv := face_valid hD hV
    obtain ⟨v, u', h1, h2, h3⟩ := H.hit_order hd hVv h
    rw [← face_C hD hV] at heV
    obtain ⟨σ, hσ⟩ := (H.enters_iff hVv).1 heV u' h2
    obtain ⟨σ', -, h4⟩ := h3 σ hσ
    obtain ⟨σ'', -, h5⟩ := H.open_hit hd hu h1 h4
    exact hnu σ'' h5

/-- **The second ray runs through the faces in their order.** -/
theorem passes {D₀ : Window → SlitFace} (hD : SlitFace.decomposition p U a D₀) (hesc : Ray.escapes U 0 q) : Passes U a q D₀ where
  escapes := hesc
  dense := fun t ht => mem_closure_iff.2 fun O hO htO => by
    have ht : t ∈ Alive U q := ht
    obtain ⟨t', ht', htt'⟩ := H.later ht
    obtain ⟨r, hr, hrO⟩ := exists_Ico_subset_of_mem_nhds (hO.mem_nhds htO) ⟨t + 1, by linarith⟩
    obtain ⟨x, hx, hoff⟩ := H.off (lt_min htt' hr) (low_alive ht' (show min t' r ≤ t' from min_le_left _ _))
    have h6 := lt_min_iff.1 hx.2
    have hxA : x ∈ Alive U q := low_alive ht' h6.1.le
    refine ⟨x, hrO ⟨hx.1.le, h6.2⟩, hxA, ?_⟩
    rw [N27_6Fin.atPoint_zero]
    exact ⟨H.fine.walks.pos_mem hxA, hoff⟩
  records := fun C hC he => by
    have h := H.records (face_valid hD hC)
    rw [face_C hD hC] at h; exact h he
  valid := fun C hC he => by
    have h := H.resp_valid (face_valid hD hC)
    rw [face_C hD hC] at h; exact h he
  ends := fun C hC he hl => by
    have h := H.ends (face_valid hD hC)
    rw [face_C hD hC] at h; exact h he hl
  before := fun C V hC hV hVC he => by
    have h1 := (H.enters_iff (face_valid hD hC)).1 (by rwa [face_C hD hC])
    obtain ⟨v, u, h2, h3, h4⟩ := H.hit_order (face_valid hD hV) (face_valid hD hC) hVC
    obtain ⟨σ, hσ⟩ := h1 u h3
    obtain ⟨σ', -, h5⟩ := h4 σ hσ
    have h6 := H.greatest (face_valid hD hV) h2 h5
    rw [face_C hD hV] at h6
    exact ⟨closure_nonempty_iff.1 ⟨σ', h6.1.1⟩, σ', h6⟩
  stuck := fun C hC hn => H.stuck hD hC hn
  order := fun C V hC hV hCV s hs t ht => by
    rw [← face_C hD hC] at hs
    rw [← face_C hD hV] at ht
    obtain ⟨v, u, h2, h3, h4⟩ := H.hit_order (face_valid hD hC) (face_valid hD hV) hCV
    obtain ⟨σ, h5, h6⟩ := ((H.face_iff (face_valid hD hV)).1 ht).2.2.1 u h3
    obtain ⟨σ', h7, h8⟩ := h4 σ h6
    by_contra! hc
    exact ((H.face_iff (face_valid hD hC)).1 hs).2.2.2 v h2 σ' (h7.trans (h5.le.trans hc)) h8

end Two
end IGBlueprint.Lib.N37_4Fin
