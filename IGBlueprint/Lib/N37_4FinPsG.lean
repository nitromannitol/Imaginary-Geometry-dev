import IGBlueprint.Lib.N37_4FinPsF

/-!
# Node 37.4: visits of the faces

`Two.face_iff`: the times in a face. `Two.visit_iff`: the times of the visits. `Two.leaves_iff`: a face is left exactly if its closing is
visited. `Two.stuck`: before a face which is not entered there is a face which is entered and not left.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology

namespace IGBlueprint.Lib.N37_4Fin
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N25_6Fin
open IGBlueprint.Lib.N28_2Fin (low_alive)

variable {U : Window} {a q : Ray} {s t u σ σ' : ℝ} {w w' v : ℝ × ℝ} {d b : SlitFace} {p : Seed}

namespace Two
variable (H : Two U a q)
include H

/-- **The times in a face.** -/
theorem face_iff (hd : d.valid p U a) : t ∈ Ray.inFace U q d.C ↔ t ∈ Alive U q ∧ posAt U q t ∉ Ray.rangeAt U 0 a ∧
    (∀ u, d.opens = some u → ∃ σ < t, Hit U a q u σ) ∧ ∀ v, d.closes = some v → ∀ σ ≤ t, ¬ Hit U a q v σ := by
  rw [mem_inFace]
  refine and_congr_right fun ht => ?_
  rcases hv : d.closes with _ | v
  · rw [H.last_iff hd hv ht]
    exact ⟨fun h => ⟨h.1, h.2, fun v hv => by simp at hv⟩, fun h => ⟨h.1, h.2.1⟩⟩
  · rw [H.closed_iff hd hv ht]
    exact ⟨fun h => ⟨h.1, h.2.1, fun w hw => by obtain rfl := Option.some.inj hw; exact h.2.2⟩, fun h => ⟨h.1, h.2.1, h.2.2 v rfl⟩⟩

/-- The opening is visited before the closing. -/
theorem open_hit (hd : d.valid p U a) (hu : d.opens = some w) (hv : d.closes = some v) (h : Hit U a q v σ) : ∃ σ' < σ, Hit U a q w σ' :=
  H.hit_before (hd.2.1 w hu) (hd.2.2.1 v hv).1 ((hd.2.2.1 v hv).2.1 w hu).1 h

/-- **The times of the visits.** -/
theorem visit_iff (hd : d.valid p U a) : t ∈ Ray.visitTimes U q d.C ↔ t ∈ Alive U q ∧
    (∀ u, d.opens = some u → ∃ σ ≤ t, Hit U a q u σ) ∧ ∀ v, d.closes = some v → ∀ σ < t, ¬ Hit U a q v σ := by
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨h2, fun u hu => ?_, fun v hv σ hσ hh => ?_⟩
    · obtain ⟨s, hs⟩ := closure_nonempty_iff.1 ⟨t, h1⟩
      obtain ⟨-, -, h3, -⟩ := (H.face_iff hd).1 hs
      obtain ⟨σ, -, hh⟩ := h3 u hu
      refine ⟨σ, closure_minimal (s := Ray.inFace U q d.C) (t := Ici σ) (fun r hr => ?_) isClosed_Ici h1, hh⟩
      obtain ⟨-, -, h4, -⟩ := (H.face_iff hd).1 hr
      obtain ⟨σ', h5, hh'⟩ := h4 u hu
      exact (H.hit_unique hh hh' ▸ h5).le
    · obtain ⟨s, hs, hsF⟩ := mem_closure_iff.1 h1 (Ioi σ) isOpen_Ioi hσ
      exact ((H.face_iff hd).1 hsF).2.2.2 v hv σ (le_of_lt hs) hh
  · rintro ⟨h1, h2, h3⟩
    refine ⟨?_, h1⟩
    by_cases h4 : ∃ v, d.closes = some v ∧ Hit U a q v t
    · obtain ⟨v, hv, hh⟩ := h4
      refine mem_closure_iff.2 fun O hO htO => ?_
      obtain ⟨l, hl, hlO⟩ := exists_Ioc_subset_of_mem_nhds (hO.mem_nhds htO) ⟨t - 1, by linarith⟩
      obtain ⟨l', hl', h5⟩ : ∃ l' < t, ∀ u, d.opens = some u → ∃ σ ≤ l', Hit U a q u σ := by
        rcases ho : d.opens with _ | u
        · exact ⟨t - 1, by linarith, fun u hu => by simp at hu⟩
        · obtain ⟨σ, hσ, hh'⟩ := H.open_hit hd ho hv hh
          exact ⟨σ, hσ, fun u' hu' => by obtain rfl := Option.some.inj hu'; exact ⟨σ, le_rfl, hh'⟩⟩
      obtain ⟨x, hx, hoff⟩ := H.off (max_lt hl hl') h1
      refine ⟨x, hlO ⟨(le_max_left _ _).trans_lt hx.1, hx.2.le⟩, (H.face_iff hd).2 ⟨low_alive h1 hx.2.le, hoff, fun u hu => ?_, fun v' hv' σ hσ => ?_⟩⟩
      · obtain ⟨σ, hσ, hh'⟩ := h5 u hu
        exact ⟨σ, hσ.trans_lt ((le_max_right _ _).trans_lt hx.1), hh'⟩
      · exact h3 v' hv' σ (hσ.trans_lt hx.2)
    · refine mem_closure_iff.2 fun O hO htO => ?_
      obtain ⟨t', ht', htt'⟩ := H.later h1
      obtain ⟨r, hr, hrO⟩ := exists_Ico_subset_of_mem_nhds (hO.mem_nhds htO) ⟨t + 1, by linarith⟩
      obtain ⟨r', hr', h5⟩ : ∃ r' > t, ∀ v, d.closes = some v → ∀ σ < r', ¬ Hit U a q v σ := by
        by_cases h6 : ∃ v, d.closes = some v ∧ ∃ σ, Hit U a q v σ
        · obtain ⟨v, hv, σ, hh⟩ := h6
          refine ⟨σ, ?_, fun v' hv' σ' hσ' hh' => ?_⟩
          · by_contra! hc
            rcases hc.eq_or_lt with rfl | hc
            · exact h4 ⟨v, hv, hh⟩
            · exact h3 v hv σ hc hh
          · obtain rfl := Option.some.inj (hv.symm.trans hv')
            exact hσ'.ne (H.hit_unique hh' hh)
        · exact ⟨t + 1, by linarith, fun v hv σ _ hh => h6 ⟨v, hv, σ, hh⟩⟩
      obtain ⟨x, hx, hoff⟩ := H.off (lt_min htt' (lt_min hr hr')) (low_alive ht' (show min t' (min r r') ≤ t' from min_le_left _ _))
      have h6 := lt_min_iff.1 hx.2
      have h7 := lt_min_iff.1 h6.2
      refine ⟨x, hrO ⟨hx.1.le, h7.1⟩, (H.face_iff hd).2 ⟨low_alive ht' h6.1.le, hoff, fun u hu => ?_, fun v hv σ hσ => ?_⟩⟩
      · obtain ⟨σ, hσ, hh⟩ := h2 u hu
        exact ⟨σ, hσ.trans_lt hx.1, hh⟩
      · exact h5 v hv σ (hσ.trans_lt h7.2)

omit H in
theorem enters_of (h : t ∈ Ray.visitTimes U q d.C) : Enters U q d.C := closure_nonempty_iff.1 ⟨t, h.1⟩

/-- **The visit of the closing is the last one.** -/
theorem greatest (hd : d.valid p U a) (hv : d.closes = some v) (h : Hit U a q v σ) : IsGreatest (Ray.visitTimes U q d.C) σ := by
  refine ⟨(H.visit_iff hd).2 ⟨h.1, fun u hu => ?_, fun v' hv' σ' hσ' hh' => ?_⟩, fun t ht => ?_⟩
  · obtain ⟨σ', h1, h2⟩ := H.open_hit hd hu hv h
    exact ⟨σ', h1.le, h2⟩
  · obtain rfl := Option.some.inj (hv.symm.trans hv')
    exact hσ'.ne (H.hit_unique hh' h)
  · by_contra! hc
    exact ((H.visit_iff hd).1 ht).2.2 v hv σ hc h

/-- **A face is left exactly if its closing is visited.** -/
theorem leaves_iff (hd : d.valid p U a) : Leaves U q d.C ↔ ∃ v, d.closes = some v ∧ ∃ σ, Hit U a q v σ := by
  refine ⟨fun ⟨m, hm⟩ => ?_, fun ⟨v, hv, σ, h⟩ => ⟨σ, H.greatest hd hv h⟩⟩
  by_contra! hc
  obtain ⟨h1, h2, -⟩ := (H.visit_iff hd).1 hm.1
  obtain ⟨t, ht, hmt⟩ := H.later h1
  refine absurd (hm.2 ((H.visit_iff hd).2 ⟨ht, fun u hu => ?_, fun v hv σ _ => hc v hv σ⟩)) (not_le.2 hmt)
  obtain ⟨σ, h3, h4⟩ := h2 u hu
  exact ⟨σ, h3.trans hmt.le, h4⟩

/-- A face is entered if its opening is visited. -/
theorem enters_iff (hd : d.valid p U a) : Enters U q d.C ↔ ∀ u, d.opens = some u → ∃ σ, Hit U a q u σ := by
  constructor
  · rintro ⟨t, ht⟩ u hu
    obtain ⟨σ, -, h⟩ := ((H.face_iff hd).1 ht).2.2.1 u hu
    exact ⟨σ, h⟩
  · intro h
    by_cases h1 : ∃ v, d.closes = some v ∧ ∃ σ, Hit U a q v σ
    · obtain ⟨v, hv, σ, hh⟩ := h1
      exact enters_of (H.greatest hd hv hh).1
    · push Not at h1
      rcases ho : d.opens with _ | u
      · exact enters_of ((H.visit_iff hd).2 ⟨N25_6Fin.endTime_alive 0, fun u hu => by rw [ho] at hu; simp at hu, fun v hv σ _ => h1 v hv σ⟩)
      · obtain ⟨σ, hh⟩ := h u ho
        exact enters_of ((H.visit_iff hd).2 ⟨hh.1, fun u' hu' => by
          obtain rfl := Option.some.inj (ho.symm.trans hu'); exact ⟨σ, le_rfl, hh⟩, fun v hv σ _ => h1 v hv σ⟩)

/-- The closing of an earlier face is visited before the opening of a later one. -/
theorem hit_order (hd : d.valid p U a) (hb : b.valid p U a) (h : d.inOrder b) :
    ∃ v u, d.closes = some v ∧ b.opens = some u ∧ ∀ σ, Hit U a q u σ → ∃ σ' ≤ σ, Hit U a q v σ' := by
  obtain ⟨v, u, h1, h2, h3⟩ := h
  refine ⟨v, u, h1, h2, fun σ hh => ?_⟩
  rcases h3 with rfl | h3
  · exact ⟨σ, le_rfl, hh⟩
  · obtain ⟨σ', h4, h5⟩ := H.hit_before (hd.2.2.1 v h1).1 (hb.2.1 u h2) h3.1 hh
    exact ⟨σ', h4.le, h5⟩

/-- **If a pinch is never visited, the second ray is in the end off the first ray.** -/
theorem end_off (hw : pinchAt U a w) (hn : ∀ σ, ¬ Hit U a q w σ) : ∃ T ∈ Alive U q, ∀ t ∈ Alive U q, T < t → posAt U q t ∉ Ray.rangeAt U 0 a := by
  set T₀ := max w.1 w.2 with hT₀
  have hT₀A : T₀ ∈ Alive U a := live_max hw.1 hw.2.1
  have key : ∀ T, T₀ ≤ T → ∀ e, Mate U a T e → e.trace T₀ = insert 0 (posAt U a '' Iic T₀) := by
    intro T hT e m
    have h1 : posAt U a '' Iic T₀ = e.η '' Iic T₀ := image_congr fun t ht => m.eta H.r.fine (ht.trans hT)
    rw [h1]; rfl
  obtain ⟨e₀, m₀⟩ := H.r.mate T₀ hT₀A
  have hK : IsCompact (insert 0 (posAt U a '' Iic T₀)) := by
    rw [← key T₀ le_rfl e₀ m₀]
    exact m₀.trace_compact
  obtain ⟨T, hT, h1⟩ := H.esc _ (by
    rintro _ (rfl | ⟨t, ht, rfl⟩)
    · exact H.r.zero
    · exact H.r.fine.walks.pos_mem (low_alive hT₀A ht)) hK
  refine ⟨T, hT, fun t ht hTt hr => ?_⟩
  have h2 := h1 t ht hTt
  rcases H.r.range_iff.1 hr with h3 | ⟨y, hy, h3⟩
  · exact h2 (Or.inl h3)
  have hT' := live_max hT₀A hy
  have l0 : T₀ ≤ max T₀ y := le_max_left _ _
  obtain ⟨e, k, D⟩ := H.duo _ hT' t ht
  have hct := D.contact hw ((le_max_left _ _).trans l0) ((le_max_right _ _).trans l0)
  obtain ⟨σ, hσ⟩ := D.exists_time hct
  have h4 : t ≤ σ := by
    by_contra! hc
    exact hn σ ((D.hit_iff ((le_max_left _ _).trans l0) hc.le).2 hσ)
  have hat := D.at_time H.fine (le_refl t)
  have hG := D.early_gap hct (le_max_left _ _) (le_max_right _ _) hσ h4 (by rw [← hat, key _ l0 e D.m]; exact h2)
  refine D.gap_slit hG (Or.inr ⟨y, ?_⟩)
  rw [← hat, h3, D.m.eta H.r.fine (le_max_right _ _)]

end Two
end IGBlueprint.Lib.N37_4Fin
