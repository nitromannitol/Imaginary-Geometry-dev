import IGBlueprint.Lib.N11_4SrkTim

/-! # Node 11.4: `ProgStep`

`progStep`: **a walk of `Mid` has a next stroke**: the piece of its arc from the end of the path up to the first time at the gate of the other end or on the dead flank
(`first_time`). It does not end in a window, but at the gate of a boxed end: near an end without a box the arc is on the dead flank already before (`early`), and near a
boxed end the flank is not dead (`bank_box`). -/

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

noncomputable section

namespace IGBlueprint.Lib.N11_4Srk
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4Sde IGBlueprint.Lib.N11_4Sda IGBlueprint.Lib.N11_4Sdg
open IGBlueprint.Lib.N7_3Fin (realPt_mem map_facts trace_join)
open IGBlueprint.Lib.N11_4Sch (fp wal_mem Live Cut)
open IGBlueprint.Lib.N11_4Sdm (wnd wal ded core Pt)
open IGBlueprint.Lib.N11_4Shb (Spot ProgStep pre_sub pre_start arc_start way_eq front_path way_fin gate_wnd wnd_dj arc_meet over_arc)

local notation "I" => unitInterval

variable {A : Scheme} {Φ : Strand A} {x y c m : Curve} {w : Wall} {φ : SphereMap} {Dm : ℝ} {n : ℕ} {B : ℝ}

/-- **Where a stroke starts** the walk is off the window of the other end and not on the dead flank. -/
theorem live_off (S : N11_4Sch.Site Φ Dm) (W : Wk Φ n B x y w φ c) {z : Pt} (h : Live Φ w φ x y (Φ.front c) m z) :
    m.finish ∉ wnd Φ Φ.b ∧ ¬Dd Φ w φ m.finish := by
  have b := W.sp.bd.bed
  rcases h.mode with ⟨-, hb, h1, -⟩ | ⟨-, -, hF, c', h1, h2, h3, -⟩
  · have e : m.finish ∈ wnd Φ Φ.a := by
      rw [h1, N11_4Sch.const_finish, (front_path S.geo c).2]
      exact (gate_wnd S.geo _).2 W.mid.dep.hit
    refine ⟨fun h2 => disjoint_left.1 (wnd_dj S.geo) e h2, ?_⟩
    rintro ⟨r, r0, er, hv⟩
    exact absurd (N11_4Shm.bank_box S.hp (N11_4Shm.clear_a S).1 W.sp.mid.1 W.sp.bef b hb r0 (by rw [er] at e; exact e)).2 (not_lt.2 hv)
  · refine ⟨fun h => hF.fin (Or.inr h), ?_⟩
    rintro ⟨r, r0, er, hv⟩
    have L := N11_4Sch.lane_of W.sp.mid.1 b
    obtain ⟨hh, T⟩ := runs_st S.hk b.valid h1
    have hp : φ c'.past.finish = m.finish := by
      rw [← way_fin S.geo h.way h.link, ← h3]; exact (map_facts T.trav.walk.sub L.chart.2).2.1.symm
    have tip : c'.past.finish = realPt ((sd Φ).sign * r) := L.inj (T.trav.walk.sub (N7_3Fin.finish_mem _)) (realPt_mem _) (hp.trans er)
    exact absurd ((N11_4Shd.ready_iff S.hk T tip).1 h2) (not_lt.2 hv)

/-- One walk. -/
theorem prog_of (S : N11_4Sch.Site Φ Dm) (W : Wk Φ n B x y w φ c) {z : Pt} (h : Live Φ w φ x y (Φ.front c) m z) (hm : m.Prefix (Φ.arc c)) :
    ∃ σ, Cut Φ x y (Φ.front c) m σ ∧ (m.join σ).Prefix (Φ.arc c) := by
  have G := S.geo
  have hx := W.sp.mid.1
  have b := W.sp.bd.bed
  have F := arc_facts S W
  have sC := W.mid.simple
  obtain ⟨o1, o2⟩ := live_off S W h
  obtain ⟨τ, hτ, rfl⟩ := hm
  rw [N1_1J.part_finish] at o1 o2
  obtain ⟨t, tI, ht, hD, hf⟩ := first_time S W hτ (fun h => o1 ((gate_wnd G _).1 h)) o2
  set C := Φ.arc c with hC
  have I1 : (1 : ℝ) ∈ I := ⟨zero_le_one, le_rfl⟩
  have ej : (C.part 0 τ).join (C.part τ t) = C.part 0 t := N60_4Fin.join_adj C hτ.1 ht.le
  have tr : (C.part τ t).trace = C.run '' Icc τ t := N15_1.trace_part C hτ.1 ht.le tI.2
  have sub : (C.part τ t).trace ⊆ C.trace := by
    rw [tr]; rintro _ ⟨s, hs, rfl⟩; exact ⟨s, ⟨hτ.1.trans hs.1, hs.2.trans tI.2⟩, rfl⟩
  have es : (C.part τ t).start = C.run τ := N31_6.start_part C _ _
  have ef : (C.part τ t).finish = C.run t := N1_1J.part_finish _ _ _
  have pre : (C.part 0 t).Prefix C := ⟨t, tI, rfl⟩
  -- the windows
  have wa : C.run t ∉ wnd Φ Φ.a := fun h1 => by
    by_cases hb : Boxed Φ.i Φ.a Φ.u
    · rcases hD with h2 | ⟨r, r0, er, hv⟩
      · exact disjoint_left.1 (wnd_dj G) h1 ((gate_wnd G _).1 h2)
      · exact absurd (N11_4Shm.bank_box S.hp (N11_4Shm.clear_a S).1 hx W.sp.bef b hb r0 (by rw [er] at h1; exact h1)).2 (not_lt.2 hv)
    · obtain ⟨s, h2, h3, h4⟩ := early S W (Or.inl rfl) hb hτ.1 ht tI.2 h1
      exact (hf s h2.le h3).2 h4
  have free : ¬Boxed Φ.i Φ.b Φ.u → ∀ s, τ ≤ s → s ≤ t → C.run s ∉ wnd Φ Φ.b := fun hb s h1 h2 h3 => by
    rcases h1.eq_or_lt with rfl | h1
    · exact o1 h3
    · obtain ⟨s', h4, h5, h6⟩ := early S W (Or.inr rfl) hb hτ.1 h1 (h2.trans tI.2) h3
      exact (hf s' h4.le (h5.trans_le h2)).2 h6
  refine ⟨C.part τ t, ⟨N4_5B.simple_part sC hτ.1 ht tI.2, by rw [es, N1_1J.part_finish], W.fair.off.mono_left (sub.trans F.sub), ?_, ?_, ?_, ?_⟩, by rw [ej]; exact pre⟩
  · -- the walk does not come back to its path
    rintro q ⟨h1, h2⟩
    have h2 := pre_sub (N11_4Shb.thr_pre _ _) h2
    rw [way_eq G, trace_join ((arc_start c).trans (N31_6.start_part C _ _ |>.trans (by rfl)).symm)] at h2
    rw [mem_singleton_iff, es]
    rcases h2 with h2 | h2
    · have h3 : q = C.run 0 := F.meet ⟨h2, sub h1⟩
      rw [tr] at h1
      obtain ⟨s, hs, rfl⟩ := h1
      have h4 : s = 0 := sC ⟨hτ.1.trans hs.1, hs.2.trans tI.2⟩ ⟨le_rfl, zero_le_one⟩ h3
      rw [show τ = s from le_antisymm hs.1 (h4 ▸ hτ.1)]
    · rw [tr] at h1
      rw [N15_1.trace_part C le_rfl hτ.1 hτ.2] at h2
      obtain ⟨s, hs, rfl⟩ := h1
      obtain ⟨s', hs', e⟩ := h2
      have h4 : s' = s := sC ⟨hs'.1, hs'.2.trans hτ.2⟩ ⟨hτ.1.trans hs.1, hs.2.trans tI.2⟩ e
      rw [show τ = s from le_antisymm hs.1 (h4 ▸ hs'.2)]
  · -- the first point
    rintro q ⟨h1, h2⟩
    have h1' := sub h1
    rw [tr] at h1
    obtain ⟨s, hs, rfl⟩ := h1
    rw [mem_singleton_iff, ef]
    rcases hs.2.eq_or_lt with h3 | h3
    · rw [h3]
    · refine absurd h2 ?_
      rintro (h4 | ⟨h4, h5, -⟩)
      · exact (hf s hs.1 h3).1 h4
      · obtain ⟨r, r0, er⟩ := seen S W h1' (Or.inl h4)
        rw [er] at h5
        exact (hf s hs.1 h3).2 ⟨r, r0, er, (N11_4Shj.ded_fp S.hp W.sp.bef hx W.sp.bd r0).1 h5⟩
  · rw [ej]
    exact N11_4Shm.sofar_pre G W.mid pre (by rw [N1_1J.part_finish]; exact wa)
  · rw [ej, ef]
    by_cases hV : C.run t ∈ Φ.V Φ.b
    · left
      have hb : Boxed Φ.i Φ.b Φ.u := by
        by_contra hb
        exact free hb t ht.le le_rfl ((gate_wnd G _).1 hV)
      have h1 : t = 1 := sC tI I1 (arc_meet G c ⟨⟨t, tI, rfl⟩, hV⟩)
      have h2 := over_arc G W.fair.simple W.mid
      rw [h1, N1_1.part_zero_one, ← h1]
      exact ⟨hb, hV, h2.2.1, h2.2.2.2⟩
    · right
      obtain ⟨r, r0, er, hv⟩ := hD.resolve_left hV
      have wb : C.run t ∉ wnd Φ Φ.b := fun h1 => by
        by_cases hb : Boxed Φ.i Φ.b Φ.u
        · exact absurd (N11_4Shm.bank_box S.hp (N11_4Shm.clear_a S).2 hx W.sp.bef b hb r0 (by rw [er] at h1; exact h1)).2 (not_lt.2 hv)
        · exact free hb t ht.le le_rfl h1
      refine ⟨er ▸ wal_mem hx b r0.le, er ▸ (N11_4Shj.ded_fp S.hp W.sp.bef hx W.sp.bd r0).2 hv, not_or.2 ⟨wa, wb⟩, ?_⟩
      by_cases hb : Boxed Φ.i Φ.b Φ.u
      · refine (N11_4Shm.off_box S hb W.mid pre (by rw [N1_1J.part_finish]; exact wb)).mono_left ?_
        rw [tr, N15_1.trace_part C le_rfl tI.1 tI.2]
        exact image_mono (Icc_subset_Icc hτ.1 le_rfl)
      · rw [tr]
        refine disjoint_left.2 ?_
        rintro _ ⟨s, hs, rfl⟩ h1
        unfold core at h1
        rw [ite_eq_right hb] at h1
        exact free hb s hs.1 hs.2 h1

/-- One environment. -/
theorem prog_ae (S : N11_4Sch.Site Φ Dm) (P : Spot Φ n B x y w φ) : ∀ᵐ c ∂N11_4Shb.wlk Φ w φ, Φ.Mid y c → ∀ m z, Live Φ w φ x y (Φ.front c) m z →
    m.Prefix (Φ.arc c) → ∃ σ, Cut Φ x y (Φ.front c) m σ ∧ (m.join σ).Prefix (Φ.arc c) := by
  have L := N11_4Sch.lane_of P.mid.1 P.bd.bed
  have ho : ∀ᵐ c ∂N11_4Shb.wlk Φ w φ, c.Simple → InOrder (sd Φ) φ c := ae_order S.hk P.bd.bed.valid L.chart.2 L.inj
  filter_upwards [N11_4Shm.spot_fair S P, ho] with c h1 h2 hM m z hl hm
  exact prog_of S ⟨P, h1, h2 h1.simple, hM⟩ hl hm

/-- **`ProgStep` holds.** -/
theorem progStep (i : Bool) (k : ℝ) (p : Profile) : ProgStep i k p := fun _ _ _ _ _ =>
  Eventually.of_forall fun _ _ _ _ _ _ _ _ => ⟨(), 0, fun _ _ _ _ S _ _ _ _ P => prog_ae S P⟩

end IGBlueprint.Lib.N11_4Srk

end
