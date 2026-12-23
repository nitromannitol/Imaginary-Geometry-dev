import IGBlueprint.Lib.N77_3FinThr
import IGBlueprint.Lib.N77_3FinRst

/-!
# Node 77.3: two linked stopped paths

`Ok w D a`: what holds for almost every stage of a ready word. `link`: let the path of a stage `c` of `w`, up to its first
visit of `D`, which contains the far part of the line, be read by the inclusion `F` as the path of a stage `d` of `v` up to
its first visit of `D'`. Then both paths end at this point, or both continue, and in the last case the two restarted laws
are the same up to a dilation. A path which ends does so because a sum at the tip is at most `-2`; this sum is the same for
the two paths.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped Classical Real NNReal ENNReal

namespace IGBlueprint.Lib.N77_3Fin.Sup

open IGBlueprint IGBlueprint.Lib.N6_4Fin
open IGBlueprint.Lib.N10_6Fin (ES Tm Gd ES_spec of_hit)
open IGBlueprint.Lib.N4_6ClosedHit (closedHit closedHit_valid first_hits)
open IGBlueprint.Lib.StrongMarkov (cutM rpathAt)

local notation "farL" => N6_4Fin.far

variable {F : SphereMap} {a b k j j' : ℝ} {w v : Word} {V V' D : Set Sph}

/-- What holds for almost every stage of a ready word. -/
structure Ok (w : Word) (D : Set Sph) (a : Stage) : Prop where
  facts : N7_3Fin.Facts w a
  reg : N42_1Fin.Reg w a
  line : N7_4Fin.Line a.path
  simple : a.path.Simple
  pos : 0 < a.life
  dead : a.life ≠ ⊤ → ¬ (a.reword w a.life.toNNReal).ready
  gd : a ∈ Gd
  rdy : a ∈ ES (closedHit D) → (a.reword w (Tm (closedHit D) a)).ready

theorem ok_ae (hk : ordinary k) (hw : w.ready) (hD : IsClosed D) (h0 : pt 0 ∉ D) :
    ∀ᵐ a ∂stageLaw k w, Ok w D a := by
  have h1 := ae_of_ae_map (PathMeasurable.aemeasurable_path hk.1 hw.1) (N7_4Fin.ae_line' hk hw)
  filter_upwards [h1, N7_4Fin.ae_regular hk hw, ae_dead hk hw, N10_6Fin.ae_Gd hk.1 hw.1, N7_4Fin.ae_visit hk hw hD h0]
    with a h1 h2 h3 h4 h5
  exact ⟨h2.1, h2.2, h1, N7_4Fin.facts_simple h2.1 h2.2 h3.1, h3.1, h3.2, h4, fun h => (h5 h).2.2.2⟩

theorem Ok.start {a : Stage} (h : Ok w D a) : a.path.start = pt 0 := h.line.zero

/-- **The first visit of a closed set**, before or at the end of the stage. -/
theorem Ok.visit {c : Stage} (h : Ok w D c) (hD : IsClosed D) (h0 : pt 0 ∉ D) (hp : (c.path.through D).finish ∈ D)
    (hn : (c.path.through D).finish ≠ pole) : ∃ T : ℝ≥0, 0 < T ∧ (T : ℝ≥0∞) ≤ c.life ∧
      c.segment T = c.path.through D ∧ pt (c.η T) = (c.path.through D).finish ∧ (∀ u < T, pt (c.η u) ∉ D) ∧
      ((T : ℝ≥0∞) < c.life → c ∈ ES (closedHit D) ∧ Tm (closedHit D) c = T) ∧
      ((T : ℝ≥0∞) = c.life → c ∉ ES (closedHit D) ∧ c.path.through D = c.path) := by
  have hS := closedHit_valid hD
  have hhit : c.path ∈ (closedHit D).hits := not_disjoint_iff.2 ⟨_, by
    have : (c.path.through D).finish ∈ (c.path.through D).trace := N7_3Fin.finish_mem _
    rw [N6_3Fin.trace_through] at this
    obtain ⟨u, hu, e⟩ := this
    exact ⟨u, ⟨hu.1, hu.2.trans (N15_3G1Cut.firstTime_mem _ _).2⟩, e⟩, hp⟩
  by_cases hE : c ∈ ES (closedHit D)
  · obtain ⟨h1, h2, h3, -⟩ := ES_spec hS hE
    obtain ⟨h4, h5, h6⟩ := N10_8Fin.hit_spec hD h0 hE
    refine ⟨Tm (closedHit D) c, h4, h1.le, h3, ?_, h5, fun _ => ⟨hE, rfl⟩, fun h7 => absurd h7 h1.ne⟩
    obtain ⟨b, hb, -, h7, -, h8, -⟩ := h.reg.exists_fine h4 h1.le
    have h9 := N6_4Fin.finish_segment hb.good h4
    rw [h8, h3, h7 _ le_rfl] at h9
    exact h9.symm
  · have hwh : c.path.through D = c.path := by
      by_contra h1
      exact hE (N10_7Fin.es_of_live hS h.gd h.pos ⟨hhit, h1⟩)
    have hfin := N6_3Fin.path_finish_eq h.facts.gen
    have hlt : c.life ≠ ⊤ := fun hl => hn (by
      rw [hwh, hfin]; unfold Stage.endPoint; exact ite_eq_left hl)
    have h1 : c.endPoint = pt (c.η c.life.toNNReal) := by unfold Stage.endPoint; rw [ite_eq_right hlt]
    have hT := ENNReal.coe_toNNReal hlt
    have hT0 : 0 < c.life.toNNReal := ENNReal.toNNReal_pos h.pos.ne' hlt
    refine ⟨c.life.toNNReal, hT0, hT.le, ?_, by rw [hwh, hfin, h1], fun u hu huD => hE ?_, fun h2 => absurd hT h2.ne,
      fun _ => ⟨hE, hwh⟩⟩
    · rw [hwh]
      exact N7_3Fin.longer_segment (w := default) (η := c.η) h.facts.gen hT0 hT.symm
        (N2_5.continuous_eta_of_generated h.facts.gen) fun _ _ => rfl
    · refine (of_hit hS h.gd (u := u) ?_ (not_disjoint_iff.2 ⟨_, (N10_7Fin.mem_seg h.facts.gen).2 ⟨u, le_rfl, rfl⟩, huD⟩)).1
      rw [← hT]; exact ENNReal.coe_lt_coe.2 hu

/-- The far parts correspond. -/
theorem far_match (I : Incl F a b) (hj : j ∈ Ioo a b) (hj' : realPt j' ∉ F '' closure half) {x : Sph} (hx : x ∈ Off a b) :
    x ∈ farL j ↔ F x ∈ farL j' := by
  rcases N5_3Fin.half_cases hx.1 with h | rfl | ⟨y, rfl⟩
  · exact iff_of_false (half_far h) (half_far (I.maps h))
  · rw [I.top]; exact iff_of_true (N6_4Fin.pole_far _) (N6_4Fin.pole_far _)
  · have hy : y ∉ Icc a b := fun h => hx.2 ⟨y, h, rfl⟩
    rw [rl_spec I hy, real_far, real_far]
    rcases lt_or_ge y a with h | h
    · exact iff_of_false (not_le.2 (h.trans hj.1)) (not_le.2 (rl_lt I hj' h))
    · have h1 : b < y := not_le.1 fun h2 => hy ⟨h, h2⟩
      exact iff_of_true (hj.2.trans h1).le (rl_gt I hj' h1).le

/-- The path continues after its first visit of `D`, which is not a visit of `V`. -/
def Live (V D : Set Sph) (c : Stage) : Prop := c ∈ ES (closedHit D) ∧ (c.path.through D).finish ∉ V

/-- **Two linked stopped paths.** -/
theorem link (hk : 0 < k) (I : Incl F a b) (hj : j ∈ Ioo a b) (hj' : realPt j' ∉ F '' closure half) (hw : w.ordered)
    (hv : v.ordered) (hf : Fit F a b w v) (hV : IsClosed V) (hV' : IsClosed V') (hm : ∀ x ∈ Off a b, x ∈ V ↔ F x ∈ V')
    (h0 : pt 0 ∉ V) {c d : Stage} (hc : Ok w (farL j ∪ V) c) (hd : Ok v (farL j' ∪ V') d)
    (h1 : (c.path.through (farL j ∪ V)).trace ⊆ Off a b)
    (h2 : d.path.through (farL j' ∪ V') = (c.path.through (farL j ∪ V)).map F) :
    (Live V (farL j ∪ V) c ↔ Live V' (farL j' ∪ V') d) ∧
      (Live V (farL j ∪ V) c → ∃ r : ℝ, 0 < r ∧
        EqOn (d.zipChart (Tm (closedHit (farL j' ∪ V')) d) ∘ dilation r)
          (F ∘ c.zipChart (Tm (closedHit (farL j ∪ V)) c)) (closure half) ∧
        chordal k (d.reword v (Tm (closedHit (farL j' ∪ V')) d)) =
          (chordal k (c.reword w (Tm (closedHit (farL j ∪ V)) c))).map fun A => A.map (dilation r)) ∧
      (¬ Live V (farL j ∪ V) c → c.path.through V = c.path.through (farL j ∪ V) ∧
        d.path.through V' = d.path.through (farL j' ∪ V')) := by
  have h0O : pt 0 ∈ Off a b := ⟨N17_2Chart.pt_zero_mem, by
    rintro ⟨y, hy, e⟩
    rw [← N7_3Fin.realPt_zero] at e
    rw [N7_3Fin.realPt_inj e] at hy
    exact absurd hy.1 (not_le.2 I.apos)⟩
  have hj0 : 0 < j := I.apos.trans hj.1
  have hj0' := gap_pos I hj'
  have h0' : pt 0 ∉ V' := fun h => h0 ((hm _ h0O).2 (by rw [I.zero]; exact h))
  have hf0 : ∀ {j : ℝ}, 0 < j → pt 0 ∉ farL j := fun hj h => by
    rw [← N7_3Fin.realPt_zero, real_far] at h; exact absurd h (not_le.2 hj)
  set D := farL j ∪ V with hDd
  set D' := farL j' ∪ V' with hDd'
  have hD : IsClosed D := (isClosed_far j).union hV
  have hD' : IsClosed D' := (isClosed_far j').union hV'
  have hD0 : pt 0 ∉ D := fun h => h.elim (hf0 hj0) h0
  have hD0' : pt 0 ∉ D' := fun h => h.elim (hf0 hj0') h0'
  set p := (c.path.through D).finish with hp
  have hpO : p ∈ Off a b := h1 (N7_3Fin.finish_mem _)
  have hcs : (c.path.through D).trace ⊆ closure half := h1.trans off_sub
  have hp' : (d.path.through D').finish = F p := by rw [h2, finish_map_on hcs I.cont]
  have hDm : p ∈ D ↔ F p ∈ D' := or_congr (far_match I hj hj' hpO) (hm p hpO)
  have er : ∀ (e : Stage) (D : Set Sph), (e.path.through D).finish = e.path.run (e.path.firstTime D) := fun e D => by
    show (e.path.part 0 _).finish = _
    rw [N1_1J.part_finish]
  -- a path which misses `D`
  have hmiss : ∀ (e : Stage) {D : Set Sph}, IsClosed D → (e.path.through D).finish ∉ D →
      e.path.through D = e.path ∧ e ∉ ES (closedHit D) := fun e D hD h => by
    have h3 : Disjoint e.path.trace D := by
      by_contra h4
      exact h (by rw [er]; exact first_hits hD h4)
    exact ⟨N6_3Fin.through_miss h3, fun h4 => (ES_spec (closedHit_valid hD) h4).2.1 h3⟩
  have hpolar : ∀ (e : Stage) {D : Set Sph}, IsClosed D → pt 0 ∉ D → e ∈ Gd → 0 < e.life → (e.path.through D).finish ∈ D →
      (e.path.through D).finish = pole → e.path.through D = e.path ∧ e ∉ ES (closedHit D) := fun e D hD h0 hg hl hh h => by
    have hS := closedHit_valid hD
    have h3 : e ∉ ES (closedHit D) := fun h4 => by
      obtain ⟨h5, -, h6, -⟩ := ES_spec hS h4
      have h7 : (e.path.through D).finish ∈ (e.segment (Tm (closedHit D) e)).trace := by
        rw [h6]; exact N7_3Fin.finish_mem _
      rw [N10_7Fin.mem_seg (N10_6Fin.Gd.gst hg).1, h] at h7
      obtain ⟨u, -, h8⟩ := h7
      exact OnePoint.coe_ne_infty _ h8
    refine ⟨by_contra fun h4 => h3 (N10_7Fin.es_of_live hS hg hl ⟨not_disjoint_iff.2 ⟨_, ?_, hh⟩, h4⟩), h3⟩
    rw [er]
    exact N9_8.run_mem_trace _ _
  by_cases hpV : p ∈ V
  · -- the visit is a visit of `V`
    have hpV' : F p ∈ V' := (hm p hpO).1 hpV
    have a1 : ¬ Live V D c := fun h => h.2 hpV
    have a2 : ¬ Live V' D' d := fun h => h.2 (by rw [hp']; exact hpV')
    refine ⟨iff_of_false a1 a2, fun h => absurd h a1, fun _ => ⟨through_of_mem subset_union_right ?_,
      through_of_mem subset_union_right ?_⟩⟩
    · rw [← er]; exact hpV
    · rw [← er, hp']; exact hpV'
  have hpV' : F p ∉ V' := fun h => hpV ((hm p hpO).2 h)
  have dead : c.path.through D = c.path ∧ c ∉ ES (closedHit D) → d.path.through D' = d.path ∧ d ∉ ES (closedHit D') →
      (Live V D c ↔ Live V' D' d) ∧ (Live V D c → ∃ r : ℝ, 0 < r ∧
        EqOn (d.zipChart (Tm (closedHit D') d) ∘ dilation r) (F ∘ c.zipChart (Tm (closedHit D) c)) (closure half) ∧
        chordal k (d.reword v (Tm (closedHit D') d)) =
          (chordal k (c.reword w (Tm (closedHit D) c))).map fun A => A.map (dilation r)) ∧
      (¬ Live V D c → c.path.through V = c.path.through D ∧ d.path.through V' = d.path.through D') := by
    intro a1 a2
    have a3 : ¬ Live V D c := fun h => a1.2 h.1
    refine ⟨iff_of_false a3 fun h => a2.2 h.1, fun h => absurd h a3, fun _ => ⟨?_, ?_⟩⟩
    · rw [a1.1]; exact through_of_whole subset_union_right a1.1 (by rw [← er]; exact hpV)
    · rw [a2.1]; exact through_of_whole subset_union_right a2.1 (by rw [← er, hp']; exact hpV')
  by_cases hpD : p ∈ D
  swap
  · exact dead (hmiss c hD hpD) (hmiss d hD' (by rw [hp']; exact fun h => hpD (hDm.2 h)))
  have hpD' : F p ∈ D' := hDm.1 hpD
  by_cases hpp : p = pole
  · exact dead (hpolar c hD hD0 hc.gd hc.pos hpD hpp) (hpolar d hD' hD0' hd.gd hd.pos (by rw [hp']; exact hpD')
      (by rw [hp', hpp]; exact I.top))
  have hpp' : F p ≠ pole := fun h => hpp (I.inj hpO.1 N17_2Chart.pole_mem (h.trans I.top.symm))
  obtain ⟨T, T1, T2, T3, T4, T5, T6, T7⟩ := hc.visit hD hD0 hpD hpp
  obtain ⟨S, S1, S2, S3, S4, S5, S6, S7⟩ := hd.visit hD' hD0' (by rw [hp']; exact hpD') (by rw [hp']; exact hpp')
  obtain ⟨c₁, C1, -, C3, C4, C5, C6⟩ := hc.reg.exists_fine T1 T2
  obtain ⟨d₁, E1, -, E3, E4, E5, E6⟩ := hd.reg.exists_fine S1 S2
  have stops : ∀ {e : Stage} {T : ℝ≥0} {j : ℝ} {q : Sph}, 0 < T → q ∈ farL j → q ≠ pole → pt (e.η T) = q →
      (∀ u < T, pt (e.η u) ∉ farL j) → Stops e T j := fun {e T j q} h1 h2 h3 h4 h5 => by
    refine ⟨h1, ?_, h5⟩
    rcases h2 with h2 | ⟨x, hx, h2⟩
    · exact absurd h2 h3
    · exact ⟨x, hx, OnePoint.coe_injective (h4.trans h2.symm)⟩
  have st1 : Stops c₁ T j := stops T1 (hpD.resolve_right hpV) hpp (by rw [C3 T le_rfl, T4]) fun u hu h =>
    T5 u hu (.inl (by rwa [C3 u hu.le] at h))
  have st2 : Stops d₁ S j' := stops S1 (hpD'.resolve_right hpV') hpp' (by rw [E3 S le_rfl, S4, hp']) fun u hu h =>
    S5 u hu (.inl (by rwa [E3 u hu.le] at h))
  obtain ⟨x, M⟩ := moved_of I hj hj' C1.good E1.good st1 st2 (by rw [C5, E5, T3, S3, h2]) fun y hy h => by
    rw [C5, T3] at h
    exact (h1 h).2 ⟨y, hy, rfl⟩
  obtain ⟨r1, r, hr, r2, r3⟩ := moved_law hk hw hv hf C1 E1 M
  rw [C6, E6] at r1 r3
  rw [C4, E4] at r2
  have key : (T : ℝ≥0∞) < c.life ↔ (S : ℝ≥0∞) < d.life := by
    constructor
    · intro h
      refine lt_of_le_of_ne S2 fun h3 => ?_
      obtain ⟨h4, h5⟩ := T6 h
      have h6 := hc.rdy h4
      rw [h5, r1] at h6
      refine hd.dead (by rw [← h3]; exact ENNReal.coe_ne_top) ?_
      rwa [← h3, ENNReal.toNNReal_coe]
    · intro h
      refine lt_of_le_of_ne T2 fun h3 => ?_
      obtain ⟨h4, h5⟩ := S6 h
      have h6 := hd.rdy h4
      rw [h5, ← r1] at h6
      refine hc.dead (by rw [← h3]; exact ENNReal.coe_ne_top) ?_
      rwa [← h3, ENNReal.toNNReal_coe]
  rcases T2.lt_or_eq with h | h
  · obtain ⟨h4, h5⟩ := T6 h
    obtain ⟨h6, h7⟩ := S6 (key.1 h)
    have l1 : Live V D c := ⟨h4, hpV⟩
    refine ⟨iff_of_true l1 ⟨h6, by rw [hp']; exact hpV'⟩, fun _ => ⟨r, hr, ?_, ?_⟩, fun h => absurd l1 h⟩
    · rw [h5, h7]; exact r2
    · rw [h5, h7]; exact r3
  · have h' : (S : ℝ≥0∞) = d.life := S2.eq_or_lt.resolve_right fun h3 => (key.2 h3).ne h
    exact dead ⟨(T7 h).2, (T7 h).1⟩ ⟨(S7 h').2, (S7 h').1⟩

end IGBlueprint.Lib.N77_3Fin.Sup
