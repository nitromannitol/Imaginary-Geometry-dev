import IGBlueprint.Lib.N10_7FinArc
import IGBlueprint.S10EndData

/-!
# Node 10.7: the two arcs of a side near the tested end

`EndSt`: at low points both passes of a run are as simple as possible. `run_neutral`, `run_single`: then the
run is neutral or has a single active piece at the tested end.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N10_7Fin

open IGBlueprint
open IGBlueprint.Lib.N7_3Fin
open IGBlueprint.Lib.N9_3Fin (Cht pieceOf Rim rim_cases rim_real rim_sub cht_exchange)

theorem closure_ray (s : Side) : closure s.physicalRay = Rim s := by
  refine Subset.antisymm (fun q hq => ?_) (fun q hq => ?_)
  · rcases N14_1.closure_physicalRay s hq with rfl | ⟨x, hx, rfl⟩
    · exact Or.inr (Or.inl rfl)
    · exact rim_real hx
  · rcases hq with rfl | rfl | h
    · exact ChartChoice.zero_mem_closure_ray s
    · exact ChartChoice.pole_mem_closure_ray s
    · exact subset_closure h

theorem low_lowC {q : Sph} {d r : ℝ} (hr : Real.exp (-d) ≤ r) (h : low (-d) q) : q ∈ lowC r := by
  rcases h with rfl | ⟨h1, h2⟩
  · exact mem_lowC.2 (by simpa using (Real.exp_pos _).le.trans hr)
  · induction q using OnePoint.rec with
    | infty => exact absurd rfl h1
    | coe z =>
      refine mem_lowC.2 ?_
      rcases eq_or_ne z 0 with rfl | hz
      · simpa using (Real.exp_pos _).le.trans hr
      · have h3 : Real.log ‖z‖ < -d := h2
        rw [Real.log_lt_iff_lt_exp (norm_pos_iff.2 hz)] at h3
        exact h3.le.trans hr

/-- The direction of the pass away from the tested end. -/
def aw : End → Bool
  | .bottom => false
  | .top => true

theorem away_iff (i : Leg) (e : End) : i.away e ↔ i.1 = aw e := by cases e <;> rfl

/-- The pass of a direction. -/
abbrev psg (r : SideRun) (h : HField) (b : Bool) : Pass := r.pass h (b, 0)

/-- The outer chart of a direction, turned so that the tested end is the origin. -/
def outc (r : SideRun) (e : End) (h : HField) (b : Bool) : SphereMap := e.turn ∘ r.frame h (b, 0)

/-- What holds for almost every run. -/
structure RunOK (r : SideRun) (e : End) (h : HField) : Prop where
  k : ordinary r.k
  mid : Side1 r.s.opp r.M r.disk
  reg : ∀ b, Regular (psg r h b)
  val : ∀ b, (psg r h b).data.valid
  bd : ∃ B, 0 ≤ B ∧ ∀ b t, 0 ≤ t → (psg r h b).data.val t ≤ B
  nc : ∀ b, (psg r h b).data.top ≤ 0 → ∀ m, Act (psg r h b) m → (stg (psg r h b) m).life ≠ ⊤
  fst : 0 < (psg r h (aw e)).data.bottom ↔ 0 < e.displacement r.u
  lst : 0 < (psg r h (!aw e)).data.top ↔ e.displacement r.u < 0

/-- Both passes are simple at low points. -/
structure EndSt (r : SideRun) (e : End) (h : HField) (N₀ : ℕ) (lo : ℝ) : Prop where
  len : ∀ b n, ((psg r h b).cursor n).done = false → n ≤ N₀
  far : FarHigh (psg r h (aw e)) (outc r e h (aw e)) lo
  hi : ∀ n, 0 < n → ((psg r h (aw e)).cursor n).done = false →
    PieceHigh (psg r h (aw e)) (outc r e h (aw e)) lo n
  past : ∀ n, ((psg r h (!aw e)).cursor n).done = false →
    PastHigh (psg r h (!aw e)) (outc r e h (!aw e)) lo n ∧
      ∃ t, Pos (psg r h (!aw e)) n t ∧ ∀ x, 0 ≤ x → x ≤ t →
        outc r e h (!aw e) (realPt ((psg r h (!aw e)).side.sign * x)) ∉ lowC lo

variable {r : SideRun} {e : End} {h : HField} {N₀ : ℕ} {lo : ℝ}

theorem psg_k (r : SideRun) (h : HField) (b : Bool) : (psg r h b).k = r.k := by cases b <;> rfl

theorem psg_side (r : SideRun) (h : HField) (b : Bool) : (psg r h b).side = if b then r.s.opp else r.s := by
  cases b <;> rfl

theorem rim_free {s : Side} {A : Curve} {R : Pocket} (h : Side1 s A R) : R.chart '' Rim s.opp = Rim s.opp := by
  have h3 := h.base
  rw [Pocket.base, bank, h.side] at h3
  have e : ∀ σ : Side, Rim σ = {pt 0, pole} ∪ σ.physicalRay := fun σ => by
    ext q; simp only [Rim, mem_ofPred_eq, mem_union, mem_insert_iff, mem_singleton_iff, or_assoc]
  rw [e, image_union, h3, image_pair, h.ends.1, h.ends.2]

theorem exch_rim (σ : Side) : exchange '' Rim σ.opp = Rim σ :=
  Subset.antisymm (image_subset_iff.2 fun _ hq => N9_3Fin.exchange_rim hq) (rim_exch σ)

theorem turn_cht (e : End) : Cht e.turn := by
  cases e
  · exact ⟨continuousOn_id, injOn_id _, mapsTo_id _, differentiableOn_id.congr fun z _ => rfl⟩
  · exact cht_exchange

namespace RunOK

theorem ord (H : RunOK r e h) (b : Bool) : ordinary (psg r h b).k := by rw [psg_k]; exact H.k

theorem up_end (H : RunOK r e h) : Side1 r.s (r.up h).arc (r.up h).retained := by
  obtain ⟨n, h0, h1⟩ := exists_end (H.ord false) (H.val false) (H.reg false)
  exact (data_of_remaining (end_at (H.ord false) (H.val false) (H.reg false) h0 h1).1).2.2

theorem frame_cht (H : RunOK r e h) (b : Bool) : Cht (r.frame h (b, 0)) := by
  cases b
  · exact H.mid.emb.cht
  · exact (H.mid.emb.cht.comp H.up_end.emb.cht).comp cht_exchange

theorem out_cht (H : RunOK r e h) (b : Bool) : Cht (outc r e h b) := (turn_cht e).comp (H.frame_cht b)

theorem piece_trace (H : RunOK r e h) {b : Bool} {n : ℕ} (hn : ((psg r h b).cursor n).done = false) :
    (r.piece h (b, n)).trace = r.frame h (b, 0) '' (((psg r h b).cursor n).chart ''
      (pieceOf (psg r h b).k (psg r h b).side ((psg r h b).cursor n)).trace) := by
  have h1 := piece_rel (H.ord b) (H.val b) (H.reg b) hn
  have hT := (st_all (H.ord b) (H.val b) (H.reg b) n hn).1.trav
  have hw := (N12_1Fin.piece_walk (H.ord b) (H.val b) (H.reg b) hn).1
  have h2 := map_facts hw.sub hT.emb.cont
  show ((((psg r h b).cursor (n + 1)).past.after ((psg r h b).cursor n).past).map (r.frame h (b, 0))).trace = _
  rw [h1, N19_2.trace_map_eq (by rw [h2.2.2]; exact image_subset_iff.2 fun q hq => hT.emb.maps (hw.sub hq))
    (H.frame_cht b).cont, h2.2.2]

theorem piece_start (H : RunOK r e h) {b : Bool} {n : ℕ} (hn : ((psg r h b).cursor n).done = false) :
    (r.piece h (b, n)).start = r.frame h (b, 0) (((psg r h b).cursor n).chart (pt 0)) := by
  have h1 := piece_rel (H.ord b) (H.val b) (H.reg b) hn
  have hT := (st_all (H.ord b) (H.val b) (H.reg b) n hn).1.trav
  have hw := (N12_1Fin.piece_walk (H.ord b) (H.val b) (H.reg b) hn).1
  have h2 := map_facts hw.sub hT.emb.cont
  show ((((psg r h b).cursor (n + 1)).past.after ((psg r h b).cursor n).past).map (r.frame h (b, 0))).start = _
  rw [h1, (map_facts (by rw [h2.2.2]; exact image_subset_iff.2 fun q hq => hT.emb.maps (hw.sub hq))
    (H.frame_cht b).cont).1, h2.1, hw.start]

theorem arc_side (H : RunOK r e h) (b : Bool) :
    Side1 (psg r h b).side (psg r h b).arc (psg r h b).retained := by
  obtain ⟨n, h0, h1⟩ := exists_end (H.ord b) (H.val b) (H.reg b)
  exact (data_of_remaining (end_at (H.ord b) (H.val b) (H.reg b) h0 h1).1).2.2

theorem disk_rim (H : RunOK r e h) : r.disk.chart '' Rim r.s = Rim r.s := by
  have := rim_free H.mid
  rwa [N9_3Fin.opp_opp] at this

theorem disk_mid (H : RunOK r e h) : r.disk.chart '' Rim r.s.opp = r.M.trace := side_image H.mid

/-- The bank of a pass seen from outside. -/
theorem frame_rim (H : RunOK r e h) (b : Bool) : r.frame h (b, 0) '' Rim (psg r h b).side =
    if b then (r.all h).1.trace else Rim r.s := by
  cases b
  · exact H.disk_rim
  · show (r.disk.chart ∘ (r.up h).retained.chart ∘ exchange) '' Rim r.s.opp = ((r.up h).arc.map r.disk.chart).trace
    rw [image_comp, image_comp, exch_rim, side_image H.up_end,
      N19_2.trace_map_eq H.up_end.walk.sub H.mid.emb.cont]

theorem frame_opp (H : RunOK r e h) (b : Bool) : r.frame h (b, 0) '' Rim (psg r h b).side.opp = r.M.trace := by
  cases b
  · exact H.disk_mid
  · show (r.disk.chart ∘ (r.up h).retained.chart ∘ exchange) '' Rim r.s.opp.opp = _
    rw [image_comp, image_comp, exch_rim, rim_free H.up_end, H.disk_mid]

theorem frame_arc (H : RunOK r e h) (b : Bool) : r.frame h (b, 0) '' (psg r h b).arc.trace =
    if b then (r.all h).2.trace else (r.all h).1.trace := by
  have h1 := (H.arc_side b).walk.sub
  cases b
  · exact (N19_2.trace_map_eq h1 H.mid.emb.cont).symm
  · show (r.disk.chart ∘ (r.up h).retained.chart ∘ exchange) '' (r.up h).down.arc.trace =
      (((r.up h).down.arc.map ((r.up h).retained.chart ∘ exchange)).map r.disk.chart).trace
    have h2 := (H.up_end.emb.cht.comp cht_exchange)
    have h1 : (r.up h).down.arc.trace ⊆ closure half := h1
    have h3 := map_facts h1 h2.cont
    rw [N19_2.trace_map_eq (by rw [h3.2.2]; exact image_subset_iff.2 fun q hq => h2.maps (h1 hq))
      H.mid.emb.cont, h3.2.2, image_comp]

end RunOK

/-! ### The arcs near the tested end -/

theorem near_out {d : ℝ} (hlo : Real.exp (-d) ≤ lo) {b : Bool} {q : Sph} (hq : r.frame h (b, 0) q ∈ e.near d) :
    outc r e h b q ∈ lowC lo := low_lowC hlo hq

theorem image_near {d : ℝ} (hlo : Real.exp (-d) ≤ lo) {b : Bool} {A A' : Set Sph}
    (hA : ∀ q, outc r e h b q ∈ lowC lo → (q ∈ A ↔ q ∈ A')) :
    r.frame h (b, 0) '' A ∩ e.near d = r.frame h (b, 0) '' A' ∩ e.near d := by
  ext z
  constructor
  · rintro ⟨⟨q, hq, rfl⟩, hz⟩
    exact ⟨⟨q, (hA q (near_out hlo hz)).1 hq, rfl⟩, hz⟩
  · rintro ⟨⟨q, hq, rfl⟩, hz⟩
    exact ⟨⟨q, (hA q (near_out hlo hz)).2 hq, rfl⟩, hz⟩

theorem used_iff (b : Bool) {m : ℕ} (h0 : ((psg r h b).cursor m).done = false)
    (h1 : ((psg r h b).cursor (m + 1)).done = true) (n : ℕ) : r.used h (b, n) ↔ n ≤ m := by
  show n < (psg r h b).length ↔ _
  rw [length_eq h0 h1, Nat.lt_succ_iff]

section
variable (H : RunOK r e h) (E : EndSt r e h N₀ lo) {d : ℝ} (hlo : Real.exp (-d) ≤ lo)
include H E hlo

theorem passive_aw (hd : ¬ 0 < e.displacement r.u) :
    r.frame h (aw e, 0) '' (psg r h (aw e)).arc.trace ∩ e.near d =
      r.frame h (aw e, 0) '' Rim (psg r h (aw e)).side ∩ e.near d := by
  obtain ⟨m, h0, h1⟩ := exists_end (H.ord (aw e)) (H.val _) (H.reg _)
  refine image_near hlo fun q hq => ?_
  rw [arc_first (H.ord _) (H.val _) (H.reg _) h0 h1 (fun n hn hn0 => E.hi n hn0 (nd_le h0 hn)) hq]
  refine first_rim (H.val _) (fun hr => hd (H.fst.1 ?_)) E.far hq
  exact (N8_4Fin.pw_ready (H.ord _) _ (H.val _)).1 hr

theorem passive_in (hd : ¬ e.displacement r.u < 0) :
    r.frame h (!aw e, 0) '' (psg r h (!aw e)).arc.trace ∩ e.near d =
      r.frame h (!aw e, 0) '' Rim (psg r h (!aw e)).side ∩ e.near d := by
  obtain ⟨m, h0, h1⟩ := exists_end (H.ord (!aw e)) (H.val _) (H.reg _)
  refine image_near hlo fun q hq => ?_
  obtain ⟨h2, t, h3, h4⟩ := E.past m h0
  rw [arc_last (H.ord _) (H.val _) (H.reg _) h0 h1 h2 hq]
  refine last_rim (H.ord _) (H.val _) (H.reg _) h0 h1 (fun hr => ?_) h3 h4 hq
  refine H.nc (!aw e) (not_lt.1 fun h => hd (H.lst.1 h)) m ⟨h0, hr⟩ ?_
  have hl := last_of_done (H.ord _) (H.val _) (H.reg _) h0 h1
  unfold isLast at hl
  rwa [ite_eq_left hr] at hl

theorem active_aw (hd : 0 < e.displacement r.u) : r.stochastic h (aw e, 0) ∧
    r.frame h (aw e, 0) '' (psg r h (aw e)).arc.trace ∩ e.near d = (r.piece h (aw e, 0)).trace ∩ e.near d := by
  obtain ⟨m, h0, h1⟩ := exists_end (H.ord (aw e)) (H.val _) (H.reg _)
  refine ⟨⟨(used_iff _ h0 h1 0).2 (Nat.zero_le _), (N8_4Fin.pw_ready (H.ord _) _ (H.val _)).2 (H.fst.2 hd)⟩, ?_⟩
  rw [H.piece_trace rfl]
  refine image_near hlo fun q hq => ?_
  rw [arc_first (H.ord _) (H.val _) (H.reg _) h0 h1 (fun n hn hn0 => E.hi n hn0 (nd_le h0 hn)) hq]
  exact ⟨fun h => ⟨q, h, rfl⟩, by rintro ⟨q, h, rfl⟩; exact h⟩

theorem active_in (hd : e.displacement r.u < 0) : ∃ m ≤ N₀, ((psg r h (!aw e)).cursor m).done = false ∧
    ((psg r h (!aw e)).cursor (m + 1)).done = true ∧ (stg (psg r h (!aw e)) m).life = ⊤ ∧
    r.stochastic h (!aw e, m) ∧
    r.frame h (!aw e, 0) '' (psg r h (!aw e)).arc.trace ∩ e.near d =
      (r.piece h (!aw e, m)).trace ∩ e.near d := by
  obtain ⟨m, h0, h1⟩ := exists_end (H.ord (!aw e)) (H.val _) (H.reg _)
  obtain ⟨B, hB, hv⟩ := H.bd
  obtain ⟨h2, h3⟩ := last_ready (H.ord _) (H.val _) (H.reg _) hB (hv _) h0 h1 (H.lst.2 hd)
  refine ⟨m, E.len _ m h0, h0, h1, h3, ⟨(used_iff _ h0 h1 m).2 le_rfl, h2⟩, ?_⟩
  rw [H.piece_trace h0]
  refine image_near hlo fun q hq => ?_
  exact arc_last (H.ord _) (H.val _) (H.reg _) h0 h1 (E.past m h0).1 hq

theorem disj_aw {n : ℕ} (hs : r.stochastic h (aw e, n)) (hn : 0 < e.displacement r.u → n ≠ 0) :
    Disjoint (r.piece h (aw e, n)).trace (e.near d) := by
  obtain ⟨m, h0, h1⟩ := exists_end (H.ord (aw e)) (H.val _) (H.reg _)
  have h2 := nd_le h0 ((used_iff _ h0 h1 n).1 hs.1)
  have hn0 : 0 < n := by
    refine Nat.pos_of_ne_zero fun h3 => ?_
    subst h3
    exact hn (H.fst.1 ((N8_4Fin.pw_ready (H.ord _) _ (H.val _)).1 hs.2)) rfl
  rw [H.piece_trace h2]
  refine disjoint_left.2 ?_
  rintro _ ⟨_, ⟨q, hq, rfl⟩, rfl⟩ h3
  exact E.hi n hn0 h2 q hq (near_out hlo h3)

theorem disj_in {n m : ℕ} (h0 : ((psg r h (!aw e)).cursor m).done = false)
    (h1 : ((psg r h (!aw e)).cursor (m + 1)).done = true) (hs : r.stochastic h (!aw e, n))
    (hn : e.displacement r.u < 0 → n ≠ m) : Disjoint (r.piece h (!aw e, n)).trace (e.near d) := by
  have hnm := (used_iff _ h0 h1 n).1 hs.1
  have hlt : n < m := by
    refine lt_of_le_of_ne hnm fun h3 => ?_
    subst h3
    refine hn (H.lst.1 (not_le.1 fun h4 => H.nc _ h4 n ⟨h0, hs.2⟩ ?_)) rfl
    have hl := last_of_done (H.ord _) (H.val _) (H.reg _) h0 h1
    unfold isLast at hl
    have hr : ((psg r h (!aw e)).cursor n).w.ready := hs.2
    rwa [ite_eq_left hr] at hl
  rw [H.piece_trace (nd_le h0 hnm)]
  refine disjoint_left.2 ?_
  rintro _ ⟨q, hq, rfl⟩ h3
  exact (E.past m h0).1 q (past_mono (H.ord _) (H.val _) (H.reg _) h0 hlt hq) (near_out hlo h3)

/-- **No transition at low points.** -/
theorem run_trans : r.noTransitions e d h := by
  rintro ⟨b, n⟩ hu hn
  have hn : 0 < n := hn
  obtain ⟨m, h0, h1⟩ := exists_end (H.ord b) (H.val _) (H.reg _)
  have h2 := nd_le h0 ((used_iff _ h0 h1 n).1 hu)
  rw [H.piece_start h2]
  intro h3
  have h4 := near_out hlo h3
  rcases Bool.eq_or_eq_not b (aw e) with rfl | rfl
  · refine E.hi n hn h2 (pt 0) ?_ h4
    have := (N12_1Fin.piece_walk (H.ord _) (H.val _) (H.reg _) h2).1
    rw [← this.start]; exact start_mem _
  · refine (E.past n h2).1 _ ?_ h4
    rw [← (st_all (H.ord _) (H.val _) (H.reg _) n h2).1.trav.tip]; exact finish_mem _

/-- **A neutral end.** -/
theorem run_neutral (hd : e.displacement r.u = 0) : r.neutral e d h := by
  have h1 := passive_aw H E hlo (by rw [hd]; exact lt_irrefl _)
  have h2 := passive_in H E hlo (by rw [hd]; exact lt_irrefl _)
  have hall : ∀ b, r.frame h (b, 0) '' (psg r h b).arc.trace ∩ e.near d =
      r.frame h (b, 0) '' Rim (psg r h b).side ∩ e.near d := fun b => by
    rcases Bool.eq_or_eq_not b (aw e) with rfl | rfl <;> assumption
  have h3 := hall false
  have h4 := hall true
  rw [H.frame_arc, H.frame_rim] at h3 h4
  simp only [Bool.false_eq_true, ite_false, ite_true] at h3 h4
  refine ⟨fun j hj => ?_, by rw [closure_ray]; exact h3, by rw [closure_ray]; exact h4.trans h3⟩
  obtain ⟨b, n⟩ := j
  rcases Bool.eq_or_eq_not b (aw e) with rfl | rfl
  · exact disj_aw H E hlo hj fun h => absurd h (by rw [hd]; exact lt_irrefl _)
  · obtain ⟨m, h0, h1⟩ := exists_end (H.ord (!aw e)) (H.val _) (H.reg _)
    exact disj_in H E hlo h0 h1 hj fun h => absurd h (by rw [hd]; exact lt_irrefl _)

omit E hlo in
theorem single_of {b : Bool} {n : ℕ} (hs : r.stochastic h (b, n)) (hb : b = aw e ↔ 0 < e.displacement r.u)
    (ho : ∀ j, r.stochastic h j → j ≠ (b, n) → Disjoint (r.piece h j).trace (e.near d))
    (ha : r.frame h (b, 0) '' (psg r h b).arc.trace ∩ e.near d = (r.piece h (b, n)).trace ∩ e.near d)
    (hp : r.frame h (!b, 0) '' (psg r h (!b)).arc.trace ∩ e.near d =
      r.frame h (!b, 0) '' Rim (psg r h (!b)).side ∩ e.near d) : r.single e d h (b, n) := by
  rw [H.frame_arc] at ha hp
  rw [H.frame_rim] at hp
  have e1 : (shield (r.all h)).trace = (r.all h).2.trace := rev_trace _
  refine ⟨hs, (away_iff _ _).trans hb, ho, ?_, ?_⟩
  · rw [e1]
    cases b
    · simp only [Bool.not_false, ite_true, Bool.false_eq_true, ite_false] at ha hp
      exact hp.trans ha
    · simpa using ha
  · rintro z ⟨hz, hz2⟩
    rw [closure_ray]
    cases b
    · simp only [Bool.not_false, ite_true, Bool.false_eq_true, ite_false] at ha hp
      rcases hz2 with h2 | h2
      · exact Or.inl (ha.subset ⟨h2, hz⟩).1
      · exact Or.inl (ha.subset (hp.subset ⟨h2, hz⟩)).1
    · simp only [Bool.not_true, ite_true, Bool.false_eq_true, ite_false] at ha hp
      rcases hz2 with h2 | h2
      · exact Or.inr (hp.subset ⟨h2, hz⟩).1
      · exact Or.inl (ha.subset ⟨h2, hz⟩).1

/-- **A single piece that starts at the tested end.** -/
theorem run_single_aw (hd : 0 < e.displacement r.u) : r.single e d h (aw e, 0) := by
  obtain ⟨h1, h2⟩ := active_aw H E hlo hd
  refine single_of H h1 ⟨fun _ => hd, fun _ => rfl⟩ (fun j hj hne => ?_) h2 (passive_in H E hlo hd.le.not_gt)
  obtain ⟨b, n⟩ := j
  rcases Bool.eq_or_eq_not b (aw e) with rfl | rfl
  · exact disj_aw H E hlo hj fun _ h => hne (by rw [h])
  · obtain ⟨m, h0, h1⟩ := exists_end (H.ord (!aw e)) (H.val _) (H.reg _)
    exact disj_in H E hlo h0 h1 hj fun h => absurd h hd.le.not_gt

/-- **A single piece that ends at the tested end.** -/
theorem run_single_in (hd : e.displacement r.u < 0) {m : ℕ}
    (h0 : ((psg r h (!aw e)).cursor m).done = false)
    (h1 : ((psg r h (!aw e)).cursor (m + 1)).done = true) : r.single e d h (!aw e, m) := by
  obtain ⟨m', -, h0', h1', -, h2, h3⟩ := active_in H E hlo hd
  have e1 : m' = m := by
    have := (length_eq h0' h1').symm.trans (length_eq h0 h1); omega
  subst e1
  have h4 := passive_aw H E hlo hd.le.not_gt
  refine single_of H h2 ⟨fun h => absurd h (by cases e <;> simp [aw]), fun h => absurd h hd.le.not_gt⟩
    (fun j hj hne => ?_) h3 (by rwa [Bool.not_not])
  obtain ⟨b, n⟩ := j
  rcases Bool.eq_or_eq_not b (aw e) with rfl | rfl
  · exact disj_aw H E hlo hj fun h => absurd h hd.le.not_gt
  · exact disj_in H E hlo h0 h1 hj fun _ h => hne (by rw [h])

end

end IGBlueprint.Lib.N10_7Fin
