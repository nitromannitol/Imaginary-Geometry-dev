import IGBlueprint.Lib.ExtYuGeoIn
import IGBlueprint.Lib.N17_2Step

/-!
# The right chord is pasted in the pockets of its left neighbour (deterministic part)
-/

set_option autoImplicit false

noncomputable section

open Set Filter Topology Metric
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.ExtYu

open IGBlueprint IGBlueprint.Lib.N5_3Fin IGBlueprint.Lib.N6_6Region IGBlueprint.Lib.N15_1
open InteractingSLE.Supp9B (IsProperCurve)
open N3_2 (heightOf height_real height_infty real_height_lt)

namespace Pair

variable {c : Curve} {L R : ℝ≥0 → ℂ} {p q : Pocket} (S : Pair c L R)
include S

omit S in
theorem entry_shore (hp : p.ofChord c) (hs : p.side = .right) : p.entry ∈ shore .right := by
  rw [entry_eq hp]; exact (left_contacts hp hs).1.2

omit S in
theorem exit_shore (hp : p.ofChord c) (hs : p.side = .right) : p.exit ∈ shore .right := by
  rw [exit_eq hp]; exact (left_contacts hp hs).2.2

/-- Successive pockets are visited in the order of `L`. -/
theorem times_order (hp : p.ofChord c) (hs : p.side = .right) (hq : q.ofChord c) (hqs : q.side = .right)
    (h : p.last ≤ q.first) {e e' : ℝ≥0} {l l' : ℝ≥0∞} (hT : Times R p e l) (hT' : Times R q e' l') :
    l ≤ e' := by
  rcases h.eq_or_lt with h1 | h1
  · have h2 : p.exit = q.entry := by rw [exit_eq hp, entry_eq hq, h1]
    rcases S.edge_time hT (s := e') (Or.inr (by rw [h2, hT'.entry])) with h3 | h3
    · exfalso
      have h4 : p.entry = p.exit := by rw [hT.entry, h2, hT'.entry, h3]
      rw [entry_eq hp, exit_eq hp] at h4
      exact hp.2.1.ne (S.good.1 (time_unit hp (left_mem_Icc.2 hp.2.1.le))
        (time_unit hp (right_mem_Icc.2 hp.2.1.le)) h4)
    · exact h3.ge
  · have h2 := contact_order S.good (left_contacts hp hs).2 (left_contacts hq hqs).1 h1
    simp only [Function.comp_apply] at h2
    rw [← exit_eq hp, ← entry_eq hq] at h2
    rcases eq_or_ne l ⊤ with hl | hl
    · rw [hT.exit_top hl, hT'.entry, height_infty] at h2
      have h3 := entry_shore hq hqs
      rw [hT'.entry] at h3
      rcases shore_cases h3 with h4 | ⟨x, -, h4⟩
      · exact absurd h4 (pt_ne _)
      · rw [h4] at h2; exact absurd h2 (not_lt.2 (real_height_lt x).le)
    · lift l to ℝ≥0 using hl
      rw [hT.exit l rfl, hT'.entry] at h2
      exact ENNReal.coe_le_coe.2 (S.time_lt (hT.exit l rfl ▸ exit_shore hp hs)
        (hT'.entry ▸ entry_shore hq hqs) h2).le

theorem apart (hp : p.ofChord c) (hs : p.side = .right) (hq : q.ofChord c) (hqs : q.side = .right)
    (hne : p.dom ≠ q.dom) : p.last ≤ q.first ∨ q.last ≤ p.first := by
  by_contra h
  push Not at h
  have h2 : (Ioo p.first p.last ∩ Ioo q.first q.last).Nonempty := by
    rw [Ioo_inter_Ioo, nonempty_Ioo]
    exact max_lt (lt_min hp.2.1 h.2) (lt_min h.1 hq.2.1)
  obtain ⟨t, ht, ht'⟩ := h2
  exact hne (dom_of_overlap S.good hp hs hq hqs ht ht')

/-- A generic time between entry and exit is spent inside the pocket. -/
theorem generic_mem (hp : p.ofChord c) (hs : p.side = .right) {e : ℝ≥0} {l : ℝ≥0∞} (hT : Times R p e l)
    {t : ℝ≥0} (het : e < t) (htl : (t : ℝ≥0∞) < l) (ht : R t ∈ H \ range L) : R t ∈ points p.dom := by
  obtain ⟨q, hq, hmem⟩ := S.mem_pocket ht
  have hqs := S.side_right hq ⟨t, rfl⟩ hmem
  obtain ⟨e', l', hT'⟩ := S.exists_times hq hqs
  have h1 := S.time_of_shed hq hqs hT' (Or.inl (Or.inl (mem_image_of_mem pt hmem)))
  by_cases hd : p.dom = q.dom
  · rwa [hd]
  exfalso
  rcases S.apart hp hs hq hqs hd with h | h
  · have h2 := S.times_order hp hs hq hqs h hT hT'
    exact absurd (htl.trans_le h2) (not_lt.2 (ENNReal.coe_le_coe.2 h1.1.le))
  · have h2 := S.times_order hq hqs hp hs h hT' hT
    exact absurd (h1.2.trans_le h2) (not_lt.2 (ENNReal.coe_le_coe.2 het.le))

theorem closed_mem (hp : p.ofChord c) (hs : p.side = .right) {e : ℝ≥0} {l : ℝ≥0∞} (hT : Times R p e l)
    {t : ℝ≥0} (het : e ≤ t) (htl : (t : ℝ≥0∞) ≤ l) : pt (R t) ∈ closure (onSphere p.dom) := by
  -- first for `e ≤ t < l`
  have key : ∀ t : ℝ≥0, e ≤ t → (t : ℝ≥0∞) < l → pt (R t) ∈ closure (onSphere p.dom) := by
    intro t het htl
    have h1 : t ∈ closure {s : ℝ≥0 | R s ∈ points p.dom} := by
      obtain ⟨v, htv, hvl⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 htl
      have htv' := ENNReal.coe_lt_coe.1 htv
      rw [mem_closure_iff_frequently]
      intro hev
      obtain ⟨b, hb, hsub⟩ := exists_Ico_subset_of_mem_nhds hev ⟨v, htv'⟩
      obtain ⟨s, hs', hgen⟩ := S.gen t (min b v) (lt_min hb htv')
      exact hsub ⟨hs'.1.le, hs'.2.trans_le (min_le_left _ _)⟩
        (S.generic_mem hp hs hT (het.trans_lt hs'.1)
          ((ENNReal.coe_lt_coe.2 (hs'.2.trans_le (min_le_right _ _))).trans hvl) hgen)
    exact map_mem_closure (f := fun s => pt (R s)) (OnePoint.continuous_coe.comp S.hR.1) h1
      fun s hs' => mem_image_of_mem pt hs'
  rcases htl.eq_or_lt with h | h
  · rw [← hT.exit t h.symm, exit_eq hp]
    exact (run_mem hp S.good.1 (time_unit hp (right_mem_Icc.2 hp.2.1.le))).2 (right_mem_Icc.2 hp.2.1.le)
  · exact key t het h

/-- **`(e, l)` is exactly the set of times spent in the shed of the pocket.** -/
theorem shed_iff (hp : p.ofChord c) (hs : p.side = .right) {e : ℝ≥0} {l : ℝ≥0∞} (hT : Times R p e l)
    {t : ℝ≥0} : pt (R t) ∈ shed c p ↔ e < t ∧ (t : ℝ≥0∞) < l := by
  refine ⟨S.time_of_shed hp hs hT, fun h => ?_⟩
  by_contra hn
  rcases S.edge_time hT (shed_edge hp (S.closed_mem hp hs hT h.1.le h.2.le) hn) with h1 | h1
  · exact h.1.ne h1.symm
  · exact h.2.ne h1

/-! ### Pasting -/

theorem mem_chordR {x : ℂ} : pt x ∈ (chordOf S.hR).trace ↔ x ∈ range R := by
  rw [← chordOf_finiteTrace S.hR]; rfl

omit S in
theorem mem_between {y : Curve} (hy : y.Simple) {a b x : Sph} (hab : y.precedes a b) :
    x ∈ (y.between a b).trace ↔ y.precedes a x ∧ y.precedes x b := by
  obtain ⟨h1, h2, h3⟩ := hab
  have e1 := N17_2Step.firstTime_spec h1
  have e2 := N17_2Step.firstTime_spec h2
  rw [show (y.between a b).trace = y.run '' Icc (y.firstTime {a}) (y.firstTime {b}) from
    N15_1.trace_part y e1.1.1 h3 e2.1.2]
  constructor
  · rintro ⟨u, hu, rfl⟩
    have hu' : u ∈ unitInterval := ⟨e1.1.1.trans hu.1, hu.2.trans e2.1.2⟩
    have hm := mem_image_of_mem y.run hu'
    have hf := firstTime_run hy hu'
    exact ⟨⟨h1, hm, by rw [hf]; exact hu.1⟩, ⟨hm, h2, by rw [hf]; exact hu.2⟩⟩
  · rintro ⟨h4, h5⟩
    exact ⟨_, ⟨h4.2.2, h5.2.2⟩, (N17_2Step.firstTime_spec h4.2.1).2⟩

theorem follows_prec {p : Pocket} {e : ℝ≥0} {l : ℝ≥0∞} (hT : Times R p e l) :
    (chordOf S.hR).precedes p.entry p.exit := by
  rw [hT.entry]
  rcases eq_or_ne l ⊤ with hl | hl
  · rw [hT.exit_top hl]; exact chord_precedes_pole S.hR (pt_mem_chord S.hR e)
  · lift l to ℝ≥0 using hl
    rw [hT.exit l rfl, chord_precedes_pt]; exact ENNReal.coe_le_coe.1 hT.lt.le

theorem mem_between_R {p : Pocket} {e : ℝ≥0} {l : ℝ≥0∞} (hT : Times R p e l) (t : ℝ≥0) :
    pt (R t) ∈ ((chordOf S.hR).between p.entry p.exit).trace ↔ e ≤ t ∧ (t : ℝ≥0∞) ≤ l := by
  rw [mem_between S.goodR.1 (S.follows_prec hT), hT.entry, chord_precedes_pt]
  refine and_congr_right fun _ => ?_
  rcases eq_or_ne l ⊤ with hl | hl
  · rw [hT.exit_top hl, hl]; exact iff_of_true (chord_precedes_pole S.hR (pt_mem_chord S.hR t)) le_top
  · lift l to ℝ≥0 using hl
    rw [hT.exit l rfl, chord_precedes_pt]; exact ENNReal.coe_le_coe.symm

theorem follows (hp : p.ofChord c) (hs : p.side = .right) : p.follows (chordOf S.hR) := by
  obtain ⟨e, l, hT⟩ := S.exists_times hp hs
  refine ⟨S.follows_prec hT, fun x hx => ?_⟩
  rcases chord_cases S.hR ((mem_between S.goodR.1 (S.follows_prec hT)).1 hx).1.2.1 with h | ⟨t, h⟩
  · have h1 := ((mem_between S.goodR.1 (S.follows_prec hT)).1 hx).2
    rcases eq_or_ne l ⊤ with hl | hl
    · rw [h, ← hT.exit_top hl, exit_eq hp]
      exact (run_mem hp S.good.1 (time_unit hp (right_mem_Icc.2 hp.2.1.le))).2 (right_mem_Icc.2 hp.2.1.le)
    · lift l to ℝ≥0 using hl
      rw [h, hT.exit l rfl] at h1
      exact absurd h1 (chord_not_precedes_pole S.hR l)
  · rw [h] at hx ⊢
    have h1 := (S.mem_between_R hT t).1 hx
    exact S.closed_mem hp hs hT h1.1 h1.2

/-- **The right chord is pasted in the right pockets of the left chord.** -/
theorem pasted : Pasted c (chordOf S.hR) .right := by
  refine ⟨S.goodR.2, S.goodR.1, ?_, fun p hp hs => S.follows hp hs, fun p q hp hs hq hqs h => ?_, ?_⟩
  · rintro _ ⟨hx, x, hx0, rfl⟩
    obtain ⟨r, hr⟩ := S.mem_R (x := x) (by have : (0:ℝ) < 1 * x := hx0; linarith) (S.mem_trace.1 hx)
    exact (S.mem_chordR).2 ⟨r, hr⟩
  · obtain ⟨e, l, hT⟩ := S.exists_times hp hs
    obtain ⟨e', l', hT'⟩ := S.exists_times hq hqs
    have h1 := S.times_order hp hs hq hqs h hT hT'
    lift l to ℝ≥0 using ne_top_of_le_ne_top ENNReal.coe_ne_top h1
    rw [hT.exit l rfl, hT'.entry, chord_precedes_pt]
    exact ENNReal.coe_le_coe.1 h1
  · have key : ∀ t : ℝ≥0, pt (R t) ∈ closure (⋃ p : Pocket, ⋃ (_ : p.ofChord c ∧ p.side = .right),
        ((chordOf S.hR).between p.entry p.exit).trace) := by
      intro t
      have h1 : t ∈ closure {s : ℝ≥0 | R s ∈ H \ range L} := by
        rw [mem_closure_iff_frequently]
        intro hev
        obtain ⟨b, hb, hsub⟩ := exists_Ico_subset_of_mem_nhds hev ⟨t + 1, lt_add_one t⟩
        obtain ⟨s, hs', hgen⟩ := S.gen t b hb
        exact hsub ⟨hs'.1.le, hs'.2⟩ hgen
      refine map_mem_closure (f := fun s => pt (R s)) (OnePoint.continuous_coe.comp S.hR.1) h1 fun s hs' => ?_
      obtain ⟨q, hq, hmem⟩ := S.mem_pocket hs'
      have hqs := S.side_right hq ⟨s, rfl⟩ hmem
      obtain ⟨e, l, hT⟩ := S.exists_times hq hqs
      have h2 := S.time_of_shed hq hqs hT (Or.inl (Or.inl (mem_image_of_mem pt hmem)))
      exact mem_iUnion₂.2 ⟨q, ⟨hq, hqs⟩, (S.mem_between_R hT s).2 ⟨h2.1.le, h2.2.le⟩⟩
    intro x hx
    rcases chord_cases S.hR hx with rfl | ⟨t, rfl⟩
    · have hlim : Tendsto (fun s => pt (R s)) atTop (𝓝 pole) :=
        OnePoint.tendsto_coe_infty.comp (by
          rw [coclosedCompact_eq_cocompact, ← Metric.cobounded_eq_cocompact]
          exact tendsto_norm_atTop_iff_cobounded.1 S.hR.2.2.2)
      exact isClosed_closure.mem_of_tendsto hlim (Eventually.of_forall key)
    · exact key t

end Pair

end IGBlueprint.Lib.ExtYu
