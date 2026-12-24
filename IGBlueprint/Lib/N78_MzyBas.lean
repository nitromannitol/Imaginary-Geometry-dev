import IGBlueprint.Lib.N78_MwdSam
import IGBlueprint.Lib.N78_MxiGat
import IGBlueprint.Lib.N60_4FinSuf

/-!
# Node 78.1, `TrialBackStep`: the plane part

`Moved`: a second pair with the same held path, the same held auxiliary and the same two lines, whose moving auxiliary ends at another point of the receiver
arc. Then `Base` holds for the second pair (`Moved.base_y`): its moving auxiliary is a first piece of the same line.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N78_Mzy
open IGBlueprint IGBlueprint.AnnularCut IGBlueprint.Lib IGBlueprint.E3
open IGBlueprint.Lib.N78_Mwd (pr_proper firstTime_spec)

attribute [-instance] IGBlueprint.curveTopology

local notation "I" => unitInterval

/-- A first piece of a curve which ends in an interval of single times has a simple end. -/
theorem simple_first {L : Curve} {a c b : ℝ} (ha : 0 ≤ a) (hac : a < c) (hcb : c < b) (hb : b ≤ 1) (hs : ∀ τ ∈ Ioo a b, L.times (L.run τ) = {τ}) :
    simpleEnd (L.part 0 c) := by
  have hc0 : 0 < c := ha.trans_lt hac
  obtain ⟨κ, hκ⟩ := N62_7Fin.exists_clocked (F := fun s => L.run (0 + (c - 0) * s)) ((N17_2Window.continuous_run L).comp (by fun_prop)).continuousOn
  have hr : ∀ s ∈ Icc (0 : ℝ) 1, (L.part 0 c).run (κ s) = L.run (c * s) := fun s hs' => (hκ.run s hs').trans (by simp)
  have hI : ∀ s ∈ Icc (0 : ℝ) 1, c * s ∈ I := fun s hs' => ⟨mul_nonneg hc0.le hs'.1, by nlinarith [hs'.1, hs'.2]⟩
  -- a late time is met by no other time
  have key : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, a < c * t → L.run (c * s) = L.run (c * t) → s = t := fun s hs' t ht hat h => by
    have h1 : c * t ∈ Ioo a b := ⟨hat, lt_of_le_of_lt (by nlinarith [ht.2]) hcb⟩
    have h2 : c * s ∈ L.times (L.run (c * t)) := ⟨hI s hs', h⟩
    rw [hs _ h1] at h2
    exact mul_left_cancel₀ hc0.ne' h2
  obtain ⟨m, hm1, hm2⟩ := exists_between hac
  have hm : m / c ∈ Ioo (0 : ℝ) 1 := ⟨div_pos (ha.trans_lt hm1) hc0, (div_lt_one hc0).2 hm2⟩
  have hmI := Ioo_subset_Icc_self hm
  have hcm : c * (m / c) = m := by field_simp
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hσ : κ (m / c) ∈ I := hκ.maps hmI
  have n0 : κ (m / c) ≠ 0 := fun h => by
    have h3 := hr _ hmI
    rw [h.trans hκ.zero.symm, hr 0 h0] at h3
    exact hm.1.ne (key 0 h0 _ hmI (by rw [hcm]; exact hm1) h3)
  have n1 : κ (m / c) ≠ 1 := fun h => by
    have h3 := hr _ hmI
    rw [h.trans hκ.one.symm, hr 1 h1] at h3
    exact hm.2.ne' (key 1 h1 _ hmI (by rw [hcm]; exact hm1) h3)
  have late : ∀ v ∈ Icc (κ (m / c)) 1, ∃ t ∈ Icc (0 : ℝ) 1, κ t = v ∧ a < c * t := fun v hv => by
    obtain ⟨t, ht, rfl⟩ := hκ.surj ⟨hσ.1.trans hv.1, hv.2⟩
    rcases le_total (m / c) t with h | h
    · exact ⟨t, ht, rfl, hm1.trans_le (by rw [← hcm]; exact mul_le_mul_of_nonneg_left h hc0.le)⟩
    · exact ⟨m / c, hmI, le_antisymm hv.1 (hκ.mono ht hmI h), by rw [hcm]; exact hm1⟩
  refine ⟨κ (m / c), ⟨lt_of_le_of_ne hσ.1 n0.symm, lt_of_le_of_ne hσ.2 n1⟩, ?_, disjoint_left.2 ?_⟩
  · intro v hv w hw h
    obtain ⟨s, hs', rfl, -⟩ := late v hv
    obtain ⟨t, ht, rfl, hat⟩ := late w hw
    rw [hr s hs', hr t ht] at h
    rw [key s hs' t ht hat h]
  · rintro _ ⟨v, hv, rfl⟩ ⟨w, hw, h⟩
    obtain ⟨t, ht, rfl, hat⟩ := late w hw
    obtain ⟨s, hs', rfl⟩ := hκ.surj ⟨hv.1, hv.2.le.trans hσ.2⟩
    rw [hr s hs', hr t ht] at h
    rw [key s hs' t ht hat h.symm] at hv
    exact absurd hw.1 (not_le.2 hv.2)

/-- The line is cut at the end of the auxiliary, at a time of the arc. -/
theorem cut_line {e : Exp} {x : DirectedPair} {γ : Ray × Ray} {i : Bool} (hf : (aux e x γ i).finish ∈ (pr x i).trace)
    (hs : ∀ τ ∈ e.arc i, (line e x γ i).times ((line e x γ i).run τ) = {τ})
    (ha : (aux e x γ i).finish ∈ (line e x γ i).run '' e.arc i) :
    ∃ c ∈ e.arc i, (line e x γ i).part 0 c = aux e x γ i ∧ (line e x γ i).run c = (aux e x γ i).finish ∧
      (aux e x γ i).trace = (line e x γ i).run '' Icc 0 c ∧ (pr x i).run '' Icc (arrive e x γ i) 1 = (line e x γ i).run '' Icc c 1 := by
  obtain ⟨h1, h2, -⟩ := firstTime_spec hf
  have h1' : arrive e x γ i ∈ I := h1
  obtain ⟨c, hc, c1, c2⟩ := N60_4Fin.join_split (X := aux e x γ i) (Y := (pr x i).part (arrive e x γ i) 1) (by rw [N47_3Fin.run_part_zero]; exact h2.symm)
  change (line e x γ i).part 0 c = _ at c1
  change (line e x γ i).part c 1 = _ at c2
  have h3 : (line e x γ i).run c = (aux e x γ i).finish := by rw [← c1, N47_3Fin.run_part_one]
  obtain ⟨τ, hτ, eτ⟩ := ha
  have h4 : c ∈ (line e x γ i).times ((line e x γ i).run τ) := ⟨hc, h3.trans eτ.symm⟩
  rw [hs τ hτ] at h4
  obtain rfl : c = τ := h4
  refine ⟨c, hτ, c1, h3, ?_, ?_⟩
  · rw [← N47_3Fin.trace_part _ le_rfl hc.1 hc.2, c1]
  · rw [← N47_3Fin.trace_part _ hc.1 hc.2 le_rfl, ← N47_3Fin.trace_part _ h1'.1 h1'.2 le_rfl, c2]

/-- The held path does not meet the arc of the other line. -/
theorem arc_held {e : Exp} {j : Bool} {x : DirectedPair} {γ : Ray × Ray} (hB : Base e x γ) : Disjoint (pr x j).trace ((line e x γ (!j)).run '' e.arc (!j)) := by
  have hB0 := hB
  obtain ⟨-, -, -, -, -, -, h7, -⟩ := hB0
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, b15, b16, -⟩ := h7 (!j)
  refine disjoint_left.2 ?_
  rintro _ ⟨t, ht, rfl⟩ hz
  obtain ⟨-, -, a3⟩ := N78_Mxi.arr hB j
  rcases lt_or_ge t (arrive e x γ j) with h | h
  · obtain ⟨-, -, -, -, -, -, -, -, -, -, -, b12, -⟩ := h7 j
    have hU := connectedComponentIn_subset _ _ (b12 ⟨t, ⟨ht.1, h⟩, rfl⟩)
    have hl : (pr x j).run t ∈ (line e x γ (!j)).trace := by
      obtain ⟨v, hv, ev⟩ := hz
      rw [← ev]
      exact ⟨v, ⟨(b15 (Ioo_subset_Icc_self hv)).1.le, (b15 (Ioo_subset_Icc_self hv)).2.le⟩, rfl⟩
    rcases Bool.eq_false_or_eq_true (!j) with h0 | h0
    · rw [h0] at hl; exact hU (Or.inr hl)
    · rw [h0] at hl; exact hU (Or.inl hl)
  · refine disjoint_left.1 b16 hz ?_
    rw [Bool.not_not, a3]; exact Or.inr ⟨t, ⟨h, ht.2⟩, rfl⟩

structure Moved (e : Exp) (j : Bool) (x y : DirectedPair) (γ γ' : Ray × Ray) : Prop where
  base : Base e x γ
  first : y.1 ∈ properCurves
  second : y.2 ∈ properCurves
  lifts : orderedLifts (liftA y) (liftB y) y
  held : pr y j = pr x j
  same : E3.aux e y γ' j = E3.aux e x γ j
  line : ∀ i, E3.line e y γ' i = E3.line e x γ i
  hits : (E3.aux e y γ' (!j)).finish ∈ (pr y (!j)).trace
  foot : (E3.aux e y γ' (!j)).finish ∈ (E3.line e x γ (!j)).run '' e.arc (!j)
  start : (E3.aux e y γ' (!j)).start = pt (e.seed (!j))
  inside : (pr y (!j)).run '' Ico 0 (arrive e y γ' (!j)) ⊆
    connectedComponentIn (((E3.line e x γ false).trace ∪ (E3.line e x γ true).trace)ᶜ) (pt 0)

namespace Moved

variable {e : Exp} {j : Bool} {x y : DirectedPair} {γ γ' : Ray × Ray} (T : Moved e j x y γ γ')
include T

theorem cuts : ∃ c₁ ∈ e.arc (!j), ∃ c₂ ∈ e.arc (!j), (E3.line e x γ (!j)).part 0 c₂ = E3.aux e y γ' (!j) ∧
    (E3.line e x γ (!j)).run c₁ = (E3.aux e x γ (!j)).finish ∧ (E3.line e x γ (!j)).run c₂ = (E3.aux e y γ' (!j)).finish ∧
    (E3.aux e x γ (!j)).trace = (E3.line e x γ (!j)).run '' Icc 0 c₁ ∧ (E3.aux e y γ' (!j)).trace = (E3.line e x γ (!j)).run '' Icc 0 c₂ ∧
    (pr x (!j)).run '' Icc (arrive e x γ (!j)) 1 = (E3.line e x γ (!j)).run '' Icc c₁ 1 ∧
    (pr y (!j)).run '' Icc (arrive e y γ' (!j)) 1 = (E3.line e x γ (!j)).run '' Icc c₂ 1 := by
  obtain ⟨-, -, -, -, -, -, h7, -⟩ := T.base
  obtain ⟨-, -, -, -, -, -, -, b8, -, -, -, -, b13, -, b15, -, b17, -⟩ := h7 (!j)
  obtain ⟨c₁, h1, -, h3, h4, h5⟩ := cut_line b8 b17 b13
  obtain ⟨c₂, g1, g2, g3, g4, g5⟩ := cut_line (e := e) (x := y) (γ := γ') (i := !j) T.hits (by rw [T.line]; exact b17) (by rw [T.line]; exact T.foot)
  rw [T.line] at g2 g3 g4 g5
  exact ⟨c₁, h1, c₂, g1, g2, h3, g3, h4, g4, h5, g5⟩

/-- The new moving auxiliary is on the old one and on the arc. -/
theorem aux_sub : (E3.aux e y γ' (!j)).trace ⊆ (E3.aux e x γ (!j)).trace ∪ (E3.line e x γ (!j)).run '' e.arc (!j) := by
  obtain ⟨c₁, h1, c₂, h2, -, -, -, h3, h4, -⟩ := T.cuts
  rw [h3, h4]
  rintro _ ⟨s, hs, rfl⟩
  rcases le_or_gt s c₁ with h | h
  · exact Or.inl ⟨s, ⟨hs.1, h⟩, rfl⟩
  · exact Or.inr ⟨s, ⟨h1.1.trans h, hs.2.trans_lt h2.2⟩, rfl⟩

/-- The held path does not meet the arc of the other line. -/
theorem held_arc : Disjoint (pr x j).trace ((E3.line e x γ (!j)).run '' e.arc (!j)) := arc_held T.base

/-- A point of the new moving auxiliary which is not its end is on no path of `y`. -/
theorem aux_off : Disjoint ((E3.aux e y γ' (!j)).trace \ {(E3.aux e y γ' (!j)).finish}) (y.1.trace ∪ y.2.trace) := by
  rw [N78_Mwd.pr_union y j, T.held]
  have hB := T.base
  obtain ⟨-, -, -, -, -, -, h7, -⟩ := hB
  obtain ⟨-, -, -, -, -, -, -, -, b9, -, -, -, -, -, b15, b16, b17, -⟩ := h7 (!j)
  rw [N78_Mwd.pr_union x j] at b9
  obtain ⟨c₁, h1, c₂, h2, -, f1, f2, h3, h4, k1, k2⟩ := T.cuts
  have hc₁ := b15 (Ioo_subset_Icc_self h1)
  have hc₂ := b15 (Ioo_subset_Icc_self h2)
  refine disjoint_left.2 fun z hz hz' => ?_
  rcases hz' with h | h
  · rcases T.aux_sub hz.1 with g | g
    · by_cases hf : z = (E3.aux e x γ (!j)).finish
      · exact disjoint_left.1 T.held_arc h (by rw [hf, ← f1]; exact ⟨c₁, h1, rfl⟩)
      · exact disjoint_left.1 b9 ⟨g, hf⟩ (Or.inl h)
    · exact disjoint_left.1 T.held_arc h g
  · obtain ⟨t, ht, rfl⟩ := h
    have hz1 := hz.1
    rw [h4] at hz1
    obtain ⟨s, hs, es⟩ := hz1
    have hs1 : s ∈ I := ⟨hs.1, hs.2.trans hc₂.2.le⟩
    have hsc : s < c₂ := hs.2.lt_of_ne fun h0 => hz.2 (by rw [mem_singleton_iff, ← es, h0, f2])
    rcases lt_or_ge t (arrive e y γ' (!j)) with h | h
    · have hU := connectedComponentIn_subset _ _ (T.inside ⟨t, ⟨ht.1, h⟩, rfl⟩)
      have h5 : (pr y (!j)).run t ∈ (E3.line e x γ (!j)).trace := by rw [← es]; exact ⟨s, hs1, rfl⟩
      rcases Bool.eq_false_or_eq_true (!j) with h0 | h0
      · rw [h0] at h5 hU; exact hU (Or.inr h5)
      · rw [h0] at h5 hU; exact hU (Or.inl h5)
    · have h5 : (pr y (!j)).run t ∈ (E3.line e x γ (!j)).run '' Icc c₂ 1 := k2 ▸ ⟨t, ⟨h, ht.2⟩, rfl⟩
      obtain ⟨w, hw, ew⟩ := h5
      have hw1 : w ∈ I := ⟨hc₂.1.le.trans hw.1, hw.2⟩
      have hsa : s ∉ e.arc (!j) := fun h0 => by
        have h6 : w ∈ (E3.line e x γ (!j)).times ((E3.line e x γ (!j)).run s) := ⟨hw1, ew.trans es.symm⟩
        rw [b17 s h0] at h6
        exact absurd hw.1 (not_le.2 ((show w = s from h6) ▸ hsc))
      have hwa : w ∉ e.arc (!j) := fun h0 => by
        have h6 : s ∈ (E3.line e x γ (!j)).times ((E3.line e x γ (!j)).run w) := ⟨hs1, es.trans ew.symm⟩
        rw [b17 w h0] at h6
        exact absurd hw.1 (not_le.2 ((show s = w from h6) ▸ hsc))
      have hs2 : s < c₁ := lt_of_not_ge fun h0 => hsa ⟨h1.1.trans_le h0, hsc.trans h2.2⟩
      have hw2 : c₁ ≤ w := le_of_not_gt fun h0 => hwa ⟨h2.1.trans_le hw.1, h0.trans h1.2⟩
      have b9' := disjoint_left.1 b9
      refine @b9' ((E3.line e x γ (!j)).run s) ⟨by rw [h3]; exact ⟨s, ⟨hs.1, hs2.le⟩, rfl⟩, fun h0 => ?_⟩ (Or.inr ?_)
      · have h6 : s ∈ (E3.line e x γ (!j)).times ((E3.line e x γ (!j)).run c₁) := ⟨hs1, (show _ = _ from h0).trans f1.symm⟩
        rw [b17 c₁ h1] at h6
        exact hs2.ne h6
      · have h6 : (E3.line e x γ (!j)).run w ∈ (pr x (!j)).run '' Icc (arrive e x γ (!j)) 1 := k1 ▸ ⟨w, ⟨hw2, hw.2⟩, rfl⟩
        rw [es, ← ew]
        obtain ⟨t', ht', et'⟩ := h6
        exact ⟨t', ⟨(N78_Mxi.arr T.base (!j)).1.1.trans ht'.1, ht'.2⟩, et'⟩

theorem aux_all (i : Bool) : Disjoint ((E3.aux e y γ' i).trace \ {(E3.aux e y γ' i).finish}) (y.1.trace ∪ y.2.trace) := by
  rcases Bool.eq_or_eq_not i j with rfl | rfl
  · rw [N78_Mwd.pr_union y i, T.held, T.same]
    have hB := T.base
    obtain ⟨-, -, -, -, -, -, h7, -⟩ := hB
    obtain ⟨-, -, -, -, -, -, -, -, b9, -⟩ := h7 i
    refine disjoint_left.2 fun z hz hz' => ?_
    rw [N78_Mwd.pr_union x i] at b9
    rcases hz' with h | ⟨t, ht, rfl⟩
    · exact disjoint_left.1 b9 hz (Or.inl h)
    · -- the new path is in the region and then on the other line
      have hl : (pr y (!i)).run t ∈ (E3.line e x γ i).trace := by rw [(N78_Mxi.arr T.base i).2.2]; exact Or.inl hz.1
      rcases lt_or_ge t (arrive e y γ' (!i)) with h | h
      · have hU := connectedComponentIn_subset _ _ (T.inside ⟨t, ⟨ht.1, h⟩, rfl⟩)
        rcases Bool.eq_false_or_eq_true i with h0 | h0
        · rw [h0] at hl hU; exact hU (Or.inr hl)
        · rw [h0] at hl hU; exact hU (Or.inl hl)
      · obtain ⟨-, -, -, -, -, -, -, b8, -, -, -, -, b13, -, b15, b16, b17, -⟩ := h7 (!i)
        obtain ⟨c₁, h1, c₂, h2, -, f1, f2, h3, h4, k1, k2⟩ := T.cuts
        have h5 : (pr y (!i)).run t ∈ (E3.line e x γ (!i)).run '' Icc c₂ 1 := k2 ▸ ⟨t, ⟨h, ht.2⟩, rfl⟩
        obtain ⟨w, hw, ew⟩ := h5
        by_cases hwa : w ∈ e.arc (!i)
        · exact disjoint_left.1 b16 ⟨w, hwa, rfl⟩ (by rw [ew, Bool.not_not]; exact hl)
        have hw2 : c₁ ≤ w := le_of_not_gt fun h0 => hwa ⟨h2.1.trans_le hw.1, h0.trans h1.2⟩
        have h6 : (E3.line e x γ (!i)).run w ∈ (pr x (!i)).run '' Icc (arrive e x γ (!i)) 1 := k1 ▸ ⟨w, ⟨hw2, hw.2⟩, rfl⟩
        obtain ⟨t', ht', et'⟩ := h6
        exact disjoint_left.1 b9 hz (Or.inr ⟨t', ⟨(N78_Mxi.arr T.base (!i)).1.1.trans ht'.1, ht'.2⟩, et'.trans ew⟩)
  · exact T.aux_off

/-- **`Base` for the second pair.** -/
theorem base_y (lens : ∀ i, (∃ l, lensProp e y i l) ∧ (∃ u ∈ H, (lensOf e y i).liftMap u = e.logSeed i) ∧
    ∃ t, landsAt e y i (rayOf γ' i) t ∧ (E3.aux e y γ' i).finish = pt ((lensOf e y i).project (t : ℂ))) (gap : GapZero e y γ') : Base e y γ' := by
  have hB := T.base
  obtain ⟨-, -, -, a4, a5, a6, a7, -⟩ := hB
  have hdis : ∀ i, Disjoint (E3.aux e x γ i).trace ((E3.line e x γ (!i)).run '' e.arc (!i)) := fun i => by
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, b16, -⟩ := a7 (!i)
    refine disjoint_left.2 fun z hz hz' => disjoint_left.1 b16 hz' ?_
    rw [Bool.not_not, (N78_Mxi.arr T.base i).2.2]; exact Or.inl hz
  have hd0 : Disjoint (E3.aux e x γ j).trace (E3.aux e x γ (!j)).trace := by cases j; exacts [a5, a5.symm]
  have hd : Disjoint (E3.aux e y γ' j).trace (E3.aux e y γ' (!j)).trace := by
    rw [T.same]
    refine disjoint_left.2 fun z hz hz' => ?_
    rcases T.aux_sub hz' with h | h
    · exact disjoint_left.1 hd0 hz h
    · exact disjoint_left.1 (hdis j) hz h
  have hd' : Disjoint (E3.aux e y γ' false).trace (E3.aux e y γ' true).trace := by cases j; exacts [hd, hd.symm]
  unfold Base
  simp only [T.line]
  refine ⟨T.first, T.second, T.lifts, a4, hd', a6, fun i => ?_, gap⟩
  obtain ⟨-, -, -, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, -, b15⟩ := a7 i
  have b14 : ∀ τ ∈ unitInterval, (pr y i).run τ ∈ (E3.line e x γ i).run '' e.arc i → ∀ i' : Bool,
      ((pr y i).part τ 1).trace ∩ (E3.aux e y γ' i').trace ⊆ {(E3.aux e y γ' i').finish} := by
    rintro τ hτ - i' z ⟨hz, hz'⟩
    by_contra hne
    refine disjoint_left.1 (T.aux_all i') ⟨hz', hne⟩ ?_
    rw [N47_3Fin.trace_part _ hτ.1 hτ.2 le_rfl] at hz
    obtain ⟨t, ht, rfl⟩ := hz
    have : (pr y i).run t ∈ (pr y i).trace := ⟨t, ⟨hτ.1.trans ht.1, ht.2⟩, rfl⟩
    cases i
    · exact Or.inl this
    · exact Or.inr this
  refine ⟨(lens i).1, (lens i).2.1, (lens i).2.2, ?_⟩
  rcases Bool.eq_or_eq_not i j with rfl | rfl
  · have ha : arrive e y γ' i = arrive e x γ i := by unfold arrive; rw [T.same, T.held]
    have h9 := T.aux_all i
    rw [T.same] at h9
    rw [T.same, ha, T.held]
    rw [T.held] at b14
    exact ⟨b4, b5, b6, b7, b8, h9, b10, b11, b12, b13, b14, b15⟩
  · obtain ⟨c₁, h1, c₂, h2, g0, f1, f2, h3, h4, k1, k2⟩ := T.cuts
    have hc₂ := b15.1 (Ioo_subset_Icc_self h2)
    have hab := h2.1.trans h2.2
    refine ⟨?_, T.start, ?_, b7, T.hits, T.aux_off, b10, b11, T.inside, T.foot, b14, b15⟩
    · rw [← g0]
      exact simple_first (b15.1 ⟨le_rfl, hab.le⟩).1.le h2.1 h2.2 (b15.1 ⟨hab.le, le_rfl⟩).2.le b15.2.2.1
    · rintro z ⟨t, ht, rfl⟩
      have h5 : (E3.aux e y γ' (!j)).run t ∈ (E3.aux e y γ' (!j)).trace := ⟨t, Ioo_subset_Icc_self ht, rfl⟩
      rw [h4] at h5
      obtain ⟨s, hs, es⟩ := h5
      rw [← es]
      exact b15.2.2.2.2 ⟨s, ⟨hs.1, hs.2.trans h2.2.le⟩, rfl⟩

end Moved

end IGBlueprint.Lib.N78_Mzy
