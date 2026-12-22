import IGBlueprint.Lib.N40_3FinPerCon
import IGBlueprint.Lib.N28_2P4
import IGBlueprint.Lib.N28_2P10
import IGBlueprint.Lib.N28_2P8b

/-!
# Node 40.3: every old visit is a contact

`old_of_zero`: at a collision with times without collision shortly before, the ray is at an old point. `contact_of_old`: if the
ray at the time `s` is at an old point, and it is not at the first repeat after a rational time,
then `s` is a contact with a loop.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric
open scoped Real NNReal ENNReal

namespace IGBlueprint.Lib.N40_3Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N28_2FinPer IGBlueprint.Lib.N28_1Fin
open IGBlueprint.Lib.N28_2Fin (IsPath)
open IGBlueprint.Lib.N28_2P10 (Zero)

variable {e : PlaneRay} {a : Passage} {u t s S : ℝ}

/-- The passage reads the whole ray. -/
structure Whole (e : PlaneRay) (a : Passage) : Prop where
  path : IsPath a
  all : a.I = univ
  pos : a.pos = e.η

theorem Whole.earlier_sub (ha : Whole e a) (h : GoodPlane e) (t : ℝ) : a.earlier t ⊆ N28_2P4.past e.η t := by
  unfold Passage.earlier
  rw [ha.all, ha.pos, univ_inter]
  exact closure_minimal (fun x hx => mem_insert_of_mem _ hx) (isCompact_trace h.gen t).isClosed

theorem Whole.loop (ha : Whole e a) (h : GoodPlane e) (hut : u < t) (he : e.η u = e.η t) (hi : InjOn e.η (Ico u t)) :
    Loop a u t := by
  obtain ⟨h1, h2⟩ := N28_2P4.loop_of_plane h hut he
  rw [← ha.pos] at h1 h2 he hi
  refine ⟨hut, by rw [ha.all]; exact subset_univ _, he, hi, ?_, fun s _ hs => h2 s hs.le⟩
  rw [ha.pos] at h1 ⊢
  exact h1.mono_left (ha.earlier_sub h t)

theorem Whole.pastLoop (ha : Whole e a) (h : GoodPlane e) (hut : u < t) (he : e.η u = e.η t)
    (hi : InjOn e.η (Ico u t)) (hts : t < s) (hs : InjOn e.η (Icc t s)) : PastLoop a u t s := by
  refine ⟨ha.loop h hut he hi, hts, by rw [ha.all]; trivial, by rw [ha.pos]; exact hs, ?_, fun x x' hx hxx _ => ?_⟩
  · intro r hr r' hr' y hy y' hy' e1 e2
    rw [ha.pos] at e1 e2
    exact N28_2P4.contact_direction h hut he hi hs hr hr' hy hy' e1 e2
  · obtain ⟨v, hv, h1⟩ := N28_2P4.off_of_plane h hxx
    refine ⟨v, hv, fun h2 => h1 ?_⟩
    rw [ha.pos] at h2
    exact mem_insert_of_mem _ (image_mono (fun y hy => hy.2.trans hx) h2)

/-- After a time the ray is simple for a while beyond a time up to which it is simple. -/
theorem simple_more (h : GoodPlane e) (hts : t ≤ s) (hs : InjOn e.η (Icc t s)) : ∃ S > s, InjOn e.η (Icc t S) := by
  by_cases h1 : Rpt e.η t (s + 1)
  · obtain ⟨T, hT, ⟨u, hu, he⟩, hi⟩ := h.first h1
    have hsT : s < T := by
      by_contra! h2
      exact hu.2.ne (hs ⟨hu.1, hu.2.le.trans h2⟩ ⟨hT.1.le, h2⟩ he)
    exact ⟨(s + T) / 2, by linarith, hi.mono (Icc_subset_Ico_right (by linarith))⟩
  · refine ⟨s + 1, by linarith, fun x hx y hy he => ?_⟩
    by_contra hne
    rcases lt_or_gt_of_ne hne with h2 | h2
    · exact h1 ⟨x, y, hx.1, h2, hy.2, he⟩
    · exact h1 ⟨y, x, hy.1, h2, hx.2, he.symm⟩

/-- The first repeat after a rational time. -/
def FirstRep (e : PlaneRay) (q : ℚ) (T : ℝ) : Prop :=
  (q : ℝ) < T ∧ (∃ u ∈ Ico (q : ℝ) T, e.η u = e.η T) ∧ InjOn e.η (Ico (q : ℝ) T)

theorem first_rep (h : GoodPlane e) {q : ℚ} {t : ℝ} (hr : Rpt e.η q t) : ∃ T ≤ t, FirstRep e q T := by
  obtain ⟨T, hT, h1, h2⟩ := h.first hr
  exact ⟨T, hT.2, hT.1, h1, h2⟩

/-- **The last loop before a time.** -/
theorem last_loop (h : GoodPlane e) (h0 : ∃ u v, u < v ∧ v < s ∧ e.η u = e.η v) :
    ∃ (q : ℚ) (C : ℝ), C < s ∧ FirstRep e q C ∧ ∀ v < s, ¬ Rpt e.η C v := by
  obtain ⟨u₀, v₀, h1, h2, h3⟩ := h0
  obtain ⟨q₀, hq₀, hq₁⟩ := exists_rat_btwn (sub_one_lt u₀)
  obtain ⟨T₀, hT₀, hF₀⟩ := first_rep h (q := q₀) ⟨u₀, v₀, hq₁.le, h1, le_rfl, h3⟩
  obtain ⟨l, hl, hi, hle⟩ := h.lift
  obtain ⟨δ, hδ, hsep⟩ := repeat_sep (m := q₀) (t := s) hl.continuousOn hi.injOn fun x _ => hle x
  let A : Set ℝ := {T | T < s ∧ ∃ q : ℚ, q₀ ≤ q ∧ FirstRep e q T}
  have hA0 : T₀ ∈ A := ⟨hT₀.trans_lt h2, q₀, le_rfl, hF₀⟩
  have hAb : BddAbove A := ⟨s, fun T hT => hT.1.le⟩
  obtain ⟨C, ⟨hCs, q, hq, hF⟩, hC⟩ := exists_lt_of_lt_csSup ⟨T₀, hA0⟩ (show sSup A - δ / 2 < sSup A by linarith)
  refine ⟨q, C, hCs, hF, fun v hv ⟨x, y, hx, hxy, hy, he⟩ => ?_⟩
  obtain ⟨q', hq1, hq2⟩ := exists_rat_btwn (max_lt hF.1 (show C - δ / 2 < C by linarith))
  have hq0 : (q₀ : ℝ) ≤ q' := (Rat.cast_le.2 hq).trans ((le_max_left _ _).trans hq1.le)
  obtain ⟨T, hT, hFT⟩ := first_rep h (q := q') (t := y) ⟨x, y, hq2.le.trans hx, hxy, le_rfl, he⟩
  have h4 := le_csSup hAb (show T ∈ A from ⟨(hT.trans hy).trans_lt hv, q', by exact_mod_cast hq0, hFT⟩)
  obtain ⟨w, hw, hwe⟩ := hFT.2.1
  have h5 := hsep w T (hq0.trans hw.1) hw.2 ((hT.trans hy).trans hv.le) hwe
  linarith [hw.1, (le_max_right (q : ℝ) (C - δ / 2)).trans_lt hq1]

/-- **An old point is a contact.** -/
theorem contact_of_old (ha : Whole e a) (h : GoodPlane e)
    (hr : ∀ (q : ℚ) (T : ℝ), FirstRep e q T → T < s → e.η s ≠ e.η T) (ho : ∃ y < s, e.η y = e.η s) :
    ∃ u t S y, Contact a u t S s y := by
  by_cases h0 : ∃ u v, u < v ∧ v < s ∧ e.η u = e.η v
  swap
  · push Not at h0
    obtain ⟨y, hy, hye⟩ := ho
    have hi : InjOn e.η (Ico y s) := fun x hx z hz hxz => by
      by_contra hne
      rcases lt_or_gt_of_ne hne with h2 | h2
      · exact h0 x z h2 hz.2 hxz
      · exact h0 z x h2 hx.2 hxz.symm
    obtain ⟨S, hS, hiS⟩ := simple_more h le_rfl (show InjOn e.η (Icc s s) by simp)
    refine ⟨y, s, S, y, ha.pastLoop h hy hye hi hS hiS, ⟨le_rfl, hS⟩, ⟨le_rfl, hy⟩, by rw [ha.pos, hye], fun _ => ⟨rfl,
      (y + s) / 2, ⟨by linarith, by linarith⟩, fun v hv h2 => ?_⟩⟩
    rcases ha.earlier_sub h _ h2 with h3 | ⟨w, hw, h3⟩
    · rw [ha.pos] at h3; exact h.ne v h3
    · rw [ha.pos] at h3; exact h0 w v (lt_of_le_of_lt hw hv.1) hv.2 h3
  obtain ⟨q, C, hC, hF, hno⟩ := last_loop h h0
  obtain ⟨-, ⟨u, hu, he⟩, hi⟩ := hF
  have hi' : InjOn e.η (Ico u C) := hi.mono (Ico_subset_Ico_left hu.1)
  have hin : ∀ v < s, InjOn e.η (Icc C v) := fun v hv x hx y hy hxy => by
    by_contra hne
    rcases lt_or_gt_of_ne hne with h2 | h2
    · exact hno v hv ⟨x, y, hx.1, h2, hy.2, hxy⟩
    · exact hno v hv ⟨y, x, hy.1, h2, hx.2, hxy.symm⟩
  by_cases h1 : Rpt e.η C s
  · obtain ⟨T, hT, ⟨x, hx, hxe⟩, hiT⟩ := h.first h1
    have hTs : T = s := by
      by_contra hne
      exact hno T (hT.2.lt_of_ne hne) ⟨x, T, hx.1, hx.2, le_rfl, hxe⟩
    subst hTs
    have hCx : C < x := hx.1.lt_of_ne fun h2 => hr q C ⟨by linarith [hu.1, hu.2], ⟨u, hu, he⟩, hi⟩ hC (by rw [← hxe, h2])
    have hix : InjOn e.η (Ico x T) := hiT.mono (Ico_subset_Ico_left hx.1)
    obtain ⟨S, hS, hiS⟩ := simple_more h le_rfl (show InjOn e.η (Icc T T) by simp)
    refine ⟨x, T, S, x, ha.pastLoop h hx.2 hxe hix hS hiS, ⟨le_rfl, hS⟩, ⟨le_rfl, hx.2⟩, by rw [ha.pos, hxe], fun _ => ⟨rfl, ?_⟩⟩
    exact N28_2P8.first_of_prev ha.path (ha.loop h hx.2 hxe hix) hCx fun S' hS' => ha.pastLoop h hu.2 he hi' hS'.1 (hin S' hS'.2)
  · have hiC : InjOn e.η (Icc C s) := fun x hx y hy hxy => by
      by_contra hne
      rcases lt_or_gt_of_ne hne with h2 | h2
      · exact h1 ⟨x, y, hx.1, h2, hy.2, hxy⟩
      · exact h1 ⟨y, x, hy.1, h2, hx.2, hxy.symm⟩
    obtain ⟨S, hS, hiS⟩ := simple_more h hC.le hiC
    obtain ⟨y, hy, hye⟩ := ho
    have hyC : y ≤ C := by
      by_contra! h2
      exact hy.ne (hiC ⟨h2.le, hy.le⟩ ⟨hC.le, le_rfl⟩ hye)
    obtain ⟨z, hz, hze⟩ := N28_2P8.mem_loop ha.path (ha.loop h hu.2 he hi') (v := s) (by rw [ha.all]; trivial) hC
      (subset_closure ⟨y, ⟨by rw [ha.all]; trivial, hyC⟩, by rw [ha.pos, hye]⟩)
    exact ⟨u, C, S, z, ha.pastLoop h hu.2 he hi' (hC.trans hS) hiS, ⟨hC.le, hS⟩, hz, hze, fun h2 => absurd h2 hC.ne'⟩

/-- **A collision is at an old point.** -/
theorem old_of_zero (h : GoodPlane e) (hz : Zero e s) (hn : ∀ r < s, ∃ v ∈ Ioo r s, e.X v ∈ Ioo 0 (2 * π)) :
    ∃ y < s, e.η y = e.η s := by
  obtain ⟨δ, hδ, hs⟩ := N28_2P10.exists_simple h (s - 1) s
  obtain ⟨l, hl, hi, hle⟩ := h.lift
  obtain ⟨δ', hδ', hsep⟩ := repeat_sep (m := s - 1) (t := s) hl.continuousOn hi.injOn fun x _ => hle x
  set ε := min (min δ δ') (1 / 2) with hε
  have hε0 : 0 < ε := lt_min (lt_min hδ hδ') (by norm_num)
  have hε1 : ε ≤ δ := (min_le_left _ _).trans (min_le_left _ _)
  have hε2 : ε ≤ δ' := (min_le_left _ _).trans (min_le_right _ _)
  have hε3 : ε ≤ 1 / 2 := min_le_right _ _
  have key : e.η s ∈ e.trace (s - ε / 2) := by
    by_contra hn'
    obtain ⟨d, hd, h1⟩ := Metric.eventually_nhds_iff.1 ((N28_1Fin.continuous_eta h).continuousAt.eventually
      ((isCompact_trace h.gen (s - ε / 2)).isClosed.isOpen_compl.mem_nhds hn'))
    obtain ⟨v, hv, hvX⟩ := hn (max (s - ε / 2) (s - d)) (max_lt (by linarith) (by linarith))
    have hv1 := (le_max_left _ _).trans_lt hv.1
    have hv2 := (le_max_right _ _).trans_lt hv.1
    obtain ⟨t, ht, h2⟩ := N28_2P10.contact_of_zero h hv.2 hvX hz (hs v s (by linarith) le_rfl (by linarith))
    refine h1 (y := t) (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith [ht.1, ht.2]) ?_
    rcases h2 with h2 | ⟨w, hw, h2⟩
    · exact absurd h2 (h.ne t)
    · refine h2 ▸ Or.inr ⟨w, ?_, rfl⟩
      show w ≤ _
      by_contra! h3
      have := hsep w t (by linarith) (lt_of_le_of_lt hw ht.1) ht.2 h2
      linarith [ht.2]
  rcases key with h2 | ⟨w, hw, h2⟩
  · exact absurd h2 (h.ne s)
  · exact ⟨w, lt_of_le_of_lt hw (by linarith), h2⟩

end IGBlueprint.Lib.N40_3Fin
