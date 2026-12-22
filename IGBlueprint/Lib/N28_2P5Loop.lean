import IGBlueprint.Lib.N28_2P5Arcs
import IGBlueprint.Lib.N28_2FinPerDef
import IGBlueprint.Lib.N28_2FinTrackC

/-!
# Node 28.2, the landing chart: the arcs of a loop

`per`: the position on the loop, extended periodically to the left. `split_loop`: two points of the loop split it
into two arcs. `PastLoop` in the terms of the outside `jordanOut` of the loop.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Bornology

namespace IGBlueprint.Lib.N28_2P5

open IGBlueprint IGBlueprint.Lib.N28_2FinPer
open IGBlueprint.Lib.N28_2Fin (IsPath)
open InteractingSLE.WangWu InteractingSLE.Foundations.ThetaCurve
open LQGMetric.JordanMap (IsJordanCurve)

/-- The affine parameter from `v` to `w`. -/
def seg (v w x : ℝ) : ℝ := v + x * (w - v)

theorem seg_mem {v w x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) : seg v w x ∈ uIcc v w := by
  rw [mem_uIcc]
  unfold seg
  rcases le_total v w with h | h
  · left; constructor <;> nlinarith [hx.1, hx.2]
  · right; constructor <;> nlinarith [hx.1, hx.2]

theorem seg_surj {v w s : ℝ} (hvw : v ≠ w) (hs : s ∈ uIcc v w) : ∃ x ∈ Icc (0 : ℝ) 1, seg v w x = s := by
  have h0 : w - v ≠ 0 := sub_ne_zero.2 hvw.symm
  refine ⟨(s - v) / (w - v), ?_, by unfold seg; field_simp; ring⟩
  rw [mem_uIcc] at hs
  rcases hs with h | h
  · have h1 : 0 < w - v := lt_of_le_of_ne (by linarith) h0.symm
    exact ⟨div_nonneg (by linarith) h1.le, (div_le_one h1).2 (by linarith)⟩
  · have h1 : 0 < v - w := lt_of_le_of_ne (by linarith) (fun h => h0 (by linarith))
    rw [show (s - v) / (w - v) = (v - s) / (v - w) by rw [← neg_sub v w, ← neg_sub v s, neg_div_neg_eq]]
    exact ⟨div_nonneg (by linarith) h1.le, (div_le_one h1).2 (by linarith)⟩

theorem seg_zero (v w : ℝ) : seg v w 0 = v := by simp [seg]
theorem seg_one (v w : ℝ) : seg v w 1 = w := by simp [seg]

theorem seg_inj {v w x x' : ℝ} (hvw : v ≠ w) (h : seg v w x = seg v w x') : x = x' := by
  unfold seg at h
  exact mul_right_cancel₀ (sub_ne_zero.2 hvw.symm) (add_left_cancel h)

theorem arcFrom_seg {f : ℝ → ℂ} {v w : ℝ} (hvw : v ≠ w) (hc : ContinuousOn f (uIcc v w)) (hi : InjOn f (uIcc v w)) :
    IsArcFrom (f ∘ seg v w) (f v) (f w) :=
  ⟨hc.comp (by unfold seg; fun_prop) fun _ hx => seg_mem hx,
    fun x hx x' hx' h => seg_inj hvw (hi (seg_mem hx) (seg_mem hx') h), by simp [seg_zero], by simp [seg_one]⟩

theorem arc_seg {f : ℝ → ℂ} {v w : ℝ} (hvw : v ≠ w) : arc (f ∘ seg v w) = f '' uIcc v w := by
  apply Subset.antisymm
  · rintro _ ⟨x, hx, rfl⟩
    exact ⟨_, seg_mem hx, rfl⟩
  · rintro _ ⟨s, hs, rfl⟩
    obtain ⟨x, hx, rfl⟩ := seg_surj hvw hs
    exact ⟨x, hx, rfl⟩

theorem mem_arcInt_seg {f : ℝ → ℂ} {v w s : ℝ} (hvw : v ≠ w) (hs : s ∈ uIcc v w) (h1 : s ≠ v) (h2 : s ≠ w) :
    f s ∈ arcInt (f ∘ seg v w) := by
  obtain ⟨x, hx, rfl⟩ := seg_surj hvw hs
  refine ⟨x, ⟨lt_of_le_of_ne hx.1 fun h => h1 ?_, lt_of_le_of_ne hx.2 fun h => h2 ?_⟩, rfl⟩
  · rw [← h, seg_zero]
  · rw [h, seg_one]

/-- The position on the loop, extended periodically to the left of `u`. -/
def per (p : ℝ → ℂ) (u t v : ℝ) : ℂ := if v < u then p (v + (t - u)) else p v

section Per

variable {p : ℝ → ℂ} {u t : ℝ} (hut : u < t) (hc : ContinuousOn p (Icc u t)) (hi : InjOn p (Ico u t)) (hb : p u = p t)
include hut hc hi hb

omit hut hc hi hb in
theorem per_of_ge {v : ℝ} (h : u ≤ v) : per p u t v = p v := ite_eq_right h.not_gt

omit hut hc hi in
theorem per_of_le {v : ℝ} (h : v ≤ u) : per p u t v = p (v + (t - u)) := by
  rcases h.lt_or_eq with h | rfl
  · exact ite_eq_left h
  · rw [per_of_ge le_rfl, hb]; congr 1; ring

omit hi in
theorem per_cont : ContinuousOn (per p u t) (Icc (u - (t - u)) t) := by
  have h1 : ContinuousOn (per p u t) (Icc (u - (t - u)) u) :=
    (hc.comp (f := fun v => v + (t - u)) (by fun_prop) fun v hv => ⟨by linarith [hv.1], by linarith [hv.2]⟩).congr
      fun v hv => per_of_le hb hv.2
  have h2 : ContinuousOn (per p u t) (Icc u t) := hc.congr fun v hv => per_of_ge hv.1
  rw [← Icc_union_Icc_eq_Icc (by linarith : u - (t - u) ≤ u) hut.le]
  exact h1.union_of_isClosed h2 isClosed_Icc isClosed_Icc

omit hc hi in
theorem per_base (v : ℝ) (hv : v ∈ Icc (u - (t - u)) t) :
    ∃ v' ∈ Ico u t, per p u t v = p v' ∧ (v' = v ∨ (v' = v + (t - u) ∧ v < u) ∨ (v = t ∧ v' = u)) := by
  rcases lt_or_ge v u with h | h
  · exact ⟨v + (t - u), ⟨by linarith [hv.1], by linarith⟩, per_of_le hb h.le, Or.inr (Or.inl ⟨rfl, h⟩)⟩
  · rcases hv.2.lt_or_eq with h' | h'
    · exact ⟨v, ⟨h, h'⟩, per_of_ge h, Or.inl rfl⟩
    · exact ⟨u, ⟨le_rfl, hut⟩, by rw [per_of_ge h, h', hb], Or.inr (Or.inr ⟨h', rfl⟩)⟩

omit hc in
/-- Equal positions differ by one turn. -/
theorem per_eq {v w : ℝ} (hv : v ∈ Icc (u - (t - u)) t) (hw : w ∈ Icc (u - (t - u)) t) (hvw : v ≤ w)
    (h : per p u t v = per p u t w) : w = v ∨ t - u ≤ w - v := by
  obtain ⟨v', hv', h1, h2⟩ := per_base hut hb v hv
  obtain ⟨w', hw', h3, h4⟩ := per_base hut hb w hw
  have h5 : v' = w' := hi hv' hw' (by rw [← h1, ← h3, h])
  have := hv'.1; have := hv'.2
  rcases h2 with h2 | ⟨h2, h2'⟩ | ⟨h2, h2'⟩ <;> rcases h4 with h4 | ⟨h4, h4'⟩ | ⟨h4, h4'⟩
  · left; linarith
  · exfalso; linarith
  · right; linarith
  · right; linarith
  · left; linarith
  · right; linarith
  · left; linarith [hw.2]
  · exfalso; linarith
  · left; linarith

/-- **Two points split the loop into two arcs.** -/
theorem split_loop {y₀ y₁ : ℝ} (h0 : u ≤ y₀) (h01 : y₀ < y₁) (h1 : y₁ < t) :
    IsArcFrom (p ∘ seg y₀ y₁) (p y₀) (p y₁) ∧ IsArcFrom (per p u t ∘ seg y₀ (y₁ - (t - u))) (p y₀) (p y₁) ∧
      arc (p ∘ seg y₀ y₁) = p '' Icc y₀ y₁ ∧
      arc (p ∘ seg y₀ y₁) ∩ arc (per p u t ∘ seg y₀ (y₁ - (t - u))) ⊆ {p y₀, p y₁} ∧
      arc (p ∘ seg y₀ y₁) ∪ arc (per p u t ∘ seg y₀ (y₁ - (t - u))) = p '' Icc u t ∧
      ∀ y ∈ Ioo y₁ t, p y ∈ arcInt (per p u t ∘ seg y₀ (y₁ - (t - u))) := by
  have hT : y₁ - (t - u) < u := by linarith
  have hne : y₀ ≠ y₁ - (t - u) := by linarith
  have hu1 : uIcc y₀ (y₁ - (t - u)) = Icc (y₁ - (t - u)) y₀ := by rw [uIcc_comm, uIcc_of_le (by linarith)]
  have hu0 : uIcc y₀ y₁ = Icc y₀ y₁ := uIcc_of_le h01.le
  have hsub : Icc (y₁ - (t - u)) y₀ ⊆ Icc (u - (t - u)) t := Icc_subset_Icc (by linarith) (by linarith)
  have hinj : InjOn (per p u t) (Icc (y₁ - (t - u)) y₀) := by
    have key : ∀ v ∈ Icc (y₁ - (t - u)) y₀, ∀ w ∈ Icc (y₁ - (t - u)) y₀, v ≤ w → per p u t v = per p u t w → w = v :=
      fun v hv w hw hvw h => (per_eq hut hi hb (hsub hv) (hsub hw) hvw h).resolve_right (by linarith [hv.1, hw.2])
    intro v hv w hw h
    rcases le_total v w with h2 | h2
    · exact (key v hv w hw h2 h).symm
    · exact key w hw v hv h2 h.symm
  have e0 : per p u t y₀ = p y₀ := per_of_ge h0
  have e1 : per p u t (y₁ - (t - u)) = p y₁ := by rw [per_of_le hb hT.le]; congr 1; ring
  have a1 := arc_seg (f := p) h01.ne
  have a2 := arc_seg (f := per p u t) hne
  rw [hu0] at a1
  rw [hu1] at a2
  refine ⟨arcFrom_seg h01.ne (by rw [hu0]; exact hc.mono (Icc_subset_Icc h0 h1.le))
      (by rw [hu0]; exact hi.mono fun v (hv : v ∈ Icc y₀ y₁) =>
        show v ∈ Ico u t from ⟨h0.trans hv.1, hv.2.trans_lt h1⟩), ?_, a1, ?_, ?_, ?_⟩
  · have := arcFrom_seg hne (hu1 ▸ (per_cont hut hc hb).mono hsub) (hu1 ▸ hinj)
    rwa [e0, e1] at this
  · rw [a1, a2]
    rintro _ ⟨⟨v, hv, rfl⟩, ⟨w, hw, hwv⟩⟩
    rw [← per_of_ge (p := p) (t := t) (h0.trans hv.1)] at hwv
    rcases per_eq hut hi hb (hsub hw) ⟨by linarith [hv.1], by linarith [hv.2]⟩ (hw.2.trans hv.1) hwv with h2 | h2
    · left; congr 1; linarith [hw.2, hv.1]
    · right; rw [mem_singleton_iff]; congr 1; linarith [hw.1, hv.2]
  · rw [a1, a2]
    apply Subset.antisymm
    · rintro _ (⟨v, hv, rfl⟩ | ⟨v, hv, rfl⟩)
      · exact ⟨v, ⟨h0.trans hv.1, hv.2.trans h1.le⟩, rfl⟩
      · obtain ⟨v', hv', h2, -⟩ := per_base hut hb v (hsub hv)
        exact ⟨v', Ico_subset_Icc_self hv', h2.symm⟩
    · rintro _ ⟨v, hv, rfl⟩
      rcases le_total v y₀ with h2 | h2
      · exact Or.inr ⟨v, ⟨by linarith [hv.1], h2⟩, per_of_ge hv.1⟩
      · rcases le_total v y₁ with h3 | h3
        · exact Or.inl ⟨v, ⟨h2, h3⟩, rfl⟩
        · refine Or.inr ⟨v - (t - u), ⟨by linarith, by linarith [hv.2]⟩, ?_⟩
          rw [per_of_le hb (by linarith [hv.2])]; congr 1; ring
  · intro y hy
    have : p y = per p u t (y - (t - u)) := by
      rw [per_of_le hb (by linarith [hy.2])]; congr 1; ring
    rw [this]
    refine mem_arcInt_seg hne (by rw [hu1]; exact ⟨by linarith [hy.1], by linarith [hy.2]⟩) ?_ ?_
    · linarith [hy.2]
    · intro h; linarith [hy.1]

/-- The loop is a Jordan curve. -/
theorem loop_jordan : IsJordanCurve (p '' Icc u t) := by
  obtain ⟨h1, h2, -, h3, h4, -⟩ := split_loop hut hc hi hb (y₀ := u) (y₁ := (u + t) / 2) le_rfl (by linarith)
    (by linarith)
  rw [← h4]; exact isJordanCurve_arc_union h1 h2 h3

end Per

/-- The two descriptions of the outside. -/
theorem outer_eq (C : Set ℂ) : outer C = jordanOut C := by
  ext z
  constructor
  · rintro ⟨U, h1, h2, h3, h4⟩
    exact ⟨h1 h3, fun h => h4 (h.subset (h2.subset_connectedComponentIn h3 h1))⟩
  · rintro ⟨h1, h2⟩
    exact ⟨_, connectedComponentIn_subset _ _, isPreconnected_connectedComponentIn, mem_connectedComponentIn h1, h2⟩

end IGBlueprint.Lib.N28_2P5
