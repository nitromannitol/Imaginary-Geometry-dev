import IGBlueprint.Lib.N17_3FinClock
import IGBlueprint.Lib.N17_1FinProd

/-!
# Node 17.3: traversals of a join and of an image under a chart

`Laid.chart`: the image of a traversal under a chart of the half-plane. `laid_join`: the traversal of the join of
two paths.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology

namespace IGBlueprint.Lib.N17_3Fin

open IGBlueprint IGBlueprint.Lib

local notation "I" => unitInterval

/-- The rim of the image of a chamber. -/
theorem image_rim {T : SphereMap} (hT : ContinuousOn T (closure half)) {U : Region} (hU : U ⊆ half)
    (ho : IsOpen (T '' U)) : closure (T '' U) = T '' closure U ∧ frontier (T '' U) ⊆ T '' frontier U := by
  have hcl : closure U ⊆ closure half := closure_mono hU
  have himg : closure (T '' U) = T '' closure U := by
    refine Subset.antisymm ?_ (hT.mono hcl).image_closure
    exact closure_minimal (image_mono subset_closure)
      (isClosed_closure.isCompact.image_of_continuousOn (hT.mono hcl)).isClosed
  refine ⟨himg, ?_⟩
  rw [ho.frontier_eq, himg]
  rintro _ ⟨⟨w, hw, rfl⟩, hn⟩
  exact ⟨w, ⟨hw, fun h => hn ⟨w, interior_subset h, rfl⟩⟩, rfl⟩

/-- **The image under a chart of the half-plane.** -/
theorem Laid.chart {q : ℝ → Sph} {A : Set ℕ} {E : ℕ → Chamber} {u v : ℕ → ℝ} (h : Laid q A E u v) {T : SphereMap}
    (hT : ContinuousOn T (closure half)) (hi : InjOn T (closure half)) (hq : ∀ s, q s ∈ closure half)
    (hE : ∀ i ∈ A, (E i).U ⊆ half ∧ IsOpen (T '' (E i).U)) :
    Laid (T ∘ q) A (fun i => (E i).image T) u v where
  data := h.data
  enter i hi := congrArg T (h.enter i hi)
  leave i hi := congrArg T (h.leave i hi)
  inside i hi := by
    show _ ⊆ closure (T '' (E i).U)
    rw [image_comp, (image_rim hT (hE i hi).1 (hE i hi).2).1]; exact image_mono (h.inside i hi)
  rim i hi := by
    show frontier (T '' (E i).U) ⊆ _
    rw [image_comp]
    exact (image_rim hT (hE i hi).1 (hE i hi).2).2.trans (image_mono (h.rim i hi))
  ne i hi' e := h.ne i hi' (hi (by rw [← h.enter i hi']; exact hq _) (by rw [← h.leave i hi']; exact hq _) e)

/-- Two paths, one after the other. -/
def after (a b : ℝ → Sph) (t : ℝ) : Sph := if t ≤ 1 / 2 then a (2 * t) else b (2 * t - 1)

theorem after_left (a b : ℝ → Sph) {s : ℝ} (hs : s ≤ 1) : after a b (s / 2) = a s := by
  unfold after; rw [if_pos (by linarith)]; congr 1; ring

theorem after_right {a b : ℝ → Sph} (hab : a 1 = b 0) {s : ℝ} (hs : 0 ≤ s) : after a b ((1 + s) / 2) = b s := by
  unfold after
  split_ifs with h
  · have : s = 0 := by linarith
    rw [this, ← hab]; congr 1; norm_num
  · congr 1; ring

theorem after_image_left (a b : ℝ → Sph) {s t : ℝ} (ht : t ≤ 1) :
    after a b '' Icc (s / 2) (t / 2) = a '' Icc s t := by
  ext x
  constructor
  · rintro ⟨r, hr, rfl⟩
    refine ⟨2 * r, ⟨by linarith [hr.1], by linarith [hr.2]⟩, ?_⟩
    rw [← after_left a b (s := 2 * r) (by linarith [hr.2])]; congr 1; ring
  · rintro ⟨r, hr, rfl⟩
    exact ⟨r / 2, ⟨by linarith [hr.1], by linarith [hr.2]⟩, after_left a b (hr.2.trans ht)⟩

theorem after_image_right {a b : ℝ → Sph} (hab : a 1 = b 0) {s t : ℝ} (hs : 0 ≤ s) :
    after a b '' Icc ((1 + s) / 2) ((1 + t) / 2) = b '' Icc s t := by
  ext x
  constructor
  · rintro ⟨r, hr, rfl⟩
    refine ⟨2 * r - 1, ⟨by linarith [hr.1], by linarith [hr.2]⟩, ?_⟩
    rw [← after_right hab (s := 2 * r - 1) (by linarith [hr.1])]; congr 1; ring
  · rintro ⟨r, hr, rfl⟩
    exact ⟨(1 + r) / 2, ⟨by linarith [hr.1], by linarith [hr.2]⟩, after_right hab (hs.trans hr.1)⟩

/-- The times of the join. -/
def times2 (A₁ : Set ℕ) (u₁ u₂ : ℕ → ℝ) (i : ℕ) : ℝ := by
  classical exact if i ∈ A₁ then u₁ i / 2 else (1 + u₂ i) / 2

theorem times2_left {A₁ : Set ℕ} {u₁ u₂ : ℕ → ℝ} {i : ℕ} (hi : i ∈ A₁) : times2 A₁ u₁ u₂ i = u₁ i / 2 := if_pos hi
theorem times2_right {A₁ : Set ℕ} {u₁ u₂ : ℕ → ℝ} {i : ℕ} (hi : i ∉ A₁) : times2 A₁ u₁ u₂ i = (1 + u₂ i) / 2 :=
  if_neg hi

/-- **The traversal of a join.** -/
theorem laid_join {a b : ℝ → Sph} (hab : a 1 = b 0) {A₁ A₂ : Set ℕ} {E : ℕ → Chamber} {u₁ v₁ u₂ v₂ : ℕ → ℝ}
    (h₁ : Laid a A₁ E u₁ v₁) (h₂ : Laid b A₂ E u₂ v₂) (hd : ∀ i ∈ A₂, i ∉ A₁) :
    Laid (after a b) (A₁ ∪ A₂) E (times2 A₁ u₁ u₂) (times2 A₁ v₁ v₂) := by
  have key : ∀ i ∈ A₁ ∪ A₂, (i ∈ A₁ ∧ times2 A₁ u₁ u₂ i = u₁ i / 2 ∧ times2 A₁ v₁ v₂ i = v₁ i / 2) ∨
      (i ∈ A₂ ∧ times2 A₁ u₁ u₂ i = (1 + u₂ i) / 2 ∧ times2 A₁ v₁ v₂ i = (1 + v₂ i) / 2) := by
    rintro i (hi | hi)
    · exact Or.inl ⟨hi, times2_left hi, times2_left hi⟩
    · exact Or.inr ⟨hi, times2_right (hd i hi), times2_right (hd i hi)⟩
  refine ⟨⟨fun i hi => ?_, fun i hi j hj hij => ?_, fun s t hs hst ht => ?_⟩, fun i hi => ?_, fun i hi => ?_,
    fun i hi => ?_, fun i hi => ?_, fun i hi => ?_⟩
  · rcases key i hi with ⟨h, e1, e2⟩ | ⟨h, e1, e2⟩ <;> rw [e1, e2]
    · obtain ⟨p1, p2, p3⟩ := h₁.data.1 i h
      exact ⟨by linarith, by linarith, by linarith⟩
    · obtain ⟨p1, p2, p3⟩ := h₂.data.1 i h
      exact ⟨by linarith, by linarith, by linarith⟩
  · rcases key i hi with ⟨h, e1, e2⟩ | ⟨h, e1, e2⟩ <;> rcases key j hj with ⟨h', e1', e2'⟩ | ⟨h', e1', e2'⟩ <;>
      rw [e1, e2, e1', e2']
    · exact (h₁.data.2.1 i h j h' hij).imp (fun h => by linarith) fun h => by linarith
    · left; linarith [(h₁.mem_v h).2, (h₂.mem_u h').1]
    · right; linarith [(h₁.mem_v h').2, (h₂.mem_u h).1]
    · exact (h₂.data.2.1 i h j h' hij).imp (fun h => by linarith) fun h => by linarith
  · rcases lt_or_ge s (1 / 2) with h1 | h1
    · obtain ⟨i, hi, x, ⟨h3, h4⟩, h5, h6⟩ := h₁.data.2.2 (2 * s) (min (2 * t) 1) (by linarith)
        (lt_min (by linarith) (by linarith)) (min_le_right _ _)
      refine ⟨i, Or.inl hi, x / 2, ⟨by linarith, ?_⟩, ?_⟩
      · linarith [h4.trans_le (min_le_left _ _)]
      · rw [times2_left hi, times2_left hi]; exact ⟨by linarith, by linarith⟩
    · obtain ⟨i, hi, x, ⟨h3, h4⟩, h5, h6⟩ := h₂.data.2.2 (2 * s - 1) (2 * t - 1) (by linarith) (by linarith)
        (by linarith)
      refine ⟨i, Or.inr hi, (1 + x) / 2, ⟨by linarith, by linarith⟩, ?_⟩
      rw [times2_right (hd i hi), times2_right (hd i hi)]; exact ⟨by linarith, by linarith⟩
  · rcases key i hi with ⟨h, e1, e2⟩ | ⟨h, e1, e2⟩ <;> rw [e1]
    · rw [after_left _ _ (h₁.mem_u h).2, h₁.enter i h]
    · rw [after_right hab (h₂.mem_u h).1, h₂.enter i h]
  · rcases key i hi with ⟨h, e1, e2⟩ | ⟨h, e1, e2⟩ <;> rw [e2]
    · rw [after_left _ _ (h₁.mem_v h).2, h₁.leave i h]
    · rw [after_right hab (h₂.mem_v h).1, h₂.leave i h]
  · rcases key i hi with ⟨h, e1, e2⟩ | ⟨h, e1, e2⟩ <;> rw [e1, e2]
    · rw [after_image_left _ _ (h₁.mem_v h).2]; exact h₁.inside i h
    · rw [after_image_right hab (h₂.mem_u h).1]; exact h₂.inside i h
  · rcases key i hi with ⟨h, e1, e2⟩ | ⟨h, e1, e2⟩ <;> rw [e1, e2]
    · rw [after_image_left _ _ (h₁.mem_v h).2]; exact h₁.rim i h
    · rw [after_image_right hab (h₂.mem_u h).1]; exact h₂.rim i h
  · rcases key i hi with ⟨h, -⟩ | ⟨h, -⟩
    · exact h₁.ne i h
    · exact h₂.ne i h

end IGBlueprint.Lib.N17_3Fin
