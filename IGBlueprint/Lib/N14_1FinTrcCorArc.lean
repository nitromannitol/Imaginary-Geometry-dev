import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Convex.Topology
import Mathlib.Topology.Connected.PathConnected
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic

/-!
# Simple arcs in the plane, as sets

`JArc A x y`: `A` is a simple arc from `x` to `y`, or one point. Union of two arcs, the first visit of a closed set, images, segments, and
**`arc_join`**: two points of an open connected set are the ends of a simple arc in the set.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology

namespace IGBlueprint.Lib.N14_1FinTrcCor

/-- `A` is a simple arc from `x` to `y`, or one point. -/
def JArc (A : Set ℂ) (x y : ℂ) : Prop := (x = y ∧ A = {x}) ∨
  ∃ β : ℝ → ℂ, ContinuousOn β (Icc 0 1) ∧ InjOn β (Icc 0 1) ∧ β 0 = x ∧ β 1 = y ∧ β '' Icc 0 1 = A

variable {A B K U : Set ℂ} {x y z w : ℂ}

theorem i0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
theorem i1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩

theorem jarc_pt (x : ℂ) : JArc {x} x x := Or.inl ⟨rfl, rfl⟩

theorem JArc.left (h : JArc A x y) : x ∈ A := by
  rcases h with ⟨-, rfl⟩ | ⟨β, -, -, rfl, -, rfl⟩
  · exact rfl
  · exact ⟨0, i0, rfl⟩

theorem JArc.right (h : JArc A x y) : y ∈ A := by
  rcases h with ⟨rfl, rfl⟩ | ⟨β, -, -, -, rfl, rfl⟩
  · exact rfl
  · exact ⟨1, i1, rfl⟩

theorem JArc.compact (h : JArc A x y) : IsCompact A := by
  rcases h with ⟨-, rfl⟩ | ⟨β, hc, -, -, -, rfl⟩
  · exact isCompact_singleton
  · exact isCompact_Icc.image_of_continuousOn hc

theorem JArc.symm (h : JArc A x y) : JArc A y x := by
  rcases h with ⟨rfl, rfl⟩ | ⟨β, hc, hi, h0, h1, rfl⟩
  · exact jarc_pt _
  · have hm : MapsTo (fun s : ℝ => 1 - s) (Icc 0 1) (Icc 0 1) := fun s hs => ⟨by linarith [hs.2], by linarith [hs.1]⟩
    refine Or.inr ⟨fun s => β (1 - s), hc.comp (by fun_prop) hm, fun s hs t ht e => ?_, by simpa using h1, by simpa using h0, ?_⟩
    · have := hi (hm hs) (hm ht) e; linarith
    · apply Subset.antisymm
      · rintro _ ⟨s, hs, rfl⟩; exact ⟨_, hm hs, rfl⟩
      · rintro _ ⟨s, hs, rfl⟩; exact ⟨1 - s, hm hs, by simp⟩

theorem JArc.joined (h : JArc A x y) : JoinedIn A x y := by
  rcases h with ⟨rfl, rfl⟩ | ⟨β, hc, -, h0, h1, rfl⟩
  · exact JoinedIn.refl rfl
  · exact JoinedIn.ofLine hc h0 h1 Subset.rfl

theorem JArc.image {f : ℂ → ℂ} (h : JArc A x y) (hc : ContinuousOn f A) (hi : InjOn f A) : JArc (f '' A) (f x) (f y) := by
  rcases h with ⟨rfl, rfl⟩ | ⟨β, hb, hj, rfl, rfl, rfl⟩
  · rw [image_singleton]; exact jarc_pt _
  · exact Or.inr ⟨f ∘ β, hc.comp hb (mapsTo_image _ _), hi.comp hj (mapsTo_image _ _), rfl, rfl, image_comp _ _ _⟩

theorem jarc_seg (x y : ℂ) : JArc (segment ℝ x y) x y := by
  by_cases h : x = y
  · subst h; rw [segment_same]; exact jarc_pt _
  · exact Or.inr ⟨AffineMap.lineMap x y, AffineMap.lineMap_continuous.continuousOn, (AffineMap.lineMap_injective ℝ h).injOn,
      by simp, by simp, (segment_eq_image_lineMap ℝ x y).symm⟩

/-- **The first visit of a closed set.** -/
theorem JArc.first (h : JArc A x y) (hK : IsClosed K) (hy : y ∈ K) : ∃ z ∈ K, ∃ A' ⊆ A, JArc A' x z ∧ A' ∩ K ⊆ {z} := by
  by_cases hx : x ∈ K
  · exact ⟨x, hx, {x}, singleton_subset_iff.2 h.left, jarc_pt x, inter_subset_left⟩
  rcases h with ⟨rfl, rfl⟩ | ⟨β, hc, hi, rfl, rfl, rfl⟩
  · exact absurd hy hx
  have hS : IsCompact (Icc (0 : ℝ) 1 ∩ β ⁻¹' K) :=
    isCompact_Icc.of_isClosed_subset (hc.preimage_isClosed_of_isClosed isClosed_Icc hK) inter_subset_left
  obtain ⟨T, ⟨hT, hTK⟩, hmin⟩ := hS.exists_isLeast ⟨1, i1, hy⟩
  have hT0 : 0 < T := lt_of_le_of_ne hT.1 fun e => hx (by rw [e]; exact hTK)
  have hm : MapsTo (fun s : ℝ => T * s) (Icc 0 1) (Icc 0 1) := fun s hs =>
    ⟨mul_nonneg hT.1 hs.1, (mul_le_mul hT.2 hs.2 hs.1 zero_le_one).trans (by norm_num)⟩
  refine ⟨β T, hTK, (fun s => β (T * s)) '' Icc 0 1, ?_, Or.inr ⟨_, hc.comp (by fun_prop) hm, fun s hs t ht e => ?_, by simp, by simp, rfl⟩, ?_⟩
  · rintro _ ⟨s, hs, rfl⟩; exact ⟨_, hm hs, rfl⟩
  · exact mul_left_cancel₀ hT0.ne' (hi (hm hs) (hm ht) e)
  · rintro _ ⟨⟨s, hs, rfl⟩, hk⟩
    have h1 : T ≤ T * s := hmin ⟨hm hs, hk⟩
    have h2 : s = 1 := le_antisymm hs.2 (by nlinarith)
    simp [h2]

/-- The end of an arc is a limit of its other points. -/
theorem JArc.acc (h : JArc A x y) (hxy : x ≠ y) : y ∈ closure (A \ {y}) := by
  rcases h with ⟨e, -⟩ | ⟨β, hc, hi, rfl, rfl, rfl⟩
  · exact absurd e hxy
  have h1 : (1 : ℝ) ∈ closure (Ico (0 : ℝ) 1) := by rw [closure_Ico zero_ne_one]; exact i1
  refine closure_mono ?_ (((hc 1 i1).mono Ico_subset_Icc_self).mem_closure_image h1)
  rintro _ ⟨s, hs, rfl⟩
  exact ⟨⟨s, Ico_subset_Icc_self hs, rfl⟩, fun e => hs.2.ne (hi (Ico_subset_Icc_self hs) i1 e)⟩

/-- The concatenation of two arcs which meet only at the joint. -/
theorem cat {f g : ℝ → ℂ} (hf : ContinuousOn f (Icc 0 1)) (hg : ContinuousOn g (Icc 0 1)) (fi : InjOn f (Icc 0 1)) (gi : InjOn g (Icc 0 1))
    (e : f 1 = g 0) (h : f '' Icc 0 1 ∩ g '' Icc 0 1 ⊆ {f 1}) :
    ∃ β : ℝ → ℂ, ContinuousOn β (Icc 0 1) ∧ InjOn β (Icc 0 1) ∧ (∀ s ∈ Icc (0 : ℝ) (1 / 2), β s = f (2 * s)) ∧
      ∀ s ∈ Icc (1 / 2 : ℝ) 1, β s = g (2 * s - 1) := by
  let β : ℝ → ℂ := fun s => if s ≤ 1 / 2 then f (2 * s) else g (2 * s - 1)
  have b1 : ∀ s ∈ Icc (0 : ℝ) (1 / 2), β s = f (2 * s) := fun s hs => ite_eq_left hs.2
  have b2 : ∀ s ∈ Icc (1 / 2 : ℝ) 1, β s = g (2 * s - 1) := fun s hs => by
    rcases hs.1.eq_or_lt with h1 | h1
    · rw [b1 s ⟨by linarith, h1.ge⟩, ← h1]; norm_num; exact e
    · exact ite_eq_right (not_le.2 h1)
  have m1 : MapsTo (fun s : ℝ => 2 * s) (Icc 0 (1 / 2)) (Icc 0 1) := fun s hs => ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have m2 : MapsTo (fun s : ℝ => 2 * s - 1) (Icc (1 / 2) 1) (Icc 0 1) := fun s hs => ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have hU : Icc (0 : ℝ) 1 = Icc 0 (1 / 2) ∪ Icc (1 / 2) 1 := (Icc_union_Icc_eq_Icc (by norm_num) (by norm_num)).symm
  refine ⟨β, ?_, ?_, b1, b2⟩
  · rw [hU]
    exact ((hf.comp (by fun_prop) m1).congr b1).union_of_isClosed ((hg.comp (by fun_prop) m2).congr b2) isClosed_Icc isClosed_Icc
  · have key : ∀ s ∈ Icc (0 : ℝ) (1 / 2), ∀ t ∈ Icc (1 / 2 : ℝ) 1, β s = β t → s = t := fun s hs t ht e1 => by
      rw [b1 s hs, b2 t ht] at e1
      have h1 : f (2 * s) = f 1 := h ⟨⟨_, m1 hs, rfl⟩, ⟨_, m2 ht, e1.symm⟩⟩
      have h2 := fi (m1 hs) i1 h1
      have h3 := gi (m2 ht) i0 (by rw [← e1, h1, e])
      dsimp only at h2 h3; linarith
    rintro s hs t ht e1
    rw [hU] at hs ht
    rcases hs with hs | hs <;> rcases ht with ht | ht
    · have := fi (m1 hs) (m1 ht) (by rw [← b1 s hs, ← b1 t ht, e1]); dsimp only at this; linarith
    · exact key s hs t ht e1
    · exact (key t ht s hs e1.symm).symm
    · have := gi (m2 hs) (m2 ht) (by rw [← b2 s hs, ← b2 t ht, e1]); dsimp only at this; linarith

theorem JArc.union (h : JArc A x y) (h' : JArc B y z) (hAB : A ∩ B ⊆ {y}) : JArc (A ∪ B) x z := by
  rcases h with ⟨rfl, rfl⟩ | ⟨f, hf, fi, rfl, rfl, rfl⟩
  · rwa [union_eq_right.2 (singleton_subset_iff.2 h'.left)]
  rcases h' with ⟨rfl, rfl⟩ | ⟨g, hg, gi, e, rfl, rfl⟩
  · rw [union_eq_left.2 (singleton_subset_iff.2 (show f 1 ∈ f '' Icc 0 1 from ⟨1, i1, rfl⟩))]; exact Or.inr ⟨f, hf, fi, rfl, rfl, rfl⟩
  obtain ⟨β, hc, hi, b1, b2⟩ := cat hf hg fi gi e.symm hAB
  refine Or.inr ⟨β, hc, hi, by rw [b1 0 ⟨le_rfl, by norm_num⟩]; simp, by rw [b2 1 ⟨by norm_num, le_rfl⟩]; norm_num, ?_⟩
  apply Subset.antisymm
  · rintro _ ⟨s, hs, rfl⟩
    rcases le_total s (1 / 2) with h1 | h1
    · rw [b1 s ⟨hs.1, h1⟩]; exact Or.inl ⟨_, ⟨by linarith [hs.1], by linarith⟩, rfl⟩
    · rw [b2 s ⟨h1, hs.2⟩]; exact Or.inr ⟨_, ⟨by linarith, by linarith [hs.2]⟩, rfl⟩
  · rintro _ (⟨s, hs, rfl⟩ | ⟨s, hs, rfl⟩)
    · exact ⟨s / 2, ⟨by linarith [hs.1], by linarith [hs.2]⟩, by
        rw [b1 _ ⟨by linarith [hs.1], by linarith [hs.2]⟩]; congr 1; ring⟩
    · exact ⟨(s + 1) / 2, ⟨by linarith [hs.1], by linarith [hs.2]⟩, by
        rw [b2 _ ⟨by linarith [hs.1], by linarith [hs.2]⟩]; congr 1; ring⟩

/-- **Two points of an open connected set are the ends of a simple arc in it.** -/
theorem arc_join (hU : IsOpen U) (hc : IsPreconnected U) (hx : x ∈ U) (hy : y ∈ U) : ∃ A ⊆ U, JArc A x y := by
  have step : ∀ z w, (∃ A ⊆ U, JArc A x z) → segment ℝ z w ⊆ U → ∃ A ⊆ U, JArc A x w := by
    rintro z w ⟨A, hA, h⟩ hs
    have hcl : IsClosed (segment ℝ z w) := (jarc_seg z w).compact.isClosed
    obtain ⟨p, hp, A', hA', h1, h2⟩ := h.first hcl (left_mem_segment ℝ z w)
    have h3 : segment ℝ p w ⊆ segment ℝ z w := (convex_segment z w).segment_subset hp (right_mem_segment ℝ z w)
    exact ⟨_, union_subset (hA'.trans hA) (h3.trans hs), h1.union (jarc_seg p w) fun q hq => h2 ⟨hq.1, h3 hq.2⟩⟩
  have ball : ∀ z ∈ U, ∃ r > 0, ∀ w ∈ Metric.ball z r, segment ℝ z w ⊆ U ∧ segment ℝ w z ⊆ U := fun z hz => by
    obtain ⟨r, hr, hb⟩ := Metric.isOpen_iff.1 hU z hz
    have hz' := Metric.mem_ball_self (x := z) hr
    exact ⟨r, hr, fun w hw => ⟨((convex_ball z r).segment_subset hz' hw).trans hb, ((convex_ball z r).segment_subset hw hz').trans hb⟩⟩
  have o1 : IsOpen {w | w ∈ U ∧ ∃ A ⊆ U, JArc A x w} := by
    rw [Metric.isOpen_iff]
    rintro z ⟨hz, h⟩
    obtain ⟨r, hr, hb⟩ := ball z hz
    exact ⟨r, hr, fun w hw => ⟨(hb w hw).1 (right_mem_segment ℝ z w), step z w h (hb w hw).1⟩⟩
  have o2 : IsOpen {w | w ∈ U ∧ ¬ ∃ A ⊆ U, JArc A x w} := by
    rw [Metric.isOpen_iff]
    rintro z ⟨hz, h⟩
    obtain ⟨r, hr, hb⟩ := ball z hz
    exact ⟨r, hr, fun w hw => ⟨(hb w hw).1 (right_mem_segment ℝ z w), fun h' => h (step w z h' (hb w hw).2)⟩⟩
  exact (hc.subset_left_of_subset_union o1 o2 (disjoint_left.2 fun w h h' => h'.2 h.2)
    (fun w hw => (em _).imp (fun h => ⟨hw, h⟩) fun h => ⟨hw, h⟩) ⟨x, hx, hx, {x}, singleton_subset_iff.2 hx, jarc_pt x⟩ hy).2

end IGBlueprint.Lib.N14_1FinTrcCor
