import MoT.TopExc

/-!
# Lemma 1.2 for a good pair

A nondegenerate horizontal segment through an end of a vertical makes its time a one-sided minimum
    of the
corresponding path; a horizontal segment meets a vertical where that path takes the level of the
    segment.
-/

open Set MoT.Top

namespace MoT.Pf.S01_D0

variable {T : ℝ} {x y : ℝ → ℝ} {C : ℝ}

/-- A nondegenerate interval on which `f` is at least `f t` makes `t` a one-sided minimum. -/
theorem oneSidedMin_of_forall {f : ℝ → ℝ} {a b t : ℝ} (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ T)
    (ht : t ∈ Icc a b) (hf : ∀ u ∈ Icc a b, f t ≤ f u) : OneSidedMin T f t := by
  rcases ht.1.lt_or_eq with h | h
  · exact ⟨a, ⟨ha, hab.le.trans hb⟩, h.ne, fun u hu =>
      hf u (uIcc_subset_Icc (left_mem_Icc.2 hab.le) ht hu)⟩
  · exact ⟨b, ⟨ha.trans hab.le, hb⟩, (h ▸ hab).ne', fun u hu =>
      hf u (uIcc_subset_Icc (right_mem_Icc.2 hab.le) ht hu)⟩

/-- **D0.** Lemma 1.2 for a good pair. -/
theorem GoodPair.lemma_1_2 (h : GoodPair T x y) (hC : ∀ t ∈ Icc 0 T, x t + y t < C) :
    (∀ t ∈ Ioo 0 T, ¬ ((∃ a b h, a < b ∧ LowerHoriz T x a b h ∧ (t, x t) ∈ hseg a b h) ∧
        (∃ a b h, a < b ∧ UpperHoriz T y C a b h ∧ (t, C - y t) ∈ hseg a b h))) ∧
      ∀ a b h, a < b → 0 < h → h < C → (LowerHoriz T x a b h ∨ UpperHoriz T y C a b h) →
        {t ∈ Icc 0 T | (vert x y C t ∩ hseg a b h).Nonempty}.encard ≤ 3 := by
  refine ⟨fun t ht => ?_, fun a b k hab _ _ hH => ?_⟩
  · rintro ⟨⟨a, b, k, hab, ⟨ha, -, hb, -, hx⟩, hm⟩, ⟨a', b', k', hab', ⟨ha', -, hb', -, hy⟩, hm'⟩⟩
    obtain ⟨htI, htk : x t = k⟩ := hm
    obtain ⟨htI', htk' : C - y t = k'⟩ := hm'
    refine h.notBoth t ht ⟨oneSidedMin_of_forall ha hab hb htI fun u hu => htk ▸ hx u hu,
      oneSidedMin_of_forall ha' hab' hb' htI' fun u hu => ?_⟩
    have := hy u hu
    linarith
  · rcases hH with ⟨ha, -, hb, -, hx⟩ | ⟨ha, -, hb, -, hy⟩
    · refine le_trans (encard_le_encard ?_) (h.threex a b k ha hab hb hx)
      rintro t ⟨-, p, ⟨hp1, hp2⟩, hp3, hp4 : p.2 = k⟩
      obtain rfl : p.1 = t := hp1
      exact ⟨hp3, le_antisymm (hp4 ▸ hp2.1) (hx _ hp3)⟩
    · refine le_trans (encard_le_encard ?_) (h.threey a b (C - k) ha hab hb fun u hu => by
        have := hy u hu
        linarith)
      rintro t ⟨-, p, ⟨hp1, hp2⟩, hp3, hp4 : p.2 = k⟩
      obtain rfl : p.1 = t := hp1
      refine ⟨hp3, ?_⟩
      have h1 := hy _ hp3
      have h2 := hp2.2
      linarith

end MoT.Pf.S01_D0
