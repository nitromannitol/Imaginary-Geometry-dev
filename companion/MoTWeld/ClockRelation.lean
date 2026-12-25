import Mathlib

/-!
# The closure of a relation read by a clock

Let `c` be a clock on `[0,1)`, `P` a set of pairs of times in the open square and `S = (c × c) '' P`. The closure of `S` in the whole plane gives the same
equivalence relation as the closure of `P` in the open square, provided no point `(0,y)`, `(y,0)` with `y > 0` is a limit of `S`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology

namespace MoT.Weld.Seam

/-- A clock on `[0,1)`: a homeomorphism onto `[0,∞)`. -/
structure Clock (c : ℝ → ℝ) : Prop where
  cont : ContinuousOn c (Ico 0 1)
  mono : StrictMonoOn c (Ico 0 1)
  zero : c 0 = 0
  onto : ∀ y, 0 < y → ∃ t ∈ Ioo (0 : ℝ) 1, c t = y

namespace Clock

variable {c : ℝ → ℝ} (h : Clock c)
include h

theorem pos {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) : 0 < c t := by
  have := h.mono (a := 0) (b := t) ⟨le_rfl, zero_lt_one⟩ ⟨ht.1.le, ht.2⟩ ht.1
  rwa [h.zero] at this

theorem top : Tendsto c (𝓝[<] 1) atTop := by
  refine tendsto_atTop.2 fun M => ?_
  obtain ⟨t, ht, e⟩ := h.onto (max M 1) (by positivity)
  filter_upwards [Ioo_mem_nhdsLT ht.2] with u hu
  have := h.mono (a := t) (b := u) ⟨ht.1.le, ht.2⟩ ⟨(ht.1.trans hu.1).le, hu.2⟩ hu.1
  linarith [le_max_left M 1]

/-- **In the open square the closure may be taken before or after reading the clock.** -/
theorem closure_iff {P : Set (ℝ × ℝ)} (hP : P ⊆ Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1) {t u : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) (hu : u ∈ Ioo (0 : ℝ) 1) :
    (c t, c u) ∈ closure (Prod.map c c '' P) ↔ (t, u) ∈ closure P := by
  have hs : ∀ {x : ℝ}, x ∈ Ioo (0 : ℝ) 1 → x ∈ Ico (0 : ℝ) 1 := fun hx => ⟨hx.1.le, hx.2⟩
  constructor
  · intro H
    refine mem_closure_iff_nhds.2 fun N hN => ?_
    obtain ⟨A, hA, B, hB, hAB⟩ := mem_nhds_prod_iff.1 hN
    have box : ∀ {x : ℝ} {A : Set ℝ}, x ∈ Ioo (0 : ℝ) 1 → A ∈ 𝓝 x → ∃ a b, a ∈ Ioo (0 : ℝ) 1 ∧ b ∈ Ioo (0 : ℝ) 1 ∧ a < x ∧ x < b ∧ Ioo a b ⊆ A := by
      intro x A hx hA
      obtain ⟨a, b, hab, hsub⟩ := mem_nhds_iff_exists_Ioo_subset.1 (inter_mem hA (Ioo_mem_nhds hx.1 hx.2))
      obtain ⟨a', h1, h2⟩ := exists_between hab.1
      obtain ⟨b', h3, h4⟩ := exists_between hab.2
      exact ⟨a', b', (hsub ⟨h1, h2.trans hab.2⟩).2, (hsub ⟨hab.1.trans h3, h4⟩).2, h2, h3, fun y hy => (hsub ⟨h1.trans hy.1, hy.2.trans h4⟩).1⟩
    obtain ⟨a, b, ha, hb, hat, htb, hA'⟩ := box ht hA
    obtain ⟨a', b', ha', hb', hau, hub, hB'⟩ := box hu hB
    have hO : Ioo (c a) (c b) ×ˢ Ioo (c a') (c b') ∈ 𝓝 (c t, c u) :=
      prod_mem_nhds (Ioo_mem_nhds (h.mono (hs ha) (hs ht) hat) (h.mono (hs ht) (hs hb) htb))
        (Ioo_mem_nhds (h.mono (hs ha') (hs hu) hau) (h.mono (hs hu) (hs hb') hub))
    obtain ⟨_, hz, x, hx, rfl⟩ := mem_closure_iff_nhds.1 H _ hO
    have hx' := hP hx
    exact ⟨x, hAB ⟨hA' ⟨(h.mono.lt_iff_lt (hs ha) (hs hx'.1)).1 hz.1.1, (h.mono.lt_iff_lt (hs hx'.1) (hs hb)).1 hz.1.2⟩,
      hB' ⟨(h.mono.lt_iff_lt (hs ha') (hs hx'.2)).1 hz.2.1, (h.mono.lt_iff_lt (hs hx'.2) (hs hb')).1 hz.2.2⟩⟩, hx⟩
  · intro H
    have hc : ∀ {x : ℝ}, x ∈ Ioo (0 : ℝ) 1 → ContinuousAt c x := fun hx => h.cont.continuousAt (Ico_mem_nhds hx.1 hx.2)
    have hm : ContinuousAt (Prod.map c c) (t, u) := ContinuousAt.prodMap (hc ht) (hc hu)
    exact hm.continuousWithinAt.mem_closure_image H

/-- **The quotient of the clock.** `run` is the curve; it is at its starting point only at time `0`. -/
theorem quotient {X : Type} {run : ℝ → X} {P : Set (ℝ × ℝ)} (hP : P ⊆ Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1)
    (h0 : ∀ t ∈ Ico (0 : ℝ) 1, run t = run 0 → t = 0)
    (hf : ∀ t ∈ Ioo (0 : ℝ) 1, ∀ u ∈ Ioo (0 : ℝ) 1, run t = run u ↔
      Relation.EqvGen (fun x y => (x, y) ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1 ∩ closure P) t u)
    (h1 : ∀ y, ((0 : ℝ), y) ∈ closure (Prod.map c c '' P) → y ≤ 0) (h2 : ∀ x, (x, (0 : ℝ)) ∈ closure (Prod.map c c '' P) → x ≤ 0)
    {t u : ℝ} (ht : t ∈ Ico (0 : ℝ) 1) (hu : u ∈ Ico (0 : ℝ) 1) :
    run t = run u ↔ Relation.EqvGen (fun x y => (x, y) ∈ closure (Prod.map c c '' P)) (c t) (c u) := by
  have hz : (0 : ℝ) ∈ Ico (0 : ℝ) 1 := ⟨le_rfl, zero_lt_one⟩
  constructor
  · intro H
    rcases ht.1.eq_or_lt with h' | h'
    · subst h'
      rw [h0 u hu H.symm]; exact .refl _
    rcases hu.1.eq_or_lt with h'' | h''
    · subst h''
      rw [h0 t ht H]; exact .refl _
    have H' := (hf t ⟨h', ht.2⟩ u ⟨h'', hu.2⟩).1 H
    clear H ht hu h' h''
    induction H' with
    | rel x y hxy => exact .rel _ _ ((h.closure_iff hP hxy.1.1 hxy.1.2).2 hxy.2)
    | refl x => exact .refl _
    | symm x y _ ih => exact ih.symm
    | trans x y z _ _ i1 i2 => exact i1.trans _ _ _ i2
  · have nn : closure (Prod.map c c '' P) ⊆ Ici (0 : ℝ) ×ˢ Ici (0 : ℝ) := by
      refine closure_minimal ?_ (isClosed_Ici.prod isClosed_Ici)
      rintro _ ⟨x, hx, rfl⟩
      exact ⟨(h.pos (hP hx).1).le, (h.pos (hP hx).2).le⟩
    have key : ∀ x y, Relation.EqvGen (fun x y => (x, y) ∈ closure (Prod.map c c '' P)) x y →
        x = y ∨ ∃ t ∈ Ico (0 : ℝ) 1, ∃ u ∈ Ico (0 : ℝ) 1, c t = x ∧ c u = y ∧ run t = run u := by
      intro x y H
      induction H with
      | rel x y hxy =>
        obtain ⟨hx, hy⟩ := nn hxy
        rcases (show (0 : ℝ) ≤ x from hx).eq_or_lt with h' | h'
        · subst h'
          exact .inl (le_antisymm hy (h1 y hxy))
        rcases (show (0 : ℝ) ≤ y from hy).eq_or_lt with h'' | h''
        · subst h''
          exact .inl (le_antisymm (h2 x hxy) hx)
        obtain ⟨t, ht, rfl⟩ := h.onto x h'
        obtain ⟨u, hu, rfl⟩ := h.onto y h''
        exact .inr ⟨t, ⟨ht.1.le, ht.2⟩, u, ⟨hu.1.le, hu.2⟩, rfl, rfl, (hf t ht u hu).2 (.rel _ _ ⟨⟨ht, hu⟩, (h.closure_iff hP ht hu).1 hxy⟩)⟩
      | refl x => exact .inl rfl
      | symm x y _ ih =>
        rcases ih with rfl | ⟨t, ht, u, hu, a, b, e⟩
        · exact .inl rfl
        · exact .inr ⟨u, hu, t, ht, b, a, e.symm⟩
      | trans x y z _ _ i1 i2 =>
        rcases i1 with rfl | ⟨t, ht, u, hu, a, b, e⟩
        · exact i2
        rcases i2 with rfl | ⟨t', ht', u', hu', a', b', e'⟩
        · exact .inr ⟨t, ht, u, hu, a, b, e⟩
        · have : u = t' := h.mono.injOn hu ht' (b.trans a'.symm)
          subst this
          exact .inr ⟨t, ht, u', hu', a, b', e.trans e'⟩
    intro H
    rcases key _ _ H with h' | ⟨t', ht', u', hu', a, b, e⟩
    · rw [h.mono.injOn ht hu h']
    · rwa [h.mono.injOn ht' ht a, h.mono.injOn hu' hu b] at e

end Clock

/-- **No limit on the axis.** `S` has points of arbitrarily small second and positive first coordinate, below which it stays in order. -/
theorem no_axis {S : Set (ℝ × ℝ)} (H : ∀ ε > 0, ∃ p : ℝ × ℝ, 0 < p.1 ∧ p.2 < ε ∧ ∀ x ∈ S, x.1 < p.1 → x.2 ≤ p.2) {y : ℝ}
    (hy : ((0 : ℝ), y) ∈ closure S) : y ≤ 0 := by
  by_contra h
  obtain ⟨p, h1, h2, h3⟩ := H y (not_le.1 h)
  obtain ⟨x, hx, hxS⟩ := mem_closure_iff_nhds.1 hy _ (prod_mem_nhds (Iio_mem_nhds h1) (Ioi_mem_nhds h2))
  exact absurd (h3 x hxS hx.1) (not_le.2 hx.2)

theorem no_axis' {S : Set (ℝ × ℝ)} (H : ∀ ε > 0, ∃ p : ℝ × ℝ, 0 < p.2 ∧ p.1 < ε ∧ ∀ x ∈ S, x.2 < p.2 → x.1 ≤ p.1) {y : ℝ}
    (hy : (y, (0 : ℝ)) ∈ closure S) : y ≤ 0 := by
  by_contra h
  obtain ⟨p, h1, h2, h3⟩ := H y (not_le.1 h)
  obtain ⟨x, hx, hxS⟩ := mem_closure_iff_nhds.1 hy _ (prod_mem_nhds (Ioi_mem_nhds h2) (Iio_mem_nhds h1))
  exact absurd (h3 x hxS hx.2) (not_le.2 hx.1)

end MoT.Weld.Seam
