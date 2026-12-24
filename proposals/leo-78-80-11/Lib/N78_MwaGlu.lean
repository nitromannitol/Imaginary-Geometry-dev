import IGBlueprint.Lib.N78_Pockets

/-!
# Node 78.1, `GlueStep`: a path glued from countably many pieces

`Glue k T P q`: `k` a closed set of times in `[0, T]` with both ends, `P` a map on it, and for any two consecutive times `a`, `b` of `k` a path
`q a b` from `P a` to `P b`, small near every time of `k`. `glued` is the path through all of them: `continuous`, `injOn`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped Classical

namespace IGBlueprint.Lib.N78_Mwa

/-- Consecutive times. -/
def Nxt (k : Set ℝ) (a b : ℝ) : Prop := a ∈ k ∧ b ∈ k ∧ a < b ∧ ∀ t ∈ Ioo a b, t ∉ k

variable {X : Type*} [TopologicalSpace X] {k : Set ℝ} {T : ℝ} {P : ℝ → X} {q : ℝ → ℝ → ℝ → X}

structure Glue (k : Set ℝ) (T : ℝ) (P : ℝ → X) (q : ℝ → ℝ → ℝ → X) : Prop where
  closed : IsClosed k
  sub : k ⊆ Icc 0 T
  zero : 0 ∈ k
  top : T ∈ k
  cP : ContinuousOn P k
  cq : ∀ a b, Nxt k a b → ContinuousOn (q a b) (Icc 0 1)
  q0 : ∀ a b, Nxt k a b → q a b 0 = P a
  q1 : ∀ a b, Nxt k a b → q a b 1 = P b
  small : ∀ t ∈ k, ∀ U ∈ 𝓝 (P t), ∃ δ > 0, ∀ a b, Nxt k a b → a ∈ Ioo (t - δ) (t + δ) → b ∈ Ioo (t - δ) (t + δ) → q a b '' Icc 0 1 ⊆ U

def lft (k : Set ℝ) (t : ℝ) : ℝ := sSup (k ∩ Iic t)
def rgt (k : Set ℝ) (t : ℝ) : ℝ := sInf (k ∩ Ici t)

/-- The glued path. -/
def glued (k : Set ℝ) (P : ℝ → X) (q : ℝ → ℝ → ℝ → X) (t : ℝ) : X :=
  if t ∈ k then P t else q (lft k t) (rgt k t) ((t - lft k t) / (rgt k t - lft k t))

theorem Nxt.lft {a b t : ℝ} (h : Nxt k a b) (ht : t ∈ Ioo a b) : lft k t = a := by
  refine IsGreatest.csSup_eq ⟨⟨h.1, ht.1.le⟩, fun x hx => ?_⟩
  by_contra hc
  exact h.2.2.2 x ⟨not_le.1 hc, (mem_Iic.1 hx.2).trans_lt ht.2⟩ hx.1

theorem Nxt.rgt {a b t : ℝ} (h : Nxt k a b) (ht : t ∈ Ioo a b) : rgt k t = b := by
  refine IsLeast.csInf_eq ⟨⟨h.2.1, ht.2.le⟩, fun x hx => ?_⟩
  by_contra hc
  exact h.2.2.2 x ⟨ht.1.trans_le (mem_Ici.1 hx.2), not_le.1 hc⟩ hx.1

/-- Two pairs of consecutive times with a common time between are the same. -/
theorem Nxt.eq {a b a' b' t : ℝ} (h : Nxt k a b) (h' : Nxt k a' b') (ht : t ∈ Ioo a b) (ht' : t ∈ Ioo a' b') : a = a' ∧ b = b' :=
  ⟨(h.lft ht).symm.trans (h'.lft ht'), (h.rgt ht).symm.trans (h'.rgt ht')⟩

theorem unit_mem {a b t : ℝ} (hab : a < b) (ht : t ∈ Icc a b) : (t - a) / (b - a) ∈ Icc (0 : ℝ) 1 :=
  ⟨div_nonneg (by linarith [ht.1]) (by linarith), (div_le_one (by linarith)).2 (by linarith [ht.2])⟩

omit [TopologicalSpace X] in
theorem Nxt.val {a b t : ℝ} (h : Nxt k a b) (ht : t ∈ Ioo a b) : glued k P q t = q a b ((t - a) / (b - a)) := by
  rw [glued, ite_eq_right (h.2.2.2 t ht), h.lft ht, h.rgt ht]

omit [TopologicalSpace X] in
theorem on {t : ℝ} (ht : t ∈ k) : glued k P q t = P t := ite_eq_left ht

namespace Glue

variable (G : Glue k T P q)
include G

theorem val' {a b t : ℝ} (h : Nxt k a b) (ht : t ∈ Icc a b) : glued k P q t = q a b ((t - a) / (b - a)) := by
  have hab : 0 < b - a := by linarith [h.2.2.1]
  rcases ht.1.eq_or_lt with rfl | h1
  · rw [on h.1, sub_self, zero_div, G.q0 _ _ h]
  rcases ht.2.eq_or_lt with rfl | h2
  · rw [on h.2.1, div_self hab.ne', G.q1 _ _ h]
  · exact h.val ⟨h1, h2⟩

theorem exists_nxt {t : ℝ} (ht : t ∈ Icc 0 T) (hk : t ∉ k) : ∃ a b, Nxt k a b ∧ t ∈ Ioo a b := by
  have c1 : IsCompact (k ∩ Iic t) := (isCompact_Icc.of_isClosed_subset G.closed G.sub).inter_right isClosed_Iic
  have c2 : IsCompact (k ∩ Ici t) := (isCompact_Icc.of_isClosed_subset G.closed G.sub).inter_right isClosed_Ici
  obtain ⟨a, ha, ha'⟩ := c1.exists_isGreatest ⟨0, G.zero, ht.1⟩
  obtain ⟨b, hb, hb'⟩ := c2.exists_isLeast ⟨T, G.top, ht.2⟩
  have h1 : a < t := lt_of_le_of_ne ha.2 fun h => hk (h ▸ ha.1)
  have h2 : t < b := lt_of_le_of_ne hb.2 fun h => hk (h ▸ hb.1)
  refine ⟨a, b, ⟨ha.1, hb.1, h1.trans h2, fun x hx hxk => ?_⟩, h1, h2⟩
  rcases le_total x t with h | h
  · exact absurd (ha' ⟨hxk, h⟩) (not_le.2 hx.1)
  · exact absurd (hb' ⟨hxk, h⟩) (not_le.2 hx.2)

theorem cont_piece {a b : ℝ} (h : Nxt k a b) : ContinuousOn (glued k P q) (Icc a b) := by
  refine ((G.cq a b h).comp (f := fun t => (t - a) / (b - a)) (by fun_prop) fun t ht => unit_mem h.2.2.1 ht).congr fun t ht => G.val' h ht

/-- Between two times of `k` close to `t` the path is close to `P t`. -/
theorem near {t : ℝ} (ht : t ∈ k) {U : Set X} (hU : U ∈ 𝓝 (P t)) : ∃ δ > 0, ∀ x y, x ∈ k → y ∈ k → x ∈ Ioo (t - δ) (t + δ) →
    y ∈ Ioo (t - δ) (t + δ) → ∀ z ∈ Icc x y, glued k P q z ∈ U := by
  obtain ⟨δ₁, h1, H1⟩ := G.small t ht U hU
  obtain ⟨V, hV, hVU⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.1 (G.cP t ht hU)
  obtain ⟨δ₂, h2, H2⟩ := Metric.mem_nhds_iff.1 hV
  refine ⟨min δ₁ δ₂, lt_min h1 h2, fun x y hx hy hx' hy' z hz => ?_⟩
  have m1 := min_le_left δ₁ δ₂
  have m2 := min_le_right δ₁ δ₂
  by_cases hzk : z ∈ k
  · rw [on hzk]
    refine hVU ⟨H2 ?_, hzk⟩
    rw [Real.ball_eq_Ioo]; exact ⟨by linarith [hz.1, hx'.1], by linarith [hz.2, hy'.2]⟩
  · obtain ⟨a, b, hn, hab⟩ := G.exists_nxt ⟨(G.sub hx).1.trans hz.1, hz.2.trans (G.sub hy).2⟩ hzk
    have ha : x ≤ a := by
      by_contra hc
      exact hn.2.2.2 x ⟨not_le.1 hc, hz.1.trans_lt hab.2⟩ hx
    have hb : b ≤ y := by
      by_contra hc
      exact hn.2.2.2 y ⟨hab.1.trans_le hz.2, not_le.1 hc⟩ hy
    rw [hn.val hab]
    refine H1 a b hn ⟨by linarith [hx'.1], by linarith [hy'.2, hn.2.2.1]⟩ ⟨by linarith [hx'.1, hn.2.2.1], by linarith [hy'.2]⟩
      ⟨_, unit_mem hn.2.2.1 ⟨hab.1.le, hab.2.le⟩, rfl⟩

theorem continuous : ContinuousOn (glued k P q) (Icc 0 T) := by
  intro t ht
  by_cases htk : t ∈ k
  swap
  · obtain ⟨a, b, hn, hab⟩ := G.exists_nxt ht htk
    exact ((G.cont_piece hn).continuousAt (Icc_mem_nhds hab.1 hab.2)).continuousWithinAt
  -- the two sides
  have right : ContinuousWithinAt (glued k P q) (Icc t T) t := by
    rcases ht.2.eq_or_lt with rfl | htT
    · rw [Icc_self]; exact continuousWithinAt_singleton
    by_cases h : ∃ b, Nxt k t b
    · obtain ⟨b, hb⟩ := h
      refine ((G.cont_piece hb) t ⟨le_rfl, hb.2.2.1.le⟩).mono_of_mem_nhdsWithin ?_
      exact mem_nhdsWithin.2 ⟨Iio b, isOpen_Iio, hb.2.2.1, fun x hx => ⟨hx.2.1, hx.1.le⟩⟩
    · intro U hU
      rw [on htk] at hU
      obtain ⟨δ, δ0, hδ⟩ := G.near htk hU
      obtain ⟨y, hyk, hy1, hy2⟩ : ∃ y ∈ k, t < y ∧ y < t + δ := by
        by_contra hc
        push Not at hc
        have c2 : IsCompact (k ∩ Ici (t + δ)) := (isCompact_Icc.of_isClosed_subset G.closed G.sub).inter_right isClosed_Ici
        obtain ⟨b, hb, hb'⟩ := c2.exists_isLeast ⟨T, G.top, hc T G.top htT⟩
        have hb2 : t + δ ≤ b := hb.2
        refine h ⟨b, htk, hb.1, by linarith, fun x hx hxk => ?_⟩
        exact absurd (hb' ⟨hxk, hc x hxk hx.1⟩) (not_le.2 hx.2)
      refine mem_map.2 (mem_nhdsWithin.2 ⟨Iio y, isOpen_Iio, hy1, fun x hx => ?_⟩)
      exact hδ t y htk hyk ⟨by linarith, by linarith⟩ ⟨by linarith, hy2⟩ x ⟨hx.2.1, hx.1.le⟩
  have left : ContinuousWithinAt (glued k P q) (Icc 0 t) t := by
    rcases ht.1.eq_or_lt with rfl | ht0
    · rw [Icc_self]; exact continuousWithinAt_singleton
    by_cases h : ∃ b, Nxt k b t
    · obtain ⟨b, hb⟩ := h
      refine ((G.cont_piece hb) t ⟨hb.2.2.1.le, le_rfl⟩).mono_of_mem_nhdsWithin ?_
      exact mem_nhdsWithin.2 ⟨Ioi b, isOpen_Ioi, hb.2.2.1, fun x hx => ⟨hx.1.le, hx.2.2⟩⟩
    · intro U hU
      rw [on htk] at hU
      obtain ⟨δ, δ0, hδ⟩ := G.near htk hU
      obtain ⟨y, hyk, hy1, hy2⟩ : ∃ y ∈ k, y < t ∧ t - δ < y := by
        by_contra hc
        push Not at hc
        have c2 : IsCompact (k ∩ Iic (t - δ)) := (isCompact_Icc.of_isClosed_subset G.closed G.sub).inter_right isClosed_Iic
        obtain ⟨b, hb, hb'⟩ := c2.exists_isGreatest ⟨0, G.zero, hc 0 G.zero ht0⟩
        have hb2 : b ≤ t - δ := hb.2
        refine h ⟨b, hb.1, htk, by linarith, fun x hx hxk => ?_⟩
        exact absurd (hb' ⟨hxk, hc x hxk hx.2⟩) (not_le.2 hx.1)
      refine mem_map.2 (mem_nhdsWithin.2 ⟨Ioi y, isOpen_Ioi, hy1, fun x hx => ?_⟩)
      exact hδ y t hyk htk ⟨hy2, by linarith⟩ ⟨by linarith, by linarith⟩ x ⟨hx.1.le, hx.2.2⟩
  rw [← Icc_union_Icc_eq_Icc ht.1 ht.2]
  exact left.union right

/-- **The glued path is injective.** -/
theorem injOn (iP : InjOn P k) (iq : ∀ a b, Nxt k a b → InjOn (q a b) (Icc 0 1))
    (sep : ∀ a b, Nxt k a b → ∀ x ∈ Icc (0 : ℝ) 1, ∀ t ∈ k, q a b x = P t → x = 0 ∨ x = 1)
    (dis : ∀ a b a' b', Nxt k a b → Nxt k a' b' → ∀ x ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (0 : ℝ) 1, q a b x = q a' b' y → a = a' ∨ q a b x ∈ P '' k) :
    InjOn (glued k P q) (Icc 0 T) := by
  have key : ∀ a b, Nxt k a b → ∀ t ∈ Ioo a b, glued k P q t ∉ P '' k := by
    rintro a b hn t ht ⟨y, hy, he⟩
    rw [hn.val ht] at he
    have hab : 0 < b - a := by linarith [hn.2.2.1]
    rcases sep a b hn _ (unit_mem hn.2.2.1 ⟨ht.1.le, ht.2.le⟩) y hy he.symm with h | h
    · rw [div_eq_zero_iff] at h; rcases h with h | h <;> linarith [ht.1]
    · rw [div_eq_one_iff_eq hab.ne'] at h; linarith [ht.2]
  intro x hx y hy he
  by_cases hxk : x ∈ k <;> by_cases hyk : y ∈ k
  · rw [on hxk, on hyk] at he; exact iP hxk hyk he
  · obtain ⟨a, b, hn, hab⟩ := G.exists_nxt hy hyk
    exact absurd ⟨x, hxk, by rw [← on hxk (P := P) (q := q), he]⟩ (key a b hn y hab)
  · obtain ⟨a, b, hn, hab⟩ := G.exists_nxt hx hxk
    exact absurd ⟨y, hyk, by rw [← on hyk (P := P) (q := q), he]⟩ (key a b hn x hab)
  · obtain ⟨a, b, hn, hab⟩ := G.exists_nxt hx hxk
    obtain ⟨a', b', hn', hab'⟩ := G.exists_nxt hy hyk
    have hk := key a b hn x hab
    rw [hn.val hab] at he hk
    rw [hn'.val hab'] at he
    have m1 := unit_mem hn.2.2.1 ⟨hab.1.le, hab.2.le⟩
    have m2 := unit_mem hn'.2.2.1 ⟨hab'.1.le, hab'.2.le⟩
    obtain rfl := (dis a b a' b' hn hn' _ m1 _ m2 he).resolve_right hk
    have hb : b = b' := by
      rcases lt_trichotomy b b' with h | h | h
      · exact absurd hn.2.1 (hn'.2.2.2 b ⟨hn.2.2.1, h⟩)
      · exact h
      · exact absurd hn'.2.1 (hn.2.2.2 b' ⟨hn'.2.2.1, h⟩)
    subst hb
    have h1 := iq a b hn m1 m2 he
    have hab0 : b - a ≠ 0 := by linarith [hn.2.2.1]
    have := div_left_injective₀ hab0 h1
    linarith

end Glue

end IGBlueprint.Lib.N78_Mwa
