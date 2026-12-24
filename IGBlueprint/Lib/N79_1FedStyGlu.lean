import IGBlueprint.Lib.N79_1PosInsLoc
import IGBlueprint.Lib.N79_1PosOpnPts

/-!
# `follows_edge` of node 79.1, the parts `Stays`: the curves

`stay_of`: a simple curve `A` runs along a simple curve `E` up to a time at which `E` has not ended. When near this time the two curves run along arcs of two
curves whose simple pieces do not branch, `A` runs along `E` a little longer.
-/

set_option autoImplicit false

open Set Filter Topology

namespace IGBlueprint.Lib.N79_1Fed

open IGBlueprint IGBlueprint.Lib.N79_1Nest
open IGBlueprint.Lib.N79_1Pos (ApartRays subarc_eq part_time part_subarc Further further_of_rays)

/-- The times of a part of a simple curve. -/
theorem part_clock {A : Curve} (hA : A.Simple) {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1) :
    ∃ k : ℝ → ℝ, k a = 0 ∧ k b = 1 ∧ StrictMonoOn k (Icc a b) ∧ SurjOn k (Icc a b) (Icc 0 1) ∧
      ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, x < y → (A.part a b).part (k x) (k y) = A.part x y := by
  obtain ⟨k, k0, k1, kc, km, -, ki⟩ := part_time hA ha hab hb
  have ma : a ∈ Icc a b := ⟨le_rfl, hab.le⟩
  have mb : b ∈ Icc a b := ⟨hab.le, le_rfl⟩
  refine ⟨k, k0, k1, km, ?_, fun x hx y hy hxy => ?_⟩
  · have := kc.image_Icc_of_monotoneOn hab.le km.monotoneOn
    rw [k0, k1] at this
    exact this.ge
  have hs := N4_5B.simple_part hA ha hab hb
  have h1 : 0 ≤ k x := k0 ▸ km.monotoneOn ma hx hx.1
  have h2 : k y ≤ 1 := k1 ▸ km.monotoneOn hy mb hy.2
  have h3 := km hx hy hxy
  have hx0 := ha.trans hx.1
  have hy1 := hy.2.trans hb
  have s1 := N4_5B.simple_part hs h1 h3 h2
  have s2 := N4_5B.simple_part hA hx0 hxy hy1
  have e1 : ((A.part a b).part (k x) (k y)).run '' Icc 0 1 = (A.part x y).run '' Icc 0 1 := by
    have t1 := N15_1.trace_part (A.part a b) h1 h3.le h2
    have t2 := N15_1.trace_part A hx0 hxy.le hy1
    exact (t1.trans (ki x hx y hy hxy.le)).trans t2.symm
  have e0 : ((A.part a b).part (k x) (k y)).run 0 = (A.part x y).run 0 := by
    have t1 := N1_1J.part_start (A.part a b) (k x) (k y)
    have t2 := N1_1J.part_start A x y
    refine t1.trans (Eq.trans ?_ t2.symm)
    have := ki x hx x hx le_rfl
    rw [Icc_self, Icc_self, image_singleton, image_singleton] at this
    exact singleton_injective this
  have := part_eq_part s1 s2 (s := 1) (t := 1) ⟨one_pos, le_rfl⟩ ⟨one_pos, le_rfl⟩ e1 e0
  rwa [part_one, part_one] at this

theorem part_sub (A : Curve) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) : (A.part a b).subarc A :=
  ⟨a, ⟨ha, hab.trans hb⟩, b, ⟨hab, hb⟩, rfl⟩

/-- **The curve goes on along `E`.** -/
theorem stay_of {A E R S : Curve} (hA : A.Simple) (hE : E.Simple) {a t : ℝ} (ha : 0 ≤ a) (hat : a < t) (ht : t < 1)
    (h : (A.part a t).subarc E) {τ : ℝ} (hτ : τ ∈ Ioo (0:ℝ) 1) (he : E.run τ = A.run t) {a₁ b₁ a₂ b₂ : ℝ} (ha₁ : a₁ < t) (hb₁ : t < b₁)
    (ha₂ : a₂ < τ) (hb₂ : τ < b₂) (hR : (A.part a₁ b₁).subarc R) (hS : (E.part a₂ b₂).subarc S) (hn : ApartRays R S) :
    ∃ b, t < b ∧ b < 1 ∧ (A.part a b).subarc E := by
  obtain ⟨p, q, hp, hpq, hq, e⟩ := subarc_eq hA ha hat ht.le h
  obtain rfl : q = τ := by
    refine hE ⟨hp.trans hpq.le, hq⟩ ⟨hτ.1.le, hτ.2.le⟩ ?_
    have h2 := congrArg Curve.finish e
    rw [N31_6.finish_part, N31_6.finish_part] at h2
    rw [h2, he]
  have ha1 := hat.trans ht
  have hp1 := hpq.trans hτ.2
  obtain ⟨k, k0, k1, km, ks, ke⟩ := part_clock hA ha ha1 le_rfl
  obtain ⟨l, l0, l1, lm, ls, le⟩ := part_clock hE hp hp1 le_rfl
  have ma : a ∈ Icc a 1 := ⟨le_rfl, ha1.le⟩
  have mt : t ∈ Icc a 1 := ⟨hat.le, ht.le⟩
  have m1 : (1:ℝ) ∈ Icc a 1 := ⟨ha1.le, le_rfl⟩
  have na : p ∈ Icc p 1 := ⟨le_rfl, hp1.le⟩
  have nt : q ∈ Icc p 1 := ⟨hpq.le, hτ.2.le⟩
  have n1 : (1:ℝ) ∈ Icc p 1 := ⟨hp1.le, le_rfl⟩
  -- the arcs near the common point
  set a₃ := max a a₁ with ha₃
  set b₃ := min 1 b₁ with hb₃
  set a₄ := max p a₂ with ha₄
  set b₄ := min 1 b₂ with hb₄
  have i1 : a₃ < t := max_lt hat ha₁
  have i2 : t < b₃ := lt_min ht hb₁
  have i3 : a₄ < q := max_lt hpq ha₂
  have i4 : q < b₄ := lt_min hτ.2 hb₂
  have m3 : a₃ ∈ Icc a 1 := ⟨le_max_left _ _, i1.le.trans ht.le⟩
  have m4 : b₃ ∈ Icc a 1 := ⟨hat.le.trans i2.le, min_le_left _ _⟩
  have n3 : a₄ ∈ Icc p 1 := ⟨le_max_left _ _, i3.le.trans hτ.2.le⟩
  have n4 : b₄ ∈ Icc p 1 := ⟨hpq.le.trans i4.le, min_le_left _ _⟩
  have r1 : ((A.part a 1).part (k a₃) (k b₃)).subarc R := by
    rw [ke _ m3 _ m4 (i1.trans i2)]
    exact N63_1Fin.subarc_trans (part_subarc A (le_max_right _ _) (i1.trans i2).le (min_le_right _ _) (ha₁.trans hb₁)) hR
  have r2 : ((E.part p 1).part (l a₄) (l b₄)).subarc S := by
    rw [le _ n3 _ n4 (i3.trans i4)]
    exact N63_1Fin.subarc_trans (part_subarc E (le_max_right _ _) (i3.trans i4).le (min_le_right _ _) (ha₂.trans hb₂)) hS
  have r0 : (A.part a 1).part 0 (k t) = (E.part p 1).part 0 (l q) := by
    have s1 := ke _ ma _ mt hat
    have s2 := le _ na _ nt hpq
    rw [k0] at s1
    rw [l0] at s2
    rw [s1, s2, e]
  obtain ⟨t', ht', u', hu', e'⟩ := further_of_rays (N4_5B.simple_part hA ha ha1 le_rfl) (N4_5B.simple_part hE hp hp1 le_rfl)
    ⟨k0 ▸ km ma mt hat, k1 ▸ km mt m1 ht⟩ ⟨l0 ▸ lm na nt hpq, l1 ▸ lm nt n1 hτ.2⟩ r0
    (k0 ▸ km.monotoneOn ma m3 m3.1) (km m3 mt i1) (km mt m4 i2) (k1 ▸ km.monotoneOn m4 m1 m4.2)
    (l0 ▸ lm.monotoneOn na n3 n3.1) (lm n3 nt i3) (lm nt n4 i4) (l1 ▸ lm.monotoneOn n4 n1 n4.2) r1 r2 hn
  have hk0 : 0 < k t := k0 ▸ km ma mt hat
  have hl0 : 0 < l q := l0 ▸ lm na nt hpq
  obtain ⟨t₁, m5, rfl⟩ := ks ⟨hk0.le.trans ht'.1.le, ht'.2⟩
  have h5 : t < t₁ := (km.lt_iff_lt mt m5).1 ht'.1
  have s1 := ke _ ma _ m5 (hat.trans h5)
  rw [k0] at s1
  rw [s1] at e'
  have h6 : (A.part a t₁).subarc E := by
    rw [e']
    exact N63_1Fin.subarc_trans (part_sub _ le_rfl (hl0.le.trans hu'.1.le) hu'.2) (part_sub E hp hp1.le le_rfl)
  refine ⟨(t + t₁) / 2, by linarith, by linarith [m5.2], ?_⟩
  exact N63_1Fin.subarc_trans (part_subarc A le_rfl (by linarith) (by linarith) (hat.trans h5)) h6

end IGBlueprint.Lib.N79_1Fed
