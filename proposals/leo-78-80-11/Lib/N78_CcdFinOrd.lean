import IGBlueprint.Lib.N78_CcdFinLns

/-!
# `CutCoding` of node 78.1: `ordered` is an event on coded pairs

`ord_meas`: for a measurable family of cuts of positive modulus and of pairs coded by two paths (`Lk`), `I.ordered B` is an event.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open IGBlueprint.Lib.N79_1Cross (Good line)

namespace IGBlueprint.Lib.N78_CcdFin

abbrev O1 : unitInterval := 0
abbrev I1 : unitInterval := 1

/-- The clauses of `ordered` on one path `β` with start `c`: force points `p`, modulus `m`. -/
def One (β : Pth) (m : ℝ) (c : ℂ) (p : Bool → ℂ) : Prop :=
  (∀ z : {z : unitInterval × unitInterval // z.1 ≠ z.2}, 0 < dist (β z.1.1) (β z.1.2)) ∧ β 0 = c ∧ (β 1).re = m ∧
    (∀ t, max (-(β t).re) ((β t).re - m) ≤ 0) ∧ (∀ t : {t : unitInterval // t ≠ 1}, 0 < |(β t.1).re - m|) ∧
    ∀ j : ℤ, ∀ e : Bool, ∀ t : {t : unitInterval // t ≠ 0 ∧ t ≠ 1}, 0 < dist (β t.1) (deck j (p e))

/-- The first path misses the segment of the base after its start. -/
def Mis (β : Pth) (f : ℝ) : Prop :=
  ∀ t : {t : unitInterval // t ≠ 0}, 0 < |(β t.1).re| + max (f - fullTurn - (β t.1).im) 0 + max ((β t.1).im - f) 0

theorem trace_lk {β : Pth} {B : Curve} (h : Lk β B) : B.trace = range fun t => pt (β t) := by
  ext w
  constructor
  · rintro ⟨t, ht, rfl⟩; exact ⟨⟨t, ht⟩, h _⟩
  · rintro ⟨t, rfl⟩; exact ⟨t, t.2, (h t).symm⟩

theorem one_iff {β : Pth} {B : Curve} (h : Lk β B) {I : AnnularCut} (hm : 0 < I.modulus) (s : Bool) :
    (B.Simple ∧ B.start = I.start s ∧ B.finish ∈ I.oneEdge ∧ B.trace ⊆ closure I.strip ∧ B.firstTime I.oneEdge = 1 ∧
      ∀ j : ℤ, ∀ e : Bool, pt (deck j (value (I.start e))) ∉ B.openTrace) ↔
    One β I.modulus (value (I.start s)) fun e => value (I.start e) := by
  have h0 : B.start = pt (β 0) := (h 0).symm
  have h1 : B.finish = pt (β 1) := (h 1).symm
  have inj := N79_1Cross.pt_injective
  unfold One
  refine and_congr ?_ (and_congr ?_ (and_congr ?_ (and_congr ?_ (and_congr ?_ ?_))))
  · constructor
    · rintro hs ⟨⟨a, b⟩, hab⟩
      refine dist_pos.2 fun he => hab (Subtype.ext (hs a.2 b.2 ?_))
      rw [← h a, ← h b]; exact congrArg pt he
    · intro hs a ha b hb he
      by_contra hne
      have h2 := hs ⟨(⟨a, ha⟩, ⟨b, hb⟩), fun h => hne (congrArg Subtype.val h)⟩
      refine (dist_pos.1 h2) (inj ?_)
      show pt (β ⟨a, ha⟩) = pt (β ⟨b, hb⟩)
      rw [h, h]; exact he
  · rw [h0]
    have : I.start s = pt (value (I.start s)) := rfl
    rw [this]; exact inj.eq_iff
  · rw [h1]
    exact (N79_1Cross.mem_edge _ _).trans ⟨fun h => h.2, fun h => ⟨OnePoint.coe_ne_infty _, h⟩⟩
  · rw [trace_lk h, range_subset_iff]
    refine forall_congr' fun t => ?_
    refine (N79_1Cross.mem_closure_strip I.modulus _).trans ?_
    have : value (pt (β t)) = β t := rfl
    rw [this, max_le_iff]
    constructor
    · rintro ⟨-, h2 | h2⟩
      · exact absurd h2 (OnePoint.coe_ne_infty _)
      · exact ⟨by linarith [h2.1], by linarith [h2.2]⟩
    · rintro ⟨h2, h3⟩
      exact ⟨hm, .inr ⟨by linarith, by linarith⟩⟩
  · refine (N79_1Cross.firstTime_eq_one B I.oneEdge).trans ?_
    constructor
    · rintro hs ⟨t, ht⟩
      refine abs_pos.2 fun he => ht (Subtype.ext (hs t t.2 ?_))
      rw [← h t]; exact ⟨β t, by simpa [sub_eq_zero] using he, rfl⟩
    · intro hs t ht he
      by_contra hne
      have h2 := hs ⟨⟨t, ht⟩, fun h => hne (congrArg Subtype.val h)⟩
      rw [← h ⟨t, ht⟩] at he
      obtain ⟨z, hz, hz'⟩ := he
      have hz2 : z = β ⟨t, ht⟩ := inj hz'
      subst hz2
      exact (abs_pos.1 h2) (sub_eq_zero.2 hz)
  · refine forall_congr' fun j => forall_congr' fun e => ?_
    constructor
    · rintro hs ⟨t, h2, h3⟩
      refine dist_pos.2 fun he => hs ⟨t, ⟨lt_of_le_of_ne t.2.1 fun h => h2 (Subtype.ext h.symm), lt_of_le_of_ne t.2.2 fun h => h3 (Subtype.ext h)⟩, ?_⟩
      rw [← h t]; exact congrArg pt he
    · rintro hs ⟨t, ht, he⟩
      have ht' : t ∈ unitInterval := Ioo_subset_Icc_self ht
      have h2 := hs ⟨⟨t, ht'⟩, fun h => ht.1.ne' (congrArg Subtype.val h), fun h => ht.2.ne (congrArg Subtype.val h)⟩
      rw [← h ⟨t, ht'⟩] at he
      exact dist_pos.1 h2 (inj he)

theorem mis_iff {β : Pth} {B : Curve} (h : Lk β B) (hs : B.Simple) (f : ℝ) :
    Disjoint (B.trace \ {B.start}) (pt '' (fun y : ℝ => y * Complex.I) '' Icc (f - fullTurn) f) ↔ Mis β f := by
  have inj := N79_1Cross.pt_injective
  have key : ∀ z : ℂ, 0 < |z.re| + max (f - fullTurn - z.im) 0 + max (z.im - f) 0 ↔ ¬ ∃ y ∈ Icc (f - fullTurn) f, (y : ℂ) * Complex.I = z := by
    intro z
    constructor
    · rintro h1 ⟨y, hy, rfl⟩
      have h2 := hy.1; have h3 := hy.2
      simp only [Complex.mul_re, Complex.ofReal_re, Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im, mul_one, sub_self, abs_zero, Complex.mul_im,
        add_zero, zero_add] at h1
      rw [max_eq_right (by linarith), max_eq_right (by linarith)] at h1
      simp at h1
    · intro h1
      by_contra h2
      have a1 := abs_nonneg z.re; have a2 := le_max_right (f - fullTurn - z.im) 0; have a3 := le_max_right (z.im - f) 0
      have a4 := le_max_left (f - fullTurn - z.im) 0; have a5 := le_max_left (z.im - f) 0
      have a6 : |z.re| = 0 := by linarith
      refine h1 ⟨z.im, ⟨by linarith, by linarith⟩, Complex.ext ?_ (by simp)⟩
      simpa using (abs_eq_zero.1 a6).symm
  unfold Mis
  simp only [key]
  constructor
  · rintro hd ⟨t, ht⟩ ⟨y, hy, he⟩
    refine disjoint_left.1 hd ⟨⟨t, t.2, rfl⟩, fun h2 => ht (Subtype.ext (hs t.2 ⟨le_rfl, zero_le_one⟩ h2))⟩ ?_
    rw [← h t]; exact ⟨_, ⟨y, hy, rfl⟩, congrArg pt he⟩
  · intro hd
    refine disjoint_left.2 ?_
    rintro _ ⟨⟨t, ht, rfl⟩, h2⟩ ⟨_, ⟨y, hy, rfl⟩, he⟩
    refine hd ⟨⟨t, ht⟩, fun h3 => h2 (congrArg B.run (congrArg Subtype.val h3))⟩ ⟨y, hy, ?_⟩
    rw [← h ⟨t, ht⟩] at he
    exact inj he

theorem lk_good {β : Pth} {B : Curve} (h : Lk β B) {I : AnnularCut} (hm : 0 < I.modulus) {s : Bool}
    (h1 : One β I.modulus (value (I.start s)) fun e => value (I.start e)) : Good I.modulus B := by
  obtain ⟨h2, -⟩ := (one_iff h hm s).2 h1
  obtain ⟨-, h3, h4, h5, -⟩ := h1
  have h0 : B.start = pt (β 0) := (h 0).symm
  have h1 : B.finish = pt (β 1) := (h 1).symm
  refine ⟨h2, ?_, ?_, ?_, ?_, hm.le, fun t ht _ => ?_⟩
  · rw [h0]; exact OnePoint.coe_ne_infty _
  · rw [h1]; exact OnePoint.coe_ne_infty _
  · rw [h0]; show (β 0).re = 0; rw [h3]; cases s <;> simp [AnnularCut.start, value, pt]
  · rw [h1]; exact h4
  · rw [h.val ht]
    have := max_le_iff.1 (h5 ⟨t, ht⟩)
    exact ⟨by linarith, by linarith⟩

/-- The clauses of `ordered` on two coded paths. -/
def Ord (I : AnnularCut) (β β' : Pth) : Prop :=
  (One β I.modulus (value (I.start false)) (fun e => value (I.start e)) ∧ One β' I.modulus (value (I.start true)) fun e => value (I.start e)) ∧
  Mis β I.force ∧ ∀ j : ℤ, (Passage.mk univ (ln β j) 0 0).lower ⟨univ, ln β' j, 0, 0⟩ ∧ (Passage.mk univ (ln β' j) 0 0).lower ⟨univ, ln β (j + 1), 0, 0⟩ ∧
    ¬ (∃ s u : ℚ, s < u ∧ ∀ t ∈ Icc (s : ℝ) u, ln β j t ∈ range (ln β' j)) ∧ ¬ ∃ s u : ℚ, s < u ∧ ∀ t ∈ Icc (s : ℝ) u, ln β' j t ∈ range (ln β (j + 1))

theorem ord_iff {I : AnnularCut} (hm : 0 < I.modulus) {β β' : Pth} {B : DirectedPair} (h : Lk β B.1) (h' : Lk β' B.2) : I.ordered B ↔ Ord I β β' := by
  have a1 := one_iff h hm false
  have a2 := one_iff h' hm true
  have hl : ∀ (C D : Curve) (γ δ : Pth), Lk γ C → Lk δ D → ∀ i k : ℤ, ((line I.modulus C).translate i).lower ((line I.modulus D).translate k) ↔
      (Passage.mk univ (ln γ i) 0 0).lower ⟨univ, ln δ k, 0, 0⟩ := by
    intro C D γ δ hC hD i k
    rw [← hC.pos_eq I.modulus i, ← hD.pos_eq I.modulus k]
    exact Iff.rfl
  constructor
  · rintro ⟨h1, h2, h3⟩
    have b1 := a1.1 (h1 false)
    have b2 := a2.1 (h1 true)
    refine ⟨⟨b1, b2⟩, (mis_iff h (h1 false).1 _).1 h2, fun j => ?_⟩
    obtain ⟨c1, c2, c3, c4⟩ := h3 j
    exact ⟨(hl _ _ _ _ h h' j j).1 c1, (hl _ _ _ _ h' h j (j + 1)).1 c2, fun c => c3 ((shared_iff (lk_good h hm b1) (lk_good h' hm b2) h h' j j).2 c),
      fun c => c4 ((shared_iff (lk_good h' hm b2) (lk_good h hm b1) h' h j (j + 1)).2 c)⟩
  · rintro ⟨⟨b1, b2⟩, h2, h3⟩
    have d1 := a1.2 b1
    refine ⟨fun s => ?_, (mis_iff h d1.1 _).2 h2, fun j => ?_⟩
    · cases s
      · exact d1
      · exact a2.2 b2
    obtain ⟨c1, c2, c3, c4⟩ := h3 j
    exact ⟨(hl _ _ _ _ h h' j j).2 c1, (hl _ _ _ _ h' h j (j + 1)).2 c2, fun c => c3 ((shared_iff (lk_good h hm b1) (lk_good h' hm b2) h h' j j).1 c),
      fun c => c4 ((shared_iff (lk_good h' hm b2) (lk_good h hm b1) h' h j (j + 1)).1 c)⟩

end IGBlueprint.Lib.N78_CcdFin
