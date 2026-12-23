import IGBlueprint.Lib.N51_3FinStp
import IGBlueprint.Lib.N17_3FinPath

/-!
# Node 51.3: the insertion is unique

`part_order`: two points which a curve visits once are visited in the same order by a part of the curve. `pos_le`: the order of two positions depends only
on the order of the events. `same_curve`: two insertions of the same blocks in the same order are equal. `uniqueStep`: the step.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
open scoped Classical

namespace IGBlueprint.Lib.N51_3Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N17_3Fin (Clocked clocked_fun)

local notation "I" => unitInterval

/-- The order of two visits in a part of the curve. -/
theorem part_order {c : Curve} {a b s s' : ℝ} {x y : Sph} (ha : a ∈ I) (hb : b ∈ I) (hs : s ∈ Icc a b) (hs' : s' ∈ Icc a b)
    (hx : c.run s = x) (hy : c.run s' = y) (hx1 : ∀ r ∈ I, c.run r = x → r = s) (hy1 : ∀ r ∈ I, c.run r = y → r = s') (hne : x ≠ y) :
    s < s' ↔ (c.part a b).firstTime {x} < (c.part a b).firstTime {y} := by
  have hss : s ≠ s' := fun e => hne (by rw [← hx, ← hy, e])
  have hab : a < b := by
    refine lt_of_le_of_ne (hs.1.trans hs.2) fun e => hss ?_
    subst e
    exact (le_antisymm hs.2 hs.1).trans (le_antisymm hs'.2 hs'.1).symm
  have hd : 0 < b - a := sub_pos.2 hab
  obtain ⟨φ, hφ⟩ := clocked_fun (q := fun r => c.run (a + (b - a) * r)) ((N17_2Window.continuous_run c).comp (by fun_prop)).continuousOn
  have hin : ∀ r ∈ I, a + (b - a) * r ∈ I := fun r hr => ⟨by nlinarith [hr.1, ha.1], by nlinarith [hr.2, hb.2]⟩
  have key : ∀ {r : ℝ} {p : Sph}, r ∈ Icc a b → c.run r = p → (∀ r' ∈ I, c.run r' = p → r' = r) →
      (r - a) / (b - a) ∈ I ∧ (c.part a b).firstTime {p} = φ ((r - a) / (b - a)) := fun {r p} hr hp h1 => by
    have h2 : (r - a) / (b - a) ∈ I := ⟨div_nonneg (by linarith [hr.1]) hd.le, (div_le_one hd).2 (by linarith [hr.2])⟩
    have h3 : a + (b - a) * ((r - a) / (b - a)) = r := by rw [mul_div_cancel₀ _ hd.ne']; ring
    refine ⟨h2, hφ.first h2 (by show c.run _ = _; rw [h3, hp]) fun u hu e => le_of_eq ?_⟩
    rw [div_eq_iff hd.ne', ← h1 _ (hin u hu) e]; ring
  obtain ⟨m1, e1⟩ := key hs hx hx1
  obtain ⟨m2, e2⟩ := key hs' hy hy1
  have lt : ∀ {r r' : ℝ} {p p' : Sph}, r ∈ Icc a b → r' ∈ Icc a b → c.run r = p → c.run r' = p' → p ≠ p' → (r - a) / (b - a) ∈ I →
      (r' - a) / (b - a) ∈ I → r < r' → φ ((r - a) / (b - a)) < φ ((r' - a) / (b - a)) := fun {r r' p p'} _ _ h3 h4 h5 h6 h7 h8 => by
    refine hφ.lt_of h6 h7 ((div_lt_div_iff_of_pos_right hd).2 (by linarith)) ?_
    show c.run _ ≠ c.run _
    rw [mul_div_cancel₀ _ hd.ne', mul_div_cancel₀ _ hd.ne', add_sub_cancel, add_sub_cancel, h3, h4]; exact h5
  rw [e1, e2]
  refine ⟨lt hs hs' hx hy hne m1 m2, fun h => ?_⟩
  by_contra hn
  exact lt_asymm h (lt hs' hs hy hx hne.symm m2 m1 (lt_of_le_of_ne (not_lt.1 hn) hss.symm))

/-- **The order of two positions** depends only on the order of the events. -/
theorem pos_le {v v' : Curve → ℝ} {S S' : Set Curve} (h0 : ∀ A ∈ S ∪ S', 0 ≤ v A ∧ v A ≤ 1) (h0' : ∀ A ∈ S ∪ S', 0 ≤ v' A ∧ v' A ≤ 1)
    (hord : ∀ A ∈ S, ∀ B ∈ S', v A < v B → v' A < v' B) (ht : 0 ≤ sSup (v '' S)) (h : sSup (v '' S) < sSup (v '' S')) :
    sSup (v' '' S) ≤ sSup (v' '' S') := by
  have hne : (v '' S').Nonempty := by
    by_contra hn
    rw [not_nonempty_iff_eq_empty.1 hn, Real.sSup_empty] at h
    exact absurd h (not_lt.2 ht)
  obtain ⟨_, ⟨B, hB, rfl⟩, h1⟩ := exists_lt_of_lt_csSup hne h
  have b1 : BddAbove (v '' S) := ⟨1, by rintro _ ⟨A, hA, rfl⟩; exact (h0 A (Or.inl hA)).2⟩
  have b2 : BddAbove (v' '' S') := ⟨1, by rintro _ ⟨A, hA, rfl⟩; exact (h0' A (Or.inr hA)).2⟩
  have h2 : v' B ≤ sSup (v' '' S') := le_csSup b2 ⟨B, hB, rfl⟩
  rcases S.eq_empty_or_nonempty with rfl | h3
  · rw [image_empty, Real.sSup_empty]; exact (h0' B (Or.inr hB)).1.trans h2
  · refine csSup_le (h3.image _) ?_
    rintro _ ⟨A, hA, rfl⟩
    exact (hord A hA B hB ((le_csSup b1 ⟨A, hA, rfl⟩).trans_lt h1)).le.trans h2

/-- What is used of an insertion for the order of the visits. -/
structure Ins (K : ℝ) (w : Word) (g : HField) (z : SeedList) (X : Curve) (t : ℕ → ℝ) (T : ℝ → ℝ) : Prop where
  mono : MonotoneOn T I
  mem : ∀ i, pt (z i) ∈ Fusion.cell (fusedAt K w g (z i))
  cells : ∀ i j, t i = t j ↔ Fusion.cell (fusedAt K w g (z i)) = Fusion.cell (fusedAt K w g (z j))
  single : ∀ i, X.singleBlock (Fusion.cell (fusedAt K w g (z i)))
  block : ∀ i, X.inBlock (Fusion.cell (fusedAt K w g (z i))) = Fusion.block (fusedAt K w g (z i))
  at_ : ∀ i, ∀ s ∈ I, T s = t i ↔ s ∈ Icc (X.firstIn (Fusion.cell (fusedAt K w g (z i)))) (X.lastIn (Fusion.cell (fusedAt K w g (z i))))

variable {K : ℝ} {w : Word} {g : HField} {z : SeedList} {X X' : Curve} {t t' : ℕ → ℝ} {T T' : ℝ → ℝ}

theorem ins_of {e : BoundaryList} (h : tourInsertions K w g e z X) : ∃ Z v T, (boundaryTree K w e g).tours e Z v ∧
    closure (range (position (boundaryTree K w e g) v ∘ fusedAt K w g ∘ z)) = I ∧ (∀ i, decodes (boundaryTree K w e g) (fusedAt K w g (z i))) ∧
      Ins K w g z X (position (boundaryTree K w e g) v ∘ fusedAt K w g ∘ z) T := by
  obtain ⟨Z, v, T, h1, h2, h3, h4, h5, -, -⟩ := h
  exact ⟨Z, v, T, h1, h3, fun i => (h5 i).1, h2.2.1, fun i => (h5 i).1.1.1.2.2.1, h4, fun i => (h5 i).2.1.2.1, fun i => (h5 i).2.1.2.2.1,
    fun i => (h5 i).2.2.2⟩

theorem Ins.time (h : Ins K w g z X t T) (hX : X.denseVisits z) (i : ℕ) : T (X.firstTime {pt (z i)}) = t i ∧
    X.firstTime {pt (z i)} ∈ X.inRegion (Fusion.cell (fusedAt K w g (z i))) := by
  have h1 := N44_1Fin.Cod.visit_mem X (z i)
  have h2 : X.firstTime {pt (z i)} ∈ X.inRegion (Fusion.cell (fusedAt K w g (z i))) := ⟨h1, by rw [N44_1Fin.Cod.visit_run hX i]; exact h.mem i⟩
  exact ⟨(h.at_ i _ h1).2 ((h.single i).2.1 ▸ subset_closure h2), h2⟩

/-- The order of the visits in an insertion. -/
theorem Ins.order (h : Ins K w g z X t T) (hX : X.denseVisits z) (hz : inHalf z) (i j : ℕ) :
    X.firstTime {pt (z i)} < X.firstTime {pt (z j)} ↔ t i < t j ∨ t i = t j ∧
      (Fusion.block (fusedAt K w g (z i))).firstTime {pt (z i)} < (Fusion.block (fusedAt K w g (z i))).firstTime {pt (z j)} := by
  obtain ⟨h1, m1⟩ := h.time hX i
  obtain ⟨h2, m2⟩ := h.time hX j
  have hb : t i = t j → (X.firstTime {pt (z i)} < X.firstTime {pt (z j)} ↔
      (Fusion.block (fusedAt K w g (z i))).firstTime {pt (z i)} < (Fusion.block (fusedAt K w g (z i))).firstTime {pt (z j)}) := fun e => by
    by_cases hij : i = j
    · subst hij; exact iff_of_false (lt_irrefl _) (lt_irrefl _)
    have hc := (h.cells i j).1 e
    rw [← hc] at m2
    rw [← h.block i]
    have hcl := (h.single i).2.1
    have hne := (h.single i).1
    have o1 : ∀ k, ∀ r ∈ I, X.run r = pt (z k) → r = X.firstTime {pt (z k)} := fun k r hr e' =>
      (hX.1 k).unique ⟨hr, e'⟩ ⟨N44_1Fin.Cod.visit_mem X (z k), N44_1Fin.Cod.visit_run hX k⟩
    have hle : X.firstIn (Fusion.cell (fusedAt K w g (z i))) ≤ X.lastIn (Fusion.cell (fusedAt K w g (z i))) := by
      have := hcl ▸ subset_closure m1; exact this.1.trans this.2
    have b1 : 0 ≤ X.firstIn (Fusion.cell (fusedAt K w g (z i))) := le_csInf hne fun _ h' => h'.1.1
    have b2 : X.lastIn (Fusion.cell (fusedAt K w g (z i))) ≤ 1 := csSup_le hne fun _ h' => h'.1.2
    exact part_order ⟨b1, hle.trans b2⟩ ⟨b1.trans hle, b2⟩ (hcl ▸ subset_closure m1) (hcl ▸ subset_closure m2) (N44_1Fin.Cod.visit_run hX i)
      (N44_1Fin.Cod.visit_run hX j) (o1 i) (o1 j) fun e' => hij (hz.2 (OnePoint.coe_injective e'))
  constructor
  · intro hlt
    rcases (h.mono m1.1 m2.1 hlt.le).lt_or_eq with h3 | h3
    · rw [h1, h2] at h3; exact Or.inl h3
    · rw [h1, h2] at h3; exact Or.inr ⟨h3, (hb h3).1 hlt⟩
  · rintro (h3 | ⟨h3, h4⟩)
    · by_contra hn
      have := h.mono m2.1 m1.1 (not_lt.1 hn)
      rw [h1, h2] at this; exact absurd h3 (not_lt.2 this)
    · exact (hb h3).2 h4

/-- **Two insertions with the same order of the cells are equal.** -/
theorem same_curve (h : Ins K w g z X t T) (h' : Ins K w g z X' t' T') (hX : X.denseVisits z) (hX' : X'.denseVisits z) (hz : inHalf z)
    (h1 : ∀ i j, t i < t j → t' i ≤ t' j) (h2 : ∀ i j, t' i < t' j → t i ≤ t j) : X = X' := by
  have e : ∀ i j, t i = t j ↔ t' i = t' j := fun i j => (h.cells i j).trans (h'.cells i j).symm
  refine N44_1Fin.Cod.same_of_order hX hX' (funext fun i => funext fun j => propext ?_)
  show X.firstTime _ < X.firstTime _ ↔ X'.firstTime _ < X'.firstTime _
  rw [h.order hX hz, h'.order hX' hz, e i j]
  refine or_congr ⟨fun h3 => lt_of_le_of_ne (h1 i j h3) fun e' => h3.ne ((e i j).2 e'),
    fun h3 => lt_of_le_of_ne (h2 i j h3) fun e' => h3.ne ((e i j).1 e')⟩ Iff.rfl

/-- **The step `UniqueStep`.** -/
theorem uniqueStep : UniqueStep := by
  intro K w g e z X X' _ hz hT hT' hX hX'
  obtain ⟨Z, v, T, a1, a2, -, a3⟩ := ins_of hT
  obtain ⟨Z', v', T', b1, b2, -, b3⟩ := ins_of hT'
  have key : ∀ {Z Z' : Curve} {v v' : Curve → ℝ}, (boundaryTree K w e g).tours e Z v → (boundaryTree K w e g).tours e Z' v' →
      closure (range (position (boundaryTree K w e g) v ∘ fusedAt K w g ∘ z)) = I →
      ∀ i j, position (boundaryTree K w e g) v (fusedAt K w g (z i)) < position (boundaryTree K w e g) v (fusedAt K w g (z j)) →
        position (boundaryTree K w e g) v' (fusedAt K w g (z i)) ≤ position (boundaryTree K w e g) v' (fusedAt K w g (z j)) := by
    intro Z Z' v v' h1 h2 h3 i j h4
    have hsub : ∀ k, {A ∈ (boundaryTree K w e g).events | A.StrictPrefix (Fusion.past (fusedAt K w g (z k)))} ⊆ (boundaryTree K w e g).events :=
      fun k A hA => hA.1
    refine pos_le (fun A hA => (h1.2.2.1 A (union_subset (hsub i) (hsub j) hA)).1) (fun A hA => (h2.2.2.1 A (union_subset (hsub i) (hsub j) hA)).1)
      (fun A hA B hB hAB => ?_) ?_ h4
    · exact (h2.2.2.2.2.2 A hA.1 B hB.1).1 ((h1.2.2.2.2.2 A hA.1 B hB.1).2 hAB)
    · have : position (boundaryTree K w e g) v (fusedAt K w g (z i)) ∈ I := h3 ▸ subset_closure ⟨i, rfl⟩
      exact this.1
  exact same_curve a3 b3 hX hX' hz (key a1 b1 a2) (key b1 a1 b2)

end IGBlueprint.Lib.N51_3Fin
