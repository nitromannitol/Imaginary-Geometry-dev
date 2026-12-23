import IGBlueprint.BoundaryTour
import IGBlueprint.Lib.N51_3FinFne

/-!
# Node 51.3: the typed order of the tour is the order of the twig

`BTree.earlier_iff`: for two beginnings of branches the relation `earlier` of the blueprint is `Twig.lt`. The two clauses of `earlier` (the
closing branch follows one side of the separation; or it has left before, and the norms of the labels decide) both say that the side of
the separation away from the closing comes first.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology

namespace IGBlueprint.Lib.N51_3Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N1_1 (Lc Lc_part Lc_nonneg)
open IGBlueprint.Lib.StrongMarkov (prefix_trans)

variable {S : Set Sph} {B : Sph → Curve}

/-- The closing as a label. -/
def lp (hp : pole ∈ S) : Lab S := ⟨pole, hp, fun e => OnePoint.infty_ne_coe _ e⟩

theorem sg_lp (hp : pole ∈ S) : sg (lp hp) = 0 := sg_pole

/-- Beginnings of a branch are compared by their lengths. -/
theorem prefix_len {c A D : Curve} (hc : 0 < Lc c) (hA : A.Prefix c) (hD : D.Prefix c) : A.Prefix D ↔ Lc A ≤ Lc D := by
  refine ⟨len_le, fun h => ?_⟩
  rw [eq_bg hc hA, eq_bg hc hD]
  exact bg_mono hc (Lc_nonneg _) h (len_le hD)

theorem strict_len {c A D : Curve} (hc : 0 < Lc c) (hA : A.Prefix c) (hD : D.Prefix c) : A.StrictPrefix D ↔ Lc A < Lc D := by
  constructor
  · rintro ⟨h1, h2⟩
    refine lt_of_le_of_ne (len_le h1) fun e => h2 ?_
    rw [eq_bg hc hA, eq_bg hc hD, e]
  · intro h
    exact ⟨(prefix_len hc hA hD).2 h.le, fun e => by rw [e] at h; exact lt_irrefl _ h⟩

/-- The closing branch is not a beginning of another one. -/
theorem BTree.pole_len (h : BTree S B) (hp : pole ∈ S) (i : Lab S) (hi : i ≠ lp hp) : com B i (lp hp) < Lc (B pole) := by
  refine lt_of_le_of_ne (by rw [h.com_symm]; exact h.com_le _ _) fun e => ?_
  have h1 := (h.twig hp).miss (lp hp) i hi.symm (by rw [(h.twig hp).symm]; exact e)
  have h2 : sg i ≠ 0 := by rw [← sg_lp hp]; exact h.sg_ne hi
  have e0 : (h.twig hp).s (lp hp) = 0 := sg_lp hp
  rw [e0] at h1
  rcases lt_or_gt_of_ne h2 with h3 | h3
  · rcases h1.1 h3 with h4 | h4
    · exact absurd h4 (not_lt.2 h3.le)
    · exact lt_irrefl _ h4
  · rcases h1.2 h3 with h4 | h4
    · exact absurd h4 (not_lt.2 h3.le)
    · exact lt_irrefl _ h4

/-- A branch follows the closing branch on the side of the closing. -/
theorem BTree.goes (h : BTree S B) (hp : pole ∈ S) {i j : Lab S} (hf : (h.twig hp).Fst i j) (hC : com B i j ≤ com B i (lp hp)) :
    com B i j < com B j (lp hp) ∧ ¬ com B i j < com B i (lp hp) := by
  set T := h.twig hp with hT
  set o := lp hp
  have h1 : com B i j < com B j o := by
    have h2 : com B i j ≤ com B j o := T.ultra j i o _ (by rw [T.symm j i]; exact le_rfl) hC
    refine lt_of_le_of_ne h2 fun e => ?_
    by_cases hjo : j = o
    · rw [hjo, BTree.com_self, ← hjo] at e
      exact absurd hf.1.2 (by rw [show T.κ i j = com B i j from rfl, e]; exact lt_irrefl _)
    have g1 := T.fork j o (by rw [show T.κ j o = com B j o from rfl, ← e]; exact hf.1.2) (h.pole_len hp j hjo)
    have e1 : T.X j (T.κ j o) = T.X i (T.κ i j) := by
      rw [show T.κ j o = T.κ i j from e.symm]; exact (T.congr i j _ le_rfl).symm
    rw [e1, show T.s o = 0 from sg_lp hp] at g1
    have g2 := hf.2
    rcases g2 with g2 | g2 <;> rcases g1.2 with g1 | g1 <;> linarith [g1.1, g1.2, g2.1, g2.2.1, g2.2.2]
  refine ⟨h1, fun h2 => ?_⟩
  have h3 := T.iso (i := j) (j := i) (k := o) (by rw [T.symm j i]; exact h2)
  rw [T.symm j i] at h3
  exact absurd h1 (by rw [show com B j o = T.κ j o from rfl, h3]; exact lt_irrefl _)

theorem follows_iff (h : BTree S B) {j o : Lab S} {C A : Curve} (hC : C.Prefix (B j)) (hA : A.Prefix (B j)) (hCA : Lc C < Lc A) :
    BoundaryTree.follows C A (B o) ↔ Lc C < com B j o := by
  constructor
  · rintro ⟨D, h1, h2, h3⟩
    have hDj := prefix_trans h2 hA
    have h4 := (strict_len (h.len' j) hC hDj).1 h1
    refine h4.trans_le (h.le_com (Lc_nonneg D) (len_le hDj) (len_le h3) ?_)
    rw [← eq_bg (h.len' j) hDj, ← eq_bg (h.len' o) h3]
  · intro h1
    set ℓ := min (Lc A) (com B j o) with hℓ
    have h2 : Lc C < ℓ := lt_min hCA h1
    have h0 : 0 ≤ ℓ := (Lc_nonneg C).trans h2.le
    have h3 : ℓ ≤ Lc (B j) := (min_le_left _ _).trans (len_le hA)
    have h4 : ℓ ≤ Lc (B o) := (min_le_right _ _).trans (by rw [h.com_symm]; exact h.com_le _ _)
    have h5 := bg_prefix (h.len' j) h0 h3
    refine ⟨bg (B j) ℓ, (strict_len (h.len' j) hC h5).2 (by rw [bg_len (h.len' j) h0 h3]; exact h2),
      (prefix_len (h.len' j) h5 hA).2 (by rw [bg_len (h.len' j) h0 h3]; exact min_le_left _ _), ?_⟩
    rw [h.com_eq h0 (min_le_right _ _)]; exact bg_prefix (h.len' o) h0 h4

theorem norm_value (h : BTree S B) {v : Lab S} (hv : sg v ≠ 0) : ‖value v‖ = |sg v|⁻¹ := by
  have e : (v : Sph) = realPt (-(sg v)⁻¹) := by
    rw [← DefectA03.exchange_realPt hv]; exact (h.bd_sg v).symm
  rw [show value (v : Sph) = ((-(sg v)⁻¹ : ℝ) : ℂ) from congrArg value e, Complex.norm_real, norm_neg, norm_inv, Real.norm_eq_abs]

/-- **The clause of `earlier` at a separation.** -/
theorem BTree.clause (h : BTree S B) (hp : pole ∈ S) {i j : Lab S} {A A' : Curve} (hA : A.Prefix (B i)) (hA' : A'.Prefix (B j))
    (h1 : com B i j < Lc A) (h2 : com B i j < Lc A') :
    (((bg (B i) (com B i j)).Prefix (B pole) ∧ BoundaryTree.follows (bg (B i) (com B i j)) A' (B pole) ∧
      ¬ BoundaryTree.follows (bg (B i) (com B i j)) A (B pole)) ∨
      ¬ (bg (B i) (com B i j)).Prefix (B pole) ∧ ‖value i‖ < ‖value j‖) ↔ (h.twig hp).Fst i j := by
  set T := h.twig hp with hT
  set o := lp hp with ho
  have hκ := (h.com_pos i j).le
  have k1 := h1.trans_le (len_le hA)
  have k2 := h2.trans_le (len_le hA')
  have hfk : T.Fk i j := ⟨k1, k2⟩
  have hCi := bg_prefix (h.len' i) hκ k1.le
  have eC : bg (B i) (com B i j) = bg (B j) (com B i j) := h.com_eq hκ le_rfl
  have hCj := bg_prefix (h.len' j) hκ k2.le
  have lC : Lc (bg (B i) (com B i j)) = com B i j := bg_len (h.len' i) hκ k1.le
  have hCo : (bg (B i) (com B i j)).Prefix (B pole) ↔ com B i j ≤ com B i o := by
    constructor
    · intro hh
      have h3 := h.le_com (u := i) (v := o) hκ k1.le (by rw [← lC]; exact len_le hh) (by
        have := eq_bg (h.len' o) hh; rwa [lC] at this)
      exact h3
    · intro hh
      rw [h.com_eq (v := o) hκ hh]
      exact bg_prefix (h.len' o) hκ (hh.trans (by rw [h.com_symm]; exact h.com_le _ _))
  have f1 : BoundaryTree.follows (bg (B i) (com B i j)) A' (B pole) ↔ com B i j < com B j o := by
    have := follows_iff h (j := j) (o := o) (C := bg (B i) (com B i j)) (by rw [eC]; exact hCj) hA' (by rw [lC]; exact h2)
    rwa [lC] at this
  have f2 : BoundaryTree.follows (bg (B i) (com B i j)) A (B pole) ↔ com B i j < com B i o := by
    have := follows_iff h (o := o) hCi hA (by rw [lC]; exact h1)
    rwa [lC] at this
  rw [hCo, f1, f2]
  by_cases h3 : com B i j ≤ com B i o
  · have h4 : com B i j ≤ com B j o := T.ultra j i o _ (by rw [T.symm j i]; exact le_rfl) h3
    constructor
    · rintro (⟨-, h5, h6⟩ | ⟨h5, -⟩)
      · rcases T.fst_or hfk with h7 | h7
        · exact h7
        · have := (h.goes hp h7 (by rw [h.com_symm]; exact h4)).1
          rw [h.com_symm] at this; exact absurd this h6
      · exact absurd h3 h5
    · intro h5
      exact Or.inl ⟨h3, h.goes hp h5 h3⟩
  · -- the closing branch has left before
    have hlt : com B i o < com B i j := not_le.1 h3
    have hio : i ≠ o := by
      rintro e
      rw [← e, BTree.com_self] at hlt; exact absurd k1 (not_lt.2 hlt.le)
    have ejo : com B j o = com B i o := by
      have := T.iso (i := o) (j := i) (k := j) (by rw [T.symm o i]; exact hlt)
      rw [T.symm o j, T.symm o i] at this; exact this
    have hjo : j ≠ o := by
      rintro e
      rw [← e, BTree.com_self] at ejo; rw [ejo] at k2; exact lt_irrefl _ k2
    have g1 := (T.fork i o (hlt.trans k1) (h.pole_len hp i hio))
    have g2 := (T.fork j o (by rw [show T.κ j o = com B i o from ejo]; exact hlt.trans k2) (h.pole_len hp j hjo))
    have e1 : T.X j (T.κ j o) = T.X i (T.κ i o) := by
      rw [show T.κ j o = T.κ i o from ejo]; exact (T.congr i j _ hlt.le).symm
    have so : T.s o = 0 := sg_lp hp
    rw [e1, so] at g2
    rw [so] at g1
    have si : sg i ≠ 0 := by rw [← sg_lp hp]; exact h.sg_ne hio
    have sj : sg j ≠ 0 := by rw [← sg_lp hp]; exact h.sg_ne hjo
    have sim : T.s i = sg i := rfl
    have sjm : T.s j = sg j := rfl
    rw [sim] at g1
    rw [sjm] at g2
    have g3 := (T.fork i j k1 k2).2
    rw [sim, sjm] at g3
    have key : ‖value i‖ < ‖value j‖ ↔ |sg j| < |sg i| := by
      rw [norm_value h si, norm_value h sj]
      exact inv_lt_inv₀ (abs_pos.2 si) (abs_pos.2 sj)
    rw [key]
    unfold Twig.Fst
    simp only [sim, sjm]
    set x := T.X i (T.κ i j)
    set y := T.X i (T.κ i o)
    have hfk' := hfk
    constructor
    · rintro (⟨h5, -⟩ | ⟨-, h5⟩)
      · exact absurd h5 h3
      refine ⟨hfk, ?_⟩
      rcases g1.2 with g1 | g1 <;> rcases g2.2 with g2 | g2
      · rw [abs_of_neg (by linarith), abs_of_neg (by linarith)] at h5
        rcases g3 with g3 | g3
        · exact Or.inl ⟨by linarith, g3⟩
        · linarith
      · linarith
      · linarith
      · rw [abs_of_pos (by linarith), abs_of_pos (by linarith)] at h5
        rcases g3 with g3 | g3
        · linarith
        · exact Or.inr ⟨by linarith, g3⟩
    · rintro ⟨-, h5⟩
      refine Or.inr ⟨h3, ?_⟩
      rcases g1.2 with g1 | g1 <;> rcases g2.2 with g2 | g2
      · rw [abs_of_neg (by linarith), abs_of_neg (by linarith)]
        rcases h5 with h5 | h5 <;> linarith [h5.1, h5.2.1, h5.2.2]
      · linarith
      · linarith
      · rw [abs_of_pos (by linarith), abs_of_pos (by linarith)]
        rcases h5 with h5 | h5 <;> linarith [h5.1, h5.2.1, h5.2.2]

/-- Two beginnings separate at the end of the common beginning. -/
theorem BTree.forks_iff (h : BTree S B) {i j : Lab S} {A A' C : Curve} (hA : A.Prefix (B i)) (hA' : A'.Prefix (B j)) :
    BoundaryTree.forks A A' C ↔ com B i j < Lc A ∧ com B i j < Lc A' ∧ C = bg (B i) (com B i j) := by
  have hκ := (h.com_pos i j).le
  have hCi := bg_prefix (h.len' i) hκ (h.com_le i j)
  have lC : Lc (bg (B i) (com B i j)) = com B i j := bg_len (h.len' i) hκ (h.com_le i j)
  have com' : ∀ {D : Curve}, D.Prefix (B i) → D.Prefix (B j) → Lc D ≤ com B i j := fun {D} h1 h2 => by
    refine h.le_com (Lc_nonneg D) (len_le h1) (len_le h2) ?_
    rw [← eq_bg (h.len' i) h1, ← eq_bg (h.len' j) h2]
  have eC : bg (B i) (com B i j) = bg (B j) (com B i j) := h.com_eq hκ le_rfl
  constructor
  · rintro ⟨h1, h2, h3⟩
    have c1 := prefix_trans h1.1 hA
    have c2 := prefix_trans h2.1 hA'
    have l1 := (strict_len (h.len' i) c1 hA).1 h1
    have l2 := (strict_len (h.len' j) c2 hA').1 h2
    have l3 := com' c1 c2
    -- the longest common beginning
    have h4 : ∀ ℓ, 0 ≤ ℓ → ℓ ≤ com B i j → ℓ ≤ Lc A → ℓ ≤ Lc A' → ℓ ≤ Lc C := by
      intro ℓ h0 h5 h6 h7
      have h8 := bg_prefix (h.len' i) h0 (h5.trans (h.com_le _ _))
      have h9 : bg (B i) ℓ = bg (B j) ℓ := h.com_eq h0 h5
      have h9' : ℓ ≤ Lc (B j) := h7.trans (len_le hA')
      have h10 := len_le (h3 (bg (B i) ℓ) ((prefix_len (h.len' i) h8 hA).2 (by rwa [bg_len (h.len' i) h0 (h5.trans (h.com_le _ _))]))
        (by rw [h9]; exact (prefix_len (h.len' j) (bg_prefix (h.len' j) h0 h9') hA').2 (by rwa [bg_len (h.len' j) h0 h9'])))
      rwa [bg_len (h.len' i) h0 (h5.trans (h.com_le _ _))] at h10
    have h5 : com B i j < Lc A := by
      by_contra! h6
      rcases le_total (Lc A) (Lc A') with h7 | h7
      · linarith [h4 (Lc A) (Lc_nonneg _) h6 le_rfl h7]
      · linarith [h4 (Lc A') (Lc_nonneg _) (h7.trans h6) h7 le_rfl]
    have h6 : com B i j < Lc A' := by
      by_contra! h6
      linarith [h4 (Lc A') (Lc_nonneg _) h6 (h6.trans h5.le) le_rfl]
    refine ⟨h5, h6, ?_⟩
    rw [eq_bg (h.len' i) c1, le_antisymm l3 (h4 _ hκ le_rfl h5.le h6.le)]
  · rintro ⟨h1, h2, rfl⟩
    refine ⟨(strict_len (h.len' i) hCi hA).2 (by rwa [lC]), (strict_len (h.len' j) (by rw [eC]; exact bg_prefix (h.len' j) hκ (by rw [h.com_symm]; exact h.com_le _ _)) hA').2 (by rwa [lC]),
      fun D d1 d2 => ?_⟩
    have d3 := prefix_trans d1 hA
    exact (prefix_len (h.len' i) d3 hCi).2 (by rw [lC]; exact com' d3 (prefix_trans d2 hA'))

/-- A beginning of a constant curve ends at its point. -/
theorem prefix_const {A : Curve} {p : Sph} (h : A.Prefix (Curve.const p)) : A.finish = p := by
  obtain ⟨t, ht, rfl⟩ := h
  rw [N1_1J.part_finish]
  obtain ⟨φ, hφ⟩ := N17_3Fin.clocked_fun (q := fun _ => p) continuousOn_const
  obtain ⟨s, hs, rfl⟩ := hφ.surj ht
  exact hφ.run s hs

/-- **The typed order is the order of the twig.** -/
theorem BTree.earlier_iff (h : BTree S B) (hp : pole ∈ S) (h0 : pt 0 ∈ S → B (pt 0) = Curve.const (pt 0)) {e : BoundaryList} (he : range e = S)
    {i j : Lab S} {A A' : Curve} (hA : A.Prefix (B i)) (hA' : A'.Prefix (B j)) (hn : A.finish ≠ pt 0) (hn' : A'.finish ≠ pt 0) :
    BoundaryTree.earlier (fun n => B (e n)) e A A' ↔ (h.twig hp).lt (i, Lc A) (j, Lc A') := by
  set T := h.twig hp with hT
  have heS : ∀ n, e n ∈ S := fun n => he ▸ mem_range_self n
  have same : ∀ {i i' : Lab S} {D : Curve}, D.Prefix (B i) → D.Prefix (B i') → Lc D ≤ T.κ i i' := fun {i i' D} h1 h2 => by
    refine h.le_com (Lc_nonneg D) (len_le h1) (len_le h2) ?_
    rw [← eq_bg (h.len' i) h1, ← eq_bg (h.len' i') h2]
  unfold BoundaryTree.earlier
  constructor
  · rintro (h1 | ⟨C, h1, n, m, b, h2, h3, h4, h5⟩)
    · have h2 := prefix_trans h1.1 hA'
      exact Or.inl ⟨Or.inl (same hA h2), (strict_len (h.len' j) h2 hA').1 h1⟩
    · have n0 : e n ≠ pt 0 := fun e' => by
        simp only [e'] at h2; rw [h0 (e' ▸ heS n)] at h2; exact hn (prefix_const h2)
      have m0 : e m ≠ pt 0 := fun e' => by
        simp only [e'] at h3; rw [h0 (e' ▸ heS m)] at h3; exact hn' (prefix_const h3)
      have h2' : A.Prefix (B (⟨e n, heS n, n0⟩ : Lab S)) := h2
      have h3' : A'.Prefix (B (⟨e m, heS m, m0⟩ : Lab S)) := h3
      rw [T.lt_congr (same hA h2'), T.lt_congr' (same hA' h3')]
      obtain ⟨l1, l2, rfl⟩ := (h.forks_iff h2' h3').1 h1
      refine Or.inr ⟨l1, l2, (h.clause hp h2' h3' l1 l2).1 ?_⟩
      simp only [h4] at h5
      split_ifs at h5 with h6
      · rw [h4] at h6; exact Or.inl ⟨h6, h5⟩
      · rw [h4] at h6; exact Or.inr ⟨h6, h5⟩
  · rintro (⟨h1, h2⟩ | ⟨h1, h2, h3⟩)
    · simp only at h1 h2
      have h3 : Lc A ≤ com B i j := by rcases h1 with h1 | h1 <;> [exact h1; exact h2.le.trans h1]
      refine Or.inl ((strict_len (h.len' j) ?_ hA').2 h2)
      rw [eq_bg (h.len' i) hA, h.com_eq (Lc_nonneg _) h3]
      exact bg_prefix (h.len' j) (Lc_nonneg _) (h3.trans (by rw [h.com_symm]; exact h.com_le _ _))
    · refine Or.inr ⟨bg (B i) (com B i j), (h.forks_iff hA hA').2 ⟨h1, h2, rfl⟩, ?_⟩
      obtain ⟨n, hn⟩ : (i : Sph) ∈ range e := he ▸ i.2.1
      obtain ⟨m, hm⟩ : (j : Sph) ∈ range e := he ▸ j.2.1
      obtain ⟨b, hb⟩ : pole ∈ range e := he ▸ hp
      refine ⟨n, m, b, by simp only [hn]; exact hA, by simp only [hm]; exact hA', hb, ?_⟩
      simp only [hb, hn, hm]
      rcases (h.clause hp hA hA' h1 h2).2 h3 with h4 | h4
      · rw [if_pos (by rw [hb]; exact h4.1)]; exact h4.2
      · rw [if_neg (by rw [hb]; exact h4.1)]; exact h4.2

end IGBlueprint.Lib.N51_3Fin
