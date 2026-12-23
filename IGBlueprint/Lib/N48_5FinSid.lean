import IGBlueprint.Lib.N51_3FinPsn

/-!
# Node 48.5: the order of two positions in the tour, from the side of the closing

`ps_lt_of_side`: `P` and `Q` are the cuts of two interior points `v` and `w`, and `C` is a beginning of both which separates `w` from `v`. If the labels
between the closing and the labels of `v` are not cut off from `v` at the end of `C`, then the position of `Q` is before that of `P`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
open scoped Classical

namespace IGBlueprint.Lib.N48_5Fin.Sid

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N51_3Fin
open IGBlueprint.Lib.N1_1 (Lc Lc_part Lc_nonneg part_part part_zero_one part_run)
open IGBlueprint.Lib.N36_2Fin (Sv Cell exists_cell exists_near)
open IGBlueprint.Lib.N49_3Fin (trace_prefix isOpen_off)
open IGBlueprint.Lib.StrongMarkov (prefix_trans prefix_part prefix_self_part)
open IGBlueprint.Lib.N51_1Fin.Tre (Av av_iff av_anti atPoint_open mem_atPoint atPoint_sub closed_trace)

local notation "I" => unitInterval

/-- An untouched boundary point is on the boundary of only one component. -/
theorem av_move {a p q : Sph} {B : Curve} (ha : a ∈ closure half) (h : Av a p B) (h' : Av a q B) : Av p q B := by
  have c := exists_cell (closed_trace B) ha h.1
  obtain ⟨N, n1, n2, n3⟩ := c.near
  have key : ∀ {x : Sph}, Av a x B → x ∈ closure (Sv B.trace a) := by
    rintro x ⟨-, -, A, ⟨z, hz, rfl⟩, h2, h3⟩
    obtain ⟨y, hy, hy'⟩ := mem_closure_iff.1 h2 N n1 n2
    rw [c.comp_eq (n3 ⟨hy, (connectedComponentIn_subset _ _ hy').1⟩), ← connectedComponentIn_eq hy']
    exact h3
  obtain ⟨z, hz, e⟩ := c.comp
  exact ⟨h.2.1, h'.2.1, _, ⟨z, c.sub hz, e⟩, key h, key h'⟩

/-- Two interior points in reach of one boundary point are in one component. -/
theorem same_cell {a : Sph} {v w : ℂ} (hv : v ∈ H) (hw : w ∈ H) {B : Curve} (ha : a ∈ closure half) (h : Av a (pt v) B) (h' : Av a (pt w) B) :
    pt w ∈ B.atPoint v := by
  have h1 := av_move ha h' h
  obtain ⟨h2, h3⟩ := (av_iff hv h.2.1).1 h1
  obtain ⟨y, hy, hy'⟩ := mem_closure_iff.1 h3 _ atPoint_open (mem_atPoint hw h2)
  have e : B.atPoint v = B.atPoint w := (connectedComponentIn_eq hy').trans (connectedComponentIn_eq hy).symm
  rw [e]; exact mem_atPoint hw h2

/-- A point of the component is in reach of the same boundary points. -/
theorem av_cell {a : Sph} {v w : ℂ} (hv : v ∈ H) (hw : w ∈ H) {B : Curve} (h : pt w ∈ B.atPoint v) (ha : Av a (pt w) B) : Av a (pt v) B := by
  have e : B.atPoint v = B.atPoint w := connectedComponentIn_eq h
  have hvn : pt v ∉ B.trace := by
    have h0 : (B.atPoint v).Nonempty := ⟨_, h⟩
    exact (connectedComponentIn_nonempty_iff.1 h0).2
  rw [av_iff hv hvn, e]; exact (av_iff hw ha.2.1).1 ha

variable {S : Set Sph} {B : Sph → Curve} {e : BoundaryList} {Z : Curve} {vv : Curve → ℝ} {P Q C : Curve}

/-- Each proper beginning of `P` has a label in reach of `v`. -/
def Rds (S : Set Sph) (B : Sph → Curve) (P : Curve) (v : ℂ) : Prop := ∀ A : Curve, A.StrictPrefix P → ∃ i : Lab S, Av i (pt v) A ∧ A.Prefix (B i)

/-- An event of `P` after a proper beginning. -/
theorem event_after (h : BTree S B) (hP : Grown S B P) (hC : C.StrictPrefix P) : ∃ F ∈ Bf S B P, C.StrictPrefix F := by
  obtain ⟨t, ht, rfl⟩ := strict_piece hC
  obtain ⟨u, hu, hu'⟩ := hP.bf h ht
  exact ⟨_, hu', part_lt hP.1 ht.1 hu.1 hu.2.le⟩

/-- **The order of two positions.** -/
theorem ps_lt_of_side (h : Rd S B e Z vv) {v w : ℂ} (hv : v ∈ H) (hw : w ∈ H) (hP : Grown S B P) (hQ : Grown S B Q) (rP : Rds S B P v) (rQ : Rds S B Q w)
    (hCP : C.StrictPrefix P) (hCQ : C.Prefix Q) (hsep : pt w ∉ C.atPoint v) (hbef : ∀ A : Curve, A.StrictPrefix C → pt w ∈ A.atPoint v)
    (side : ∀ α β : Lab S, Av β (pt v) C → (sg β < sg α ∧ sg α ≤ 0 ∨ 0 ≤ sg α ∧ sg α < sg β) → (∀ A : Curve, A.StrictPrefix C → Av α (pt v) A) → Av α (pt v) C) :
    ps S B vv Q < ps S B vv P := by
  by_cases hCQ' : C = Q
  · obtain ⟨t, ht, e'⟩ := strict_piece hCP
    exact h.ps_lt hP hQ ht (by rw [← hCQ', e']; exact ⟨1, ⟨zero_le_one, le_rfl⟩, (part_zero_one _)⟩)
  have ht := h.tree
  obtain ⟨F, hF, hCF⟩ := event_after ht hP hCP
  obtain ⟨E, hE, hCE⟩ := event_after ht hQ ⟨hCQ, hCQ'⟩
  obtain ⟨a, a1, a2⟩ := rQ E hE.2
  obtain ⟨b, b1, b2⟩ := rP F hF.2
  have hlab : ∀ i : Lab S, (i : Sph) ∈ closure half := fun i => frontier_subset_closure (ht.sub i.2.1)
  have aC : Av a (pt w) C := av_anti hw (trace_prefix hCE.1) a1
  have bC : Av b (pt v) C := av_anti hv (trace_prefix hCF.1) b1
  have nA : ¬ Av a (pt v) C := fun h' => hsep (same_cell hv hw (hlab a) h' aC)
  have hab : a ≠ b := fun e' => nA (e' ▸ bC)
  have two := ht.two' hab
  have Ca : C = bg (B a) (Lc C) := eq_bg (ht.len' a) (prefix_trans hCE.1 a2)
  have Cb : C = bg (B b) (Lc C) := eq_bg (ht.len' b) (prefix_trans hCF.1 b2)
  have lE : Lc C < Lc E := (strict_len (ht.len' a) (prefix_trans hCE.1 a2) a2).1 hCE
  have lF : Lc C < Lc F := (strict_len (ht.len' b) (prefix_trans hCF.1 b2) b2).1 hCF
  have lEa := len_le a2
  have lFb := len_le b2
  have hκ : com B a b = Lc C := by
    refine le_antisymm ?_ (ht.le_com (Lc_nonneg C) (lE.le.trans lEa) (lF.le.trans lFb) (Ca.symm.trans Cb))
    by_contra! hlt
    have h1 := two.av (Lc C) (Lc_nonneg C) hlt
    rw [← Ca] at h1
    exact hsep (same_cell hv hw (hlab b) bC (av_move (hlab a) h1 aC))
  have hFk : (ht.twig h.hp).Fk a b := by
    constructor
    · show com B a b < Lc (B a); rw [hκ]; exact lE.trans_le lEa
    · show com B a b < Lc (B b); rw [hκ]; exact lF.trans_le lFb
  -- the label of `w` is before the label of `v`
  have hFst : (ht.twig h.hp).Fst a b := by
    refine ((ht.twig h.hp).fst_or hFk).resolve_right fun h' => ?_
    have hside := h'.2
    rw [(ht.twig h.hp).X_symm a b] at hside
    set x := (ht.twig h.hp).X a ((ht.twig h.hp).κ a b) with hx
    have hb : ∀ (α : Lab S), Av α (pt w) C → ∀ A : Curve, A.StrictPrefix C → Av α (pt v) A := fun α hα A hA =>
      av_cell hv hw (hbef A hA) (av_anti hw (trace_prefix hA.1) hα)
    -- a label in reach of `w` is not on the side of the closing
    have hno : ∀ α : Lab S, Av α (pt w) C → ¬ (sg b < sg α ∧ sg α ≤ 0 ∨ 0 ≤ sg α ∧ sg α < sg b) := fun α hα hs =>
      hsep (same_cell hv hw (hlab α) (side α b bC hs (hb α hα)) hα)
    -- the pole is in reach of `w` when it is between the separation and the label of `w`
    have hpole : (x < 0 ∧ 0 < sg a ∨ sg a < 0 ∧ 0 < x) → Av (N51_3Fin.lp h.hp) (pt w) C := fun hs => by
      have h1 : com B a b < com B a (N51_3Fin.lp h.hp) := (ht.twig h.hp).arc a b (N51_3Fin.lp h.hp) hFk.1 hFk.2 (by
        show x < sg (N51_3Fin.lp h.hp) ∧ sg (N51_3Fin.lp h.hp) < sg a ∨ sg a < sg (N51_3Fin.lp h.hp) ∧ sg (N51_3Fin.lp h.hp) < x
        rw [sg_lp]; exact hs)
      have hne : a ≠ N51_3Fin.lp h.hp := fun e' => by
        have h2 : sg a = 0 := by rw [e', sg_lp]
        rcases hs with hs | hs <;> linarith [hs.1, hs.2]
      have h3 := (ht.two' hne).av (Lc C) (Lc_nonneg C) (by rw [← hκ]; exact h1)
      rw [← Ca] at h3
      exact av_move (hlab a) h3 aC
    rcases hside with ⟨x0, s1, s2⟩ | ⟨x0, s1, s2⟩
    · change sg b < x at s1; change x < sg a at s2
      rcases le_or_gt (sg a) 0 with h1 | h1
      · exact hno a aC (Or.inl ⟨s1.trans s2, h1⟩)
      · exact hno _ (hpole (Or.inl ⟨x0, h1⟩)) (Or.inl (by rw [sg_lp]; exact ⟨s1.trans x0, le_rfl⟩))
    · change sg a < x at s1; change x < sg b at s2
      rcases le_or_gt 0 (sg a) with h1 | h1
      · exact hno a aC (Or.inr ⟨h1, s1.trans s2⟩)
      · exact hno _ (hpole (Or.inr ⟨h1, x0⟩)) (Or.inr (by rw [sg_lp]; exact ⟨le_rfl, x0.trans s2⟩))
  have hEF : vv E < vv F := (h.iff hE.1 hF.1 a2 b2).2 (Or.inr ⟨by show com B a b < Lc E; rw [hκ]; exact lE, by show com B a b < Lc F; rw [hκ]; exact lF, hFst⟩)
  have hnE : ¬ E.Prefix F := fun h' => by
    have h1 := ht.le_com (Lc_nonneg E) lEa ((len_le h').trans lFb) ((eq_bg (ht.len' a) a2).symm.trans (eq_bg (ht.len' b) (prefix_trans h' b2)))
    rw [hκ] at h1; linarith
  refine (h.ps_le hQ (b := vv F) fun A hA => ?_).trans_lt (h.lt_ps hP hF)
  rcases le_total (Lc A) (Lc E) with h1 | h1
  · have h2 := (prefix_len hQ.1 hA.2.1 hE.2.1).2 h1
    by_cases h3 : A = E
    · rw [h3]; exact hEF.le
    · exact ((h.mono hA.1 hE.1 ⟨h2, h3⟩).trans hEF).le
  · exact ((h.conv hE.1 hA.1 hF.1 ((prefix_len hQ.1 hE.2.1 hA.2.1).2 h1) hnE).1 hEF).le

end IGBlueprint.Lib.N48_5Fin.Sid
