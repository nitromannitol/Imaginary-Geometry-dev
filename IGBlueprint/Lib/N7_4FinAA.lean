import IGBlueprint.Lib.N7_4FinZ2

/-!
# Node 7.4: the invariants of the exposure from outside

`Obs k s w₀ g b`: the heights `b` of the first line in the chart `g` are the heights of `w₀` at the real
points and the bank value on the exposed walk. `Out`: the invariants of the exposure. `obs_next`,
`neg_next`, `Out.act`: they pass through one more piece.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N7_4Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N5_2Fin
open IGBlueprint.Lib.N7_3Fin (Emb Fit Side1 Stop Trav Last Piece near closed_cases realPt_mem realPt_inj sign_ne sign_opp
  realPt_zero shut realPt_not_half mem_opp)
open IGBlueprint.Lib.N17_2Chart (aff)

variable {k : ℝ} {s : Side} {w w₀ : Word} {e : ℝ} {g : SphereMap} {P : Curve}

/-- The height of the first line on the bank of the second. -/
def bnk (k : ℝ) (s : Side) : ℝ := -(s.sign * lam k) + -hh k s

theorem bnk_eq (hk : 0 < k) : s.sign * bnk k s = lam k * (1 + avoid k) := by
  unfold bnk hh avoid
  rw [lp_eq hk]
  have h : s.sign * (-(s.sign * lam k) + - -(s.sign * (2 * (lam k * k / 4)))) =
      (s.sign * s.sign) * (-lam k + lam k * k / 2) := by ring
  rw [h, N7_3Fin.sign_sq]
  ring

/-- The heights `b` of the first line, read through the chart `g`. -/
def Obs (k : ℝ) (s : Side) (w₀ : Word) (g : SphereMap) (b : ℝ → ℝ) : Prop :=
  ∃ S : Set ℝ, S.Finite ∧ ∀ y ∉ S,
    (g (realPt y) ∈ s.opp.physicalRay ∨ near s g y → b y = w₀.heights k (value (g (realPt y))).re) ∧
    (g (realPt y) ∉ s.opp.physicalRay → ¬ near s g y → b y = bnk k s)

/-- Before the launch point nothing positive remains of the wall. -/
def Lw (k : ℝ) (s : Side) (w : Word) (e : ℝ) : Prop :=
  ∃ S : Set ℝ, S.Finite ∧ ∀ y ∉ S, 0 < s.sign * y → s.sign * y < s.sign * e →
    s.sign * w.heights k y ≤ lam k * (1 + avoid k)

theorem avoid_np (hk : ordinary k) : avoid k ≤ 0 := by unfold avoid; linarith [hk.2]

theorem Lw.low (hk : ordinary k) (h : Lw k s w e) : Low k s w e := by
  obtain ⟨S, hS, h⟩ := h
  refine ⟨S, hS, fun y hy h1 h2 => (h y hy h1 h2).trans ?_⟩
  nlinarith [lam_pos hk.1, avoid_np hk]

/-- The invariants of the exposure from outside. -/
structure Out (k : ℝ) (s : Side) (w₀ : Word) (g : SphereMap) (P : Curve) (w : Word) (e : ℝ) : Prop where
  emb : Emb g
  trv : Trav s (g ∘ aff 1 e) P
  zero : g (pt 0) = pt 0
  le : 0 ≤ s.sign * e
  rdy : w.ready
  can : can k w = w
  low : Lw k s w e
  obs : Obs k s w₀ g (w.heights k)

theorem can_wdOf (hk : 0 < k) {b : ℝ → ℝ} (h : Stp b) (x : ℝ) : N7_4Fin.can k (wdOf k b x) = wdOf k b x := by
  rw [can_eq, ← wdOf_trans h]
  have h1 : Stp fun y => b (y + x) := by simpa only [one_mul] using h.comp one_ne_zero x
  refine wdOf_congr (stp_heights k _) h1 ?_ k 0
  rw [wdOf_trans h]
  exact wdOf_heights hk h x

theorem aff_undo' (x : ℝ) (p : Sph) : aff 1 x (aff 1 (-x) p) = p := by
  induction p using OnePoint.rec with
  | infty => rfl
  | coe z =>
    show pt (((1 : ℝ) : ℂ) * (((1 : ℝ) : ℂ) * z + ((-x : ℝ) : ℂ)) + x) = pt z
    congr 1
    push_cast
    ring

theorem aff_undo2 (x : ℝ) (p : Sph) : aff 1 (-x) (aff 1 x p) = p := by
  have := aff_undo' (-x) p
  rwa [neg_neg] at this

theorem aff_inf (x : ℝ) : aff 1 x pole = pole := rfl

variable {a : Stage} {y₁ : ℝ} {J : Finset ℝ} {o : ℝ}

theorem phi_chain (g : SphereMap) (e o : ℝ) (a : Stage) :
    (g ∘ phi s e a o) ∘ aff 1 (-o) = (g ∘ aff 1 e) ∘ rch s a := by
  funext p
  show g (aff 1 e (rch s a (aff 1 o (aff 1 (-o) p)))) = _
  rw [aff_undo']
  rfl

/-- The finite set of exceptional points of the heights in the region beyond a stage. -/
theorem hout_cases (hk : 0 < k) (hB : Byd k s w e a y₁ J) (o : ℝ) {S : Set ℝ} (hS : S.Finite) :
    ∃ T : Set ℝ, T.Finite ∧ ∀ y ∉ T, y + o ≠ 0 ∧ y + o ≠ y₁ ∧
      (∀ v, rch s a (realPt (y + o)) = realPt v → v + e ∉ S) ∧
      (∀ v, rch s a (realPt (y + o)) = realPt v → realPt v ∉ a.path.trace →
        (wdOf k (hout k s (oword k s w e) a) o).heights k y = w.heights k (v + e)) ∧
      (rch s a (realPt (y + o)) ∈ a.path.trace →
        (wdOf k (hout k s (oword k s w e) a) o).heights k y = bnk k s) := by
  obtain ⟨S₁, hS₁, H⟩ := hB.hts
  obtain ⟨S₃, hS₃, H₃⟩ := wdOf_heights hk (hB.stp.add (-hh k s)) o
  obtain ⟨S₄, hS₄, H₄⟩ := oword_heights hk s w e
  have hinj : InjOn (fun z : ℝ => z + o) univ := (add_left_injective o).injOn
  have f1 : ∀ {U : Set ℝ}, U.Finite → ((fun z : ℝ => z + o) ⁻¹' U).Finite := fun hU =>
    hU.preimage ((add_left_injective o).injOn)
  refine ⟨S₃ ∪ (fun z => z + o) ⁻¹' (S₁ ∪ {0, y₁} ∪
      {y : ℝ | ∃ z ∈ S₄ ∪ (fun z => z + e) ⁻¹' S, rch s a (realPt y) = realPt z}),
    hS₃.union (f1 ((hS₁.union (toFinite _)).union (finite_pre hB.data.emb
      (hS₄.union (hS.preimage ((add_left_injective e).injOn)))))), fun y hy => ?_⟩
  simp only [mem_union, mem_preimage, mem_insert_iff, mem_singleton_iff, mem_ofPred_eq, not_or, not_exists,
    not_and] at hy
  obtain ⟨g1, ⟨g2, g3, g4⟩, g5⟩ := hy
  have h1 : (wdOf k (hout k s (oword k s w e) a) o).heights k y = rht k s (oword k s w e) a (y + o) + -hh k s :=
    H₃ y g1
  obtain ⟨H5, H6⟩ := H (y + o) g2
  refine ⟨g3, g4, fun v hv h => g5 v (.inr h) hv, fun v hv hn => ?_, fun h => ?_⟩
  · rw [h1, H5 v hv hn]
    have h2 : (oword k s w e).heights k v = w.heights k (v + e) + hh k s := H₄ v fun h => g5 v (.inl h) hv
    rw [h2]; ring
  · rw [h1, H6 h]; rfl

/-- **The heights beyond one more piece.** -/
theorem obs_next (hk : 0 < k) (hB : Byd k s w e a y₁ J) (hT : Trav s (g ∘ aff 1 e) P)
    (hz : Piece s (rch s a) a.path) (hth : ∀ x y : ℝ, x < y → ∃ z ∈ Icc x y, realPt z ∉ a.path.trace)
    (hb : Obs k s w₀ g (w.heights k)) (o : ℝ) :
    Obs k s w₀ (g ∘ phi s e a o) ((wdOf k (hout k s (oword k s w e) a) o).heights k) := by
  obtain ⟨S, hS, hb⟩ := hb
  obtain ⟨T, hT', H⟩ := hout_cases hk hB o hS
  refine ⟨T, hT', fun y hy => ?_⟩
  obtain ⟨c1, c2, c3, c4, c5⟩ := H y hy
  have hphi : (g ∘ phi s e a o) (realPt y) = (g ∘ aff 1 e) (rch s a (realPt (y + o))) := by
    show g (aff 1 e (rch s a (aff 1 o (realPt y)))) = _
    rw [aff_real]; rfl
  have hnear : near s (g ∘ phi s e a o) y ↔ near s ((g ∘ aff 1 e) ∘ rch s a) (y + o) := by
    have h := N7_3Fin.near_aff (s := s) (f := (g ∘ aff 1 e) ∘ rch s a) (a := 1) (c := o) one_pos y
    rw [one_mul] at h
    exact h
  by_cases hq : rch s a (realPt (y + o)) ∈ a.path.trace
  · have h1 : (g ∘ phi s e a o) (realPt y) ∉ s.opp.physicalRay := by
      rw [hphi]
      intro h
      exact disjoint_left.1 hz.walk.off hq (hT.of_opp (hz.emb.maps (realPt_mem _)) h)
    have h2 : ¬ near s (g ∘ phi s e a o) y := by
      rw [hnear]
      refine N7_3Fin.not_near_comp hT.emb hz hth c1 (fun h => c2 ?_) hq
      rw [← hB.data.tip] at h
      exact realPt_inj (hz.emb.inj (realPt_mem _) (realPt_mem _) h)
    exact ⟨fun h => absurd h (not_or.2 ⟨h1, h2⟩), fun _ _ => c5 hq⟩
  · have h3 : ∃ v : ℝ, rch s a (realPt (y + o)) = realPt v := by
      rcases le_or_gt (s.sign * (y + o)) 0 with h | h
      · rcases hz.left _ h with ⟨v, -, h4⟩ | h4
        · exact ⟨v, h4.symm⟩
        · exact absurd h4 hq
      · rcases hz.right with h4 | h4
        · exact absurd (h4 _ h) hq
        · obtain ⟨v, h5, -⟩ := h4 _ h
          exact ⟨v, h5⟩
    obtain ⟨v, hv⟩ := h3
    have hv' : realPt v ∉ a.path.trace := hv ▸ hq
    have h4 : (g ∘ phi s e a o) (realPt y) = g (realPt (v + e)) := by
      rw [hphi, hv, Function.comp_apply, aff_real]
    have h5 : near s (g ∘ phi s e a o) y ↔ near s g (v + e) := by
      rw [hnear, N7_3Fin.near_comp hz hv hv']
      have h := N7_3Fin.near_aff (s := s) (f := g) (a := 1) (c := e) one_pos v
      rwa [one_mul] at h
    rw [h4, h5, c4 v hv hv']
    exact hb _ (c3 v hv)

/-- **Nothing positive remains of the wall behind one more piece.** -/
theorem neg_next (hk : 0 < k) (hB : Byd k s w e a y₁ J) (hlow : Lw k s w e)
    (ho : rch s a (realPt o) = realPt (-e)) {U : Set ℝ}
    (hU : ∀ p ∈ U, s.sign * y₁ < s.sign * p → rch s a (realPt p) ∈ a.path.trace) :
    ∃ T : Set ℝ, T.Finite ∧ ∀ y ∉ T, 0 < s.sign * y → y + o ∈ U →
      s.sign * (wdOf k (hout k s (oword k s w e) a) o).heights k y ≤ lam k * (1 + avoid k) := by
  obtain ⟨S, hS, hlow⟩ := hlow
  obtain ⟨T, hT, H⟩ := hout_cases hk hB o hS
  refine ⟨T, hT, fun y hy hy0 hyU => ?_⟩
  obtain ⟨c1, c2, c3, c4, c5⟩ := H y hy
  by_cases hq : rch s a (realPt (y + o)) ∈ a.path.trace
  · rw [c5 hq, bnk_eq hk]
  · have h1 : s.sign * (y + o) < s.sign * y₁ := by
      rcases lt_trichotomy (s.sign * (y + o)) (s.sign * y₁) with h | h | h
      · exact h
      · exact absurd (mul_left_cancel₀ (sign_ne s) h) c2
      · exact absurd (hU _ hyU h) hq
    obtain ⟨h2, h3⟩ := hB.real h1
    have h4 := lower_of_le hB.data.emb hB.data.off h1 (show s.sign * o < s.sign * (y + o) by
      linarith [mul_add s.sign y o])
    rw [rv_of ho] at h4
    rw [c4 _ h2 (h2 ▸ hq)]
    refine hlow _ (c3 _ h2) ?_ ?_
    · linarith [mul_add s.sign (rv (rch s a) (y + o)) e, mul_neg s.sign e]
    · linarith [mul_add s.sign (rv (rch s a) (y + o)) e]

/-- **One more piece keeps the invariants.** -/
theorem Out.act (hk : ordinary k) (h : Out k s w₀ g P w e) (hF : Fit s (oword k s w e) a) (hl : a.life ≠ ⊤)
    (hB : Byd k s w e a y₁ J) (ho0 : s.sign * o ≤ 0)
    (ho : rch s a (realPt o) = realPt (-e)) (hr : (wdOf k (hout k s (oword k s w e) a) o).ready) :
    Out k s w₀ (g ∘ phi s e a o) (P.join ((a.path.map (aff 1 e)).map g))
      (wdOf k (hout k s (oword k s w e) a) o) (-o) := by
  obtain ⟨x, hX, -, -⟩ := hF.stop_at (lt_top_iff_ne_top.2 hl)
  have hrch : rch s a = a.zipChart a.life.toNNReal := ite_eq_right hl
  have hT := hX.trav
  rw [← hrch] at hT
  have hz := hT.piece
  have hmm : (a.path.map (aff 1 e)).map g = a.path.map (g ∘ aff 1 e) :=
    N17_2Chart.map_map isClosed_closure.isCompact isClosed_closure.isCompact hF.walk.sub (Emb.aff one_pos e).cont
      (Emb.aff one_pos e).maps h.emb.cont
  refine ⟨h.emb.comp (emb_phi hB o), ?_, ?_, by rw [mul_neg]; linarith, hr,
    can_wdOf hk.1 (hB.stp.add _) o, ?_, obs_next hk.1 hB h.trv hz hF.thin h.obs o⟩
  · rw [phi_chain, hmm]
    exact h.trv.comp hT hF.simple
  · show g (aff 1 e (rch s a (aff 1 o (pt 0)))) = pt 0
    rw [← realPt_zero, aff_real, zero_add, ho, aff_real, neg_add_cancel, realPt_zero, h.zero]
  · obtain ⟨T, hT', H⟩ := neg_next hk.1 hB h.low ho (U := {p | s.sign * p ≤ 0}) (fun p hp hp1 => by
      have hp0 : s.sign * p ≤ 0 := hp
      rcases hz.left p hp0 with h1 | h1
      · obtain ⟨v, hv, h2⟩ := real_mem h1
        rw [sign_opp] at hv
        rcases hB.far p hp1.le with h3 | ⟨v', hv', h3⟩
        · exact h3
        · rw [h2] at h3
          rw [← realPt_inj h3] at hv'
          linarith
      · exact h1)
    refine ⟨T, hT', fun y hy h1 h2 => H y hy h1 ?_⟩
    show s.sign * (y + o) ≤ 0
    linarith [mul_add s.sign y o, mul_neg s.sign o]

end IGBlueprint.Lib.N7_4Fin
