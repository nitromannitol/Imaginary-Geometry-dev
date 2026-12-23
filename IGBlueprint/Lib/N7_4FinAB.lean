import IGBlueprint.Lib.N7_4FinAA

/-!
# Node 7.4: connectors and the end of the exposure from outside

`Out.conn`: a connector keeps the invariants. `Fnl`: the facts at the end of the exposure; `Out.last` and
`Out.done` give them after a last piece and after a last connector.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N7_4Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N5_2Fin
open IGBlueprint.Lib.N7_3Fin (Emb Fit Side1 Stop Trav Last Piece Walk near realPt_mem realPt_inj sign_ne sign_opp
  realPt_zero)
open IGBlueprint.Lib.N8_1Fin (sit nxt ret)
open IGBlueprint.Lib.N17_2Chart (aff)

variable {k : ℝ} {s : Side} {w w₀ : Word} {e : ℝ} {g : SphereMap} {P : Curve}

/-- The partial sums are constant between marks. -/
theorem cum_flat {v : Word} (hv : v.ordered) {r : ℝ} (hr : 0 ≤ r)
    (h : ∀ x ∈ sit s v, r < s.sign * x) : v.cum s r = v.cum s 0 := by
  rw [N7_3Fin.cum_eq hv, N7_3Fin.cum_eq hv]
  congr 1
  refine List.map_congr_left fun p hp => ?_
  rcases le_or_gt (s.sign * p.1) 0 with h1 | h1
  · rw [ite_eq_left (h1.trans hr), ite_eq_left h1]
  · have h2 := h p.1 ⟨⟨p.2, hp⟩, h1⟩
    rw [ite_eq_right (not_le.2 h2), ite_eq_right (not_le.2 h1)]

/-- **Nothing positive remains of the wall on an inactive interval.** -/
theorem neg_flat (hk : 0 < k) (hc : (oword k s w e).cum s 0 ≤ -2) : ∃ S : Set ℝ, S.Finite ∧ ∀ p ∉ S,
    s.sign * e < s.sign * p → (∀ x ∈ sit s (oword k s w e), s.sign * (p - e) < s.sign * x) →
      s.sign * w.heights k p ≤ lam k * (1 + avoid k) := by
  obtain ⟨S₄, hS₄, H₄⟩ := oword_heights hk s w e
  refine ⟨(fun p => p + -e) ⁻¹' S₄, hS₄.preimage ((add_left_injective _).injOn), fun p hp h1 h2 => ?_⟩
  have h3 : 0 < s.sign * (p - e) := by linarith [mul_sub s.sign p e]
  have ho : (oword k s w e).ordered := by rw [oword_eq]; exact wdOf_ordered _ _ _
  have h4 : (oword k s w e).heights k (p - e) = w.heights k (p - e + e) + hh k s := H₄ _ hp
  rw [sub_add_cancel, N7_3Fin.heights_cum ho s h3 (fun m hm h => by
    have := h2 _ ⟨⟨m.2, hm⟩, by rw [h]; exact h3⟩
    rw [h] at this
    exact lt_irrefl _ this), cum_flat ho h3.le h2] at h4
  have h5 : w.heights k p = s.sign * lam k * (1 + (oword k s w e).cum s 0) - hh k s := by linarith
  have h6 : s.sign * w.heights k p = (s.sign * s.sign) * (lam k * (1 + (oword k s w e).cum s 0) + 2 * lp k) := by
    rw [h5]; unfold hh; ring
  rw [h6, N7_3Fin.sign_sq, one_mul, lp_eq hk]
  unfold avoid
  nlinarith [lam_pos hk]

/-- **A connector keeps the invariants.** -/
theorem Out.conn (hk : ordinary k) (h : Out k s w₀ g P w e) (hc : (oword k s w e).cum s 0 ≤ -2)
    (hne : sit s (oword k s w e) ≠ ∅) :
    Out k s w₀ g (P.join (((linePiece 0 (nxt s (oword k s w e))).map (aff 1 e)).map g)) w
      (nxt s (oword k s w e) + e) := by
  obtain ⟨b1, b2⟩ := N7_3Fin.nextMark_spec hne
  rw [N7_3Fin.mem_ahead] at b1
  change nxt s _ ∈ sit s _ at b1
  set y := nxt s (oword k s w e) with hy
  have hy0 : 0 < s.sign * y := b1.2
  obtain ⟨ty, sy, -⟩ := N7_3Fin.trav_translate hy0
  have hmm : ((linePiece 0 y).map (aff 1 e)).map g = (linePiece 0 y).map (g ∘ aff 1 e) :=
    N17_2Chart.map_map isClosed_closure.isCompact isClosed_closure.isCompact ty.walk.sub (Emb.aff one_pos e).cont
      (Emb.aff one_pos e).maps h.emb.cont
  refine ⟨h.emb, ?_, h.zero, by linarith [mul_add s.sign y e, h.le], h.rdy, h.can, ?_, h.obs⟩
  · have h1 := h.trv.comp ty sy
    rw [← hmm] at h1
    refine N8_1Fin.trav_congr h1 fun p _ => ?_
    show g (aff 1 (y + e) p) = g (aff 1 e (translate (y : ℂ) p))
    rw [translate_aff]
    congr 1
    induction p using OnePoint.rec with
    | infty => rfl
    | coe z =>
      show pt (((1 : ℝ) : ℂ) * z + ((y + e : ℝ) : ℂ)) = pt (((1 : ℝ) : ℂ) * (((1 : ℝ) : ℂ) * z + y) + e)
      congr 1
      push_cast
      ring
  · obtain ⟨S, hS, h1⟩ := h.low
    obtain ⟨S', hS', h2⟩ := neg_flat (w := w) (e := e) hk.1 hc
    refine ⟨S ∪ S' ∪ {e}, (hS.union hS').union (finite_singleton _), fun p hp h3 h4 => ?_⟩
    simp only [mem_union, mem_singleton_iff, not_or] at hp
    rcases lt_trichotomy (s.sign * p) (s.sign * e) with h5 | h5 | h5
    · exact h1 p hp.1.1 h3 h5
    · exact absurd (mul_left_cancel₀ (sign_ne s) h5) hp.2
    · refine h2 p hp.1.2 h5 fun x hx => ?_
      have := b2 x (N7_3Fin.mem_ahead.2 hx)
      change s.sign * y ≤ _ at this
      linarith [mul_sub s.sign p e, mul_add s.sign y e]

/-- The facts at the end of the exposure of the second line. -/
structure Fnl (k : ℝ) (s : Side) (w₀ : Word) (g : SphereMap) (A : Curve) (w : Word) : Prop where
  emb : Emb g
  wk : Walk s A
  sm : A.Simple
  fn : A.finish = pole
  cht : ∃ d : ℝ, 0 < d ∧ EqOn (ret s A) (g ∘ dilation d) (closure half)
  rdy : w.ready
  obs : Obs k s w₀ g (w.heights k)
  neg : ∃ S : Set ℝ, S.Finite ∧ ∀ y ∉ S, 0 < s.sign * y → s.sign * w.heights k y ≤ lam k * (1 + avoid k)

/-- The chart of the region beyond the whole second line. -/
theorem final_chart {f θ : SphereMap} {c : Curve} (hT : Trav s f P) (hl : Last s θ c) (hg : Emb g)
    (h0 : g (pt 0) = pt 0) {o : ℝ} (hgf : ∀ p, g (aff 1 o p) = f (θ p)) :
    Walk s (P.join (c.map f)) ∧ (P.join (c.map f)).Simple ∧ (P.join (c.map f)).finish = pole ∧
      ∃ d : ℝ, 0 < d ∧ EqOn (ret s (P.join (c.map f))) (g ∘ dilation d) (closure half) := by
  obtain ⟨h1, h2, h3, -⟩ := hT.ext hl.walk hl.simple
  have h4 : (P.join (c.map f)).finish = pole := by rw [h3, hl.fin, hT.emb.inf]
  obtain ⟨-, hS⟩ := N7_3Fin.side1_incident h2 h1 h4
  obtain ⟨a, b, ha, -, he⟩ := N7_3Fin.retained_chart hT hl hS
  have h5 : ∀ p, f (θ (aff a b p)) = g (aff a (b + o) p) := fun p => by
    rw [← hgf]
    congr 1
    induction p using OnePoint.rec with
    | infty => rfl
    | coe z =>
      show pt (((1 : ℝ) : ℂ) * ((a : ℂ) * z + b) + o) = pt ((a : ℂ) * z + ((b + o : ℝ) : ℂ))
      congr 1
      push_cast
      ring
  have hz0 : pt 0 ∈ closure half := by rw [← realPt_zero]; exact realPt_mem 0
  have h6 : b + o = 0 := by
    have h7 := he hz0
    rw [hS.ends.1, Function.comp_apply, Function.comp_apply, h5] at h7
    have h8 : aff a (b + o) (pt 0) = realPt (b + o) := by
      rw [← realPt_zero, N7_3Fin.aff_realPt, mul_zero, zero_add]
    rw [h8] at h7
    have h9 := hg.inj hz0 (realPt_mem _) (h0.trans h7)
    rw [← realPt_zero] at h9
    exact (realPt_inj h9).symm
  refine ⟨h2, h1, h4, a, ha, fun p hp => (he hp).trans ?_⟩
  show f (θ (aff a b p)) = g (dilation a p)
  rw [h5, h6, N17_2Chart.dilation_eq]

variable {a : Stage} {y₁ : ℝ} {J : Finset ℝ} {o : ℝ}

/-- **The end of the exposure after an infinite piece.** -/
theorem Out.last (hk : ordinary k) (h : Out k s w₀ g P w e) (hF : Fit s (oword k s w e) a) (hl : a.life = ⊤)
    (hB : Byd k s w e a y₁ J)
    (ho : rch s a (realPt o) = realPt (-e)) (hr : (wdOf k (hout k s (oword k s w e) a) o).ready) :
    Fnl k s w₀ (g ∘ phi s e a o) (P.join ((a.path.map (aff 1 e)).map g))
      (wdOf k (hout k s (oword k s w e) a) o) := by
  have hrch : rch s a = (incident a.path s.opp.sign).chart := ite_eq_left hl
  have hfin : a.path.finish = pole := StrongMarkov.path_finish' hF.gen hl
  obtain ⟨-, h1⟩ := N7_3Fin.side1_incident hF.walk hF.simple hfin
  have hL := h1.last
  rw [← hrch] at hL
  have hz := hL.piece
  have hmm : (a.path.map (aff 1 e)).map g = a.path.map (g ∘ aff 1 e) :=
    N17_2Chart.map_map isClosed_closure.isCompact isClosed_closure.isCompact hF.walk.sub (Emb.aff one_pos e).cont
      (Emb.aff one_pos e).maps h.emb.cont
  have hg0 : (g ∘ phi s e a o) (pt 0) = pt 0 := by
    show g (aff 1 e (rch s a (aff 1 o (pt 0)))) = pt 0
    rw [← realPt_zero, aff_real, zero_add, ho, aff_real, neg_add_cancel, realPt_zero, h.zero]
  have hE := h.emb.comp (emb_phi hB (e := e) o)
  obtain ⟨c1, c2, c3, c4⟩ := final_chart (o := -o) h.trv hL hE hg0
    (fun p => congrFun (phi_chain g e o a) p)
  rw [← hmm] at c1 c2 c3 c4
  refine ⟨hE, c1, c2, c3, c4, hr, obs_next hk.1 hB h.trv hz hF.thin h.obs o, ?_⟩
  obtain ⟨T, hT, H⟩ := neg_next hk.1 hB h.low ho (U := univ) (fun p _ hp1 => by
    rcases hB.far p hp1.le with h3 | ⟨v', hv', h3⟩
    · exact h3
    · rcases le_or_gt (s.sign * p) 0 with h4 | h4
      · rcases hz.left p h4 with h5 | h5
        · obtain ⟨v, hv, h2⟩ := real_mem h5
          rw [sign_opp] at hv
          rw [h2] at h3
          rw [← realPt_inj h3] at hv'
          linarith
        · exact h5
      · exact hL.right p h4.le)
  exact ⟨T, hT, fun y hy h1 => H y hy h1 (mem_univ _)⟩

/-- **The end of the exposure after a last connector.** -/
theorem Out.done (hk : ordinary k) (h : Out k s w₀ g P w e) (hc : (oword k s w e).cum s 0 ≤ -2)
    (hE : sit s (oword k s w e) = ∅) :
    Fnl k s w₀ g (P.join (((alongRay s).map (aff 1 e)).map g)) w := by
  have hL := N7_3Fin.last_alongRay s
  have hmm : ((alongRay s).map (aff 1 e)).map g = (alongRay s).map (g ∘ aff 1 e) :=
    N17_2Chart.map_map isClosed_closure.isCompact isClosed_closure.isCompact hL.walk.sub (Emb.aff one_pos e).cont
      (Emb.aff one_pos e).maps h.emb.cont
  obtain ⟨c1, c2, c3, c4⟩ := final_chart (o := e) h.trv hL h.emb h.zero (fun p => rfl)
  rw [← hmm] at c1 c2 c3 c4
  refine ⟨h.emb, c1, c2, c3, c4, h.rdy, h.obs, ?_⟩
  obtain ⟨S, hS, h1⟩ := h.low
  obtain ⟨S', hS', h2⟩ := neg_flat (w := w) (e := e) hk.1 hc
  refine ⟨S ∪ S' ∪ {e}, (hS.union hS').union (finite_singleton _), fun p hp h3 => ?_⟩
  simp only [mem_union, mem_singleton_iff, not_or] at hp
  rcases lt_trichotomy (s.sign * p) (s.sign * e) with h5 | h5 | h5
  · exact h1 p hp.1.1 h3 h5
  · exact absurd (mul_left_cancel₀ (sign_ne s) h5) hp.2
  · refine h2 p hp.1.2 h5 fun x hx => ?_
    rw [hE] at hx
    exact absurd hx (notMem_empty _)

end IGBlueprint.Lib.N7_4Fin
