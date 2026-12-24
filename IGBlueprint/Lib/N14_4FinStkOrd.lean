import IGBlueprint.Lib.N14_4FinStkRd

/-!
# Node 14.4, step 5: any two lines are an ordered pair

`branch_facts`: in the fibre of the line `z = c`, the line `m` is the image, by the chart of the pocket of `c` on its side, of a chordal curve.
`orderAll`: any two lines are an ordered pair.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology

namespace IGBlueprint.Lib.N14_4FinStk
open IGBlueprint

variable {k : ℝ} {w : Word} {n : ℕ}

theorem legal_read {p : Pocket} {w v : Word} {b : ℝ} (hw : w.legal) (hb : -2 < b) (h : p.readsWord w v b) : v.legal := by
  refine ⟨h.1, fun s r hr => ?_⟩
  by_cases hs : s = p.side
  · subst hs
    have key : ∀ r, 0 < r → -2 < v.cum p.side r := fun r hr => by
      have h' := h.2.2 _ (N5_3Fin.sign_ray p.side hr)
      have e : |p.side.sign * r| = r := by
        rw [abs_mul, abs_of_pos hr]; cases p.side <;> simp [Side.sign]
      rw [e] at h'
      rw [h']; exact hw.2 _ _ (abs_nonneg _)
    rcases hr.lt_or_eq with h1 | rfl
    · exact key r h1
    · exact N5_3Fin.cum_right_limit v _ (P := fun t => -2 < t) key
  · have : s = p.side.opp := by cases s <;> cases h : p.side <;> simp_all [Side.opp]
    rw [this, h.2.1 r hr]; exact hb

theorem fld_ae {z : Fin n} {p : HField → Prop} (hk : 0 < k) (hw : w.ordered) (hp : MeasurableSet {h | p h})
    (h : ∀ᵐ c ∂(fld k w n).map (fun h => stk k w n h z), ∀ᵐ ω ∂fib k w n z c, p ω) : ∀ᵐ ω ∂fld k w n, p ω := by
  have e : (fib k w n z) ∘ₘ ((fld k w n).map fun h => stk k w n h z) = fld k w n := by
    unfold fib
    rw [condDistrib_comp_map (stk_meas hk hw n z).aemeasurable aemeasurable_id, Measure.map_id]
  rw [← e]
  exact (Measure.ae_comp_iff hp).2 h

theorem fld_fib {z : Fin n} {p : HField → Prop} (hk : 0 < k) (hw : w.ordered) (h : ∀ᵐ ω ∂fld k w n, p ω) :
    ∀ᵐ c ∂(fld k w n).map (fun h => stk k w n h z), ∀ᵐ ω ∂fib k w n z c, p ω := disint_ae (stk_meas hk hw n z) h

theorem fib_self (hk : 0 < k) (hw : w.ordered) (z : Fin n) :
    ∀ᵐ c ∂(fld k w n).map (fun h => stk k w n h z), ∀ᵐ ω ∂fib k w n z c, stk k w n ω z = c := fib_eval (stk_meas hk hw n z)

/-- **The line `m` through the pocket of `c`.** -/
theorem branch_facts (hk : ordinary k) (hw : w.legal) {s : Side} {z m : Fin n} {b : ℝ} (hb : -2 < b) {c : Curve} (h : Reads k w s z m b c)
    (hc : N4_5I.Good c) (hav : Disjoint c.realTrace s.ray) {q : Pocket} (hq : q.ofChord c) (hs : q.side = s) :
    ∃ v, v.legal ∧ q.readsWord (w.stack m) v b ∧
      PathOf k v (fib k w n z c) (fun h => q.inPocket k (fs k h m)) (fun h => q.branch (stk k w n h m)) ∧
      Recovers (fib k w n z c) (fun h => q.inPocket k (fs k h m)) (fun h => q.branch (stk k w n h m)) ∧
      HasLawOn (fib k w n z c) (fun h => q.branch (stk k w n h m)) (chordal k v) ∧
      ∀ᵐ h ∂fib k w n z c, N4_5I.Good (q.branch (stk k w n h m)) ∧ (q.branch (stk k w n h m)).map q.chart = stk k w n h m := by
  obtain ⟨v, r1, r2, r3⟩ := h.2 q hq hs
  have hv := legal_read (stack_legal hw m) hb r1
  have hl : HasLawOn (fib k w n z c) (fun h => q.branch (stk k w n h m)) (chordal k v) := by
    refine ⟨measurable_fst.comp_aemeasurable r2.1, ?_⟩
    rw [← N15_6.paired_fst hk.1 hv.1, ← r2.2, AEMeasurable.map_map_of_aemeasurable measurable_fst.aemeasurable r2.1]
    rfl
  refine ⟨v, hv, r1, r2, r3, hl, ?_⟩
  have g : ∀ᵐ x ∂chordal k v, N4_5I.Good x := N4_5I.C3a k _ hk (N5_2.ready_of_legal hv) hv
  rw [← hl.2] at g
  have hp := ae_of_ae_map (stk_meas hk.1 hw.1 n m).aemeasurable h.1.2.1
  filter_upwards [ae_of_ae_map hl.1 g, hp] with ω h1 h2
  obtain ⟨⟨hy0, hy1, -⟩, hys, -, hfol, -⟩ := h2
  have hfl := N14_1.first_last hc.1 hc.2.1 hc.2.2.1 hq (hs ▸ hav)
  exact ⟨h1, N14_1.map_branch hq hfl hc.2.1 hc.2.2.1 hys hy0 hy1 (hfol q hq hs)⟩

/-- **Any two lines are an ordered pair.** -/
theorem orderAll (hk : ordinary k) (h4 : k < 4) : OrderAll k := by
  intro w hw n i j hij
  have hij' : (i : ℝ) + 1 ≤ j := by exact_mod_cast hij
  have hmi := stk_meas hk.1 hw.1 n i
  have hmj := stk_meas hk.1 hw.1 n j
  have ht : ∀ᵐ h ∂fld k w n, N14_1.PairTest (stk k w n h i, stk k w n h j) := by
    refine fld_ae (z := j) hk.1 hw.1 ((hmi.prodMk hmj) N14_1.measurableSet_pairTest) ?_
    filter_upwards [reads_left hk h4 hw hij, line_facts hk hw j, fib_self hk.1 hw.1 j] with c h1 h2 h3
    have hav := h2.2.1 (lt_of_le_of_lt (Nat.zero_le _) hij)
    obtain ⟨q, hq, hqs, -, -⟩ := N14_1.exists_side_pocket h2.1.1 h2.1.2.1 h2.1.2.2.1 h2.1.2.2.2.1 .left hav
    obtain ⟨v, hv, r1, -, -, r2, r3⟩ := branch_facts hk hw (by linarith) h1 h2.1 hav hq hqs
    have a : ∀ᵐ x ∂chordal k v, Disjoint x.realTrace Side.right.ray := N14_1.ae_avoid_full hk hv .right fun r hr => by
      have := r1.2.1 r hr
      rw [hqs] at this
      rw [show (Side.right) = Side.left.opp from rfl, this]; linarith
    rw [← r2.2] at a
    filter_upwards [ae_of_ae_map r2.1 a, r3, h3] with ω a1 a2 a3
    rw [← a2.2, a3]
    exact N14_1.pairTest_map h2.1 hav hq hqs a2.1 a1
  filter_upwards [ht, ae_of_ae_map hmi.aemeasurable (line_facts hk hw i), ae_of_ae_map hmj.aemeasurable (line_facts hk hw j)] with h a b c
  have hav := c.2.1 (lt_of_le_of_lt (Nat.zero_le _) hij)
  exact N14_1.orderedPair_of_test b.1 (b.2.2 (lt_of_le_of_lt hij j.2)) c.1 hav (N14_1.onePocket_of_good c.1 hav) a

end IGBlueprint.Lib.N14_4FinStk
