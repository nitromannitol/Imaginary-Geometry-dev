import IGBlueprint.Lib.N14_4FinStkCht
import IGBlueprint.Lib.N14_4FinStkWkc
import IGBlueprint.Lib.N14_4FinStkEnd

/-!
# Node 14.4, step 5: an inner line given its two neighbours

In the fibre of the left neighbour `c`, the two next lines, read in the right pocket of `c`, are two flow lines of one field with the
separating height `2λ`; node 5.3 is applied to them there. The kernel is measurable by `inner_meas`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology

namespace IGBlueprint.Lib.N14_4FinStk
open IGBlueprint IGBlueprint.Lib.N14_4 IGBlueprint.Lib.N14_1FinTst

variable {k : ℝ} {w : Word} {n : ℕ}

theorem given_congr_ae {Ω X Y : Type} [MeasurableSpace Ω] [MeasurableSpace X] [MeasurableSpace Y] {P : Measure Ω} {F F' : Ω → X}
    {G G' : Ω → Y} {K : X → Measure Y} (h : Given P F G K) (e : F =ᵐ[P] F') (e' : G =ᵐ[P] G') : Given P F' G' K := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  have hm : P.map F' = P.map F := Measure.map_congr e.symm
  refine ⟨h1.congr e, h2.congr e', hm ▸ h3, hm ▸ h4, fun A B hA hB => ?_⟩
  have a : P {ω | F' ω ∈ A ∧ G' ω ∈ B} = P {ω | F ω ∈ A ∧ G ω ∈ B} := measure_congr (by
    filter_upwards [e, e'] with ω x y
    show (F' ω ∈ A ∧ G' ω ∈ B) = (F ω ∈ A ∧ G ω ∈ B)
    rw [x, y])
  have b : F' ⁻¹' A =ᵐ[P] F ⁻¹' A := e.mono fun ω x => by
    show (F' ω ∈ A) = (F ω ∈ A)
    rw [x]
  rw [a, h5 A B hA hB, Measure.restrict_congr_set b]
  exact lintegral_congr_ae (ae_restrict_of_ae (e.mono fun ω x => by simp only [x]))

theorem pathOf_congr {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {v : Word} {H : Ω → HField} {c c' : Ω → Curve}
    (h : PathOf k v P H c) (e : c =ᵐ[P] c') : PathOf k v P H c' := by
  have e' : (fun ω => (c ω, H ω)) =ᵐ[P] fun ω => (c' ω, H ω) := e.mono fun ω x => by simp only [x]
  exact ⟨h.1.congr e', (Measure.map_congr e'.symm).trans h.2⟩

theorem mark_left (v : Word) (j : Fin v.left.length) : v.xL j ∈ v.marks := by
  unfold Word.marks InteractingSLE.forceJumpSet; simp

/-- The two words read in the right pocket differ by the height `2λ`. -/
theorem diff_read {p : Pocket} (hs : p.side = .right) {i r : Fin n} (hir : i.val + 1 = r.val) {v v' : Word}
    (h : p.readsWord (w.stack i) v 0) (h' : p.readsWord (w.stack r) v' 2) : DiffBy k (2 * lam k) v v' := by
  intro x hx
  have hv : x ∉ v.marks := fun a => hx (.inl a)
  have hv' : x ∉ v'.marks := fun a => hx (.inr a)
  have hc : ∀ t, 0 ≤ t → v.cum .right t = v'.cum .right t + 2 := by
    have hpos : ∀ t, 0 < t → v.cum .right t = v'.cum .right t + 2 := fun t ht => by
      have h1 := h.2.2 t (by rw [hs]; show 0 < 1 * t; linarith)
      have h2 := h'.2.2 t (by rw [hs]; show 0 < 1 * t; linarith)
      rw [hs, abs_of_pos ht] at h1 h2
      rw [h1, h2, Pocket.read, Pocket.read, hs]
      unfold Word.stack
      rw [N14_1.cum_more' _ _ _ _ (abs_nonneg _), N14_1.cum_more' _ _ _ _ (abs_nonneg _)]
      have e : n - 1 - i.val = (n - 1 - r.val) + 1 := by have := r.2; omega
      show 2 * ((n - 1 - i.val : ℕ) : ℝ) + _ = 2 * ((n - 1 - r.val : ℕ) : ℝ) + _ + 2
      rw [e]; push_cast; ring
    intro t ht
    rcases ht.lt_or_eq with ht | rfl
    · exact hpos t ht
    · obtain ⟨t, ⟨h1, h2⟩, h3⟩ := (((N5_3.eventually_cum v .right 0).and (N5_3.eventually_cum v' .right 0)).and self_mem_nhdsWithin).exists
      rw [← h1, ← h2]; exact hpos t h3
  rcases lt_or_ge x 0 with h0 | h0
  · rw [N5_3.heights_left h.1 k h0 fun j e => hv (e ▸ mark_left _ j), N5_3.heights_left h'.1 k h0 fun j e => hv' (e ▸ mark_left _ j)]
    have h1 := h.2.1 |x| (abs_nonneg _)
    have h2 := h'.2.1 |x| (abs_nonneg _)
    rw [hs] at h1 h2
    change v.cum .left |x| = 0 at h1; change v'.cum .left |x| = 2 at h2
    rw [h1, h2]; ring
  · rw [N5_3.heights_right h.1 k h0, N5_3.heights_right h'.1 k h0, hc x h0]; ring

/-- The conditional law of the middle line in the fibre of the left one. -/
theorem inner_fib (hk : ordinary k) (h4 : k < 4) (hw : w.legal) {l i r : Fin n} (hl : l.val + 1 = i.val) (hr : i.val + 1 = r.val) :
    ∀ᵐ c ∂(fld k w n).map (fun h => stk k w n h l),
      Given (fib k w n l c) (fun h => stk k w n h r) (fun h => stk k w n h i) fun z => shoreLaw k w c z false false := by
  have hli : l < i := by rw [Fin.lt_def]; omega
  have hlr : l < r := by rw [Fin.lt_def]; omega
  have mi := stk_meas hk.1 hw.1 n i
  have mr := stk_meas hk.1 hw.1 n r
  filter_upwards [reads_right hk h4 hw hli, reads_right hk h4 hw hlr, line_facts hk hw l, fib_self hk.1 hw.1 l,
    fld_fib hk.1 hw.1 (orderAll hk h4 w hw n l r hlr)] with c r1 r2 hc hself hord
  have e1 : 2 * ((i.val : ℝ) - l.val) - 2 = 0 := by rw [← hl]; push_cast; ring
  have e2 : 2 * ((r.val : ℝ) - l.val) - 2 = 2 := by rw [← hr, ← hl]; push_cast; ring
  rw [e1] at r1; rw [e2] at r2
  have hP : IsProbabilityMeasure (fib k w n l c) := by unfold fib; infer_instance
  have av := hc.2.2 (by have := r.2; omega)
  obtain ⟨q, hq, qs, -⟩ := N14_1.exists_side_pocket hc.1.1 hc.1.2.1 hc.1.2.2.1 hc.1.2.2.2.1 .right av
  have B := btw_pocket hc.1 av hq qs
  obtain ⟨v, hv, a1, a2, -, a4, a5⟩ := branch_facts hk hw (by norm_num) r1 hc.1 av hq qs
  obtain ⟨v', hv', b1, b2, -, b4, b5⟩ := branch_facts hk hw (by norm_num) r2 hc.1 av hq qs
  have key : ∀ m, (∀ᵐ h ∂fib k w n l c, N4_5I.Good (q.branch (stk k w n h m)) ∧ (q.branch (stk k w n h m)).map q.chart = stk k w n h m) →
      (fun h => q.branch (stk k w n h m)) =ᵐ[fib k w n l c] fun h => N14_4FinPr.rd q.chart (stk k w n h m) := fun m hm =>
    hm.mono fun h x => by
      have := rd_put B.emb B.zero x.1.2.2.2.1
      rw [mapOnTrace_apply x.1.2.2.2.1, x.2] at this
      exact this.symm
  have k1 := key i a5
  have k2 := key r b5
  have hlam := N14_1.lam_pos' hk.1
  have hfs : ∀ h, q.inPocket k (fs k h r) = shift (q.inPocket k (fs k h i)) (-(2 * lam k)) := fun h => by
    rw [← N14_1.inPocket_shift hq, fs_shift k h i r]
    congr 2; rw [← hr]; push_cast; ring
  simp only [hfs] at b2
  obtain ⟨K, hK, hR⟩ := (N5_3Fin.n5_3 (fib k w n l c) hP k (2 * lam k) hk (by linarith) v v' hv hv' (diff_read qs hr a1 b1)
    (fun h => absurd h h4.ne) (fun h => q.inPocket k (fs k h i)) (fun h => N14_4FinPr.rd q.chart (stk k w n h i))
    (fun h => N14_4FinPr.rd q.chart (stk k w n h r)) (pathOf_congr a2 k1) (pathOf_congr b2 k2)).2
  have hz : 2 * lam k / lam k - 2 = 0 := by field_simp; ring
  rw [hz] at hR
  have g1 := N14_1.given_fst hK
  have mrd := rd_meas B.emb
  -- the law of the right one of the two
  have hlaw : (fib k w n l c).map (fun h => N14_4FinPr.rd q.chart (stk k w n h r)) = chordal k v' := by
    rw [← Measure.map_congr k2]; exact b4.2
  have hoff : ∀ᵐ x ∂chordal k v', N4_5I.Good x ∧ Disjoint x.realTrace Side.left.ray := by
    refine (N4_5I.C3a k _ hk (N5_2.ready_of_legal hv') hv').and (N14_1.ae_avoid_full hk hv' .left fun r hr => ?_)
    have := b1.2.1 r hr
    rw [qs] at this
    rw [show Side.left = Side.right.opp from rfl, this]; norm_num
  have g2 := N14_1.given_kernel_congr g1 (K' := fun y => shoreLaw k ⟨[], []⟩ (alongRay .left) y true false) (by
    rw [hlaw] at hR ⊢
    filter_upwards [hR, hoff] with y y1 y2
    refine N14_1.holder_eq_shoreLaw hk.1 N14_4FinPr.nil_ordered y2.1 y2.2 (holder_congr (fun r hr => ?_) y1.1)
    have := a1.2.1 r hr
    rw [qs] at this
    rw [show Side.left = Side.right.opp from rfl, this, N14_1.cum_more' _ _ _ _ hr]
    simp [Side.select, Side.opp, N14_1.cum_list', Word.atSide])
  have mput := put_meas B.emb
  have g3 := given_transform (mrd.comp mr) (mrd.comp mi) g2 (A := mapOnTrace (closure half) q.chart) (B := N14_4FinPr.rd q.chart)
    (C := mapOnTrace (closure half) q.chart) mput mput (by
      filter_upwards [k2, b5] with h x y
      show N14_4FinPr.rd q.chart (mapOnTrace _ _ (N14_4FinPr.rd q.chart (stk k w n h r))) = N14_4FinPr.rd q.chart (stk k w n h r)
      rw [← x]
      exact rd_put B.emb B.zero y.1.2.2.2.1)
  have back : ∀ m, (∀ᵐ h ∂fib k w n l c, N4_5I.Good (q.branch (stk k w n h m)) ∧ (q.branch (stk k w n h m)).map q.chart = stk k w n h m) →
      (mapOnTrace (closure half) q.chart ∘ fun h => N14_4FinPr.rd q.chart (stk k w n h m)) =ᵐ[fib k w n l c] fun h => stk k w n h m := fun m hm => by
    filter_upwards [key m hm, hm] with h x y
    show mapOnTrace _ _ (N14_4FinPr.rd q.chart (stk k w n h m)) = _
    rw [← x, mapOnTrace_apply y.1.2.2.2.1, y.2]
  refine N14_1.given_kernel_congr (given_congr_ae g3 (back r b5) (back i a5)) ?_
  refine AeFactor.ae_map_of_ae mr ?_
  rw [← hlaw] at hoff
  filter_upwards [ae_of_ae_map (mrd.comp mr).aemeasurable hoff, hself, hord, k2, b5] with h x1 x2 x3 x4 x5
  rw [x2] at x3
  change N4_5I.Good (N14_4FinPr.rd q.chart (stk k w n h r)) ∧ _ at x1
  refine law_between hk.1 B x3 ⟨⟨x1.1.2.1, x1.1.2.2.1, x1.1.2.2.2.1⟩, x1.1.1, ?_⟩ (by rw [← x4]; exact x5.2) w
  refine disjoint_left.2 fun p hp ht => ?_
  obtain ⟨t, ht, e⟩ := ht
  have hm : t ∈ (N14_4FinPr.rd q.chart (stk k w n h r)).realTrace := by
    show realPt t ∈ (N14_4FinPr.rd q.chart (stk k w n h r)).trace
    rw [e]; exact N14_1.openTrace_subset_trace _ hp
  exact disjoint_left.1 x1.2 hm ht

/-- **An inner line given its two neighbours.** -/
theorem inner (hk : ordinary k) (h4 : k < 4) : Inner k := by
  intro w hw n l i r hl hr
  have := isProb k w n
  refine given_of_fib (K := fun x : Curve × Curve => shoreLaw k w x.1 x.2 false false) (stk_meas hk.1 hw.1 n l) (stk_meas hk.1 hw.1 n r)
    (stk_meas hk.1 hw.1 n i) ?_ (inner_fib hk h4 hw hl hr)
  refine inner_meas hk (stk_meas hk.1 hw.1 n i) (stk_meas hk.1 hw.1 n l) (stk_meas hk.1 hw.1 n r) ?_ w
  filter_upwards [orderAll hk h4 w hw n l i (by rw [Fin.lt_def]; omega), orderAll hk h4 w hw n i r (by rw [Fin.lt_def]; omega)] with h a b
  exact trip_of a b

end IGBlueprint.Lib.N14_4FinStk
