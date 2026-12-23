import IGBlueprint.Lib.N12_2FinIni
import IGBlueprint.Lib.N10_7FinRok

/-!
# Node 12.2: the connectors of a pass

* `times`: the positions of the cursors of a pass; `conn_mid`, `conn_end`: the connectors are intervals of the bank between them;
* `ready_val`: an active piece is launched where the wall value is positive;
* `launch`: next to a launch of the second pass there are points of the first path which are not on a given set without real interval.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N12_2Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N7_3Fin
open IGBlueprint.Lib.N9_3Fin (Cht pieceOf Rim rim_cases rim_real rim_sub)
open IGBlueprint.Lib.N10_7Fin

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable CurveMeas.sph_borel

variable {p : Pass} {m n : ℕ}

/-- A point of the bank of a side. -/
def bp (s : Side) (x : ℝ) : Sph := realPt (s.sign * x)

theorem bp_cont (s : Side) : Continuous (bp s) :=
  ChartChoice.continuous_realPt.comp (continuous_const.mul continuous_id)

/-- The positions of the cursors. -/
theorem times (hk : ordinary p.k) (hu : p.data.valid) (hR : Regular p) (h0 : (p.cursor m).done = false) :
    ∃ τ : ℕ → ℝ, (∀ n ≤ m, Pos p n (τ n)) ∧ τ 0 = 0 ∧ (∀ i j, i < j → j ≤ m → τ i < τ j) ∧ ∀ n ≤ m, 0 ≤ τ n := by
  have h1 : ∀ n, ∃ t, n ≤ m → Pos p n t := fun n => by
    by_cases h : n ≤ m
    · obtain ⟨t, ht, -⟩ := exists_pos hk hu hR n (nd_le h0 h); exact ⟨t, fun _ => ht⟩
    · exact ⟨0, fun h2 => absurd h2 h⟩
  choose τ hτ using h1
  have h2 : ∀ n < m, τ n < τ (n + 1) := fun n hn => by
    obtain ⟨ζ, x, hs⟩ := exists_step hk hu hR (nd_le h0 (show n + 1 ≤ m from hn))
    obtain ⟨t', h3, h4, -⟩ := pos_succ hk hu hR (hτ n hn.le) hs (nd_le h0 hn.le)
    rw [pos_unique (hτ (n + 1) hn) h3]; exact h4
  refine ⟨τ, hτ, (hτ 0 (Nat.zero_le _)).first rfl, fun i j hij hj => ?_, fun n hn => (hτ n hn).nn⟩
  induction j, hij using Nat.le_induction with
  | base => exact h2 i (by omega)
  | succ j hij ih => exact (ih (by omega)).trans (h2 j (by omega))

/-- A connector which is not the last piece. -/
theorem conn_mid (hk : ordinary p.k) (hu : p.data.valid) (hR : Regular p) (h1 : (p.cursor (n + 1)).done = false)
    (hr : ¬ (p.cursor n).w.ready) {t t' : ℝ} (ht : Pos p n t) (ht' : Pos p (n + 1) t') :
    (p.cursor n).chart '' (pieceOf p.k p.side (p.cursor n)).trace = bp p.side '' Icc t t' := by
  have h0 := not_done_of_succ h1
  have hT := (st_all hk hu hR n h0).1.trav
  obtain ⟨ζ, x, hs⟩ := exists_step hk hu hR h1
  obtain ⟨t'', h3, h4, h5, -⟩ := pos_succ hk hu hR ht hs h0
  obtain rfl := pos_unique ht' h3
  have hE : (p.cursor n).w.sites p.side ∩ p.side.ray ≠ ∅ := by
    obtain ⟨m, hm, hm0, -⟩ := hs.mark
    exact nonempty_iff_ne_empty.1 ⟨m, hm, hm0⟩
  have e : pieceOf p.k p.side (p.cursor n) = linePiece 0 (nextMark (p.cursor n).w p.side) := by
    unfold pieceOf; simp only [hr, ite_false, hE]
  have hfin := hs.fin
  have hpos := (Finset.mem_filter.1 (nextMark_spec hE).1).2
  have h6 := trav_translate hpos
  have hxe : nextMark (p.cursor n).w p.side = x := by
    have h7 := h6.1.tip
    rw [← e, hfin, ← realPt_zero, translate_realPt, zero_add] at h7
    exact (realPt_inj h7).symm
  obtain ⟨g, g1, g2, g3, g4⟩ := order_onto hT
  have hg0 : g 0 = t := by
    have h2 := g1 0 le_rfl
    rw [mul_zero, realPt_zero, ht.tip] at h2
    exact (mul_left_cancel₀ (sign_ne _) (realPt_inj h2)).symm
  have hx0 : 0 < p.side.sign * x := hs.pos
  have hgx : g (p.side.sign * x) = t' := by
    have h2 := g1 _ hx0.le
    rw [sgn, h5] at h2
    exact (mul_left_cancel₀ (sign_ne _) (realPt_inj h2)).symm
  rw [e, h6.2.2, hxe]
  ext q
  constructor
  · rintro ⟨_, ⟨z, ⟨hz0, hzx⟩, rfl⟩, rfl⟩
    refine ⟨g (p.side.sign * z), ⟨?_, ?_⟩, ?_⟩
    · rw [← hg0]; exact g2.monotoneOn (mem_Ici.2 le_rfl) (mem_Ici.2 hz0) hz0
    · rw [← hgx]; exact g2.monotoneOn (mem_Ici.2 hz0) (mem_Ici.2 hx0.le) hzx
    · show realPt _ = _; rw [← g1 _ hz0, sgn]
  · rintro ⟨y, ⟨hy1, hy2⟩, rfl⟩
    obtain ⟨z, hz, rfl⟩ := g4 y (hg0.le.trans hy1)
    refine ⟨realPt (p.side.sign * z), ⟨_, ⟨by rwa [sgn], ?_⟩, rfl⟩, g1 z hz⟩
    rw [sgn]
    by_contra h
    have := g2 (mem_Ici.2 hx0.le) (mem_Ici.2 hz) (not_le.1 h)
    linarith

/-- A connector which is the last piece. -/
theorem conn_end (hk : ordinary p.k) (hu : p.data.valid) (hR : Regular p) (h0 : (p.cursor n).done = false)
    (h1 : (p.cursor (n + 1)).done = true) (hr : ¬ (p.cursor n).w.ready) {t : ℝ} (ht : Pos p n t) :
    (p.cursor n).chart '' (pieceOf p.k p.side (p.cursor n)).trace = insert pole (bp p.side '' Ici t) := by
  have hl := last_of_done hk hu hR h0 h1
  have hT := (st_all hk hu hR n h0).1.trav
  have e : (pieceOf p.k p.side (p.cursor n)).trace = Rim p.side := by
    unfold isLast at hl
    unfold pieceOf
    rw [ite_eq_right hr] at hl ⊢
    rw [ite_eq_left hl, rim_trace]
  obtain ⟨g, g1, g2, g3, g4⟩ := order_onto hT
  have hg0 : g 0 = t := by
    have h2 := g1 0 le_rfl
    rw [mul_zero, realPt_zero, ht.tip] at h2
    exact (mul_left_cancel₀ (sign_ne _) (realPt_inj h2)).symm
  rw [e]
  ext q
  constructor
  · rintro ⟨z, hz, rfl⟩
    rcases rim_beyond hk hu hR h0 ht hz with h2 | ⟨y, hy, h2⟩
    · exact Or.inl h2
    · exact Or.inr ⟨y, hy, h2.symm⟩
  · rintro (rfl | ⟨y, hy, rfl⟩)
    · exact ⟨pole, Or.inr (Or.inl rfl), hT.emb.inf⟩
    · obtain ⟨z, hz, rfl⟩ := g4 y (hg0.le.trans hy)
      exact ⟨realPt (p.side.sign * z), rim_real (by rwa [sgn]), g1 z hz⟩

/-- **An active piece is launched where the wall value is positive.** -/
theorem ready_val (hk : ordinary p.k) (hu : p.data.valid) (hR : Regular p) (h0 : (p.cursor n).done = false)
    (hr : (p.cursor n).w.ready) {t : ℝ} (ht : Pos p n t) : ∃ t' > t, ∀ y ∈ Ioo t t', 0 < p.data.val y := by
  have hS := (st_all hk hu hR n h0).1
  have hT := hS.trav
  have hw := hS.ord
  obtain ⟨S, hS1, h⟩ := hS.hgt
  obtain ⟨g, g1, g2, g3, g4⟩ := order_onto hT
  have hg0 : g 0 = t := by
    have h2 := g1 0 le_rfl
    rw [mul_zero, realPt_zero, ht.tip] at h2
    exact (mul_left_cancel₀ (sign_ne _) (realPt_inj h2)).symm
  obtain ⟨t', ht', hv⟩ := (mem_nhdsGT_iff_exists_Ioo_subset).1 (val_right p.data t)
  have ht' : t < t' := ht'
  obtain ⟨z₀, hz₀, hgz⟩ := g4 ((t + t') / 2) (by linarith)
  have hz₀' : 0 < z₀ := lt_of_le_of_ne hz₀ fun h => by rw [← h, hg0] at hgz; linarith
  set s := p.side
  set w := (p.cursor n).w
  have hne : ∀ᶠ z in 𝓝[>] (0 : ℝ), s.sign * z ∉ S ∪ spots w s := by
    have h1 : ((fun z => s.sign * z) ⁻¹' (S ∪ spots w s : Set ℝ)).Finite :=
      (hS1.union (Finset.finite_toSet _)).preimage fun x _ y _ e => mul_left_cancel₀ (sign_ne s) e
    have h2 : ((fun z => s.sign * z) ⁻¹' (S ∪ spots w s : Set ℝ) \ {0})ᶜ ∈ 𝓝 (0 : ℝ) :=
      (h1.subset sdiff_subset).isClosed.isOpen_compl.mem_nhds fun h => h.2 rfl
    filter_upwards [nhdsWithin_le_nhds h2, self_mem_nhdsWithin] with z hz hz' hm
    exact hz ⟨hm, (show 0 < z from hz').ne'⟩
  have hz1 : ∀ᶠ z in 𝓝[>] (0 : ℝ), z ∈ Ioo 0 z₀ := Ioo_mem_nhdsGT hz₀'
  obtain ⟨z, a1, a2, hz, a3⟩ := ((cum_right_cont hw s 0).and (hne.and hz1)).exists
  have hz : 0 < z := hz
  rw [mem_union, not_or] at a2
  have h5 := heights_cum (k := p.k) hw s (x := s.sign * z) (by rw [sgn]; exact hz) (not_spot a2.2)
  rw [sgn, a1] at h5
  have hno : (p.cursor n).chart (realPt (s.sign * z)) ∉ s.opp.physicalRay := fun hm => by
    have := mem_opp.1 (hT.of_opp (realPt_mem _) hm)
    rw [sgn] at this
    linarith
  have h6 := (h _ a2.1).2.1 hno
  rw [h5] at h6
  have h7 := mul_left_cancel₀ (mul_ne_zero (sign_ne s) (lam_pos hk.1).ne') h6
  have h8 : 0 < seen s p.data (p.cursor n).chart (s.sign * z) := by
    have := N8_1Fin.cum_of_ready hr s
    linarith
  have hgz1 : t < g z := by rw [← hg0]; exact g2 (mem_Ici.2 le_rfl) (mem_Ici.2 hz.le) hz
  have hgz2 : g z < t' := (g2 (mem_Ici.2 hz.le) (mem_Ici.2 hz₀) a3).trans (by rw [hgz]; linarith)
  unfold seen at h8
  split_ifs at h8 with h9
  · rw [g1 z hz.le] at h8
    have e : |(value (realPt (s.sign * g z))).re| = g z := by
      show |((s.sign * g z : ℝ) : ℂ).re| = _
      rw [Complex.ofReal_re, abs_sgn, abs_of_pos (ht.nn.trans_lt hgz1)]
    rw [e, hv ⟨hgz1, hgz2⟩] at h8
    exact ⟨t', ht', fun y hy => by rw [hv hy]; exact h8⟩
  · exact absurd h8 (lt_irrefl _)

end IGBlueprint.Lib.N12_2Fin
