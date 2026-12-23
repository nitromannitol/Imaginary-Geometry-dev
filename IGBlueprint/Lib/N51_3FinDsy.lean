import IGBlueprint.Lib.N51_3FinPsn
import IGBlueprint.Lib.N51_3FinPps

/-!
# Node 51.3: the positions of the cells are dense

`cut_of_pop`: the cut to an interior point which is swallowed between the times `q` and `r` of a boundary branch is a beginning of this branch and
ends between these times. `grown_of`: a cut grows along the boundary branches. `Rd.dense`: the positions are dense.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
open scoped Classical

namespace IGBlueprint.Lib.N51_3Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N1_1 (Lc Lc_part Lc_nonneg part_part part_zero_one part_run)
open IGBlueprint.Lib.N36_2Fin (Past isClosed_past past_mono Ends)
open IGBlueprint.Lib.N49_3Fin (trace_prefix isOpen_off)
open IGBlueprint.Lib.StrongMarkov (prefix_trans prefix_part prefix_self_part)
open IGBlueprint.Lib.N51_1Fin.Tre (Av av_time av_iff trace_past Cut mem_atPoint strict_part)

local notation "I" => unitInterval

variable {S : Set Sph} {B : Sph → Curve} {e : BoundaryList} {Z : Curve} {v : Curve → ℝ}

/-- **The cut at a swallowed point.** -/
theorem cut_of_pop (h : BTree S B) (i : Lab S) {c P : Curve} {z : ℂ} (hc : Cut c P z)
    (hs : (B i).toSplit half i (pt z) = c.toSplit half i (pt z)) {q r : ℝ} (hq : 0 ≤ q) (hqr : q ≤ r) (hr : r < 1) {W E : Set Sph}
    (w1 : W ⊆ half \ Past (B i) q) (w2 : IsPreconnected W) (w3 : (i : Sph) ∈ closure W) (hzW : pt z ∈ W) (hE : IsCompact E) (hEs : E ⊆ half)
    (hz : pt z ∉ Past (B i) r) (hcc : connectedComponentIn (half \ Past (B i) r) (pt z) ⊆ E) : ∃ σ ∈ Icc q r, P = (B i).part 0 σ := by
  have hi := h.sub i.2.1
  have hR := h.runs i i.2.1 i.2.2
  have hqI : q ∈ I := ⟨hq, hqr.trans hr.le⟩
  have hrI : r ∈ I := ⟨hq.trans hqr, hr.le⟩
  have nof : ∀ x ∈ frontier half, x ∉ half := fun x hx => by rw [N36_2Fin.isOpen_half.frontier_eq] at hx; exact hx.2
  have free : ∀ t ∈ Ico (0:ℝ) 1, (i : Sph) ∉ Past (B i) t := by
    rintro t ht ⟨s, hs, e'⟩
    exact absurd (hR.1.2 s ⟨hs.1, hs.2.trans ht.2.le⟩ e') (hs.2.trans_lt ht.2).ne
  obtain ⟨h1, h2⟩ := N36_2Fin.split_facts (B i) i (pt z)
  obtain ⟨g1, g2⟩ := N36_2Fin.split_facts c i (pt z)
  set τ := sSup (insert 0 {t ∈ I | availableTogether half i (pt z) (B i) t}) with hτ
  set τ' := sSup (insert 0 {t ∈ I | availableTogether half i (pt z) c t}) with hτ'
  have hs' : (B i).part 0 τ = c.part 0 τ' := hs
  -- the point is separated from the target between these times
  have aq : Av i (pt z) ((B i).part 0 q) := by
    refine av_of_conn (W := W) ?_ ?_ ?_ w2 ⟨_, hzW⟩ w3 (subset_closure hzW)
    · rw [trace_past _ hqI]; exact free q ⟨hq, hqr.trans_lt hr⟩
    · rw [trace_past _ hqI]; exact (w1 hzW).2
    · rw [trace_past _ hqI]; exact w1
  have hqτ : q ≤ τ := h2 q hqI (av_time.2 aq)
  have hτr : τ ≤ r := by
    by_contra! hlt
    obtain ⟨t, ht, hrt⟩ := exists_lt_of_lt_csSup ⟨0, mem_insert _ _⟩ hlt
    rcases ht with rfl | ⟨htI, hta⟩
    · exact absurd hrt (not_lt.2 hrI.1)
    · have h3 : Av i (pt z) ((B i).part 0 r) := av_mono (by rw [trace_past _ hrI, trace_past _ htI]; exact past_mono _ hrt.le) (av_time.1 hta)
      have h4 := ((av_iff hc.hq (by rw [trace_past _ hrI]; exact hz)).1 h3).2
      unfold Curve.atPoint at h4
      rw [trace_past _ hrI] at h4
      exact nof _ hi (hEs (hE.isClosed.closure_subset_iff.2 hcc h4))
  have hτ1 : τ < 1 := hτr.trans_lt hr
  have hno : ¬ Av i (pt z) ((B i).part 0 τ) := fun ha => by
    obtain ⟨t, ht, a⟩ := av_open2 (frontier_subset_closure hi) (subset_closure ⟨z, hc.hq, rfl⟩) ⟨h1.1, hτ1⟩ ha
    exact absurd (h2 t ⟨h1.1.trans ht.1.le, ht.2⟩ (av_time.2 a)) (not_le.2 ht.1)
  refine ⟨τ, ⟨hqτ, hτr⟩, ?_⟩
  obtain ⟨a, ha, hP⟩ := hc.pre
  have hcL : 0 < Lc c := hc.len.trans_le (len_le hc.pre)
  rcases lt_trichotomy a τ' with h3 | h3 | h3
  · -- the target is available after the cut
    exfalso
    obtain ⟨t, ht, hat⟩ := exists_lt_of_lt_csSup ⟨0, mem_insert _ _⟩ h3
    rcases ht with rfl | ⟨htI, hta⟩
    · exact absurd hat (not_lt.2 ha.1)
    · exact absurd (hc.time hi ha hP htI (av_time.1 hta)) (not_le.2 hat)
  · rw [hs', ← h3, hP]
  · -- the cell is closed before the cut
    exfalso
    set C := (B i).part 0 τ with hC
    have hCP : C.StrictPrefix P := by rw [hs', ← hP]; exact part_lt hcL g1.1 h3 ha.2
    have hCt : C.trace = Past (B i) τ := trace_past _ h1
    have hzC : pt z ∉ C.trace := fun h' => hz (past_mono _ hτr (hCt ▸ h'))
    obtain ⟨x, ⟨hx, -⟩, hxV⟩ := hc.yes C hCP
    obtain ⟨W', w1', w2', w3', w4'⟩ := hR.2 τ ⟨h1.1, hτ1⟩
    have hVE : C.atPoint z ⊆ E := by
      refine Subset.trans ?_ hcc
      refine isPreconnected_connectedComponentIn.subset_connectedComponentIn (mem_atPoint hc.hq hzC) fun y hy => ?_
      refine ⟨(connectedComponentIn_subset _ _ hy).1, ?_⟩
      rintro ⟨s, hs1, rfl⟩
      rcases le_total s τ with h4 | h4
      · exact (connectedComponentIn_subset _ _ hy).2 (by rw [hCt]; exact ⟨s, ⟨hs1.1, h4⟩, rfl⟩)
      · obtain ⟨y', hy', hyW⟩ := mem_closure_iff.1 (w4' s ⟨h4, hs1.2.trans hr.le⟩) _ (N51_1Fin.Tre.atPoint_open) hy
        have h5 : W' ⊆ C.atPoint z := by
          have h6 := w2'.subset_connectedComponentIn hyW (hCt ▸ w1')
          have h7 : connectedComponentIn (half \ C.trace) y' = C.atPoint z := (connectedComponentIn_eq hy').symm
          rwa [h7] at h6
        exact hno ((av_iff hc.hq hzC).2 ⟨by rw [hCt]; exact free τ ⟨h1.1, hτ1⟩, closure_mono h5 w3'⟩)
    exact nof x hx (hEs (hE.isClosed.closure_subset_iff.2 hVE hxV))

/-- **A cut grows along the boundary branches.** -/
theorem grown_of (h : Rd S B e Z v) (hg : e.good) {c P : Curve} {z : ℂ} (hc : Cut c P z)
    (hs : ∀ n, (B (e n)).toSplit half (e n) (pt z) = c.toSplit half (e n) (pt z)) : Grown S B P := by
  refine ⟨hc.len, fun t ht => ?_⟩
  obtain ⟨n, h1, h2⟩ := hc.reads (T := fun n => B (e n)) hg hs (strict_part hc.len ht)
  have hn : e n ∈ S := h.he ▸ mem_range_self n
  refine ⟨⟨e n, hn, fun e' => h1.1 ?_⟩, h2⟩
  simp only [e'] at h2 ⊢
  rw [h.zero (e' ▸ hn)] at h2
  rw [← prefix_const h2]
  exact ⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩

/-- **The positions are dense.** -/
theorem Rd.dense (h : Rd S B e Z v) (hg : e.good) (hpop : ∀ i : Lab S, Pops (B i) i) {c P : ℕ → Curve} {z : ℕ → ℂ}
    (hz : ∀ O : Set Sph, IsOpen O → O.Nonempty → O ⊆ half → ∃ n, pt (z n) ∈ O ∧ ∀ i : Lab S, pt (z n) ∉ (B i).trace)
    (hc : ∀ n, Cut (c n) (P n) (z n))
    (hs : ∀ n m, (B (e m)).toSplit half (e m) (pt (z n)) = (c n).toSplit half (e m) (pt (z n))) :
    closure (range fun n => ps S B v (P n)) = I := by
  have hG : ∀ n, Grown S B (P n) := fun n => grown_of h hg (hc n) (hs n)
  refine Subset.antisymm (closure_minimal ?_ isClosed_Icc) fun t ht => ?_
  · rintro _ ⟨n, rfl⟩; exact (h.place (hG n)).1
  rw [Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨a, b, ha, hab, hb, ha', hb'⟩ : ∃ a b : ℝ, 0 ≤ a ∧ a < b ∧ b ≤ 1 ∧ t - ε < a ∧ b < t + ε := by
    rcases le_or_gt t (1/2) with h1 | h1
    · refine ⟨t, min (t + ε/2) 1, ht.1, lt_min (by linarith) (by linarith), min_le_right _ _, by linarith, (min_le_left _ _).trans_lt (by linarith)⟩
    · refine ⟨max (t - ε/2) 0, t, le_max_right _ _, max_lt (by linarith) (by linarith), ht.2, lt_of_lt_of_le (by linarith) (le_max_left _ _), by linarith⟩
  have hden : ∀ s s' : ℝ, 0 ≤ s → s < s' → s' ≤ 1 → ∃ A, Evt S B A ∧ v A ∈ Ioo s s' := by
    intro s s' h1 h2 h3
    have h4 : (s + s') / 2 ∈ closure (v '' BoundaryTree.events fun n => B (e n)) := by rw [h.tour.2.2.2.1]; exact ⟨by linarith, by linarith⟩
    obtain ⟨_, h5, A, hA, rfl⟩ := mem_closure_iff_nhds.1 h4 _ (Ioo_mem_nhds (a := s) (b := s') (by linarith) (by linarith))
    exact ⟨A, h.events.1 hA, h5⟩
  obtain ⟨A, hA, hA1, hA2⟩ := hden a ((a + b) / 2) ha (by linarith) (by linarith)
  obtain ⟨A', hA', hA1', hA2'⟩ := hden ((a + b) / 2) b (by linarith) (by linarith) hb
  obtain ⟨i, hi⟩ := hA.2
  obtain ⟨k, hk⟩ := hA'.2
  set T := h.tree.twig h.hp with hT
  have hL := h.tree.len' k
  obtain ⟨r, r0, r1, r2⟩ := Twig.piece (T := T) (A := (i, Lc A)) (B := (k, Lc A')) ⟨Lc_nonneg A, len_le hi⟩ ⟨Lc_nonneg A', len_le hk⟩
    ((h.iff hA hA' hi hk).1 (hA2.trans hA1'))
  simp only at r1 r2
  have hbL : Lc A' ≤ Lc (B k) := len_le hk
  -- the events of the branch after the length `r` come after `A`
  have late : ∀ u ∈ Icc (0:ℝ) 1, r < u * Lc (B k) → (B k).run u ∈ half → Evt S B ((B k).part 0 u) ∧ v A ≤ v ((B k).part 0 u) := by
    intro u hu hu' hh
    have hE : Evt S B ((B k).part 0 u) := ⟨by rw [part_fin _ hu]; exact hh, k, prefix_self_part hu⟩
    refine ⟨hE, not_lt.1 fun h3 => r2 ?_⟩
    have h4 := (h.iff hE hA (prefix_self_part hu) hi).1 h3
    rw [Lc_part _ hu] at h4
    exact T.lt_trans ((T.lt_same (hu'.le.trans (mul_le_of_le_one_left hL.le hu.2))).2 hu') h4
  obtain ⟨q, r', hq, hqr, hr', O, E, hO, hOn, ⟨W, w1, w2, w3, w4⟩, hE, hEs, hkey⟩ := hpop k (r / Lc (B k)) (Lc A' / Lc (B k))
    (div_nonneg r0 hL.le) (div_lt_div_of_pos_right r1 hL) ((div_le_one hL).2 hbL)
  obtain ⟨n, hn, hnt⟩ := hz O hO hOn fun x hx => (w1 (w4 hx)).1
  have hq0 : 0 ≤ q := (div_nonneg r0 hL.le).trans hq.le
  have hr1 : r' < 1 := hr'.trans_le ((div_le_one hL).2 hbL)
  have hzr : pt (z n) ∉ Past (B k) r' := fun ⟨s, hs1, e'⟩ => hnt k ⟨s, ⟨hs1.1, hs1.2.trans hr1.le⟩, e'⟩
  obtain ⟨m, hm⟩ : (k : Sph) ∈ range e := h.he ▸ k.2.1
  obtain ⟨σ, hσ, hPσ⟩ := cut_of_pop h.tree k (hc n) (by have := hs n m; rwa [hm] at this) hq0 hqr hr1 w1 w2 w3 (w4 hn) hE hEs hzr (hkey _ hn hzr)
  have hσI : σ ∈ I := ⟨hq0.trans hσ.1, hσ.2.trans hr1.le⟩
  have hPA : (P n).StrictPrefix A' := by
    rw [hPσ]
    refine (strict_len hL (prefix_self_part hσI) hk).2 ?_
    rw [Lc_part _ hσI]
    exact (lt_div_iff₀ hL).1 (hσ.2.trans_lt hr')
  refine ⟨_, mem_range_self n, ?_⟩
  have low : v A ≤ ps S B v (P n) := by
    obtain ⟨u, hu, hu1, -⟩ := h.tree.fresh k k.2.1 k.2.2 (r / Lc (B k)) σ (div_nonneg r0 hL.le) (hq.trans_le hσ.1) hσI.2
    have huI : u ∈ I := ⟨(div_nonneg r0 hL.le).trans hu.1.le, hu.2.le.trans hσI.2⟩
    obtain ⟨h5, h6⟩ := late u huI ((div_lt_iff₀ hL).1 hu.1) hu1
    exact h6.trans (h.le_ps ⟨h5, by rw [hPσ]; exact part_lt hL huI.1 hu.2 hσI.2⟩)
  have up : ps S B v (P n) ≤ v A' := h.ps_le (hG n) fun X hX => by
    refine (h.mono hX.1 hA' ⟨prefix_trans hX.2.1 hPA.1, fun e' => hPA.2 ?_⟩).le
    exact N51_1Fin.Tre.prefix_antisymm (hc n).len hPA.1 (e' ▸ hX.2.1)
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

end IGBlueprint.Lib.N51_3Fin
