import IGBlueprint.Lib.N11_4ShcDed

/-! # Node 11.4, the walk stroke by stroke: a pass stays on the wall as long as the values are not positive

`follow_next`, `follow`: as in `N11_4ShcDed` (whose proof is used here once more), but for values `≤ 0`, and also from the first point. -/

set_option autoImplicit false
open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Classical

noncomputable section

namespace IGBlueprint.Lib.N11_4Shj
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N7_3Fin
open IGBlueprint.Lib.N9_3Fin (pieceOf piece_facts)
open IGBlueprint.Lib.N10_7Fin
open IGBlueprint.Lib.N12_2Fin (bp bp_cont bp_inj times conn_mid conn_end ready_val)
open IGBlueprint.Lib.N11_4Shc (Stops cum_val)

variable {p : Pass}

/-- **The path goes on along the wall** from a point at which the value is not positive. -/
theorem follow_next (hk : ordinary p.k) (hu : p.data.valid) (hR : Regular p) (hD : Stops p) {ρ : ℝ} (hv : p.data.val ρ ≤ 0)
    (ha : bp p.side ρ ∈ p.arc.trace) : ∃ y > ρ, ∀ z ∈ Icc ρ y, bp p.side z ∈ p.arc.trace := by
  obtain ⟨m, m0, m1⟩ := exists_end hk hu hR
  obtain ⟨τ, t1, -, t3, -⟩ := times hk hu hR m0
  have mem : ∀ {q : Sph}, q ∈ p.arc.trace ↔ ∃ n ≤ m, q ∈ (p.cursor n).chart '' (pieceOf p.k p.side (p.cursor n)).trace := arc_pieces hk hu hR m0 m1
  have notR : ∀ n ≤ m, τ n = ρ → ¬(p.cursor n).w.ready := fun n hn e hr => by
    obtain ⟨t', ht', h5⟩ := ready_val hk hu hR (nd_le m0 hn) hr (t1 n hn)
    obtain ⟨c, hc, h6⟩ := (mem_nhdsGT_iff_exists_Ioo_subset).1 (val_right p.data ρ)
    rw [e] at ht' h5
    obtain ⟨z, hz1, hz2⟩ := exists_between (lt_min (show ρ < c from hc) ht')
    have h7 := h5 z ⟨hz1, hz2.trans_le (min_le_right _ _)⟩
    rw [show p.data.val z = p.data.val ρ from h6 ⟨hz1, hz2.trans_le (min_le_left _ _)⟩] at h7
    linarith
  have conn : ∀ n ≤ m, ¬(p.cursor n).w.ready → τ n ≤ ρ → (n < m → ρ < τ (n + 1)) → ∃ y > ρ, ∀ z ∈ Icc ρ y, bp p.side z ∈ p.arc.trace := by
    intro n hn hr h1 h2
    rcases hn.lt_or_eq with h4 | rfl
    · refine ⟨τ (n + 1), h2 h4, fun z hz => mem.2 ⟨n, hn, ?_⟩⟩
      rw [conn_mid hk hu hR (nd_le m0 (show n + 1 ≤ m from h4)) hr (t1 n hn) (t1 (n + 1) h4)]
      exact ⟨z, ⟨h1.trans hz.1, hz.2⟩, rfl⟩
    · refine ⟨ρ + 1, by linarith, fun z hz => mem.2 ⟨n, hn, ?_⟩⟩
      rw [conn_end hk hu hR m0 m1 hr (t1 n hn)]
      exact Or.inr ⟨z, h1.trans hz.1, rfl⟩
  have at_ : ∀ n ≤ m, τ n = ρ → ∃ y > ρ, ∀ z ∈ Icc ρ y, bp p.side z ∈ p.arc.trace := fun n hn e =>
    conn n hn (notR n hn e) e.le fun h => e ▸ t3 _ _ (Nat.lt_succ_self n) h
  obtain ⟨j, hj, h2⟩ := mem.1 ha
  by_cases hr : (p.cursor j).w.ready
  · have hj0 := nd_le m0 hj
    have hS := (st_all hk hu hR j hj0).1
    have hF := hR j hj0 hr
    have ep : pieceOf p.k p.side (p.cursor j) = (sampleStage (p.k, (p.cursor j).w, (p.cursor j).h)).path := by
      unfold pieceOf; rw [ite_eq_left hr]
    rw [ep] at h2
    obtain ⟨q, hq, e⟩ := h2
    have hc : q ∈ closure half := by
      have := (piece_facts (k := p.k) (s := p.side) (c := p.cursor j) fun h => hR j hj0 h).2.1
      rw [ep] at this; exact this hq
    rcases N7_3.closure_half_cases p.side hc with h3 | h3 | h3 | h3 | h3
    · rw [h3, hS.trav.emb.inf] at e
      exact absurd e.symm (OnePoint.coe_ne_infty _)
    · rw [h3, (t1 j hj).tip] at e
      exact at_ j hj (bp_inj _ e)
    · exact absurd (e ▸ hS.trav.emb.up (h3.elim fun z hz => ⟨z, hz.1, hz.2.symm⟩) : bp p.side ρ ∈ half) (realPt_not_half _)
    · obtain ⟨z, z0, rfl⟩ := h3
      have e1 : (p.cursor j).chart (realPt (p.side.sign * (p.side.sign * z))) = realPt (p.side.sign * ρ) := by rw [sgn]; exact e
      have z0 : 0 < p.side.sign * z := z0
      have h5 := cum_val hk hS z0 e1
      have h6 : realPt z = (sampleStage (p.k, (p.cursor j).w, (p.cursor j).h)).path.finish :=
        hD j hj0 hr ⟨hq, p.side.sign * z, z0, by linarith, by rw [sgn]⟩
      rcases hj.lt_or_eq with h7 | rfl
      · obtain ⟨ζ, x, hs⟩ := exists_step hk hu hR (nd_le m0 (show j + 1 ≤ m from h7))
        obtain ⟨t', h8, -, h9, -⟩ := pos_succ hk hu hR (t1 j hj) hs hj0
        have hfin := hs.fin
        rw [ep, ← h6] at hfin
        rw [← realPt_inj hfin, e] at h9
        refine at_ (j + 1) h7 ?_
        rw [pos_unique (t1 _ h7) h8]
        exact (bp_inj _ h9).symm
      · have h8 := (last_facts hk hS (fun h => hR j hj0 h) (last_of_done hk hu hR m0 m1)).1.fin
        unfold lastCurve at h8
        rw [ite_eq_left hr, ← h6] at h8
        exact absurd h8 (OnePoint.coe_ne_infty _)
    · exact absurd h3 fun h4 => disjoint_left.1 hF.off hq h4
  · rcases hj.lt_or_eq with h4 | rfl
    · rw [conn_mid hk hu hR (nd_le m0 (show j + 1 ≤ m from h4)) hr (t1 j hj) (t1 (j + 1) h4)] at h2
      obtain ⟨y, hy, e⟩ := h2
      obtain rfl := bp_inj _ e
      rcases hy.2.lt_or_eq with h5 | h5
      · exact conn j hj hr hy.1 fun _ => h5
      · exact at_ (j + 1) h4 h5.symm
    · rw [conn_end hk hu hR m0 m1 hr (t1 j hj)] at h2
      rcases h2 with e | ⟨y, hy, e⟩
      · exact absurd e (OnePoint.coe_ne_infty _)
      · obtain rfl := bp_inj _ e
        exact conn j hj hr hy fun h => absurd h (lt_irrefl _)

/-- **The path goes on along the wall** as long as the values are not positive. -/
theorem follow (hk : ordinary p.k) (hu : p.data.valid) (hR : Regular p) (hD : Stops p) {ρ ρ' : ℝ} (h1 : ρ ≤ ρ')
    (hv : ∀ r, ρ ≤ r → r < ρ' → p.data.val r ≤ 0) (ha : bp p.side ρ ∈ p.arc.trace) : ∀ z ∈ Icc ρ ρ', bp p.side z ∈ p.arc.trace := by
  have hc : IsClosed ({r | bp p.side r ∈ p.arc.trace} ∩ Icc ρ ρ') :=
    ((N9_8.isClosed_trace p.arc).preimage (bp_cont _)).inter isClosed_Icc
  refine fun z hz => hc.Icc_subset_of_forall_exists_gt ha (fun x hx y hy => ?_) hz
  obtain ⟨y', h2, h3⟩ := follow_next hk hu hR hD (hv x hx.2.1 hx.2.2) hx.1
  have hy : x < y := hy
  exact ⟨min y y', h3 _ ⟨(lt_min hy h2).le, min_le_right _ _⟩, lt_min hy h2, min_le_left _ _⟩

end IGBlueprint.Lib.N11_4Shj
