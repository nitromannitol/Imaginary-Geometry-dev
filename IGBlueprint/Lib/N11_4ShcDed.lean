import IGBlueprint.Lib.N11_4SglRun
import IGBlueprint.Lib.N12_2FinPas

/-!
# Node 11.4, `BedStep`: the first walk follows the wall where its value is negative

`cum_val`: the weight of the word of a cursor at a point ahead is the value of the wall there, minus `2`. `follow_next`: if the strokes of a pass
stop at their first dead point, and the path is at a point of the wall with a negative value, then it goes on along the wall for a while.
`follow`: so it goes on as long as the values are negative.
-/

set_option autoImplicit false
open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Classical

noncomputable section

namespace IGBlueprint.Lib.N11_4Shc
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N7_3Fin
open IGBlueprint.Lib.N11_4Sdg (dead)
open IGBlueprint.Lib.N9_3Fin (pieceOf piece_facts)
open IGBlueprint.Lib.N10_7Fin
open IGBlueprint.Lib.N12_2Fin (bp bp_cont bp_inj times conn_mid conn_end ready_val)
open IGBlueprint.Lib.N11_4 (trav_ray st_value)

variable {k : ℝ} {t : Side} {w : Wall} {h : HField} {p : Pass}

/-- **The weight ahead of a cursor is the value of the wall.** -/
theorem cum_val {c : Cursor} (hk : ordinary k) (hS : St k t w h c) {r₀ r : ℝ} (h0 : 0 < r₀)
    (he : c.chart (realPt (t.sign * r₀)) = realPt (t.sign * r)) : c.w.cum t r₀ = w.val r - 2 := by
  have ss : ∀ x : ℝ, t.sign * (t.sign * x) = x := fun x => by rw [← mul_assoc, sign_sq, one_mul]
  have hT := hS.trav
  obtain ⟨g, hg, hm⟩ := hT.real
  have hray : ∀ z : ℝ, 0 < z → 0 < t.sign * g (t.sign * z) := fun z hz => by
    have h1 := trav_ray hT (x := t.sign * z) (show 0 < t.sign * (t.sign * z) by rw [ss]; exact hz)
    rw [hg _ (by rw [ss]; exact hz.le)] at h1
    obtain ⟨y, hy, e⟩ := h1
    rw [← realPt_inj e]; exact hy
  have hr : r = t.sign * g (t.sign * r₀) := by
    rw [hg _ (by rw [ss]; exact h0.le)] at he
    rw [realPt_inj he, ss]
  refine st_value hS t h0.le ?_ hk.1
  have cG : ContinuousAt (fun z : ℝ => t.sign * g (t.sign * z)) r₀ := by
    have h1 : Continuous fun z : ℝ => c.chart (realPt (t.sign * z)) :=
      hT.emb.cont.comp_continuous (OnePoint.continuous_coe.comp (Complex.continuous_ofReal.comp (continuous_const.mul continuous_id))) fun z => realPt_mem _
    have h2 : ContinuousAt (fun z : ℝ => realPt (g (t.sign * z))) r₀ :=
      h1.continuousAt.congr (Filter.eventually_of_mem (Ioi_mem_nhds h0) fun z (hz : 0 < z) => hg _ (by rw [ss]; exact hz.le))
    have h3 : IsOpenEmbedding (fun x : ℂ => (x : Sph)) := OnePoint.isOpenEmbedding_coe
    have h4 : ContinuousAt (fun z : ℝ => ((g (t.sign * z) : ℝ) : ℂ)) r₀ := h3.isInducing.continuousAt_iff.2 h2
    have h5 : ContinuousAt (fun z : ℝ => g (t.sign * z)) r₀ := by
      have := Complex.continuous_re.continuousAt.comp h4
      exact this
    exact continuousAt_const.mul h5
  have up : ∀ z, r₀ < z → r < t.sign * g (t.sign * z) := fun z hz => by
    rw [hr]
    cases t
    · simp only [Side.sign] at *
      have := hm (show 0 ≤ (-1:ℝ) * (-1 * z) by linarith) (show 0 ≤ (-1:ℝ) * (-1 * r₀) by linarith) (by linarith)
      linarith
    · simp only [Side.sign] at *
      have := hm (show 0 ≤ (1:ℝ) * (1 * r₀) by linarith) (show 0 ≤ (1:ℝ) * (1 * z) by linarith) (by linarith)
      linarith
  have cG' : Tendsto (fun z : ℝ => t.sign * g (t.sign * z)) (𝓝 r₀) (𝓝 r) := by rw [hr]; exact cG
  have T : Tendsto (fun z : ℝ => t.sign * g (t.sign * z)) (𝓝[>] r₀) (𝓝[>] r) :=
    tendsto_nhdsWithin_iff.2 ⟨cG'.mono_left nhdsWithin_le_nhds, eventually_mem_nhdsWithin.mono fun z hz => up z hz⟩
  filter_upwards [T.eventually (val_right w r), self_mem_nhdsWithin] with z hz (hzr : r₀ < z)
  have z0 : 0 < z := h0.trans hzr
  have hzs : t.sign * z ∈ t.ray := by show 0 < t.sign * (t.sign * z); rw [ss]; exact z0
  have e : c.chart (realPt (t.sign * z)) = realPt (g (t.sign * z)) := hg _ (by rw [ss]; exact z0.le)
  have hopp : c.chart (realPt (t.sign * z)) ∉ t.opp.physicalRay := by
    rw [e]
    rintro ⟨y, hy, e'⟩
    have h2 : 0 < t.opp.sign * y := hy
    rw [realPt_inj e', sign_opp] at h2
    linarith [hray z z0]
  refine ⟨fun hh => absurd hh hopp, fun _ => ?_⟩
  have hnear : near t c.chart (t.sign * z) :=
    Filter.eventually_of_mem ((isOpen_lt continuous_const (continuous_const.mul continuous_id)).mem_nhds hzs) fun x hx => trav_ray hT hx
  have ha : |g (t.sign * z)| = t.sign * g (t.sign * z) := by
    have h1 : |t.sign| = 1 := by cases t <;> simp [Side.sign]
    rw [← abs_of_pos (hray z z0), abs_mul, h1, one_mul]
  have hv : value (realPt (g (t.sign * z))) = ((g (t.sign * z) : ℝ) : ℂ) := rfl
  have hseen : seen t w c.chart (t.sign * z) = w.val r := by
    unfold seen
    rw [ite_eq_left hnear, e, hv, Complex.ofReal_re, ha]
    exact hz
  rw [hseen]; ring

/-- The strokes stop at their first dead point. -/
def Stops (p : Pass) : Prop := ∀ n, (p.cursor n).done = false → (p.cursor n).w.ready →
  (sampleStage (p.k, (p.cursor n).w, (p.cursor n).h)).path.trace ∩ dead p.side (p.cursor n).w ⊆ {(sampleStage (p.k, (p.cursor n).w, (p.cursor n).h)).path.finish}

/-- **The path goes on along the wall** from a point with a negative value. -/
theorem follow_next (hk : ordinary p.k) (hu : p.data.valid) (hR : Regular p) (hD : Stops p) {ρ : ℝ} (h0 : 0 < ρ) (hv : p.data.val ρ < 0)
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

/-- **The path goes on along the wall** as long as the values are negative. -/
theorem follow (hk : ordinary p.k) (hu : p.data.valid) (hR : Regular p) (hD : Stops p) {ρ ρ' : ℝ} (h0 : 0 < ρ) (h1 : ρ ≤ ρ')
    (hv : ∀ r ∈ Icc ρ ρ', p.data.val r < 0) (ha : bp p.side ρ ∈ p.arc.trace) : bp p.side ρ' ∈ p.arc.trace := by
  have hc : IsClosed ({r | bp p.side r ∈ p.arc.trace} ∩ Icc ρ ρ') :=
    ((N9_8.isClosed_trace p.arc).preimage (bp_cont _)).inter isClosed_Icc
  refine hc.Icc_subset_of_forall_exists_gt ha (fun x hx y hy => ?_) ⟨h1, le_rfl⟩
  obtain ⟨y', h2, h3⟩ := follow_next hk hu hR hD (h0.trans_le hx.2.1) (hv x ⟨hx.2.1, hx.2.2.le⟩) hx.1
  have hy : x < y := hy
  exact ⟨min y y', h3 _ ⟨(lt_min hy h2).le, min_le_right _ _⟩, lt_min hy h2, min_le_left _ _⟩

end IGBlueprint.Lib.N11_4Shc

end
