import IGBlueprint.Lib.N72_7FinKfbDefs
import IGBlueprint.Lib.N72_7FinFljAsm
import IGBlueprint.Lib.N72_7FinFloChr
import IGBlueprint.Lib.N72_3FinCfgOne

/-!
# Node 72.7, `FlankB`: from the band to the path

`bfo_of_root`: the clauses of `Bfo` from the band from the root. `apart_of`: `Nib.apart`. `gap_left`: as long as `1 + q` is not visited, an arc `[e, q)` of the circle is free.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N72_7Fin.Kfb

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N72_3Fin
open IGBlueprint.Lib.N47_2Fin (Whole)
open IGBlueprint.Lib.N23_1 (radialCoverTip radialCoverTip_exp)
open IGBlueprint.Lib.N23_1Fin (AllGen)
open IGBlueprint.Lib.N72_3Fin.Roo (cv root_cv)
open IGBlueprint.Lib.N72_7Fin.Flk (Free New tip_cv)
open IGBlueprint.Lib.N72_7Fin.Kfl (Later)

variable {K : ℝ} {e : Prop} {r : Radial} {Y : Curve} {Z : BankPair} {q : ℝ} {V : Chamber}

/-- **The real points of the path** at any weight (ADAPTED COPY of `Flk.root_real`). -/
theorem root_real' (hw : Whole r) (hA : AllGen r.W) (h : Root K e r Y Z q V) {t : ℝ≥0} {y : ℝ} (hy : cv r t = y) :
    y ∈ Icc q 0 ∨ (∃ j : ℕ, 1 ≤ j ∧ y ∈ Ioo ((j : ℝ) - 1) (j + q)) ∨ y ∈ Icc 0 (1 + q) := by
  obtain ⟨v, hv, h1⟩ := (root_cv hw hA h).2 t
  rw [hy] at h1
  have hq := h.foot
  have hr : ∀ {a b : ℝ}, realPt a = pt (b : ℂ) → a = b := fun h => by have := OnePoint.coe_injective h; exact_mod_cast this
  have hc : realPt y ∈ (filled Z q).closed := h.cover ⟨v, ⟨hv.1, hv.2.le⟩, h1⟩
  have key : ∀ s, realPt y ∈ (Z s).trace → y ∈ Icc q 0 ∨ (∃ j : ℕ, 1 ≤ j ∧ y ∈ Ioo ((j : ℝ) - 1) (j + q)) ∨ y ∈ Icc 0 (1 + q) := fun s ⟨u, hu, hue⟩ => by
    rcases hu.1.eq_or_lt with h3 | h3
    · rw [← h3, show (Z s).run 0 = pole from (h.walls s).1] at hue
      exact absurd hue (OnePoint.infty_ne_coe _)
    rcases hu.2.eq_or_lt with h4 | h4
    · rw [h4] at hue
      cases s
      · rw [← hr (h.endL.symm.trans hue)]; exact Or.inl ⟨hq.2.le, le_rfl⟩
      · rw [← hr (h.endR.symm.trans hue)]; exact Or.inl ⟨le_rfl, hq.2.le⟩
    · rcases h.real s u ⟨h3, h4⟩ ⟨y, hue.symm⟩ with ⟨j, hj, z, hz, hze⟩ | ⟨-, -, h5⟩
      · rw [← hr (hze.trans hue)]; exact Or.inr (Or.inl ⟨j, hj, hz⟩)
      · rw [hue, show (value (realPt y)).re = y by show (value (pt (y : ℂ))).re = y; rw [N59_2Fin.value_pt]; simp] at h5
        exact Or.inr (Or.inr h5)
  rcases hc with hc | hc | hc
  · obtain ⟨C, hC, h3⟩ := mem_iUnion₂.1 hc
    exact absurd (h.disks C hC h3) (N7_3Fin.realPt_not_half y)
  · exact key .left hc
  · have hl := N43_3Fin.line_facts hq.2
    rw [filled_right, N7_3Fin.trace_join (h.endR.trans hl.2.1.symm), hl.2.2.2] at hc
    rcases hc with hc | ⟨z, hz, hze⟩
    · exact key .right hc
    · rw [← hr hze]; exact Or.inl hz

/-- **At the critical weight the path visits all points of `[0, 1 + q]`.** -/
theorem root_fill (hw : Whole r) (hA : AllGen r.W) (h : Root K e r Y Z q V) (he : e) : ∀ y ∈ Icc 0 (1 + q), ∃ t, cv r t = (y : ℂ) := fun y hy => by
  have hq := h.foot
  obtain ⟨t, ht, h1, -⟩ := h.line he
  have h2 : realPt y ∈ (Z .left).trace := by
    refine N6_4Fin.trace_part_sub ht.1.le ht.2.le le_rfl ?_
    rw [h1, N62_7Fin.Slit.line_trace, uIcc_of_ge (by linarith [hq.1])]
    exact ⟨y, hy, rfl⟩
  obtain ⟨v, hv, he⟩ := (h.walls .left).2.2.1 h2
  have hv1 : v < 1 := lt_of_le_of_ne hv.2 fun h3 => by
    rw [h3, show Y.run 1 = pole from h.finish] at he
    exact OnePoint.infty_ne_coe _ he
  obtain ⟨s, hs⟩ := (root_cv hw hA h).1 v ⟨hv.1, hv1⟩
  exact ⟨s, OnePoint.coe_injective (hs.symm.trans he)⟩

theorem bfo_of_root (hw : Whole r) (hA : AllGen r.W) (h : Root K e r Y Z q V) (he : e) (hL : ¬ Later r q) : Bfo r q := by
  refine ⟨h.foot, fun t y hy => root_real' hw hA h hy, root_fill hw hA h he, ?_⟩
  unfold Later at hL
  push Not at hL
  exact hL

theorem Bfo.low (h : Bfo r q) {t : ℝ≥0} {y : ℝ} (hy : cv r t = y) : q ≤ y := by
  have hq := h.foot
  rcases h.real t y hy with h1 | ⟨j, hj, h1⟩ | h1
  · exact h1.1
  · have : (1 : ℝ) ≤ j := by exact_mod_cast hj
    linarith [h1.1, hq.2]
  · linarith [h1.1, hq.2]

/-- A real point `y + n` of the path with `y ∈ [q, 0)` is `y` or `1 + q`. -/
theorem Bfo.copy (h : Bfo r q) {t : ℝ≥0} {y : ℝ} {n : ℤ} (h0 : q ≤ y) (h1 : y < 0) (hy : cv r t = y + n) : n = 0 ∨ (n = 1 ∧ y = q) := by
  have hq := h.foot
  have hy' : cv r t = ((y + n : ℝ) : ℂ) := by rw [hy]; push_cast; ring
  have hl := h.low hy'
  have hn : 0 ≤ n := by
    by_contra! hn
    have : (n : ℝ) ≤ -1 := by exact_mod_cast (show n ≤ -1 by omega)
    linarith [hq.1]
  rcases h.real t _ hy' with h2 | ⟨j, hj, h2⟩ | h2
  · left
    have : (n : ℝ) < 1 := by linarith [h2.2, hq.1]
    have : n < 1 := by exact_mod_cast this
    omega
  · have a : (n : ℝ) < j := by linarith [h2.2]
    have b : (j : ℝ) - 1 < n := by linarith [h2.1]
    have a' : n < (j : ℤ) := by exact_mod_cast a
    have b' : (j : ℤ) - 1 < n := by exact_mod_cast b
    omega
  · have : (n : ℝ) < 2 := by linarith [h2.2, hq.1, hq.2]
    have hn2 : n < 2 := by exact_mod_cast this
    rcases (show n = 0 ∨ n = 1 by omega) with e | e
    · exact Or.inl e
    · refine Or.inr ⟨e, ?_⟩
      rw [e] at h2; push_cast at h2
      linarith [h2.2]

/-- A landing is not after the first visit of the foot. So `1 + q` is not visited before. -/
theorem Bfo.before (h : Bfo r q) {t : ℝ≥0} {y : ℝ} (hN : New r t y) : ∀ s ≤ t, cv r s ≠ ((1 + q : ℝ) : ℂ) := fun s hs e => by
  obtain ⟨t₀, h1, h2⟩ := h.first
  have hq := h.foot
  have hy := h.low hN.2.1
  have ht : t ≤ t₀ := by
    by_contra! hlt
    exact absurd (hN.2.2 t₀ hlt q h1) (not_lt.2 hy)
  rcases (hs.trans ht).eq_or_lt with h3 | h3
  · rw [h3, h1] at e
    have : q = 1 + q := by exact_mod_cast e
    linarith
  · exact h2 s h3 e

theorem apart_of (h : Bfo r q) (t : ℝ≥0) (y : ℝ) (hN : New r t y) (t' : ℝ≥0) (ht : t' ≤ t) (n : ℤ) (e : cv r t' = y + n) : n = 0 := by
  rcases h.copy (h.low hN.2.1) hN.1 e with h1 | ⟨h1, h2⟩
  · exact h1
  · exact (h.before hN t' ht (by rw [e, h1, h2]; push_cast; ring)).elim

theorem tip_cis (hA : AllGen r.W) {t : ℝ≥0} {y : ℝ} (h : cv r t = y) : r.tip t = cis (r.W 0 + 2 * π * y) := by
  show radialTip r.W t = _
  rw [← radialCoverTip_exp hA.cont (hA.gen0 t), tip_cv, h, N23_1Fin.cis_eq_exp]; push_cast; rfl

theorem cv_of_cis (hA : AllGen r.W) {t : ℝ≥0} {y : ℝ} (h : r.tip t = cis (r.W 0 + 2 * π * y)) : ∃ n : ℤ, cv r t = y + n := by
  have h1 : radialTip r.W t = cis (r.W 0 + 2 * π * y) := h
  rw [← radialCoverTip_exp hA.cont (hA.gen0 t), N23_1Fin.cis_eq_exp] at h1
  obtain ⟨n, hn⟩ := N23_1.deck_eq_of_cover_exp_eq h1
  refine ⟨n, ?_⟩
  rw [tip_cv] at hn
  refine mul_left_cancel₀ (show (2 * π : ℂ) ≠ 0 by simp [Real.pi_ne_zero]) ?_
  push_cast at hn; linear_combination hn

/-- **The arc to the left of the foot is free** until `1 + q` is visited. -/
theorem gap_left (hA : AllGen r.W) (h : Bfo r q) {σ : ℝ≥0} (hσ : ∀ s ≤ σ, cv r s ≠ ((1 + q : ℝ) : ℂ)) : ∃ b, -1 < b ∧ b < q ∧ ∀ φ ∈ Ico b q, Free r σ φ := by
  have hq := h.foot
  have hc : Continuous (cv r) := ((N23_1Fin.continuous_coverTip hA).sub continuous_const).div_const _
  have hK : IsCompact (cv r '' Icc 0 σ) := isCompact_Icc.image hc
  obtain ⟨R, hR⟩ := hK.isBounded.exists_norm_le
  obtain ⟨N, hN⟩ := exists_nat_ge (R + 1)
  -- the points of `[-1, 0]` whose copies are visited
  set C : Set ℝ := ⋃ n ∈ Finset.Icc 1 N, {φ : ℝ | (φ : ℂ) + n ∈ cv r '' Icc 0 σ} with hC
  have hCc : IsClosed C := isClosed_biUnion_finset fun n _ => hK.isClosed.preimage (by fun_prop)
  have hqC : q ∉ C := fun hm => by
    obtain ⟨n, hn, s, hs, e⟩ := mem_iUnion₂.1 hm
    have hn1 := (Finset.mem_Icc.1 hn).1
    rcases h.copy (n := n) le_rfl hq.2 (by rw [e]; push_cast; rfl) with h1 | ⟨h1, -⟩
    · omega
    · have : n = 1 := by exact_mod_cast h1
      exact hσ s hs.2 (by rw [e, this]; push_cast; ring)
  obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.1 hCc.isOpen_compl q hqC
  refine ⟨max (q - ε / 2) ((q - 1) / 2), lt_max_of_lt_right (by linarith [hq.1]), max_lt (by linarith) (by linarith [hq.1]), fun φ hφ => ?_⟩
  have h1 := (le_max_left _ _).trans hφ.1
  have h2 := (le_max_right _ _).trans hφ.1
  have hφC : φ ∉ C := hb (by rw [mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith [hφ.2])
  have hno : cis (r.W 0 + 2 * π * φ) ∉ r.trace σ := by
    rintro ⟨s, hs, e⟩
    obtain ⟨n, hn⟩ := cv_of_cis hA (y := φ) e
    have h3 := h.low (y := φ + n) (by rw [hn]; push_cast; ring)
    have hn0 : 0 < n := by
      by_contra! h4
      have : (n : ℝ) ≤ 0 := by exact_mod_cast h4
      linarith [hφ.2]
    have h4 := hR _ ⟨s, hs, rfl⟩
    rw [hn, show (φ : ℂ) + n = ((φ + n : ℝ) : ℂ) by push_cast; ring, Complex.norm_real, Real.norm_eq_abs] at h4
    have h5 : (n : ℝ) ≤ N := by linarith [(le_abs_self _).trans h4, hq.1]
    obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le hn0.le
    refine hφC (mem_iUnion₂.2 ⟨m, Finset.mem_Icc.2 ⟨by exact_mod_cast hn0, by exact_mod_cast h5⟩, s, hs, ?_⟩)
    rw [hn]; push_cast; ring
  refine ⟨?_, hno⟩
  obtain ⟨s₂, hs₂⟩ := h.fill (1 + φ) ⟨by linarith [hq.1], by linarith [hφ.2]⟩
  have e2 : r.tip s₂ = cis (r.W 0 + 2 * π * φ) := by
    rw [tip_cis hA hs₂, ← Flo.cis_turn (r.W 0 + 2 * π * φ) 1]; congr 1; push_cast; ring
  have h3 : σ ≤ s₂ := by
    by_contra! hlt
    exact hno ⟨s₂, ⟨bot_le, hlt.le⟩, e2⟩
  rw [← e2]
  exact closure_mono (N20_2.radialDomain_anti h3) (N20_2.radialTip_mem_closure (hA.gen0 s₂))

end IGBlueprint.Lib.N72_7Fin.Kfb
