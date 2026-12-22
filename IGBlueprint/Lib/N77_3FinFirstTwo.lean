import IGBlueprint.Lib.N77_3FinFirstGap
import IGBlueprint.Lib.N13_2FinSpl
import IGBlueprint.Lib.N13_2FinOne

/-!
# Node 77.3, first clause: a chord stays in a region with a gap on each side

`two_inc`: an embedding of the half-plane with a gap on each side is a composition of two inclusions with one gap.
`tube_ac`: for a legal word with total weights zero, whose marks off the origin are not in the image of the embedding,
the image of the law of some legal word is absolutely continuous with respect to the law of this word.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped Classical Real

namespace IGBlueprint.Lib.N77_3Fin.Sup

open IGBlueprint IGBlueprint.Lib.N13_2Fin
open IGBlueprint.Lib.N6_4Fin (trace_map_on cpt_half)
open IGBlueprint.Lib.N8_1Fin (mvM)
open IGBlueprint.Lib.N7_3Fin (Emb realPt_inj realPt_mem realPt_not_half closed_cases)
open IGBlueprint.Lib.N17_2Chart (pole_mem pt_zero_mem)

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable
attribute [-instance] curveTopology

variable {k : ℝ}

/-- **An embedding with a gap on each side.** -/
theorem two_inc {h : SphereMap} (hh : Emb h) (h0 : h (pt 0) = pt 0) {a b : Side → ℝ}
    (ha : ∀ s, 0 < a s) (hab : ∀ s, a s < b s)
    (hr : ∀ s : Side, ∀ x : ℝ, 0 < x → x ∉ Icc (a s) (b s) → ∃ t, h (realPt (s.sign * x)) = realPt t)
    (hgap : ∀ s : Side, ∃ x : ℝ, 0 < x ∧ h (realPt (s.sign * x)) ∈ half) :
    ∃ (q g : SphereMap) (T U : ℝ ≃o ℝ) (a₁ b₁ a₂ b₂ : ℝ), Inc .right q T a₁ b₁ ∧ Inc .left g U a₂ b₂ ∧
      ∀ z ∈ closure half, q (g z) = h z := by
  obtain ⟨q, g, hq, hg, q0, g0, hqg, qr, gl, surj⟩ := split hh h0
  have gr : ∀ y ∉ Gap .left (a .right) (b .right), ∃ y', g (realPt y) = realPt y' := by
    intro y hy
    rcases lt_trichotomy y 0 with h1 | h1 | h1
    · obtain ⟨t, -, ht⟩ := gl y h1
      exact ⟨t, ht⟩
    · exact ⟨0, by rw [h1]; exact g0⟩
    · obtain ⟨t, ht⟩ := hr .right y h1 fun h => hy (by simpa [Gap, Side.opp, Side.sign] using h)
      simp only [Side.sign, one_mul] at ht
      have hm := realPt_mem y
      rcases closed_cases (hg.maps hm) with h2 | h2 | h2
      · have h3 := hq.up h2
        rw [hqg _ hm, ht] at h3
        exact (realPt_not_half t h3).elim
      · have h3 := hqg _ hm
        rw [h2, hq.inf, ht] at h3
        exact absurd h3.symm (OnePoint.coe_ne_infty _)
      · exact h2
  -- the gap of the inner map
  have ggap : ∃ j : ℝ, realPt j ∉ g '' closure half := by
    refine (gap_or_all hg (ha .right) g0 gr).resolve_right fun hall => ?_
    obtain ⟨y, hy, hyh⟩ := hgap .right
    simp only [Side.sign, one_mul] at hyh
    have hm := realPt_mem y
    rw [← hqg _ hm] at hyh
    have h1 : g (realPt y) ∉ half := fun h2 => by
      rw [← hall] at h2
      obtain ⟨z, hz, e⟩ := h2
      have := hg.inj (subset_closure hz) hm e
      exact realPt_not_half y (this ▸ hz)
    rcases closed_cases (hg.maps hm) with h2 | h2 | ⟨t, h2⟩
    · exact h1 h2
    · rw [h2, hq.inf] at hyh; exact N17_2Comp.pole_not_mem_half hyh
    · rw [h2] at hyh
      rcases lt_trichotomy t 0 with h3 | h3 | h3
      · obtain ⟨y', hy', e⟩ := surj t h3
        have := realPt_inj (hg.inj (realPt_mem y') hm (e.trans h2.symm))
        linarith
      · rw [h3] at hyh
        have h4 : q (pt 0) ∈ half := hyh
        rw [q0] at h4
        exact realPt_not_half 0 h4
      · obtain ⟨x, hx⟩ := qr t h3
        rw [hx] at hyh
        exact realPt_not_half x hyh
  obtain ⟨U, hU⟩ := Inc.of_emb hg (ha .right) (hab .right) g0 gr ggap
  -- the outer map
  obtain ⟨α, hα, eα⟩ := gl (-(a .left)) (by linarith [ha .left])
  obtain ⟨β, hβ, eβ⟩ := gl (-(b .left)) (by linarith [ha .left, hab .left])
  have hmono := emb_mono hg (l := -(b .left) - 1) (r := 0) fun t ht => by
    obtain ⟨x, -, hx⟩ := gl t ht.2
    exact ⟨x, hx⟩
  have val : ∀ {y t : ℝ}, g (realPt y) = realPt t → (value (g (realPt y))).re = t := fun e => by rw [e]; rfl
  have hβα : β < α := by
    have := hmono (a := -(b .left)) (b := -(a .left)) ⟨by linarith, by linarith [ha .left, hab .left]⟩
      ⟨by linarith [hab .left], by linarith [ha .left]⟩ (by linarith [hab .left])
    simp only at this
    rwa [val eα, val eβ] at this
  have qr' : ∀ y ∉ Gap .right (-α) (-β), ∃ y', q (realPt y) = realPt y' := by
    intro x hx
    rcases lt_trichotomy x 0 with h1 | h1 | h1
    · obtain ⟨y, hy, ey⟩ := surj x h1
      have hm := realPt_mem y
      rw [← ey, hqg _ hm]
      obtain ⟨t, ht⟩ := hr .left (-y) (by linarith) (fun hI => hx (by
        have hml := emb_mono hg (l := min y (-(b .left)) - 1) (r := 0) fun t ht => by
          obtain ⟨x, -, hx⟩ := gl t ht.2
          exact ⟨x, hx⟩
        have l1 := min_le_left y (-(b .left))
        have l2 := min_le_right y (-(b .left))
        have i0 : y ∈ Ioo (min y (-(b .left)) - 1) 0 := ⟨by linarith, hy⟩
        have i1 : -(b .left) ∈ Ioo (min y (-(b .left)) - 1) 0 := ⟨by linarith, by linarith [ha .left, hab .left]⟩
        have i2 : -(a .left) ∈ Ioo (min y (-(b .left)) - 1) 0 :=
          ⟨by linarith [hab .left], by linarith [ha .left]⟩
        have j1 := (hml.le_iff_le i1 i0).2 (by linarith [hI.2])
        have j2 := (hml.le_iff_le i0 i2).2 (by linarith [hI.1])
        rw [val eβ, val ey] at j1
        rw [val eα, val ey] at j2
        show Side.right.opp.sign * x ∈ Icc (-α) (-β)
        simp only [Side.opp, Side.sign, neg_mul, one_mul]
        exact ⟨by linarith, by linarith⟩))
      simp only [Side.sign, neg_mul, one_mul, neg_neg] at ht
      exact ⟨t, ht⟩
    · exact ⟨0, by rw [h1]; exact q0⟩
    · exact qr x h1
  have qgap : ∃ j : ℝ, realPt j ∉ q '' closure half := by
    refine (gap_or_all hq (show 0 < -α by linarith) q0 qr').resolve_right fun hall => ?_
    obtain ⟨y, hy, hyh⟩ := hgap .left
    simp only [Side.sign, neg_one_mul] at hyh
    have hm := realPt_mem (-y)
    obtain ⟨t, -, ht⟩ := gl (-y) (by linarith)
    rw [← hqg _ hm, ht, ← hall] at hyh
    obtain ⟨z, hz, e⟩ := hyh
    exact realPt_not_half t (hq.inj (subset_closure hz) (realPt_mem t) e ▸ hz)
  obtain ⟨T, hT⟩ := Inc.of_emb hq (show 0 < -α by linarith) (show -α < -β by linarith) q0 qr' qgap
  exact ⟨q, g, T, U, _, _, _, _, hT, hU, hqg⟩

theorem total_mvM {T : ℝ → ℝ} {w v : Word} {s : Side} (h : w.atSide s = mvM T (v.atSide s)) :
    w.total s = v.total s := by
  rw [total_list, total_list, h, mvM, List.map_map]
  rfl

/-- **A law in the image of an embedding with a gap on each side.** -/
theorem tube_ac (hk : ordinary k) {h : SphereMap} (hh : Emb h) (h0 : h (pt 0) = pt 0) {a b : Side → ℝ}
    (ha : ∀ s, 0 < a s) (hab : ∀ s, a s < b s)
    (hr : ∀ s : Side, ∀ x : ℝ, 0 < x → x ∉ Icc (a s) (b s) → ∃ t, h (realPt (s.sign * x)) = realPt t)
    (hgap : ∀ s : Side, ∃ x : ℝ, 0 < x ∧ h (realPt (s.sign * x)) ∈ half) {v : Word} (hv : v.legal)
    (ht : ∀ s, v.total s = 0) (hm : ∀ s, ∀ m ∈ v.atSide s, m.1 ≠ 0 → realPt m.1 ∉ h '' closure half) :
    ∃ w : Word, w.legal ∧ (chordal k w).map (fun c => c.map h) ≪ chordal k v ∧
      ((∀ s, v.cum s 0 = 0) → ∀ s, ∀ m ∈ w.atSide s, m.2 = 0) := by
  obtain ⟨q, g, T, U, a₁, b₁, a₂, b₂, hT, hU, hqg⟩ := two_inc hh h0 ha hab hr hgap
  have hq := hT.emb
  have hg := hU.emb
  -- the outer step
  obtain ⟨w₁, l1, e1, z1, ac1⟩ := gap_step (s := .right) hk hT hv (ht _) (fun m hm1 hm0 => by
    rintro ⟨p, hp, e⟩
    have hneg : m.1 < 0 := by
      have := side_nonneg hv.1 hm1
      simp only [Side.opp, Side.sign, neg_one_mul] at this
      exact lt_of_le_of_ne (by linarith) hm0
    rcases closed_cases hp with h1 | h1 | ⟨x, h1⟩
    · have h2 := hq.up h1
      rw [e] at h2; exact realPt_not_half _ h2
    · rw [h1, hq.inf] at e; exact OnePoint.coe_ne_infty _ e.symm
    · rw [h1] at e
      by_cases hx : x ∈ Gap .right a₁ b₁
      · -- a point of the gap comes from the inner map
        have hx0 : x < 0 := by
          have h3 : a₁ ≤ Side.right.opp.sign * x := hx.1
          have h4 := hT.incl.apos
          simp only [Side.opp, Side.sign, neg_one_mul] at h3
          linarith
        have h5 : x ∉ Gap .right a₁ b₁ → False := fun h => h hx
        by_cases h6 : realPt x ∈ g '' closure half
        · obtain ⟨z, hz, ez⟩ := h6
          exact hm _ m hm1 hm0 ⟨z, hz, by rw [← hqg z hz, ez, e]⟩
        · -- the inner map has all negative points in its image
          have h7 : x ∉ Gap .left a₂ b₂ := fun h8 => by
            have h9 : a₂ ≤ Side.left.opp.sign * x := h8.1
            have h10 := hU.incl.apos
            simp only [Side.opp, Side.sign, one_mul] at h9
            linarith
          have h11 : U.symm x ∉ Gap .left a₂ b₂ := fun h8 => by
            have h9 : a₂ ≤ Side.left.opp.sign * U.symm x := h8.1
            have h10 := hU.incl.apos
            have h12 := U.symm.strictMono hx0
            rw [symm_zero hU.zero] at h12
            simp only [Side.opp, Side.sign, one_mul] at h9
            linarith
          refine h6 ⟨_, realPt_mem (U.symm x), ?_⟩
          rw [hU.real _ h11, U.apply_symm_apply]
      · rw [hT.real x hx] at e
        have h3 := realPt_inj e
        have hx0 : x < 0 := by
          by_contra h4
          have := T.monotone (not_lt.1 h4)
          rw [hT.zero, h3] at this
          linarith
        have h11 : U.symm x ∉ Gap .left a₂ b₂ := fun h8 => by
          have h9 : a₂ ≤ Side.left.opp.sign * U.symm x := h8.1
          have h10 := hU.incl.apos
          have h12 := U.symm.strictMono hx0
          rw [symm_zero hU.zero] at h12
          simp only [Side.opp, Side.sign, one_mul] at h9
          linarith
        refine hm _ m hm1 hm0 ⟨_, realPt_mem (U.symm x), ?_⟩
        rw [← hqg _ (realPt_mem _), hU.real _ h11, U.apply_symm_apply, hT.real x hx, h3])
  -- the inner step
  obtain ⟨w₂, l2, e2, z2, ac2⟩ := gap_step (s := .left) hk hU l1 ((total_mvM e1).trans (ht _)) (fun m hm1 hm0 => by
    rintro ⟨p, hp, e⟩
    have hm1' : m ∈ w₁.atSide .right := hm1
    rw [e1] at hm1'
    obtain ⟨n, hn, rfl⟩ := List.mem_map.1 hm1'
    have hn0 : n.1 ≠ 0 := fun h => hm0 (by simp only; rw [h, symm_zero hT.zero])
    have hpos : 0 < n.1 := by
      have := side_nonneg hv.1 hn
      simp only [Side.sign, one_mul] at this
      exact lt_of_le_of_ne this (Ne.symm hn0)
    have hx : T.symm n.1 ∉ Gap .right a₁ b₁ := fun h8 => by
      have h9 : a₁ ≤ Side.right.opp.sign * T.symm n.1 := h8.1
      have h10 := hT.incl.apos
      have h12 := T.symm.strictMono hpos
      rw [symm_zero hT.zero] at h12
      simp only [Side.opp, Side.sign, neg_one_mul] at h9
      linarith
    refine hm _ n hn hn0 ⟨p, hp, ?_⟩
    rw [← hqg p hp, e]
    simp only
    rw [hT.real _ hx, T.apply_symm_apply])
  have hK : IsCompact (closure half) := isClosed_closure.isCompact
  have g1 := N14_1.aemeasurable_map_chordal hk.1 l1.1 hq.cont
  have g2 := N14_1.aemeasurable_map_chordal hk.1 l2.1 hg.cont
  refine ⟨w₂, l2, ?_, fun h0' s m hm' => ?_⟩
  · have e3 : ((chordal k w₂).map fun c => c.map g).map (fun c => c.map q) = (chordal k w₂).map fun c => c.map h := by
      rw [AEMeasurable.map_map_of_aemeasurable (g1.mono_ac ac2) g2]
      refine Measure.map_congr ?_
      filter_upwards [N3_2.ae_trace hk.1 l2.1] with C h2
      show (C.map g).map q = C.map h
      rw [N17_2Chart.map_map hK hK h2 hg.cont hg.maps hq.cont]
      exact N17_2Chart.map_congr h2 fun z hz => hqg z hz
    rw [← e3]
    refine .trans ?_ ac1
    refine Measure.AbsolutelyContinuous.mk fun A hA h3 => ?_
    rw [Measure.map_apply_of_aemeasurable (g1.mono_ac ac2) hA]
    rw [Measure.map_apply_of_aemeasurable g1 hA] at h3
    exact ac2 h3
  · have hw10 : w₁.cum .right 0 = 0 := by
      have h3 := cum_symm (y := 0) hT.zero hv.1 e1 (by simp)
      simpa [hT.zero, h0'] using h3
    cases s
    · rw [e2] at hm'
      obtain ⟨n, hn, rfl⟩ := List.mem_map.1 hm'
      exact z1 (h0' _) n hn
    · exact z2 hw10 m hm'

end IGBlueprint.Lib.N77_3Fin.Sup
