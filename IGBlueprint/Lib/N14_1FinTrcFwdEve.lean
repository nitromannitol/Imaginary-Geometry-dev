import IGBlueprint.Lib.N14_1FinTrcFwdLow
import IGBlueprint.Lib.N14_1FinTrcFwdLwa
import IGBlueprint.Lib.N14_1FinTrcTrfTst
import IGBlueprint.Lib.N14_1FinTrcInnCut

/-!
# The test of an inward chord is the test of its record and of its rest

`evE : Q.ok → EvE Q`. Moreover `ev_far`: the form of the record of a chord in `ev Q A`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N14_1FinTrcFwd
open IGBlueprint IGBlueprint.Lib.N14_1FinTst IGBlueprint.Lib.N14_1FinTrc IGBlueprint.Lib.N14_1FinTrcRom IGBlueprint.Lib.N11_3Fin
open IGBlueprint.Lib.N14_1FinTrcInn

attribute [-instance] curveTopology

local notation "I" => unitInterval

variable {Q : Tst} {c X : Curve} {A : Set Curve}

theorem rev_seg (c : Curve) : c = seg c.rev.run 1 0 := by
  have h3 := seg_rev (run_cont c.rev) i0 i1
  rw [← seg_run, N6_5Fin.rev_rev] at h3
  exact h3

/-- The first visit of `v` from the far end. -/
theorem through_far {F : ℝ → Sph} (hF : ContinuousOn F I) {Z : Set Sph} (hZ : IsClosed Z) {S : ℝ} (hS : S ∈ I) (h1 : F S ∈ Z)
    (h2 : ∀ s ∈ Ioc S 1, F s ∉ Z) : (seg F 1 0).through Z = seg F 1 S := by
  have h3 := seg_through_eq hF i1 i0 hZ (x := 1 - S) ⟨by linarith [hS.2], by linarith [hS.1]⟩ (fun y hy hy' => h2 _ ⟨by linarith, by linarith [hy.1]⟩)
    (by rwa [show (1 : ℝ) + (0 - 1) * (1 - S) = S by ring])
  rwa [show (1 : ℝ) + (0 - 1) * (1 - S) = S by ring] at h3

theorem w_bbx (Q : Tst) : Q.E.w ⊆ Q.E.F '' {z ∈ EndBox.frame | 1 / 2 ≤ z.re} := by
  rintro _ ⟨z, hz, rfl⟩
  exact ⟨z, ⟨hz.1, by rw [hz.2]; norm_num⟩, rfl⟩

/-- **The test of the record and of the rest.** -/
theorem evE (hQ : Q.ok) : EvE Q := by
  have hv := v_closed hQ.box
  constructor
  · intro A c h hA
    set X := c.rev with hX
    have hz := run_cont X
    have h0 := h.1
    rw [seg_run X] at h0
    obtain ⟨S, T, hc⟩ := exists_cross hQ.box (N17_2Window.continuous_run X) h0
    have hS : S ∈ I := ⟨hc.S0, hc.ST.trans hc.T1⟩
    have hT : T ∈ I := ⟨hc.S0.trans hc.ST, hc.T1⟩
    obtain ⟨a1, a2, a3, a4, a5⟩ := hc.pieces hQ.box hz le_rfl hc.S0 hc.T1 le_rfl
    obtain ⟨b1, b2, b3, b4, b5⟩ := hc.pieces hQ.box hz hc.S0 le_rfl hc.T1 le_rfl
    rw [← seg_run] at a1 a2 a3 a4 a5
    have e1 : c.through Q.E.v = seg X.run 1 S := by
      rw [rev_seg c]
      refine through_far hz hv hS hc.v fun s hs h1 => ?_
      rcases le_or_gt s T with h2 | h2
      · exact hc.v_off s ⟨hs.1, h2⟩ h1
      · refine disjoint_left.1 h.1.off (?_ : X.run s ∈ _) h1
        rw [a4, seg_trace hz hT i1, uIcc_of_le hT.2]; exact ⟨s, ⟨h2.le, hs.2⟩, rfl⟩
    have e2 : (c.through Q.E.v).rev = Q.E.fromV X := by rw [e1, seg_rev hz i1 hS, a5]
    refine ⟨?_, by rw [e2]; exact hA⟩
    have t1 : Q.E.toW (c.through Q.E.v).rev = Q.E.crossing X := by rw [e2, a5, b1, a2]
    have t2 : Q.E.fromW (c.through Q.E.v).rev = Q.E.fromW X := by rw [e2, a5, b4, a4]
    have t3 := h.2
    rw [a5, b4, ← a4] at t3
    exact ⟨by rw [e1, (seg_ends hz i1 hS).2]; exact hc.v, by rw [t1]; exact h.1.mid, by rw [t2]; exact h.1.inn, by rw [t2]; exact h.1.off,
      by rw [t1]; exact h.1.tameV, by rw [t1]; exact h.1.tameW, by rw [t2]; exact t3⟩
  · rintro A c ⟨h, hA⟩ hR
    set X := c.rev with hX
    have hz := run_cont X
    have ec := rev_seg c
    rw [← hX] at ec
    obtain ⟨x, hx, a1, -, a3⟩ := seg_through hz i1 i0 hv
    rw [← ec] at a3
    set S := (1 : ℝ) + (0 - 1) * x with hSd
    have hS : S ∈ I := ⟨by linarith [hx.2], by linarith [hx.1]⟩
    have vS : X.run S ∈ Q.E.v := by have := h.fin; rwa [a3, (seg_ends hz i1 hS).2] at this
    have vo : ∀ s ∈ Ioc S 1, X.run s ∉ Q.E.v := fun s hs => by
      have := a1 (1 - s) ⟨by linarith [hs.2], by linarith [hs.1, hS.1]⟩ (by linarith [hs.1])
      rwa [show (1 : ℝ) + (0 - 1) * (1 - s) = s by ring] at this
    have e2 : (c.through Q.E.v).rev = seg X.run S 1 := by rw [a3, seg_rev hz i1 hS]
    have e3 : c.after (c.through Q.E.v) = seg X.run S 0 := by
      have := seg_after hz i1 i0 hx
      rw [← ec] at this; rw [a3]; exact this
    -- the line `w`
    obtain ⟨y, hy, b1, -, b3⟩ := seg_through hz hS i1 (w_closed hQ.box)
    set T := S + (1 - S) * y with hTd
    have hST : S ≤ T := le_add_of_nonneg_right (mul_nonneg (by linarith [hS.2]) hy.1)
    have hT : T ∈ I := ⟨hS.1.trans hST, by nlinarith [hy.2, hS.2]⟩
    have wT : X.run T ∈ Q.E.w := by
      have h1 := h.inn.1
      rw [e2] at h1
      unfold EndBox.fromW EndBox.toW at h1
      rw [b3, seg_after hz hS i1 hy, (seg_ends hz hT i1).1] at h1
      exact h1
    have low : ∀ s ∈ Icc 0 S, X.run s ∈ (c.after (c.through Q.E.v)).trace := fun s hs => by
      rw [e3, seg_trace hz hS i0, uIcc_of_ge hS.1]; exact ⟨s, hs, rfl⟩
    have hc : Cross Q.E X.run S T := by
      refine ⟨hS.1, hST, hT.2, wT, fun s hs h1 => ?_, vS, fun s hs => vo s ⟨hs.1, hs.2.trans hT.2⟩⟩
      rcases le_or_gt s S with h2 | h2
      · exact (hR _ (low s ⟨hs.1, h2⟩)).2 (w_bbx Q h1)
      · have h3 : 0 < 1 - S := by linarith [hs.2, hT.2]
        have h4 := b1 ((s - S) / (1 - S)) ⟨div_nonneg (by linarith) h3.le, (div_le_one h3).2 (by linarith [hs.2, hT.2])⟩
          (by rw [div_lt_iff₀ h3]; nlinarith [hs.2])
        rw [mul_div_cancel₀ _ h3.ne', add_sub_cancel] at h4
        exact h4 h1
    obtain ⟨p1, p2, p3, p4, p5⟩ := hc.pieces hQ.box hz le_rfl hc.S0 hc.T1 le_rfl
    obtain ⟨q1, q2, q3, q4, q5⟩ := hc.pieces hQ.box hz hc.S0 le_rfl hc.T1 le_rfl
    rw [← seg_run] at p1 p2 p3 p4 p5
    have t1 : Q.E.toW (c.through Q.E.v).rev = Q.E.crossing X := by rw [e2, q1, p2]
    have t2 : Q.E.fromW (c.through Q.E.v).rev = Q.E.fromW X := by rw [e2, q4, p4]
    have t3 : Q.E.fromV X = (c.through Q.E.v).rev := by rw [p5, e2]
    obtain ⟨r1, r2, r3, r4, r5, r6, r7⟩ := h
    rw [t1] at r2 r5 r6
    rw [t2] at r3 r4 r7
    have tv : ∀ p ∈ (Q.E.toV X).trace, p ∈ (c.after (c.through Q.E.v)).trace := by
      rw [p3, seg_trace hz i0 hS, uIcc_of_le hS.1]
      rintro _ ⟨s, hs, rfl⟩; exact low s hs
    refine ⟨⟨⟨⟨by rw [p3, (seg_ends hz i0 hS).2]; exact vS, disjoint_left.2 fun p hp hp' => ?_⟩, fun p hp => (hR p (tv p hp)).1, r2, r3, r4, r5, r6⟩, ?_⟩,
      by rw [t3]; exact hA⟩
    · obtain ⟨z, hz', rfl⟩ := hp'
      exact (hR _ (tv _ hp)).2 ⟨z, ⟨hz'.1, hz'.2.1⟩, rfl⟩
    · rw [t3, t2]; exact r7

end IGBlueprint.Lib.N14_1FinTrcFwd
