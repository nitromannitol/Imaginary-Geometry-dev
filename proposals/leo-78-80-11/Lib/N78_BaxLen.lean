import IGBlueprint.Lib.N78_SlnFinExi
import IGBlueprint.Lib.N77_5Tips
import IGBlueprint.Lib.N78_TrlFinLft
import IGBlueprint.Lib.N78_1FinWrd

/-!
# 78.1, `AuxReads`: the chart of the lens of an auxiliary

`project` is holomorphic and injective in the half plane, without the value 0, and continuous at the real points other than 0.
-/

set_option autoImplicit false
noncomputable section
attribute [-instance] IGBlueprint.curveTopology
open Set Filter Topology

namespace IGBlueprint.Lib.N78_Bax
open IGBlueprint IGBlueprint.E3 IGBlueprint.SeedM
open IGBlueprint.Lib.N29_5Fin (lineArc lineArc_mid pk)
open IGBlueprint.Lib.N53_2Fin (Pts exp_cont)

variable {l : Lens} {a c : Passage}

/-- What is used of the chart. -/
structure LensOk (l : Lens) : Prop where
  diff : DifferentiableOn ℂ l.project H
  inj : InjOn l.project H
  cont : ContinuousOn (atInfinity l.project) (closure half \ {pt 0, pole})

theorem wall_packed (ha : a.line) (hc : c.line) (hl : l.incident a c) {y : ℝ} (hy : y ≠ 0) : ∃ w, l.chart (realPt y) = packed w := by
  have key : ∀ b : Passage, b.line → b.packedLine.precedes l.entry l.exit → l.chart (realPt y) ∈ (b.packedLine.between l.entry l.exit).openTrace →
      ∃ w, l.chart (realPt y) = packed w := by
    intro b hb hp hm
    obtain ⟨s, t, hS⟩ := N77_5Second.exists_span hl.1 hb hp
    rw [(N77_5Second.between_span hb hS).2] at hm
    obtain ⟨_, ⟨r, hr, rfl⟩, he⟩ := hm
    refine ⟨b.pos (N29_5Fin.lt r), ?_⟩
    rw [← he, lineArc_mid ⟨hS.s0.1.trans_lt hr.1, hr.2.trans_le hS.t1.2⟩]; rfl
  obtain ⟨-, -, w1, w2, w3, w4⟩ := hl
  rcases lt_or_gt_of_ne hy with h | h
  · refine key c hc w2 ?_
    rw [w4]; exact ⟨realPt y, ⟨y, by show 0 < (-1 : ℝ) * y; linarith, rfl⟩, rfl⟩
  · refine key a ha w1 ?_
    rw [w3]; exact ⟨realPt y, ⟨y, by show 0 < (1 : ℝ) * y; linarith, rfl⟩, rfl⟩

theorem lensOk (ha : a.line) (hc : c.line) (hl : l.incident a c) (hi : InjOn Complex.exp (a.gapRegion c)) : LensOk l := by
  have hv := hl.1
  obtain ⟨h1, h2, h3, -⟩ := liftMap_diff hv
  have hsub : points l.dom ⊆ a.gapRegion c := by
    obtain ⟨q, -, hq⟩ := hl.2.1
    rw [hq]; exact connectedComponentIn_subset _ _
  refine ⟨Complex.differentiable_exp.comp_differentiableOn h1, fun z hz w hw h => h2 hz hw (hi (hsub (h3 hz)) (hsub (h3 hw)) h), ?_⟩
  have hc' : ContinuousOn (fun q => expPacked (l.chart q)) (closure half \ {pt 0, pole}) :=
    (exp_cont.comp hv.2.2.1 fun y hy => N78_SlnFin.closure_room_Pts ha hc hl (hv.2.2.2.1.mapsTo hy)).mono sdiff_subset
  refine hc'.congr fun q hq => ?_
  induction q using OnePoint.rec with
  | infty => exact absurd (Or.inr rfl) hq.2
  | coe z =>
    have h0 : ∃ w, l.chart (pt z) = packed w := by
      by_cases hz : 0 < z.im
      · exact ⟨_, (N78_SlnFin.chart_point hv hz).2⟩
      · have hz0 : 0 ≤ z.im := by
          have := hq.1
          exact N10_7.im_nonneg_of_mem_closure_half this
        have h5 : z = (z.re : ℂ) := Complex.ext rfl (by simp; linarith)
        have h6 : z.re ≠ 0 := fun h => hq.2 (Or.inl (by rw [h5, h]; rfl))
        obtain ⟨w, hw⟩ := wall_packed ha hc hl h6
        exact ⟨w, by rw [← hw, h5]; rfl⟩
    obtain ⟨w, hw⟩ := h0
    show pt (Complex.exp (unpack (l.chart (pt z)))) = expPacked (l.chart (pt z))
    rw [hw, N34_3.expPacked_packed_gap, N29_5.unpack_packed]

/-- **The lens of an auxiliary.** -/
theorem lens_ok {e : Exp} {x : DirectedPair} (ho : orderedLifts (liftA x) (liftB x) x) {j : Bool} (hl : ∃ l, lensProp e x j l) :
    LensOk (lensOf e x j) := by
  have h : lensProp e x j (lensOf e x j) := Classical.epsilon_spec hl
  have h0 := ho.2.2 0
  have ha := ho.1.1
  have hb := ho.2.1.1
  simp only [zero_add, N77_5Tips.translate_zero] at h0
  obtain ⟨⟨o1, o2, -⟩, ⟨o3, o4, -⟩, -, -, hp⟩ := h0
  have ha1 : ((liftA x).translate 1).line := by
    have := N77_5Tips.translate_line (N77_5Tips.properLine_of_line ha) 1
    exact ⟨ha.1, this.cont, this.inj, this.bot, this.top⟩
  have hinj := hp.2.2.2.1.injOn
  have h1 := h.1
  split_ifs at h1 with hs
  · refine lensOk ha hb h1 ?_
    refine hinj.mono ?_
    intro z hz
    exact ⟨hz.1, o3 hz.2⟩
  · refine lensOk hb ha1 h1 ?_
    refine hinj.mono ?_
    intro z hz
    exact ⟨o2 hz.1, hz.2⟩

end IGBlueprint.Lib.N78_Bax
