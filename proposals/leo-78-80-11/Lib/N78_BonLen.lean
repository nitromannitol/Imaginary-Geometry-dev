import IGBlueprint.Lib.N77_5Second
import IGBlueprint.Lib.N77_5Tips
import IGBlueprint.Lib.N53_2FinExp
import IGBlueprint.Lib.N78_TrlFinLft
import IGBlueprint.Lib.N78_1FinWrd
import IGBlueprint.Lib.N9_3_RemoveZero

/-!
# 78.1, `boundary_steps`, `TimesOnce`: the chart of the lens of an auxiliary

`project` is injective in the half plane and continuous at the real points other than 0. After `N78_BaxLen`, without the files on 77.1.
-/

set_option autoImplicit false
noncomputable section
attribute [-instance] IGBlueprint.curveTopology
open Set Filter Topology

namespace IGBlueprint.Lib.N78_Bon
open IGBlueprint IGBlueprint.E3
open IGBlueprint.Lib.N29_5Fin (lineArc lineArc_mid pk)
open IGBlueprint.Lib.N53_2Fin (Pts exp_cont)

variable {l : Lens} {a c : Passage}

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

theorem chart_packed (ha : a.line) (hc : c.line) (hl : l.incident a c) {q : Sph} (hq : q ∈ closure half \ {pt 0, pole}) :
    ∃ z w, q = pt z ∧ l.chart q = packed w := by
  induction q using OnePoint.rec with
  | infty => exact absurd (Or.inr rfl) hq.2
  | coe z =>
    refine ⟨z, ?_⟩
    by_cases hz : 0 < z.im
    · obtain ⟨w, -, hw⟩ := hl.1.2.1 (show pt z ∈ half from ⟨z, hz, rfl⟩)
      exact ⟨w, rfl, hw.symm⟩
    · have hz0 : 0 ≤ z.im := IGBlueprint.Lib.N9_3.im_nonneg_of_mem_closure_half hq.1
      have h5 : z = (z.re : ℂ) := Complex.ext rfl (by simp; linarith)
      have h6 : z.re ≠ 0 := fun h => hq.2 (Or.inl (by rw [h5, h]; rfl))
      obtain ⟨w, hw⟩ := wall_packed ha hc hl h6
      exact ⟨w, rfl, by rw [← hw]; exact congrArg (fun v : ℂ => l.chart (pt v)) h5⟩

theorem lens_facts (ha : a.line) (hc : c.line) (hl : l.incident a c) (hi : InjOn Complex.exp (a.gapRegion c)) :
    InjOn l.project H ∧ ContinuousOn (atInfinity l.project) (closure half \ {pt 0, pole}) := by
  have hv := hl.1
  obtain ⟨h1, h2, h3, -⟩ := SeedM.liftMap_diff hv
  have hsub : points l.dom ⊆ a.gapRegion c := by
    obtain ⟨q, -, hq⟩ := hl.2.1
    rw [hq]; exact connectedComponentIn_subset _ _
  refine ⟨fun z hz w hw h => h2 hz hw (hi (hsub (h3 hz)) (hsub (h3 hw)) h), ?_⟩
  have hc' : ContinuousOn (fun q => expPacked (l.chart q)) (closure half \ {pt 0, pole}) := by
    refine exp_cont.comp (hv.2.2.1.mono sdiff_subset) fun q hq => ?_
    obtain ⟨-, w, -, hw⟩ := chart_packed ha hc hl hq
    rw [hw]; exact Or.inr (Or.inr ⟨w, rfl⟩)
  refine hc'.congr fun q hq => ?_
  obtain ⟨z, w, rfl, hw⟩ := chart_packed ha hc hl hq
  show pt (Complex.exp (unpack (l.chart (pt z)))) = expPacked (l.chart (pt z))
  rw [hw, N34_3.expPacked_packed_gap, N29_5.unpack_packed]

/-- **The lens of an auxiliary.** -/
theorem lens_ok {e : Exp} {x : DirectedPair} (ho : orderedLifts (liftA x) (liftB x) x) {j : Bool} (hl : ∃ l, lensProp e x j l) :
    InjOn (lensOf e x j).project H ∧ ContinuousOn (atInfinity (lensOf e x j).project) (closure half \ {pt 0, pole}) := by
  have h : lensProp e x j (lensOf e x j) := Classical.epsilon_spec hl
  have h0 := ho.2.2 0
  have ha := ho.1.1
  have hb := ho.2.1.1
  simp only [zero_add, N77_5Tips.translate_zero] at h0
  obtain ⟨⟨-, o2, -⟩, ⟨o3, -, -⟩, -, -, hp⟩ := h0
  have ha1 : ((liftA x).translate 1).line := by
    have := N77_5Tips.translate_line (N77_5Tips.properLine_of_line ha) 1
    exact ⟨ha.1, this.cont, this.inj, this.bot, this.top⟩
  have hinj : InjOn Complex.exp ((liftA x).above ∩ ((liftA x).translate 1).below) := hp.2.2.2.1.injOn
  have h1 := h.1
  split_ifs at h1 with hs
  · exact lens_facts ha hb h1 (hinj.mono (inter_subset_inter_right _ o3))
  · exact lens_facts hb ha1 h1 (hinj.mono (inter_subset_inter_left _ o2))

end IGBlueprint.Lib.N78_Bon
