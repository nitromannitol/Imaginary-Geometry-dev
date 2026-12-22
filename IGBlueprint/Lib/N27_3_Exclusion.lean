import IGBlueprint.Arrivals
import IGBlueprint.Lib.N27_3_SameSide
import IGBlueprint.Lib.N27_3_PrefixGerm

/-! 27.3/06: a signed contact excludes the other sides. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_3

theorem exclusion {a b : Passage} {k s t d : ℝ} {e : Side}
    (ha : OrdConnected a.I) (ca : ContinuousOn a.pos a.I)
    (hb : OrdConnected b.I) (cb : ContinuousOn b.pos b.I)
    (hs : a.signed b k s t e d) :
    (∀ E, a.crossesAt b s t E →
      E = e ∧ ¬ a.matchedOut b k s t ∧ ¬ a.onSide b s t e) ∧
    (a.matchedOut b k s t → ¬ a.noCommonNear b s t) := by
  have out : a.matchedOut b k s t → a.sameOut b s t := by
    rintro ⟨u, hu, v, hv, h1, h2, h3⟩
    exact ⟨u, hu, v, hv, h1, h2, h3.1⟩
  refine ⟨?_, fun hm ⟨N, hN, V, hV, h⟩ =>
    h s (mem_of_mem_nhds hN) t (mem_of_mem_nhds hV) (out hm)⟩
  obtain ⟨hp, F, hF, hfrom, -⟩ := hs
  have hbc : ContinuousAt b.pos t := by
    obtain ⟨δ, hδ, -, hc, -, -⟩ := hp.2.1
    exact hc.continuousAt (Icc_mem_nhds (by linarith) (by linarith))
  have hbt : Tendsto b.pos (𝓝 t) (𝓝 (a.pos s)) := by
    rw [hp.2.2]
    exact hbc.tendsto
  have signs : ∀ G G' : Flattening, G.straight a s → G'.straight a s → ∀ᶠ u in 𝓝 t,
      ((G.F (b.pos u)).im < 0 ↔ (G'.F (b.pos u)).im < 0) ∧
      (0 < (G.F (b.pos u)).im ↔ 0 < (G'.F (b.pos u)).im) := by
    intro G G' h h'
    obtain ⟨C, -, hz⟩ := same_side hp.1 h h'
    exact (hbt.eventually hz).mono fun u hu => ⟨hu.1, hu.2.1⟩
  rintro E ⟨-, G, hG, hsw⟩
  have hE : E = e := by
    obtain ⟨v, hv, hv1, hv2⟩ := (hsw.1.and_eventually
      (((signs G F hG hF).filter_mono nhdsWithin_le_nhds).and hfrom.1)).exists
    by_contra hne
    have h' : e.sign = -E.sign := by
      cases e <;> cases E <;> simp_all [Side.sign]
    unfold Flattening.height at hv hv2
    rw [h', neg_neg] at hv2
    have h0 : (G.F (b.pos v)).im ≠ 0 := fun h0 => by
      rw [h0, mul_zero] at hv
      exact lt_irrefl _ hv
    rcases lt_or_gt_of_ne h0 with p | p
    · have q := hv1.1.1 p
      cases E <;> simp only [Side.sign] at hv hv2 <;> nlinarith
    · have q := hv1.2.1 p
      cases E <;> simp only [Side.sign] at hv hv2 <;> nlinarith
  subst hE
  refine ⟨rfl, fun hm => ?_, fun ⟨_, K, hK, hw⟩ => ?_⟩
  · have hr := real_after hp ha ca hb cb (out hm) hG
    obtain ⟨v, hv, hv0⟩ := (hsw.2.and_eventually hr).exists
    rw [Flattening.height, hv0, mul_zero] at hv
    exact lt_irrefl _ hv
  · obtain ⟨v, hv, hv1, hv2⟩ := (hsw.2.and_eventually
      (((signs G K hG hK).and hw).filter_mono nhdsWithin_le_nhds)).exists
    have h' : E.opp.sign = -E.sign := by
      cases E <;> simp [Side.opp, Side.sign]
    unfold Flattening.height at hv hv2
    rw [h', neg_neg] at hv
    have h0 : (G.F (b.pos v)).im ≠ 0 := fun h0 => by
      rw [h0, mul_zero] at hv
      exact lt_irrefl _ hv
    rcases lt_or_gt_of_ne h0 with p | p
    · have q := hv1.1.1 p
      cases E <;> simp only [Side.sign] at hv hv2 <;> nlinarith
    · have q := hv1.2.1 p
      cases E <;> simp only [Side.sign] at hv hv2 <;> nlinarith

end IGBlueprint.Lib.N27_3
