import IGBlueprint.Arrivals
import IGBlueprint.Lib.N27_3_SameSide
import IGBlueprint.Lib.N27_2Turn

/-! 27.3/04: the signed reading of a contact does not depend on the flattening. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_3

theorem signed_unique {a b : Passage} {k s t d D : ℝ} {e E : Side}
    (h : a.signed b k s t e d) (H : a.signed b k s t E D) :
    e = E ∧ d = D := by
  obtain ⟨⟨ha, hb, hpos⟩, F, hF, hfrom, m, n, ⟨hout, hin⟩, hd⟩ := h
  obtain ⟨-, G, hG, hfromG, M, N, ⟨houtG, hinG⟩, hD⟩ := H
  obtain ⟨C, hC, hz⟩ := same_side ha hF hG
  have hbc : ContinuousAt b.pos t := by
    obtain ⟨δ, hδ, -, hc, -, -⟩ := hb
    exact hc.continuousAt (Icc_mem_nhds (by linarith) (by linarith))
  have hbt : Tendsto b.pos (𝓝[<] t) (𝓝 (a.pos s)) := by
    rw [hpos]
    exact hbc.tendsto.mono_left nhdsWithin_le_nhds
  obtain ⟨v, hv, hv1, hv2, hv3, hv4⟩ :=
    (hfrom.2.and_eventually ((hbt.eventually hz).and (hfromG.1.and (hin.and hinG)))).exists
  have hFv : (F.F (b.pos v)).im ≠ 0 := by
    intro h0
    rw [Flattening.height, h0, mul_zero] at hv
    exact lt_irrefl _ hv
  have hGv : (G.F (b.pos v)).im ≠ 0 := by
    intro h0
    rcases lt_or_gt_of_ne hFv with p | p
    · have := hv1.1.1 p; linarith
    · have := hv1.2.1.1 p; linarith
  have heE : e = E := by
    by_contra hne
    have hs : E.sign = -e.sign := by
      cases e <;> cases E <;> simp_all [Side.sign]
    rw [Flattening.height] at hv hv2
    rw [hs, neg_neg] at hv2
    rcases lt_or_gt_of_ne hFv with p | p
    · have q := hv1.1.1 p
      cases e <;> simp only [Side.sign] at hv hv2 <;> nlinarith
    · have q := hv1.2.1.1 p
      cases e <;> simp only [Side.sign] at hv hv2 <;> nlinarith
  subst E
  refine ⟨rfl, ?_⟩
  have hFn : (-F.F (b.pos v)).im ≠ 0 := by simpa using hFv
  have hGn : (-G.F (b.pos v)).im ≠ 0 := by simpa using hGv
  rw [Flattening.angle, N27_2.halfArg_eq e hFn, ← hpos] at hv3
  rw [Flattening.angle, N27_2.halfArg_eq e hGn, ← hpos] at hv4
  have h1 : C = fullTurn * (N : ℝ) - fullTurn * (n : ℝ) := by
    have := hv1.2.2 hFv
    linarith
  have h2 : C = fullTurn * (M : ℝ) - fullTurn * (m : ℝ) := by
    obtain ⟨u, hu1, hu2, hu3⟩ := (hC.and (hout.and houtG)).exists
    simp only [Flattening.angle] at hu2 hu3
    linarith
  have h3 : ((N - n : ℤ) : ℝ) = ((M - m : ℤ) : ℝ) := by
    have ht : fullTurn ≠ 0 := by
      unfold fullTurn
      positivity
    push_cast
    apply mul_left_cancel₀ ht
    linear_combination h2 - h1
  have h4 : N - n = M - m := by exact_mod_cast h3
  have h5 : n - m = N - M := by omega
  rw [hd, hD, h5]

end IGBlueprint.Lib.N27_3
