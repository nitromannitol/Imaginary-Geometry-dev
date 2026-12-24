import IGBlueprint.Lib.N79_1FedStyLin

/-!
# Second line of node 79.1: two lines of the edge in one half disc

`TwoLinesS`, `ae_twoLinesS`: `N79_1Fed.TwoLines` and `N79_1Fed.ae_twoLines` for the lines of the angle `pathAngle p s`. Same proofs.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped Real Classical

namespace IGBlueprint.Lib.N79_1Sty

open IGBlueprint.Lib.N79_1Fed
open IGBlueprint IGBlueprint.Lib IGBlueprint.AnnularCut
open IGBlueprint.Lib.N79_1PosSta (edgeWord edgeSteps_spec)
open IGBlueprint.Lib.N79_1Edge (rot halfD)
open IGBlueprint.Lib.N79_1Cov (Good ae_full line_facts)
open IGBlueprint.Lib.N79_1Clo (lineIn InHalf lineIn_spec ae_lineIn half_mem line_geom markHalf)
open IGBlueprint.Lib.N79Edges (translate_injective' noBranch_lines)
open IGBlueprint.Lib.N62_6Fin (chd line_chd)
open IGBlueprint.Lib.N79_1Nest (NoBranch)

attribute [-instance] curveTopology

variable {s : Bool} {p : PairParameters} {I : AnnularCut} {c ε y y' : ℝ}

/-- What holds for two lines of one field in a half disc. -/
structure TwoLinesS (s : Bool) (p : PairParameters) (I : AnnularCut) (c ε y y' : ℝ) (K : Fld (halfDisc c ε)) : Prop where
  fst : InHalf c ε y (lineIn p I s c ε y K)
  snd : InHalf c ε y' (lineIn p I s c ε y' K)
  apart : NoBranch (lineIn p I s c ε y K) (lineIn p I s c ε y' K)
  last : ∀ Y : ℝ, |Y + c| < ε → (lineIn p I s c ε y K).run 1 = realPt Y → ¬ Good (I.edgeSteps p c ε) p.q (pathAngle p s) Y
  good : ∀ τ ∈ Ioo (0:ℝ) 1, ∀ Y : ℝ, (lineIn p I s c ε y' K).run τ = realPt Y → Good (I.edgeSteps p c ε) p.q (pathAngle p s) Y

theorem ae_twoLinesS (hp : p.good) (hy : |y - c| < ε) (hy' : |y' - c| < ε) (hW : (edgeWord p I s c ε y).ready)
    (hW' : (edgeWord p I s c ε y').ready) : ∀ᵐ g ∂(I.edgeSteps p c ε).law, TwoLinesS s p I c ε y y' (restrictField (halfDisc c ε) g) := by
  have hb := (edgeSteps_spec p I c ε).1
  obtain ⟨_, _, _, h1⟩ := line_facts hp.1 hb hW
  filter_upwards [ae_lineIn hp hy hW, ae_lineIn hp hy' hW', (lineIn_spec hp hy hW).2, (lineIn_spec hp hy' hW').2, h1,
    line_geom hp.1 hb hW, noBranch_lines hp.1 hb (-y) (-y') (pathAngle p s), contact_good hp.1 hb hW'] with g g1 g2 g3 g4 g5 g6 g7 g8
  refine ⟨g1, g2, ?_, fun Y hY e => ?_, fun τ hτ Y e => ?_⟩
  · rw [g3, g4]
    exact g7 _ _ (g3 ▸ g1.simple) (g4 ▸ g2.simple)
  · obtain ⟨-, -, -, h2, -⟩ := g5
    rw [g3] at e
    have hm : realPt Y ∈ halfD c ε := ⟨(Y:ℂ), ⟨by simp, by rw [← Complex.ofReal_add, Complex.norm_real, Real.norm_eq_abs]; exact hY⟩, rfl⟩
    have h3 := exit_end g6.2.2 (e ▸ hm)
    set L := (I.edgeSteps p c ε).line p.q (-y) (pathAngle p s) g with hL
    have h4 : (L.through (halfD c ε)ᶜ).run 1 = L.run 1 :=
      (N1_1.part_run L (N37_3.firstTime_mem L (halfD c ε)ᶜ) (s := 1) ⟨zero_le_one, le_rfl⟩).trans (by rw [h3, mul_one])
    have h5 := h4.symm.trans e
    rcases h2 with h2 | ⟨Y', h2, h6⟩
    · exact absurd (h2.symm.trans h5) (OnePoint.infty_ne_coe _)
    · have h7 : (Y':ℂ) = Y := OnePoint.coe_injective (h2.symm.trans h5)
      obtain rfl : Y' = Y := by exact_mod_cast h7
      exact h6
  · rw [g4] at e
    set L := (I.edgeSteps p c ε).line p.q (-y') (pathAngle p s) g with hL
    have hT := N37_3.firstTime_mem L (halfD c ε)ᶜ
    have h4 := N1_1.part_run L hT (s := τ) ⟨hτ.1.le, hτ.2.le⟩
    have hpos : 0 < L.firstTime (halfD c ε)ᶜ := by
      rcases hT.1.eq_or_lt with h0 | h0
      · exfalso
        have h5 : ∀ u ∈ unitInterval, (L.through (halfD c ε)ᶜ).run u = L.run 0 := fun u hs => by
          refine (N1_1.part_run L hT hs).trans ?_
          rw [← h0, zero_mul]
        have h6 := g4 ▸ g2.simple
        exact zero_ne_one (h6 ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩
          ((h5 0 ⟨le_rfl, zero_le_one⟩).trans (h5 1 ⟨zero_le_one, le_rfl⟩).symm))
      · exact h0
    refine g8 _ ⟨mul_pos hpos hτ.1, ?_⟩ Y (h4.symm.trans e)
    exact (mul_lt_of_lt_one_right hpos hτ.2).trans_le hT.2

end IGBlueprint.Lib.N79_1Sty
