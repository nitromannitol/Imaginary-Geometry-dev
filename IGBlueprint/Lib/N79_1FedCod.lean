import IGBlueprint.Lib.N79_1FedOne
import IGBlueprint.Lib.N79_1FedEvt
import IGBlueprint.Lib.N24_2FinRest
import IGBlueprint.Lib.N24_1FinFun

/-!
# `follows_edge` of node 79.1: what depends only on the past

Two paths with the same code at the time `s` have the same charts at this time. `rat_all`: closed conditions on rational times.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N79_1Fed

open IGBlueprint IGBlueprint.QLines IGBlueprint.AnnularCut
open IGBlueprint.Lib.N24_2Fin (cod Gp decode_cod stp stp_W atCut_stp inv_stp rechart_congr)
open IGBlueprint.Lib.N23_1 (radialCoverInv radialCoverTip)

variable {p : PairParameters} {I : AnnularCut} {o : Opening} {x δ r₁ : ℝ} {r r' : Radial} {s : ℝ≥0} {Υ : ℂ → ℂ} {φ : DiskField}

/-- A closed condition on the rational times up to a rational time holds for all times. -/
theorem rat_all {s : ℚ≥0} {C : Set ℝ≥0} (hC : IsClosed C) (h : ∀ u : ℚ≥0, u ≤ s → (u : ℝ≥0) ∈ C) {u : ℝ≥0} (hu : u ≤ s) : u ∈ C := by
  rcases hu.eq_or_lt with e | hlt
  · rw [e]; exact h s le_rfl
  · have h0 : {v : ℝ≥0 | ∃ q : ℚ≥0, q ≤ s ∧ (q : ℝ≥0) = v} ⊆ C := by rintro _ ⟨q, hq, rfl⟩; exact h q hq
    refine closure_minimal h0 hC ?_
    rw [Metric.mem_closure_iff]
    intro ε hε
    obtain ⟨q, h1, h2⟩ := N24_1Fin.exists_nnrat_btwn' (show u < min (s : ℝ≥0) (u + ⟨ε, hε.le⟩) from
      lt_min hlt (lt_add_of_pos_right u (show (0 : ℝ≥0) < ⟨ε, hε.le⟩ from hε)))
    refine ⟨q, ⟨q, by exact_mod_cast (h2.trans_le (min_le_left _ _)).le, rfl⟩, ?_⟩
    have h3 := h2.trans_le (min_le_right _ _)
    rw [NNReal.dist_eq, abs_lt]
    have h4 : (u : ℝ) < ((q : ℝ≥0) : ℝ) := NNReal.coe_lt_coe.2 h1
    have h5 : ((q : ℝ≥0) : ℝ) < u + ε := NNReal.coe_lt_coe.2 h3
    constructor <;> linarith

/-- Two paths which agree up to the time `s`. -/
structure Same (r r' : Radial) (s : ℝ≥0) : Prop where
  W : ∀ u ≤ s, r.W u = r'.W u
  inv : r.inv s = r'.inv s
  cut : ∀ a : CircleWord, r.atCut a s = r'.atCut a s

theorem same_of_cod {q μ : ℝ} {a : CircleWord} (h : Gp q μ a r) (h' : Gp q μ a r') (e : cod s r = cod s r') : Same r r' s := by
  have h1 : stp s r = stp s r' := by rw [← decode_cod h.cset h.life, ← decode_cod h'.cset h'.life, e]
  refine ⟨fun u hu => ?_, ?_, fun a => ?_⟩
  · rw [← stp_W hu r, ← stp_W hu r', h1]
  · rw [← inv_stp le_rfl r, ← inv_stp le_rfl r', h1]
  · rw [← atCut_stp le_rfl r a, ← atCut_stp le_rfl r' a, h1]

theorem Same.cover (h : Same r r' s) : radialCoverInv r.W s = radialCoverInv r'.W s := N28_1Fin.radialCoverInv_congr h.inv

theorem Same.symm (h : Same r r' s) : Same r' r s := ⟨fun u hu => (h.W u hu).symm, h.inv.symm, fun a => (h.cut a).symm⟩

theorem Same.chart (h : Same r r' s) (hc : IsCht p I r s o Υ x δ) : IsCht p I r' s o Υ x δ where
  cht := hc.cht
  sub := hc.sub
  read z hz h0 := by rw [← h.inv, ← h.cover]; exact hc.read z hz h0
  field c ε h1 h2 h3 := by
    obtain ⟨Φ, a, hB, hf⟩ := hc.field c ε h1 h2 h3
    exact ⟨Φ, a, hB, fun φ => by rw [← rechart_congr h.inv]; exact hf φ⟩

theorem Same.off (h : Same r r' s) {b : ℂ} (hb : OffT r s b) : OffT r' s b := fun u hu k e => hb u hu k (by
  rw [e]; congr 1
  unfold radialCoverTip
  rw [h.W u hu]
  exact congrFun (N28_1Fin.radialCoverInv_congr (N23_1.radialInv_eq_of_prefix fun v hv => (h.W v (hv.trans hu)).symm)) _)

theorem Same.run (h : Same r r' s) {r'' : Radial} {t m₁ m₂ : ℝ} (hc : CapRun p I r₁ r s o φ r'' t m₁ m₂) : CapRun p I r₁ r' s o φ r'' t m₁ m₂ := by
  obtain ⟨Υ, x', δ', h1, h2⟩ := hc
  exact ⟨Υ, x', δ', h.chart h1, h2⟩

end IGBlueprint.Lib.N79_1Fed
