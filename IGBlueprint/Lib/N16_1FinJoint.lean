import IGBlueprint.Lib.N16_1FinRet
import IGBlueprint.Lib.N15_5Closed

/-!
# Node 16.1: a chord with its left boundary on one space

* `joint_left`: a chord of the adjacent word `(b,a)` together with the left boundary of its image under
  `z ↦ -1/z`;
* `joint_turn`: the same for the part of the chord up to its visit of `-x`, at the critical total weight.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N16_1Fin

open IGBlueprint IGBlueprint.Lib.FlowLineLaw IGBlueprint.Lib.GFFField
open InteractingSLE InteractingSLE.Sec7.StripSysField
open QuantumZipper (chiC)

/-- The weight of the left boundary. -/
def armR (K b : ℝ) : ℝ := -2 + 4 / K * (2 + b)

theorem consts {K : ℝ} (hK : 0 < K) : 0 < sleLambda (16 / K) ∧
    sleLambda K = 4 / K * sleLambda (16 / K) ∧
    Real.pi * chiC (16 / K) = (2 - 8 / K) * sleLambda (16 / K) := by
  have hk : 0 < 16 / K := by positivity
  refine ⟨div_pos Real.pi_pos (Real.sqrt_pos.2 hk), ?_, ?_⟩
  · rw [lam_dual hk (by field_simp)]; congr 1; field_simp; norm_num
  · rw [pi_chi hk]; congr 1; field_simp; ring

theorem left_word {K b a : ℝ} (hK : 0 < K) :
    flowWord (16 / K) (adjData (16 / K) K b a) (returnExcept (adjWord K b a).jumps) (Real.pi / 2) =
      Word.adjacent (16 / K - 4 + 4 / K * a) (armR K b) := by
  obtain ⟨hl, e1, e2⟩ := consts hK
  have e3 : Real.pi / 2 * chiC (16 / K) = (1 - 4 / K) * sleLambda (16 / K) := by
    have : Real.pi / 2 * chiC (16 / K) = (Real.pi * chiC (16 / K)) / 2 := by ring
    rw [this, e2]; ring
  rw [flowWord_two (fun x hx => adjData_neg hx) (fun x hx => adjData_pos hx)]
  have h1 : -(Real.pi * chiC (16 / K) - sleLambda K * (1 + a) + Real.pi / 2 * chiC (16 / K)) /
      sleLambda (16 / K) - 1 = 16 / K - 4 + 4 / K * a := by
    rw [e1, e2, e3]; field_simp; ring
  have h2 : (sleLambda K * (1 + b) - Real.pi * chiC (16 / K) + Real.pi / 2 * chiC (16 / K)) /
      sleLambda (16 / K) - 1 = armR K b := by
    rw [e1, e2, e3, armR]; field_simp; ring
  rw [h1, h2]

theorem turn_word {K b x : ℝ} (hK : 0 < K) :
    flowWord (16 / K) (shiftData K b (K - 6 - b) x) (shiftJumps K b (K - 6 - b) x) (Real.pi / 2) =
      Word.adjacent (-2 - armR K b) (armR K b) := by
  obtain ⟨hl, e1, e2⟩ := consts hK
  have e3 : Real.pi / 2 * chiC (16 / K) = (1 - 4 / K) * sleLambda (16 / K) := by
    have : Real.pi / 2 * chiC (16 / K) = (Real.pi * chiC (16 / K)) / 2 := by ring
    rw [this, e2]; ring
  have hc : ∀ y, shiftData K b (K - 6 - b) x y = sleLambda K * (1 + b) - Real.pi * chiC (16 / K) := by
    intro y
    unfold shiftData
    rcases lt_or_ge (y + x⁻¹) 0 with h | h
    · rw [adjData_neg h, e1, e2]; field_simp; ring
    · exact adjData_nonneg h
  rw [flowWord_two (fun x _ => hc x) (fun x _ => hc x)]
  have h2 : (sleLambda K * (1 + b) - Real.pi * chiC (16 / K) + Real.pi / 2 * chiC (16 / K)) /
      sleLambda (16 / K) - 1 = armR K b := by
    rw [e1, e2, e3, armR]; field_simp; ring
  have h1 : -(sleLambda K * (1 + b) - Real.pi * chiC (16 / K) + Real.pi / 2 * chiC (16 / K)) /
      sleLambda (16 / K) - 1 = -2 - armR K b := by
    rw [← h2]; ring
  rw [h1, h2]

theorem armR_mem {K b : ℝ} (hK : narrow K) (hb : -2 < b) (hb' : b < crit K) :
    armR K b ∈ Ioo (-2) (-(16 / K) / 2) := by
  have hK0 : 0 < K := by linarith [hK.1]
  have hc : crit K = K / 2 - 4 := rfl
  have h4 : 0 < 4 / K := by positivity
  refine ⟨by unfold armR; nlinarith, ?_⟩
  have h : 4 / K * (2 + b) < 4 / K * (K / 2 - 2) := mul_lt_mul_of_pos_left (by linarith) h4
  have e : 4 / K * (K / 2 - 2) = 2 - 8 / K := by field_simp; ring
  have e' : -(16 / K) / 2 = -(8 / K) := by ring
  unfold armR
  linarith

/-- The two paths and the relation of the traces. -/
def LeftOf (A X : Curve) : Prop :=
  A.finiteTrace ⊆ X.finiteTrace ∧ X.finiteTrace ∩ leftSideOf A.finiteTrace = ∅

theorem joint_left {K b a : ℝ} (hK : narrow K) (hb : -2 < b) (ha : -2 < a)
    (hr : (Word.adjacent (16 / K - 4 + 4 / K * a) (armR K b)).legal) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P) (c A : Ω → Curve),
      AEMeasurable c P ∧ AEMeasurable A P ∧ P.map c = adjLaw K b a ∧
      P.map A = adjLaw (16 / K) (16 / K - 4 + 4 / K * a) (armR K b) ∧
      ∀ᵐ ω ∂P, LeftOf (A ω) ((c ω).map exchange) := by
  have hK0 : 0 < K := by linarith [hK.1]
  have hk : 0 < 16 / K := by positivity
  have hk4 : 16 / K < 4 := by rw [div_lt_iff₀ hK0]; linarith [hK.1]
  have hKk : 16 / (16 / K) = K := by field_simp
  have hs := adjWord_isSorted K b a
  have hcf := isCenteredCounterflowDriver_canon hk hs
  have hgff : IsGFFWithBoundaryData (adjWord K b a).gffLaw (canonField (16 / K)) (adjData (16 / K) K b a)
    (returnExcept (adjWord K b a).jumps) := isGFF_canonField _ hs
  obtain ⟨p1, p2, p3⟩ := counterflow_path hk hKk (isPC_adjData K b a) hgff hcf (N7_1.legal_adj hb ha)
    (unshift_word hK0)
  obtain ⟨A, a1, a2, a3⟩ := exists_left hk hk4 (isPC_adjData K b a) hgff hcf (p3.mono fun ω h => h.1)
    (by rw [left_word hK0]; exact hr)
  rw [left_word hK0] at a2
  refine ⟨_, _, (adjWord K b a).gffLaw, inferInstance, _, A, p1, a1, p2, a2, ?_⟩
  filter_upwards [p3, a3] with ω h7 h2
  obtain ⟨-, s, hs, hsW, hsp⟩ := h7
  rw [hsp, LeftOf, hs.completed, hsW]
  exact h2

theorem joint_turn {K b x : ℝ} (hK : narrow K) (hb : -2 < b) (hb' : b < crit K) (hx : 0 < x) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P) (c A : Ω → Curve),
      AEMeasurable c P ∧ AEMeasurable A P ∧ P.map c = adjLaw K b (K - 6 - b) ∧
      P.map A = adjLaw (16 / K) (-2 - armR K b) (armR K b) ∧
      ∀ᵐ ω ∂P, LeftOf (A ω) ((((c ω).through {realPt (-x)}).map (mob x⁻¹)).map exchange) := by
  have hK0 : 0 < K := by linarith [hK.1]
  have hc : crit K = K / 2 - 4 := rfl
  have h4 := hK.1
  have hk : 0 < 16 / K := by positivity
  have hk4 : 16 / K < 4 := by rw [div_lt_iff₀ hK0]; linarith [hK.1]
  have ha : -2 < K - 6 - b := by linarith
  have hr := armR_mem hK hb hb'
  have hl : (Word.adjacent (-2 - armR K b) (armR K b)).legal :=
    N7_1.legal_adj (by linarith [hr.2, hr.1]) hr.1
  obtain ⟨Ω, mΩ, sΩ, P, hP, c, h, W, ζ, h1, h2, h3, h5, -, h6⟩ := ret_space hK hb hb' ha hx
    (N7_1.legal_adj hb ha) (shift_word_crit hK0 hx (by ring))
  obtain ⟨A, a1, a2, a3⟩ := exists_left hk hk4 (isPC_shiftData K b (K - 6 - b) x) h3 h5
    (h6.mono fun ω h => h.1) (by rw [turn_word hK0]; exact hl)
  rw [turn_word hK0] at a2
  refine ⟨Ω, mΩ, P, hP, c, A, h1, a1, h2, a2, ?_⟩
  filter_upwards [h6, a3] with ω h7 h2
  obtain ⟨-, s, hs, hsW, hsp⟩ := h7
  rw [hsp, LeftOf, hs.completed, hsW]
  exact h2

end IGBlueprint.Lib.N16_1Fin
