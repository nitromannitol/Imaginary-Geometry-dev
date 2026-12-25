import MoT.Sk03Join

/-! # DMS 1.3 (remark: linearity of the weights) -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT

/-- The `2n+1` sectors of the remark: `n` of weight `W₀` (between the two sides of one walk) and
`n+1` of weight `2`, alternately, beginning and ending with weight `2`. -/
def walkWeights (W₀ : ℝ) (n : ℕ) (i : Fin (2 * n + 1)) : ℝ := if Even i.1 then 2 else W₀

/-- The boundary KPZ formula: "the Euclidean exponent is `k Δ²/4 + (1 - k/4) Δ`" (text, end of §15). -/
def kpz (k Δ : ℝ) : ℝ := k * Δ ^ 2 / 4 + (1 - k / 4) * Δ

/-- **DMS 1.3**, first part: weights add for finitely many sectors. The `n` curves are flow lines of
one field, independent of the wedge (in a thin wedge: one independent field in each bead). The
`n + 1` sectors are independent wedges with the weights `w i`. -/
theorem item1_3 (γ : ℝ) (hγ : γ ∈ Ioo 0 2) (n : ℕ) (w : Fin (n + 1) → ℝ) (hw : ∀ i, 0 < w i) :
    HasLawOn (rawDecorated γ (∑ i, w i) (fanLaw γ w)) (fun r i => sector γ i r)
      (Measure.pi fun i => wedge γ (w i)) :=
  MoT.Sk03.dms1_3 γ hγ n w hw

/-- The total weight: "`n W₀ + 2 (n + 1)`". -/
theorem sum_walkWeights (W₀ : ℝ) (n : ℕ) : ∑ i, walkWeights W₀ n i = n * W₀ + 2 * (n + 1) := by
  unfold walkWeights
  rw [Fin.sum_univ_eq_sum_range (fun i : ℕ => if Even i then (2 : ℝ) else W₀)]
  induction n with
  | zero => simp
  | succ n ih =>
    have h1 : ¬ Even (2 * n + 1) := by simp
    have h2 : Even (2 * n + 1 + 1) := ⟨n + 1, by ring⟩
    rw [show 2 * (n + 1) + 1 = 2 * n + 1 + 1 + 1 by ring, Finset.sum_range_succ,
      Finset.sum_range_succ, ih, ite_eq_right h1, ite_eq_left h2]
    push_cast; ring

/-- **DMS 1.3**, second part, a corollary of the first. For the sectors of `n` walks the total weight is
`V = n W₀ + 2 (n + 1)`, so `Δ = (V - 2)/k = n (W₀ + 2)/k` is linear in `n`; and the wedge of weight
`V` is cut by the fan into these independent sectors. The scaling scenario for random walks in the
remark is a prediction (`paper/README.md`); it is neither stated nor assumed here. -/
theorem item1_3_exponent (γ W₀ : ℝ) (hγ : γ ∈ Ioo 0 2) (hW : 0 < W₀) (n : ℕ) :
    ∑ i, walkWeights W₀ n i = n * W₀ + 2 * (n + 1) ∧
    (n * W₀ + 2 * (n + 1) - 2) / γ ^ 2 = n * ((W₀ + 2) / γ ^ 2) ∧
    HasLawOn (rawDecorated γ (n * W₀ + 2 * (n + 1)) (fanLaw γ (walkWeights W₀ n)))
      (fun r i => sector γ i r) (Measure.pi fun i => wedge γ (walkWeights W₀ n i)) := by
  refine ⟨sum_walkWeights W₀ n, by ring, ?_⟩
  rw [← sum_walkWeights W₀ n]
  refine MoT.Sk03.dms1_3 γ hγ (2 * n) (walkWeights W₀ n) fun i => ?_
  unfold walkWeights; split_ifs
  · exact two_pos
  · exact hW

/-- **DMS 1.3**, the comparison. At `k = 8/3` the KPZ formula takes the linear exponent `Δ = n` to the
half-plane exponent `n(2n+1)/3` of `n` mutually avoiding Brownian motions. -/
theorem item1_3_kpz (n : ℕ) : kpz (8 / 3) n = n * (2 * n + 1) / 3 := by
  unfold kpz; ring

end MoT
