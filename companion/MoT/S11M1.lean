import MoT.S11M1G

/-!
# Piece 11.M1: equal lengths on the slit of the marked reverse flow, before the collision (text Lemma 11.2, `l:matchfinite`)

The proof does not use that the gap vanishes at `T`.
Nothing open is used: 7.3 (`S07C.chord_force`) and 10 (`S10.equal_lengths`) are proved.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open QuantumZipper (zeroMinus zeroPlus)
open scoped NNReal ENNReal Real Classical

namespace MoT.S11M1

open Anc Sk11

/-- **11.M1 (text Lemma 11.2, `13-roots.tex` 179 to 212), before the collision.** For the marked reverse driver with force `k + 2 - w` at `-1`,
and `H = F_{0,T}^*(G - θ_* log|z|)`: almost surely for all `0 < t < T` the two accesses `a_t < 0 < b_t` of the root of the slit of `F_{0,t}` lie to
the right of `-1`, and `[a_t,0]`, `[0,b_t]` have the same quantum length. -/
theorem equal_lengths {γ w : ℝ} (hγ : γ ∈ Ioo 0 2) (hw : γ ^ 2 / 2 < w) {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 mΩ} {B U V : ℝ≥0 → Ω → ℝ} {T : Ω → ℝ≥0} {G : Ω → HField}
    (hD : Anc7.Driver γ (γ ^ 2 + 2 - w) P 𝓕 B U V T) (h0 : ∀ᵐ ω ∂P, U 0 ω = 0 ∧ V 0 ω = -1)
    (hT : ∀ᵐ ω ∂P, ∀ t < T ω, V t ω < U t ω) (hG : S03F1.IsFree hWin S03F1.kerH P G) (hGm : Measurable G)
    (hi : Indep (⨆ t, 𝓕 t) (MeasurableSpace.comap G inferInstance) P) :
    ∀ᵐ ω ∂P, ∀ t : ℝ, 0 < t → t < T ω →
      -1 < zeroMinus (Anc7.line U ω) t ∧ zeroMinus (Anc7.line U ω) t < 0 ∧ 0 < zeroPlus (Anc7.line U ω) t ∧
      qLenOn γ offTwo (chg γ hWin (S07A.FRev (Anc7.line U ω) 0 (T ω)) (fieldK γ w (G ω)))
          (Icc (zeroMinus (Anc7.line U ω) t) 0) =
        qLenOn γ offTwo (chg γ hWin (S07A.FRev (Anc7.line U ω) 0 (T ω)) (fieldK γ w (G ω)))
          (Icc 0 (zeroPlus (Anc7.line U ω) t)) := by
  have h : ∀ q : ℚ, ∀ᵐ ω ∂P, 0 < (q : ℝ).toNNReal → (q : ℝ).toNNReal < T ω → ∀ t : ℝ, 0 < t → t < ((q : ℝ).toNNReal : ℝ) →
      -1 < zeroMinus (Anc7.line U ω) t ∧ zeroMinus (Anc7.line U ω) t < 0 ∧ 0 < zeroPlus (Anc7.line U ω) t ∧
      qLenOn γ offTwo (chg γ hWin (S07A.FRev (Anc7.line U ω) 0 (T ω)) (fieldK γ w (G ω)))
          (Icc (zeroMinus (Anc7.line U ω) t) 0) =
        qLenOn γ offTwo (chg γ hWin (S07A.FRev (Anc7.line U ω) 0 (T ω)) (fieldK γ w (G ω)))
          (Icc 0 (zeroPlus (Anc7.line U ω) t)) := fun q => by
    by_cases hq : 0 < (q : ℝ).toNNReal
    · filter_upwards [at_time (w := w) hγ hD h0 hT hG hGm hi hq] with ω h _ using h
    · exact ae_of_all _ fun ω h => absurd h hq
  filter_upwards [ae_all_iff.2 h] with ω hω t ht htT
  obtain ⟨q, h1, h2⟩ := exists_rat_btwn htT
  have hq : (0 : ℝ) < q := ht.trans h1
  refine hω q (Real.toNNReal_pos.2 hq) (NNReal.coe_lt_coe.1 (by rwa [Real.coe_toNNReal _ hq.le])) t ht ?_
  rwa [Real.coe_toNNReal _ hq.le]

end MoT.S11M1
