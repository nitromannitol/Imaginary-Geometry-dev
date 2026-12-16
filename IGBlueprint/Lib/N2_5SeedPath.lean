import IGBlueprint.Lib.N2_5Seed
import InteractingSLE.Spec.Sec4.RepulsionNoncollision

/-!
# The seed mark: inserting a zero-weight coordinate

`SeedMarkStatement` (N2_5Seed.lean) asks to extend an integrated evolution by a zero-weight mark
at the seed `0⁺` (resp. `0⁻`). This file does the bookkeeping:

* `SeedPath w vR v ζ`: the pathwise properties of the new coordinate `v` (start at `0`,
  continuity, `w ≤ v ≤ vR i`, integrable reciprocal gap, `v_t = ∫₀ᵗ 2/(v − w)`, null collision set);
* `path_cons`, `evolution_cons`: with such a coordinate, the word with the zero-weight mark
  `(0; xR)`, `(0; ρR)` is an integrated path / evolution with the same driver, Brownian motion and
  lifetime (the weight `0` changes neither the driving equation nor any threshold sum);
* `SeedCoordStatement` (**named input, not proved**): on the right, an adapted coordinate with
  `SeedPath` exists almost surely;
* `seedMark_of_coord`: `SeedCoordStatement → SeedMarkStatement`, the left side by reflection
  (`IsIntegratedSLEEvolution.reflect`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Finset
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N2_5

open InteractingSLE

/-- The pathwise properties of an inserted right coordinate at the seed. -/
def SeedPath {nR : ℕ} (w : ℝ≥0 → ℝ) (vR : Fin nR → ℝ≥0 → ℝ) (v : ℝ≥0 → ℝ) (ζ : ℝ≥0∞) : Prop :=
  v 0 = 0 ∧ ContinuousOn v {t | (t : ℝ≥0∞) < ζ} ∧
  (∀ t : ℝ≥0, (t : ℝ≥0∞) < ζ → w t ≤ v t ∧ ∀ i, v t ≤ vR i t) ∧
  (∀ t : ℝ≥0, (t : ℝ≥0∞) < ζ →
    IntervalIntegrable (fun s : ℝ => (w s.toNNReal - v s.toNNReal)⁻¹) volume 0 t) ∧
  (∀ t : ℝ≥0, (t : ℝ≥0∞) < ζ → v t = ∫ s in (0 : ℝ)..t, 2 / (v s.toNNReal - w s.toNNReal)) ∧
  volume {s : ℝ | 0 ≤ s ∧ (s.toNNReal : ℝ≥0∞) < ζ ∧ w s.toNNReal = v s.toNNReal} = 0

theorem sum_filter_cons_zero_right {n : ℕ} (ρ : Fin n → ℝ) (u : Fin (n + 1) → ℝ) (w₀ : ℝ) :
    ∑ i ∈ univ.filter (fun i => u i = w₀), (Fin.cons (0 : ℝ) ρ : Fin (n + 1) → ℝ) i =
      ∑ i ∈ univ.filter (fun i => u i.succ = w₀), ρ i := by
  rw [Finset.sum_filter, Finset.sum_filter, Fin.sum_univ_succ]
  simp

theorem threshold_cons_iff {nL nR : ℕ} (ρL : Fin nL → ℝ) (ρR : Fin nR → ℝ) (w₀ : ℝ)
    (vL : Fin nL → ℝ) (u : Fin (nR + 1) → ℝ) :
    ForceWord.ThresholdCondition ρL (Fin.cons (0 : ℝ) ρR : Fin (nR + 1) → ℝ) w₀ vL u ↔
      ForceWord.ThresholdCondition ρL ρR w₀ vL (fun i => u i.succ) := by
  unfold ForceWord.ThresholdCondition
  rw [sum_filter_cons_zero_right]

section Path

variable {a : ℝ} {nL nR : ℕ} {xL : Fin nL → ℝ} {xR : Fin nR → ℝ} {ρL : Fin nL → ℝ}
  {ρR : Fin nR → ℝ} {w : ℝ≥0 → ℝ} {vL : Fin nL → ℝ≥0 → ℝ} {vR : Fin nR → ℝ≥0 → ℝ}
  {b : ℝ≥0 → ℝ} {ζ : ℝ≥0∞} {v : ℝ≥0 → ℝ}

/-- **Inserting the seed coordinate into an integrated path.** -/
theorem path_cons (h : IsIntegratedSLEPath a xL xR ρL ρR w vL vR b ζ) (hv : SeedPath w vR v ζ) :
    IsIntegratedSLEPath a xL (Fin.cons (0 : ℝ) xR : Fin (nR + 1) → ℝ) ρL
      (Fin.cons (0 : ℝ) ρR : Fin (nR + 1) → ℝ) w vL
      (Fin.cons v vR : Fin (nR + 1) → ℝ≥0 → ℝ) b ζ := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19,
    h20⟩ := h
  obtain ⟨v0, vc, vle, vint, veq, vnull⟩ := hv
  refine ⟨h1, h2, ?_, h4, h5, ?_, h7, h8, ?_, ?_, h11, ?_, ?_, h14, ?_, h16, ?_, ?_, ?_, ?_⟩
  · intro i
    induction i using Fin.cases with
    | zero => simpa using v0
    | succ j => simpa using h3 j
  · intro i
    induction i using Fin.cases with
    | zero => simpa using vc
    | succ j => simpa using h6 j
  · intro t ht i
    induction i using Fin.cases with
    | zero => simpa using (vle t ht).1
    | succ j => simpa using h9 t ht j
  · intro t ht i j hij
    dsimp only
    induction i using Fin.cases with
    | zero =>
      induction j using Fin.cases with
      | zero => exact le_rfl
      | succ j => simpa using (vle t ht).2 j
    | succ i =>
      induction j using Fin.cases with
      | zero => exact absurd hij (not_le.2 (Fin.succ_pos i))
      | succ j => simpa using h10 t ht (Fin.succ_le_succ_iff.1 hij)
  · intro t ht i
    induction i using Fin.cases with
    | zero => simpa using vint t ht
    | succ j => simpa using h12 t ht j
  · intro t ht
    refine (h13 t ht).trans ?_
    rw [Fin.sum_univ_succ]
    simp
  · intro t ht i
    induction i using Fin.cases with
    | zero =>
      simp only [Fin.cons_zero, zero_add]
      exact veq t ht
    | succ j =>
      simp only [Fin.cons_succ]
      exact h15 t ht j
  · intro i
    induction i using Fin.cases with
    | zero =>
      simp only [Fin.cons_zero]
      exact vnull
    | succ j =>
      simp only [Fin.cons_succ]
      exact h17 j
  · intro t ht hth
    refine h18 t ht ?_
    have h' := (threshold_cons_iff ρL ρR (w t) _ _).1 hth
    simpa only [Fin.cons_succ] using h'
  · intro hz
    rw [threshold_cons_iff]
    simpa only [Fin.cons_succ] using h19 hz
  · intro T hT hTζ w₀ vL₀ vR₀ hlim
    have hc : Continuous fun p : ℝ × (Fin nL → ℝ) × (Fin (nR + 1) → ℝ) =>
        (p.1, p.2.1, fun i : Fin nR => p.2.2 i.succ) := by fun_prop
    have hlim' : Tendsto (fun t => (w t, fun i => vL i t, fun i => vR i t)) (𝓝[<] T)
        (𝓝 (w₀, vL₀, fun i => vR₀ i.succ)) := by
      refine ((hc.tendsto _).comp hlim).congr' (Eventually.of_forall fun t => ?_)
      simp only [Function.comp_apply, Fin.cons_succ]
    rw [threshold_cons_iff]
    exact h20 T hT hTζ w₀ vL₀ _ hlim'

end Path

/-- **Inserting the seed coordinate into an integrated evolution.** -/
theorem evolution_cons {a : ℝ} {nL nR : ℕ} {xL : Fin nL → ℝ} {xR : Fin nR → ℝ}
    {ρL : Fin nL → ℝ} {ρR : Fin nR → ℝ} {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {VL : Fin nL → ℝ≥0 → Ω → ℝ}
    {VR : Fin nR → ℝ≥0 → Ω → ℝ} {B : ℝ≥0 → Ω → ℝ} {ζ : Ω → ℝ≥0∞} {V : ℝ≥0 → Ω → ℝ}
    (hE : IsIntegratedSLEEvolution a xL xR ρL ρR P 𝓕 W VL VR B ζ)
    (hVa : AdaptedBefore 𝓕 ζ V)
    (hV : ∀ᵐ ω ∂P, SeedPath (fun t => W t ω) (fun i t => VR i t ω) (fun t => V t ω) (ζ ω)) :
    IsIntegratedSLEEvolution a xL (Fin.cons (0 : ℝ) xR : Fin (nR + 1) → ℝ) ρL
      (Fin.cons (0 : ℝ) ρR : Fin (nR + 1) → ℝ) P 𝓕 W VL
      (Fin.cons V VR : Fin (nR + 1) → ℝ≥0 → Ω → ℝ) B ζ := by
  obtain ⟨hB, hW, hVL, hVR, hpath⟩ := hE
  refine ⟨hB, hW, hVL, fun i => ?_, ?_⟩
  · induction i using Fin.cases with
    | zero => simpa using hVa
    | succ j => simpa using hVR j
  · filter_upwards [hpath, hV] with ω hp hv
    have h := path_cons hp hv
    have e : (fun i t => (Fin.cons V VR : Fin (nR + 1) → ℝ≥0 → Ω → ℝ) i t ω) =
        (Fin.cons (fun t => V t ω) (fun i t => VR i t ω) : Fin (nR + 1) → ℝ≥0 → ℝ) := by
      funext i t
      induction i using Fin.cases with
      | zero => simp
      | succ j => simp
    rw [e]
    exact h

/-- **Named input: the seed coordinate on the right** (not proved). -/
def SeedCoordStatement : Prop :=
  ∀ κ : ℝ, 0 < κ → ∀ {nL nR : ℕ} (xL : Fin nL → ℝ) (xR : Fin nR → ℝ) (ρL : Fin nL → ℝ)
    (ρR : Fin nR → ℝ), IsOrderedForceWord xL xR → (∀ i, 0 < xR i) →
    ∀ {Ω : Type} {mΩ : MeasurableSpace Ω} (P : Measure Ω) [IsProbabilityMeasure P]
      (𝓕 : Filtration ℝ≥0 mΩ) (W : ℝ≥0 → Ω → ℝ) (VL : Fin nL → ℝ≥0 → Ω → ℝ)
      (VR : Fin nR → ℝ≥0 → Ω → ℝ) (B : ℝ≥0 → Ω → ℝ) (ζ : Ω → ℝ≥0∞),
      IsIntegratedSLEEvolution κ xL xR ρL ρR P 𝓕 W VL VR B ζ →
    ∃ V : ℝ≥0 → Ω → ℝ, AdaptedBefore 𝓕 ζ V ∧
      ∀ᵐ ω ∂P, SeedPath (fun t => W t ω) (fun i t => VR i t ω) (fun t => V t ω) (ζ ω)

theorem ordered_reflect {nL nR : ℕ} {xL : Fin nL → ℝ} {xR : Fin nR → ℝ}
    (h : IsOrderedForceWord xL xR) : IsOrderedForceWord (-xR) (-xL) :=
  ⟨fun _ _ hij => neg_le_neg (h.2.2.1 hij), fun i => neg_nonpos.2 (h.2.2.2 i),
    fun _ _ hij => neg_le_neg (h.1 hij), fun i => neg_nonneg.2 (h.2.1 i)⟩

/-- **The seed mark on both sides from the right seed coordinate.** -/
theorem seedMark_of_coord (h : SeedCoordStatement) : SeedMarkStatement := by
  refine ⟨?_, ?_⟩
  · intro κ hκ nL nR xL xR ρL ρR hord hpos Ω mΩ P _ 𝓕 W VL VR B ζ hE
    obtain ⟨V, hVa, hV⟩ := h κ hκ xL xR ρL ρR hord hpos P 𝓕 W VL VR B ζ hE
    exact ⟨V, evolution_cons hE hVa hV⟩
  · intro κ hκ nL nR xL xR ρL ρR hord hneg Ω mΩ P _ 𝓕 W VL VR B ζ hE
    have hE' := hE.reflect
    have hpos' : ∀ i, 0 < (-xL) i := fun i => by
      rw [Pi.neg_apply]
      exact neg_pos.2 (hneg i)
    obtain ⟨V, hVa, hV⟩ := h κ hκ (-xR) (-xL) ρR ρL (ordered_reflect hord) hpos' P 𝓕 (-W)
      (fun i => -VR i) (fun i => -VL i) (-B) ζ hE'
    have hE2 := (evolution_cons hE' hVa hV).reflect
    refine ⟨-V, ?_⟩
    convert hE2 using 1
    all_goals first
      | (funext i
         induction i using Fin.cases with
         | zero => simp
         | succ j => simp)
      | simp

end IGBlueprint.Lib.N2_5

