import IGBlueprint.Lib.N2_5Stage

/-!
# Node 2.5, the uncovered case, through a zero-weight mark at the seed

In the uncovered case of node 2.5 the point `x` is a nearest mark of its side. Lemma G12 in
Leo's library (`ae_trace_ne_of_rightCovered2` / `ae_trace_ne_of_leftCovered2`, valid for every
`κ > 0`) needs a mark of the same side strictly nearer than `x`. A zero-weight mark at `0⁺`
(resp. `0⁻`) provides one. Its force coordinate is the right (resp. left) edge `g_t(0^±)` of the
hull. Inserting it changes neither the driving equation nor any cumulative weight.

* `SeedMarkStatement` (**named input, not proved here**): every integrated evolution whose right
  (resp. left) marks are all off the seed extends, with the same driver, Brownian motion and
  lifetime, to an integrated evolution of the word with a zero-weight mark at `0` inserted first
  on that side. This is Leo's `Supp7.G12.G12SeedMarkStatement` (G12Rem3.lean), stated there for
  `κ < 4` and on the right only, here for every `κ > 0` and on both sides.
* `ae_ne_of_runs_uncovered`: on an experiment, the uncovered case from the input.
* `n2_5_uncovered_of_seed`, `n2_5_of_seed`: node 2.5 from the input.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Finset
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N2_5

open IGBlueprint

/-- **Named input: the seed coordinate as a zero-weight mark** (not proved). For every `κ > 0`,
on the right and on the left. -/
def SeedMarkStatement : Prop :=
  (∀ κ : ℝ, 0 < κ → ∀ {nL nR : ℕ} (xL : Fin nL → ℝ) (xR : Fin nR → ℝ) (ρL : Fin nL → ℝ)
    (ρR : Fin nR → ℝ), InteractingSLE.IsOrderedForceWord xL xR → (∀ i, 0 < xR i) →
    ∀ {Ω : Type} {mΩ : MeasurableSpace Ω} (P : Measure Ω) [IsProbabilityMeasure P]
      (𝓕 : Filtration ℝ≥0 mΩ) (W : ℝ≥0 → Ω → ℝ) (VL : Fin nL → ℝ≥0 → Ω → ℝ)
      (VR : Fin nR → ℝ≥0 → Ω → ℝ) (B : ℝ≥0 → Ω → ℝ) (ζ : Ω → ℝ≥0∞),
      InteractingSLE.IsIntegratedSLEEvolution κ xL xR ρL ρR P 𝓕 W VL VR B ζ →
    ∃ V : ℝ≥0 → Ω → ℝ, InteractingSLE.IsIntegratedSLEEvolution κ xL
      (Fin.cons (0 : ℝ) xR : Fin (nR + 1) → ℝ) ρL (Fin.cons (0 : ℝ) ρR : Fin (nR + 1) → ℝ) P 𝓕 W VL
      (Fin.cons V VR : Fin (nR + 1) → ℝ≥0 → Ω → ℝ) B ζ) ∧
  (∀ κ : ℝ, 0 < κ → ∀ {nL nR : ℕ} (xL : Fin nL → ℝ) (xR : Fin nR → ℝ) (ρL : Fin nL → ℝ)
    (ρR : Fin nR → ℝ), InteractingSLE.IsOrderedForceWord xL xR → (∀ i, xL i < 0) →
    ∀ {Ω : Type} {mΩ : MeasurableSpace Ω} (P : Measure Ω) [IsProbabilityMeasure P]
      (𝓕 : Filtration ℝ≥0 mΩ) (W : ℝ≥0 → Ω → ℝ) (VL : Fin nL → ℝ≥0 → Ω → ℝ)
      (VR : Fin nR → ℝ≥0 → Ω → ℝ) (B : ℝ≥0 → Ω → ℝ) (ζ : Ω → ℝ≥0∞),
      InteractingSLE.IsIntegratedSLEEvolution κ xL xR ρL ρR P 𝓕 W VL VR B ζ →
    ∃ V : ℝ≥0 → Ω → ℝ, InteractingSLE.IsIntegratedSLEEvolution κ
      (Fin.cons (0 : ℝ) xL : Fin (nL + 1) → ℝ) xR (Fin.cons (0 : ℝ) ρL : Fin (nL + 1) → ℝ) ρR P 𝓕 W
      (Fin.cons V VL : Fin (nL + 1) → ℝ≥0 → Ω → ℝ) VR B ζ)

/-- A first right mark at `0` keeps a word ordered. -/
theorem ordered_cons_zero_right {nL nR : ℕ} {xL : Fin nL → ℝ} {xR : Fin nR → ℝ}
    (hord : InteractingSLE.IsOrderedForceWord xL xR) :
    InteractingSLE.IsOrderedForceWord xL (Fin.cons (0 : ℝ) xR : Fin (nR + 1) → ℝ) := by
  refine ⟨hord.1, hord.2.1, ?_, ?_⟩
  · intro i j hij
    induction i using Fin.cases with
    | zero =>
      rw [Fin.cons_zero]
      induction j using Fin.cases with
      | zero => rw [Fin.cons_zero]
      | succ j => rw [Fin.cons_succ]; exact hord.2.2.2 j
    | succ i =>
      induction j using Fin.cases with
      | zero => exact absurd hij (not_le.2 (Fin.succ_pos i))
      | succ j =>
        rw [Fin.cons_succ, Fin.cons_succ]
        exact hord.2.2.1 (Fin.succ_le_succ_iff.1 hij)
  · intro i
    induction i using Fin.cases with
    | zero => rw [Fin.cons_zero]
    | succ i => rw [Fin.cons_succ]; exact hord.2.2.2 i

/-- A first left mark at `0` keeps a word ordered. -/
theorem ordered_cons_zero_left {nL nR : ℕ} {xL : Fin nL → ℝ} {xR : Fin nR → ℝ}
    (hord : InteractingSLE.IsOrderedForceWord xL xR) :
    InteractingSLE.IsOrderedForceWord (Fin.cons (0 : ℝ) xL : Fin (nL + 1) → ℝ) xR := by
  refine ⟨?_, ?_, hord.2.2.1, hord.2.2.2⟩
  · intro i j hij
    induction i using Fin.cases with
    | zero =>
      rw [Fin.cons_zero]
      induction j using Fin.cases with
      | zero => rw [Fin.cons_zero]
      | succ j => rw [Fin.cons_succ]; exact hord.2.1 j
    | succ i =>
      induction j using Fin.cases with
      | zero => exact absurd hij (not_le.2 (Fin.succ_pos i))
      | succ j =>
        rw [Fin.cons_succ, Fin.cons_succ]
        exact hord.1 (Fin.succ_le_succ_iff.1 hij)
  · intro i
    induction i using Fin.cases with
    | zero => rw [Fin.cons_zero]
    | succ i => rw [Fin.cons_succ]; exact hord.2.1 i

/-- A zero-weight first mark does not change a cumulative weight. -/
theorem sum_cons_zero (n : ℕ) (x ρ : Fin n → ℝ) (p : ℝ → Prop) [DecidablePred p] :
    ∑ i ∈ univ.filter (fun i => p ((Fin.cons (0 : ℝ) x : Fin (n + 1) → ℝ) i)),
        (Fin.cons (0 : ℝ) ρ : Fin (n + 1) → ℝ) i =
      ∑ i ∈ univ.filter (fun i => p (x i)), ρ i := by
  rw [Finset.sum_filter, Finset.sum_filter, Fin.sum_univ_succ]
  simp

/-- With no mark of the old word in the filter, only the zero-weight mark remains. -/
theorem sum_cons_zero_eq_zero (n : ℕ) (x ρ : Fin n → ℝ) (p : ℝ → Prop) [DecidablePred p]
    (hno : ∀ i, ¬ p (x i)) :
    ∑ i ∈ univ.filter (fun i => p ((Fin.cons (0 : ℝ) x : Fin (n + 1) → ℝ) i)),
        (Fin.cons (0 : ℝ) ρ : Fin (n + 1) → ℝ) i = 0 := by
  rw [sum_cons_zero n x ρ p, Finset.sum_filter]
  simp [hno]

/-- **The uncovered case of node 2.5 on an experiment**, from the seed input. -/
theorem ae_ne_of_runs_uncovered (hseed : SeedMarkStatement) {q : ℝ} {w : Word} {s : Side} {x : ℝ}
    (hq : 0 < q) (hw : w.ordered) (hsep : x ∈ s.ray) (hnone : ¬ ∃ y ∈ w.sites s, |y| < |x|)
    (hn : crit q < w.cum s |x|) {e : Experiment} {X : e.space → Stage}
    (hR : Runs q w e.law X) :
    ∀ᵐ ω ∂e.law, ∀ t : ℝ≥0, (t : ℝ≥0∞) ≤ (X ω).life → (X ω).η t ≠ (x : ℂ) := by
  obtain ⟨-, ⟨F, B, hP, hE⟩, hae⟩ := hR
  haveI := hP
  have hc : crit q = q / 2 - 4 := rfl
  cases s with
  | right =>
    have hx0 : 0 < x := by simpa [Side.ray, Side.sign] using hsep
    have hxa : |x| = x := abs_of_pos hx0
    have hpos : ∀ i, 0 ≤ w.xR i := hw.2.2.2
    have hcum : ∀ r, w.cum .right r =
        ∑ i : Fin w.right.length, if |w.xR i| ≤ r then w.ρR i else 0 := fun r => rfl
    have hS : q / 2 - 4 < ∑ i ∈ Finset.univ.filter (fun i => w.xR i ≤ x), w.ρR i := by
      rw [Finset.sum_filter, ← hc]
      convert hn using 1
      rw [hcum, hxa]
      refine Finset.sum_congr rfl fun i _ => if_congr ?_ rfl rfl
      rw [abs_of_nonneg (hpos i)]
    have hno : ∀ i, ¬ w.xR i < x := by
      intro i hi
      have hmem : w.xR i ∈ w.sites .right :=
        ⟨(w.right.get i).2, by
          show w.right.get i ∈ w.right
          exact List.mem_iff_get.2 ⟨i, rfl⟩⟩
      exact hnone ⟨w.xR i, hmem, by rw [abs_of_nonneg (hpos i), hxa]; exact hi⟩
    have hpos' : ∀ i, 0 < w.xR i := fun i => lt_of_lt_of_le hx0 (not_lt.1 (hno i))
    obtain ⟨V, hE'⟩ := hseed.1 q hq w.xL w.xR w.ρL w.ρR hw hpos' e.law F _ _ _ B _ hE
    have hS2 : q / 2 - 4 < ∑ i ∈ univ.filter
        (fun i => (Fin.cons (0 : ℝ) w.xR : Fin (w.right.length + 1) → ℝ) i ≤ x),
        (Fin.cons (0 : ℝ) w.ρR : Fin (w.right.length + 1) → ℝ) i := by
      rw [sum_cons_zero w.right.length w.xR w.ρR (fun r => r ≤ x)]
      exact hS
    have hcov : InteractingSLE.Supp7.G12.RightCovered2
        (Fin.cons (0 : ℝ) w.xR : Fin (w.right.length + 1) → ℝ)
        (Fin.cons (0 : ℝ) w.ρR : Fin (w.right.length + 1) → ℝ) x := by
      refine ⟨⟨0, by rw [Fin.cons_zero]; exact hx0⟩, ?_⟩
      rw [sum_cons_zero_eq_zero w.right.length w.xR w.ρR (fun r => r < x) hno]
      norm_num
    have h := InteractingSLE.Supp7.G12.ae_trace_ne_of_rightCovered2 (η := fun ω => (X ω).η)
      hq (ordered_cons_zero_right hw) hE' (by filter_upwards [hae] with ω hω using hω.2.1)
      hx0 hS2 hcov
    filter_upwards [h] with ω hω t ht
    exact hω t ht
  | left =>
    have hx0 : x < 0 := by simpa [Side.ray, Side.sign] using hsep
    have hxa : |x| = -x := abs_of_neg hx0
    have hneg : ∀ i, w.xL i ≤ 0 := hw.2.1
    have hcum : ∀ r, w.cum .left r =
        ∑ i : Fin w.left.length, if |w.xL i| ≤ r then w.ρL i else 0 := fun r => rfl
    have hS : q / 2 - 4 < ∑ i ∈ Finset.univ.filter (fun i => x ≤ w.xL i), w.ρL i := by
      rw [Finset.sum_filter, ← hc]
      convert hn using 1
      rw [hcum, hxa]
      refine Finset.sum_congr rfl fun i _ => if_congr ?_ rfl rfl
      rw [abs_of_nonpos (hneg i)]
      constructor <;> intro h <;> linarith
    have hno : ∀ i, ¬ x < w.xL i := by
      intro i hi
      have hmem : w.xL i ∈ w.sites .left :=
        ⟨(w.left.get i).2, by
          show w.left.get i ∈ w.left
          exact List.mem_iff_get.2 ⟨i, rfl⟩⟩
      exact hnone ⟨w.xL i, hmem, by rw [abs_of_nonpos (hneg i), hxa]; linarith⟩
    have hneg' : ∀ i, w.xL i < 0 := fun i => lt_of_le_of_lt (not_lt.1 (hno i)) hx0
    obtain ⟨V, hE'⟩ := hseed.2 q hq w.xL w.xR w.ρL w.ρR hw hneg' e.law F _ _ _ B _ hE
    have hS2 : q / 2 - 4 < ∑ i ∈ univ.filter
        (fun i => x ≤ (Fin.cons (0 : ℝ) w.xL : Fin (w.left.length + 1) → ℝ) i),
        (Fin.cons (0 : ℝ) w.ρL : Fin (w.left.length + 1) → ℝ) i := by
      rw [sum_cons_zero w.left.length w.xL w.ρL (fun r => x ≤ r)]
      exact hS
    have hcov : InteractingSLE.Supp7.G12.LeftCovered2
        (Fin.cons (0 : ℝ) w.xL : Fin (w.left.length + 1) → ℝ)
        (Fin.cons (0 : ℝ) w.ρL : Fin (w.left.length + 1) → ℝ) x := by
      refine ⟨⟨0, by rw [Fin.cons_zero]; exact hx0⟩, ?_⟩
      rw [sum_cons_zero_eq_zero w.left.length w.xL w.ρL (fun r => x < r) hno]
      norm_num
    have h := InteractingSLE.Supp7.G12.ae_trace_ne_of_leftCovered2 (η := fun ω => (X ω).η)
      hq (ordered_cons_zero_left hw) hE' (by filter_upwards [hae] with ω hω using hω.2.1)
      hx0 hS2 hcov
    filter_upwards [h] with ω hω t ht
    exact hω t ht

/-- **Node 2.5 when `x` is a nearest mark of its side**, from the seed input. -/
theorem n2_5_uncovered_of_seed (hseed : SeedMarkStatement) (q : ℝ) (w : Word) (s : Side) (x : ℝ)
    (hq : 0 < q) (hw : w.ordered) (hsep : x ∈ s.ray) (hnone : ¬ ∃ y ∈ w.sites s, |y| < |x|)
    (hn : crit q < w.cum s |x|) :
    ∀ᵐ a ∂stageLaw q w, ∀ t, a.toDrive.swallows x t → a.η t ≠ (x : ℂ) := by
  have hμ : IsStageLaw q w (stageLaw q w) :=
    Classical.epsilon_spec (IGBlueprint.Lib.StageLaw.exists_isStageLaw hq hw)
  filter_upwards [ae_of_runs hμ x fun e X hR =>
    ae_ne_of_runs_uncovered hseed hq hw hsep hnone hn hR] with a ha t ht
  exact ha t ht.2.1

/-- **Node 2.5** (the statement of `n2_5` in S02Path.lean) from the seed input. -/
theorem n2_5_of_seed (hseed : SeedMarkStatement) (q : ℝ) (w : Word) (s : Side) (x : ℝ)
    (hq : 0 < q) (hw : w.ordered) (hx : x ∈ w.sites s) (hsep : x ∈ s.ray)
    (hprev : w.nearerLegal s x) (hn : crit q < w.cum s |x|) :
    ∀ᵐ a ∂stageLaw q w, ∀ t, a.toDrive.swallows x t → a.η t ≠ (x : ℂ) := by
  by_cases hcov : ∃ y ∈ w.sites s, |y| < |x|
  · exact n2_5_covered q w s x hq hw hsep hcov hprev hn
  · exact n2_5_uncovered_of_seed hseed q w s x hq hw hsep hcov hn


end IGBlueprint.Lib.N2_5
