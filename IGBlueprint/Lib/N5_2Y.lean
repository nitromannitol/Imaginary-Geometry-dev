import IGBlueprint.Lib.N5_2T

/-!
# Node 5.2: every flow-line word is ordered, so every flow line is transient

The force word of the flow line from `x` (Leo's `flowLineXL`, `flowLineXR`) lists the seed mark
`0` and then the jumps of the boundary data beyond `x`, in order, moved to the chart `z ↦ z - x`.
So it is ordered for every root and every boundary data (`word_ordered`). With `ae_transient`,
the transience hypothesis `Transient` of the merge dichotomy holds for every angle
(`transient_all`). IG.tex 1991-1993 ("using transience for a last record").
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N5_2

open IGBlueprint

/-- A zero followed by an antitone nonpositive tuple is antitone and nonpositive. -/
theorem antitone_cons_zero {n : ℕ} {f : Fin n → ℝ} (hf : Antitone f) (h0 : ∀ i, f i ≤ 0) :
    Antitone (Fin.cons (α := fun _ : Fin (n + 1) => ℝ) 0 f) ∧
      ∀ i, Fin.cons (α := fun _ : Fin (n + 1) => ℝ) 0 f i ≤ 0 := by
  constructor
  · intro i j hij
    induction j using Fin.cases with
    | zero =>
      have hi : i = 0 := Fin.le_zero_iff.1 hij
      subst hi
      exact le_rfl
    | succ j =>
      induction i using Fin.cases with
      | zero =>
        simp only [Fin.cons_zero, Fin.cons_succ]
        exact h0 j
      | succ i =>
        simp only [Fin.cons_succ]
        exact hf (Fin.succ_le_succ_iff.1 hij)
  · intro i
    induction i using Fin.cases with
    | zero => simp
    | succ i =>
      simp only [Fin.cons_succ]
      exact h0 i

/-- A zero followed by a monotone nonnegative tuple is monotone and nonnegative. -/
theorem monotone_cons_zero {n : ℕ} {f : Fin n → ℝ} (hf : Monotone f) (h0 : ∀ i, 0 ≤ f i) :
    Monotone (Fin.cons (α := fun _ : Fin (n + 1) => ℝ) 0 f) ∧
      ∀ i, 0 ≤ Fin.cons (α := fun _ : Fin (n + 1) => ℝ) 0 f i := by
  constructor
  · intro i j hij
    induction j using Fin.cases with
    | zero =>
      have hi : i = 0 := Fin.le_zero_iff.1 hij
      subst hi
      exact le_rfl
    | succ j =>
      induction i using Fin.cases with
      | zero =>
        simp only [Fin.cons_zero, Fin.cons_succ]
        exact h0 j
      | succ i =>
        simp only [Fin.cons_succ]
        exact hf (Fin.succ_le_succ_iff.1 hij)
  · intro i
    induction i using Fin.cases with
    | zero => simp
    | succ i =>
      simp only [Fin.cons_succ]
      exact h0 i

/-- The left positions: the points of `S` below `x`, in decreasing order, moved by `-x`. -/
theorem cons_rev_sub {S : Finset ℝ} {x : ℝ} (hS : ∀ y ∈ S, y < x) :
    Antitone (Fin.cons (α := fun _ : Fin (S.card + 1) => ℝ) 0
        fun i => S.orderEmbOfFin rfl (Fin.rev i) - x) ∧
      ∀ i, Fin.cons (α := fun _ : Fin (S.card + 1) => ℝ) 0
        (fun i => S.orderEmbOfFin rfl (Fin.rev i) - x) i ≤ 0 := by
  refine antitone_cons_zero (fun i j hij => ?_) (fun j => ?_)
  · have h1 : Fin.rev j ≤ Fin.rev i := Fin.rev_le_rev.2 hij
    have h2 := (S.orderEmbOfFin rfl).monotone h1
    show S.orderEmbOfFin rfl (Fin.rev j) - x ≤ S.orderEmbOfFin rfl (Fin.rev i) - x
    linarith
  · have h1 : S.orderEmbOfFin rfl (Fin.rev j) < x :=
      hS _ (Finset.orderEmbOfFin_mem S rfl (Fin.rev j))
    show S.orderEmbOfFin rfl (Fin.rev j) - x ≤ 0
    linarith

/-- The right positions: the points of `S` above `x`, in increasing order, moved by `-x`. -/
theorem cons_sub {S : Finset ℝ} {x : ℝ} (hS : ∀ y ∈ S, x < y) :
    Monotone (Fin.cons (α := fun _ : Fin (S.card + 1) => ℝ) 0
        fun i => S.orderEmbOfFin rfl i - x) ∧
      ∀ i, 0 ≤ Fin.cons (α := fun _ : Fin (S.card + 1) => ℝ) 0
        (fun i => S.orderEmbOfFin rfl i - x) i := by
  refine monotone_cons_zero (fun i j hij => ?_) (fun j => ?_)
  · have h2 := (S.orderEmbOfFin rfl).monotone hij
    show S.orderEmbOfFin rfl i - x ≤ S.orderEmbOfFin rfl j - x
    linarith
  · have h1 : x < S.orderEmbOfFin rfl j := hS _ (Finset.orderEmbOfFin_mem S rfl j)
    show 0 ≤ S.orderEmbOfFin rfl j - x
    linarith

theorem flowLineXL_ord (b : ℝ → ℝ) (J : Finset ℝ) (x : ℝ) :
    Antitone (InteractingSLE.flowLineXL b J x) ∧ ∀ i, InteractingSLE.flowLineXL b J x i ≤ 0 :=
  cons_rev_sub (S := (InteractingSLE.PiecewiseConstantBoundaryData.jumpSet b J).filter (· < x))
    fun _ hy => (Finset.mem_filter.1 hy).2

theorem flowLineXR_ord (b : ℝ → ℝ) (J : Finset ℝ) (x : ℝ) :
    Monotone (InteractingSLE.flowLineXR b J x) ∧ ∀ i, 0 ≤ InteractingSLE.flowLineXR b J x i :=
  cons_sub (S := (InteractingSLE.PiecewiseConstantBoundaryData.jumpSet b J).filter (x < ·))
    fun _ hy => (Finset.mem_filter.1 hy).2

theorem cast_le_cast' {m n : ℕ} (h : m = n) {i j : Fin m} (hij : i ≤ j) :
    Fin.cast h i ≤ Fin.cast h j := by
  subst h
  simpa using hij

/-- **Every flow-line word is ordered.** -/
theorem word_ordered (b : Steps) (k x θ : ℝ) : (b.word k x θ).ordered := by
  obtain ⟨hLa, hLn⟩ := flowLineXL_ord b.value b.changes x
  obtain ⟨hRm, hRn⟩ := flowLineXR_ord b.value b.changes x
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [word_xL]
    intro i j hij
    exact hLa (cast_le_cast' _ hij)
  · rw [word_xL]
    intro i
    exact hLn _
  · rw [word_xR]
    intro i j hij
    exact hRm (cast_le_cast' _ hij)
  · rw [word_xR]
    intro i
    exact hRn _

/-- **Every flow line is transient** (`ae_transient` with `word_ordered`). -/
theorem transient_all {Ω : Type} [MeasurableSpace Ω] {k : ℝ} (hk : 0 < k) (b : Steps) (θ : ℝ)
    (P : Measure Ω) [IsProbabilityMeasure P] (h : Ω → HField) : Transient k b θ P h :=
  fun x _ _ hF => ae_transient hk (word_ordered b k x θ) hF

end IGBlueprint.Lib.N5_2

#print axioms IGBlueprint.Lib.N5_2.transient_all
