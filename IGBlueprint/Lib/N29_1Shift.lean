import IGBlueprint.Lib.MathlibAll

/-!
# Node 29.1, item 1: no translation-invariant finite law on the line

A finite measure on `ℝ` invariant under a nonzero translation is zero (`eq_zero_of_map_add`).
In the printed proof this closes item 1: the real coordinate of a unique crossing, conditional
on existence, would have a law invariant under translation by `log 2`.
-/

set_option autoImplicit false
noncomputable section

open Set MeasureTheory

namespace IGBlueprint.Lib.N29_1

theorem measure_translate {μ : Measure ℝ} {c : ℝ} (h : μ.map (· + c) = μ) {S : Set ℝ}
    (hS : MeasurableSet S) : μ ((· + c) ⁻¹' S) = μ S := by
  conv_rhs => rw [← h]
  rw [Measure.map_apply (measurable_add_const c) hS]

theorem measure_Ico_translate {μ : Measure ℝ} {c : ℝ} (h : μ.map (· + c) = μ) (n : ℤ) :
    μ (Ico (n • c) ((n + 1) • c)) = μ (Ico 0 c) := by
  have step : ∀ m : ℤ, μ (Ico (m • c) ((m + 1) • c)) = μ (Ico ((m + 1) • c) ((m + 2) • c)) := by
    intro m
    rw [← measure_translate h (measurableSet_Ico (a := (m + 1) • c) (b := (m + 2) • c))]
    congr 1
    ext x
    simp only [mem_preimage, mem_Ico, add_smul, one_smul, show (2 : ℤ) = 1 + 1 from rfl]
    constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
  have h0 : μ (Ico ((0 : ℤ) • c) (((0 : ℤ) + 1) • c)) = μ (Ico 0 c) := by simp
  induction n using Int.induction_on with
  | zero => exact h0
  | succ k ih =>
    rw [← ih, step k]
    push_cast
    ring_nf
  | pred k ih =>
    rw [← ih, step (-(k : ℤ) - 1)]
    ring_nf

/-- **No translation-invariant finite measure on the line.** -/
theorem eq_zero_of_map_add {μ : Measure ℝ} [IsFiniteMeasure μ] {c : ℝ} (hc : c ≠ 0)
    (h : μ.map (· + c) = μ) : μ = 0 := by
  -- reduce to a positive translation
  wlog hpos : 0 < c generalizing c
  · have hneg : 0 < -c := by
      rcases lt_or_gt_of_ne hc with h' | h'
      · linarith
      · exact absurd h' hpos
    refine this (neg_ne_zero.2 hc) ?_ hneg
    have hm : Measurable (· + c) := measurable_add_const c
    conv_lhs => rw [← h]
    rw [Measure.map_map (measurable_add_const _) hm]
    have : ((· + -c) ∘ (· + c) : ℝ → ℝ) = id := by funext x; simp
    rw [this, Measure.map_id]
  have hdisj := pairwise_disjoint_Ico_add_zsmul (0 : ℝ) c
  simp only [zero_add] at hdisj
  have hU : ⋃ n : ℤ, Ico (n • c) ((n + 1) • c) = univ := by
    simpa only [zero_add] using iUnion_Ico_add_zsmul hpos (0 : ℝ)
  have huniv : μ univ = ∑' _ : ℤ, μ (Ico 0 c) := by
    rw [← hU, measure_iUnion hdisj (fun _ => measurableSet_Ico)]
    exact tsum_congr fun n => measure_Ico_translate h n
  have h0 : μ (Ico 0 c) = 0 := by
    by_contra hne
    rw [ENNReal.tsum_const_eq_top_of_ne_zero hne] at huniv
    exact measure_ne_top μ univ huniv
  rw [h0, tsum_zero] at huniv
  exact Measure.measure_univ_eq_zero.1 huniv

/-- An event carrying a real reading whose restricted law is invariant under a nonzero
translation has probability zero. -/
theorem measure_eq_zero_of_shift {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {E : Set Ω} {X : Ω → ℝ} (hX : AEMeasurable X (P.restrict E)) {c : ℝ}
    (hc : c ≠ 0) (h : ((P.restrict E).map X).map (· + c) = (P.restrict E).map X) : P E = 0 := by
  have h0 := eq_zero_of_map_add hc h
  have := congrArg (fun ν : Measure ℝ => ν univ) h0
  simp only [Measure.coe_zero, Pi.zero_apply] at this
  rw [Measure.map_apply_of_aemeasurable hX MeasurableSet.univ, preimage_univ,
    Measure.restrict_apply MeasurableSet.univ, univ_inter] at this
  exact this

/-- An invariant event cannot carry a real reading that translates by a nonzero amount under the
measure-preserving transformation. -/
theorem measure_eq_zero_of_equivariant {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {T : Ω → Ω} (hT : MeasurePreserving T P P) {E : Set Ω} (hE : MeasurableSet E)
    (he : T ⁻¹' E = E) {X : Ω → ℝ} (hX : Measurable X) {c : ℝ} (hc : c ≠ 0)
    (htrans : ∀ᵐ x ∂P.restrict E, X (T x) = X x + c) : P E = 0 := by
  have hmap : (P.restrict E).map T = P.restrict E := by
    calc
      (P.restrict E).map T = (P.restrict (T ⁻¹' E)).map T := by rw [he]
      _ = (P.map T).restrict E := (Measure.restrict_map hT.measurable hE).symm
      _ = P.restrict E := by rw [hT.map_eq]
  apply measure_eq_zero_of_shift hX.aemeasurable hc
  have hplus : Measurable (fun x : ℝ => x + c) := measurable_id.add_const _
  have hcomp : ((fun x : ℝ => x + c) ∘ X) =ᵐ[P.restrict E] X ∘ T :=
    htrans.mono fun _ hx => hx.symm
  rw [Measure.map_map hplus hX, Measure.map_congr hcomp, ← Measure.map_map hX hT.measurable, hmap]

end IGBlueprint.Lib.N29_1
