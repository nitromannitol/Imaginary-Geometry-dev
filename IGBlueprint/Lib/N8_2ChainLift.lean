import IGBlueprint.Lib.N8_2Iter

/-! # 8.2 row 12: lifting a chain along an intertwining state map

Row 12 compares the changed up pass with a lift of the original one. Both are chains of stopped
cursor steps (`N8_2Markov.map_iterate_of_given`). The deterministic part of the lift is a state map
`Λ` (the far cursor lift, `N8_2Lift.liftCursor`) that intertwines the original step kernels with
the lifted ones (`N8_2Lift.record_stepWith_lift` at the level of one step).

* `map_chainLaw`: the image of a chain under an intertwining map is the chain of the image kernels.
* `tvLe_chain_lift`: hence the changed chain is TV-close to the image of the original chain, with
  the step-sum cost of `N8_2Iter.tvLe_chain`.
* `tvLe_readout_lift`: the same after reading out the record data, for a lift `Ψ` of read states
  that matches `Λ` (`Ψ ∘ R = R' ∘ Λ`). This is the TV part of the lift premise of
  `N8_2CodeSplit.upMatchTV_codeClose_of_lift`. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace IGBlueprint.Lib.N8_2ChainLift

open IGBlueprint.Lib.N8_2TV IGBlueprint.Lib.N8_2Iter

variable {S T : Type} [MeasurableSpace S] [MeasurableSpace T]

/-- **Intertwining.** If `Λ` carries each step kernel `κ n s` to `κT n (Λ s)`, the image of the
chain started at `μ` is the chain of the `κT` started at the image of `μ`. -/
theorem map_chainLaw {Λ : S → T} (hΛ : Measurable Λ) (μ : Measure S) {κ : ℕ → S → Measure S}
    {κT : ℕ → T → Measure T} (hκ : ∀ n, Measurable (κ n)) (hκT : ∀ n, Measurable (κT n))
    (hint : ∀ n s, (κ n s).map Λ = κT n (Λ s)) (N : ℕ) :
    (chainLaw μ κ N).map Λ = chainLaw (μ.map Λ) κT N := by
  induction N with
  | zero => rfl
  | succ N ih =>
    rw [chainLaw_succ, chainLaw_succ, ← ih]
    ext B hB
    rw [Measure.map_apply hΛ hB, Measure.bind_apply (hΛ hB) (hκ N).aemeasurable,
      Measure.bind_apply hB (hκT N).aemeasurable,
      lintegral_map (f := fun t => κT N t B) ((Measure.measurable_coe hB).comp (hκT N)) hΛ]
    refine lintegral_congr fun s => ?_
    show κ N s (Λ ⁻¹' B) = κT N (Λ s) B
    rw [← hint N s, Measure.map_apply hΛ hB]

/-- **The changed chain against the lifted original chain.** -/
theorem tvLe_chain_lift {μ' : Measure T} {μ : Measure S} {δ : ℝ≥0∞} {Λ : S → T}
    (hΛ : Measurable Λ) (hμ : TVLe μ' (μ.map Λ) δ) {κ' κT : ℕ → T → Measure T}
    {κ : ℕ → S → Measure S} (hκ' : ∀ n, Measurable (κ' n)) (hκT : ∀ n, Measurable (κT n))
    (hκ : ∀ n, Measurable (κ n)) (hκ1 : ∀ n t, κT n t univ ≤ 1)
    (hint : ∀ n s, (κ n s).map Λ = κT n (Λ s)) {τ : ℕ → T → ℝ≥0∞}
    (hκκ : ∀ n, ∀ᵐ t ∂chainLaw μ' κ' n, TVLe (κ' n t) (κT n t) (τ n t)) (N : ℕ) :
    TVLe (chainLaw μ' κ' N) ((chainLaw μ κ N).map Λ)
      (δ + ∑ n ∈ Finset.range N, ∫⁻ t, τ n t ∂chainLaw μ' κ' n) := by
  rw [map_chainLaw hΛ μ hκ hκT hint N]
  exact tvLe_chain hμ hκ' hκT hκ1 hκκ N

/-- **Read-out form.** The changed law read by `R'`, against the original law read by `R` and
then lifted by `Ψ`, where `Ψ ∘ R = R' ∘ Λ`. -/
theorem tvLe_readout_lift {A : Type} [MeasurableSpace A] {μ' : Measure T} {μ : Measure S}
    {δ : ℝ≥0∞} {Λ : S → T} (hΛ : Measurable Λ) (hμ : TVLe μ' (μ.map Λ) δ)
    {κ' κT : ℕ → T → Measure T} {κ : ℕ → S → Measure S} (hκ' : ∀ n, Measurable (κ' n))
    (hκT : ∀ n, Measurable (κT n)) (hκ : ∀ n, Measurable (κ n)) (hκ1 : ∀ n t, κT n t univ ≤ 1)
    (hint : ∀ n s, (κ n s).map Λ = κT n (Λ s)) {τ : ℕ → T → ℝ≥0∞}
    (hκκ : ∀ n, ∀ᵐ t ∂chainLaw μ' κ' n, TVLe (κ' n t) (κT n t) (τ n t)) (N : ℕ)
    {R' : T → A} {R : S → A} {Ψ : A → A} (hR' : Measurable R') (hR : Measurable R)
    (hΨ : Measurable Ψ) (hcomm : ∀ s, Ψ (R s) = R' (Λ s)) :
    TVLe ((chainLaw μ' κ' N).map R') (((chainLaw μ κ N).map R).map Ψ)
      (δ + ∑ n ∈ Finset.range N, ∫⁻ t, τ n t ∂chainLaw μ' κ' n) := by
  have h : ((chainLaw μ κ N).map R).map Ψ = ((chainLaw μ κ N).map Λ).map R' := by
    rw [Measure.map_map hΨ hR, Measure.map_map hR' hΛ,
      show Ψ ∘ R = R' ∘ Λ from funext hcomm]
  rw [h]
  exact tvLe_map hR' (tvLe_chain_lift hΛ hμ hκ' hκT hκ hκ1 hint hκκ N)

/-- **Image kernels from a measurable left inverse.** If `Λ' ∘ Λ = id`, then the image of the
chain is the chain of the kernels `t ↦ (κ n (Λ' t)).map Λ`, with no intertwining premise. -/
theorem map_chainLaw_of_leftInv {Λ : S → T} {Λ' : T → S} (hΛ : Measurable Λ)
    (hΛ' : Measurable Λ') (hinv : ∀ s, Λ' (Λ s) = s) (μ : Measure S) {κ : ℕ → S → Measure S}
    (hκ : ∀ n, Measurable (κ n)) (N : ℕ) :
    (chainLaw μ κ N).map Λ = chainLaw (μ.map Λ) (fun n t => (κ n (Λ' t)).map Λ) N :=
  map_chainLaw hΛ μ hκ (κT := fun n t => (κ n (Λ' t)).map Λ)
    (fun n => (Measure.measurable_map Λ hΛ).comp ((hκ n).comp hΛ'))
    (fun n s => by simp only [hinv]) N

/-- **The changed chain against the lifted original chain, step costs at the unlifted state.**
The cost of step `n` at a changed state `t` compares the changed step with the lift of the
original step from `Λ' t`. -/
theorem tvLe_chain_lift_of_leftInv {μ' : Measure T} {μ : Measure S} {δ : ℝ≥0∞} {Λ : S → T}
    {Λ' : T → S} (hΛ : Measurable Λ) (hΛ' : Measurable Λ') (hinv : ∀ s, Λ' (Λ s) = s)
    (hμ : TVLe μ' (μ.map Λ) δ) {κ' : ℕ → T → Measure T} {κ : ℕ → S → Measure S}
    (hκ' : ∀ n, Measurable (κ' n)) (hκ : ∀ n, Measurable (κ n))
    (hκ1 : ∀ n s, κ n s univ ≤ 1) {τ : ℕ → T → ℝ≥0∞}
    (hκκ : ∀ n, ∀ᵐ t ∂chainLaw μ' κ' n, TVLe (κ' n t) ((κ n (Λ' t)).map Λ) (τ n t)) (N : ℕ) :
    TVLe (chainLaw μ' κ' N) ((chainLaw μ κ N).map Λ)
      (δ + ∑ n ∈ Finset.range N, ∫⁻ t, τ n t ∂chainLaw μ' κ' n) :=
  tvLe_chain_lift hΛ hμ (κT := fun n t => (κ n (Λ' t)).map Λ) hκ'
    (fun n => (Measure.measurable_map Λ hΛ).comp ((hκ n).comp hΛ')) hκ
    (fun n t => by
      show ((κ n (Λ' t)).map Λ) univ ≤ 1
      rw [Measure.map_apply hΛ MeasurableSet.univ, preimage_univ]
      exact hκ1 n _)
    (fun n s => by simp only [hinv]) hκκ N

end IGBlueprint.Lib.N8_2ChainLift
