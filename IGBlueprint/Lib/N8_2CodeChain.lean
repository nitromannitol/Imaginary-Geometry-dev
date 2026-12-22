import IGBlueprint.Lib.N8_2Markov

/-! # 8.2 row 12: the iterates of a coded step form a chain

A coded pass step (the shape of N1's `stepCode k s` on `CodedCursor × HField`, unverified draft)
is a measurable map `σ` on state × field which leaves finished states (with their field)
unchanged, and whose state part depends only on the current state and field. Its iterates from a
random initial value are therefore a stopped fresh-input process in the sense of
`N8_2Markov.map_iterate_of_given`, with fresh input the carried field. Given the 7.3 fresh clause
at each step, the law of the state after `n` steps is the `n`-step `N8_2Iter.chainLaw` of Markov
stop kernels.

* `iterate_fst_succ`: the state part of `σ^[n+1]` is the stopped step of `σ^[n]`.
* `map_iterate_code_of_given`: the chain representation. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set ProbabilityTheory
open scoped ENNReal Classical

namespace IGBlueprint.Lib.N8_2CodeChain

open IGBlueprint IGBlueprint.Lib

variable {Ω S Y : Type} [MeasurableSpace Ω] [MeasurableSpace S] [MeasurableSpace Y]

/-- The state part of the iterates of a step that fixes the stop set `D` is a stopped step. -/
theorem iterate_fst_succ (σ : S × Y → S × Y) {D : Set S}
    (hfix : ∀ x y, x ∈ D → σ (x, y) = (x, y)) (z : S × Y) (n : ℕ) :
    (σ^[n + 1] z).1 =
      if (σ^[n] z).1 ∈ D then (σ^[n] z).1 else (σ ((σ^[n] z).1, (σ^[n] z).2)).1 := by
  rw [Function.iterate_succ_apply']
  split_ifs with h
  · have e := hfix (σ^[n] z).1 (σ^[n] z).2 h
    rw [Prod.mk.eta] at e
    rw [e]
  · rw [Prod.mk.eta]

/-- **Coded iterates form a chain.** If `σ` is measurable, fixes the measurable stop set `D`,
and at every step the carried field is fresh given the state on the unfinished event (with
kernel `K`), then the law of the state after `n` steps is the chain law of the stop kernels of
`σ`'s state part. -/
theorem map_iterate_code_of_given [Nonempty Y] {P : Measure Ω} [IsFiniteMeasure P]
    {σ : S × Y → S × Y} (hσ : Measurable σ) {D : Set S} (hD : MeasurableSet D)
    (hfix : ∀ x y, x ∈ D → σ (x, y) = (x, y)) {ι : Ω → S × Y} (hι : Measurable ι)
    {K : S → Measure Y}
    (hg : ∀ n, Given (P.restrict ((fun ω => (σ^[n] (ι ω)).1) ⁻¹' D)ᶜ)
      (fun ω => (σ^[n] (ι ω)).1) (fun ω => (σ^[n] (ι ω)).2) K) :
    ∃ κ : ℕ → Kernel S Y, (∀ n, IsMarkovKernel (κ n)) ∧
      ∀ n, P.map (fun ω => (σ^[n] (ι ω)).1) =
        N8_2Iter.chainLaw (P.map fun ω => (ι ω).1)
          (fun m => N8_2Markov.stopKernel D (κ m) fun p => (σ p).1) n := by
  have hX : ∀ n, Measurable fun ω => (σ^[n] (ι ω)).1 := fun n =>
    ((hσ.iterate n).comp hι).fst
  have hT : Measurable fun p : S × Y => (σ p).1 := hσ.fst
  obtain ⟨κ, hκ, hmap⟩ := N8_2Markov.map_iterate_of_given
    (X := fun n ω => (σ^[n] (ι ω)).1) (H := fun n ω => (σ^[n] (ι ω)).2) hX hD hT
    (fun n ω => iterate_fst_succ σ hfix (ι ω) n) hg
  exact ⟨κ, hκ, hmap⟩

/-- A stop kernel at a finished state, pushed forward: a point mass. -/
theorem map_stopKernel_of_mem {S' : Type} [MeasurableSpace S'] {Λ : S → S'} (hΛ : Measurable Λ)
    {D : Set S} (κ : Kernel S Y) (T : S × Y → S) {x : S} (hx : x ∈ D) :
    (N8_2Markov.stopKernel D κ T x).map Λ = Measure.dirac (Λ x) := by
  unfold N8_2Markov.stopKernel
  rw [if_pos hx]
  exact Measure.map_dirac' hΛ x

/-- A stop kernel at an unfinished state, pushed forward: the pushed fresh step. -/
theorem map_stopKernel_of_not_mem {S' : Type} [MeasurableSpace S'] {Λ : S → S'}
    (hΛ : Measurable Λ) {D : Set S} (κ : Kernel S Y) {T : S × Y → S} (hT : Measurable T)
    {x : S} (hx : x ∉ D) :
    (N8_2Markov.stopKernel D κ T x).map Λ = (κ x).map fun y => Λ (T (x, y)) := by
  unfold N8_2Markov.stopKernel
  rw [if_neg hx]
  exact Measure.map_map (f := fun y => T (x, y)) hΛ
    (hT.comp (measurable_const.prodMk measurable_id))

end IGBlueprint.Lib.N8_2CodeChain
