import IGBlueprint.Lib.N8_2FarInv
import IGBlueprint.Lib.N8_2CodeChain
import IGBlueprint.Lib.N8_2ChainLift

/-! # 8.2 row 12: step costs of the far lift of a stopped chain

The changed pass and the original pass are stopped chains (`N8_2CodeChain`) on cursor states
`X × Word × Z`. The changed chain is compared with the `liftW`-image of the original one
(`N8_2ChainLift.tvLe_chain_lift_of_leftInv`, left inverse `dropW`). The cost of a step splits:
* at a finished changed state whose word ends with the far mark, and whose unlifted state is
  finished too, both steps are point masses at the same state: cost `0` (`tvLe_stop_done`);
* at an active changed state with active unlifted state, the cost is the total variation between
  the changed fresh step and the lifted original fresh step.

`tvLe_stopChain_lift` assembles the chain bound with these two cases as almost sure premises. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set ProbabilityTheory
open scoped ENNReal Classical

namespace IGBlueprint.Lib.N8_2LiftCost

open IGBlueprint IGBlueprint.Lib N8_2FarInv N8_2TV N8_2Iter

theorem farLeft_dropFar {w : Word} {x c : ℝ} (h : w.left.getLast? = some (x, c)) :
    N8_2Up.farLeft (dropFar w) x c = w := by
  obtain ⟨l, r⟩ := w
  change l.getLast? = some (x, c) at h
  obtain ⟨ys, rfl⟩ := List.getLast?_eq_some_iff.1 h
  simp [dropFar, N8_2Up.farLeft]

variable {X Z Y : Type} [MeasurableSpace X] [MeasurableSpace Z] [MeasurableSpace Y]

theorem liftW_dropW {x c : ℝ} {s : X × Word × Z} (h : s.2.1.left.getLast? = some (x, c)) :
    liftW x c (dropW s) = s := by
  simp only [liftW, dropW, farLeft_dropFar h, Prod.mk.eta]

/-- **No cost at finished states.** -/
theorem tvLe_stop_done {D' D : Set (X × Word × Z)} (κ' κ : Kernel (X × Word × Z) Y)
    (T' T : (X × Word × Z) × Y → X × Word × Z) {x c : ℝ} {t : X × Word × Z} (ht : t ∈ D')
    (hd : dropW t ∈ D) (hlast : t.2.1.left.getLast? = some (x, c)) :
    TVLe (N8_2Markov.stopKernel D' κ' T' t)
      ((N8_2Markov.stopKernel D κ T (dropW t)).map (liftW x c)) 0 := by
  rw [N8_2CodeChain.map_stopKernel_of_mem (measurable_liftW x c) κ T hd, liftW_dropW hlast]
  have e : N8_2Markov.stopKernel D' κ' T' t = Measure.dirac t := by
    unfold N8_2Markov.stopKernel
    rw [if_pos ht]
  rw [e]
  exact tvLe_refl _

/-- **The far lift of a stopped chain.** The changed chain is TV-close to the `liftW`-image of
the original chain, with step costs only at active changed states. -/
theorem tvLe_stopChain_lift {x c : ℝ} {μ' μ : Measure (X × Word × Z)} {δ : ℝ≥0∞}
    (hμ : TVLe μ' (μ.map (liftW x c)) δ) {D' D : Set (X × Word × Z)} (hD' : MeasurableSet D')
    (hD : MeasurableSet D) {κ0' κ0 : ℕ → Kernel (X × Word × Z) Y}
    (hκ0' : ∀ n, IsMarkovKernel (κ0' n)) (hκ0 : ∀ n, IsMarkovKernel (κ0 n))
    {T' T : (X × Word × Z) × Y → X × Word × Z} (hT' : Measurable T') (hT : Measurable T)
    {τ : ℕ → X × Word × Z → ℝ≥0∞}
    (hdone : ∀ n, ∀ᵐ t ∂chainLaw μ' (fun m => N8_2Markov.stopKernel D' (κ0' m) T') n,
      t ∈ D' → dropW t ∈ D ∧ t.2.1.left.getLast? = some (x, c))
    (hact : ∀ n, ∀ᵐ t ∂chainLaw μ' (fun m => N8_2Markov.stopKernel D' (κ0' m) T') n,
      t ∉ D' → dropW t ∉ D ∧
        TVLe ((κ0' n t).map fun y => T' (t, y))
          ((κ0 n (dropW t)).map fun y => liftW x c (T (dropW t, y))) (τ n t))
    (N : ℕ) :
    TVLe (chainLaw μ' (fun m => N8_2Markov.stopKernel D' (κ0' m) T') N)
      ((chainLaw μ (fun m => N8_2Markov.stopKernel D (κ0 m) T) N).map (liftW x c))
      (δ + ∑ n ∈ Finset.range N, ∫⁻ t, (if t ∈ D' then 0 else τ n t)
        ∂chainLaw μ' (fun m => N8_2Markov.stopKernel D' (κ0' m) T') n) := by
  have hm' : ∀ n, Measurable (N8_2Markov.stopKernel D' (κ0' n) T') := fun n => by
    haveI := hκ0' n
    exact N8_2Markov.measurable_stopKernel hD' (κ0' n) hT'
  have hm : ∀ n, Measurable (N8_2Markov.stopKernel D (κ0 n) T) := fun n => by
    haveI := hκ0 n
    exact N8_2Markov.measurable_stopKernel hD (κ0 n) hT
  have h1 : ∀ n s, N8_2Markov.stopKernel D (κ0 n) T s univ ≤ 1 := fun n s => by
    haveI := hκ0 n
    exact le_of_eq (N8_2Markov.isProbabilityMeasure_stopKernel D (κ0 n) T s).measure_univ
  refine N8_2ChainLift.tvLe_chain_lift_of_leftInv (measurable_liftW x c) measurable_dropW
    (dropW_liftW x c) hμ hm' hm h1 (τ := fun n t => if t ∈ D' then 0 else τ n t) ?_ N
  intro n
  filter_upwards [hdone n, hact n] with t hA hB
  by_cases ht : t ∈ D'
  · obtain ⟨hd, hl⟩ := hA ht
    simp only [if_pos ht]
    exact tvLe_stop_done (κ0' n) (κ0 n) T' T ht hd hl
  · obtain ⟨hd, hv⟩ := hB ht
    simp only [if_neg ht]
    rw [N8_2CodeChain.map_stopKernel_of_not_mem (measurable_liftW x c) (κ0 n) hT hd]
    have e : N8_2Markov.stopKernel D' (κ0' n) T' t = (κ0' n t).map fun y => T' (t, y) := by
      unfold N8_2Markov.stopKernel
      rw [if_neg ht]
    rw [e]
    exact hv

end IGBlueprint.Lib.N8_2LiftCost
