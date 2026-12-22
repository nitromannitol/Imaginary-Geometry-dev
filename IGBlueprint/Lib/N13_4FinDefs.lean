import IGBlueprint.Bridges

/-!
# Node 13.4: the steps

`Limit`: the first part of the node. `Mass`: the total mass of the weighted laws `R` is bounded below, uniformly over all
pairs of end segments of a high starting level. `Weights`: under one stationary law the weight of the path at its own end
segments is bounded, up to a small probability, for every high starting level. `of_steps`: the node from the three steps.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal Classical

namespace IGBlueprint.Lib.N13_4Fin

open IGBlueprint

/-- Step 1: a common weak limit of the laws `U`. -/
def Limit (k : ℝ) (p : Profile) : Prop :=
  ∃ μ, IsProbabilityMeasure μ ∧ Equivalent μ (p.Q k) ∧ ∀ f : ℝ → StubPair,
    (∀ᶠ n : ℝ in atTop, (f n).inside half n) → WeakFor Curve.fd atTop (fun n => whole.U p k (f n)) μ

/-- Step 2: the total mass is bounded below. -/
def Mass (k : ℝ) (p : Profile) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∃ n₀ : ℝ, ∀ n, n₀ ≤ n → ∀ e : StubPair, e.inside half n → ENNReal.ofReal c ≤ whole.R p k e univ

/-- Step 3: the weights are bounded in probability. -/
def Weights (k : ℝ) (p : Profile) : Prop :=
  ∀ ν, p.stationary k ν → ∀ ε : ℝ, 0 < ε → ∃ B : ℝ, 0 < B ∧ ∃ n₀ : ℝ, ∀ n, n₀ ≤ n →
    ν {x | B < whole.W p k (takeStubs n x) x} ≤ ENNReal.ofReal ε

/-- **The node from its steps.** The law `ν` is a probability measure on middle paths, for which the end segments are inside. -/
theorem of_steps {k : ℝ} {p : Profile} (h1 : Limit k p) (h2 : Mass k p) (h3 : Weights k p)
    (h0 : ∀ ν, p.stationary k ν → IsProbabilityMeasure ν ∧ ∀ n : ℝ, 0 < n → ∀ᵐ x ∂ν, (takeStubs n x).inside half n) :
    (∃ μ, IsProbabilityMeasure μ ∧ Equivalent μ (p.Q k) ∧ ∀ f : ℝ → StubPair,
       (∀ᶠ n : ℝ in atTop, (f n).inside half n) →
       WeakFor Curve.fd atTop (fun n => whole.U p k (f n)) μ) ∧
    ∀ ν, p.stationary k ν → ∀ ε : ℝ, 0 < ε → ∃ B : ℝ, 0 < B ∧
      ∀ᶠ n : ℝ in atTop, 1-ε ≤ ν.real {x | let e := takeStubs n x
        whole.W p k e x ≤ B ∧ ENNReal.ofReal (1/B) ≤ whole.R p k e univ} := by
  refine ⟨h1, fun ν hν ε hε => ?_⟩
  obtain ⟨hP, hin⟩ := h0 ν hν
  obtain ⟨c, hc, n₁, H1⟩ := h2
  obtain ⟨B, hB, n₂, H2⟩ := h3 ν hν ε hε
  refine ⟨max B (1 / c), lt_max_of_lt_left hB, ?_⟩
  filter_upwards [eventually_ge_atTop n₁, eventually_ge_atTop n₂, eventually_gt_atTop 0] with n hn₁ hn₂ hn₀
  set S : Set Curve := {x | let e := takeStubs n x
    whole.W p k e x ≤ max B (1 / c) ∧ ENNReal.ofReal (1 / max B (1 / c)) ≤ whole.R p k e univ} with hS
  have h4 : ν Sᶜ ≤ ENNReal.ofReal ε := by
    refine (measure_mono_ae ((hin n hn₀).mono fun x hx hxS => ?_)).trans (H2 n hn₂)
    show B < whole.W p k (takeStubs n x) x
    by_contra hcon
    refine hxS ⟨(not_lt.1 hcon).trans (le_max_left _ _), (ENNReal.ofReal_le_ofReal ?_).trans (H1 n hn₁ _ hx)⟩
    rw [one_div]
    exact (inv_anti₀ (by positivity) (le_max_right B (1 / c))).trans (by rw [one_div, inv_inv])
  have h5 : (1 : ℝ≥0∞) ≤ ν S + ENNReal.ofReal ε := by
    calc (1 : ℝ≥0∞) = ν (S ∪ Sᶜ) := by rw [union_compl_self, measure_univ]
      _ ≤ ν S + ν Sᶜ := measure_union_le _ _
      _ ≤ _ := add_le_add le_rfl h4
  have h6 := ENNReal.toReal_mono (by finiteness) h5
  rw [ENNReal.toReal_add (measure_ne_top _ _) ENNReal.ofReal_ne_top, ENNReal.toReal_one, ENNReal.toReal_ofReal hε.le] at h6
  show 1 - ε ≤ (ν S).toReal
  linarith

end IGBlueprint.Lib.N13_4Fin
