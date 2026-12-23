import IGBlueprint.Lib.N11_1RepNearFin
import IGBlueprint.Lib.N11_1WidObs

/-! # Node 11.1 for wider gates, `Near`: the affinity of two laws of the observation from finitely many tests -/

set_option autoImplicit false
noncomputable section

open MeasureTheory
open Filter
open Topology
open Set
open scoped NNReal ENNReal
open IGBlueprint.Lib.N11_1FinAff (af aff_lim aff)
open IGBlueprint.Lib.Wid.N11_1FinDefs (Row slab)

namespace IGBlueprint.Lib.Wid.N11_1RepNear

open IGBlueprint.Lib.N11_1RepNear

variable [Tall]

open IGBlueprint

variable {n : ℕ}

/-- The values of finitely many tests. -/
def vals {N : ℕ} (x : Fin N → Fin n × Test slab) (y : Row n) : Fin N → ℝ := fun a => y (x a).1 (x a).2

theorem measurable_vals {N : ℕ} (x : Fin N → Fin n × Test slab) : Measurable (vals x) :=
  measurable_pi_iff.2 fun a => (LQGMetric.measurable_distOn_apply (x a).2).comp (measurable_pi_apply _)

/-- The first tests of the countable family. -/
def ix (n m : ℕ) (a : Fin (n * m)) : Fin n × Test slab :=
  ((finProdFinEquiv.symm a).1, LQGMetric.distGen slab (Nat.unpair (finProdFinEquiv.symm a).2))

theorem ix_meas {m : ℕ} (i : Fin n) (j : ℕ) (hj : j < m) :
    Measurable[MeasurableSpace.comap (vals (ix n m)) inferInstance]
      fun y : Row n => y i (LQGMetric.distGen slab (Nat.unpair j)) := by
  have h : Measurable[MeasurableSpace.comap (vals (ix n m)) inferInstance] (vals (ix n m)) :=
    comap_measurable _
  have h1 := (measurable_pi_apply (finProdFinEquiv (i, (⟨j, hj⟩ : Fin m)))).comp h
  convert h1 using 1
  funext y
  simp [vals, ix]

/-- **It is enough to look at finitely many tests.** -/
theorem af_row {Q Q' : Measure (Row n)} [IsProbabilityMeasure Q] [IsProbabilityMeasure Q'] {c : ℝ}
    (h : ∀ (N : ℕ) (x : Fin N → Fin n × Test slab), c ≤ af (Q.map (vals x)) (Q'.map (vals x))) :
    c ≤ af Q Q' := by
  have h1 := aff_lim (fun m => vals (ix n m)) (fun m => measurable_vals _) (fun m m' hm => ?_) ?_ Q Q'
  · have h2 : aff Q Q' ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (N11_1FinAff.aff_le_one Q Q')
    exact ge_of_tendsto ((ENNReal.tendsto_toReal h2).comp h1) (Eventually.of_forall fun m => h _ _)
  · refine measurable_iff_comap_le.1 ?_
    exact @measurable_pi_iff _ _ _ (MeasurableSpace.comap (vals (ix n m')) inferInstance) _ _ |>.2
      fun a => ix_meas (n := n) (m := m') _ _ ((finProdFinEquiv.symm a).2.2.trans_le hm)
  · refine le_antisymm (iSup_le fun m => (measurable_vals _).comap_le) ?_
    refine iSup_le fun i => ?_
    rw [LQGMetric.distOn_measurableSpace_eq_comap, MeasurableSpace.comap_comp]
    refine measurable_iff_comap_le.1 ?_
    refine @measurable_pi_iff _ _ _ (⨆ m, MeasurableSpace.comap (vals (ix n m)) inferInstance) _ _ |>.2
      fun j => ?_
    have h3 := ix_meas (n := n) (m := Nat.pair j.1 j.2 + 1) i (Nat.pair j.1 j.2) (Nat.lt_succ_self _)
    rw [Nat.unpair_pair] at h3
    exact h3.mono (le_iSup (fun m => MeasurableSpace.comap (vals (ix n m)) inferInstance) _) le_rfl

end IGBlueprint.Lib.Wid.N11_1RepNear
