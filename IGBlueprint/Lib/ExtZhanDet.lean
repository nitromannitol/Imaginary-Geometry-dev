import Mathlib

/-! # Moments determine a law on a cube -/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped unitInterval

namespace IGBlueprint.Lib.ExtZhan

variable {K : Type} [Countable K]

/-- The coordinate functions. -/
def crd (k : K) : C(K → I, ℝ) := ⟨fun y => (y k : ℝ), by fun_prop⟩

omit [Countable K] in
theorem crd_prod (L : Multiset K) (y : K → I) :
    (L.map crd).prod y = (L.map fun k => (y k : ℝ)).prod := by
  induction L using Multiset.induction with
  | empty => simp
  | cons a L ih => simp [ih, crd]

theorem ext_of_moments {μ ν : Measure (K → I)} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : ∀ L : Multiset K, ∫ y, (L.map fun k => (y k : ℝ)).prod ∂μ = ∫ y, (L.map fun k => (y k : ℝ)).prod ∂ν) :
    μ = ν := by
  let A : Subalgebra ℝ C(K → I, ℝ) := Algebra.adjoin ℝ (range crd)
  have hA : A.SeparatesPoints := by
    intro y z hyz
    obtain ⟨k, hk⟩ := Function.ne_iff.1 hyz
    exact ⟨crd k, ⟨crd k, Algebra.subset_adjoin ⟨k, rfl⟩, rfl⟩, fun e => hk (Subtype.ext e)⟩
  have hd := ContinuousMap.subalgebra_topologicalClosure_eq_top_of_separatesPoints A hA
  have hi : ∀ (ρ : Measure (K → I)) [IsFiniteMeasure ρ] (f : C(K → I, ℝ)), Integrable f ρ := fun ρ _ f =>
    f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)
  let S : Submodule ℝ C(K → I, ℝ) :=
    { carrier := {f | ∫ y, f y ∂μ = ∫ y, f y ∂ν}
      zero_mem' := by simp
      add_mem' := fun {f g} hf hg => by
        simp only [mem_setOf_eq, ContinuousMap.add_apply] at *
        rw [integral_add (hi μ f) (hi μ g), integral_add (hi ν f) (hi ν g), hf, hg]
      smul_mem' := fun c f hf => by
        simp only [mem_setOf_eq, ContinuousMap.smul_apply, smul_eq_mul] at *
        rw [integral_const_mul, integral_const_mul, hf] }
  have hcont : ∀ (ρ : Measure (K → I)) [IsFiniteMeasure ρ],
      Continuous fun f : C(K → I, ℝ) => ∫ y, f y ∂ρ := fun ρ _ => by
    refine continuous_iff_continuousAt.2 fun f => ?_
    refine tendsto_integral_filter_of_dominated_convergence (fun _ => ‖f‖ + 1)
      (Eventually.of_forall fun g => g.continuous.aestronglyMeasurable) ?_ (integrable_const _)
      (ae_of_all _ fun y => (continuous_eval_const (F := C(K → I, ℝ)) y).continuousAt)
    filter_upwards [Metric.ball_mem_nhds f one_pos] with g hg
    refine ae_of_all _ fun y => (g.norm_coe_le_norm y).trans ?_
    have := norm_le_norm_add_norm_sub' g f
    rw [Metric.mem_ball, dist_eq_norm] at hg
    linarith
  have hS : IsClosed (S : Set C(K → I, ℝ)) := isClosed_eq (hcont μ) (hcont ν)
  have hAS : (A : Set C(K → I, ℝ)) ⊆ S := by
    intro f hf
    have h1 : f ∈ Submodule.span ℝ ((Submonoid.closure (range (crd (K := K))) : Submonoid C(K → I, ℝ)) : Set C(K → I, ℝ)) := by
      rw [← Algebra.adjoin_eq_span]; exact hf
    refine Submodule.span_le.2 (fun g hg => ?_) h1
    obtain ⟨L, hL, rfl⟩ := Submonoid.exists_multiset_of_mem_closure hg
    have : ∃ L' : Multiset K, L'.map crd = L := by
      clear hg
      induction L using Multiset.induction with
      | empty => exact ⟨0, rfl⟩
      | cons a L ih =>
        obtain ⟨L', rfl⟩ := ih fun y hy => hL y (Multiset.mem_cons_of_mem hy)
        obtain ⟨k, rfl⟩ := hL a (Multiset.mem_cons_self _ _)
        exact ⟨k ::ₘ L', by simp⟩
    obtain ⟨L', rfl⟩ := this
    change ∫ y, (L'.map crd).prod y ∂μ = ∫ y, (L'.map crd).prod y ∂ν
    simp only [crd_prod]; exact h L'
  refine ext_of_forall_integral_eq_of_IsFiniteMeasure fun f => ?_
  have h2 : f.toContinuousMap ∈ A.topologicalClosure := by rw [hd]; trivial
  exact closure_minimal hAS hS h2

end IGBlueprint.Lib.ExtZhan
