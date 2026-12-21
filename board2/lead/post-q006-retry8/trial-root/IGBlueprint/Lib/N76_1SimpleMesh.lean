import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Topology.MetricSpace.Pseudo.Basic

/-! Finite measurable approximations on a compact parameter space, with
actual cell masses for the corresponding finite integration sums. -/

set_option autoImplicit false
noncomputable section

open Set MeasureTheory Metric Filter Topology
open scoped Classical

namespace IGBlueprint.Lib.N76_1SimpleMesh

variable {A : Type*} [MetricSpace A] [MeasurableSpace A] [BorelSpace A]

/-- Every point of a compact metric parameter space admits a measurable
finite-valued approximation at any fixed positive distance. -/
theorem exists_simple_mesh [CompactSpace A] [Nonempty A] {δ : ℝ} (hδ : 0<δ) :
    ∃ s : SimpleFunc A A,∀ a,dist (s a) a<δ := by
  classical
  obtain ⟨S,hs,hSf,hcover⟩ := (show IsCompact (univ : Set A) from isCompact_univ).finite_cover_balls hδ
  have h (E : Finset A) : ∃ s : SimpleFunc A A,∀ a, (∃ x∈E,a∈ball x δ)→dist (s a) a<δ := by
    induction E using Finset.induction_on with
    | empty => exact ⟨SimpleFunc.const A (Classical.choice inferInstance),by simp⟩
    | insert x E hx ih =>
      obtain ⟨f,hf⟩ := ih
      refine ⟨SimpleFunc.piecewise (ball x δ) measurableSet_ball (SimpleFunc.const A x) f,fun a ha=>?_⟩
      rw [SimpleFunc.piecewise_apply]
      by_cases hm : a∈ball x δ
      · rw [if_pos hm,SimpleFunc.const_apply,dist_comm]
        exact hm
      · rw [if_neg hm]
        apply hf
        obtain ⟨y,hy,hy'⟩ := ha
        exact ⟨y,(Finset.mem_insert.1 hy).resolve_left (fun he=>hm (he▸hy')),hy'⟩
  obtain ⟨f,hf⟩ := h hSf.toFinset
  refine ⟨f,fun a=>hf a ?_⟩
  obtain ⟨x,hx⟩ := mem_iUnion.1 (hcover (mem_univ a))
  obtain ⟨hxS,hxa⟩ := mem_iUnion.1 hx
  exact ⟨x,hSf.mem_toFinset.2 hxS,hxa⟩

/-- Integrating a function of a finite approximation is exactly its
finite sum weighted by the actual masses of the measurable cells. -/
theorem integral_simple_composition {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {μ : Measure A} [IsFiniteMeasure μ] (s : SimpleFunc A A) (f : A→E) :
    (∫ a,f (s a)∂μ)=∑ x∈s.range,μ.real (s ⁻¹' {x}) • f x := by
  classical
  let F (x : A) : A→E := (s ⁻¹' {x}).indicator (fun _=>f x)
  have hF (x : A) : MeasurableSet (s ⁻¹' {x}) := s.measurableSet_fiber x
  have hi (x : A) : Integrable (F x) μ := (integrable_const (μ:=μ) (f x)).indicator (hF x)
  have he : (fun a=>f (s a))=fun a=>∑ x∈s.range,F x a := by
    funext a
    symm
    rw [Finset.sum_eq_single (s a)]
    · simp [F]
    · intro x _ hx
      simp [F,Ne.symm hx]
    · intro ha
      exact False.elim (ha (SimpleFunc.mem_range_self s a))
  rw [he,integral_finsetSum _ (fun x _=>hi x)]
  apply Finset.sum_congr rfl
  intro x hx
  change (∫ a,(s ⁻¹' {x}).indicator (fun _=>f x) a∂μ)=_
  rw [integral_indicator (hF x),setIntegral_const]

end IGBlueprint.Lib.N76_1SimpleMesh

#print axioms IGBlueprint.Lib.N76_1SimpleMesh.exists_simple_mesh
#print axioms IGBlueprint.Lib.N76_1SimpleMesh.integral_simple_composition
