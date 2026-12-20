import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.UniformSpace.CompactConvergence
import Mathlib.Topology.Maps.Proper.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Continuous maps on a fixed compact set have a Borel injectivity event
and a Borel inverse on their image whenever injective. This can be used
even on a total family of candidate chart codes. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory Metric
open scoped Classical

namespace IGBlueprint.Lib.N4_6CompactInverse

variable {X Y : Type*} [MetricSpace X] [CompactSpace X] [MetricSpace Y]

/-- Collisions at a fixed positive distance are a closed event for continuous
maps on compact domains. -/
theorem isClosed_collision (r : ℝ) :
    IsClosed {f : C(X,Y) | ∃ x y : X, r ≤ dist x y ∧ f x = f y} := by
  have hc : IsClosed {p : C(X,Y) × (X × X) |
      r ≤ dist p.2.1 p.2.2 ∧ p.1 p.2.1 = p.1 p.2.2} :=
    (isClosed_le continuous_const (continuous_snd.fst.dist continuous_snd.snd)).inter
      (isClosed_eq (continuous_eval.comp (continuous_fst.prodMk continuous_snd.fst))
        (continuous_eval.comp (continuous_fst.prodMk continuous_snd.snd)))
  have h := isClosedMap_fst_of_compactSpace _ hc
  convert h using 1
  ext f
  simp only [mem_setOf_eq,mem_image,Prod.exists,exists_and_right,exists_eq_right]

variable [MeasurableSpace X] [BorelSpace X] [MeasurableSpace Y] [BorelSpace Y]
    [SecondCountableTopology Y] [CompleteSpace Y]

/-- Injectivity on the whole compact parameter domain is Borel. -/
theorem measurableSet_injective : MeasurableSet {f : C(X,Y) | Function.Injective f} := by
  have he : {f : C(X,Y) | Function.Injective f}ᶜ =
      ⋃ n : ℕ, {f : C(X,Y) | ∃ x y : X, 1/((n : ℝ)+1) ≤ dist x y ∧ f x = f y} := by
    ext f
    simp only [mem_compl_iff,mem_setOf_eq,mem_iUnion]
    constructor
    · intro h
      obtain ⟨x,y,he,hne⟩ := Function.not_injective_iff.1 h
      obtain ⟨n,hn⟩ := exists_nat_one_div_lt (dist_pos.2 hne)
      exact ⟨n,x,y,hn.le,he⟩
    · rintro ⟨n,x,y,hr,he⟩ hf
      rw [hf he,dist_self] at hr
      have hpos : (0 : ℝ) < 1/((n : ℝ)+1) := by positivity
      linarith
  apply MeasurableSet.of_compl
  rw [he]
  exact MeasurableSet.iUnion fun n => (isClosed_collision (1/((n : ℝ)+1))).measurableSet

/-- Simultaneously invert every injective continuous map on a compact domain.
Outside its image the inverse has an arbitrary fixed default. -/
theorem exists_measurable_compact_inverse [Nonempty X] :
    ∃ G : C(X,Y) × Y → X, Measurable G ∧
      ∀ f : C(X,Y), Function.Injective f → ∀ x, G (f,f x) = x := by
  let E : Set (C(X,Y)) := {f | Function.Injective f}
  have hE : MeasurableSet E := measurableSet_injective
  haveI : StandardBorelSpace E := hE.standardBorel
  haveI : StandardBorelSpace X := inferInstance
  let F (p : E × X) : C(X,Y) × Y := (p.1.1,p.1.1 p.2)
  have hFm : Measurable F := (measurable_subtype_coe.comp measurable_fst).prodMk
    (continuous_eval.measurable.comp ((measurable_subtype_coe.comp measurable_fst).prodMk measurable_snd))
  have hFi : Function.Injective F := by
    intro p q he
    have h1 : p.1 = q.1 := Subtype.ext (congrArg Prod.fst he)
    have h2 : p.1.1 p.2 = q.1.1 q.2 := congrArg Prod.snd he
    rw [← h1] at h2
    exact Prod.ext h1 (p.1.2 h2)
  by_cases he : Nonempty E
  · letI : Nonempty E := he
    let e := hFm.measurableEmbedding hFi
    refine ⟨fun p => (e.invFun p).2,measurable_snd.comp e.measurable_invFun,?_⟩
    intro f hf x
    exact congrArg Prod.snd (e.leftInverse_invFun (⟨f,hf⟩,x))
  · refine ⟨fun _ => Classical.choice inferInstance,measurable_const,?_⟩
    intro f hf
    exact (he ⟨⟨f,hf⟩⟩).elim

end IGBlueprint.Lib.N4_6CompactInverse
