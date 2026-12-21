import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.MetricSpace.Pseudo.Defs

/-! Deterministic extension of the actual positive-width scalar readings
from finite-net estimates. No exceptional set is introduced here. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology

namespace IGBlueprint.Lib.N76_1ChainExtension

variable {X : Type*} [MetricSpace X]

/-- Geometric edge bounds on the net approximants provide one continuous
reading on the entire metric space, which agrees with every actual
reading on the positive-width domain. -/
theorem exists_extension {A : Set X} {f : X → ℝ} (hf : ContinuousOn f A)
    {a : ℕ → X → X} {δ : ℕ → ℝ} (hδ : ∀ n,0<δ n)
    (hδ0 : Tendsto δ atTop (𝓝 0)) (ha : ∀ n x,a n x∈A)
    (hd : ∀ n x,dist (a n x) x≤δ n) {C q : ℝ} (hC : 0≤C)
    (hq0 : 0≤q) (hq1 : q<1)
    (hedge : ∀ n x,dist (f (a n x)) (f (a (n+1) x))≤C*q^n)
    (hpair : ∀ n x y,dist x y≤δ n → dist (f (a n x)) (f (a n y))≤C*q^n) :
    ∃ F : X → ℝ, UniformContinuous F ∧ EqOn F f A ∧
      (∀ x n,dist (f (a n x)) (F x)≤C*q^n/(1-q)) ∧
      ∀ n x y,dist x y≤δ n → dist (F x) (F y)≤2*(C*q^n/(1-q))+C*q^n := by
  have hlim (x : X) : ∃ y : ℝ,Tendsto (fun n=>f (a n x)) atTop (𝓝 y) :=
    cauchySeq_tendsto_of_complete (cauchySeq_of_le_geometric q C hq1 (fun n=>hedge n x))
  choose F hF using hlim
  have hbound (x : X) (n : ℕ) : dist (f (a n x)) (F x)≤C*q^n/(1-q) :=
    dist_le_of_le_geometric_of_tendsto q C hq1 (fun j=>hedge j x) (hF x) n
  have hmod (n : ℕ) (x y : X) (hxy : dist x y≤δ n) :
      dist (F x) (F y)≤2*(C*q^n/(1-q))+C*q^n := by
    calc
      _ ≤ dist (F x) (f (a n x)) + dist (f (a n x)) (F y) := dist_triangle _ _ _
      _ ≤ dist (F x) (f (a n x)) + (dist (f (a n x)) (f (a n y))+dist (f (a n y)) (F y)) :=
        add_le_add_right (dist_triangle _ _ _) _
      _ ≤ _ := by
        rw [dist_comm (F x)]
        linarith [hbound x n,hbound y n,hpair n x y hxy]
  refine ⟨F,?_,?_,hbound,hmod⟩
  · apply Metric.uniformContinuous_iff.2
    intro ε hε
    have ht : Tendsto (fun n : ℕ=>2*(C*q^n/(1-q))+C*q^n) atTop (𝓝 0) := by
      have hq := (tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq1).const_mul C
      simpa using ((hq.div_const (1-q)).const_mul 2).add hq
    obtain ⟨n,hn⟩ := eventually_atTop.1 (ht.eventually (Iio_mem_nhds hε))
    exact ⟨δ n,hδ n,fun x y hxy=>(hmod n x y hxy.le).trans_lt (hn n le_rfl)⟩
  · intro x hx
    have ha0 : Tendsto (fun n=>a n x) atTop (𝓝 x) := by
      apply tendsto_iff_dist_tendsto_zero.2
      exact squeeze_zero (fun n=>dist_nonneg) (fun n=>hd n x) hδ0
    have haA := tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ha0
      (Eventually.of_forall fun n=>ha n x)
    exact tendsto_nhds_unique (hF x) ((hf x hx).tendsto.comp haA)

end IGBlueprint.Lib.N76_1ChainExtension

#print axioms IGBlueprint.Lib.N76_1ChainExtension.exists_extension
