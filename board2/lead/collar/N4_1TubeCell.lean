import IGBlueprint.Lib.N4_1ItoDensity
import IGBlueprint.Lib.N4_1ItoTaylor
import Mathlib.Topology.UniformSpace.HeineCantor

/-! Taylor expansion and the temporal fundamental theorem on an
individual short cell inside the protected space-time region. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory
open scoped NNReal
namespace IGBlueprint.Lib.N4_1

theorem tube_spatial_step {X : ℝ≥0 → ℝ} {f d h j : ℝ≥0 → ℝ → ℝ}
    {P : Set (ℝ≥0 × ℝ)} (hP : IsCompact P)
    (hj : ContinuousOn (fun p => j p.1 p.2) P)
    (hder : ∀ p ∈ P, HasDerivAt (f p.1) (d p.1 p.2) p.2 ∧
      HasDerivAt (d p.1) (2*h p.1 p.2) p.2 ∧ HasDerivAt (h p.1) (j p.1 p.2) p.2) :
    ∃ C ≥ 0, ∀ u v : ℝ≥0, (∀ x ∈ uIcc (X u) (X v), (u,x)∈P) →
      |f u (X v)-f u (X u)-d u (X u)*(X v-X u)-h u (X u)*(X v-X u)^2| ≤
        C*|X v-X u|^3 := by
  obtain ⟨C,hC⟩ := hP.exists_bound_of_continuousOn hj
  let K := max C 0
  have hK : 0 ≤ K := le_max_right _ _
  refine ⟨2*K,by positivity,fun u v hs => ?_⟩
  exact spatial_remainder (fun z hz => (hder _ (hs z hz)).1)
    (fun z hz => (hder _ (hs z hz)).2.1) (fun z hz => (hder _ (hs z hz)).2.2)
    (fun z hz => (by simpa [Real.norm_eq_abs,K] using (hC _ (hs z hz)).trans (le_max_left C 0))) hK

theorem tube_temporal_step {f : ℝ≥0 → ℝ → ℝ} {V : ℝ≥0 × ℝ → ℝ}
    {P : Set (ℝ≥0 × ℝ)} (hf : ContinuousOn (fun p => f p.1 p.2) P)
    (hV : ContinuousOn V P) {u v : ℝ≥0} (huv : u≤v) {x : ℝ}
    (hP : ∀ t ∈ Icc u v, (t,x)∈P)
    (hder : ∀ r ∈ Ioo (u:ℝ) v, HasDerivAt (fun t : ℝ => f t.toNNReal x) (V (r.toNNReal,x)) r) :
    IntervalIntegrable (fun r : ℝ => V (r.toNNReal,x)) volume u v ∧
    f v x-f u x = ∫ r in (u:ℝ)..v, V (r.toNNReal,x) := by
  have hsub : MapsTo (fun r : ℝ => (r.toNNReal,x)) (Icc (u:ℝ) v) P := by
    intro r hr
    apply hP
    have hco : 0 ≤ r := u.coe_nonneg.trans hr.1
    rw [mem_Icc,← NNReal.coe_le_coe,← NNReal.coe_le_coe,Real.coe_toNNReal r hco]
    exact hr
  have hfc := hf.comp (continuous_real_toNNReal.prodMk continuous_const).continuousOn hsub
  have hVc := hV.comp (continuous_real_toNNReal.prodMk continuous_const).continuousOn hsub
  have hi := hVc.intervalIntegrable_of_Icc (μ := volume) (NNReal.coe_le_coe.2 huv)
  refine ⟨hi,?_⟩
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (NNReal.coe_le_coe.2 huv) hfc hder hi
  simpa only [Function.comp_apply,Real.toNNReal_coe] using h.symm

end IGBlueprint.Lib.N4_1

#print axioms IGBlueprint.Lib.N4_1.tube_spatial_step
#print axioms IGBlueprint.Lib.N4_1.tube_temporal_step
