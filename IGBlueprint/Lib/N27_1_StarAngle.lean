import IGBlueprint.Lib.N4_5X
import IGBlueprint.Lib.N5_3LiftEdge

/-! 27.1: a continuous angle on a star convex set. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric
open scoped Real Classical

namespace IGBlueprint.Lib.N27_1
open N4_2

theorem StarAngle {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {T : Set Z} {a b : Z} (hT : StarConvex ℝ a T) (ha : a ∈ T) (hb : b ∈ T)
    {f : Z → ℂ} (hf : ContinuousOn f T) (hn : ∀ z ∈ T, f z ≠ 0)
    {β : ℝ} (hβ : ArgOf β (f b)) :
    ∃ L : Z → ℝ, ContinuousOn L T ∧ (∀ z ∈ T, ArgOf (L z) (f z)) ∧ L b = β := by
  classical
  let H : unitInterval × T → Z := fun p => (1 - (p.1 : ℝ)) • a + (p.1 : ℝ) • (p.2 : Z)
  have hH (p : unitInterval × T) : H p ∈ T :=
    hT p.2.2 (sub_nonneg.2 p.1.2.2) p.1.2.1 (by ring)
  have hcH : Continuous H := by
    unfold H
    fun_prop
  have hfc : Continuous (f ∘ H) := hf.comp_continuous hcH hH
  have hU : Continuous (fun p : unitInterval × T => unit (f (H p))) := by
    have h := hfc.div (Complex.continuous_ofReal.comp hfc.norm) fun p => by
      change (‖f (H p)‖ : ℂ) ≠ 0
      exact_mod_cast norm_ne_zero_iff.2 (hn (H p) (hH p))
    refine continuous_induced_rng.2 (h.congr fun p => ?_)
    exact (coe_unit (hn (H p) (hH p))).symm
  let U : C(unitInterval × T, Circle) := ⟨fun p => unit (f (H p)), hU⟩
  let A₀ : C(T, ℝ) := ContinuousMap.const T (f a).arg
  have hU0 : ∀ x : T, U (0, x) = Circle.exp (A₀ x) := by
    intro x
    change unit (f ((1 - (0 : ℝ)) • a + (0 : ℝ) • (x : Z))) = Circle.exp (f a).arg
    simp only [sub_zero, one_smul, zero_smul, add_zero]
    exact (exp_eq_unit (argOf_arg (hn a ha))).symm
  let Λ := Circle.isCoveringMap_exp.liftHomotopy U A₀ hU0
  have hΛ (p : unitInterval × T) : Circle.exp (Λ p) = U p :=
    congrFun (Circle.isCoveringMap_exp.liftHomotopy_lifts U A₀ hU0) p
  let L₀ : Z → ℝ := fun z => if hz : z ∈ T then Λ (1, ⟨z, hz⟩) else 0
  have hL₀ (z : T) : L₀ z = Λ (1, z) := by simp [L₀, z.2]
  have hc : ContinuousOn L₀ T := by
    rw [continuousOn_iff_continuous_restrict]
    have h : Continuous (fun z : T => Λ ((1 : unitInterval), z)) := by fun_prop
    exact h.congr fun z => (hL₀ z).symm
  have hexp : ∀ z ∈ T, Circle.exp (L₀ z) = unit (f z) := by
    intro z hz
    rw [hL₀ ⟨z, hz⟩, hΛ]
    change unit (f ((1 - (1 : ℝ)) • a + (1 : ℝ) • z)) = unit (f z)
    simp only [sub_self, zero_smul, one_smul, zero_add]
  have hcorr : Circle.exp (β - L₀ b) = 1 := by
    rw [Circle.exp_sub, exp_eq_unit hβ, hexp b hb, div_self']
  refine ⟨fun z => L₀ z - L₀ b + β, (hc.sub continuousOn_const).add continuousOn_const,
    fun z hz => ?_, by ring⟩
  refine N5_3LiftBase.argOf_of_exp_eq_unit (hn z hz) ?_
  show Circle.exp (L₀ z - L₀ b + β) = unit (f z)
  rw [show L₀ z - L₀ b + β = L₀ z + (β - L₀ b) by ring, Circle.exp_add, hcorr, mul_one,
    hexp z hz]

end IGBlueprint.Lib.N27_1
