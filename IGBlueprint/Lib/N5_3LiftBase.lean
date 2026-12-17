import IGBlueprint.Lib.N4_2Core

/-! Secant argument lifts for the two-order comparison of Section 5.3. The circle covering
lifts a continuous nonzero function on a convex parameter domain by contracting to the
normalization point. In particular a directed simple chord has a uniquely normalized lift on
the entire ordered parameter triangle, including its two end edges. -/

set_option autoImplicit false

noncomputable section

open Set Filter Topology unitInterval
open scoped Classical

namespace IGBlueprint.Lib.N5_3LiftBase

open IGBlueprint IGBlueprint.Lib.N4_2

/-- The normalized complex argument in the circle determines the real argument lift. -/
theorem argOf_of_exp_eq_unit {a : ℝ} {z : ℂ} (hz : z ≠ 0) (he : Circle.exp a = unit z) : ArgOf a z := by
  have h := congrArg (fun u : Circle => (u : ℂ)) he
  rw [Circle.coe_exp, coe_unit hz] at h
  have hn : (‖z‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.2 hz
  refine ⟨hz, ?_⟩
  exact ((eq_div_iff hn).1 h).symm.trans (mul_comm _ _)

/-- Lifts with a common normalization of a nonvanishing function coincide on a preconnected
set. -/
theorem arg_lifts_eqOn {E : Type*} [TopologicalSpace E] {D : Set E} (hD : IsPreconnected D)
    {f : E → ℂ} {a b : E → ℝ} (ha : ContinuousOn a D) (hb : ContinuousOn b D)
    (ha' : ∀ z ∈ D, ArgOf (a z) (f z)) (hb' : ∀ z ∈ D, ArgOf (b z) (f z))
    {z₀ : E} (hz₀ : z₀ ∈ D) (h₀ : a z₀ = b z₀) : EqOn a b D := by
  letI : PreconnectedSpace D := isPreconnected_iff_preconnectedSpace.mp hD
  have e : (fun z : D => a z) = fun z : D => b z :=
    Circle.isCoveringMap_exp.eq_of_comp_eq ha.domRestrict hb.domRestrict
      (funext fun z => (exp_eq_unit (ha' z z.2)).trans (exp_eq_unit (hb' z z.2)).symm)
      ⟨z₀, hz₀⟩ h₀
  exact fun z hz => congrFun e ⟨z, hz⟩

/-- A continuous nonvanishing function on a convex set has a continuous real argument lift
with any specified argument at a point of the set. -/
theorem exists_arg_lift_convex {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {D : Set E} (hD : Convex ℝ D) {f : E → ℂ} (hf : ContinuousOn f D)
    (hfn : ∀ z ∈ D, f z ≠ 0) {z₀ : E} (hz₀ : z₀ ∈ D) {a₀ : ℝ} (ha₀ : ArgOf a₀ (f z₀)) :
    ∃ a : E → ℝ, ContinuousOn a D ∧ a z₀ = a₀ ∧ ∀ z ∈ D, ArgOf (a z) (f z) := by
  let H : I × D → E := fun p => (1 - (p.1 : ℝ)) • z₀ + (p.1 : ℝ) • (p.2 : E)
  have hH (p : I × D) : H p ∈ D := by
    exact hD hz₀ p.2.2 (sub_nonneg.2 p.1.2.2) p.1.2.1 (by ring)
  have hcH : Continuous H := by
    unfold H
    fun_prop
  have hfc : Continuous (f ∘ H) := hf.comp_continuous hcH hH
  have hU : Continuous (fun p : I × D => unit (f (H p))) := by
    have h := hfc.div (Complex.continuous_ofReal.comp hfc.norm) fun p => by
      change (‖f (H p)‖ : ℂ) ≠ 0
      exact_mod_cast norm_ne_zero_iff.2 (hfn (H p) (hH p))
    refine continuous_induced_rng.2 (h.congr fun p => ?_)
    exact (coe_unit (hfn (H p) (hH p))).symm
  let U : C(I × D, Circle) := ⟨fun p => unit (f (H p)), hU⟩
  let A₀ : C(D, ℝ) := ContinuousMap.const D a₀
  have hU0 : ∀ x : D, U (0, x) = Circle.exp (A₀ x) := by
    intro x
    change unit (f (H (0, x))) = Circle.exp a₀
    change unit (f ((1 - (0 : ℝ)) • z₀ + (0 : ℝ) • (x : E))) = Circle.exp a₀
    simp only [sub_zero, one_smul, zero_smul, add_zero]
    exact (exp_eq_unit ha₀).symm
  let L := Circle.isCoveringMap_exp.liftHomotopy U A₀ hU0
  have hL (p : I × D) : Circle.exp (L p) = U p :=
    congrFun (Circle.isCoveringMap_exp.liftHomotopy_lifts U A₀ hU0) p
  have hzL : L (1, ⟨z₀, hz₀⟩) = a₀ := by
    have he : (fun r : I => L (r, ⟨z₀, hz₀⟩)) = fun _ : I => a₀ := by
      refine Circle.isCoveringMap_exp.eq_of_comp_eq
        (L.continuous.comp (continuous_id.prodMk continuous_const)) continuous_const ?_ 0 ?_
      · funext r
        change Circle.exp (L (r, ⟨z₀, hz₀⟩)) = Circle.exp a₀
        rw [hL]
        have e : H (r, ⟨z₀, hz₀⟩) = z₀ := by
          change (1 - (r : ℝ)) • z₀ + (r : ℝ) • z₀ = z₀
          rw [← add_smul, sub_add_cancel, one_smul]
        change unit (f (H (r, ⟨z₀, hz₀⟩))) = Circle.exp a₀
        rw [e, exp_eq_unit ha₀]
      · exact Circle.isCoveringMap_exp.liftHomotopy_zero U A₀ hU0 ⟨z₀, hz₀⟩
    exact congrFun he 1
  let a : E → ℝ := fun z => if hz : z ∈ D then L (1, ⟨z, hz⟩) else 0
  have ha (z : D) : a z = L (1, z) := by simp [a, z.2]
  refine ⟨a, ?_, (ha ⟨z₀, hz₀⟩).trans hzL, ?_⟩
  · rw [continuousOn_iff_continuous_restrict]
    exact (L.continuous.comp (continuous_const.prodMk continuous_id)).congr fun z => (ha z).symm
  · intro z hz
    apply argOf_of_exp_eq_unit (hfn z hz)
    rw [ha ⟨z, hz⟩, hL]
    change unit (f (H (1, ⟨z, hz⟩))) = unit (f z)
    simp [H]

/-- Ordered pairs of distinct parameters of a directed chord. -/
def orderedTriangle : Set (ℝ × ℝ) := {p | 0 ≤ p.1 ∧ p.1 < p.2 ∧ p.2 ≤ 1}

theorem convex_orderedTriangle : Convex ℝ orderedTriangle := by
  intro x hx y hy a b ha hb hab
  have hpos : 0 < a * (x.2 - x.1) + b * (y.2 - y.1) := by
    have hx' := sub_pos.2 hx.2.1
    have hy' := sub_pos.2 hy.2.1
    rcases ha.eq_or_lt with h | h
    · have hb' : 0 < b := by linarith
      have h : 0 < b * (y.2 - y.1) := mul_pos hb' hy'
      nlinarith
    · exact add_pos_of_pos_of_nonneg (mul_pos h hx') (mul_nonneg hb hy'.le)
  refine ⟨?_, ?_, ?_⟩
  · change 0 ≤ a * x.1 + b * y.1
    exact add_nonneg (mul_nonneg ha hx.1) (mul_nonneg hb hy.1)
  · change a * x.1 + b * y.1 < a * x.2 + b * y.2
    linarith
  · change a * x.2 + b * y.2 ≤ 1
    calc a * x.2 + b * y.2 ≤ a * 1 + b * 1 := add_le_add
          (mul_le_mul_of_nonneg_left hx.2.2 ha) (mul_le_mul_of_nonneg_left hy.2.2 hb)
      _ = 1 := by linarith

def secant (γ : ℝ → ℂ) (p : ℝ × ℝ) : ℂ := γ p.2 - γ p.1

/-- A simple directed chord with ends `-1,1` has a global continuous forward-secant argument
on the ordered parameter triangle, equal to zero at the pair of endpoints. -/
theorem exists_secant_lift {γ : ℝ → ℂ} (hγ : ContinuousOn γ (Icc 0 1))
    (hi : InjOn γ (Icc 0 1)) (h₀ : γ 0 = -1) (h₁ : γ 1 = 1) :
    ∃ a : ℝ × ℝ → ℝ, ContinuousOn a orderedTriangle ∧ a (0, 1) = 0 ∧
      ∀ p ∈ orderedTriangle, ArgOf (a p) (secant γ p) := by
  have h0 (p : ℝ × ℝ) (hp : p ∈ orderedTriangle) : p.1 ∈ Icc (0 : ℝ) 1 :=
    ⟨hp.1, hp.2.1.le.trans hp.2.2⟩
  have h1 (p : ℝ × ℝ) (hp : p ∈ orderedTriangle) : p.2 ∈ Icc (0 : ℝ) 1 :=
    ⟨hp.1.trans hp.2.1.le, hp.2.2⟩
  have hc : ContinuousOn (secant γ) orderedTriangle :=
    (hγ.comp continuous_snd.continuousOn h1).sub (hγ.comp continuous_fst.continuousOn h0)
  have hn (p : ℝ × ℝ) (hp : p ∈ orderedTriangle) : secant γ p ≠ 0 :=
    fun h => hp.2.1.ne ((hi (h1 p hp) (h0 p hp) (sub_eq_zero.1 h)).symm)
  refine exists_arg_lift_convex convex_orderedTriangle hc hn (z₀ := (0, 1)) (a₀ := 0)
    ⟨le_rfl, zero_lt_one, le_rfl⟩ ?_
  unfold secant ArgOf cis
  rw [h₀, h₁]
  norm_num

/-- The normalized forward-secant lift is unique on the whole triangle. -/
theorem secant_lift_unique {γ : ℝ → ℂ} {a b : ℝ × ℝ → ℝ}
    (ha : ContinuousOn a orderedTriangle) (hb : ContinuousOn b orderedTriangle)
    (ha' : ∀ p ∈ orderedTriangle, ArgOf (a p) (secant γ p))
    (hb' : ∀ p ∈ orderedTriangle, ArgOf (b p) (secant γ p))
    (h₀ : a (0, 1) = b (0, 1)) : EqOn a b orderedTriangle :=
  arg_lifts_eqOn convex_orderedTriangle.isPreconnected ha hb ha' hb'
    (z₀ := (0, 1)) ⟨le_rfl, zero_lt_one, le_rfl⟩ h₀

end IGBlueprint.Lib.N5_3LiftBase
