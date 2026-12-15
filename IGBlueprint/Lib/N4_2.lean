import IGBlueprint.Geometry
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Topology.Homotopy.Lifting

/-! Helpers for node 4.2: argument increments over the parameter square.

The printed proof compares the argument increment of a nonvanishing continuous function on the
square `[0,1]²` along the diagonal with the increment along the bottom and right edges. Here:
* `increment_eq`: two continuous lifts of one circle-valued path have the same increment;
* `square_increment`: the diagonal increment equals bottom plus right for any continuous
  `I × I → Circle` (homotopy lifting through the covering map `Circle.exp`);
* `square_increment_arg`: the same statement for a nonvanishing `Q : ℝ × ℝ → ℂ` continuous on the
  closed square, with lifts given by `ArgOf`. -/

set_option autoImplicit false
noncomputable section

open Set unitInterval

namespace IGBlueprint.Lib.N4_2

/-- Two continuous lifts of one circle-valued path have the same increment. -/
lemma increment_eq {φ ψ : I → ℝ} (hφ : Continuous φ) (hψ : Continuous ψ)
    (h : ∀ t, Circle.exp (φ t) = Circle.exp (ψ t)) : φ 1 - φ 0 = ψ 1 - ψ 0 := by
  have hc : Circle.exp (φ 0 - ψ 0) = 1 := by
    rw [Circle.exp_sub, h 0, div_self']
  have key : φ = fun t => ψ t + (φ 0 - ψ 0) := by
    refine Circle.isCoveringMap_exp.eq_of_comp_eq hφ (hψ.add continuous_const) ?_ 0 ?_
    · funext t
      simp only [Function.comp, Circle.exp_add, hc, mul_one, h t]
    · ring
  have h1 : φ 1 = ψ 1 + (φ 0 - ψ 0) := congrFun key 1
  linarith

/-- Diagonal increment = bottom-edge increment + right-edge increment, for lifts of a
continuous circle-valued map on the square. -/
lemma square_increment (u : I × I → Circle) (hu : Continuous u) (α β ε : I → ℝ)
    (hα : Continuous α) (hβ : Continuous β) (hε : Continuous ε)
    (hαu : ∀ t, Circle.exp (α t) = u (t, t))
    (hβu : ∀ s, Circle.exp (β s) = u (s, 0))
    (hεu : ∀ t, Circle.exp (ε t) = u (1, t)) :
    α 1 - α 0 = (β 1 - β 0) + (ε 1 - ε 0) := by
  have cov := Circle.isCoveringMap_exp
  let U : C(I × I, Circle) := ⟨u, hu⟩
  let γ0 : C(I, Circle) := ⟨fun t => u (0, t), hu.comp (continuous_const.prodMk continuous_id)⟩
  have hγ0 : γ0 0 = Circle.exp (Complex.arg (u (0, 0) : ℂ)) := (Circle.exp_arg _).symm
  let Γ0 := cov.liftPath γ0 _ hγ0
  have H0 : ∀ a, U (0, a) = Circle.exp (Γ0 a) := fun a =>
    (congrFun (cov.liftPath_lifts γ0 _ hγ0) a).symm
  let Θ := cov.liftHomotopy U Γ0 H0
  have hΘ : ∀ x, Circle.exp (Θ x) = u x := fun x => congrFun (cov.liftHomotopy_lifts U Γ0 H0) x
  have hd : α 1 - α 0 = Θ (1, 1) - Θ (0, 0) :=
    increment_eq (ψ := fun t => Θ (t, t)) hα
      (Θ.continuous.comp (continuous_id.prodMk continuous_id))
      (fun t => (hαu t).trans (hΘ (t, t)).symm)
  have hb : β 1 - β 0 = Θ (1, 0) - Θ (0, 0) :=
    increment_eq (ψ := fun s => Θ (s, 0)) hβ
      (Θ.continuous.comp (continuous_id.prodMk continuous_const))
      (fun s => (hβu s).trans (hΘ (s, 0)).symm)
  have hr : ε 1 - ε 0 = Θ (1, 1) - Θ (1, 0) :=
    increment_eq (ψ := fun t => Θ (1, t)) hε
      (Θ.continuous.comp (continuous_const.prodMk continuous_id))
      (fun t => (hεu t).trans (hΘ (1, t)).symm)
  linarith

/-- A nonzero complex number divided by its norm, as a point of the circle. -/
def unit (z : ℂ) : Circle :=
  ⟨if z = 0 then 1 else z / (‖z‖ : ℂ), by
    split_ifs with hz
    · simp [Submonoid.unitSphere]
    · simp [Submonoid.unitSphere, norm_div, hz]⟩

lemma coe_unit {z : ℂ} (hz : z ≠ 0) : (unit z : ℂ) = z / (‖z‖ : ℂ) := by
  simp [unit, hz]

lemma exp_eq_unit {x : ℝ} {z : ℂ} (h : ArgOf x z) : Circle.exp x = unit z := by
  obtain ⟨hz, hx⟩ := h
  apply Circle.ext
  have hn : (‖z‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.2 hz
  rw [coe_unit hz, Circle.coe_exp, eq_div_iff hn, mul_comm]
  conv_rhs => rw [hx]
  rfl

/-- `square_increment` for a nonvanishing `Q` continuous on the closed square, with the three
lifts given by `ArgOf` on `[0,1]`. -/
lemma square_increment_arg (Q : ℝ × ℝ → ℂ) (hQ : ContinuousOn Q (Icc 0 1 ×ˢ Icc 0 1))
    (hQ0 : ∀ x ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, Q x ≠ 0) (α β ε : ℝ → ℝ)
    (hα : ContinuousOn α (Icc 0 1)) (hβ : ContinuousOn β (Icc 0 1))
    (hε : ContinuousOn ε (Icc 0 1))
    (hαQ : ∀ t ∈ Icc (0 : ℝ) 1, ArgOf (α t) (Q (t, t)))
    (hβQ : ∀ s ∈ Icc (0 : ℝ) 1, ArgOf (β s) (Q (s, 0)))
    (hεQ : ∀ t ∈ Icc (0 : ℝ) 1, ArgOf (ε t) (Q (1, t))) :
    α 1 - α 0 = (β 1 - β 0) + (ε 1 - ε 0) := by
  have hmem : ∀ p : I × I, ((p.1 : ℝ), (p.2 : ℝ)) ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 :=
    fun p => ⟨p.1.2, p.2.2⟩
  have hQc : Continuous fun p : I × I => Q ((p.1 : ℝ), (p.2 : ℝ)) :=
    hQ.comp_continuous ((continuous_subtype_val.comp continuous_fst).prodMk
      (continuous_subtype_val.comp continuous_snd)) hmem
  have hu : Continuous fun p : I × I => unit (Q ((p.1 : ℝ), (p.2 : ℝ))) := by
    have hv : Continuous fun p : I × I =>
        Q ((p.1 : ℝ), (p.2 : ℝ)) / ((‖Q ((p.1 : ℝ), (p.2 : ℝ))‖ : ℝ) : ℂ) :=
      hQc.div (Complex.continuous_ofReal.comp hQc.norm) fun p => by
        exact_mod_cast norm_ne_zero_iff.2 (hQ0 _ (hmem p))
    refine continuous_induced_rng.2 ?_
    refine hv.congr fun p => ?_
    exact (coe_unit (hQ0 _ (hmem p))).symm
  have key := square_increment (fun p : I × I => unit (Q ((p.1 : ℝ), (p.2 : ℝ)))) hu
    (fun t => α t) (fun s => β s) (fun t => ε t)
    (hα.comp_continuous continuous_subtype_val fun t => t.2)
    (hβ.comp_continuous continuous_subtype_val fun t => t.2)
    (hε.comp_continuous continuous_subtype_val fun t => t.2)
    (fun t => exp_eq_unit (hαQ t t.2)) (fun s => exp_eq_unit (hβQ s s.2))
    (fun t => exp_eq_unit (hεQ t t.2))
  simpa using key

end IGBlueprint.Lib.N4_2
