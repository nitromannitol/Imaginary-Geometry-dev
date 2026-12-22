import IGBlueprint.Lib.N33_2_ReverseL2

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

/-! Node 33.2, task 09: downward convergence for complex observables. -/

namespace IGBlueprint.Lib.N33_2

theorem condExp_re_im {Ω : Type} [mΩ : MeasurableSpace Ω] (P : Measure Ω) (G : MeasurableSpace Ω)
    {Y : Ω → ℂ} (hY : Integrable Y P) :
    ∀ᵐ x ∂P, (P[Y|G]) x = (((P[fun y => (Y y).re|G]) x : ℝ) : ℂ) +
      (((P[fun y => (Y y).im|G]) x : ℝ) : ℂ) * Complex.I := by
  filter_upwards [Complex.reCLM.comp_condExp_comm (m := G) hY,
    Complex.imCLM.comp_condExp_comm (m := G) hY] with x h1 h2
  have e1 : ((P[Y|G]) x).re = (P[fun y => (Y y).re|G]) x := h1
  have e2 : ((P[Y|G]) x).im = (P[fun y => (Y y).im|G]) x := h2
  rw [← e1, ← e2, Complex.re_add_im]

theorem ReverseChar {Ω : Type} [mΩ : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (J : ℕ → MeasurableSpace Ω) (hj : Antitone J) (hle : ∀ n, J n ≤ mΩ)
    (Y : Ω → ℂ) (hy : MemLp Y 2 P) :
    TendstoInMeasure P (fun n => condExp (J n) P Y) atTop (condExp (⨅ n, J n) P Y) := by
  have hYi : Integrable Y P := hy.integrable one_le_two
  have hr : MemLp (fun y => (Y y).re) 2 P := hy.re
  have hi : MemLp (fun y => (Y y).im) 2 P := hy.im
  have h1 := tendstoInMeasure_iff_norm.1 (ReverseL2 P J hj hle _ hr)
  have h2 := tendstoInMeasure_iff_norm.1 (ReverseL2 P J hj hle _ hi)
  rw [tendstoInMeasure_iff_norm]
  intro ε hε
  have h3 := (h1 (ε/2) (half_pos hε)).add (h2 (ε/2) (half_pos hε))
  rw [add_zero] at h3
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h3
    (fun n => zero_le) fun n => ?_
  refine (measure_mono_ae ?_).trans (measure_union_le _ _)
  filter_upwards [condExp_re_im P (J n) hYi, condExp_re_im P (⨅ n, J n) hYi] with x a b
  intro hx
  change ε ≤ ‖(P[Y|J n]) x - (P[Y|⨅ n, J n]) x‖ at hx
  change ε/2 ≤ ‖(P[fun y => (Y y).re|J n]) x - (P[fun y => (Y y).re|⨅ n, J n]) x‖ ∨
    ε/2 ≤ ‖(P[fun y => (Y y).im|J n]) x - (P[fun y => (Y y).im|⨅ n, J n]) x‖
  by_contra hc
  rw [not_or, not_le, not_le, Real.norm_eq_abs, Real.norm_eq_abs] at hc
  have := Complex.norm_le_abs_re_add_abs_im ((P[Y|J n]) x - (P[Y|⨅ n, J n]) x)
  have hre : ((P[Y|J n]) x - (P[Y|⨅ n, J n]) x).re =
      (P[fun y => (Y y).re|J n]) x - (P[fun y => (Y y).re|⨅ n, J n]) x := by
    rw [a, b]
    simp
  have him : ((P[Y|J n]) x - (P[Y|⨅ n, J n]) x).im =
      (P[fun y => (Y y).im|J n]) x - (P[fun y => (Y y).im|⨅ n, J n]) x := by
    rw [a, b]
    simp
  rw [hre, him] at this
  linarith [hc.1, hc.2]

end IGBlueprint.Lib.N33_2
