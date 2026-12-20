import IGBlueprint.Lib.N20_0Kernel
import IGBlueprint.Lib.N20_0TraceRead
import Mathlib.Probability.Process.FiniteDimensionalLaws

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N20_0

/-- The normalization at zero recovers the real angular coordinate from one
inward radial path whenever the observation and zero follow the cut. -/
theorem angles_read_inward {a : PlaneRay} (ha : a.U 0 = fracTurn (a.U 0)) {s t : ℝ}
    (hs : s ≤ 0) (hst : s ≤ t) :
    (fracTurn (-(a.inward s).W (-s).toNNReal) + (a.inward s).W (-s).toNNReal -
        (a.inward s).W (t - s).toNNReal,
      (a.inward s).W (t - s).toNNReal - (a.inward s).V 0 (t - s).toNNReal) = (a.U t, a.X t) := by
  have h0 : s + (↑(-s).toNNReal : ℝ) = 0 := by rw [Real.coe_toNNReal _ (neg_nonneg.2 hs)]; ring
  have ht : s + (↑(t - s).toNNReal : ℝ) = t := by rw [Real.coe_toNNReal _ (sub_nonneg.2 hst)]; ring
  have hc := inward_cis_exteriorDriver a s (-s).toNNReal
  rw [show exteriorDriver a.U s (-s).toNNReal = -a.U 0 by unfold exteriorDriver; rw [h0]] at hc
  have hn (x : ℝ) : cis (-x) = (cis x)⁻¹ := by simp [cis, Complex.exp_neg]
  have hc' : cis (-(a.inward s).W (-s).toNNReal) = cis (a.U 0) := by
    rw [hn, hc, hn, inv_inv]
  have hfrac : fracTurn (-(a.inward s).W (-s).toNNReal) = a.U 0 := by
    exact (congrArg Complex.arg hc').trans ha.symm
  apply Prod.ext
  · change fracTurn (-(a.inward s).W (-s).toNNReal) + (a.inward s).W (-s).toNNReal -
      (a.inward s).W (t - s).toNNReal = a.U t
    rw [hfrac]
    simp only [PlaneRay.inward, h0, ht]
    ring
  · simp only [PlaneRay.inward, if_true, ht]
    ring

/-- The stationary cut kernel and the one-point stationary phase-gap measure
already determine the entire generated plane law. -/
theorem planeLaw_unique {q ρ μ : ℝ} (hq : 0 < q) (hρ : -2 < ρ)
    {P Q : Measure PlaneRay} (hP : PlaneLaw q ρ μ P) (hQ : PlaneLaw q ρ μ Q) : P = Q := by
  letI : IsProbabilityMeasure P := hP.1
  letI : IsProbabilityMeasure Q := hQ.1
  let A (a : PlaneRay) (t : ℝ) := (a.U t, a.X t)
  let T (a : PlaneRay) := (a.U, a.X, a.η, decide (Continuous a.U ∧ Continuous a.η), decide (Continuous a.X))
  have hT : Measurable T := Measurable.of_comap_le le_rfl
  have hU : Measurable (fun a : PlaneRay => a.U) := measurable_fst.comp hT
  have hX : Measurable (fun a : PlaneRay => a.X) := (measurable_fst.comp measurable_snd).comp hT
  have hA : Measurable A := Measurable.of_eval fun t =>
    ((measurable_pi_apply t).comp hU).prodMk ((measurable_pi_apply t).comp hX)
  have hfinite (I : Finset ℝ) : P.map (fun a => I.restrict (A a)) = Q.map (fun a => I.restrict (A a)) := by
    obtain ⟨b, hb⟩ := I.finite_toSet.bddBelow
    let s := min 0 b
    have hs : s ≤ 0 := min_le_left _ _
    have hst (t : I) : s ≤ (t : ℝ) := (min_le_right _ _).trans (hb t.2)
    let read (r : Radial) (t : I) :=
      (fracTurn (-r.W (-s).toNNReal) + r.W (-s).toNNReal - r.W ((t : ℝ) - s).toNNReal,
        r.W ((t : ℝ) - s).toNNReal - r.V 0 ((t : ℝ) - s).toNNReal)
    have hm : Measurable read := by
      apply Measurable.of_eval
      intro t
      have hW (u : ℝ≥0) : Measurable (fun r : Radial => r.W u) :=
        (measurable_pi_apply u).comp N20_1T.measurable_W
      have hc : Measurable fracTurn := Complex.measurable_arg.comp (by
        have hcis : Continuous cis := by unfold cis; fun_prop
        exact hcis.measurable)
      exact (((hc.comp (hW _).neg).add (hW _)).sub (hW _)).prodMk
        ((hW _).sub (RadTransfer.measurable_V 0 _))
    have hmap (M : Measure PlaneRay) (hM : PlaneLaw q ρ μ M) :
        M.map (fun a => I.restrict (A a)) = (M.map (fun a => a.inward s)).map read := by
      rw [AEMeasurable.map_map_of_aemeasurable hm.aemeasurable (hM.2.2 s).2.2.2.1]
      apply Measure.map_congr
      filter_upwards [hM.2.1] with a ha
      funext t
      exact (angles_read_inward ha.2.2 hs (hst t)).symm
    rw [hmap P hP, hmap Q hQ, inward_law_eq_of_planeLaw hq hρ hP hQ s]
  have he := ProbabilityTheory.isProjectiveLimit_map (P := P) (X := fun t a => A a t) hA.aemeasurable
  have hf := ProbabilityTheory.isProjectiveLimit_map (P := Q) (X := fun t a => A a t) hA.aemeasurable
  simp_rw [hfinite] at he
  have heq : P.map A = Q.map A := he.unique hf
  let split (p : ℝ → ℝ × ℝ) := (fun t => (p t).1, fun t => (p t).2)
  have hsplit : Measurable split := (Measurable.of_eval fun t => measurable_fst.comp (measurable_pi_apply t)).prodMk
    (Measurable.of_eval fun t => measurable_snd.comp (measurable_pi_apply t))
  apply planeLaw_eq_of_angle_law hP hQ
  change P.map (split ∘ A) = Q.map (split ∘ A)
  rw [← Measure.map_map hsplit hA, ← Measure.map_map hsplit hA, heq]

end IGBlueprint.Lib.N20_0
