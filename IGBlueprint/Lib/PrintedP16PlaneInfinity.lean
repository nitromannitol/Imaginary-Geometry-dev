import IGBlueprint.Lib.PrintedP16PlaneInfinityTop
import IGBlueprint.Lib.PrintedP16CurveEndRepr

/-! # Theorem 1.6 in the whole plane at a time which may be infinite -/

set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.PrintedIV
open IGBlueprint IGBlueprint.Lib LQGMetric

/-- **Theorem 1.6 in the whole plane at a time of the curve which may be infinite.** At the time
infinity the conditional means at finite times converge, the limit is harmonic off the curve, and
the mean of the free field given the curve is that limit up to one integer multiple of `p.r`; at a
finite time it is the mean of the ray at that time. -/
theorem plane_markov_curve_end_mean (p : Seed) (hp : p.good) (J : Measure (PlanePair p))
    (hJ : PlanePrescription p J) (hJf : J.map Prod.fst = p.rayLaw) {τ : PlaneRay → EReal}
    (hτ : AEMeasurable τ p.rayLaw) (hbot : ∀ᵐ e ∂p.rayLaw, τ e ≠ ⊥)
    (hstop : ∀ t : ℝ, Known p.rayLaw (observed fun e : PlaneRay => e.prefixTo t)
      {e | τ e ≤ (t : EReal)}) :
    ∃ M : PlanePair p → PlaneField, MeanRepresented p J τ M ∧
      ModGreenGiven J (⨆ n, readSigma J (fun x => x.1.prefixTo (stopAt τ n x.1))) Prod.snd M
        (fun x => outsideUpTo x.1 (τ x.1)) := by
  obtain ⟨M, hM⟩ := plane_markov_curve_end p hp J hJ hJf hτ hbot hstop
  refine ⟨M, ?_, hM⟩
  have hpath := PlaneInf.ae_path p hp J hJ hJf
  have hfin := plane_markov_curve_end_repr p hp J hJ hJf hτ hbot hstop M hM
  have htop := PlaneInf.ae_repr_top p hp J hJ hJf hτ hbot hstop M hM hpath
  have hbJ := PlaneInf.ae_of_ray p J hJf hbot
  unfold MeanRepresented
  filter_upwards [hpath, hfin, htop, hbJ] with x hP h1 h2 h3
  refine ⟨fun _ => hP.tendsto_mean, ?_⟩
  by_cases h : τ x.1 = ⊤
  · rw [h]
    exact ⟨hP.harmonic_limit, h2 h⟩
  · obtain ⟨hB, n, hn⟩ := h1 h
    have e1 : outsideUpTo x.1 (τ x.1) = x.1.outside (τ x.1).toReal := by
      have e : τ x.1 = (((τ x.1).toReal : ℝ) : EReal) := (EReal.coe_toReal h h3).symm
      have e2 : {s : ℝ | (s : EReal) ≤ τ x.1} = Iic (τ x.1).toReal := by
        ext s
        rw [mem_ofPred_eq, mem_Iic, ← EReal.coe_le_coe_iff, ← e]
      unfold outsideUpTo
      rw [e2]
      rfl
    have e3 : meanUpTo p x.1 (τ x.1) = x.1.mean p (τ x.1).toReal := by
      funext w
      exact ite_eq_right h
    rw [e1, e3]
    exact ⟨hB.1, n, hn⟩

end IGBlueprint.PrintedIV
