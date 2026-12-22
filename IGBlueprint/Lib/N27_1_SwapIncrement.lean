import IGBlueprint.Lib.N27_2Lift
import IGBlueprint.Lib.N27_2Turn
import IGBlueprint.Lib.N27_3_RealWindow
import IGBlueprint.Lib.N27_1WallGap
import IGBlueprint.Lib.N27_1_BankIncrement

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_1
open IGBlueprint IGBlueprint.Lib LQGMetric

theorem SwapIncrement {K : Set ℂ} {g : ℂ → ℂ} {f : Flattening} {e : Side}
    (hc : ContinuousOn g K) (hi : InjOn g K) {L : ℂ → ℂ → ℝ} (hl : PairLift K g L)
    (hf : PairLift univ f.F f.L)
    (hr : ∀ z ∈ K, z.im = 0 → (f.F (g z)).im = 0)
    (hs : ∀ z ∈ K, 0 < z.im → 0 < e.sign * (-f.F (g z)).im)
    {p q : unitInterval → ℂ} (cp : Continuous p) (cq : Continuous q)
    (hm : ∀ t, p t ∈ K ∧ q t ∈ K ∧ p t ≠ q t ∧ (p t).im = 0 ∧ 0 ≤ (q t).im)
    (h0 : p 0 = q 1) (h1 : q 0 = p 1) :
    let u := p 0 - q 0
    let v := f.F (g (p 0)) - f.F (g (q 0))
    bankAngle e (-v) - bankAngle e v = bankAngle .left (-u) - bankAngle .left u := by
  intro u v
  let U : unitInterval → ℂ := fun t => p t - q t
  let V : unitInterval → ℂ := fun t => f.F (g (p t)) - f.F (g (q t))
  let B : unitInterval → ℝ := fun t => L (q t) (p t) + f.L (g (q t)) (g (p t))
  have cU : Continuous U := cp.sub cq
  have gp : Continuous fun t => g (p t) := hc.comp_continuous cp fun t => (hm t).1
  have gq : Continuous fun t => g (q t) := hc.comp_continuous cq fun t => (hm t).2.1
  have cV : Continuous V := (f.F.continuous.comp gp).sub (f.F.continuous.comp gq)
  have cB : Continuous B := by
    refine Continuous.add ?_ ?_
    · exact hl.1.comp_continuous (cq.prodMk cp)
        fun t => ⟨(hm t).2.1, (hm t).1, (hm t).2.2.1.symm⟩
    · exact hf.1.comp_continuous (gq.prodMk gp)
        fun t => ⟨mem_univ _, mem_univ _, hi.ne (hm t).2.1 (hm t).1 (hm t).2.2.1.symm⟩
  have nU : ∀ t, U t ≠ 0 := fun t => sub_ne_zero.2 (hm t).2.2.1
  have nV : ∀ t, V t ≠ 0 := fun t =>
    sub_ne_zero.2 (f.F.injective.ne (hi.ne (hm t).1 (hm t).2.1 (hm t).2.2.1))
  have hU : ∀ t, (U t).im ≤ 0 := fun t => by
    simp only [U, Complex.sub_im, (hm t).2.2.2.1]
    linarith [(hm t).2.2.2.2]
  have hV : ∀ t, 0 ≤ e.sign * (V t).im := fun t => by
    have hp0 := hr _ (hm t).1 (hm t).2.2.2.1
    simp only [V, Complex.sub_im, hp0, zero_sub]
    rcases (hm t).2.2.2.2.lt_or_eq with h | h
    · have := hs _ (hm t).2.1 h
      rw [Complex.neg_im] at this
      exact this.le
    · rw [hr _ (hm t).2.1 h.symm]
      simp
  have hB : ∀ t, ArgOf (B t) (V t / U t) := fun t =>
    N27_2.pair_comp hl hi hf (hm t).1 (hm t).2.1 (hm t).2.2.1
  have h := BankIncrement cU cV cB nU nV hU hV hB
  have B10 : B 1 = B 0 := by
    have e1 : p 1 = q 0 := h1.symm
    have e2 : q 1 = p 0 := h0.symm
    simp only [B, e1, e2]
    rw [(hl.2 _ (hm 0).1 _ (hm 0).2.1 (hm 0).2.2.1).2,
      (hf.2 _ (mem_univ _) _ (mem_univ _) (hi.ne (hm 0).1 (hm 0).2.1 (hm 0).2.2.1)).2]
  have U1 : U 1 = -u := by
    show p 1 - q 1 = -(p 0 - q 0)
    rw [← h0, ← h1]
    ring
  have V1 : V 1 = -v := by
    show f.F (g (p 1)) - f.F (g (q 1)) = -(f.F (g (p 0)) - f.F (g (q 0)))
    rw [← h0, ← h1]
    ring
  rw [B10, sub_self, U1, V1] at h
  change 0 = (bankAngle e (-v) - bankAngle .left (-u)) - (bankAngle e v - bankAngle .left u) at h
  linarith

end IGBlueprint.Lib.N27_1
