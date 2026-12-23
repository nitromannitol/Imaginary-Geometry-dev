import IGBlueprint.S72ThresholdData
import IGBlueprint.Lib.N72_10DriftLaw
import IGBlueprint.Lib.N72_10Scalar
import IGBlueprint.Lib.N72_11Fin
import IGBlueprint.Lib.N72_9FinClosed

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint
/-- First half: the source ray of real angle `-π/2` has points arbitrarily near the target which are
off the physical image of the whole band of the two banks. Second half: the two banks start on one
physical path up to the first visit of the circle, at a point `e` which is not the opening; from there
they run along the two complementary arcs to the opening. -/
theorem n72_9 :
    (∀ᵐ x ∂upperConeExample.markedLaw,
      let p := upperConeExample
      let L := p.sourceLine (-(π/2)) x
      ∀ ε > 0, ∃ t ∈ L.I, ‖Complex.exp (L.pos t)‖ < ε ∧
        pt (Complex.exp (L.pos t)) ∉ coneProjection '' (p.banks x).closed) ∧
    ∀ᵐ x ∂boundaryConeExample.markedLaw,
      let Z := boundaryConeExample.banks x
      let F := coneProjection
      ∃ t ∈ Ioo (0 : ℝ) 1, ∃ v ∈ Ioo (0 : ℝ) 1, ∃ e ∈ Ioo (0 : ℝ) fullTurn,
        ((Z .left).part 0 t).map F = ((Z .right).part 0 v).map F ∧
        F ((Z .left).run t) = cpt e ∧ (∀ s ∈ Ico (0 : ℝ) t, F ((Z .left).run s) ∈ disc) ∧
        F '' ((Z .left).part t 1).trace = cpt '' Icc 0 e ∧
        F '' ((Z .right).part v 1).trace = cpt '' Icc e fullTurn := by
  exact Lib.N72_9Fin.n72_9_top

theorem n72_10 (K α β : ℝ) (hK : 4 < K) (ha : α < chi (dual K)) :
    let p := halfPlaneCone K α β
    let a := p.circular
    p.c = K-6-2*π*α/lam K ∧
    (p.law.map Prod.fst = radial K (-β/Real.sqrt K) a) ∧
    (∀ x ∈ Ioo (0 : ℝ) π,
      -(a.harmonic K p.C (cis x) + insertion (a.strength K) (-β) (cis x)) =
        -lam K - 3*period (dual K)/4 + chi (dual K)*x) ∧
    radial 8 (-1/Real.sqrt 8) (halfPlaneCone 8 0 1).circular ≠
      radial 8 1 (halfPlaneCone 8 0 1).circular := by
  intro p a
  have hK0 : 0<K := by linarith
  have hpc : p.c=(period (dual K)-2*π*α)/lam K-2 := rfl
  have hac : -2<p.c := by
    rw [hpc,sub_eq_add_neg]
    have hl : 0<lam K := div_pos Real.pi_pos (Real.sqrt_pos.2 hK0)
    have hp : 0<period (dual K)-2*π*α := by
      unfold period
      nlinarith [mul_pos (show 0<2*π by positivity) (sub_pos.2 ha)]
    linarith [div_pos hp hl]
  have hzero (s : Side) : Word.bare.total s=0 := by
    cases s <;> rfl
  have haw : a=CircleWord.one 0 π p.c := by
    change p.circular=_
    unfold ConeProfile.circular
    have hw : p.word=Word.bare := rfl
    have hc : p.closing=π := rfl
    rw [hw,hc,hzero,hzero,sub_zero,sub_zero]
    rfl
  have hlegal : a.legal := haw.symm ▸ Lib.N72_10.one_word_pi_legal hac
  have hker : DiskKernels K (-β) p.C (diskK K (-β) p.C) := Classical.epsilon_spec (n21_1 K (-β) p.C hK0).2
  refine ⟨hpc.trans (Lib.N72_10.half_plane_cone_weight hK0), (hker.2 a hlegal.1).1.1, ?_, ?_⟩
  · intro x hx
    rw [haw]
    exact Lib.N72_10.half_plane_cone_bank hK0 hx
  · let p₈ := halfPlaneCone 8 0 1
    have hc : p₈.c=2 := by
      change (period (dual 8)-2*π*0)/lam 8-2=2
      rw [Lib.N72_10.half_plane_cone_weight (by norm_num : 0<(8:ℝ))]
      norm_num
    have hw : p₈.circular=CircleWord.one 0 π p₈.c := by
      unfold ConeProfile.circular
      have hpw : p₈.word=Word.bare := rfl
      have hpc : p₈.closing=π := rfl
      rw [hpw,hpc,hzero,hzero,sub_zero,sub_zero]
      rfl
    change radial 8 (-1/Real.sqrt 8) p₈.circular≠radial 8 1 p₈.circular
    apply Lib.N72_10.radial_ne_of_drift (by norm_num)
    · rw [hw,hc]
      exact Lib.N72_10.one_word_pi_legal (by norm_num)
    · exact ne_of_lt ((div_neg_of_neg_of_pos (by norm_num) (Real.sqrt_pos.2 (by norm_num : 0<(8:ℝ)))).trans (by norm_num))

theorem n72_11 (p : ConeProfile) (hp : p.good) (hc : -2 < p.c) :
    ∀ᵐ x ∂p.markedLaw, ∀ (t : ℝ≥0) (B : ConeComparison p x t) (s : Side) (a b : ℝ),
      B.valid → B.Framed → B.OuterPass s a b →
      let S := B.chart '' (realPt '' Ioo a b)
      let A := x.1.path.trace
      let swallowed := ∀ y ∈ S, y ∉ closure (pt '' x.1.dom t)
      (swallowed → p.c ≤ crit p.K → S ⊆ A) ∧
      (swallowed → crit p.K < p.c → ∀ u v, a ≤ u → u < v → v ≤ b →
        ¬ B.chart '' (realPt '' Ioo u v) ⊆ A) ∧
      (avoid p.K ≤ p.c → Disjoint S (x.1.arc t).trace ∧ (swallowed → Disjoint S A)) := by
  exact Lib.N72_11Fin.n72_11 p hp hc

end IGBlueprint
