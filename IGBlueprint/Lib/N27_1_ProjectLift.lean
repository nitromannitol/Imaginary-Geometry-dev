import IGBlueprint.Lib.N29_1TurnConstant
import IGBlueprint.Lib.N29_1ArgExp
import IGBlueprint.Lib.N27_2Turn
import IGBlueprint.Lib.N29_1V
import IGBlueprint.Lib.N27_1WallGap

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_1
open IGBlueprint IGBlueprint.Lib LQGMetric

theorem ProjectLift {a : Passage} {J : Set ℝ} (hj : J ⊆ a.I)
    (ha : liftedSecants a.I a.pos a.arg) (hc : ContinuousOn a.pos J) (hi : InjOn a.pos J)
    (hq : ∀ s ∈ J, ∀ t ∈ J, s < t →
      0 < ((Complex.exp (a.pos t - a.pos s) - 1) / (a.pos t - a.pos s)).re) (z : ℂ) :
    liftedSecants J (a.project z).pos (a.project z).arg := by
  have hsub : secantDomain J ⊆ secantDomain a.I := fun p hp => ⟨hj hp.1, hj hp.2.1, hp.2.2⟩
  let d := fun p : ℝ × ℝ => a.pos p.2 - a.pos p.1
  let q := fun p => (Complex.exp (d p) - 1) / d p
  have hdc : ContinuousOn d (secantDomain J) :=
    (hc.comp continuous_snd.continuousOn fun p hp => hp.2.1).sub
      (hc.comp continuous_fst.continuousOn fun p hp => hp.1)
  have hdne (p : ℝ × ℝ) (hp : p ∈ secantDomain J) : d p ≠ 0 :=
    sub_ne_zero.2 (hi.ne hp.2.1 hp.1 hp.2.2.ne')
  have hqc : ContinuousOn q (secantDomain J) :=
    ((Complex.continuous_exp.comp_continuousOn hdc).sub continuousOn_const).div hdc hdne
  have hqpos (p : ℝ × ℝ) (hp : p ∈ secantDomain J) : 0 < (q p).re :=
    hq p.1 hp.1 p.2 hp.2.1 hp.2.2
  have hqarg : ContinuousOn (fun p => (q p).arg) (secantDomain J) :=
    Complex.continuousOn_arg.comp hqc fun p hp => Complex.mem_slitPlane_iff.2 (Or.inl (hqpos p hp))
  have hrewrite (p : ℝ × ℝ) (hp : p ∈ secantDomain J) :
      (a.project z).arg p.1 p.2 = a.arg p.1 p.2 + ((a.pos p.1).im + (q p).arg) := by
    simp [Passage.project, expTurn, q, d, hi.ne hp.1 hp.2.1 hp.2.2.ne]
  refine ⟨((ha.1.mono hsub).add ((Complex.continuous_im.comp_continuousOn
      (hc.comp continuous_fst.continuousOn fun p hp => hp.1)).add hqarg)).congr hrewrite,
    fun p hp => ?_⟩
  rw [hrewrite p hp]
  have heq : (a.project z).pos p.2 - (a.project z).pos p.1 =
      d p * (Complex.exp (a.pos p.1) * q p) := by
    change Complex.exp (a.pos p.2) + z - (Complex.exp (a.pos p.1) + z) = _
    have hne := hdne p hp
    dsimp only [d, q] at hne ⊢
    rw [Complex.exp_sub]
    field_simp [hne, Complex.exp_ne_zero]
    ring
  rw [heq]
  have hqne : q p ≠ 0 := fun he => by simpa [he] using hqpos p hp
  exact N27_2.arg_mul (ha.2 p (hsub hp))
    (N27_2.arg_mul (N29_1.argOf_exp_im _) ⟨hqne, (Complex.norm_mul_exp_arg_mul_I _).symm⟩)

end IGBlueprint.Lib.N27_1
