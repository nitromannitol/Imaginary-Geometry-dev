import IGBlueprint.Lib.N28_2ClosureClockOrientation
import IGBlueprint.Lib.N28_2HelperCalibration

set_option autoImplicit false
noncomputable section

open Set Filter Topology Complex

namespace IGBlueprint.Lib.N28_2
open IGBlueprint

/-- The two visits of the old Jordan base, on a common argument
sheet, differ by exactly one charged-side deck. This gives the
literal difference of the two carried offsets (not modulo the
ordinary period). -/
theorem closure_common_sheet_offsets {p : Seed} {θ : ℝ} (e : Side)
    {z w : ℂ} (hLog : w-z=(-(e.sign*fullTurn):ℝ)*Complex.I)
    {m n : ℤ} (hMarked : deck m z=deck n w) :
    (n:ℝ)-(m:ℝ)=e.sign ∧
    (-θ*p.σ-(n:ℝ)*p.r)-(-θ*p.σ-(m:ℝ)*p.r)=e.opp.sign*p.r := by
  have h₁ := congrArg Complex.im hLog
  have h₂ := congrArg Complex.im hMarked
  simp [Complex.mul_im] at h₁
  simp [deck,Complex.add_im,Complex.mul_im] at h₂
  have hDeck : ((n:ℝ)-(m:ℝ))*fullTurn=e.sign*fullTurn := by
    linarith
  have hNe : fullTurn≠0 := by unfold fullTurn;positivity
  have hDiff := mul_right_cancel₀ hNe hDeck
  refine ⟨hDiff,?_⟩
  have he : e.opp.sign= -e.sign := by cases e <;> norm_num [Side.opp,Side.sign]
  rw [he,←hDiff]
  ring

/-- The genuine closure's two continuous logarithmic visits use
that exact signed offset difference in their common sheet. -/
theorem actual_closure_common_sheet_offsets {a : PlaneRay} {u s : ℝ}
    (hg : a.geometricTo s) (hc : a.closes u s)
    (hEarly : let e := if a.X s=0 then Side.left else Side.right
      ∀ ε>0,∃ v∈Ioo u (min s (u+ε)),∃ x∈Ioo 0 ε,
        pt (a.η v)=a.inv s (pt (cis (a.w s+e.sign*x))))
    {ell : ℝ→ℂ} (hell : ContinuousOn ell (Icc u s))
    (hExp : ∀ v∈Icc u s,Complex.exp (ell v)=a.η v)
    {p : Seed} {θ : ℝ} {m n : ℤ} (hMarked : deck m (ell u)=deck n (ell s)) :
    let e := if a.X s=0 then Side.left else Side.right
    (n:ℝ)-(m:ℝ)=e.sign ∧
    (-θ*p.σ-(n:ℝ)*p.r)-(-θ*p.σ-(m:ℝ)*p.r)=e.opp.sign*p.r := by
  let e := if a.X s=0 then Side.left else Side.right
  obtain ⟨x,hxc,hX,hM,hRead⟩ := increasing_old_circle_clock hg hc hEarly
  have hLog := closure_log_increment hg hc e hX hM hxc hRead hell hExp
  exact closure_common_sheet_offsets e hLog hMarked

end IGBlueprint.Lib.N28_2
