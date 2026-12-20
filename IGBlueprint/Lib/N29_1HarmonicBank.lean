import IGBlueprint.Lib.N29_1OldBank

set_option autoImplicit false
noncomputable section
open Set Filter Topology
open scoped Real

namespace IGBlueprint.Lib.N29_1
open IGBlueprint

/-- Boundary values of the circular mean are continuous from the full complex plane
where the bank point is distinct from the marked driving and force points. -/
theorem harmonic_continuousAt_cis (a : CircleWord) (q C θ : ℝ)
    (hw : cis θ ≠ cis a.w) (hv : ∀ i, cis θ ≠ cis (a.v i)) :
    ContinuousAt (a.harmonic q C) (cis θ) := by
  have hc (w : ℝ) (hne : cis θ ≠ cis w) :
      ContinuousAt (fun z : ℂ => (1-z*cis (-w)).arg) (cis θ) := by
    have hn : cis θ*cis (-w) ≠ 1 := by
      intro he
      have he' := congrArg (fun z : ℂ => z*cis w) he
      rw [mul_assoc,← N21_2.cis_add,neg_add_cancel,show cis 0 = 1 by simp [cis],mul_one,one_mul] at he'
      exact hne he'
    have hnorm : ‖cis θ*cis (-w)‖ = 1 := by rw [norm_mul,show ‖cis θ‖ = 1 from Complex.norm_exp_ofReal_mul_I _,show ‖cis (-w)‖ = 1 from Complex.norm_exp_ofReal_mul_I _,mul_one]
    have hre : (cis θ*cis (-w)).re < 1 := by
      have hl := Complex.re_le_norm (cis θ*cis (-w))
      rw [hnorm] at hl
      refine lt_of_le_of_ne hl ?_
      intro he
      have hs := Complex.sq_norm (cis θ*cis (-w))
      rw [Complex.normSq_apply,hnorm,he] at hs
      have hi : (cis θ*cis (-w)).im = 0 := by nlinarith
      exact hn (Complex.ext (by simpa using he) (by simpa using hi))
    apply ContinuousAt.comp (Complex.continuousAt_arg (Complex.mem_slitPlane_iff.2 (Or.inl ?_)))
      (continuousAt_const.sub (continuous_id.continuousAt.mul continuousAt_const))
    simpa using sub_pos.2 hre
  unfold CircleWord.harmonic
  exact (continuousAt_const.sub (continuousAt_const.mul (hc _ hw))).sub
    (tendsto_finsetSum _ fun i _ => (continuousAt_const.mul (hc _ (hv i))).tendsto)

/-- On the real bank, a lifted angular argument inside one of the two unmarked
reciprocal intervals gives an affine harmonic reading. -/
theorem lifted_boundary_affine {p : Seed} (hp : p.good) (U X : ℝ) (hX : X ∈ Icc 0 fullTurn)
    {θ ψ : ℝ} (hθ : θ+U ∈ Ioo 0 fullTurn) (hψ : ψ+U ∈ Ioo 0 fullTurn)
    (hθn : θ+U ≠ fullTurn-X) (hψn : ψ+U ≠ fullTurn-X)
    (hside : θ+U < fullTurn-X ↔ ψ+U < fullTurn-X) :
    (CircleWord.reciprocal (-U) (-(U+X)) p.ρ).harmonic p.q p.C (cis θ) -
      (CircleWord.reciprocal (-U) (-(U+X)) p.ρ).harmonic p.q p.C (cis ψ) =
      -(p.r/fullTurn)*(θ-ψ) := by
  have h1 := reciprocal_boundary_mean hp U X hX hθ hθn
  have h2 := reciprocal_boundary_mean hp U X hX hψ hψn
  simp only [add_sub_cancel_right] at h1 h2
  rw [h1,h2]
  by_cases h : θ+U < fullTurn-X
  · simp only [if_pos h,if_pos (hside.mp h)]
    ring
  · simp only [if_neg h,if_neg (fun hh => h (hside.mpr hh))]
    ring

end IGBlueprint.Lib.N29_1
