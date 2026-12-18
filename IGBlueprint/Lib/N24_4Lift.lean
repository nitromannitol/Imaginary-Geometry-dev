import IGBlueprint.Lib.N24_4View

/-! The change of angular normalization contributes one integer
multiple of the height period, the same at every capacity time. -/
set_option autoImplicit false
noncomputable section
open scoped Real
namespace IGBlueprint.Lib.N24_4

theorem integer_angle (u : ℝ) : ∃ n : ℤ, fracTurn u = u + 2*π*n := by
  obtain ⟨n,h⟩ := Complex.exp_eq_exp_iff_exists_int.mp (N24_5Scale.cis_fracTurn u)
  refine ⟨n,?_⟩
  have he := congrArg Complex.im h
  norm_num [Complex.mul_re,Complex.mul_im] at he
  linarith

theorem turn_harmonic (p : Seed) (u v : ℝ) (z : ℂ) :
    (CircleWord.reciprocal (-u) (-v) p.ρ).harmonic p.q p.C z =
      p.C - (-u+p.ρ*(-v)/2)/Real.sqrt p.q -
        2/Real.sqrt p.q * (1-z*cis u).arg - p.ρ/Real.sqrt p.q * (1-z*cis v).arg := by
  let a := CircleWord.reciprocal (-u) (-v) p.ρ
  have h₁ : (∑ i, a.ρ i * a.v i) = p.ρ * (-v) :=
    Fin.sum_univ_one (fun i : Fin 1 => a.ρ i * a.v i)
  have h₂ : (∑ i, a.ρ i / Real.sqrt p.q * (1-z*cis (-a.v i)).arg) =
      p.ρ/Real.sqrt p.q * (1-z*cis (- -v)).arg :=
    Fin.sum_univ_one (fun i : Fin 1 => a.ρ i / Real.sqrt p.q * (1-z*cis (-a.v i)).arg)
  change a.harmonic _ _ _ = _
  unfold CircleWord.harmonic
  rw [h₁,h₂,show a.w = -u from rfl,neg_neg,neg_neg]

theorem lifted_period (p : Seed) (e : PlaneRay) (d : ℝ) :
    ∃ n : ℤ, ∀ s z, ((e.viewedAt d).lifted p.ρ s).harmonic p.q p.C z =
      (e.lifted p.ρ (s+d)).harmonic p.q p.C z + n*p.r := by
  obtain ⟨n,hn⟩ := integer_angle (e.U d)
  refine ⟨n,fun s z => ?_⟩
  have hu : (e.viewedAt d).U s = e.U (s+d) + 2*π*n := by
    dsimp [PlaneRay.viewedAt]
    rw [hn]
    ring
  have hv : (e.viewedAt d).V s = e.V (s+d) + 2*π*n := by
    unfold PlaneRay.V
    rw [hu]
    dsimp [PlaneRay.viewedAt]
    ring
  unfold PlaneRay.lifted
  rw [turn_harmonic,turn_harmonic,hu,hv,N21_2.cis_add,N21_2.cis_add,N21_2.cis_int,mul_one,mul_one]
  unfold Seed.r lam InteractingSLE.sleLambda
  ring

end IGBlueprint.Lib.N24_4
