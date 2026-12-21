import IGBlueprint.Lib.N21_2Unique
import IGBlueprint.Lib.N21_3Third
import IGBlueprint.Lib.N21_3Drive

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped Real NNReal ENNReal Classical

namespace IGBlueprint.Lib.N21_2
open IGBlueprint

/-- The one-mark disk insertion is precisely the exterior parameter `a`. -/
theorem reciprocal_strength (p : Seed) (w v : ℝ) : (CircleWord.reciprocal w v p.ρ).strength p.q=p.a := by
  have ht : (CircleWord.reciprocal w v p.ρ).total=p.ρ := by
    unfold CircleWord.total
    exact Fin.sum_univ_one _
  unfold CircleWord.strength Seed.a Seed.A Seed.r Seed.σ lam InteractingSLE.sleLambda fullTurn
  rw [ht]
  have hn : (Real.pi:ℝ)≠0 := Real.pi_ne_zero
  field_simp [hn]
  ring

/-- On the reciprocal word both angles can be moved by an arbitrary
whole turn. The actual harmonic regular field changes by a single period. -/
theorem reciprocal_harmonic_turn (p : Seed) (hp : p.good) (w v : ℝ) (k : ℤ) (z : ℂ) :
    (CircleWord.reciprocal (w+2*π*k) (v+2*π*k) p.ρ).harmonic p.q p.C z=
      (CircleWord.reciprocal w v p.ρ).harmonic p.q p.C z-(k:ℝ)*p.r := by
  have hcis (x : ℝ) : cis (-(x+2*π*k))=cis (-x) := by
    rw [show -(x+2*π*k)=-x+2*π*(-k:ℤ) by push_cast;ring,cis_add,cis_int,mul_one]
  have hformula (u v : ℝ) : (CircleWord.reciprocal u v p.ρ).harmonic p.q p.C z=
      p.C-(u+p.ρ*v/2)/Real.sqrt p.q-2/Real.sqrt p.q*(1-z*cis (-u)).arg-p.ρ/Real.sqrt p.q*(1-z*cis (-v)).arg := by
    let a := CircleWord.reciprocal u v p.ρ
    have h₁ : (∑ i,a.ρ i*a.v i)=p.ρ*v := Fin.sum_univ_one (fun i : Fin 1 => a.ρ i*a.v i)
    have h₂ : (∑ i,a.ρ i/Real.sqrt p.q*(1-z*cis (-a.v i)).arg)=p.ρ/Real.sqrt p.q*(1-z*cis (-v)).arg :=
      Fin.sum_univ_one (fun i : Fin 1 => a.ρ i/Real.sqrt p.q*(1-z*cis (-a.v i)).arg)
    change a.harmonic _ _ _ = _
    unfold CircleWord.harmonic
    rw [h₁,h₂,show a.w=u from rfl]
  rw [hformula,hformula]
  rw [hcis,hcis]
  unfold Seed.r lam InteractingSLE.sleLambda
  ring

/-- Comparing the continuous lifted angles with the bounded starting
angles changes the prescribed field by a single common period. -/
theorem lifted_harmonic_initial (p : Seed) (hp : p.good) (e : PlaneRay) (s : ℝ) :
    ∃ k : ℤ,∀ z : ℂ,(e.lifted p.ρ s).harmonic p.q p.C z=(e.initial p.ρ s).harmonic p.q p.C z+(k:ℝ)*p.r := by
  have hc := IGBlueprint.Lib.N21_3.cis_fracTurn' (e.U s)
  obtain ⟨n,hn⟩ := Complex.exp_eq_exp_iff_exists_int.mp hc
  have h := congrArg Complex.im hn
  norm_num [Complex.mul_re,Complex.mul_im] at h
  have he : fracTurn (e.U s)=e.U s+2*π*n := by linarith
  refine ⟨-n,fun z => ?_⟩
  unfold PlaneRay.lifted PlaneRay.initial PlaneRay.w PlaneRay.v PlaneRay.V
  have hw : -e.U s=-fracTurn (e.U s)+2*π*n := by rw [he];ring
  have hv : -(e.U s+e.X s)= -fracTurn (e.U s)-e.X s+2*π*n := by rw [he];ring
  rw [hw,hv,reciprocal_harmonic_turn p hp]
  change (CircleWord.reciprocal (-fracTurn (e.U s)) (-fracTurn (e.U s)-e.X s) p.ρ).harmonic p.q p.C z-(n:ℝ)*p.r=
    (CircleWord.reciprocal (-fracTurn (e.U s)) (-fracTurn (e.U s)-e.X s) p.ρ).harmonic p.q p.C z+((-n:ℤ):ℝ)*p.r
  push_cast
  ring

end IGBlueprint.Lib.N21_2
