import IGBlueprint.Lib.N24_3PoissonDifference
import IGBlueprint.Lib.N24_3AbsoluteBankLift
import IGBlueprint.Lib.N21_3CenterChart
import IGBlueprint.Lib.SchrammWilson

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric
namespace IGBlueprint.Lib.N24_3
open IGBlueprint IGBlueprint.Lib

/-- The complete ordinary reciprocal Poisson-word difference is
regular across the reflected circle, even at coincident marks.
The normalized chart-log differences and smooth coordinate
correction can then be added without introducing boundary singularities. -/
theorem reciprocal_mean_difference_extension {F : ℂ→ℂ} {A : Set ℂ}
    (hA : IsOpen A) {z : ℂ} (hzA : z∈A) (hz : ‖z‖=1)
    (hFz : ‖F z‖=1) (hFd : DifferentiableOn ℂ F A) (hFI : InjOn F A)
    (hFD : MapsTo F (D∩A) D)
    {U X U' X' q C ρ : ℝ}
    (h0 : cis (-U)∈A) (h1 : cis (-(U+X))∈A)
    (hF0 : F (cis (-U))=cis (-U')) (hF1 : F (cis (-(U+X)))=cis (-(U'+X')))
    (hd0 : ∃ d : ℝ,0< d∧deriv F (cis (-U))=(d:ℂ)*(F (cis (-U))/cis (-U)))
    (hd1 : ∃ d : ℝ,0< d∧deriv F (cis (-(U+X)))=(d:ℂ)*(F (cis (-(U+X)))/cis (-(U+X)))) :
    ∃ r>0,ball z r⊆A ∧ ∃ m : ℂ→ℝ,
      InnerProductSpace.HarmonicOnNhd m (ball z r) ∧
      EqOn m (fun w=>(CircleWord.reciprocal (-U') (-(U'+X')) ρ).harmonic q C (F w)-
        (CircleWord.reciprocal (-U) (-(U+X)) ρ).harmonic q C w) (D∩ball z r) := by
  obtain ⟨r₀,hr₀,hB₀,M₀,hM₀,hEq₀⟩ := poisson_difference_at_circle hA hzA h0
    (norm_cis _) hz (by rw [hF0,norm_cis]) hFz hFd hFI hFD hd0
  obtain ⟨r₁,hr₁,hB₁,M₁,hM₁,hEq₁⟩ := poisson_difference_at_circle hA hzA h1
    (norm_cis _) hz (by rw [hF1,norm_cis]) hFz hFd hFI hFD hd1
  let r := min r₀ r₁
  have hBr₀ : ball z r⊆ball z r₀ := ball_subset_ball (min_le_left _ _)
  have hBr₁ : ball z r⊆ball z r₁ := ball_subset_ball (min_le_right _ _)
  let c := ((-U + ρ*(-(U+X))/2)-(-U' + ρ*(-(U'+X'))/2))/Real.sqrt q
  let M := fun w=>c-(2/Real.sqrt q)*M₀ w-(ρ/Real.sqrt q)*M₁ w
  refine ⟨r,lt_min hr₀ hr₁,hBr₀.trans hB₀,M,?_ ,?_⟩
  · intro w hw
    exact ((InnerProductSpace.harmonicAt_const c).sub (N21_3.harmonicAt_const_mul (hM₀ w (hBr₀ hw)) _)).sub
      (N21_3.harmonicAt_const_mul (hM₁ w (hBr₁ hw)) _)
  · intro w hw
    have e₀ := hEq₀ ⟨hw.1,hBr₀ hw.2⟩
    have e₁ := hEq₁ ⟨hw.1,hBr₁ hw.2⟩
    have hInv (a : ℝ) : (cis a)⁻¹=cis (-a) := by
      exact (SW.cis_neg a).symm
    have hdiv (a : ℝ) (v : ℂ) : v/cis a=v*cis (-a) := by
      rw [div_eq_mul_inv,hInv]
    beta_reduce at e₀ e₁
    rw [hF0,hdiv,hdiv] at e₀
    rw [hF1,hdiv,hdiv] at e₁
    have hs (w v ρ : ℝ) (f : (CircleWord.reciprocal w v ρ).Idx→ℝ) :
        ∑ i,f i=f ⟨0,Nat.zero_lt_one⟩ := Fin.sum_univ_one f
    dsimp [M,c]
    simp only [CircleWord.harmonic,hs]
    rw [e₀,e₁]
    simp [CircleWord.reciprocal,CircleWord.ρ,CircleWord.v]
    ring_nf

end IGBlueprint.Lib.N24_3
