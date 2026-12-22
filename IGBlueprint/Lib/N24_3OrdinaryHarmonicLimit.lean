import IGBlueprint.Lib.N24_3MovingBankDifference

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric
namespace IGBlueprint.Lib.N24_3
open IGBlueprint IGBlueprint.Lib

/-- For the ordinary seed, the two moving mark contributions
combine to minus chi times the actual absolute circle correction.
This remains true at coincident driver and force marks. -/
theorem moving_ordinary_harmonic_difference {k : ℝ} (hk : 0< k)
    {F : ℕ→ℂ→ℂ} {F₀ : ℂ→ℂ} {U : Set ℂ}
    (hU : IsOpen U) (hFd : ∀ n,DifferentiableOn ℂ (F n) U)
    (hF₀d : DifferentiableOn ℂ F₀ U) (hFi : InjOn F₀ U)
    (hlim : TendstoLocallyUniformlyOn F F₀ atTop U)
    (hder : TendstoLocallyUniformlyOn (fun n=>deriv (F n)) (deriv F₀) atTop U)
    (hcircle : ∀ z,‖z‖=1→ z∈U)
    (hunit : ∀ n z,‖z‖=1→‖F n z‖=1) (hunit₀ : ∀ z,‖z‖=1→‖F₀ z‖=1)
    (hFD : ∀ n,MapsTo (F n) D D) (hF₀D : MapsTo F₀ D D)
    {ell : ℝ→ℝ} (hell : StrictMono ell)
    (hturn : ∀ x,ell (x+fullTurn)=ell x+fullTurn)
    (hphase : ∀ x,F₀ (cis x)=cis (ell x))
    {a b a' b' : ℕ→ℝ} {a₀ b₀ x : ℝ}
    (ha : Tendsto a atTop (𝓝 a₀)) (hb : Tendsto b atTop (𝓝 b₀))
    (ha' : Tendsto a' atTop (𝓝 (ell a₀))) (hb' : Tendsto b' atTop (𝓝 (ell b₀)))
    (hmarkA : ∀ n,F n (cis (a n))=cis (a' n))
    (hmarkB : ∀ n,F n (cis (b n))=cis (b' n))
    {z : ℕ→ℂ} (hz : Tendsto z atTop (𝓝 (cis x))) (hzD : ∀ n,z n∈D) :
    let p := Seed.flow k 0 0
    Tendsto (fun n=>(CircleWord.reciprocal (a' n) (b' n) p.ρ).harmonic p.q p.C (F n (z n))-
      (CircleWord.reciprocal (a n) (b n) p.ρ).harmonic p.q p.C (z n))
      atTop (𝓝 (-chi k*(ell x-x))) := by
  intro p
  have hA := moving_poisson_mark_limit hU hFd hF₀d hFi hlim hder hcircle hunit hunit₀ hFD hF₀D
    hell hturn hphase ha hz hzD
  have hB := moving_poisson_mark_limit hU hFd hF₀d hFi hlim hder hcircle hunit hunit₀ hFD hF₀D
    hell hturn hphase hb hz hzD
  have hdiv (w : ℂ) (v : ℝ) : w/cis v=w*cis (-v) := by rw [div_eq_mul_inv,SW.cis_neg]
  simp_rw [hmarkA,hdiv] at hA
  simp_rw [hmarkB,hdiv] at hB
  have hC : Tendsto (fun n=> -((a' n-a n)+p.ρ*(b' n-b n)/2)/Real.sqrt p.q)
      atTop (𝓝 (-((ell a₀-a₀)+p.ρ*(ell b₀-b₀)/2)/Real.sqrt p.q)) :=
    (((ha'.sub ha).add (((hb'.sub hb).const_mul p.ρ).div_const 2)).neg.div_const _)
  have hD := (hC.sub (hA.const_mul (2/Real.sqrt p.q))).sub
    (hB.const_mul (p.ρ/Real.sqrt p.q))
  have hE : (fun n=>(CircleWord.reciprocal (a' n) (b' n) p.ρ).harmonic p.q p.C (F n (z n))-
      (CircleWord.reciprocal (a n) (b n) p.ρ).harmonic p.q p.C (z n))=
      fun n=> -((a' n-a n)+p.ρ*(b' n-b n)/2)/Real.sqrt p.q-
        (2/Real.sqrt p.q)*((1-F n (z n)*cis (-a' n)).arg-(1-z n*cis (-a n)).arg)-
        (p.ρ/Real.sqrt p.q)*((1-F n (z n)*cis (-b' n)).arg-(1-z n*cis (-b n)).arg) := by
    funext n
    rw [reciprocal_harmonic_formula,reciprocal_harmonic_formula]
    ring
  rw [hE]
  have hc : (2+p.ρ)/(2*Real.sqrt p.q)=chi k := (ordinary_flow_coefficients hk).2.2
  convert hD using 1
  rw [←hc]
  ring

end IGBlueprint.Lib.N24_3
