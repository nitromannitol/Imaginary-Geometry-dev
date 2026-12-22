import IGBlueprint.Lib.N24_3CirclePoissonDifference

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric
namespace IGBlueprint.Lib.N24_3
open IGBlueprint IGBlueprint.Lib

/-- A single moving marked Poisson factor has its exact angle
increment difference at the limiting circle access, whether or
not that access is the moving marked point itself. -/
theorem moving_poisson_mark_limit {F : ℕ→ℂ→ℂ} {F₀ : ℂ→ℂ}
    {U : Set ℂ} (hU : IsOpen U) (hFd : ∀ n,DifferentiableOn ℂ (F n) U)
    (hF₀d : DifferentiableOn ℂ F₀ U) (hFi : InjOn F₀ U)
    (hlim : TendstoLocallyUniformlyOn F F₀ atTop U)
    (hder : TendstoLocallyUniformlyOn (fun n=>deriv (F n)) (deriv F₀) atTop U)
    (hcircle : ∀ z,‖z‖=1→ z∈U)
    (hunit : ∀ n z,‖z‖=1→‖F n z‖=1)
    (hunit₀ : ∀ z,‖z‖=1→‖F₀ z‖=1)
    (hFD : ∀ n,MapsTo (F n) D D) (hF₀D : MapsTo F₀ D D)
    {ell : ℝ→ℝ} (hell : StrictMono ell)
    (hturn : ∀ x,ell (x+fullTurn)=ell x+fullTurn)
    (hphase : ∀ x,F₀ (cis x)=cis (ell x))
    {a : ℕ→ℝ} {a₀ x : ℝ} (ha : Tendsto a atTop (𝓝 a₀))
    {z : ℕ→ℂ} (hz : Tendsto z atTop (𝓝 (cis x))) (hzD : ∀ n,z n∈D) :
    Tendsto (fun n=>(1-F n (z n)/F n (cis (a n))).arg-(1-z n/cis (a n)).arg)
      atTop (𝓝 (((ell x-x)-(ell a₀-a₀))/2)) := by
  have hcis : Continuous cis := Complex.continuous_exp.comp (Complex.continuous_ofReal.mul continuous_const)
  have ha' := hcis.continuousAt.tendsto.comp ha
  have haU := hcircle _ (norm_cis a₀)
  have hxU := hcircle _ (norm_cis x)
  have heq := circle_poisson_difference hell hturn a₀ x
  by_cases h : cis x=cis a₀
  · rw [if_pos h] at heq
    rw [←heq]
    let q := cis x
    have hq : ‖q‖=1 := norm_cis _
    have hFq := hunit₀ q hq
    have hd := hF₀d.differentiableAt (hU.mem_nhds hxU)
    have hdn := QuantumZipper.CA.deriv_ne_zero_of_injOn hU hF₀d hFi hxU
    obtain ⟨d,hd',hdEq⟩ := oriented_circle_stretch hq hFq hd hdn
      (Eventually.of_forall fun u=>hunit₀ _ (by rw [norm_mul,hq,norm_cis,mul_one])) (by
        filter_upwards [self_mem_nhdsWithin,
          nhdsWithin_le_nhds (Ioi_mem_nhds (show (0:ℝ)<1 by norm_num))] with r hr hp
        have hnorm : ‖(r:ℂ)*q‖=r := by rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hp,hq,mul_one]
        exact (mem_ball_zero_iff.1 (hF₀D (mem_ball_zero_iff.2 (by rw [hnorm];exact hr)))).le)
    exact moving_poisson_at_mark hU hFd hF₀d hlim hder hxU hq hFq
      (by rw [h];exact ha') hz (fun n=>norm_cis _) hzD (fun n=>hunit n _ (norm_cis _))
      (fun n=>hFD n (hzD n)) hd' hdEq
  · rw [if_neg h] at heq
    rw [←heq,←hphase x,←hphase a₀]
    exact moving_poisson_distinct hU haU hxU (norm_cis _) (norm_cis _) h
      (hunit₀ _ (norm_cis _)) (hunit₀ _ (norm_cis _))
      (fun he=>h (hFi hxU haU he)) ha' hz hlim hF₀d.continuousOn

/-- The reciprocal harmonic function is exactly a constant term
and the two actual principal Poisson arguments. -/
theorem reciprocal_harmonic_formula (p : Seed) (u v : ℝ) (z : ℂ) :
    (CircleWord.reciprocal u v p.ρ).harmonic p.q p.C z=
      p.C-(u+p.ρ*v/2)/Real.sqrt p.q-2/Real.sqrt p.q*(1-z*cis (-u)).arg-
        p.ρ/Real.sqrt p.q*(1-z*cis (-v)).arg := by
  let a := CircleWord.reciprocal u v p.ρ
  have h₁ : (∑ i,a.ρ i*a.v i)=p.ρ*v := Fin.sum_univ_one (fun i : Fin 1=>a.ρ i*a.v i)
  have h₂ : (∑ i,a.ρ i/Real.sqrt p.q*(1-z*cis (-a.v i)).arg)=p.ρ/Real.sqrt p.q*(1-z*cis (-v)).arg :=
    Fin.sum_univ_one (fun i : Fin 1=>a.ρ i/Real.sqrt p.q*(1-z*cis (-a.v i)).arg)
  change a.harmonic _ _ _ = _
  unfold CircleWord.harmonic
  rw [h₁,h₂,show a.w=u from rfl]

/-- The ordinary seed's precise coefficient of the normalized
exterior logarithms. -/
theorem ordinary_flow_coefficients {k : ℝ} (hk : 0< k) :
    (Seed.flow k 0 0).A=0 ∧ (Seed.flow k 0 0).a=2*chi k ∧
      (2+(Seed.flow k 0 0).ρ)/(2*Real.sqrt k)=chi k := by
  let p := Seed.flow k 0 0
  have hT : fullTurn*chi k=p.r := PlaneTurn.flow_turn hk
  have hR : p.r/fullTurn=chi k := by rw [←hT,mul_comm,mul_div_cancel_right₀ _ (by unfold fullTurn;positivity : fullTurn≠0)]
  have hA : p.A=0 := by unfold Seed.A;rw [hR];exact sub_self _
  refine ⟨hA,by unfold Seed.a;rw [hA];simp [p,Seed.σ,Seed.flow],?_⟩
  have hs := Real.sqrt_ne_zero'.2 hk
  dsimp only [p,Seed.flow,chi,QuantumZipper.chiC]
  simp
  field_simp [hs]
  nlinarith [Real.sq_sqrt hk.le]

end IGBlueprint.Lib.N24_3
