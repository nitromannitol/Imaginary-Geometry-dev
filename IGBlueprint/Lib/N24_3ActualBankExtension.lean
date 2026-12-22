import IGBlueprint.Lib.N24_3ActualPocketBanks
import IGBlueprint.Lib.N24_3LocalPoissonExtension

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric
namespace IGBlueprint.Lib.N24_3
open IGBlueprint IGBlueprint.Lib N21_3 N20_0

/-- At every actual unit-circle access the corrected mean difference
extends harmonically to a neighborhood and vanishes at the access.
The extension combines the two local Poisson differences with the
single regular absolute phase, including coinciding marks. -/
theorem actual_bank_local_extension {e y : PlaneRay} {T : ℝ} {σ : ℝ≃oℝ}
    (he : e.geometricTo T) (hy : y.geometricTo (σ T))
    (hec : e∈planeCont) (hyc : y∈planeCont)
    {c : InteriorChart} (hc : c.good) (W : ℂ≃ₜℂ)
    {O : Set ℂ} (hO : IsOpen O) (hOc : IsCompact (closure O))
    (hOconn : IsPreconnected (pt '' O)ᶜ) (hOU : O⊆points c.U) (hWF : EqOn W c.f O)
    (hKO : ∀ s≤T,e.trace s⊆O) (htrace : ∀ s≤T,W '' e.trace s=y.trace (σ s))
    {A C : ℝ→ℂ→ℂ} (hAC : PhysicalChartHistory e y T σ W c O A C)
    (hMarks : ∀ s≤T,(y.U (σ s),y.X (σ s))=
      imageMark (fun x=>x+closedArgument
        (relativeArgument e y s (σ s) W (totalChartArgument c) (A s)) (cis x)) (e.U s) (e.X s))
    {k : ℝ} (hk : 0< k) {s : ℝ} (hs : s≤T) {q : ℂ} (hq : ‖q‖=1) :
    let p := Seed.flow k 0 0
    ∃ R>0,∃ G : ℂ→ℝ,InnerProductSpace.HarmonicOnNhd G (ball q R) ∧ G q=0 ∧
      EqOn G (fun z=>meanDisc y p (σ s) (A s z)-meanDisc e p s z+
        chi k*totalChartArgument c (W (chart (e.inv s) z))) (D∩ball q R) := by
  intro p
  obtain ⟨r,hr,hr1,hFd,hFi,hFn,hclear⟩ := hAC.collar s hs
  let V := {z : ℂ|r<‖z‖ ∧ ‖z‖< r⁻¹}
  let F := reflectedTransition (A s)
  let b := relativeArgument e y s (σ s) W (totalChartArgument c) (A s)
  let ell (x : ℝ) := x+closedArgument b (cis x)
  have hV : IsOpen V := (isOpen_lt continuous_const continuous_norm).inter
    (isOpen_lt continuous_norm continuous_const)
  have hCircle (z : ℂ) (hz : ‖z‖=1) : z∈V := by
    change r<‖z‖ ∧ ‖z‖< r⁻¹
    rw [hz];exact ⟨hr1,(one_lt_inv₀ hr).2 hr1⟩
  have hV0 (z : ℂ) (hz : z∈V) : z≠0 := norm_pos_iff.1 (hr.trans hz.1)
  have hEq (z : ℂ) (hz : z∈D) : F z=A s z := by
    simp [F,reflectedTransition,closedTransition,hz,not_lt_of_ge (mem_ball_zero_iff.1 hz).le]
  have hUnit (z : ℂ) (hz : ‖z‖=1) : ‖F z‖=1 := by
    unfold F reflectedTransition
    rw [if_neg (by rw [hz];exact lt_irrefl _),closedTransition_eq_self (hAC.contA s hs) (N20_2.mem_closure_D hz)]
    exact hAC.unit s hs z hz
  have hFD : MapsTo F (D∩V) D := fun z hz=>by rw [hEq z hz.1];exact (hAC.bijA s hs).mapsTo hz.1
  have hDer0 (z : ℂ) (hz : z∈V) : deriv F z≠0 :=
    QuantumZipper.CA.deriv_ne_zero_of_injOn hV hFd hFi hz
  have hStretch (z : ℂ) (hz : ‖z‖=1) : ∃ d : ℝ,0<d∧deriv F z=(d:ℂ)*(F z/z) := by
    apply oriented_circle_stretch hz (hUnit z hz) (hFd.differentiableAt (hV.mem_nhds (hCircle z hz)))
      (hDer0 z (hCircle z hz))
    · exact Eventually.of_forall fun u=>hUnit _ (by rw [norm_mul,hz,norm_cis,mul_one])
    · have hc' : ContinuousAt (fun u : ℝ=>(u:ℂ)*z) 1 := (Complex.continuous_ofReal.mul continuous_const).continuousAt
      have hNear := hc'.eventually (hV.mem_nhds (by simpa using hCircle z hz))
      filter_upwards [nhdsWithin_le_nhds hNear,self_mem_nhdsWithin,
        nhdsWithin_le_nhds (Ioi_mem_nhds (show (0:ℝ)<1 by norm_num))] with u hu hu1 hu0
      have hNorm : ‖(u:ℂ)*z‖=u := by rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hu0,hz,mul_one]
      exact (mem_ball_zero_iff.1 (hFD ⟨mem_ball_zero_iff.2 (by rw [hNorm];exact hu1),hu⟩)).le
  have hrec := ((he.2.2.2 s hs).2.1).1
  have hrec' := ((hy.2.2.2 _ (σ.monotone hs)).2.1).1
  have hLift := physical_chart_lift_history hc hO hOU hWF hAC he
    (fun u hu=>((hy.2.2.2 u hu).2.1).1) s hs
  let a := -e.U s
  let d := -(e.U s+e.X s)
  let a' := -y.U (σ s)
  let d' := -(y.U (σ s)+y.X (σ s))
  have hMarkA : a'=ell a := by
    have hh := congrArg Prod.fst (hMarks s hs)
    change y.U (σ s)= -ell a at hh
    dsimp [a'];linarith
  have hMarkD : d'=ell d := by
    have hh := congrArg Prod.snd (hMarks s hs)
    change y.X (σ s)=ell a-ell (-e.U s-e.X s) at hh
    rw [show d= -e.U s-e.X s by dsimp [d];ring]
    dsimp [a',d'] at *
    linarith
  have hphase (u : ℝ) : F (cis u)=cis (ell u) := by
    unfold F reflectedTransition
    rw [if_neg (by rw [norm_cis];exact lt_irrefl _),
      closedTransition_eq_self (hAC.contA s hs) (N20_2.mem_closure_D (norm_cis u))]
    exact (hLift.2.1 u).symm
  obtain ⟨R₁,hR₁,hR₁V,G₁,hG₁,hG₁e⟩ := poisson_difference_local_extension hV (hCircle q hq)
    (hCircle _ (norm_cis a)) hq (norm_cis a) (hUnit q hq) (hUnit _ (norm_cis a))
    hFd hFi hFD (hStretch _ (norm_cis a))
  obtain ⟨R₂,hR₂,hR₂V,G₂,hG₂,hG₂e⟩ := poisson_difference_local_extension hV (hCircle q hq)
    (hCircle _ (norm_cis d)) hq (norm_cis d) (hUnit q hq) (hUnit _ (norm_cis d))
    hFd hFi hFD (hStretch _ (norm_cis d))
  have hOV : W '' O⊆points c.V := by
    rintro z ⟨w,hw,rfl⟩
    rw [hWF hw]
    exact (chart_bijections hc).1.2.mapsTo (hOU hw)
  have haCont := (hc.2.2.2.2.2.2.1.mono hOV).congr (fun z hz=>totalChartArgument_eq c (hOV hz))
  obtain ⟨hb,hArg⟩ := relative_argument_collar_spec hrec hrec' W hO (hc.2.2.2.1.mono hOU) hWF
    haCont (fun w hw=>chart_argument_inverse_deriv hc (hOU hw))
    (hAC.bijA s hs).mapsTo (hAC.chart s hs) hr hr1 hFd hFi hclear
  let E (z : ℂ) := (F z/z)^2/deriv F z
  have hEd : DifferentiableOn ℂ E V :=
    (((hFd.div differentiableOn_id hV0).pow 2).div (hFd.deriv hV) hDer0)
  have hEn (z : ℂ) (hz : z∈V) : E z≠0 :=
    div_ne_zero (pow_ne_zero _ (div_ne_zero (hFn z hz) (hV0 z hz))) (hDer0 z hz)
  obtain ⟨R₀,hR₀,hR₀V⟩ := Metric.mem_nhds_iff.1 (hV.mem_nhds (hCircle q hq))
  obtain ⟨R₃,hR₃,hR₃R₀,G₃,hG₃,hG₃e⟩ := absolute_arg_local_extension hq hR₀
    (hEd.mono hR₀V) (hEn q (hCircle q hq)) (hb.mono (inter_subset_inter_right _ hR₀V))
    (fun z hz=>hArg z ⟨hz.1,hR₀V hz.2⟩)
  let R := min R₁ (min R₂ R₃)
  have hR : 0<R := lt_min hR₁ (lt_min hR₂ hR₃)
  have hR1 : ball q R⊆ball q R₁ := ball_subset_ball (min_le_left R₁ (min R₂ R₃))
  have hR2 : ball q R⊆ball q R₂ := ball_subset_ball ((min_le_right R₁ (min R₂ R₃)).trans (min_le_left R₂ R₃))
  have hR3 : ball q R⊆ball q R₃ := ball_subset_ball ((min_le_right R₁ (min R₂ R₃)).trans (min_le_right R₂ R₃))
  let G (z : ℂ) := -((a'-a)+p.ρ*(d'-d)/2)/Real.sqrt p.q-
    (2/Real.sqrt p.q)*G₁ z-(p.ρ/Real.sqrt p.q)*G₂ z+chi k*G₃ z
  have hG : InnerProductSpace.HarmonicOnNhd G (ball q R) := by
    intro z hz
    exact (((InnerProductSpace.harmonicAt_const _).sub
      (harmonicAt_const_mul (hG₁ z (hR1 hz)) _)).sub
      (harmonicAt_const_mul (hG₂ z (hR2 hz)) _)).add (harmonicAt_const_mul (hG₃ z (hR3 hz)) _)
  have hcoeff := ordinary_flow_coefficients hk
  have hGe : EqOn G (fun z=>meanDisc y p (σ s) (A s z)-meanDisc e p s z+
      chi k*totalChartArgument c (W (chart (e.inv s) z))) (D∩ball q R) := by
    intro z hz
    dsimp [G]
    rw [hG₁e ⟨hz.1,hR1 hz.2⟩,hG₂e ⟨hz.1,hR2 hz.2⟩,hG₃e ⟨hz.1,hR3 hz.2⟩]
    beta_reduce
    rw [hphase a,hphase d,←hMarkA,←hMarkD,hEq z hz.1]
    simp only [meanDisc,PlaneRay.lifted,PlaneRay.V]
    rw [reciprocal_harmonic_formula,reciprocal_harmonic_formula]
    simp only [b,relativeArgument,hcoeff.2.1,Seed.σ,Seed.flow,mul_zero,zero_mul,add_zero,sub_zero]
    simp only [div_eq_mul_inv,←SW.cis_neg]
    dsimp [a',a,d',d,p]
    try simp only [Seed.flow,mul_zero,zero_mul,add_zero,sub_zero,Complex.sub_im]
    have hpa : ({ q := k, ρ := 2-k, b := 0 } : Seed).a=2*chi k := by
      have h : ({ q := k, ρ := 2-k, b := 0 } : Seed)=Seed.flow k 0 0 := by simp [Seed.flow]
      rw [h]
      exact hcoeff.2.1
    ring_nf
    rw [hpa]
    ring
  have hzero : G q=0 := by
    let z := N20_2.rseq q
    have hz := N20_2.tendsto_rseq q
    have hx : cis q.arg=q := N74_1Full.cis_arg hq
    have hlim := actual_ordinary_bank_limit he hy hec hyc hc W hO hOc hOconn hOU hWF hKO htrace hAC hMarks hk
      (fun _=>hs) hs (tendsto_const_nhds (x:=s)) (N20_2.rseq_mem hq)
      (by rw [hx];exact hz)
    have hnear := hz.eventually (ball_mem_nhds q hR)
    have hGlim := ((hG q (mem_ball_self hR)).1.continuousAt.tendsto.comp hz)
    have heq : (fun n=>G (z n))=ᶠ[atTop]
        fun n=>meanDisc y p (σ s) (A s (z n))-meanDisc e p s (z n)+
          chi k*totalChartArgument c (W (chart (e.inv s) (z n))) :=
      hnear.mono fun n hn=>hGe ⟨N20_2.rseq_mem hq n,hn⟩
    exact tendsto_nhds_unique hGlim (hlim.congr' heq.symm)
  exact ⟨R,hR,G,hG,hzero,hGe⟩

end IGBlueprint.Lib.N24_3
