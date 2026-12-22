import IGBlueprint.Lib.N24_3OrdinaryHarmonicLimit
import IGBlueprint.Lib.N24_3PhysicalLiftHistory
import IGBlueprint.Lib.N24_3PhysicalArgumentLimit

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric
namespace IGBlueprint.Lib.N24_3
open IGBlueprint IGBlueprint.Lib N21_3 N20_0

/-- At a sequence of genuine corresponding interior points whose
source reciprocal coordinates approach the circle, the corrected
physical regular means converge to each other. Both marked
Poisson factors and the absolute inverse log argument are used. -/
theorem actual_ordinary_bank_limit {e y : PlaneRay} {T : ℝ} {σ : ℝ≃oℝ}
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
    {k : ℝ} (hk : 0< k) {s : ℕ→ℝ} {s₀ : ℝ} (hs : ∀ n,s n≤T) (hs₀ : s₀≤T)
    (hslim : Tendsto s atTop (𝓝 s₀))
    {z : ℕ→ℂ} (hzD : ∀ n,z n∈D) {x : ℝ}
    (hz : Tendsto z atTop (𝓝 (cis x))) :
    let p := Seed.flow k 0 0
    Tendsto (fun n=>meanDisc y p (σ (s n)) (A (s n) (z n))-meanDisc e p (s n) (z n)+
      chi k*totalChartArgument c (W (chart (e.inv (s n)) (z n)))) atTop (𝓝 0) := by
  intro p
  have ht := σ.continuous.continuousAt.tendsto.comp hslim
  have hrec (u : ℝ) (hu : u≤T) := ((he.2.2.2 u hu).2.1).1
  have hrec' (u : ℝ) (hu : u≤σ T) := ((hy.2.2.2 u hu).2.1).1
  have hK := compact_trace_of_continuous_prefix he.1 he.2.2.1 hs₀
  have hL := compact_trace_of_continuous_prefix hy.1 hy.2.2.1 (σ.monotone hs₀)
  have hKH := trace_HConv_of_continuous_cut he.2.2.1 hs₀ hs hslim
  have hLH := trace_HConv_of_continuous_cut hy.2.2.1 (σ.monotone hs₀)
    (fun n=>σ.monotone (hs n)) ht
  obtain ⟨N,r,hr,hr1,hAd,hAi,hA₀d,hA₀i,hAn,hA₀n,hclear,hclear₀,hAlim,hDlim⟩ :=
    closed_transition_common_annulus W (fun n=>zero_mem_trace e (s n)) (zero_mem_trace e s₀)
      (fun n=>zero_mem_trace y (σ (s n))) (zero_mem_trace y (σ s₀)) hK hL
      (fun n=>hrec _ (hs n)) (fun n=>hrec' _ (σ.monotone (hs n)))
      (hrec _ hs₀) (hrec' _ (σ.monotone hs₀)) hKH hLH
      (fun n=>htrace _ (hs n)) (htrace _ hs₀) hO hOc hOconn
      (fun n=>hKO _ (hs n)) (hKO _ hs₀) (hc.2.2.2.1.mono hOU) hWF
      (fun n=>(hAC.bijA _ (hs n)).mapsTo) (hAC.bijA _ hs₀).mapsTo
      (fun n=>hAC.chart _ (hs n)) (hAC.chart _ hs₀)
  let V := {z : ℂ|r<‖z‖ ∧ ‖z‖< r⁻¹}
  have hV : IsOpen V := (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
  have hcircle (z : ℂ) (h : ‖z‖=1) : z∈V := by
    change r<‖z‖ ∧ ‖z‖< r⁻¹
    rw [h]
    exact ⟨hr1,(one_lt_inv₀ hr).2 hr1⟩
  let F (n : ℕ) := reflectedTransition (A (s (n+N)))
  let F₀ := reflectedTransition (A s₀)
  have hFD : ∀ n,MapsTo (F n) D D := by
    intro n v hv
    have hh := (hAC.bijA _ (hs (n+N))).mapsTo hv
    simpa [F,reflectedTransition,closedTransition,hv,not_lt_of_ge (mem_ball_zero_iff.1 hv).le] using hh
  have hF₀D : MapsTo F₀ D D := by
    intro v hv
    have hh := (hAC.bijA _ hs₀).mapsTo hv
    simpa [F₀,reflectedTransition,closedTransition,hv,not_lt_of_ge (mem_ball_zero_iff.1 hv).le] using hh
  have hFunit (n : ℕ) (v : ℂ) (hv : ‖v‖=1) : ‖F n v‖=1 := by
    rw [show F n v=A (s (n+N)) v by
      unfold F reflectedTransition
      rw [if_neg (by rw [hv];exact lt_irrefl _),closedTransition_eq_self (hAC.contA _ (hs _)) (N20_2.mem_closure_D hv)]]
    exact hAC.unit _ (hs _) v hv
  have hF₀unit (v : ℂ) (hv : ‖v‖=1) : ‖F₀ v‖=1 := by
    unfold F₀ reflectedTransition
    rw [if_neg (by rw [hv];exact lt_irrefl _),closedTransition_eq_self (hAC.contA _ hs₀) (N20_2.mem_closure_D hv)]
    exact hAC.unit _ hs₀ v hv
  let ell (u : ℝ) (a : ℝ) := a+closedArgument
    (relativeArgument e y u (σ u) W (totalChartArgument c) (A u)) (cis a)
  have hLift := physical_chart_lift_history hc hO hOU hWF hAC he hrec'
  have hphase (u a : ℝ) (hu : u≤T) : reflectedTransition (A u) (cis a)=cis (ell u a) := by
    rw [reflectedTransition,if_neg (by rw [norm_cis];exact lt_irrefl _),
      closedTransition_eq_self (hAC.contA u hu) (N20_2.mem_closure_D (norm_cis _))]
    exact ((hLift u hu).2.1 a).symm
  have hmark1 (u : ℝ) (hu : u≤T) : -y.U (σ u)=ell u (-e.U u) := by
    have h := congrArg Prod.fst (hMarks u hu)
    change y.U (σ u)= -ell u (-e.U u) at h
    linarith
  have hmark2 (u : ℝ) (hu : u≤T) : -(y.U (σ u)+y.X (σ u))=ell u (-(e.U u+e.X u)) := by
    have h := congrArg Prod.snd (hMarks u hu)
    change y.X (σ u)=ell u (-e.U u)-ell u (-e.U u-e.X u) at h
    rw [show -(e.U u+e.X u)= -e.U u-e.X u by ring]
    linarith [hmark1 u hu]
  have hshift := tendsto_add_atTop_nat N
  have hsl := hslim.comp hshift
  have htl := ht.comp hshift
  have ha := (hec.1.1.continuousAt.tendsto.comp hsl).neg
  have hb := ((hec.1.1.add hec.2).continuousAt.tendsto.comp hsl).neg
  have ha' := (hyc.1.1.continuousAt.tendsto.comp htl).neg
  have hb' := ((hyc.1.1.add hyc.2).continuousAt.tendsto.comp htl).neg
  rw [hmark1 s₀ hs₀] at ha'
  change Tendsto (fun n=> -(y.U (σ (s (n+N)))+y.X (σ (s (n+N))))) atTop
    (𝓝 (-(y.U (σ s₀)+y.X (σ s₀)))) at hb'
  rw [hmark2 s₀ hs₀] at hb'
  have hH := moving_ordinary_harmonic_difference hk hV hAd hA₀d hA₀i hAlim hDlim hcircle
    hFunit hF₀unit hFD hF₀D (hLift s₀ hs₀).2.2.2 (hLift s₀ hs₀).2.2.1
    (fun x=>hphase s₀ x hs₀) ha hb ha' hb'
    (fun n=>by
      change reflectedTransition (A (s (n+N))) (cis (-e.U (s (n+N))))=cis (-y.U (σ (s (n+N))))
      rw [hmark1 _ (hs _)];exact hphase _ _ (hs _))
    (fun n=>by
      change reflectedTransition (A (s (n+N))) (cis (-(e.U (s (n+N))+e.X (s (n+N)))))=
        cis (-(y.U (σ (s (n+N)))+y.X (σ (s (n+N)))))
      rw [hmark2 _ (hs _)];exact hphase _ _ (hs _))
    (hz.comp hshift) (fun n=>hzD (n+N))
  have hOV : W '' O⊆points c.V := by
    rintro z ⟨w,hw,rfl⟩
    rw [hWF hw]
    exact (chart_bijections hc).1.2.mapsTo (hOU hw)
  have haCont := (hc.2.2.2.2.2.2.1.mono hOV).congr (fun z hz=>totalChartArgument_eq c (hOV hz))
  have hArg := physical_argument_moving_circle hslim ht
    (fun n=>hrec _ (hs n)) (fun n=>hrec' _ (σ.monotone (hs n))) (hrec _ hs₀) (hrec' _ (σ.monotone hs₀))
    hK hL hKH hLH W (fun n=>htrace _ (hs n)) (htrace _ hs₀) hO hOc hOconn
    (fun n=>hKO _ (hs n)) (hKO _ hs₀) (hc.2.2.2.1.mono hOU) hWF haCont
    (fun w hw=>chart_argument_inverse_deriv hc (hOU hw))
    (fun n=>(hAC.bijA _ (hs n)).mapsTo) (hAC.bijA _ hs₀).mapsTo
    (fun n=>hAC.chart _ (hs n)) (hAC.chart _ hs₀)
    (fun n=>subset_closure (hzD n)) (norm_cis x) hz
  have hAr := hArg.comp hshift
  have hcoeff := ordinary_flow_coefficients hk
  have hFn (n : ℕ) : F n (z (n+N))=A (s (n+N)) (z (n+N)) := by
    simp [F,reflectedTransition,closedTransition,hzD,not_lt_of_ge (mem_ball_zero_iff.1 (hzD _)).le]
  have hH' : Tendsto (fun n=>
      (CircleWord.reciprocal (-y.U (σ (s (n+N)))) (-(y.U (σ (s (n+N)))+y.X (σ (s (n+N)))))
        (Seed.flow k 0 0).ρ).harmonic (Seed.flow k 0 0).q (Seed.flow k 0 0).C (A (s (n+N)) (z (n+N)))-
      (CircleWord.reciprocal (-e.U (s (n+N))) (-(e.U (s (n+N))+e.X (s (n+N))))
        (Seed.flow k 0 0).ρ).harmonic (Seed.flow k 0 0).q (Seed.flow k 0 0).C (z (n+N)))
      atTop (𝓝 (-chi k*(ell s₀ x-x))) := by
    refine hH.congr fun n=>?_
    rw [←hFn n]
    rfl
  have hZ : Tendsto (fun n=>
      (y.lifted p.ρ (σ (s (n+N)))).harmonic p.q p.C (A (s (n+N)) (z (n+N)))-
      (e.lifted p.ρ (s (n+N))).harmonic p.q p.C (z (n+N))+
      chi k*closedArgument
        (relativeArgument e y (s (n+N)) (σ (s (n+N))) W (totalChartArgument c) (A (s (n+N)))) (z (n+N))) atTop
      (𝓝 0) := by
    have hh := hH'.add (hAr.const_mul (chi k))
    change Tendsto _ atTop (𝓝 (-chi k*(ell s₀ x-x)+
      chi k*closedArgument (relativeArgument e y s₀ (σ s₀) W (totalChartArgument c) (A s₀)) (cis x))) at hh
    have hzero : -chi k*(ell s₀ x-x)+chi k*closedArgument
      (relativeArgument e y s₀ (σ s₀) W (totalChartArgument c) (A s₀)) (cis x)=0 := by unfold ell;ring
    rw [hzero] at hh
    simpa [PlaneRay.lifted,PlaneRay.V] using hh
  apply (tendsto_add_atTop_iff_nat N).1
  apply hZ.congr'
  filter_upwards with n
  simp only [closedArgument,if_pos (hzD _),relativeArgument,meanDisc,hcoeff.2.1,Seed.σ,Seed.flow,
    mul_zero,zero_mul,add_zero,sub_zero]
  have hpa : (Seed.flow k 0 0).a=2*chi k := hcoeff.2.1
  have hpb : (Seed.flow k 0 0).b=0 := rfl
  have hpq : (Seed.flow k 0 0).q=k := rfl
  rw [show p.a=2*chi k from hpa,show p.b=0 from hpb,show p.q=k from hpq]
  simp only [Complex.sub_im]
  ring

end IGBlueprint.Lib.N24_3
