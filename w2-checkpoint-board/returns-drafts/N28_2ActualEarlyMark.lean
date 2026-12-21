import IGBlueprint.Lib.N28_2EarlyTipMarkedRead
import IGBlueprint.Lib.N24_3PhysicalArgumentSpec
import IGBlueprint.Lib.N24_3CircleOrientation
import IGBlueprint.Lib.N24_3PhysicalLiftHistory

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Complex
open scoped Real

namespace IGBlueprint.Lib.N28_2
open IGBlueprint N21_3 N24_3

/-- At an actual sufficiently early marked cut, the chart's
relative holomorphic logarithm has zero boundary deck. The
absolute driver determines exactly the calibrated centered
quotient logarithm at the physical tip. -/
theorem actual_early_mark {e y : PlaneRay} {s t : ℝ}
    (he : e.atTip s) (hy : y.atTip t) (he0 : e.η s≠0) (hy0 : y.η t≠0)
    {U O : Set ℂ} (hU : IsOpen U) (hO : IsOpen O) (hOU : O⊆U)
    {F D₀ K : ℂ→ℂ} (hF : DifferentiableOn ℂ F U) (hFi : InjOn F U) (hF0 : F 0=0)
    (hD : DifferentiableOn ℂ D₀ U) (hK : DifferentiableOn ℂ K U)
    (hExp : ∀ x∈U,Complex.exp (D₀ x)=deriv F x ∧ Complex.exp (K x)=N4_2.dd F x 0)
    (W : ℂ≃ₜℂ) (hWF : EqOn W F O) {a : ℂ→ℝ}
    (ha : ContinuousOn a (W '' O)) (harg : ∀ x∈O,ArgOf (a (F x)) (deriv F x)⁻¹)
    (hDa : ∀ x∈O,(D₀ x).im= -a (F x))
    {A : ℂ→ℂ} (hAc : ContinuousOn A (closure D)) (hAD : MapsTo A D D)
    (hChart : ∀ q∈D,y.inv t (pt (A q))=W.onePointCongr (e.inv s (pt q)))
    (hUnit : ∀ q,‖q‖=1→‖A q‖=1)
    {ρ : ℝ} (hρ : 0<ρ) (hρ1 : ρ<1)
    (hRef : DifferentiableOn ℂ (reflectedTransition A) {z : ℂ|ρ<‖z‖ ∧ ‖z‖<ρ⁻¹})
    (hRefi : InjOn (reflectedTransition A) {z : ℂ|ρ<‖z‖ ∧ ‖z‖<ρ⁻¹})
    (hRefN : ∀ z∈{z : ℂ|ρ<‖z‖ ∧ ‖z‖<ρ⁻¹},reflectedTransition A z≠0)
    (hClear : ∀ z∈D∩{z : ℂ|ρ<‖z‖ ∧ ‖z‖<ρ⁻¹},e.inv s (pt z)∈pt '' O)
    (hMark : (y.U t,y.X t)=imageMark (fun u=>u+closedArgument
      (relativeArgument e y s t W a A) (cis u)) (e.U s) (e.X s))
    {δ c η : ℝ} (hδ : 0<δ) (hc : 0<c) (hη : 0<η) (hη1 : η<1)
    (hBall : closedBall (0:ℂ) (2*δ)⊆O) (hTip : e.η s∈U)
    (hSmall : 5*Real.exp s<δ/2) (hSmall' : 5*Real.exp t≤c/2)
    (hS : Real.exp s/δ<η) (hT : 2*Real.exp t/c<η)
    (hLog : ∀ {e : PlaneRay} {u : ℝ},reciprocalDisk (e.trace u) u (e.inv u)→
      ∀ w∈ball (0:ℂ) η,‖extQ e u w‖<π/8 ∧ ‖extL e u w‖<π/8)
    (hDK : ∀ z∈closedBall (0:ℂ) (2*δ),|(D₀ z-K z).im|≤π/2)
    (hDist : ∀ z∈closedBall (0:ℂ) (2*δ),δ/2≤‖z‖→c≤‖F z‖) :
    (y.tipLog t).im-(e.tipLog s).im=(K (e.η s)).im := by
  let V := {z : ℂ|ρ<‖z‖ ∧ ‖z‖<ρ⁻¹}
  let P := (puncDisc:Set ℂ)∩(chart (e.inv s))⁻¹' O
  let r := Real.exp s/δ
  let G := fun q=>extL y t (A q)-extL e s q-(extQ y t (A q)-extQ e s q)+
    D₀ (chart (e.inv s) q)-K (chart (e.inv s) q)
  let R := reflectedTransition A
  let E := fun q=>q*deriv R q/R q
  obtain ⟨hPo,hAP,hAPd,hEq⟩ := actual_transition_interior he.1 hy.1 hU hO hOU hF hFi hF0 W hWF hAD hChart
  obtain ⟨hG,hGE⟩ := actual_annular_log_interior he.1 hy.1 hU hPo hF hFi hF0 hD hK hExp
    (show P⊆(puncDisc:Set ℂ) from inter_subset_left) (fun q hq=>hOU hq.2) hAPd hAP hEq
  have hVo : IsOpen V := (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
  have hVq (q : ℂ) (hq : q∈V) : q≠0 := norm_pos_iff.1 (hρ.trans hq.1)
  have hRdn (q : ℂ) (hq : q∈V) : deriv R q≠0 := QuantumZipper.CA.deriv_ne_zero_of_injOn hVo hRef hRefi hq
  have hE : DifferentiableOn ℂ E V := (differentiableOn_id.mul (hRef.deriv hVo)).div hRef hRefN
  have hEn (q : ℂ) (hq : q∈V) : E q≠0 := div_ne_zero (mul_ne_zero (hVq q hq) (hRdn q hq)) (hRefN q hq)
  have hSphV (q : ℂ) (hq : ‖q‖=1) : q∈V := by
    change ρ<‖q‖ ∧ ‖q‖<ρ⁻¹
    rw [hq];exact ⟨hρ1,(one_lt_inv₀ hρ).2 hρ1⟩
  have hOuter : sphere (0:ℂ) 1⊆V := fun q hq=>hSphV q (mem_sphere_zero_iff_norm.1 hq)
  have hSame : EqOn R A D := by
    intro q hq
    simp [R,reflectedTransition,closedTransition,hq,not_lt_of_ge (mem_ball_zero_iff.1 hq).le]
  have hPV : D∩V⊆P := by
    intro q hq
    obtain ⟨z,hz,heq⟩ := hClear q hq
    have hqP : q∈(puncDisc:Set ℂ) := ⟨hq.1,hVq q hq.2⟩
    have hZ := chart_spec he.1 hqP
    rw [←heq] at hZ
    exact ⟨hqP,(OnePoint.coe_injective hZ) ▸ hz⟩
  have hExpV (q : ℂ) (hq : q∈D∩V) : Complex.exp (G q)=E q := by
    rw [hGE q (hPV hq),E,hSame hq.1]
    have h := hSame.eventuallyEq_of_mem (isOpen_ball.mem_nhds hq.1)
    rw [h.deriv_eq]
  obtain ⟨hr,hr1,hRange,hLower⟩ := seed_annulus_geometry he.1 hδ hSmall
  have hPAnn : D \ ball (0:ℂ) r⊆P := by
    intro q hq
    have hq0 : q≠0 := fun hh=>hq.2 (by rw [hh];exact mem_ball_self hr)
    have hqC : q∈closedBall (0:ℂ) 1 \ ball 0 r := ⟨ball_subset_closedBall hq.1,hq.2⟩
    exact ⟨⟨hq.1,hq0⟩,hBall (mem_closedBall_zero_iff.2 (hRange q hqC).le)⟩
  obtain ⟨G',hG'c,hG'e,hG'Exp⟩ := extend_annular_log hr hr1 hVo hOuter
    (hG.continuousOn.mono hPAnn) hE hEn (hG.continuousOn.mono hPV) hExpV
  have hG'd (q : ℂ) (hq : q∈ball (0:ℂ) 1 \ closedBall 0 r) : DifferentiableAt ℂ G' q := by
    have hPq := hPAnn (show q∈D \ ball 0 r from ⟨hq.1,fun hh=>hq.2 (ball_subset_closedBall hh)⟩)
    exact (hG.differentiableAt (hPo.mem_nhds hPq)).congr_of_eventuallyEq
      (hG'e.eventuallyEq_of_mem (isOpen_ball.mem_nhds hq.1))
  have hInner := relative_annulus_inner_small he.1 hy.1 hδ hc hSmall hSmall' hη hη1 hLog hS hT hDK hDist
    (F:=F) (A:=A) (fun q hq=>by
      have hN := mem_sphere_zero_iff_norm.1 hq
      have hqP := hPAnn (show q∈D \ ball 0 r from
        ⟨mem_ball_zero_iff.2 (by rw [hN];exact hr1),by rw [mem_ball_zero_iff,hN];exact lt_irrefl _⟩)
      exact ⟨hAP hqP,hEq q hqP⟩)
  have hG'Inner (q : ℂ) (hq : q∈sphere 0 r) : |(G' q).im|≤π := by
    rw [hG'e (mem_ball_zero_iff.2 (by rw [mem_sphere_zero_iff_norm.1 hq];exact hr1))]
    exact hInner q hq
  have hUnitR (q : ℂ) (hq : ‖q‖=1) : ‖R q‖=1 := by
    rw [R,reflectedTransition,if_neg (by rw [hq];exact lt_irrefl _),closedTransition_eq_self hAc (N20_2.mem_closure_D hq)]
    exact hUnit q hq
  have hStretch (q : ℂ) (hq : ‖q‖=1) : ∃ d>0,deriv R q=(d:ℂ)*(R q/q) := by
    apply oriented_circle_stretch hq (hUnitR q hq) (hRef.differentiableAt (hVo.mem_nhds (hSphV q hq))) (hRdn q (hSphV q hq))
    · exact Eventually.of_forall fun u=>hUnitR _ (by rw [norm_mul,hq,norm_cis,one_mul])
    · have hC : ContinuousAt (fun u : ℝ=>(u:ℂ)*q) 1 := (Complex.continuous_ofReal.mul continuous_const).continuousAt
      have hv := hC.eventually (hVo.mem_nhds (by simpa using hSphV q hq))
      filter_upwards [nhdsWithin_le_nhds hv,self_mem_nhdsWithin,
        nhdsWithin_le_nhds (Ioi_mem_nhds (show (0:ℝ)<1 by norm_num))] with u hu hu1 hu0
      have huNorm : ‖(u:ℂ)*q‖=u := by rw [norm_mul,Complex.norm_real,abs_of_pos hu0,hq,mul_one]
      have hD' : (u:ℂ)*q∈D := mem_ball_zero_iff.2 (by rw [huNorm];exact hu1)
      rw [hSame hD']
      exact (mem_ball_zero_iff.1 (hAD hD')).le
  have hOuterInt (q : ℂ) (hq : q∈sphere 0 1) : ∃ n : ℤ,(G' q).im=n*fullTurn := by
    have hN := mem_sphere_zero_iff_norm.1 hq
    obtain ⟨d,hd,hDer⟩ := hStretch q hN
    have hEeq : E q=(d:ℂ) := by
      rw [E,hDer]
      field_simp [hVq q (hOuter hq),hRefN q (hOuter hq)]
    have hArg : ArgOf (G' q).im (d:ℂ) := by rw [←hEeq,←hG'Exp q hq];exact N29_1.argOf_exp_im _
    have h0 : ArgOf 0 (d:ℂ) := by
      have ha := N4_2.argOf_arg (show (d:ℂ)≠0 from Complex.ofReal_ne_zero.2 hd.ne')
      rwa [Complex.arg_ofReal_of_nonneg hd.le] at ha
    obtain ⟨n,hn⟩ := ArcTurn.argOf_sub hArg h0
    exact ⟨n,by simpa using hn⟩
  have hZero := annular_deck_zero hr hr1 hG'c hG'd hG'Inner hOuterInt
  -- Final actual driver and boundary-limit comparison below.
  let B := relativeArgument e y s t W a A
  have hLift := relative_argument_collar_spec he.1 hy.1 W hO (hF.mono hOU) hWF ha harg hAD hChart hρ hρ1 hRef hRefi hClear
  have hArgP : DifferentiableOn ℂ (fun q=>(R q/q)^2/deriv R q) V :=
    ((hRef.div differentiableOn_id hVq).pow 2).div (hRef.deriv hVo) hRdn
  have hArgN (q : ℂ) (hq : q∈V) : (R q/q)^2/deriv R q≠0 :=
    div_ne_zero (pow_ne_zero _ (div_ne_zero (hRefN q hq) (hVq q hq))) (hRdn q hq)
  obtain ⟨hB,hBa⟩ := closedArgument_spec hVo hArgP hArgN hLift.1 hLift.2
  let q := cis (-e.U s)
  have hqN : ‖q‖=1 := norm_cis _
  have hqS : q∈sphere 0 1 := mem_sphere_zero_iff_norm.2 hqN
  have hqCl : q∈closure D := N20_2.mem_closure_D hqN
  have hqV : q∈V := hOuter hqS
  have hqAnn : q∈closedBall 0 1 \ ball 0 r := ⟨mem_closedBall_zero_iff.2 hqN.le,
    by rw [mem_ball_zero_iff,hqN];exact not_lt_of_ge hr1.le⟩
  have hDriverMark : y.U t=e.U s-closedArgument B q := by
    have h := congrArg Prod.fst hMark
    simpa [imageMark,B,q] using h
  have hDriver : A q=cis (-y.U t) := by
    obtain ⟨d,hd,hDer⟩ := hStretch q hqN
    have hPhase := combined_phase_boundary hqN (hUnitR q hqN) hd hDer (hBa q ⟨hqCl,hqV⟩)
    rw [hDriverMark,show - (e.U s-closedArgument B q)= -e.U s+closedArgument B q by ring,
      N21_2.cis_add,hPhase]
    rw [←show R q=A q from by rw [R,reflectedTransition,if_neg (by rw [hqN];exact lt_irrefl _),closedTransition_eq_self hAc hqCl]]
    change R q=q*(R q/q)
    exact (mul_div_cancel_left₀ _ (norm_pos_iff.1 (by rw [hqN];norm_num))).symm
  have hFilt : 𝓝[D] q≤𝓝[closedBall (0:ℂ) 1 \ ball 0 r] q := by
    rw [nhdsWithin_le_iff]
    filter_upwards [self_mem_nhdsWithin,nhdsWithin_le_nhds ((isOpen_lt continuous_const continuous_norm).mem_nhds (by change r<‖q‖;rw [hqN];exact hr1))] with z hz hzR
    exact ⟨ball_subset_closedBall hz,fun h=>not_lt_of_ge hzR.le (mem_ball_zero_iff.1 h)⟩
  have hGL : Tendsto (fun z=>(G z).im) (𝓝[D] q) (𝓝 0) := by
    have h := (Complex.continuous_im.continuousAt.tendsto.comp (hG'c q hqAnn).tendsto).mono_left hFilt
    rw [hZero q hqS] at h
    apply h.congr'
    filter_upwards [self_mem_nhdsWithin] with z hz
    rw [hG'e hz]
  have hBL : Tendsto (closedArgument B) (𝓝[D] q) (𝓝 (closedArgument B q)) := by
    have hFlt : 𝓝[D] q≤𝓝[closure D∩V] q := by
      rw [nhdsWithin_le_iff]
      filter_upwards [self_mem_nhdsWithin,nhdsWithin_le_nhds (hVo.mem_nhds hqV)] with z hz hzV
      exact ⟨subset_closure hz,hzV⟩
    exact (hB q ⟨hqCl,hqV⟩).tendsto.mono_left hFlt
  apply early_tip_marked_read he hy he0 hy0 hAc hAD hDriver hDriverMark hU hTip hK.continuousOn hBL hGL
  filter_upwards [self_mem_nhdsWithin,nhdsWithin_le_nhds (hVo.mem_nhds hqV)] with z hz hzV
  have hzP := hPV ⟨hz,hzV⟩
  rw [closedArgument,if_pos hz]
  dsimp [G,B,relativeArgument]
  rw [hWF hzP.2,hDa _ hzP.2]
  simp only [Complex.sub_im,Complex.add_im]
  ring

end IGBlueprint.Lib.N28_2
