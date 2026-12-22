import IGBlueprint.Lib.N24_3ActualPair
import IGBlueprint.Lib.N27_1_StageLog
import IGBlueprint.Lib.N27_1_ProperStage
import IGBlueprint.Lib.N27_1LiveSecants
import IGBlueprint.Lib.N29_1TurnConstant
import IGBlueprint.S22
import IGBlueprint.Lib.N27_1SecantDefs

/-! Item 11 of node 27.1: the coupled exit records keep their clock, and the gap between the
two lifted secants and the chart lift is constant near the exit. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_1.Q025.Marked

open IGBlueprint IGBlueprint.Lib LQGMetric N20_0 N21_3 N22_1 N24_3

theorem pair_of_transport_clock {c : InteriorChart} (hc : c.good) {k : ℝ}
    {m : ℂ → ℝ} {B : Window}
    (hB : exitWindow B c.U)
    (hJ : ExitPrescription (Seed.flow k 0 0) m B (exitJoint (Seed.flow k 0 0) m B c.U))
    (hL : ∃! L : Measure (ExitPair c.V),ExitPrescription (Seed.flow k 0 0)
      (c.imageMean k m) (c.image B) L)
    {T S : PlaneRay→ PlaneRay} (hT : Measurable T) (hS : Measurable S)
    (hPath : ∀ᵐ x∂exitJoint (Seed.flow k 0 0) m B c.U,
      (T x.1).exitPath (c.image B)=(x.1.exitPath B).map (atInfinity c.f))
    (hTS : ∀ᵐ x∂exitJoint (Seed.flow k 0 0) m B c.U,S (T x.1)=x.1)
    (hPres : ExitPrescription (Seed.flow k 0 0) (c.imageMean k m) (c.image B)
      ((exitJoint (Seed.flow k 0 0) m B c.U).map (fun x=>(T x.1,c.write k x.2)))) :
    ∃ P : Measure (ExitPair c.U × ExitPair c.V),
      Coupling P (exitJoint (Seed.flow k 0 0) m B c.U)
        (exitJoint (Seed.flow k 0 0) (c.imageMean k m) (c.image B) c.V) ∧
      (∀ᵐ x ∂P, x.2.2 = c.write k x.1.2 ∧
        x.2.1.exitPath (c.image B) = (x.1.1.exitPath B).map (atInfinity c.f)) ∧
      Recovers P (fun x => x.1.1) (fun x => x.2.1) ∧
      Recovers P (fun x => x.2.1) (fun x => x.1.1) ∧
      (∀ᵐ x ∂P, T x.1.1 = x.2.1) := by
  let p := Seed.flow k 0 0
  let J := exitJoint p m B c.U
  let L := exitJoint p (c.imageMean k m) (c.image B) c.V
  let I : ExitPair c.U → ExitPair c.V := fun x=>(T x.1,c.write k x.2)
  let P := J.map (fun x=>(x,I x))
  have hI : Measurable I := (hT.comp measurable_fst).prodMk ((measurable_chart_write hc k).comp measurable_snd)
  have hM : Measurable (fun x : ExitPair c.U=>(x,I x)) := measurable_id.prodMk hI
  have hLspec : ExitPrescription p (c.imageMean k m) (c.image B) L :=
    Classical.epsilon_spec (ExistsUnique.exists hL)
  have hLI : J.map I=L := by
    obtain ⟨Q,hQ,hunique⟩ := hL
    exact (hunique _ hPres).trans (hunique _ hLspec).symm
  have hP1 : P.map Prod.fst=J := by
    dsimp [P]
    rw [Measure.map_map measurable_fst hM]
    exact Measure.map_id
  have hP2 : P.map Prod.snd=L := by
    dsimp [P]
    rw [Measure.map_map measurable_snd hM]
    exact hLI
  have hJc := N22_1.exit_continuous hJ
  have hLc := N22_1.exit_continuous hLspec
  have hP1c := ae_of_ae_map (μ:=P) (p:=fun x : ExitPair c.U=>x.1∈N20_0.planeCont)
    measurable_fst.aemeasurable (by rw [hP1];exact hJc)
  have hP2c := ae_of_ae_map (μ:=P) (p:=fun x : ExitPair c.V=>x.1∈N20_0.planeCont)
    measurable_snd.aemeasurable (by rw [hP2];exact hLc)
  let G : ExitPair c.U → Curve := fun x=>(x.1.exitPath B).map (atInfinity c.f)
  let G' : ExitPair c.V → Curve := fun x=>x.1.exitPath (c.image B)
  have hG := aemeasurable_image_exitPath hc hJ hB
  have hG' := aemeasurable_actual_exitPath hLspec
  let F := hG.mk G
  let F' := hG'.mk G'
  have hFm := hG.measurable_mk
  have hF'm := hG'.measurable_mk
  have hGae : ∀ᵐ x∂P,G x.1=F x.1 := ae_of_ae_map measurable_fst.aemeasurable (by rw [hP1];exact hG.ae_eq_mk)
  have hGae' : ∀ᵐ x∂P,G' x.2=F' x.2 := ae_of_ae_map measurable_snd.aemeasurable (by rw [hP2];exact hG'.ae_eq_mk)
  have hTF : ∀ᵐ x∂J,G' (I x)=F' (I x) :=
    ae_of_ae_map hI.aemeasurable (by rw [hLI];exact hG'.ae_eq_mk)
  have hPathP : ∀ᵐ x∂P,F' x.2=F x.1 := by
    apply (ae_map_iff hM.aemeasurable
      (measurableSet_eq_fun (hF'm.comp measurable_snd) (hFm.comp measurable_fst))).2
    filter_upwards [hTF,hPath,hG.ae_eq_mk] with x h₁ h₂ h₃
    exact h₁.symm.trans (h₂.trans h₃)
  have hXT : ∀ᵐ x∂P,T x.1.1=x.2.1 := by
    have hcode : ∀ᵐ x∂P,N21_2.encodePlane (T x.1.1)=N21_2.encodePlane x.2.1 := by
      apply (ae_map_iff hM.aemeasurable (measurableSet_eq_fun
        (N21_2.measurable_encodePlane.comp (hT.comp (measurable_fst.comp measurable_fst)))
        (N21_2.measurable_encodePlane.comp (measurable_fst.comp measurable_snd)))).2
      exact ae_of_all _ fun x=>rfl
    have hTc : ∀ᵐ x∂P,T x.1.1∈N20_0.planeCont := by
      apply (ae_map_iff hM.aemeasurable (N20_0.measurableSet_planeCont.preimage
        (hT.comp (measurable_fst.comp measurable_fst)))).2
      exact ae_of_ae_map hI.aemeasurable (hLI.symm ▸ hLc)
    filter_upwards [hcode,hTc,hP2c] with x he ht h₂
    rw [←N21_2.decodePlane_encode ht,←N21_2.decodePlane_encode h₂,he]
  refine ⟨P,⟨hP1,hP2⟩,?_,?_,?_,hXT⟩
  · have hf : ∀ᵐ x∂P,x.2.2=c.write k x.1.2 := by
      apply (ae_map_iff hM.aemeasurable (measurableSet_eq_fun
        (measurable_snd.comp measurable_snd)
        ((measurable_chart_write hc k).comp (measurable_snd.comp measurable_fst)))).2
      exact ae_of_all _ fun x=>rfl
    filter_upwards [hf,hPathP,hGae,hGae'] with x hx h₁ h₂ h₃
    exact ⟨hx,h₃.trans (h₁.trans h₂.symm)⟩
  · refine ⟨(measurable_fst.comp measurable_fst).aemeasurable,T,hT,?_⟩
    have hcode : ∀ᵐ x∂P,N21_2.encodePlane (T x.1.1)=N21_2.encodePlane x.2.1 := by
      apply (ae_map_iff hM.aemeasurable (measurableSet_eq_fun
        (N21_2.measurable_encodePlane.comp (hT.comp (measurable_fst.comp measurable_fst)))
        (N21_2.measurable_encodePlane.comp (measurable_fst.comp measurable_snd)))).2
      exact ae_of_all _ fun x=>rfl
    have hTc : ∀ᵐ x∂P,T x.1.1∈N20_0.planeCont := by
      apply (ae_map_iff hM.aemeasurable (N20_0.measurableSet_planeCont.preimage
        (hT.comp (measurable_fst.comp measurable_fst)))).2
      exact ae_of_ae_map hI.aemeasurable (hLI.symm ▸ hLc)
    filter_upwards [hcode,hTc,hP2c] with x he ht h₂
    rw [←N21_2.decodePlane_encode ht,←N21_2.decodePlane_encode h₂,he]
  · refine ⟨(measurable_fst.comp measurable_snd).aemeasurable,S,hS,?_⟩
    have hcode : ∀ᵐ x∂P,N21_2.encodePlane (S x.2.1)=N21_2.encodePlane x.1.1 := by
      apply (ae_map_iff hM.aemeasurable (measurableSet_eq_fun
        (N21_2.measurable_encodePlane.comp (hS.comp (measurable_fst.comp measurable_snd)))
        (N21_2.measurable_encodePlane.comp (measurable_fst.comp measurable_fst)))).2
      exact hTS.mono fun x hx=>congrArg N21_2.encodePlane hx
    have hSc : ∀ᵐ x∂P,S x.2.1∈N20_0.planeCont := by
      apply (ae_map_iff hM.aemeasurable (N20_0.measurableSet_planeCont.preimage
        (hS.comp (measurable_fst.comp measurable_snd)))).2
      filter_upwards [hTS,hJc] with x hx hc
      change S (I x).1∈N20_0.planeCont
      rw [show S (I x).1=x.1 from hx]
      exact hc
    filter_upwards [hcode,hSc,hP1c] with x he hs h₁
    rw [←N21_2.decodePlane_encode hs,←N21_2.decodePlane_encode h₁,he]

/-- The 24.3 coupling, keeping the clock. -/
theorem secantPair {k : ℝ} (hk : flowing k) {c : InteriorChart} (hc : c.good) {m : ℂ → ℝ}
    (hm : properData c.U m) {B : Window} (hB : exitWindow B c.U) :
    ∃ P : Measure (ExitPair c.U × ExitPair c.V),
      Coupling P (exitJoint (Seed.flow k 0 0) m B c.U)
        (exitJoint (Seed.flow k 0 0) (c.imageMean k m) (c.image B) c.V) ∧
      (∀ᵐ x ∂P, x.2.2 = c.write k x.1.2 ∧
        x.2.1.exitPath (c.image B) = (x.1.1.exitPath B).map (atInfinity c.f)) ∧
      Recovers P (fun x => x.1.1) (fun x => x.2.1) ∧
      Recovers P (fun x => x.2.1) (fun x => x.1.1) ∧
      ∀ᵐ x ∂P, ∃ σ : ℝ ≃o ℝ, clockOf c B x.1.1 x.2.1 σ := by
  have h22 : ∀ (U : Window) (n : ℂ → ℝ), properData U n → ∀ V, exitWindow V U →
      ∃! J : Measure (ExitPair U), ExitPrescription (Seed.flow k 0 0) n V J :=
    fun U n hn V hV => ((n22_1 (Seed.flow k 0 0) U n (Lib.PlaneTurn.flow_good hk) hn).1 V hV).1
  have hU := h22 c.U m hm B hB
  have hmV := image_properData hc hm k
  have hBV := image_exitWindow hc hB
  have hV := h22 c.V (c.imageMean k m) hmV (c.image B) hBV
  let p := Seed.flow k 0 0
  let J := exitJoint p m B c.U
  have hJ : ExitPrescription p m B J := Classical.epsilon_spec (ExistsUnique.exists hU)
  obtain ⟨W,O,-,hVO,hWF,R,S,hR,hS,hQ,hPath,hInv⟩ :=
    actual_map_proper_exit_prescription_marked hc hk hm hB hU hJ
  let I (x : ExitPair c.U) := (R x.1,c.write k x.2)
  have hI : Measurable I := (hR.comp measurable_fst).prodMk
    ((measurable_chart_write hc k).comp measurable_snd)
  have hQ' : ExitPrescription p (c.imageMean k m) (c.image B) (J.map I) := hQ
  have hyRegular : ∀ᵐ x∂J,R x.1∈PrefixRegular := by
    apply ae_of_ae_map (p:=fun y : PlaneRay×Fld c.V=>y.1∈PrefixRegular) hI.aemeasurable
    filter_upwards [exit_continuous hQ',hQ'.2.1] with x hx hxg
    exact prefixRegular_of_cont hx hxg.2.1.1.1
  have hPath' : ∀ᵐ x∂J,(R x.1).exitPath (c.image B)=(x.1.exitPath B).map (atInfinity c.f) := by
    filter_upwards [exit_continuous hJ,hJ.2.1,hPath,hyRegular] with x hx hxg hPathx hyR
    let e := x.1
    let y := R e
    let s := e.exitTime B
    let t := y.exitTime (c.image B)
    obtain ⟨σ,hσ,hη,-⟩ := hPathx
    let K := pt '' closure (points B)
    have hK : IsCompact K := hB.2.2.1.image OnePoint.continuous_coe
    have hcont : ContinuousOn (atInfinity c.f) K := by
      apply (OnePoint.isOpenEmbedding_coe.isInducing.continuousOn_image_iff).2
      change ContinuousOn (pt∘c.f) (closure (points B))
      exact OnePoint.continuous_coe.comp_continuousOn
        ((chart_bijections hc).1.1.continuousOn.mono hB.2.2.2)
    have hTrace := stopped_trace_subset_closure hB.1 hxg.1 hxg.2.1 (show s≤ s from le_rfl)
    have hFK : MapsTo (prefixFun e s) unitInterval K := by
      intro u hu
      by_cases h : u≤0
      · simp only [prefixFun,if_pos h]
        exact mem_image_of_mem pt (subset_closure hB.1)
      · simp only [prefixFun,if_neg h]
        refine mem_image_of_mem pt (hTrace (mem_insert_of_mem _ ?_))
        exact ⟨s+Real.log u,by
          change s+Real.log u ≤ s
          linarith [Real.log_nonpos (le_of_not_ge h) hu.2],rfl⟩
    have hη' (v : ℝ) (hv : v≤ t) : pt (y.η v)=atInfinity c.f (pt (e.η (σ.symm v))) := by
      have hu : σ.symm v≤ s := by rw [←σ.symm_apply_apply s,←hσ];exact σ.symm.monotone hv
      have hw : e.η (σ.symm v)∈closure (points B) :=
        hTrace (mem_insert_of_mem _ ⟨_,hu,rfl⟩)
      rw [hη,min_eq_right hu,hWF (hVO hw)]
      rfl
    exact prefix_chart_of_order_clock (prefixRegular_of_cont hx hxg.2.1.1.1) hyR
      (atInfinity c.f) hK hcont hFK (by change pt (c.f 0)=pt 0;rw [hc.2.2.1]) σ.symm
      (by rw [hσ,σ.symm_apply_apply]) hη'
  obtain ⟨P, hP, hae, h12, h21, hXT⟩ :=
    pair_of_transport_clock hc hB hJ hV hR hS hPath' hInv hQ
  refine ⟨P, hP, hae, h12, h21, ?_⟩
  -- the clock of the source ray
  have hsrc : ∀ᵐ x∂J, logStage B x.1 ∧ (∀ s < x.1.exitTime B, x.1.η s ∈ points B) ∧
      ∃ σ : ℝ ≃o ℝ, (R x.1).exitTime (c.image B) = σ (x.1.exitTime B) ∧
        (∀ v ≤ x.1.exitTime B, (R x.1).η (σ v) = c.f (x.1.η v)) := by
    filter_upwards [ProperStage (Lib.PlaneTurn.flow_good hk) hk.2 hm hB, hJ.2.1, hPath]
      with x hx hxg hPathx
    obtain ⟨σ,hσ,hη,-⟩ := hPathx
    have hTrace := stopped_trace_subset_closure hB.1 hxg.1 hxg.2.1
      (show x.1.exitTime B ≤ x.1.exitTime B from le_rfl)
    refine ⟨hx, hxg.1.2.1, σ, hσ, fun v hv => ?_⟩
    have hw : x.1.η v ∈ closure (points B) := hTrace (mem_insert_of_mem _ ⟨_,hv,rfl⟩)
    rw [hη, σ.symm_apply_apply, min_eq_right hv]
    exact hWF (hVO hw)
  have htgt : ∀ᵐ y∂exitJoint p (c.imageMean k m) (c.image B) c.V, logStage (c.image B) y.1 :=
    ProperStage (Lib.PlaneTurn.flow_good hk) hk.2 hmV hBV
  rw [show J = P.map Prod.fst from hP.1.symm] at hsrc
  have h1 := ae_of_ae_map measurable_fst.aemeasurable hsrc
  have h2 := ae_of_ae_map measurable_snd.aemeasurable (hP.2.symm ▸ htgt)
  filter_upwards [h1, h2, hXT] with x hx hy hxy
  obtain ⟨hxs, -, σ, hσ, hη⟩ := hx
  rw [hxy] at hσ hη
  refine ⟨σ, hσ.symm, fun v hv => ?_⟩
  have hsv : σ v ≤ x.2.1.exitTime (c.image B) := by rw [hσ]; exact σ.monotone hv
  show c.f (Complex.exp (x.1.1.tipLog v) + 0) = Complex.exp (x.2.1.tipLog (σ v)) + 0
  rw [(StageLog hB hxs).2.2.1 v hv, (StageLog hBV hy).2.2.1 (σ v) hsv, add_zero, add_zero, hη v hv]

/-- The secant lift of a stopped stage ray exists up to its exit, so the chosen one is a lift. -/
theorem stage_secants {W U : Window} {r : PlaneRay} (hw : exitWindow W U) (hr : logStage W r) :
    liftedSecants (Iic (r.exitTime W)) r.tipLog (logSecants (Iic (r.exitTime W)) r.tipLog) := by
  obtain ⟨a, j, ha, hc, rfl⟩ := hr
  have hb : Bornology.IsBounded (points W) := hw.2.2.1.isBounded.subset subset_closure
  set e := a.addIndex j with he
  have hTip : N29_1.TipProps e := N29_1.tipProps_addIndex ha.toTipProps j
  set T := e.exitTime W with hT
  have hex : (e.exitRay W).exitTime W = T := N29_1.exitTime_absolute hTip hw.1 hb
  have hlog : ∀ t ≤ T, (e.exitRay W).tipLog t = deck j (a.tipLog t) := by
    intro t ht
    show (e.absolute T).tipLog t = _
    rw [N29_1.tipLog_absolute ht, he, N29_1.tipLog_addIndex]
  have hI := LiveSecants.logSecants_spec_of (I := Iio (T+1)) (f := a.tipLog) isOpen_Iio
    nonempty_Iio (fun t ht s hs => mem_Iio.2 (lt_of_le_of_lt (mem_Iic.1 hs) (mem_Iio.1 ht))) hc.continuousOn
    (N29_1.injective_tipLog ha hc).injOn (N29_1.tendsto_re_tipLog_atBot ha)
  rw [hex]
  have hlt : ∀ t ≤ T, t ∈ Iio (T+1) := fun t ht => lt_of_le_of_lt ht (lt_add_one T)
  have hsub : secantDomain (Iic T) ⊆ secantDomain (Iio (T+1)) :=
    fun p hp => ⟨hlt _ hp.1, hlt _ hp.2.1, hp.2.2⟩
  have hdiff : ∀ s ≤ T, ∀ t ≤ T, (e.exitRay W).tipLog t - (e.exitRay W).tipLog s =
      a.tipLog t - a.tipLog s := by
    intro s hs t ht
    rw [hlog s hs, hlog t ht]
    unfold deck
    ring
  have key : ∃ b, liftedSecants (Iic T) (e.exitRay W).tipLog b ∧ ∀ t ∈ Iic T,
      ∀ᶠ s in atBot, b s t = ((e.exitRay W).tipLog t - (e.exitRay W).tipLog s).arg := by
    refine ⟨logSecants (Iio (T+1)) a.tipLog, ⟨hI.1.1.mono hsub, fun p hp => ?_⟩, fun t ht => ?_⟩
    · rw [hdiff p.1 hp.1 p.2 hp.2.1]
      exact hI.1.2 p (hsub hp)
    · filter_upwards [hI.2 t (hlt t ht), eventually_le_atBot T] with s hs hsT
      rw [hs, hdiff s hsT t ht]
  exact (Classical.epsilon_spec key).1

theorem argOf_eq {x : ℝ} {z : ℂ} (h : ArgOf x z) : Complex.exp (x * Complex.I) = z / (‖z‖ : ℂ) := by
  have hn : (‖z‖ : ℂ) ≠ 0 := by simpa using h.1
  rw [eq_div_iff hn, mul_comm]
  exact h.2.symm

/-- The projected secant argument is an argument of the projected chord. -/
theorem project_arg_exp {x : ℝ} {u v : ℂ} (huv : u ≠ v) (hsmall : ‖v - u‖ < 1)
    (h : ArgOf x (v - u)) :
    Complex.exp ((x + expTurn u v : ℝ) * Complex.I) =
      (Complex.exp v - Complex.exp u) / (‖Complex.exp v - Complex.exp u‖ : ℂ) := by
  set d := v - u with hd
  set q := (Complex.exp d - 1) / d with hq
  have hd0 : d ≠ 0 := h.1
  have hq1 : ‖q - 1‖ ≤ ‖d‖ := by
    have h2 := Complex.norm_exp_sub_one_sub_id_le hsmall.le
    have : q - 1 = (Complex.exp d - 1 - d) / d := by rw [hq]; field_simp
    rw [this, norm_div, div_le_iff₀ (norm_pos_iff.2 hd0), ← pow_two]
    exact h2
  have hq0 : q ≠ 0 := by
    intro h0
    rw [h0, zero_sub, norm_neg, norm_one] at hq1
    linarith
  have hprod : Complex.exp v - Complex.exp u = Complex.exp u * (d * q) := by
    rw [hq, mul_div_cancel₀ _ hd0, mul_sub, ← Complex.exp_add]
    rw [show u + d = v by rw [hd]; ring, mul_one]
  have hturn : expTurn u v = u.im + q.arg := by
    unfold expTurn
    rw [if_neg huv]
  have hqa : Complex.exp (q.arg * Complex.I) = q / (‖q‖ : ℂ) := by
    have hn : (‖q‖ : ℂ) ≠ 0 := by simpa using hq0
    rw [eq_div_iff hn, mul_comm, Complex.norm_mul_exp_arg_mul_I]
  have hu : Complex.exp (u.im * Complex.I) = Complex.exp u / (‖Complex.exp u‖ : ℂ) := by
    have hn : (‖Complex.exp u‖ : ℂ) ≠ 0 := by simp
    rw [eq_div_iff hn, mul_comm, Complex.norm_exp, Complex.ofReal_exp, ← Complex.exp_add,
      Complex.re_add_im]
  rw [hturn, hprod, norm_mul, norm_mul]
  push_cast
  rw [show ((x:ℂ) + (u.im + q.arg)) * Complex.I = x * Complex.I + u.im * Complex.I + q.arg * Complex.I
      by ring, Complex.exp_add, Complex.exp_add, argOf_eq h, hu, hqa]
  ring

/-- Deterministic core: near the exit the gap is one constant. -/
theorem gap_constant {c : InteriorChart} (hc : c.good) {B : Window} (hB : exitWindow B c.U)
    {L : ℂ → ℂ → ℝ} (hL : PairLift (points c.V) c.g L) {x y : PlaneRay}
    (hx : logStage B x) (hy : logStage (c.image B) y)
    (hxs : ∀ s < x.exitTime B, x.η s ∈ points B) {σ : ℝ ≃o ℝ} (hσ : clockOf c B x y σ) :
    ∃ r < x.exitTime B,
      ∀ v ∈ Ioo r (x.exitTime B), ∀ w ∈ Ioo v (x.exitTime B),
      ∀ v' ∈ Ioo r (x.exitTime B), ∀ w' ∈ Ioo v' (x.exitTime B),
        secantGap c B L x y σ v w = secantGap c B L x y σ v' w' := by
  have hBV := image_exitWindow hc hB
  set t := x.exitTime B with ht
  set u := y.exitTime (c.image B) with hu
  have hσt : σ t = u := hσ.1
  obtain ⟨hτc, hτi, hτe, -⟩ := StageLog hB hx
  obtain ⟨hθc, hθi, hθe, -⟩ := StageLog hBV hy
  rw [← ht] at hτc hτi hτe
  rw [← hu] at hθc hθi hθe
  have hlx := stage_secants hB hx
  have hly := stage_secants hBV hy
  rw [← ht] at hlx
  rw [← hu] at hly
  have hmaps : ∀ s ≤ t, σ s ≤ u := fun s hs => hσt ▸ σ.monotone hs
  have h1 : ∀ᶠ s in 𝓝[≤] t, ‖x.tipLog s - x.tipLog t‖ < 1/2 := by
    have := Metric.tendsto_nhds.1 (hτc t (mem_Iic.2 le_rfl)) (1/2) (by norm_num)
    exact this.mono fun s hs => by rwa [dist_eq_norm] at hs
  have h2 : ∀ᶠ s in 𝓝[≤] t, ‖y.tipLog (σ s) - y.tipLog u‖ < 1/2 := by
    have hσc : Tendsto σ (𝓝[≤] t) (𝓝[≤] u) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · rw [← hσt]
        exact σ.continuous.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with s hs
        exact hmaps s hs
    have := Metric.tendsto_nhds.1 (hθc u (mem_Iic.2 le_rfl)) (1/2) (by norm_num)
    exact (hσc.eventually this).mono fun s hs => by rwa [dist_eq_norm] at hs
  obtain ⟨r, hr, hsub⟩ := mem_nhdsLE_iff_exists_Ioc_subset.1 (h1.and h2)
  refine ⟨r, hr, fun v hv w hw v' hv' w' hw' => ?_⟩
  set D : Set (ℝ × ℝ) := {p | r < p.1 ∧ p.1 < p.2 ∧ p.2 < t} with hD
  have hmem : ∀ p ∈ D, p.1 ∈ Ioc r t ∧ p.2 ∈ Ioc r t := fun p hp =>
    ⟨⟨hp.1, (hp.2.1.trans hp.2.2).le⟩, ⟨hp.1.trans hp.2.1, hp.2.2.le⟩⟩
  have hDc : Convex ℝ D := by
    have e : D = {p : ℝ × ℝ | r < p.1} ∩ ({p | p.1 < p.2} ∩ {p | p.2 < t}) := rfl
    rw [e]
    refine (convex_halfSpace_gt (LinearMap.fst ℝ ℝ ℝ).isLinear r).inter (Convex.inter ?_
      (convex_halfSpace_lt (LinearMap.snd ℝ ℝ ℝ).isLinear t))
    have e2 : {p : ℝ × ℝ | p.1 < p.2} =
        {p | (LinearMap.fst ℝ ℝ ℝ - LinearMap.snd ℝ ℝ ℝ) p < 0} := by
      ext p
      simp [sub_neg]
    rw [e2]
    exact convex_halfSpace_lt (LinearMap.fst ℝ ℝ ℝ - LinearMap.snd ℝ ℝ ℝ).isLinear 0
  -- smallness of the log chords
  have hsx : ∀ p ∈ D, ‖x.tipLog p.2 - x.tipLog p.1‖ < 1 := by
    intro p hp
    have a := (hsub (hmem p hp).1).1
    have b := (hsub (hmem p hp).2).1
    have := norm_sub_le_norm_sub_add_norm_sub (x.tipLog p.2) (x.tipLog t) (x.tipLog p.1)
    rw [norm_sub_rev (x.tipLog t)] at this
    linarith
  have hsy : ∀ p ∈ D, ‖y.tipLog (σ p.2) - y.tipLog (σ p.1)‖ < 1 := by
    intro p hp
    have a := (hsub (hmem p hp).1).2
    have b := (hsub (hmem p hp).2).2
    have := norm_sub_le_norm_sub_add_norm_sub (y.tipLog (σ p.2)) (y.tipLog u) (y.tipLog (σ p.1))
    rw [norm_sub_rev (y.tipLog u)] at this
    linarith
  have hx12 : ∀ p ∈ D, x.tipLog p.1 ≠ x.tipLog p.2 := fun p hp h =>
    hp.2.1.ne (hτi (hmem p hp).1.2 (hmem p hp).2.2 h)
  have hy12 : ∀ p ∈ D, y.tipLog (σ p.1) ≠ y.tipLog (σ p.2) := fun p hp h =>
    hp.2.1.ne (σ.injective (hθi (hmaps _ (hmem p hp).1.2) (hmaps _ (hmem p hp).2.2) h))
  -- positions
  have hXmem : ∀ s, r < s → s < t → Complex.exp (x.tipLog s) ∈ points c.U := by
    intro s _ hs
    rw [hτe s hs.le]
    exact hB.2.2.2 (subset_closure (hxs s hs))
  have hchart : ∀ s ≤ t, c.f (Complex.exp (x.tipLog s)) = Complex.exp (y.tipLog (σ s)) := by
    intro s hs
    have h : c.f (Complex.exp (x.tipLog s) + 0) = Complex.exp (y.tipLog (σ s)) + 0 := by
      rw [ht] at hs
      have h := hσ.2 s hs
      rw [← ht, ← hu] at h
      exact h
    simpa using h
  have hYmem : ∀ s, r < s → s < t → Complex.exp (y.tipLog (σ s)) ∈ points c.V := by
    intro s h h'
    rw [← hchart s h'.le]
    exact (chart_bijections hc).1.2.mapsTo (hXmem s h h')
  have hgY : ∀ s, r < s → s < t → c.g (Complex.exp (y.tipLog (σ s))) = Complex.exp (x.tipLog s) := by
    intro s h h'
    rw [← hchart s h'.le]
    exact hc.2.2.2.2.2.1.1 (hXmem s h h')
  have hYne : ∀ p ∈ D, Complex.exp (y.tipLog (σ p.1)) ≠ Complex.exp (y.tipLog (σ p.2)) := by
    intro p hp h
    obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 h
    have h3 : n = 0 := by
      by_contra h0
      have h4 : (1:ℝ) ≤ |(n:ℝ)| := by exact_mod_cast Int.one_le_abs h0
      have h5 := hsy p hp
      rw [norm_sub_rev, hn, add_sub_cancel_left] at h5
      rw [norm_mul, Complex.norm_intCast] at h5
      have h6 : ‖(2 * (π:ℂ) * Complex.I)‖ = 2 * π := by
        simp [abs_of_pos Real.pi_pos]
      rw [h6] at h5
      have := Real.pi_gt_three
      nlinarith
    exact hy12 p hp (by rw [hn, h3]; simp)
  let F : ℝ × ℝ → ℝ := fun p => secantGap c B L x y σ p.1 p.2
  have hF : ∀ p, F p = logSecants (Iic t) x.tipLog p.1 p.2 + expTurn (x.tipLog p.1) (x.tipLog p.2) -
      (logSecants (Iic u) y.tipLog (σ p.1) (σ p.2) + expTurn (y.tipLog (σ p.1)) (y.tipLog (σ p.2)) +
        L (Complex.exp (y.tipLog (σ p.1))) (Complex.exp (y.tipLog (σ p.2)))) := by
    intro p
    have h : ∀ s, (oldLine y u).pos s = Complex.exp (y.tipLog s) := fun s => add_zero _
    show (oldLine x t).arg p.1 p.2 - ((oldLine y u).arg (σ p.1) (σ p.2) +
      L ((oldLine y u).pos (σ p.1)) ((oldLine y u).pos (σ p.2))) = _
    rw [h, h]
    rfl
  -- continuity
  have hcx : ∀ i : ℝ × ℝ → ℝ, Continuous i → (∀ p ∈ D, i p ≤ t) →
      ContinuousOn (fun p => x.tipLog (i p)) D :=
    fun i hi h => hτc.comp hi.continuousOn h
  have hcy : ∀ i : ℝ × ℝ → ℝ, Continuous i → (∀ p ∈ D, i p ≤ t) →
      ContinuousOn (fun p => y.tipLog (σ (i p))) D :=
    fun i hi h => hθc.comp (σ.continuous.comp hi).continuousOn fun p hp => hmaps _ (h p hp)
  have hD1 : ∀ p ∈ D, p.1 ≤ t := fun p hp => (hmem p hp).1.2
  have hD2 : ∀ p ∈ D, p.2 ≤ t := fun p hp => (hmem p hp).2.2
  have hturn : ∀ (a b : ℝ × ℝ → ℂ), ContinuousOn a D → ContinuousOn b D →
      (∀ p ∈ D, a p ≠ b p) → (∀ p ∈ D, ‖b p - a p‖ < 1) →
      ContinuousOn (fun p => expTurn (a p) (b p)) D := by
    intro a b ha hb hne hs
    have hq : ∀ p ∈ D, (Complex.exp (b p - a p) - 1) / (b p - a p) ∈ Complex.slitPlane := by
      intro p hp
      set d := b p - a p with hd
      have hd0 : d ≠ 0 := sub_ne_zero.2 (hne p hp).symm
      have h2 := Complex.norm_exp_sub_one_sub_id_le (hs p hp).le
      have hq1 : ‖(Complex.exp d - 1) / d - 1‖ < 1 := by
        have e : (Complex.exp d - 1) / d - 1 = (Complex.exp d - 1 - d) / d := by field_simp
        rw [e, norm_div, div_lt_one (norm_pos_iff.2 hd0)]
        have h3 : ‖d‖ ^ 2 < ‖d‖ := by
          have := norm_pos_iff.2 hd0
          have := hs p hp
          nlinarith
        exact lt_of_le_of_lt h2 h3
      refine Complex.mem_slitPlane_iff.2 (Or.inl ?_)
      have h4 := (abs_le.1 (Complex.abs_re_le_norm ((Complex.exp d - 1) / d - 1))).1
      rw [Complex.sub_re, Complex.one_re] at h4
      linarith
    have hdc : ContinuousOn (fun p => b p - a p) D := hb.sub ha
    have hqc : ContinuousOn (fun p => (Complex.exp (b p - a p) - 1) / (b p - a p)) D :=
      (hdc.cexp.sub continuousOn_const).div hdc fun p hp => sub_ne_zero.2 (hne p hp).symm
    have hc' : ContinuousOn (fun p => (a p).im +
        ((Complex.exp (b p - a p) - 1) / (b p - a p)).arg) D :=
      (Complex.continuous_im.comp_continuousOn ha).add fun p hp =>
        Filter.Tendsto.comp (Complex.continuousAt_arg (hq p hp)).tendsto (hqc p hp).tendsto
    refine hc'.congr fun p hp => ?_
    unfold expTurn
    rw [if_neg (hne p hp)]
  have hFc : ContinuousOn F D := by
    have a1 : ContinuousOn (fun p : ℝ × ℝ => logSecants (Iic t) x.tipLog p.1 p.2) D :=
      hlx.1.mono fun p hp => ⟨(hmem p hp).1.2, (hmem p hp).2.2, hp.2.1⟩
    have a2 : ContinuousOn (fun p : ℝ × ℝ => logSecants (Iic u) y.tipLog (σ p.1) (σ p.2)) D := by
      have hm : Continuous (fun p : ℝ × ℝ => (σ p.1, σ p.2)) :=
        (σ.continuous.comp continuous_fst).prodMk (σ.continuous.comp continuous_snd)
      exact hly.1.comp hm.continuousOn fun p hp =>
        ⟨hmaps _ (hmem p hp).1.2, hmaps _ (hmem p hp).2.2, σ.strictMono hp.2.1⟩
    have b1 := hturn _ _ (hcx _ continuous_fst hD1) (hcx _ continuous_snd hD2) hx12 hsx
    have b2 := hturn _ _ (hcy _ continuous_fst hD1) (hcy _ continuous_snd hD2) hy12 hsy
    have b3 : ContinuousOn (fun p : ℝ × ℝ =>
        L (Complex.exp (y.tipLog (σ p.1))) (Complex.exp (y.tipLog (σ p.2)))) D := by
      have hm : ContinuousOn (fun p : ℝ × ℝ =>
          (Complex.exp (y.tipLog (σ p.1)), Complex.exp (y.tipLog (σ p.2)))) D :=
        (hcy _ continuous_fst hD1).cexp.prodMk (hcy _ continuous_snd hD2).cexp
      exact hL.1.comp hm fun p hp =>
        ⟨hYmem _ hp.1 (hp.2.1.trans hp.2.2), hYmem _ (hp.1.trans hp.2.1) hp.2.2, hYne p hp⟩
    exact ((a1.add b1).sub ((a2.add b2).add b3)).congr fun p _ => hF p
  -- the gap is a multiple of a full turn
  have hint : ∀ p ∈ D, ∃ n : ℤ, F p = n * fullTurn := by
    intro p hp
    have h1t : p.1 < t := hp.2.1.trans hp.2.2
    have h2r : r < p.2 := hp.1.trans hp.2.1
    have ex := project_arg_exp (hx12 p hp) (hsx p hp)
      (hlx.2 (p.1, p.2) ⟨(hmem p hp).1.2, (hmem p hp).2.2, hp.2.1⟩)
    have ey := project_arg_exp (hy12 p hp) (hsy p hp)
      (hly.2 (σ p.1, σ p.2) ⟨hmaps _ (hmem p hp).1.2, hmaps _ (hmem p hp).2.2,
        σ.strictMono hp.2.1⟩)
    have el := argOf_eq (hL.2 _ (hYmem _ hp.1 h1t) _ (hYmem _ h2r hp.2.2) (hYne p hp)).1
    rw [hgY _ hp.1 h1t, hgY _ h2r hp.2.2] at el
    set X1 := Complex.exp (x.tipLog p.1) with hX1
    set X2 := Complex.exp (x.tipLog p.2) with hX2
    set Y1 := Complex.exp (y.tipLog (σ p.1)) with hY1
    set Y2 := Complex.exp (y.tipLog (σ p.2)) with hY2
    have hYd : Y2 - Y1 ≠ 0 := sub_ne_zero.2 (hYne p hp).symm
    have hXd : X2 - X1 ≠ 0 := by
      intro h0
      have h' : X1 = X2 := (sub_eq_zero.1 h0).symm
      apply hYne p hp
      rw [← hchart _ h1t.le, ← hchart _ hp.2.2.le, ← hX1, ← hX2, h']
    have hone : Complex.exp ((F p : ℂ) * Complex.I) = 1 := by
      have e : ((F p : ℝ) : ℂ) * Complex.I =
          ((logSecants (Iic t) x.tipLog p.1 p.2 + expTurn (x.tipLog p.1) (x.tipLog p.2) : ℝ) : ℂ) *
              Complex.I -
          (((logSecants (Iic u) y.tipLog (σ p.1) (σ p.2) +
              expTurn (y.tipLog (σ p.1)) (y.tipLog (σ p.2)) : ℝ) : ℂ) * Complex.I +
            ((L Y1 Y2 : ℝ) : ℂ) * Complex.I) := by
        rw [hF p]
        push_cast
        ring
      rw [e, Complex.exp_sub, Complex.exp_add, ex, ey, el, norm_div]
      have n1 : (‖X2 - X1‖ : ℂ) ≠ 0 := by simpa using hXd
      have n2 : (‖Y2 - Y1‖ : ℂ) ≠ 0 := by simpa using hYd
      push_cast
      field_simp
    obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.1 hone
    refine ⟨n, ?_⟩
    have := congrArg Complex.im hn
    simpa [fullTurn, Complex.mul_im] using this
  have key := N29_1.connected_turn_constant hDc.isPreconnected hFc hint
    (x := (v, w)) (y := (v', w')) ⟨hv.1, hw.1, hw.2⟩ ⟨hv'.1, hw'.1, hw'.2⟩
  exact key

/-- Near the exit the gap of a coupled pair is one constant. -/
theorem secantConstant {k : ℝ} (hk : flowing k) {c : InteriorChart} (hc : c.good) {m : ℂ → ℝ}
    (hm : properData c.U m) {B : Window} (hB : exitWindow B c.U) {L : ℂ → ℂ → ℝ}
    (hL : PairLift (points c.V) c.g L)
    {P : Measure (ExitPair c.U × ExitPair c.V)}
    (hP : Coupling P (exitJoint (Seed.flow k 0 0) m B c.U)
      (exitJoint (Seed.flow k 0 0) (c.imageMean k m) (c.image B) c.V)) :
    ∀ᵐ x ∂P, ∀ σ : ℝ ≃o ℝ, clockOf c B x.1.1 x.2.1 σ →
      ∃ r < x.1.1.exitTime B,
        ∀ v ∈ Ioo r (x.1.1.exitTime B), ∀ w ∈ Ioo v (x.1.1.exitTime B),
        ∀ v' ∈ Ioo r (x.1.1.exitTime B), ∀ w' ∈ Ioo v' (x.1.1.exitTime B),
          secantGap c B L x.1.1 x.2.1 σ v w = secantGap c B L x.1.1 x.2.1 σ v' w' := by
  have hmV := image_properData hc hm k
  have hBV := image_exitWindow hc hB
  have hU := ((n22_1 (Seed.flow k 0 0) c.U m (Lib.PlaneTurn.flow_good hk) hm).1 B hB).1
  have hJ : ExitPrescription (Seed.flow k 0 0) m B (exitJoint (Seed.flow k 0 0) m B c.U) :=
    Classical.epsilon_spec (ExistsUnique.exists hU)
  have hsrc : ∀ᵐ x∂exitJoint (Seed.flow k 0 0) m B c.U,
      logStage B x.1 ∧ ∀ s < x.1.exitTime B, x.1.η s ∈ points B := by
    filter_upwards [ProperStage (Lib.PlaneTurn.flow_good hk) hk.2 hm hB, hJ.2.1] with x hx hxg
    exact ⟨hx, hxg.1.2.1⟩
  have htgt := ProperStage (p := Seed.flow k 0 0) (Lib.PlaneTurn.flow_good hk) hk.2 hmV hBV
  have h1 := ae_of_ae_map measurable_fst.aemeasurable (hP.1.symm ▸ hsrc)
  have h2 := ae_of_ae_map measurable_snd.aemeasurable (hP.2.symm ▸ htgt)
  filter_upwards [h1, h2] with x hx hy σ hσ
  exact gap_constant hc hB hL hx.1 hy hx.2 hσ

end IGBlueprint.Lib.N27_1.Q025.Marked
