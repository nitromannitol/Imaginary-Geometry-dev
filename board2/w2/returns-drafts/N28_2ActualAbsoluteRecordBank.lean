import IGBlueprint.Lib.N28_2AbsoluteFiberBank
import IGBlueprint.Lib.N28_2RecordReadMeasurable
import IGBlueprint.Lib.N22_1AbsoluteExitLaw
import IGBlueprint.Lib.N22_1GivenIntensity
import IGBlueprint.Lib.N22_1ExitClock

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal
open LQGMetric

namespace IGBlueprint.Lib.N28_2
open IGBlueprint IGBlueprint.Lib N22_1 N21_2 N20_0 PlaneTurn

/-- A sigma-finite given law reads a Borel event which is conull in
almost every actual conditional fiber. The record itself only needs
its original a.e. measurable version. -/
theorem ae_of_sigmaFinite_given_at_sample {Ω X Y : Type*} [MeasurableSpace Ω]
    [MeasurableSpace X] [MeasurableSpace Y] {P : Measure Ω} {H : Ω→X} {F : Ω→Y}
    {K : Kernel X Y} [IsMarkovKernel K] [SigmaFinite (P.map H)] (hK : Given P H F K)
    {E : Set (X×Y)} (hE : MeasurableSet E)
    (h : ∀ᵐ x∂P,∀ᵐ y∂K (H x),(H x,y)∈E) : ∀ᵐ x∂P,(H x,F x)∈E := by
  have hm : MeasurableSet {a : X | K a (Prod.mk a ⁻¹' Eᶜ)=0} :=
    measurableSet_eq_fun (Kernel.measurable_kernel_prodMk_left hE.compl) measurable_const
  have hmap : ∀ᵐ a∂P.map H,∀ᵐ y∂K a,(a,y)∈E := by
    have he : ∀ᵐ a∂P.map H,K a (Prod.mk a ⁻¹' Eᶜ)=0 :=
      (ae_map_iff hK.1 hm).2 (h.mono fun x hx=>ae_iff.1 hx)
    exact he.mono fun a ha=>ae_iff.2 ha
  let H' := hK.1.mk H
  let F' := hK.2.1.mk F
  have hH : P.map H'=P.map H := Measure.map_congr hK.1.ae_eq_mk.symm
  haveI : SigmaFinite (P.map H') := hH.symm ▸ inferInstanceAs (SigmaFinite (P.map H))
  have hK' : Given P H' F' K := RMk.given_congr hK hK.1.ae_eq_mk hK.2.1.ae_eq_mk
  have hp := given_sigmaFinite_pair hK.1.measurable_mk hK.2.1.measurable_mk hK'
  have hGood : ∀ᵐ z∂P.map H⊗ₘ K,z∈E := Measure.ae_compProd_of_ae_ae hE hmap
  rw [←hH,←hp] at hGood
  have hActual := ae_of_ae_map (hK.1.measurable_mk.prodMk hK.2.1.measurable_mk).aemeasurable hGood
  filter_upwards [hActual,hK.1.ae_eq_mk,hK.2.1.ae_eq_mk] with x hx hHx hFx
  rwa [hHx,hFx]

/-- Calibrate an actual absolute record cap on a stopped ray law.
The eligibility and target are Borel reads of the clipped marked
history. The actual absolute Gaussian kernel is used before taking
the bank limit, so no arbitrary choice of height representative is
made. The test event is Borel even though only histories with a true
generated extension need satisfy the analytic chart identity. -/
theorem ae_absolute_exit_record_bank {p : Seed} (hp : p.good) {V : Window}
    {S : Measure (PlaneRay×PlaneField)} (hS : AbsoluteExitLaw p V S)
    (hRay : ∀ᵐ e∂S.map Prod.fst,e∈planeCont ∧ e.stoppedAt V)
    (hExt : ∀ᵐ y∂S,∃ g : PlaneRay,g.generated ∧ y.1=g.absolute (y.1.exitTime V))
    (s : ℝ) (Z : MarkedHistory→ℂ) (hZ : Measurable Z) (hZim : ∀ a,8<(Z a).im)
    (x : ℝ) {D : Set MarkedHistory} (hD : MeasurableSet D)
    (hReady : ∀ᵐ y∂S,s≤y.1.exitTime V → (s,y.1.absolute s)∈D →
      let o := before (-y.1.U s) (-y.1.V s) p.ρ (Z (s,y.1.absolute s)) 1 x
      o.valid ∧ o.unforced ∧ o.interval=N29_2.unmarkedAnchorInterval 1 x) :
    ∀ᵐ y∂S,s≤y.1.exitTime V → (s,y.1.absolute s)∈D →
      let o := before (-y.1.U s) (-y.1.V s) p.ρ (Z (s,y.1.absolute s)) 1 x
      o.reads p.q (recordCapRead p y.1 s o y.2) := by
  let τ := fun e : PlaneRay=>min s (e.exitTime V)
  let R := markedObservation τ
  have hCont : ∀ᵐ y∂S,y.1∈planeCont := ae_of_ae_map measurable_fst.aemeasurable (hRay.mono fun _ h=>h.1)
  have hτ := exit_clock_recordStop hRay s
  obtain ⟨hΣ,K,hK,M,hM,hGiven,hGauss,hRep⟩ := hS.2.2 τ hτ (ae_of_all _ fun y=>min_le_right _ _)
  letI := hΣ
  letI := hK
  obtain ⟨T,hT,hTe⟩ := exists_measurable_record_exterior p s
  let w := fun a : MarkedHistory=>-a.2.U s
  let v := fun a : MarkedHistory=>-a.2.V s
  have hw : Measurable w := (N24_5.measurable_rayU _).neg.comp measurable_snd
  have hv : Measurable v := ((N24_5.measurable_rayU s).add (N24_5.measurable_rayX s)).neg.comp measurable_snd
  let A := fun a : MarkedHistory=>before (w a) (v a) p.ρ (Z a) 1 x
  let F := fun u : MarkedHistory×PlaneField=>
    pullAdd (hCap (2*1)) (A u.1).f ((A u.1).correction p.q p.b) (T (u.1.2,u.2))
  have hF : Measurable F := (measurable_variable_opening p w v Z x hw hZ hZim).comp
    ((hT.comp (measurable_fst.snd.prodMk measurable_snd)).prodMk measurable_fst)
  let B := if x<0 then -lam p.q else lam p.q
  let E := {u : MarkedHistory×PlaneField | u.1.1=s → u.1∈D →
    Tendsto (fun n : ℕ=>F u (bankTest (hCap (2*1)) (bumpIn (N29_2.unmarkedAnchorInterval 1 x)) n)) atTop (𝓝 B)}
  have hE : MeasurableSet E := by
    have hB : MeasurableSet {u : MarkedHistory×PlaneField | Tendsto (fun n : ℕ=>
      F u (bankTest (hCap (2*1)) (bumpIn (N29_2.unmarkedAnchorInterval 1 x)) n)) atTop (𝓝 B)} :=
      measurableSet_tendsto _ (fun n=>(measurable_distOn_apply _).comp hF)
    have he : E={u : MarkedHistory×PlaneField | u.1.1=s ∧ u.1∈D}ᶜ∪{u | Tendsto
      (fun n : ℕ=>F u (bankTest (hCap (2*1)) (bumpIn (N29_2.unmarkedAnchorInterval 1 x)) n)) atTop (𝓝 B)} := by
      ext u;simp [E,imp_iff_not_or,not_and_or]
    rw [he]
    exact ((measurableSet_eq_fun measurable_fst.fst measurable_const).inter (measurable_fst hD)).compl.union hB
  have htests := ae_all_iff.2 (fun i : Finset (ℕ×ℚ)=>ae_all_iff.2 fun c : CoordJ=>
    hGauss (asTest ⊤ (comb (gaussianTestWindow i) c)))
  have hEqF (y : PlaneRay×PlaneField) (hext : ∃ g : PlaneRay,g.generated ∧ y.1=g.absolute (y.1.exitTime V))
      (hstop : y.1.admissibleTo (y.1.exitTime V)) (hs : s≤y.1.exitTime V) (H : PlaneField) :
      F (R y,H)=recordCapRead p y.1 s (before (-y.1.U s) (-y.1.V s) p.ρ (Z (s,y.1.absolute s)) 1 x) H := by
    have hRec : R y=(s,y.1.absolute s) := by unfold R markedObservation τ;rw [min_eq_left hs]
    have hGeo := N30_1PastGeometry.geometricTo_mono hstop.1 hs
    have hf : reciprocalDisk (y.1.trace s) s (y.1.inv s) := (hGeo.2.2.2 s le_rfl).2.1.1
    obtain ⟨g,hg,heq⟩ := hext
    have hPast : EqOn (y.1.absolute s).η g.η (Iic s) := by
      intro t ht
      have ht' : t≤s := ht
      rw [heq]
      simp [PlaneRay.absolute,min_eq_right (ht'.trans hs),min_eq_right ht']
    have hEqT : T ((R y).2,H)=N29_1.cutExteriorField p y.1 s H := by
      rw [hRec,hTe _ _ ⟨g,hg,hPast⟩]
      unfold N29_1.cutExteriorField
      have hI : (y.1.absolute s).inv s=y.1.inv s := by unfold PlaneRay.inv;rw [trace_absolute,min_self]
      have hD' : (y.1.absolute s).exterior s=y.1.exterior s := by rw [exterior_absolute,min_self]
      have hJ : (y.1.absolute s).jCoord s=y.1.jCoord s := by unfold PlaneRay.jCoord PlaneRay.j;rw [hI]
      have hC : (y.1.absolute s).chartTerm p s=y.1.chartTerm p s := by
        have hL : (y.1.absolute s).extLog s=y.1.extLog s := by unfold PlaneRay.extLog;rw [hD']
        funext u;simp [PlaneRay.chartTerm,hJ,hL]
      rw [hI,hC]
    rw [recordCapRead_comp hf one_pos (by simpa using hZim (s,y.1.absolute s))]
    unfold F A
    rw [hEqT,hRec]
    simp [w,v,PlaneRay.absolute,PlaneRay.V]
  have hFiber : ∀ᵐ y∂S,∀ᵐ H∂K (R y),(R y,H)∈E := by
    filter_upwards [hReady,hExt,hCont,hS.2.1,hRep,htests] with y hready hext hc hstop hrep ht
    by_cases hs : (R y).1=s
    swap
    · exact Eventually.of_forall fun H h=>False.elim (hs h)
    by_cases hd : R y∈D
    swap
    · exact Eventually.of_forall fun H _ h=>False.elim (hd h)
    have hs' : s≤y.1.exitTime V := by change min s (y.1.exitTime V)=s at hs;exact min_eq_left_iff.1 hs
    have hτs : τ y.1=s := hs
    have hRec : R y=(s,y.1.absolute s) := by unfold R markedObservation;rw [hτs]
    obtain ⟨hv,hu,hi⟩ := hready hs' (hRec ▸ hd)
    have hGeo := N30_1PastGeometry.geometricTo_mono hstop.2.1.1 hs'
    have hclosed := N21_3.isClosed_trace y.1 s hGeo.1 hGeo.2.2.1
    let W : Window := ⟨y.1.outside s,hclosed.isOpen_compl⟩
    have hW : ZBAdmissible W := trace_zbAdmissible_to hGeo
    have htrace : IsCompact (y.1.trace s) := by
      have h := N21_3.isCompact_closure_trace ⟨hc.1.2,hGeo.1⟩ s
      rwa [hclosed.closure_eq] at h
    have hf : reciprocalDisk (y.1.trace s) s (y.1.inv s) := (hGeo.2.2.2 s le_rfl).2.1.1
    have hX : y.1.X s∈Icc 0 fullTurn := (hGeo.2.2.2 s le_rfl).1
    have hM' : Represents (M (R y)) (y.1.outside s) (y.1.mean p s) := by rwa [hτs] at hrep
    have hAll := gaussian_all_local_tests (K (R y)) (M (R y)) hW (fun i c=>by rw [hτs] at ht;exact ht i c)
    have hBank := absolute_fiber_bank_read hp htrace hf hX rfl hW (K (R y)) (M (R y)) hM' hAll _ 1 x hv hu
    filter_upwards [hBank] with H hH _ _
    rw [hEqF y hext hstop.2.1 hs' H]
    have hh := hH
    unfold Opening.reads at hh
    rw [hi,N29_2.heights_at_unforced hu] at hh
    simpa [hRec,B] using hh
  have hEvent := ae_of_sigmaFinite_given_at_sample hGiven hE hFiber
  filter_upwards [hEvent,hReady,hExt,hS.2.1] with y hy hr hext hstop hs hd
  have hRec : R y=(s,y.1.absolute s) := by unfold R markedObservation τ;rw [min_eq_left hs]
  obtain ⟨hv,hu,hi⟩ := hr hs hd
  have h := hy (by rw [hRec]) (hRec.symm ▸ hd)
  rw [hEqF y hext hstop.2.1 hs y.2] at h
  unfold Opening.reads
  rw [hi,N29_2.heights_at_unforced hu]
  exact h

end IGBlueprint.Lib.N28_2
