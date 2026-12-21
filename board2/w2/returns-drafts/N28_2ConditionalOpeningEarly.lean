import IGBlueprint.Lib.N28_2VariableRecordLaw
import IGBlueprint.Lib.N28_2OpeningEarly
import IGBlueprint.Lib.N4_6Restart

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal

namespace IGBlueprint.Lib.N28_2
open PlaneTurn

/-- On a measurable charged-side event of the stopped record, the
actual conditional planeGraph law transfers both the terminal
unit radius and the canonical early hit to the original future.
The radius test uses the Borel variable capacity and tip reads,
and the early test uses the Borel stopped curve, so the varying
opening can be selected before disintegration. -/
theorem ae_conditional_opening_early {Ω X : Type*}
    [MeasurableSpace Ω] [MeasurableSpace X]
    {p : Seed} (hp : p.good) (hk : flowing p.q) (hρ : p.ρ<avoid p.q)
    {P : Measure Ω} [IsFiniteMeasure P]
    {R : Ω→X} {Y : Ω→Radial×ModField punctured p.r}
    {Q : X→Measure (Radial×ModField punctured p.r)} (hQ : Given P R Y Q)
    (w v : X→ℝ) (z : X→ℂ) (b : ℝ) (hw : Measurable w) (hz : Measurable z)
    (hzim : ∀ a,8<(z a).im) (e : Side) {D : Set X} (hD : MeasurableSet D)
    (hActual : ∀ᵐ ω∂P,(Y ω).1.valid ∧ (Y ω).1.life=⊤ ∧ Continuous (Y ω).1.W ∧ (Y ω).1.tip 0=cis (w (R ω)))
    (hGraph : ∀ᵐ a∂P.map R,a∈D →
      let o := before (w a) (v a) p.ρ (z a) 1 b
      o.valid ∧ o.unforced ∧ o.interval=N29_2.unmarkedAnchorInterval 1 b ∧
      o.word=Word.one e 0 p.ρ ∧ o.planeGraph p (Q a) ∧
      ∀ᵐ y∂Q a,y.1.valid ∧ y.1.life=⊤ ∧ Continuous y.1.W ∧ y.1.tip 0=cis (w a)) :
    ∀ᵐ ω∂P,R ω∈D →
      let o := before (w (R ω)) (v (R ω)) p.ρ (z (R ω)) 1 b
      ‖o.inv ((Y ω).1.tip (o.time (Y ω).1))‖=1 ∧
      ∀ ε : ℝ,0<ε→∃ t∈Ioo (0:ℝ) (min 1 ε),(o.cut (Y ω).1).run t∈e.physicalRay := by
  let Z := Radial×ModField punctured p.r
  let o := fun a=>before (w a) (v a) p.ρ (z a) 1 b
  obtain ⟨T,hT,C,hC,E,hE,hRead⟩ := exists_measurable_variable_cut p w v z b hw hz hzim
  obtain ⟨tip,hTip,hTipRead⟩ := exists_variable_tip_read
  obtain ⟨O,hO,E₀,hE₀,hPoint,hObs⟩ := variable_record_observation hp w v z b hw hz hzim
  let N := fun x : X×Z=>‖(o x.1).inv (tip (x.2.1,T (x.1,x.2.1)))‖
  have hN : Measurable N :=
    ((measurable_variable_opening_inv p w v z b hw hz).comp
      (measurable_fst.prodMk (hTip.comp (measurable_snd.fst.prodMk
        (hT.comp (measurable_fst.prodMk measurable_snd.fst)))))).norm
  let S : Set Curve := {c|∀ ε : ℝ,0<ε→∃ t∈Ioo (0:ℝ) (min 1 ε),c.run t∈e.physicalRay}
  have hS : MeasurableSet S := N6_2Parts.measurableSet_event e CurveRepMeasurable.measurable_rep
  let B : Set (X×Z) := {x|x.1∈D → (x.1,x.2.1)∈E ∧ N x=1 ∧ C (x.1,x.2.1)∈S}
  have hB : MeasurableSet B := by
    rw [show B=(Prod.fst ⁻¹' D)ᶜ∪
      ((fun x : X×Z=>(x.1,x.2.1))⁻¹' E∩{x|N x=1}∩
        (fun x : X×Z=>C (x.1,x.2.1))⁻¹' S) by ext x;simp [B,imp_iff_not_or,and_assoc]]
    exact (measurable_fst hD).compl.union
      ((((measurable_fst.prodMk measurable_snd.fst) hE).inter (measurableSet_eq_fun hN measurable_const)).inter
        ((hC.comp (measurable_fst.prodMk measurable_snd.fst)) hS))
  have hFiber : ∀ᵐ a∂P.map R,∀ᵐ y∂Q a,(a,y)∈B := by
    filter_upwards [hGraph] with a ha
    by_cases hd : a∈D
    · obtain ⟨hva,hua,hia,hWord,hg,hReg⟩ := ha hd
      have hEarlyRef := ae_opening_reference_early (o:=o a) hk (by norm_num)
        (hWord.symm ▸ N4_6.ready_one e hp.2)
        (by rw [hWord,N4_6.cum_one_self];exact hρ)
      obtain ⟨hAC,hFull⟩ := hObs a (Q a) hva hua hia hg hReg
      have hEarly := ae_of_ae_map (hO.comp measurable_prodMk_left).aemeasurable (hAC.ae_le hEarlyRef)
      filter_upwards [hg.2.1,hReg,hFull,hEarly] with y hy hreg hf hE'
      have hHit : {t | 1≤‖(o a).inv (y.1.tip t)‖}.Nonempty :=
        ⟨(o a).time y.1,by rw [hy.1];norm_num⟩
      have hRead' := hRead a y.1 hreg.1 hreg.2.1 hreg.2.2.1 hreg.2.2.2
      have hE'cut := hRead'.1.1 hHit
      obtain ⟨hTime,hCut⟩ := hRead'.2 hE'cut
      have hObs' := hPoint a y hf hva hua hia hreg.1 hreg.2.1 hreg.2.2.1 hreg.2.2.2
      have hNum : N (a,y)=1 := by
        rw [N,hTime,hTipRead y.1 _ hreg.1 hreg.2.1 hreg.2.2.1,hy.1]
        rfl
      have hC' : C (a,y.1)∈S := by
        rw [hCut]
        exact (congrArg Prod.fst hObs') ▸ hE'
      exact fun _=>⟨hE'cut,hNum,hC'⟩
    · exact ae_of_all _ (fun _ h=>False.elim (hd h))
  have hOrig := N1_1.ae_of_given hQ hB hFiber
  filter_upwards [hOrig,hActual] with ω hω hreg hDω
  obtain ⟨hEω,hNω,hCω⟩ := hω hDω
  obtain ⟨hTime,hCut⟩ := (hRead (R ω) (Y ω).1 hreg.1 hreg.2.1 hreg.2.2.1 hreg.2.2.2).2 hEω
  rw [N,hTime,hTipRead (Y ω).1 _ hreg.1 hreg.2.1 hreg.2.2.1] at hNω
  rw [hCut] at hCω
  exact ⟨hNω,hCω⟩

end IGBlueprint.Lib.N28_2
