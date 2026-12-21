import IGBlueprint.Lib.N3_2BankRelativeHistory
import IGBlueprint.Lib.N5_3RecordRead
import IGBlueprint.Lib.N1_1LiftMeas

set_option autoImplicit false
noncomputable section
open Set Topology MeasureTheory
namespace IGBlueprint.Lib.N3_2
open IGBlueprint N5_3
attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable PathMeasurable.sph_borel

/-- A single Borel normalized branch reader for every continuous
injective compact bank chart and every physical neighbor curve.
The compact inverse is evaluated on the actual between-ends record. -/
theorem exists_bank_branch_read : ∃ B : BankMap×Curve→Curve,Measurable B ∧
    ∀ {c y : Curve} {p : Pocket} {f : BankMap},p.ofChord c→p.follows y→
      EqOn (fillChart f) p.chart (closure half)→B (f,y)=p.branch y := by
  obtain ⟨g,hgm,hg⟩ := exists_bank_inverse
  let M (z : BankMap×Curve) := z.2.between (z.1 (wallPt 0)) (z.1 ⟨pole,N17_2Chart.pole_mem⟩)
  have hM : Measurable M := measurable_between_points.comp
    (measurable_snd.prodMk (((ContinuousMap.measurable_eval (wallPt 0)).comp measurable_fst).prodMk
      ((ContinuousMap.measurable_eval ⟨pole,N17_2Chart.pole_mem⟩).comp measurable_fst)))
  let E : Set ((BankMap×Curve)×RawCurve) := {p|∀ n : ℕ,
    p.2 (denseSeq unitInterval n)=g (p.1.1,(M p.1).run (denseSeq unitInterval n))}
  have hE : MeasurableSet E := by
    rw [show E=⋂ n : ℕ,{p : (BankMap×Curve)×RawCurve|
      p.2 (denseSeq unitInterval n)=g (p.1.1,(M p.1).run (denseSeq unitInterval n))} by ext; simp [E]]
    exact MeasurableSet.iInter fun n=>measurableSet_eq_fun
      ((ContinuousMap.measurable_eval _).comp measurable_snd)
      (hgm.comp ((measurable_fst.comp measurable_fst).prodMk
        ((N1_1.measurable_run _).comp (hM.comp measurable_fst))))
  have hinj : InjOn Prod.fst E := by
    intro a ha b hb he
    refine Prod.ext he (ContinuousMap.ext ?_)
    have h : (a.2 : unitInterval→Sph)=b.2 := Continuous.ext_on (denseRange_denseSeq unitInterval)
      a.2.continuous b.2.continuous (by
        rintro _ ⟨n,rfl⟩;exact (ha n).trans ((congrArg (fun z : BankMap×Curve=>g (z.1,(M z).run (denseSeq unitInterval n))) he).trans (hb n).symm))
    exact fun t=>congrFun h t
  let ψ : BankMap×Curve→Curve := fun z=>Curve.ofRaw (Classical.epsilon fun r : RawCurve=>(z,r)∈E)
  obtain ⟨B,hB,hBe⟩ := AeFactor.exists_factor (ψ:=ψ) measurable_fst
    (CurveBorel.continuous_ofRaw.measurable.comp measurable_snd) hE (by
      intro a ha
      have h := Classical.epsilon_spec (p:=fun r : RawCurve=>(a.1,r)∈E) ⟨a.2,ha⟩
      exact congrArg (fun z : (BankMap×Curve)×RawCurve=>Curve.ofRaw z.2) (hinj h ha rfl))
  refine ⟨B,hB,fun c y p f hp hf he=>?_⟩
  have hfe (z : BankDomain) : f z=p.chart z.val := (fill_at f z.2).symm.trans (he z.2)
  have hin : Function.Injective f := fun a b h=>Subtype.ext (hp.2.2.2.2.1.2 a.2 b.2 ((hfe a).symm.trans (h.trans (hfe b))))
  have hMer : M (f,y)=y.between p.entry p.exit := by
    dsimp [M]
    rw [hfe (wallPt 0),hfe ⟨pole,N17_2Chart.pole_mem⟩]
    rfl
  have hsub : (M (f,y)).trace⊆p.chart '' closure half := by
    rw [hMer,N6_6Branch.closed_image hp]
    exact hf.2
  have hgEq (u : Sph) (hu : u∈(M (f,y)).trace) : g (f,u)=InverseOn p.chart (closure half) u := by
    obtain ⟨v,hv,rfl⟩ := hsub hu
    have hf' := hg f ⟨v,hv⟩ hin
    rw [hfe] at hf'
    rw [hf',N6_6Branch.inverse_at hp hv]
  let r : RawCurve := ⟨fun t=>InverseOn p.chart (closure half) ((M (f,y)).run t),
    continuousOn_iff_continuous_restrict.1 ((N6_6Branch.inverse_continuous hp).comp
      (N17_2Window.continuous_run (M (f,y))).continuousOn (fun t ht=>by
        rw [←N6_6Branch.closed_image hp]
        exact hsub (N9_8.run_mem_trace _ t)))⟩
  have hr : ((f,y),r)∈E := fun n=>(hgEq _ (N9_8.run_mem_trace _ _)).symm
  rw [←hBe ((f,y),r) hr]
  change Curve.ofRaw r=p.branch y
  unfold Pocket.branch Curve.map
  rw [←hMer]
  exact (N17_2Chart.ofFun_eq (p:=r) (fun t=>rfl)).symm

/-- The proper real-time parameter of the Borel branch reader
recovers the actual normalized branch on every physical sample. -/
theorem measurable_bank_branch_param : ∃ Γ : BankMap×Curve→ℝ→ℂ,
    (∀ t,Measurable (fun z=>Γ z t)) ∧
    ∀ {c y : Curve} {p : Pocket} {f : BankMap},p.ofChord c→p.follows y→
      EqOn (fillChart f) p.chart (closure half)→Γ (f,y)=fun t=>properParam (p.branch y) t.toNNReal := by
  obtain ⟨B,hB,hBe⟩:=exists_bank_branch_read
  refine ⟨fun z t=>properParam (B z) t.toNNReal,fun t=>?_,fun c y p f hp hf he=>?_⟩
  · exact N1_1.measurable_value.comp ((N1_1.measurable_run _).comp hB)
  · rw [hBe hp hf he]

end IGBlueprint.Lib.N3_2
