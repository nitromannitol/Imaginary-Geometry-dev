import IGBlueprint.Lib.N3_2BankLevel
import IGBlueprint.Lib.N3_2VisitEnd

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory Classical
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N3_2
open IGBlueprint InteractingSLE Supp9B N5_3
open Sec7.Lemma71I Sec7.Lemma71C Sec7.Lemma71L Sec6 QuantumZipper.CA
attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable PathMeasurable.sph_borel

/-- The Cayley location of a bank chart's physical closing end, including
the physical pole. -/
def bankClosingPoint (f : BankMap) : ℂ :=
  if f ⟨pole,N17_2Chart.pole_mem⟩=pole then 1 else cayley (value (f ⟨pole,N17_2Chart.pole_mem⟩))

theorem measurable_bankClosingPoint : Measurable bankClosingPoint := by
  have hm : Measurable (fun f : BankMap=>f ⟨pole,N17_2Chart.pole_mem⟩) := ContinuousMap.measurable_eval _
  have hV := N1_1.measurable_value.comp hm
  exact Measurable.ite (measurableSet_eq_fun hm measurable_const) measurable_const ((hV.sub measurable_const).div (hV.add measurable_const))

theorem bankClosingPoint_eq {p : Pocket} {f : BankMap}
    (he : EqOn (fillChart f) p.chart (closure half)) : bankClosingPoint f=N4_5.cS 0 p.exit := by
  have h : f ⟨pole,N17_2Chart.pole_mem⟩=p.exit := (fill_at f N17_2Chart.pole_mem).symm.trans (he N17_2Chart.pole_mem)
  unfold bankClosingPoint
  rw [h]
  generalize hx : p.exit=z
  induction z using OnePoint.rec with
  | infty => simp [pole,N4_5.cS]
  | coe z => simp [pole,N4_5.cS,value]

/-- The native cut capacity rule on the rational physical history and
the complete earlier holder history. -/
def bankCutStop (G : (ℚ≥0→ℂ)→Curve) (s : Side) (x q : ℝ) (p : Fin 2→Hist) (c : ℚ≥0→ℂ) : ℝ≥0∞ :=
  capRule bankInverseValue {p : BankMap × ℂ | bankInverseValue p∈IGBlueprint.H} bankClosingPoint
    (ENNReal.ofReal (2*q)) (wallChartAt s x (G (p 0).2)) c

theorem measurable_bankCutFamily (q : ℝ) :
    Measurable (fun z : BankMap × (ℚ≥0→ℂ)=>
      capRule bankInverseValue {p : BankMap × ℂ | bankInverseValue p∈IGBlueprint.H}
        bankClosingPoint (ENNReal.ofReal (2*q)) z.1 z.2) := by
  exact measurable_capRule (X:=BankMap) measurable_bankInverseValue measurableSet_bankInterior
    measurable_bankClosingPoint (ENNReal.ofReal (2*q))

theorem measurable_bankCutStop {G : (ℚ≥0→ℂ)→Curve} (hG : Measurable G) (s : Side) (x q : ℝ) :
    Measurable (Function.uncurry (bankCutStop G s x q)) := by
  let A := (Fin 2→Hist)×(ℚ≥0→ℂ)
  let C : A→BankMap := fun p=>wallChartAt s x (G (p.1 0).2)
  let T : A→BankMap × (ℚ≥0→ℂ) := fun p=>(C p,p.2)
  have hholder : Measurable (fun p : A=>p.1 0) :=
    (measurable_pi_apply (0:Fin 2)).comp measurable_fst
  have hcode : Measurable (fun p : A=>(p.1 0).2) := measurable_snd.comp hholder
  have hchart : Measurable C := (measurable_wallChartAt s x).comp (hG.comp hcode)
  have hT : Measurable T := hchart.prodMk measurable_snd
  change Measurable ((fun z : BankMap × (ℚ≥0→ℂ)=> capRule
      bankInverseValue {p : BankMap × ℂ | bankInverseValue p∈IGBlueprint.H}
      bankClosingPoint (ENNReal.ofReal (2*q)) z.1 z.2) ∘ T)
  exact (measurable_bankCutFamily q).comp hT

theorem isGalmarino_bankCutStop (G : (ℚ≥0→ℂ)→Curve) (s : Side) (x q : ℝ) : IsGalmarino (bankCutStop G s x q) := by
  intro p c c' he
  exact capRule_galmarino _ c c' he

/-- On the actual adjacent paths the native measurable Galmarino stop
reads precisely a live relative capacity stop; its finite-event test
is exactly the relative capacity lifetime test. -/
theorem bankCutStop_actual {G : (ℚ≥0→ℂ)→Curve}
    (hG : ∀ (R : ℝ≥0→ℂ) (hR : IsProperCurve R),G (pathCoord R)=completedTrace R ⊤)
    {L R : ℝ≥0→ℂ} (hL : IsProperCurve L) (hR : IsProperCurve R) (hNo : Sec7.Lemma71I.NoCommonArc L R)
    {c y : Curve} (hc : c.Simple ∧ halfChord c) (hcL : c=completedTrace L ⊤) (hyR : y=completedTrace R ⊤)
    {p : Pocket} {s : Side} {x : ℝ} (hx : x∈s.ray) (hp : N9_8.ispec c x p) (hPaste : Pasted c y p.side)
    (hthin : N5_3.SideThin p.side y) :
    let Γ := fun u : ℝ=>properParam (p.branch y) u.toNNReal
    let stop := fun q : ℝ=>bankCutStop G s x q (fun i=>if i=0 then (⊤,pathCoord L) else (0,0)) (pathCoord R)
    ∃ κ : ℝ→ℝ,IsVisitClock p.dom (fun z=>value (InverseOn p.chart (closure half) (pt z))) R Γ κ ∧
      ∀ q : ℝ,0<q → (stop q<⊤ ↔ ENNReal.ofReal q<capLife Γ) ∧
        (ENNReal.ofReal q<capLife Γ → stop q=ENNReal.ofReal (κ (capInv Γ q))) := by
  dsimp only
  obtain ⟨κ,hκ,hD1,hD2⟩ := actual_branch_visit_end hL hR hNo hc hcL hyR hp.1 hPaste hthin
  have hfollow := hPaste.2.2.2.1 p hp.1 rfl
  obtain ⟨hBs,hB0,hB1,hBsub,-⟩ := N6_6Branch.branch_geometry hp.1 hPaste.2.1 hfollow
  have hSeg := isSegCurve_of_properParam ⟨hBs,hB0,hB1,hBsub⟩
    (branch_real_time_interior_empty hL hR hNo hc hPaste.2.1 hcL hyR hp.1 hfollow hthin)
  have hchart := wallChartAt_spec hx hp
  have hm (z : ℂ) := bankInverseValue_actual hp.1 hchart z
  have hY := bankClosingPoint_eq (p:=p) hchart
  refine ⟨κ,hκ,fun q hq=>?_⟩
  unfold bankCutStop
  simp only [↓reduceIte,hG L hL,←hcL]
  have hD1' : ∀ u,0≤u → EndOK (bankClosingPoint (wallChartAt s x c)) (ENNReal.ofReal (κ u)) (pathCoord R) := by rw [hY]; exact hD1
  have hD2' : ∀ T : ℝ≥0,EndOK (bankClosingPoint (wallChartAt s x c)) T (pathCoord R) →
      ∃ U,∀ u,0≤u→ κ u≤T→u≤U := by rw [hY]; exact hD2
  have hM : ∀ z,(wallChartAt s x c,z)∈{p : BankMap × ℂ | bankInverseValue p∈IGBlueprint.H} ↔ z∈p.dom := fun z=>(hm z).1
  have heq := capRule_eq_visitClock (Y:=bankClosingPoint) hM (fun z hz=>(hm z).2 hz) p.dom.isOpen
    (continuousOn_pocket_inverse hp.1) hR.1 hSeg hκ hD1' hq
  exact ⟨⟨lt_capLife_of_capRule_lt_top (Y:=bankClosingPoint) hM (fun z hz=>(hm z).2 hz)
    (continuousOn_pocket_inverse hp.1) hSeg hκ hD2',fun h=>by rw [heq h]; exact ENNReal.ofReal_lt_top⟩,heq⟩

end IGBlueprint.Lib.N3_2
