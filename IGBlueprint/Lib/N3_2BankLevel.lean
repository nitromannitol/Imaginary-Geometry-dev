import IGBlueprint.Lib.N3_2VisitPhysical
import IGBlueprint.Lib.N3_2BankDomain
import IGBlueprint.Lib.N3_2HistoryCurve

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N3_2
open IGBlueprint InteractingSLE InteractingSLE.Supp9B N5_3
open InteractingSLE.Sec7.Lemma71C InteractingSLE.Sec7.Lemma71I Sec6
attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable PathMeasurable.sph_borel

/-- The actual normalized branch is a segment curve in the native
relative-capacity machinery. -/
theorem isSegCurve_of_properParam {c : Curve} (hc : c.Simple ∧ halfChord c)
    (hReal : interior {u∈Ici (0:ℝ) | 0<u ∧ (properParam c u.toNNReal).im=0}=∅) :
    IsSegCurve (fun u : ℝ=>properParam c u.toNNReal) := by
  obtain ⟨hp,h0⟩ := properParam_proper hc
  refine ⟨(hp.1.comp continuous_real_toNNReal).continuousOn,?_,?_,?_,?_,hReal⟩
  · intro s hs t ht he
    have h := hp.2.1 he
    have h' := congrArg ((↑) : ℝ≥0→ℝ) h
    simpa only [Real.coe_toNNReal _ hs,Real.coe_toNNReal _ ht] using h'
  · intro t ht
    exact hp.2.2.1 _
  · simpa using h0
  · exact hp.2.2.2.comp tendsto_real_toNNReal_atTop

/-- The inverse chart of a pocket is continuous in complex coordinates
on the physical open pocket. -/
theorem continuousOn_pocket_inverse {c : Curve} {p : Pocket} (hp : p.ofChord c) :
    ContinuousOn (fun z : ℂ=>value (InverseOn p.chart (closure half) (pt z))) p.dom := by
  have hpt : MapsTo pt p.dom (closure (onSphere p.dom)) := fun z hz=>subset_closure ⟨z,hz,rfl⟩
  have h : ContinuousOn (fun z : ℂ=>InverseOn p.chart (closure half) (pt z)) p.dom :=
    (N6_6Branch.inverse_continuous hp).comp N1_1.continuous_pt.continuousOn hpt
  have hmap : MapsTo (fun z : ℂ=>InverseOn p.chart (closure half) (pt z)) p.dom ({pole}ᶜ) := by
    intro z hz
    have hm : pt z∈onSphere p.dom := ⟨z,hz,rfl⟩
    rw [←N9_8.image_half hp] at hm
    obtain ⟨u,hu,he⟩ := hm
    change InverseOn p.chart (closure half) (pt z)∈{pole}ᶜ
    rw [←he,N6_6Branch.inverse_at hp (subset_closure hu)]
    change u≠pole
    intro heq
    exact N17_2Comp.pole_not_mem_half (heq ▸ hu)
  exact (show ContinuousOn value ({pole}ᶜ) from fun z hz=>(N4_5.continuousAt_value hz).continuousWithinAt).comp h hmap

/-- The native capacity level rule is Borel and Galmarino on the full
physical path code, with the complete holder as the earlier parameter. -/
def bankLevelStop (G : (ℚ≥0→ℂ)→Curve) (s : Side) (x q : ℝ)
    (p : Fin 2→Hist) (c : ℚ≥0→ℂ) : ℝ≥0∞ :=
  levelRule (capFamily bankInverseValue {p : BankMap × ℂ  | bankInverseValue p∈IGBlueprint.H})
    (ENNReal.ofReal (2*q)) (wallChartAt s x (G (p 0).2)) c

theorem measurable_bankLevelFamily (q : ℝ) :
    Measurable (fun z : BankMap × (ℚ≥0→ℂ)=>
      levelRule (capFamily bankInverseValue {p : BankMap × ℂ | bankInverseValue p∈IGBlueprint.H})
        (ENNReal.ofReal (2*q)) z.1 z.2) := by
  apply measurable_levelRule (X:=BankMap) (E:=ℂ)
  intro r
  exact measurable_capFamily measurable_bankInverseValue measurableSet_bankInterior r

theorem measurable_bankLevelStop {G : (ℚ≥0→ℂ)→Curve} (hG : Measurable G) (s : Side) (x q : ℝ) :
    Measurable (Function.uncurry (bankLevelStop G s x q)) := by
  let A := (Fin 2→Hist)×(ℚ≥0→ℂ)
  let C : A→BankMap := fun p=>wallChartAt s x (G (p.1 0).2)
  let T : A→BankMap × (ℚ≥0→ℂ) := fun p=>(C p,p.2)
  have hholder : Measurable (fun p : A=>p.1 0) :=
    (measurable_pi_apply (0:Fin 2)).comp measurable_fst
  have hcode : Measurable (fun p : A=>(p.1 0).2) := measurable_snd.comp hholder
  have hchart : Measurable C := (measurable_wallChartAt s x).comp (hG.comp hcode)
  have hT : Measurable T := hchart.prodMk measurable_snd
  change Measurable ((fun z : BankMap × (ℚ≥0→ℂ)=> levelRule
      (capFamily bankInverseValue {p : BankMap × ℂ | bankInverseValue p∈IGBlueprint.H})
      (ENNReal.ofReal (2*q)) z.1 z.2) ∘ T)
  exact (measurable_bankLevelFamily q).comp hT

theorem isGalmarino_bankLevelStop (G : (ℚ≥0→ℂ)→Curve) (s : Side) (x q : ℝ) :
    IsGalmarino (bankLevelStop G s x q) := by
  intro p c c' he
  exact levelRule_galmarino (capFamily_local bankInverseValue _) _ c c' he

/-- At every strictly live positive relative capacity, the Borel rule
on the two complete physical histories equals the actual relative
visit's physical clock. -/
theorem bankLevelStop_actual {G : (ℚ≥0→ℂ)→Curve}
    (hG : ∀ (R : ℝ≥0→ℂ) (hR : IsProperCurve R),G (pathCoord R)=completedTrace R ⊤)
    {L R : ℝ≥0→ℂ} (hL : IsProperCurve L) (hR : IsProperCurve R) (hNo : Sec7.Lemma71I.NoCommonArc L R)
    {c y : Curve} (hc : c.Simple ∧ halfChord c) (hcL : c=completedTrace L ⊤) (hyR : y=completedTrace R ⊤)
    {p : Pocket} {s : Side} {x : ℝ} (hx : x∈s.ray) (hp : N9_8.ispec c x p) (hPaste : Pasted c y p.side)
    (hthin : N5_3.SideThin p.side y) :
    ∃ κ : ℝ→ℝ,Sec7.Lemma71L.IsVisitClock p.dom (fun z=>value (InverseOn p.chart (closure half) (pt z))) R
      (fun u=>properParam (p.branch y) u.toNNReal) κ ∧
      ∀ q : ℝ,0<q → ENNReal.ofReal q<capLife (fun u=>properParam (p.branch y) u.toNNReal) →
        bankLevelStop G s x q (fun i=>if i=0 then (⊤,pathCoord L) else (0,0)) (pathCoord R)=
          ENNReal.ofReal (κ (capInv (fun u=>properParam (p.branch y) u.toNNReal) q)) := by
  obtain ⟨κ,hκ⟩ := actual_branch_visit_clock hL hR hNo hc hcL hyR hp.1 hPaste hthin
  have hfollow := hPaste.2.2.2.1 p hp.1 rfl
  obtain ⟨hBs,hB0,hB1,hBsub,-⟩ := N6_6Branch.branch_geometry hp.1 hPaste.2.1 hfollow
  have hSeg := isSegCurve_of_properParam ⟨hBs,hB0,hB1,hBsub⟩
    (branch_real_time_interior_empty hL hR hNo hc hPaste.2.1 hcL hyR hp.1 hfollow hthin)
  have hchart := wallChartAt_spec hx hp
  have hm (z : ℂ) := bankInverseValue_actual hp.1 hchart z
  refine ⟨κ,hκ,fun q hq hqL=>?_⟩
  unfold bankLevelStop
  simp only [↓reduceIte,hG L hL,←hcL]
  obtain ⟨hκc,hκm,hκ0,hlim,hcov,hdense⟩ := hκ
  exact Sec7.Lemma71Pin.levelRule_capFamily_eq (fun z=>(hm z).1) (fun z hz=>(hm z).2 hz) p.dom.isOpen
    (continuousOn_pocket_inverse hp.1) hR.1 hSeg hκc hκm hκ0 hlim hcov hdense hq hqL

end IGBlueprint.Lib.N3_2
