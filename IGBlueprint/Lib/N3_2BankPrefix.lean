import IGBlueprint.Lib.N3_2StoppedHolder
import IGBlueprint.Lib.N3_2PrefixVisit

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N3_2
open IGBlueprint InteractingSLE InteractingSLE.Supp9B N5_3 Sec6
open Sec7.Lemma71C Sec7.Lemma71I Sec7.Lemma71L
open InteractingSLE.Restart.DomainMarkov

/-- The two retained histories, with a dummy slot for the native
three-curve prefix reader. -/
def bankPrefixChart (G : (ℚ≥0→ℂ)→Curve) (s : Side) (x : ℝ) (p : Hist × Hist) : BankMap :=
  wallChartAt s x (G p.1.2)

def bankPrefixSet (G : (ℚ≥0→ℂ)→Curve) (s : Side) (x : ℝ) (r : ℝ≥0) (Q : Set ℂ) :
    Set (Fin 2→Hist) :=
  (fun p=>( (p 0,(0,0)),p 1)) ⁻¹'
    prefixSet (fun z=>bankInverseValue (bankPrefixChart G s x z.1,z.2))
      {z | bankInverseValue (bankPrefixChart G s x z.1,z.2)∈IGBlueprint.H}
      (bankClosingPoint ∘ bankPrefixChart G s x) r Q

theorem measurableSet_bankPrefixSet {G : (ℚ≥0→ℂ)→Curve} (hG : Measurable G)
    (s : Side) (x : ℝ) (r : ℝ≥0) (Q : Set ℂ) : MeasurableSet (bankPrefixSet G s x r Q) := by
  have hm₀ : Measurable (bankPrefixChart G s x) := (measurable_wallChartAt s x).comp (hG.comp (measurable_snd.comp measurable_fst))
  have hm : Measurable (fun z : (Hist × Hist) × ℂ=>bankInverseValue (bankPrefixChart G s x z.1,z.2)) :=
    measurable_bankInverseValue.comp ((hm₀.comp measurable_fst).prodMk measurable_snd)
  have hY := measurable_bankClosingPoint.comp hm₀
  have hP := measurableSet_prefixSet hm (hm N1_1.isOpen_H.measurableSet) hY r Q
  exact hP.preimage (((measurable_pi_apply (0:Fin 2)).prodMk measurable_const).prodMk (measurable_pi_apply (1:Fin 2)))

/-- The actual normalized branch's prefix event is read exactly from
the stopped physical histories of the holder and neighboring curve. -/
theorem actual_bank_prefix_event {G : (ℚ≥0→ℂ)→Curve}
    (hG : ∀ (R : ℝ≥0→ℂ) (hR : IsProperCurve R),G (pathCoord R)=completedTrace R ⊤)
    {L R : ℝ≥0→ℂ} (hL : IsProperCurve L) (hR : IsProperCurve R) (hNo : Sec7.Lemma71I.NoCommonArc L R)
    {c y : Curve} (hc : c.Simple ∧ halfChord c) (hcL : c=completedTrace L ⊤) (hyR : y=completedTrace R ⊤)
    {p : Pocket} {s : Side} {x : ℝ} (hx : x∈s.ray) (hp : N9_8.ispec c x p) (hPaste : Pasted c y p.side)
    (hthin : N5_3.SideThin p.side y) {r t : ℝ≥0} (hr : 0<r) (hrt : r≤t) {Q : Set ℂ}
    (hQ : IsCompact Q) (hQne : Q.Nonempty) :
    let Γ := fun u : ℝ=>properParam (p.branch y) u.toNNReal
    let T := bankCutStop G s x t (fun i=>if i=0 then (⊤,pathCoord L) else (0,0)) (pathCoord R)
    ((r:ℝ≥0∞)<capLife Γ ∧ (Q∩Γ '' Icc 0 (capInv Γ r)).Nonempty) ↔
      (fun i : Fin 2=>if i=0 then (⊤,pathCoord L) else histOf (pathCoord R) T)∈bankPrefixSet G s x r Q := by
  dsimp only
  obtain ⟨κ,hκ,hD1,hD2⟩ := actual_branch_visit_end hL hR hNo hc hcL hyR hp.1 hPaste hthin
  have hf := hPaste.2.2.2.1 p hp.1 rfl
  obtain ⟨hBs,hB0,hB1,hBsub,-⟩ := N6_6Branch.branch_geometry hp.1 hPaste.2.1 hf
  have hSeg := isSegCurve_of_properParam ⟨hBs,hB0,hB1,hBsub⟩
    (branch_real_time_interior_empty hL hR hNo hc hPaste.2.1 hcL hyR hp.1 hf hthin)
  have hchart := wallChartAt_spec hx hp
  let data : Hist × Hist := ((⊤,pathCoord L),(0,0))
  let GG : (Hist × Hist) × ℂ→ℂ := fun z=>bankInverseValue (bankPrefixChart G s x z.1,z.2)
  let M : Set ((Hist × Hist) × ℂ) := {z | GG z∈IGBlueprint.H}
  let Y := bankClosingPoint ∘ bankPrefixChart G s x
  have hbc : bankPrefixChart G s x data=wallChartAt s x c := by simp [bankPrefixChart,data,hG L hL,←hcL]
  have hm (z : ℂ) : (data,z)∈M ↔ z∈p.dom := by
    change bankInverseValue (bankPrefixChart G s x data,z)∈IGBlueprint.H ↔ _
    rw [hbc]; exact (bankInverseValue_actual hp.1 hchart z).1
  have he (z : ℂ) (hz : z∈p.dom) : GG (data,z)=value (InverseOn p.chart (closure half) (pt z)) := by
    change bankInverseValue (bankPrefixChart G s x data,z)=_
    rw [hbc]; exact (bankInverseValue_actual hp.1 hchart z).2 hz
  have hY : Y data=N4_5.cS 0 p.exit := by change bankClosingPoint (bankPrefixChart G s x data)=_; rw [hbc]; exact bankClosingPoint_eq hchart
  have hD1' : ∀ u,0≤u→EndOK (Y data) (ENNReal.ofReal (κ u)) (pathCoord R) := by rw [hY]; exact hD1
  have hD2' : ∀ T : ℝ≥0,EndOK (Y data) T (pathCoord R)→∃ U,∀ u,0≤u→κ u≤T→u≤U := by rw [hY]; exact hD2
  have H := prefixSet_of_visit hm he p.dom.isOpen (continuousOn_pocket_inverse hp.1) hR.1 hSeg hκ hD1' hD2' hr hrt hQ hQne
  exact H

end IGBlueprint.Lib.N3_2
