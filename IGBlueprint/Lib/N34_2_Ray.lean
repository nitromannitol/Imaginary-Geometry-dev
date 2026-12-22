import IGBlueprint.S34InwardData
import IGBlueprint.Lib.N29_1GivenBank
import IGBlueprint.Lib.N21_2AnchorRestrict
import IGBlueprint.Lib.N22_1MaxGraph
import IGBlueprint.S24Window
import IGBlueprint.S21Radial
import IGBlueprint.Lib.N20_0RecordWord
import IGBlueprint.Lib.N21_2Inward
import IGBlueprint.Lib.N1_1Cond
import IGBlueprint.Lib.N21_1PairCode
import IGBlueprint.Lib.N21_1DiskMarginal
import IGBlueprint.Lib.N21_2GivenCondDistrib
import IGBlueprint.Lib.N21_2GivenRecode
import IGBlueprint.Lib.N21_2GivenExhaust
import IGBlueprint.Lib.N21_2EntranceWindow
import IGBlueprint.Lib.N21_2WindowUnique
import IGBlueprint.Lib.N21_3Center
import IGBlueprint.Lib.N4_6FieldCompose
import IGBlueprint.Lib.N21_2PlaneCode
import IGBlueprint.Lib.N20_0TraceRead
import IGBlueprint.Lib.N21_2SequenceUnique
import IGBlueprint.Lib.N4_7Reg
import IGBlueprint.S04Path
import IGBlueprint.Lib.N21_3Third
import IGBlueprint.Lib.N2_3Restrict
import IGBlueprint.Lib.N34_2_Angles
import IGBlueprint.Lib.N34_2_Reader
import IGBlueprint.Lib.N34_2_Inverse
import IGBlueprint.Lib.N34_2_InvertedChart
import IGBlueprint.Lib.N34_2_ChartLaw
import IGBlueprint.Lib.N34_2_WholeRegular
import IGBlueprint.Lib.N34_2_EarlyKernel
import IGBlueprint.Lib.N34_2_Reciprocal
import IGBlueprint.Lib.N34_2_Tail
import IGBlueprint.Lib.N34_2_Phase
import IGBlueprint.Lib.N34_2_VisitLevels
import IGBlueprint.Lib.N34_2_SurveyProbability
import IGBlueprint.Lib.N34_2_LevelRead
import IGBlueprint.Lib.N34_2_TailRead
import IGBlueprint.Lib.N34_2_DiskKernel
import IGBlueprint.Lib.N34_2_KernelMarginal
import IGBlueprint.Lib.N34_2_KernelPaths
import IGBlueprint.Lib.N34_2_Winner
import IGBlueprint.Lib.N34_2_WinnerLimit
import IGBlueprint.Lib.N34_2_Compose
import IGBlueprint.Lib.N34_2_Rechart
import IGBlueprint.Lib.N34_2_InteriorBV
import IGBlueprint.Lib.N34_2_ItoBound
import IGBlueprint.Lib.N34_2_Occupation
import IGBlueprint.Lib.N34_2_NoEndpointDrift
import IGBlueprint.Lib.N34_2_First
import IGBlueprint.Lib.N34_2_FixedKernel

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical
namespace IGBlueprint.Lib.N34_2
open IGBlueprint IGBlueprint.Lib
variable {p : Seed} {Ω Y : Type} [MeasurableSpace Ω] [MeasurableSpace Y]

/-- Card 33: the angle paths have the entrance law. -/
theorem Angles (hp : p.good) (hK : 4 < p.q) (hr : p.P/2 ≤ p.r) (P : Measure Ω) (d : InwardSurvey p Ω Y) (hd : d.valid P) (hR : d.restarts P) :
    HasLawOn P (fun x : Ω =>
      let e := d.e x
      (fun s => -e.w s + (fracTurn (-e.w 0)+e.w 0),fun s => e.w s-e.v s)) ((entrance p).map (fun x => (x.1.U,x.1.X))) := by
  have hF := FixedKernel hp hK hr P d hd hR
  exact IGBlueprint.Lib.N34_2.angles_of_fixed p hp hK p.C P d.h hd.1 d.e (hd.2.1.mono fun _ h => h.1)
    (fun s => ⟨fun x => diskReduction p.r
        (⟨fun t => (d.e x).w (s+t) + (-fracTurn (-(d.e x).w s) - (d.e x).w s),
          fun i t => if i = 0 then (d.e x).v (s+t) + (-fracTurn (-(d.e x).w s) - (d.e x).w s) else 0,⊤⟩,
          shift ((d.e x).diskField p s (d.h x).rep) (-p.P)),
      fun x => ⟨-fracTurn (-(d.e x).w s) - (d.e x).w s, rfl⟩, hF s⟩)

/-- Card 34: the ray of the survey. -/
theorem Ray (hp : p.good) (hK : 4 < p.q) (hr : p.P/2 ≤ p.r) (P : Measure Ω) (d : InwardSurvey p Ω Y) (hd : d.valid P) (hR : d.restarts P) :
    ∃ X : Ω → PlaneRay, HasLawOn P X p.rayLaw ∧
      ∀ᵐ x ∂P, (X x).generated ∧ ((X x).U,(X x).X) = (fun x : Ω =>
      let e := d.e x
      (fun s => -e.w s + (fracTurn (-e.w 0)+e.w 0),fun s => e.w s-e.v s)) x := by
  have hA := Angles hp hK hr P d hd hR
  have hE : IsEntrance p (entrance p) := Classical.epsilon_spec (n21_2 p hp).2
  let F : Ω → (ℝ → ℝ) × (ℝ → ℝ) := fun x =>
    (fun s => -(d.e x).w s + (fracTurn (-(d.e x).w 0)+(d.e x).w 0),
      fun s => (d.e x).w s-(d.e x).v s)
  change HasLawOn P F ((entrance p).map (fun x => (x.1.U,x.1.X))) at hA
  change ∃ X : Ω → PlaneRay, HasLawOn P X p.rayLaw ∧
    ∀ᵐ x ∂P, (X x).generated ∧ ((X x).U,(X x).X) = F x
  let rd : (ℝ → ℝ) × (ℝ → ℝ) → PlaneRay := fun g => Lib.N21_2.decodePlane
    (Lib.N21_2.encodeRealPath g.1, Lib.N21_2.encodeRealPath g.2,
     Lib.N21_2.encodeRealPath (fun t => (Lib.N20_0.exteriorTipM g.1 t).re),
     Lib.N21_2.encodeRealPath (fun t => (Lib.N20_0.exteriorTipM g.1 t).im))
  have htip : Measurable (fun g : (ℝ → ℝ) × (ℝ → ℝ) => fun t => Lib.N20_0.exteriorTipM g.1 t) :=
    Measurable.of_eval fun t => (Lib.N20_0.measurable_exteriorTipM t).comp measurable_fst
  have hre : Measurable (fun g : (ℝ → ℝ) × (ℝ → ℝ) => fun t => (Lib.N20_0.exteriorTipM g.1 t).re) :=
    Measurable.of_eval fun t =>
      Complex.measurable_re.comp ((measurable_pi_apply t).comp htip)
  have him : Measurable (fun g : (ℝ → ℝ) × (ℝ → ℝ) => fun t => (Lib.N20_0.exteriorTipM g.1 t).im) :=
    Measurable.of_eval fun t =>
      Complex.measurable_im.comp ((measurable_pi_apply t).comp htip)
  have hrd : Measurable rd :=
    Lib.N21_2.measurable_decodePlane.comp
      ((Lib.N21_2.measurable_encodeRealPath.comp measurable_fst).prodMk
        ((Lib.N21_2.measurable_encodeRealPath.comp measurable_snd).prodMk
          ((Lib.N21_2.measurable_encodeRealPath.comp hre).prodMk
            (Lib.N21_2.measurable_encodeRealPath.comp him))))
  have hUX : Measurable (fun r : PlanePair p => (r.1.U, r.1.X)) :=
    (Lib.N20_0.measurable_planeU.comp measurable_fst).prodMk
      (Lib.N20_0.measurable_planeX.comp measurable_fst)
  have hray : ∀ᵐ e ∂p.rayLaw, e.generated ∧ Continuous e.X := by
    filter_upwards [(Lib.N21_3.rayLaw_planeLaw p hp).2.1] with e he
    exact ⟨he.1, he.2.1⟩
  have hid : (rd ∘ fun r : PlanePair p => (r.1.U, r.1.X)) =ᵐ[entrance p] Prod.fst := by
    have := ae_of_ae_map (μ := entrance p) measurable_fst.aemeasurable (hE.1.1.symm ▸ hray)
    filter_upwards [this] with r h
    have hc := Lib.N20_0.continuous_of_generated h.1
    have htipr : Lib.N20_0.exteriorTipM r.1.U = r.1.η := Lib.N20_0.exteriorTipM_eq_generated h.1
    have hpc : r.1 ∈ Lib.N20_0.planeCont := ⟨⟨hc.1, hc.2⟩, h.2⟩
    change rd (r.1.U, r.1.X) = r.1
    refine Eq.trans ?_ (Lib.N21_2.decodePlane_encode hpc)
    simp only [rd, Lib.N21_2.encodePlane, htipr]
  have hX : HasLawOn P (rd ∘ F) p.rayLaw := by
    refine ⟨hrd.comp_aemeasurable hA.1, ?_⟩
    rw [← AEMeasurable.map_map_of_aemeasurable hrd.aemeasurable hA.1, hA.2,
      Measure.map_map hrd hUX, Measure.map_congr hid]
    exact hE.1.1
  have hcont : ∀ᵐ x ∂P, Continuous (F x).1 ∧ Continuous (F x).2 := by
    filter_upwards [hd.2.1] with x hx
    have hw : Continuous (d.e x).w := continuousOn_univ.1 hx.1.2.1.1
    have hv : Continuous (d.e x).v := continuousOn_univ.1 hx.1.2.1.2.1
    exact ⟨hw.neg.add continuous_const, hw.sub hv⟩
  refine ⟨rd ∘ F, hX, ?_⟩
  have hgen : ∀ᵐ x ∂P, ((rd ∘ F) x).generated := by
    have := ae_of_ae_map (μ := P) hX.1 (hX.2.symm ▸ hray)
    filter_upwards [this] with x h
    exact h.1
  filter_upwards [hgen, hcont] with x h1 h2
  refine ⟨h1, Prod.ext ?_ ?_⟩
  · exact Lib.N21_2.decodeRealPath_encode h2.1
  · exact Lib.N21_2.decodeRealPath_encode h2.2

end IGBlueprint.Lib.N34_2
