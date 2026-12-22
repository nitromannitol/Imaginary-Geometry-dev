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

/-- Card 36: the joint law of the ray and a chart. -/
theorem ChartLaw (hp : p.good) (hK : 4 < p.q) (hr : p.P/2 ≤ p.r) (P : Measure Ω) (d : InwardSurvey p Ω Y) (hd : d.valid P) (hR : d.restarts P) (X : Ω → PlaneRay) (hx : HasLawOn P X p.rayLaw)
    (ha : ∀ᵐ x ∂P, (X x).generated ∧ ((X x).U,(X x).X) = (fun x : Ω =>
      let e := d.e x
      (fun s => -e.w s + (fracTurn (-e.w 0)+e.w 0),fun s => e.w s-e.v s)) x) (s : ℝ) :
    HasLawOn P (fun x => (X x, reduceField p.r (restrictField punctured
        (shift ((d.e x).diskField p s (d.h x).rep) (-p.P)))))
      ((entrance p).map (fun x => (x.1,x.1.rechart p s x.2))) := by
  exact IGBlueprint.Lib.N34_2.chart_law_of_fixed hp hK P d hd (FixedKernel hp hK hr P d hd hR) X hx ha s

/-- Card 38: the window law. -/
theorem Window (hp : p.good) (hK : 4 < p.q) (hr : p.P/2 ≤ p.r) (P : Measure Ω) (d : InwardSurvey p Ω Y) (hd : d.valid P) (hR : d.restarts P) (X : Ω → PlaneRay) (hx : HasLawOn P X p.rayLaw)
    (ha : ∀ᵐ x ∂P, (X x).generated ∧ ((X x).U,(X x).X) = (fun x : Ω =>
      let e := d.e x
      (fun s => -e.w s + (fracTurn (-e.w 0)+e.w 0),fun s => e.w s-e.v s)) x) (n : ℕ) :
    HasLawOn P (fun x => (X x, ((fun x => reduceField p.r (pullAdd deletedPlane (fun z => z⁻¹) (fun _ => p.σ*π) (-(d.h x).rep))) x).part (N21_2.entranceWindow n)))
      ((entrance p).map (fun x => (x.1,x.2.part (N21_2.entranceWindow n)))) := by
  have hC := ChartLaw hp hK hr P d hd hR X hx ha (-(n : ℝ))
  have hInv : ∀ᵐ x ∂P, (d.e x).inverts (X x) := by
    filter_upwards [ha, hd.2.1] with x hxa hch
    exact Inverse (d.e x) hch.1 (X x) hxa.1 hxa.2
  set s : ℝ := -(n : ℝ) with hs
  set V := N21_2.entranceWindow n with hVdef
  set H : Ω → ModField deletedPlane p.r := fun x =>
    reduceField p.r (pullAdd deletedPlane (fun z => z⁻¹) (fun _ => p.σ*π) (-(d.h x).rep)) with hH
  set R : PlaneRay × ModField punctured p.r → ModField V p.r := fun x =>
    reduceField p.r (pullAdd V (x.1.jCoord s) (x.1.chartTerm p s) x.2.rep) with hRd
  have hPL := N21_3.rayLaw_planeLaw p hp
  haveI := hPL.1
  have hI : IsEntrance p (entrance p) := Classical.epsilon_spec (n21_2 p hp).2
  have hfst : (entrance p).map Prod.fst = p.rayLaw := hI.1.1
  have hgen : ∀ᵐ x ∂entrance p, x.1.generated := by
    have h : ∀ᵐ e ∂(entrance p).map Prod.fst, e.generated := by rw [hfst]; exact hPL.2.1.mono fun _ h => h.1
    exact ae_of_ae_map measurable_fst.aemeasurable h
  have hVgen : ∀ e : PlaneRay, e.generated → points V ⊆ e.exterior s := fun e he =>
    N21_2.entranceWindow_subset_exterior he n
  set Φ : PlanePair p → PlaneRay × ModField punctured p.r := fun x => (x.1, x.1.rechart p s x.2)
    with hΦ
  set Y : Ω → PlaneRay × ModField punctured p.r := fun x => (X x, reduceField p.r
    (restrictField punctured (shift ((d.e x).diskField p s (d.h x).rep) (-p.P)))) with hY
  have hYm : AEMeasurable Y P := hC.1
  have hYlaw : P.map Y = (entrance p).map Φ := hC.2
  have hQfst : ((entrance p).map Φ).map Prod.fst = p.rayLaw := by
    rw [← hYlaw, AEMeasurable.map_map_of_aemeasurable measurable_fst.aemeasurable hYm]
    exact hx.2
  have hΦm : AEMeasurable Φ (entrance p) := by
    have hfst' : (entrance p).map Prod.fst = p.rayLaw := hfst
    exact IGBlueprint.Lib.N34_2.aemeasurable_rechart hp hfst' s
  have hRm : AEMeasurable (fun y : PlaneRay × ModField punctured p.r => (y.1, R y))
      ((entrance p).map Φ) :=
    measurable_fst.aemeasurable.prodMk
      (IGBlueprint.Lib.N34_2.aemeasurable_reader hp hQfst s V hVgen)
  have hRm' : AEMeasurable (fun y : PlaneRay × ModField punctured p.r => (y.1, R y)) (P.map Y) := by
    rw [hYlaw]; exact hRm
  have hdel : points V ⊆ points deletedPlane := by
    intro z hz
    rw [IGBlueprint.Lib.N34_2.points_deleted]
    intro h0
    have h1 : (5 : ℝ) * Real.exp (-(n : ℝ)) < ‖z‖ := hz
    rw [show z = 0 from h0, norm_zero] at h1
    exact absurd h1 (not_lt.2 (by positivity))
  have hP : (fun x => R (Y x)) =ᵐ[P] fun x => (H x).part V := by
    filter_upwards [ha, hInv, hd.2.1] with x hxa hi hch
    have h37 := InvertedChart p hp (d.e x) hch.1 (X x) hxa.1 hi s (d.h x)
    change reduceField p.r (pullAdd V ((X x).jCoord s) ((X x).chartTerm p s) (Y x).2.rep) = _
    rw [show (Y x).2 = (H x).inChart punctured (localCoord ((X x).inv s))
      (fun z => -(X x).chartTerm p s (localCoord ((X x).inv s) z)) from h37.symm]
    exact IGBlueprint.Lib.N34_2.reader_inChart (N21_2.seed_r_pos hp) hxa.1 s
      (U := deletedPlane) (V := V)
      (IGBlueprint.Lib.N34_2.ray_disk_facts hxa.1 p s).2.2.2.1 hdel (hVgen _ hxa.1)
      ⟨1, by rw [IGBlueprint.Lib.N34_2.points_deleted]; exact one_ne_zero⟩ (H x)
  have hE : (fun x => R (Φ x)) =ᵐ[entrance p] fun x => x.2.part V := by
    filter_upwards [hgen] with x hxg
    exact IGBlueprint.Lib.N34_2.reader_inChart (N21_2.seed_r_pos hp) hxg s (U := ⊤) (V := V)
      (fun _ _ => trivial) le_top (hVgen _ hxg) ⟨0, trivial⟩ x.2
  have hXY : (fun x => (X x, (H x).part V)) =ᵐ[P] (fun y => (y.1, R y)) ∘ Y := by
    filter_upwards [hP] with x hx
    exact Prod.ext rfl hx.symm
  refine ⟨(hRm'.comp_aemeasurable hYm).congr hXY.symm, ?_⟩
  change P.map (fun x => (X x, (H x).part V)) = (entrance p).map (fun x => (x.1, x.2.part V))
  rw [Measure.map_congr hXY, ← AEMeasurable.map_map_of_aemeasurable hRm' hYm, hYlaw,
    AEMeasurable.map_map_of_aemeasurable hRm hΦm]
  refine Measure.map_congr ?_
  filter_upwards [hE] with x hx
  exact Prod.ext rfl hx

end IGBlueprint.Lib.N34_2
