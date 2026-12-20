import IGBlueprint.Lib.N62_4NormCoupling
import IGBlueprint.Lib.N6_3Init
import IGBlueprint.Lib.N4_1Meas

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal
namespace IGBlueprint.Lib.N62_4
open InteractingSLE StageLaw PathMeasurable

/-- Project the actual joint curve/field law after transporting the force
labels. Freezing the new force coordinates preserves the original driver,
lifetime and generating trace, so the raw physical curve is unchanged. -/
theorem pathOf_drop {k : ℝ} (hk : 0<k) {w : Word} (hw : w.ordered)
    {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 mΩ} {X : Ω → Stage} {h : Ω → HField}
    {VL : Fin w.left.length → ℝ≥0 → Ω → ℝ} {VR : Fin w.right.length → ℝ≥0 → Ω → ℝ}
    {B : ℝ≥0 → Ω → ℝ}
    (hC : IsOptionalHullCoupling k w.xL w.xR w.ρL w.ρR P F (fun t ω=>(X ω).W t) VL VR B (fun ω=>(X ω).life) h)
    (hXm : Measurable X) (hgen : ∀ᵐ ω ∂P,(X ω).generated) : PathOf k w P h (fun ω=>(X ω).path) := by
  classical
  let D : Ω → Drive := driveOf w (fun t ω=>(X ω).W t) VL VR (fun ω=>(X ω).life)
  let Y : Ω → Stage := fun ω=>{toDrive := D ω,η := (X ω).η}
  have hE := hC.1
  have hDm : Measurable D := measurable_driveOf hE.2.1 hE.2.2.1 hE.2.2.2.1
  have hS : Measurable (fun a : Stage => (a.toDrive,a.η,decide (Continuous a.η))) := comap_measurable _
  have mη : Measurable fun ω => (X ω).η := (measurable_fst.comp (measurable_snd.comp hS)).comp hXm
  have mdη : Measurable fun ω => decide (Continuous (X ω).η) :=
    (measurable_snd.comp (measurable_snd.comp hS)).comp hXm
  have hYm : Measurable Y := by
    refine StageLaw.measurable_of_comap ?_
    exact hDm.prodMk (mη.prodMk mdη)
  obtain ⟨hEv,hfr⟩ := evolves_driveOf hk hE
  have hgood : ∀ᵐ ω ∂P, StageLaw.Good k w (fun t=>B t ω) (X ω).life (fun t=>(X ω).W t)
      (fun i t=>VL i t ω) (fun j t=>VR j t ω) := by
    filter_upwards [hE.2.2.2.2,IsIntegratedSLEEvolution.ae_tendsto_threshold hE hk] with ω hp hl
    exact mkDrive_good hp fun x hx hT => by
      obtain ⟨a,b,c,hh,-⟩ := hl x hx hT
      exact ⟨a,b,c,hh⟩
  have hC' : IsOptionalHullCoupling k w.xL w.xR w.ρL w.ρR P (usualAugmentation F P)
      (fun t ω=>(Y ω).W t) (fun i t ω=>(Y ω).toDrive.left w i t)
      (fun j t ω=>(Y ω).toDrive.right w j t) B (fun ω=>(Y ω).life) h := by
    refine N2_3.isOptionalHullCoupling_congr hC hEv.2 (N2_3.isMeasurableKilledDriving_of (w := w) hDm) ?_
    filter_upwards [hgood] with ω hω
    exact ⟨rfl,fun t ht=>hω.2.2 t ht⟩
  have hYgen : ∀ᵐ ω ∂P,(Y ω).generated := by
    filter_upwards [hgen,hgood] with ω h₁ h₂
    obtain ⟨g1,g2,g3,g4⟩ := h₁
    exact ⟨Sec7.IsGeneratingTrace.congr_lt g1 fun t ht=>(h₂.2.2 t ht).1,g2,g3,g4⟩
  have hYlaw : IsCoupledLaw k w (P.map fun ω=>(Y ω,h ω)) :=
    ⟨⟨Ω,mΩ,P⟩,Y,h,⟨hYm,⟨usualAugmentation F P,B,inferInstance,hC',hYgen.mono fun ω hω=>hω.1⟩,
      by filter_upwards [hfr,hYgen] with ω h₁ h₂ using ⟨h₁,h₂⟩⟩,
      (hYm.prodMk hC.2.1).aemeasurable,rfl⟩
  have hEq := N2_3.isCoupledLaw_unique hk hw hYlaw (N4_1.coupled_spec hk hw)
  let Φ : Stage × HField → Curve × HField := fun p=>(Curve.ofRaw (raw p.1),p.2)
  have hΦ : Measurable Φ := (measurable_path'.comp measurable_fst).prodMk measurable_snd
  have hpaired : paired k w=(coupled k w).map Φ := by
    unfold paired
    apply Measure.map_congr
    filter_upwards [N4_1.ae_good2 hk hw] with p hp
    exact Prod.ext (path_eq_raw hp.1) rfl
  unfold PathOf HasLawOn
  rw [hpaired,←hEq,Measure.map_map hΦ (hYm.prodMk hC.2.1)]
  refine ⟨((measurable_path'.comp hXm).prodMk hC.2.1).aemeasurable.congr ?_,?_⟩
  · filter_upwards [hgen] with ω hg
    exact Prod.ext (path_eq_raw (good_of_generated hg)).symm rfl
  · apply Measure.map_congr
    filter_upwards [hgen] with ω hg
    exact Prod.ext (path_eq_raw (good_of_generated hg)) rfl

end IGBlueprint.Lib.N62_4
