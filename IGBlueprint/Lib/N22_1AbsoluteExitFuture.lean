import IGBlueprint.Lib.N22_1CanonicalGapVersion
import IGBlueprint.Lib.N22_1CompletedCenterRead
import IGBlueprint.Lib.N22_1RandomFutureCPath
import IGBlueprint.Lib.N22_1AbsoluteExitLaw

set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Real Classical
namespace IGBlueprint.Lib.N22_1
open IGBlueprint IGBlueprint.Lib N20_0 N21_3 OneRad OneLaw RadTransfer RMk QuantumZipper.RS

attribute [local irreducible] gapPath

/-- The independent future of the bilateral sample at the actual exit
has the canonical gap certificate for the actual exit angle. -/
theorem absolute_exit_future {p : Seed} (hp : p.good) {V : Window}
    {J : Measure (PlaneRay×PlaneField)} (hJ : AbsoluteExitLaw p V J)
    {ν : Measure (CPath×CPath)} [IsProbabilityMeasure ν]
    (hν : ∀ n,IsBrownianReal (entranceIncrement bilateralNoise n) ν) :
    ∃ H : ((PlaneRay×PlaneField)×(CPath×CPath))→CPath,Measurable H ∧
      (∀ z u,canonBM0 u (H z)=entranceFuture bilateralNoise ((planeContinuous z.1.1).exitTime V) u z.2) ∧
      ∀ᵐ z∂J.prod ν,((planeContinuous z.1.1).X ((planeContinuous z.1.1).exitTime V),H z)
        ∈canonicalGapEvent p.q p.ρ p.μ := by
  letI := hJ.1
  let R (x : PlaneRay×PlaneField) := planeContinuous x.1
  have hR : Measurable R := measurable_planeContinuous.comp measurable_fst
  let T (x : PlaneRay×PlaneField) := (R x).exitTime V
  have hT : Measurable T := (measurable_exitTime_version V).comp measurable_fst
  let Z (x : PlaneRay×PlaneField) := (R x).X (T x)
  have hZ : Measurable Z := (measurable_planeEval hR (fun _=>planeContinuous_cont _) hT).2.1
  obtain ⟨W,hW,H,hH,hWB,hHread,hPair⟩ := random_future_cpath (P:=J) (Q:=ν)
    measurable_bilateralNoise continuous_bilateralNoise hν hT
  letI := hW
  have hProd : (J.prod ν).map (fun z=>(Z z.1,H z))=(J.map Z).prod W := by
    have hm : Measurable (Prod.map Z id : (PlaneRay×PlaneField)×CPath→ℝ×CPath) :=
      (hZ.comp measurable_fst).prodMk measurable_snd
    have h := congrArg (fun m : Measure ((PlaneRay×PlaneField)×CPath)=>m.map (Prod.map Z id)) hPair
    rw [Measure.map_map hm (measurable_fst.prodMk hH),←Measure.map_prod_map _ _ hZ measurable_id,Measure.map_id] at h
    exact h
  have hZrange : ∀ᵐ x∂J,Z x∈Icc 0 (2*π) := by
    filter_upwards [hJ.2.1] with x hx
    simp only [Z,T,R,planeContinuous,if_pos (continuous_stopped_plane hx.1 hx.2.1)]
    simpa [fullTurn] using (hx.2.1.1.2.2.2 _ le_rfl).1
  refine ⟨H,hH,hHread,?_⟩
  have hS := measurableSet_canonicalGapEvent (μ:=p.μ) hp.1 hp.2
  apply (ae_map_iff ((hZ.comp measurable_fst).prodMk hH).aemeasurable hS).1
  change ∀ᵐ z∂(J.prod ν).map (fun z=>(Z z.1,H z)),z∈canonicalGapEvent p.q p.ρ p.μ
  rw [hProd,Measure.ae_prod_mem_iff_ae_ae_mem hS]
  filter_upwards [(ae_map_iff hZ.aemeasurable measurableSet_Icc).2 hZrange] with x hx
  filter_upwards [ae_fin_eq (q:=p.q) (μ:=p.μ) hWB measurable_canonBM0 continuous_canonBM0 hp.2 hx] with w hw
  have hh := goodGap_gapPath continuous_canonBM0 hp.2 hw.1 hw.2
  exact ⟨hw.1,fun r=>hh.2.2.2 (r:ℝ).toNNReal⟩

end IGBlueprint.Lib.N22_1
