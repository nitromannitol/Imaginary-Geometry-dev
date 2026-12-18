import IGBlueprint.Lib.N23_1Polarity
import IGBlueprint.Lib.N6_1Law
import IGBlueprint.Lib.N15_3Up
import IGBlueprint.Lib.N4_3Start
import InteractingSLE.Spec.AuditFix.MarkovZero
import InteractingSLE.Spec.Sec7.ContinuityProb2Restart

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N23_1
open IGBlueprint InteractingSLE IGBlueprint.Lib.StageLaw IGBlueprint.Lib.N61_1
attribute [local instance] PathMeasurable.sph_borel

/-- The chordal law of an integrated evolution is independent of every
real observation at initial filtration time. -/
theorem joint_initial_path_law {Ω : Type} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 mΩ} {k : ℝ} {w : Word}
    {W B : ℝ≥0 → Ω → ℝ} {VL : Fin w.left.length → ℝ≥0 → Ω → ℝ}
    {VR : Fin w.right.length → ℝ≥0 → Ω → ℝ} {ζ : Ω → ℝ≥0∞} (hk : 0 < k) (hw : w.ordered)
    (hE : IsIntegratedSLEEvolution k w.xL w.xR w.ρL w.ρR P 𝓕 W VL VR B ζ)
    {Y : Ω → ℝ} (hY : Measurable[𝓕 0] Y) :
    P.map (fun ω => (Y ω,pathOf ((driveOf w W VL VR ζ ω).killed w))) = (P.map Y).prod (chordal k w) := by
  let X := driveOf w W VL VR ζ
  let C := fun ω => pathOf ((X ω).killed w)
  have hXm : Measurable X := measurable_driveOf hE.2.1 hE.2.2.1 hE.2.2.2.1
  have hCm : Measurable C := measurable_pathOf.comp
    (N2_1.measurable_killed w hXm fun ω => continuous_driveOf ω)
  have hYm : Measurable Y := hY.mono (𝓕.le 0) le_rfl
  haveI : IsProbabilityMeasure (chordal k w) := isProbabilityMeasure_chordal hk hw
  change (P.map (fun ω => (Y ω,C ω))) = (P.map Y).prod (chordal k w)
  apply Measure.ext_prod
  intro A D hA hD
  rw [Measure.map_apply (hYm.prodMk hCm) (hA.prod hD),Measure.prod_prod,Measure.map_apply hYm hA]
  change P (Y ⁻¹' A ∩ C ⁻¹' D) = P (Y ⁻¹' A)*chordal k w D
  let S := Y ⁻¹' A
  have hS : MeasurableSet[𝓕 0] S := hY hA
  have hSm : MeasurableSet S := 𝓕.le 0 _ hS
  by_cases hS0 : P S = 0
  · rw [hS0,zero_mul]
    exact measure_mono_null inter_subset_left hS0
  · let Q := P[|S]
    haveI : IsProbabilityMeasure Q := cond_isProbabilityMeasure hS0
    have hEQ := AuditFix.Markov.isIntegratedSLEEvolution_cond hE hS hS0
    obtain ⟨hEvo,-⟩ := evolves_driveOf hk hEQ
    have hCeq : Q.map C = chordal k w := by
      rw [N6_1.chordal_eq_of_evolves hk hw hEvo,
        AEMeasurable.map_map_of_aemeasurable measurable_pathOf.aemeasurable
          (N2_1.aemeasurable_killed hk hEvo)]
      rfl
    have he : (P S)⁻¹ * P (S ∩ C ⁻¹' D) = chordal k w D := by
      rw [← cond_apply hSm P (C ⁻¹' D)]
      change Q (C ⁻¹' D) = _
      rw [← Measure.map_apply hCm hD,hCeq]
    calc
      P (S ∩ C ⁻¹' D) = P S * ((P S)⁻¹*P (S ∩ C ⁻¹' D)) := by
        rw [← mul_assoc,ENNReal.mul_inv_cancel hS0 (measure_ne_top _ _),one_mul]
      _ = P S * chordal k w D := by rw [he]

set_option maxHeartbeats 400000 in
/-- A Borel original-path event excludes any nonseed real point chosen
from the initial filtration. -/
theorem ae_initial_path_avoids {Ω : Type} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 mΩ} {k : ℝ} {w : Word}
    {W B : ℝ≥0 → Ω → ℝ} {VL : Fin w.left.length → ℝ≥0 → Ω → ℝ}
    {VR : Fin w.right.length → ℝ≥0 → Ω → ℝ} {ζ : Ω → ℝ≥0∞} (hk : flowing k) (hw : w.legal)
    (hE : IsIntegratedSLEEvolution k w.xL w.xR w.ρL w.ρR P 𝓕 W VL VR B ζ)
    {Y : Ω → ℝ} (hY : Measurable[𝓕 0] Y) :
    ∀ᵐ ω ∂P, Y ω = 0 ∨ realPt (Y ω) ∉ (pathOf ((driveOf w W VL VR ζ ω).killed w)).trace := by
  let X := driveOf w W VL VR ζ
  let C := fun ω => pathOf ((X ω).killed w)
  have hXm : Measurable X := measurable_driveOf hE.2.1 hE.2.2.1 hE.2.2.2.1
  have hCm : Measurable C := measurable_pathOf.comp
    (N2_1.measurable_killed w hXm fun ω => continuous_driveOf ω)
  have hYm : Measurable Y := hY.mono (𝓕.le 0) le_rfl
  haveI : IsProbabilityMeasure (chordal k w) := isProbabilityMeasure_chordal hk.1 hw.1
  have hPair : (P.map (fun ω => (Y ω,C ω))) = (P.map Y).prod (chordal k w) :=
    joint_initial_path_law hk.1 hw.1 hE hY
  let G := {z : ℝ × Curve | z.1 = 0 ∨ realPt z.1 ∉ z.2.trace}
  have hGm : MeasurableSet G :=
    (measurable_fst (measurableSet_singleton _)).union
      (N15_3.measurableSet_mem_trace (g := realPt) (OnePoint.continuous_coe.comp Complex.continuous_ofReal).measurable).compl
  have hG : ∀ᵐ z ∂(P.map Y).prod (chordal k w), z ∈ G := by
    apply (Measure.ae_prod_mem_iff_ae_ae_mem hGm).2
    apply ae_of_all
    intro y
    by_cases hy : y = 0
    · exact ae_of_all _ fun c => Or.inl hy
    · exact (ae_chordal_real_point_polar hk hw hy).mono fun c hc => Or.inr hc
  have hActual : ∀ᵐ ω ∂P, (Y ω,C ω) ∈ G := by
    rw [← hPair] at hG
    exact (ae_map_iff (hYm.prodMk hCm).aemeasurable hGm).1 hG
  exact hActual

/-- For a driving path of infinite lifetime, a generating trace agrees
with the trace read by the canonical Borel reconstruction. -/
theorem tip_mem_pathOf_of_top {b : Drive} {η : ℝ≥0 → ℂ} (hl : b.life = ⊤)
    (hc : Continuous b.W) (h0 : b.W 0 = 0) (hη : IsGeneratingTrace b.W b.life η)
    (hs : (pathOf b).start = realPt 0) (t : ℝ≥0) : pt (η t) ∈ (pathOf b).trace := by
  have hdt : (InteractingSLE.LP.drivingTrace (b.life, b.W)).2 =
      fun s : ℝ≥0 => η (min (s : ℝ≥0∞) b.life).toNNReal :=
    congrArg Prod.snd (InteractingSLE.LP.drivingTrace_eq hη hc.continuousOn h0 fun _ _ => rfl)
  have hcont : Continuous η := continuousOn_univ.1 (hη.2.1.mono fun s _ => show (s : ℝ≥0∞) ≤ b.life by rw [hl]; exact le_top)
  have hctr : ctrace b = η := by
    unfold ctrace
    rw [hdt,hl]
    simpa only [min_eq_left le_top,ENNReal.toNNReal_coe] using creg_eq hcont
  let a := mkStage b
  have ha : a ∈ PathMeasurable.good := by
    by_contra hn
    change (Curve.ofRaw (PathMeasurable.raw a)).start = realPt 0 at hs
    rw [N4_3Rep.start_ofRaw,PathMeasurable.raw_apply,if_neg hn] at hs
    exact OnePoint.coe_ne_infty _ hs.symm
  have ht0' : (0 : ℝ) ≤ t := t.2
  have hlt : (t : ℝ) / (1 + t) < 1 := (div_lt_one (by positivity)).2 (by linarith)
  let u : unitInterval := ⟨(t : ℝ) / (1 + t),by positivity,hlt.le⟩
  have hq : (t : ℝ) / (1 + t) / (1 - (t : ℝ) / (1 + t)) = t := by
    field_simp
    ring
  change pt (η t) ∈ (Curve.ofRaw (PathMeasurable.raw a)).trace
  rw [N15_3G1Cut.trace_ofRaw]
  refine ⟨u,?_⟩
  rw [PathMeasurable.raw_apply,if_pos ha]
  show (if (t : ℝ) / (1 + t) < 1 then
      pt (a.η ((t : ℝ) / (1 + t) / (1 - (t : ℝ) / (1 + t))).toNNReal) else a.endPoint) = _
  rw [if_pos hlt,hq,Real.toNNReal_coe]
  change pt (ctrace b t) = _
  rw [hctr]

/-- Every tip of any generating trace of the legal evolution lies
on its actual measurable killed-drive chordal path. -/
theorem ae_trace_subset_actual_path {Ω : Type} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 mΩ} {k : ℝ} {w : Word}
    {W B : ℝ≥0 → Ω → ℝ} {VL : Fin w.left.length → ℝ≥0 → Ω → ℝ}
    {VR : Fin w.right.length → ℝ≥0 → Ω → ℝ} {ζ : Ω → ℝ≥0∞} (hk : 0 < k) (hw : w.legal)
    (hE : IsIntegratedSLEEvolution k w.xL w.xR w.ρL w.ρR P 𝓕 W VL VR B ζ)
    : ∀ᵐ ω ∂P, ∀ η : ℝ≥0 → ℂ, IsGeneratingTrace (fun t => W t ω) (ζ ω) η →
      ∀ t : ℝ≥0, (t : ℝ≥0∞) < ζ ω → pt (η t) ∈ (pathOf ((driveOf w W VL VR ζ ω).killed w)).trace := by
  let X := driveOf w W VL VR ζ
  let C := fun ω => pathOf ((X ω).killed w)
  have hXm : Measurable X := measurable_driveOf hE.2.1 hE.2.2.1 hE.2.2.2.1
  have hCm : Measurable C := measurable_pathOf.comp
    (N2_1.measurable_killed w hXm fun ω => continuous_driveOf ω)
  obtain ⟨hEvo,-⟩ := evolves_driveOf hk hE
  have hlaw : P.map C = chordal k w := by
    rw [N6_1.chordal_eq_of_evolves hk hw.1 hEvo,
      AEMeasurable.map_map_of_aemeasurable measurable_pathOf.aemeasurable
        (N2_1.aemeasurable_killed hk hEvo)]
    rfl
  have hS : ∀ᵐ ω ∂P, (C ω).start = realPt 0 := by
    apply (ae_map_iff hCm.aemeasurable (N4_3Start.measurableSet_start (realPt 0))).1
    rw [hlaw]
    exact N4_3Start.ae_start hk hw.1 (PathMeasurable.aemeasurable_path hk hw.1)
  have hl := Theorem14.GW0.ae_lifetime_eq_top_of_neg_two_lt hw.1 (N6_3.leftAdm hw) (N6_3.rightAdm hw) hE
  have hEq := N6_1.ae_driveOf_eq hk hE
  filter_upwards [hl,hS,hEq,hE.2.2.2.2] with ω hl hs heq hp
  intro η hη t _
  let b := (X ω).killed w
  have hbl : b.life = ⊤ := hl
  have hBW : b.W = fun s => W s ω := by
    funext s
    change (if (s : ℝ≥0∞) < ζ ω then (X ω).W s else 0) = W s ω
    have hst : (s : ℝ≥0∞) < ζ ω := by rw [hl]; exact ENNReal.coe_lt_top
    rw [if_pos hst]
    exact (heq s hst).1
  have hηb : IsGeneratingTrace b.W b.life η := by rw [hBW]; exact hη
  have hcont : Continuous b.W := by
    rw [hBW]
    exact continuousOn_univ.1 (hp.2.2.2.1.mono fun s _ => show (s : ℝ≥0∞) < ζ ω by rw [hl]; exact ENNReal.coe_lt_top)
  have h0 : b.W 0 = 0 := by rw [hBW]; exact hp.1
  exact tip_mem_pathOf_of_top hbl hcont h0 hηb hs t


/-- In a fixed legal chordal evolution, any initial-measurable nonseed
real point is avoided at every time before the lifetime. -/
theorem ae_initial_real_point_polar {Ω : Type} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 mΩ} {k : ℝ} {w : Word}
    {W B : ℝ≥0 → Ω → ℝ} {VL : Fin w.left.length → ℝ≥0 → Ω → ℝ}
    {VR : Fin w.right.length → ℝ≥0 → Ω → ℝ} {ζ : Ω → ℝ≥0∞} (hk : flowing k) (hw : w.legal)
    (hE : IsIntegratedSLEEvolution k w.xL w.xR w.ρL w.ρR P 𝓕 W VL VR B ζ)
    {Y : Ω → ℝ} (hY : Measurable[𝓕 0] Y) :
    ∀ᵐ ω ∂P, Y ω ≠ 0 → ∀ η : ℝ≥0 → ℂ,
      IsGeneratingTrace (fun t => W t ω) (ζ ω) η → ∀ t : ℝ≥0, (t : ℝ≥0∞) < ζ ω → η t ≠ (Y ω : ℂ) := by
  filter_upwards [ae_initial_path_avoids hk hw hE hY,ae_trace_subset_actual_path hk.1 hw hE] with ω hav htrace
  intro hY0 η hη t ht he
  have hmem := htrace η hη t ht
  rw [he] at hmem
  exact (hav.resolve_left hY0) hmem

end IGBlueprint.Lib.N23_1
