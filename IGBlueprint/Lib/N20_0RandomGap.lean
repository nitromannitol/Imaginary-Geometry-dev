import IGBlueprint.Lib.N20_0GapLimitEq
import IGBlueprint.Lib.RMkMeas
import IGBlueprint.Lib.RadTransfer

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N20_0

open OneRad OneLaw RadTransfer RMk QuantumZipper.RS

/-- The canonical integrated equation read on the nonnegative rational times. -/
def canonicalGapEvent (q ρ μ : ℝ) : Set (ℝ × CPath) :=
  {p | Fin q ρ μ p.1 canonBM0 p.2 ∧ ∀ r : ℚ,
    let t := (r : ℝ).toNNReal
    let G := gapPath q ρ μ p.1 canonBM0 p.2
    G t = p.1 - Real.sqrt q * canonBM0 t p.2 - q * μ * t + (ρ + 2) / 2 * cotInt G t}

theorem measurableSet_canonicalGapEvent {q ρ μ : ℝ} (hq : 0 < q) (hρ : -2 < ρ) :
    MeasurableSet (canonicalGapEvent q ρ μ) := by
  let E (r : ℚ) := {p : ℝ × CPath |
    let t := (r : ℝ).toNNReal
    let G := gapPath q ρ μ p.1 canonBM0 p.2
    G t = p.1 - Real.sqrt q * canonBM0 t p.2 - q * μ * t + (ρ + 2) / 2 * cotInt G t}
  have he : canonicalGapEvent q ρ μ = {p | Fin q ρ μ p.1 canonBM0 p.2} ∩ ⋂ r, E r := by
    ext p
    simp [canonicalGapEvent, E]
  rw [he]
  refine (measurableSet_fin2 measurable_canonBM0 continuous_canonBM0 hq hρ).inter
    (MeasurableSet.iInter fun r => ?_)
  let t := (r : ℝ).toNNReal
  have hG := measurable_gapPath2 (μ := μ) (q := q) measurable_canonBM0 continuous_canonBM0 hq hρ t
  have hc := measurable_cotInt2 (μ := μ) (q := q) measurable_canonBM0 continuous_canonBM0 hq hρ t
  have hB := (measurable_canonBM0 t).comp (measurable_snd : Measurable (Prod.snd : ℝ × CPath → CPath))
  exact measurableSet_eq_fun hG
    (((measurable_fst.sub (measurable_const.mul hB)).sub_const (q * μ * t)).add (measurable_const.mul hc))

theorem goodGap_of_canonicalGapEvent {q ρ μ : ℝ} (hρ : -2 < ρ) {x : ℝ} {ω : CPath}
    (h : (x, ω) ∈ canonicalGapEvent q ρ μ) :
    GoodGap q ρ μ x (fun t => canonBM0 t ω) (gapPath q ρ μ x canonBM0 ω) := by
  have ha : 0 < (ρ + 2) / 2 := by linarith
  let G := gapPath q ρ μ x canonBM0 ω
  have hG : Continuous G := GapLimit.continuous_gLim continuous_canonBM0 ha h.1.1
  have hn : ∀ t, noCollisionTime G t := GapProps.noCollisionTime_gLim continuous_canonBM0 ha h.1
  have hR : Continuous (fun t : ℝ≥0 => x - Real.sqrt q * canonBM0 t ω - q * μ * t +
      (ρ + 2) / 2 * cotInt G t) :=
    ((continuous_const.sub (continuous_const.mul (continuous_canonBM0 ω))).sub
      (continuous_const.mul NNReal.continuous_coe)).add
        (continuous_const.mul (continuous_cotInt hG hn))
  have hto : Function.Surjective (Real.toNNReal : ℝ → ℝ≥0) := fun v => ⟨v, Real.toNNReal_coe⟩
  have hd := hto.denseRange.comp Rat.denseRange_cast continuous_real_toNNReal
  have he := Continuous.ext_on hd hG hR (fun _ ⟨r, hr⟩ => hr ▸ h.2 r)
  exact ⟨hG, GapProps.gLim_mem_Icc continuous_canonBM0 ha h.1, hn, congrFun he⟩

/-- If a sided initial gap and the recentered Brownian path are independent,
the canonical solver obeys the gap equation at that random initial gap. -/
theorem ae_canonicalGapEvent_indep {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {q ρ μ : ℝ} (hq : 0 < q) (hρ : -2 < ρ) {Z : Ω → ℝ} {H : Ω → CPath}
    (hZm : Measurable Z) (hHm : Measurable H) (hI : IndepFun Z H P)
    (hZ : ∀ᵐ ω ∂P, Z ω ∈ Icc 0 (2 * π)) (hB : IsBrownianReal canonBM0 (P.map H)) :
    ∀ᵐ ω ∂P, (Z ω, H ω) ∈ canonicalGapEvent q ρ μ := by
  haveI : IsProbabilityMeasure (P.map H) := (Measure.isProbabilityMeasure_map_iff hHm.aemeasurable).2 inferInstance
  have hs : MeasurableSet (canonicalGapEvent q ρ μ) := measurableSet_canonicalGapEvent hq hρ
  have hz : ∀ᵐ z ∂P.map Z, z ∈ Icc (0 : ℝ) (2 * π) :=
    (ae_map_iff hZm.aemeasurable measurableSet_Icc).2 hZ
  have hprod : P.map (fun ω => (Z ω, H ω)) = (P.map Z).prod (P.map H) :=
    (indepFun_iff_map_prod_eq_prod_map_map hZm.aemeasurable hHm.aemeasurable).1 hI
  have hp : ∀ᵐ p ∂P.map (fun ω => (Z ω, H ω)), p ∈ canonicalGapEvent q ρ μ := by
    rw [hprod, Measure.ae_prod_mem_iff_ae_ae_mem hs]
    filter_upwards [hz] with z hzi
    filter_upwards [ae_fin_eq (q := q) (μ := μ) hB measurable_canonBM0 continuous_canonBM0 hρ hzi]
      with ω hω
    have hg := goodGap_gapPath continuous_canonBM0 hρ hω.1 hω.2
    exact ⟨hω.1, fun r => hg.2.2.2 (r : ℝ).toNNReal⟩
  exact (ae_map_iff (hZm.prodMk hHm).aemeasurable hs).1 hp

theorem ae_goodGap_indep {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {q ρ μ : ℝ} (hq : 0 < q) (hρ : -2 < ρ) {Z : Ω → ℝ} {H : Ω → CPath}
    (hZm : Measurable Z) (hHm : Measurable H) (hI : IndepFun Z H P)
    (hZ : ∀ᵐ ω ∂P, Z ω ∈ Icc 0 (2 * π)) (hB : IsBrownianReal canonBM0 (P.map H)) :
    ∀ᵐ ω ∂P, GoodGap q ρ μ (Z ω) (fun t => canonBM0 t (H ω)) (gapPath q ρ μ (Z ω) canonBM0 (H ω)) :=
  (ae_canonicalGapEvent_indep hq hρ hZm hHm hI hZ hB).mono fun _ h =>
    goodGap_of_canonicalGapEvent hρ h

end IGBlueprint.Lib.N20_0
