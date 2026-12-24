import IGBlueprint.Lib.N74_0FinDefs
import IGBlueprint.Lib.N74_0FinTip

/-!
# Node 74.0: conjugation of the stationary trace

The stationary ray is a function of two Wiener paths and a uniform angle. The change of sign of the paths and of the angle, with a
constant turn of the angle, keeps their law (`mp_neg`) and changes the driver to its negative (`driver_conj`). So conjugation of the trace
changes the sign of the drift (`conjStep`).
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal Real ENNReal ComplexConjugate

namespace IGBlueprint.Lib.N74_0Fin
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N20_0 IGBlueprint.Lib.OneRad IGBlueprint.Lib.RadTransfer QuantumZipper.RS

local instance : Fact (0 < fullTurn) := ⟨by unfold fullTurn; linarith [Real.pi_pos]⟩

theorem cont_neg (f : CPath) : Continuous fun t => -canonBM0 t f := (continuous_canonBM0 f).neg

/-- The path with the opposite sign. -/
def negPath : CPath → CPath := toCPath (fun t f => -canonBM0 t f) cont_neg

theorem negPath_apply (t : ℝ≥0) (f : CPath) : canonBM0 t (negPath f) = -canonBM0 t f := by
  show -canonBM0 t f - -canonBM0 0 f = _
  rw [canonBM0_zero]; ring

theorem mp_path {W : Measure CPath} [IsProbabilityMeasure W] (hB : IsBrownianReal canonBM0 W) (h0 : ∀ᵐ f ∂W, f.1 0 = 0) :
    MeasurePreserving negPath W W := by
  have hm : ∀ t, Measurable fun f => -canonBM0 t f := fun t => (measurable_canonBM0 t).neg
  refine ⟨measurable_toCPath hm cont_neg,?_⟩
  have h1 : IsBrownianReal (fun t f => -canonBM0 t f) W := hB.neg
  have h2 := map_toCPath_eq h1.toIsPreBrownianReal hB.toIsPreBrownianReal hm measurable_canonBM0 cont_neg continuous_canonBM0
  refine h2.trans ?_
  conv_rhs => rw [←Measure.map_id (μ := W)]
  refine Measure.map_congr ?_
  filter_upwards [h0] with f hf
  refine Subtype.ext (funext fun t => ?_)
  show f.1 t - f.1 0 = f.1 t
  rw [hf,sub_zero]

/-- The change of sign of the sample, with a turn of the angle. -/
def negSample (c : AddCircle fullTurn) : EntranceSample → EntranceSample := Prod.map (Prod.map negPath negPath) fun x => -x + c

theorem mp_neg {W : Measure CPath} [IsProbabilityMeasure W] (hB : IsBrownianReal canonBM0 W) (h0 : ∀ᵐ f ∂W, f.1 0 = 0) (c : AddCircle fullTurn) :
    MeasurePreserving (negSample c) ((W.prod W).prod circleAngleLaw) ((W.prod W).prod circleAngleLaw) := by
  have := circleAngleLaw_probability
  have h1 : MeasurePreserving (fun x : AddCircle fullTurn => -x) circleAngleLaw circleAngleLaw := by
    refine ⟨measurable_neg,?_⟩
    unfold circleAngleLaw normalize
    rw [Measure.map_smul _ measurable_neg.aemeasurable]
    congr 1
    exact Measure.map_neg_eq_self _
  have h2 : MeasurePreserving (fun x : AddCircle fullTurn => x + c) circleAngleLaw circleAngleLaw :=
    ⟨measurable_id.add_const c,circleAngleLaw_shift c⟩
  exact ((mp_path hB h0).prod (mp_path hB h0)).prod (h2.comp h1)

theorem noise_neg (t : ℝ) (x : CPath × CPath) : bilateralNoise t (Prod.map negPath negPath x) = -bilateralNoise t x := by
  show canonBM0 _ (negPath x.1) + canonBM0 _ (negPath x.2) = -(_ + _)
  rw [negPath_apply,negPath_apply]; ring

variable {q ρ μ : ℝ}

/-- The turn of the angle. -/
def turn (ρ : ℝ) : AddCircle fullTurn := ((2*π*ρ/(ρ+2) : ℝ) : AddCircle fullTurn)

/-- **The driver of the opposite sample.** -/
theorem driver_conj (hρ : -2 < ρ) {p : EntranceSample} (h : entranceGap q ρ (-μ) bilateralNoise (Prod.map negPath negPath p.1) =
    fun t => 2*π-entranceGap q ρ μ bilateralNoise p.1 t) (t : ℝ) :
    cis ((rawEntranceRay q ρ (-μ) (negSample (turn ρ) p)).U t) = cis (-(rawEntranceRay q ρ μ p).U t) := by
  have hn : ρ+2 ≠ 0 := by linarith
  have e1 : cis ((rawEntranceRay q ρ (-μ) (negSample (turn ρ) p)).U t) = cis (phaseDriver q ρ (-μ) (phaseAngle (negSample (turn ρ) p).2)
      (fun t => bilateralNoise t (negSample (turn ρ) p).1) (entranceGap q ρ (-μ) bilateralNoise (negSample (turn ρ) p).1) t) :=
    cis_normalizedPhaseDriver _ _ _ _ _ _ _
  have e2 : cis ((rawEntranceRay q ρ μ p).U t) = cis (phaseDriver q ρ μ (phaseAngle p.2)
      (fun t => bilateralNoise t p.1) (entranceGap q ρ μ bilateralNoise p.1) t) := cis_normalizedPhaseDriver _ _ _ _ _ _ _
  rw [cis_inv,e2,←cis_inv,e1,←circlePhase_coe,←circlePhase_coe]
  congr 1
  have e3 : (negSample (turn ρ) p).1 = Prod.map negPath negPath p.1 := rfl
  have e4 : ((phaseAngle (negSample (turn ρ) p).2 : ℝ) : AddCircle fullTurn) = ((-phaseAngle p.2 + 2*π*ρ/(ρ+2) : ℝ) : AddCircle fullTurn) := by
    rw [phaseAngle_coe,AddCircle.coe_add,AddCircle.coe_neg,phaseAngle_coe]; rfl
  rw [e3,h]
  unfold phaseDriver
  simp only [noise_neg]
  have e5 : phaseAngle (negSample (turn ρ) p).2 + 2/(ρ+2)*(Real.sqrt q * -bilateralNoise t p.1 + q * -μ * t) -
      ρ/(ρ+2)*(2*π-entranceGap q ρ μ bilateralNoise p.1 t) = phaseAngle (negSample (turn ρ) p).2 +
        (-(2/(ρ+2)*(Real.sqrt q * bilateralNoise t p.1 + q*μ*t)) - ρ/(ρ+2)*(2*π-entranceGap q ρ μ bilateralNoise p.1 t)) := by ring
  rw [e5,AddCircle.coe_add,e4,←AddCircle.coe_add]
  congr 1
  field_simp
  ring

/-- **Conjugation changes the sign of the drift.** -/
theorem conjStep : ConjStep := by
  intro q ρ μ hq hq4 hρ
  obtain ⟨W,hW,hB,hW0⟩ := exists_wiener
  have := circleAngleLaw_probability
  let Q := (W.prod W).prod circleAngleLaw
  obtain ⟨R,m1,c1,r1,-,g1⟩ := exists_entranceRay_version (μ := μ) hq hρ hB hW0
  obtain ⟨S,m2,c2,r2,-,g2⟩ := exists_entranceRay_version (μ := -μ) hq hρ hB hW0
  have l1 : wpLaw q ρ μ = Q.map R := planeLaw_unique hq hρ (N73_1Fin.wp_law μ hq hρ) (entranceRay_planeLaw hq hρ hB hW0 m1 c1 r1 g1)
  have l2 : wpLaw q ρ (-μ) = Q.map S := planeLaw_unique hq hρ (N73_1Fin.wp_law (-μ) hq hρ) (entranceRay_planeLaw hq hρ hB hW0 m2 c2 r2 g2)
  have hT := mp_neg hB hW0 (turn ρ)
  have a1 := N73_1Fin.wp_ae_good (μ := μ) ⟨hq,hq4⟩ hρ
  have a2 := N73_1Fin.wp_ae_good (μ := -μ) ⟨hq,hq4⟩ hρ
  rw [l1] at a1
  rw [l2] at a2
  have b1 := ae_of_ae_map m1.aemeasurable a1
  have b2 := hT.quasiMeasurePreserving.ae (ae_of_ae_map m2.aemeasurable a2)
  have b3 := hT.quasiMeasurePreserving.ae r2
  have hBr := isBrownianReal_entranceIncrement hB.toIsPreBrownianReal
  have hN := mp_path hB hW0
  have k1 := ae_entranceGap_allCuts (μ := μ) hq hρ measurable_bilateralNoise continuous_bilateralNoise hBr
  have k2 := (hN.prod hN).quasiMeasurePreserving.ae
    (ae_entranceGap_allCuts (μ := -μ) hq hρ measurable_bilateralNoise continuous_bilateralNoise hBr)
  have hf : MeasurePreserving (Prod.fst : EntranceSample → CPath × CPath) Q (W.prod W) := measurePreserving_fst
  have k3 := hf.quasiMeasurePreserving.ae (k1.and k2)
  have hc : Measurable conjugateCurve := N61_1.measurable_cmap continuous_star
  have hP := N24_5.measurable_pathM
  rw [N73_1Fin.wpTrace_eq ⟨hq,hq4⟩ hρ,N73_1Fin.wpTrace_eq ⟨hq,hq4⟩ hρ,l1,l2,Measure.map_map hc hP,Measure.map_map (hc.comp hP) m1,
    Measure.map_map hP m2]
  have hT' : Q = Q.map (negSample (turn ρ)) := hT.map_eq.symm
  conv_rhs => rw [hT']
  rw [Measure.map_map (hP.comp m2) hT.measurable]
  refine Measure.map_congr ?_
  filter_upwards [b1,b2,b3,r1,k3] with p g h e f ⟨u,v⟩
  show conjugateCurve (N24_5.pathM (R p)) = N24_5.pathM (S (negSample (turn ρ) p))
  rw [←N24_5.path_eq_pathM (N24_5.mem_regSet g.gen g.trans),←N24_5.path_eq_pathM (N24_5.mem_regSet h.gen h.trans)]
  refine path_conj g.gen g.trans (tip_conj g.gen h.gen fun t => ?_)
  rw [e,f]
  refine driver_conj hρ (gap_conj hρ (B := fun t => bilateralNoise t p.1) u fun s => ?_) t
  have := v s
  simp only [entranceFuture,noise_neg] at this
  exact this

end IGBlueprint.Lib.N74_0Fin
