import IGBlueprint.Lib.N4_1ProtectedIntegrand
import IGBlueprint.Lib.N4_1AmbientClockPairing

/-! Point protection is enough for the pointwise mean calculation.
A raw singleton support may be used, so there is no requirement that
one fixed deterministic neighborhood survive until the loss time. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology QuantumZipper InteractingSLE InteractingSLE.Coupling InteractingSLE.Ito
open scoped NNReal ENNReal
namespace IGBlueprint.Lib.N4_1
open N2_2Ito N2_2Integrand N2_2Green N2_2Adapt
variable {Ω : Type} [mΩ : MeasurableSpace Ω] {q : ℝ} {w : Word} {P : Measure Ω}
  {F : Filtration ℝ≥0 mΩ} {X : Ω → Stage} {B : ℝ≥0 → Ω → ℝ} {h : Ω → HField}
  {φ : ℂ → ℝ} {σ : Ω → ℝ≥0} {G : Set Ω} {δ R N : ℝ} {z : ℂ}
  (hφ : tsupport φ ⊆ H) (hz : z ∈ tsupport φ)
  (hGood : ∀ ω ∈ G, IsGoodTest q w.xL w.xR w.ρL w.ρR (drvW X) (drvL w X) (drvR w X) B
    (drvζ X) φ σ δ R N ω)
  (hG : G ⊆ goodSet P X) (hδ : 0 < δ)

include hφ hz hGood hG in
theorem protected_raw_pk_eq {ω : Ω} (hω : ω ∈ G) {u : ℝ}
    (hcut : ENNReal.ofReal u < (σ ω:ℝ≥0∞)) :
    pkW (drvW X) (drvζ X) (goodSet P X) u (z,ω) =
      kCoef (rpath (drvW X · ω)) (max u 0) z := by
  have hg := hGood ω hω
  have hlife : ENNReal.ofReal u < drvζ X ω := hcut.trans hg.2.2.1
  simp only [pkW,hG hω,hlife,hφ hz,and_self,ite_true]
  exact N2_2Act.pk_eq_kCoef hφ hg hz (le_max_right u 0) (max_lt_of_ofReal_lt hcut)

include hφ hz hGood hG hδ in
theorem protected_raw_theta_bound (ω : Ω) (u : ℝ) :
    |thetaZ P X σ G z ω u| ≤ 2/δ := by
  by_cases hc : ω ∈ G ∧ ENNReal.ofReal u < (σ ω:ℝ≥0∞)
  · rw [thetaZ,if_pos hc,protected_raw_pk_eq hφ hz hGood hG hc.1 hc.2]
    exact N2_2Act.abs_kCoef_le hφ (hGood ω hc.1) hδ hz (le_max_right u 0) (max_lt_of_ofReal_lt hc.2).le
  · rw [thetaZ,if_neg hc,abs_zero]
    exact div_nonneg zero_le_two hδ.le

include hφ hz hGood hG in
theorem protected_raw_theta_eq {ω : Ω} (hω : ω ∈ G) {u : ℝ}
    (hu0 : 0 ≤ u) (hu : u < σ ω) :
    thetaZ P X σ G z ω u = (2/fwdMap (fun s : ℝ => drvW X s.toNNReal ω) u z).im := by
  have hc := ofReal_lt_coe hu0 hu
  rw [thetaZ,if_pos ⟨hω,hc⟩,protected_raw_pk_eq hφ hz hGood hG hω hc,max_eq_left hu0]
  rfl

include hφ hz hGood hG hδ in
theorem protected_raw_theta_isIntegrand
    (hC : SignedCoupling q w P F X B h)
    (hstop : IsStoppingTime (filt F P) (stopE σ)) (hGm : MeasurableSet[filt F P 0] G) :
    IsIntegrand (filt F P) (thetaZ P X σ G z) ((2/δ)^2*(N.toNNReal:ℝ)) := by
  apply isIntegrand_of_bounded_slab (T := N.toNNReal) (div_nonneg zero_le_two hδ.le)
    (protected_raw_theta_bound hφ hz hGood hG hδ) ?_
    (protected_theta_measurable_clamp_of_stop hstop hGm hC z)
  intro ω u hu
  unfold thetaZ
  rw [if_neg]
  intro h
  have hσN : σ ω ≤ N.toNNReal := NNReal.le_toNNReal_of_coe_le (hGood ω h.1).2.2.2.1
  exact not_lt_of_ge (show (σ ω:ℝ) ≤ u from (NNReal.coe_le_coe.2 hσN).trans hu.le)
    ((max_lt_of_ofReal_lt h.2).trans_le' (le_max_left u 0))

include hφ hz hGood hG in
theorem protected_raw_theta_drift_pow {ω : Ω} (hω : ω ∈ G) (t : ℝ≥0) (n : ℕ) :
    driftT (fun ω u => thetaZ P X σ G z ω u ^ n) (stopE σ) t ω =
      ∫ u in (0:ℝ)..((min t (σ ω):ℝ≥0):ℝ),
        ((2/fwdMap (fun s : ℝ => drvW X s.toNNReal ω) u z).im)^n := by
  rw [show stopE σ = (fun ω => (σ ω:ℝ≥0∞)) from rfl,ambient_driftT_finite,
    intervalIntegral.integral_of_le (min t (σ ω)).coe_nonneg,
    intervalIntegral.integral_of_le (min t (σ ω)).coe_nonneg,
    integral_Ioc_eq_integral_Ioo,integral_Ioc_eq_integral_Ioo]
  apply setIntegral_congr_fun measurableSet_Ioo
  intro u hu
  change thetaZ P X σ G z ω u ^ n = _
  rw [protected_raw_theta_eq hφ hz hGood hG hω hu.1.le
    (lt_of_lt_of_le hu.2 (by exact_mod_cast min_le_right t (σ ω)))]

include hφ hGood in
/-- The raw support remains protected at every earlier stop. -/
theorem protected_raw_good_of_le {σ' : Ω → ℝ≥0} {ω : Ω} (hω : ω ∈ G)
    (hle : σ' ω ≤ σ ω) :
    IsGoodTest q w.xL w.xR w.ρL w.ρR (drvW X) (drvL w X) (drvR w X) B
      (drvζ X) φ σ' δ R N ω := by
  have hg := hGood ω hω
  obtain ⟨hPath,hB,hσ,hN,hR,hK⟩ := hg
  refine ⟨hPath,hB,(ENNReal.coe_le_coe.2 hle).trans_lt hσ,
    (NNReal.coe_le_coe.2 hle).trans hN,fun s hs => hR s (hs.trans hle),fun y hy => ?_⟩
  obtain ⟨v,hv⟩ := (hK y hy).1
  exact ⟨⟨v,isForwardSol_restrict hv (σ' ω).coe_nonneg (NNReal.coe_le_coe.2 hle)⟩,
    N2_2Act.le_im_fwdMap hφ (hGood ω hω) hy (σ' ω).coe_nonneg (NNReal.coe_le_coe.2 hle)⟩

end IGBlueprint.Lib.N4_1
