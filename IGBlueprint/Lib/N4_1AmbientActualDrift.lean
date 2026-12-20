import IGBlueprint.Lib.N4_1AmbientSpatialCoeff
import IGBlueprint.Lib.N4_1AmbientPoissonL1

/-! The actual old Poisson factor times the bounded tilt drift is jointly
Borel, spatially integrable on compact tests, and time-integrable even
at the first swallow. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory InteractingSLE QuantumZipper
open scoped NNReal ENNReal
namespace IGBlueprint.Lib.N4_1
open N2_2Green N2_2Adapt
variable {Ω : Type} [mΩ : MeasurableSpace Ω] {F : Filtration ℝ≥0 mΩ}
    {W C : ℝ≥0 → Ω → ℝ} {σ : Ω → ℝ≥0}

def ambientActualDrift (W C : ℝ≥0 → Ω → ℝ) (σ : Ω → ℝ≥0) (ω : Ω) (z : ℂ) (u : ℝ) : ℝ :=
  -ambientProtectedCoeff W (fun _ => ⊤) σ univ z ω u*C u.toNNReal ω

theorem ambient_actual_drift_joint
    (hW : ∀ t, Measurable[F t] (W t)) (hWc : ∀ ω, Continuous (W · ω))
    (hC : ∀ t, Measurable (C t)) (hCc : ∀ ω, Continuous (C · ω))
    (hσ : IsStoppingTime F (fun ω => (σ ω:WithTop ℝ≥0))) :
    Measurable (fun p : Ω × (ℂ × ℝ) => ambientActualDrift W C σ p.1 p.2.1 p.2.2) := by
  have hWa : AdaptedBefore F (fun _ => ⊤) W := by
    intro u A hA
    have h : MeasurableSet[F u] {ω : Ω | (u:ℝ≥0∞)<⊤} := by
      convert (MeasurableSet.univ : MeasurableSet[F u] (univ:Set Ω)) using 1
      ext ω
      simp
    exact h.inter (hW u hA)
  have hp := ambient_protected_coeff_joint (G:=univ) hWa (fun ω _ => (hWc ω).continuousOn) MeasurableSet.univ hσ
  have hc := measurable_uncurry_of_continuous_of_measurable hCc hC
  exact (hp.comp (measurable_snd.snd.prodMk (measurable_snd.fst.prodMk measurable_fst))).neg.mul
    (hc.comp ((continuous_real_toNNReal.measurable.comp measurable_snd.snd).prodMk measurable_fst))

theorem ambient_actual_drift_L1 (ω : Ω) (hW : Continuous (W · ω))
    {K : ℝ} (hK : 0≤K) (hC : Continuous (C · ω)) (hCK : ∀ t, |C t ω|≤K)
    {z : ℂ} (hz : z∈H) :
    IntegrableOn (ambientActualDrift W C σ ω z) (Ioi 0) ∧
    ∫ u in Ioi 0, |ambientActualDrift W C σ ω z u|≤K*z.im := by
  let w := Ito.rpath (W · ω)
  have hw : Continuous w := hW.comp continuous_real_toNNReal
  obtain ⟨hp,hpI⟩ := forward_poisson_time_L1 hw hz
  have hm : Measurable (fun u => ambientActualDrift W C σ ω z u) := by
    have hpcM : Measurable (ambientProtectedCoeff W (fun _ => ⊤) σ univ z ω) := by
      classical
      have he : ambientProtectedCoeff W (fun _ => ⊤) σ univ z ω =
          fun u => if ENNReal.ofReal u<(σ ω:ℝ≥0∞) then pkP w u z else 0 := by
        funext u
        simp only [ambientProtectedCoeff,pkW,pkP,mem_univ,true_and,ENNReal.ofReal_lt_top,
          indicator_of_mem (show z∈QuantumZipper.H from hz),hz,ite_true,w]
      rw [he]
      exact Measurable.ite (measurableSet_lt ENNReal.measurable_ofReal measurable_const)
        ((measurable_pkP hw).comp (measurable_id.prodMk measurable_const)) measurable_const
    exact hpcM.neg.mul ((hC.comp continuous_real_toNNReal).measurable)
  have hb : ∀ u∈Ioi (0:ℝ), |ambientActualDrift W C σ ω z u|≤K*(-pk w u z) := by
    intro u hu
    have hu0 : 0≤u := (show 0<u from hu).le
    have hnon := neg_nonneg.2 (pk_nonpos hw hz hu0)
    by_cases hcut : ENNReal.ofReal u<(σ ω:ℝ≥0∞)
    · unfold ambientActualDrift ambientProtectedCoeff pkW
      simp only [mem_univ,true_and,hcut,ite_true,ENNReal.ofReal_lt_top,hz,max_eq_left hu0,abs_mul]
      change |(-pk w u z)| * |C u.toNNReal ω| ≤ K*(-pk w u z)
      rw [abs_of_nonneg hnon,mul_comm]
      exact mul_le_mul_of_nonneg_right (hCK _) hnon
    · simp only [ambientActualDrift,ambientProtectedCoeff,mem_univ,true_and,hcut,if_false,neg_zero,zero_mul,abs_zero]
      exact mul_nonneg hK hnon
  have hi := (hp.const_mul K).mono' hm.aestronglyMeasurable
    (ae_restrict_of_forall_mem measurableSet_Ioi fun u hu => by simpa only [Real.norm_eq_abs] using hb u hu)
  refine ⟨hi,?_⟩
  refine (setIntegral_mono_on hi.abs (hp.const_mul K) measurableSet_Ioi hb).trans ?_
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left hpI hK

end IGBlueprint.Lib.N4_1
