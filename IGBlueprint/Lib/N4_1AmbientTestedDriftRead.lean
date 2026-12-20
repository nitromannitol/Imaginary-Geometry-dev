import IGBlueprint.Lib.N4_1AmbientActualDrift
import IGBlueprint.Lib.N4_1AmbientTestedPoisson
import IGBlueprint.Lib.N4_1AmbientDriftFubini

/-! The true tested tilt correction is the spatial test of its finite
point drift, including swallowed points. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory Complex QuantumZipper InteractingSLE
open scoped NNReal ENNReal
namespace IGBlueprint.Lib.N4_1
open N2_2Green N2_2Ito N2_2Adapt N2_2Integrand
variable {Ω : Type} [MeasurableSpace Ω] {Q : Measure ℂ} [IsProbabilityMeasure Q]
    {W C : ℝ≥0 → Ω → ℝ} {σ : Ω → ℝ≥0}

theorem ambient_actual_tested_drift_read (ω : Ω) (hW : Continuous (W · ω))
    (hH : ∀ᵐ z ∂Q, z∈H) (hheight : Integrable Complex.im Q) (hC : Continuous (C · ω))
    {K : ℝ} (hK : 0≤K) (hCK : ∀ t, |C t ω|≤K)
    {b : ℂ → ℝ} (hb : Measurable b) {L : ℝ} (hL : 0≤L) (hbL : ∀ z, |b z|≤L)
    (φ : HTest) (hread : ∀ f, against f φ=∫ z,b z*f z ∂Q) :
    (∫ u in below (fun ω => (σ ω:ℝ≥0∞)) ω∩Ioi 0,
      ambientTestedPoisson W σ φ ω u*C u.toNNReal ω) =
      ∫ z,(∫ u in below (fun ω => (σ ω:ℝ≥0∞)) ω∩Ioi 0,ambientActualDrift W C σ ω z u)*b z ∂Q := by
  let μ := volume.restrict (Ioc (0:ℝ) (σ ω:ℝ))
  let w := Ito.rpath (W · ω)
  let f (p : ℝ × ℂ) := C p.1.toNNReal ω*(-pkP w p.1 p.2)*b p.2
  obtain ⟨hI,_⟩ := ambient_drift_poisson_fubini (Q:=Q) (hW.comp continuous_real_toNNReal) hH hheight
    ((hC.comp continuous_real_toNNReal).measurable) hK (fun u => hCK u.toNNReal) (T:=σ ω)
  have hf : Integrable f (μ.prod Q) := by
    exact (hI.bdd_mul (hb.comp measurable_snd).aestronglyMeasurable
      (ae_of_all _ fun p => by rw [Real.norm_eq_abs]; exact hbL p.2)).congr (ae_of_all _ fun p => by change b p.2*(C p.1.toNNReal ω*(-pkP w p.1 p.2))=f p; unfold f; ring)
  have hbelow : below (fun ω => (σ ω:ℝ≥0∞)) ω∩Ioi 0=Ioo 0 (σ ω:ℝ) := by
    ext u
    simp only [below,mem_inter_iff,mem_setOf_eq,mem_Ioi,mem_Ioo]
    constructor
    · intro h
      exact ⟨h.2,(ENNReal.ofReal_lt_iff_lt_toReal h.2.le ENNReal.coe_ne_top).1 h.1⟩
    · intro h
      exact ⟨(ENNReal.ofReal_lt_iff_lt_toReal h.1.le ENNReal.coe_ne_top).2 h.2,h.1⟩
  have hpk (z : ℂ) (u : ℝ) (hu : u∈Ioo 0 (σ ω:ℝ)) :
      -ambientProtectedCoeff W (fun _ => ⊤) σ univ z ω u= -pkP w u z := by
    have hc := ofReal_lt_coe hu.1.le hu.2
    unfold ambientProtectedCoeff pkW pkP
    by_cases hz : z∈H
    · have hzQ : z∈QuantumZipper.H := hz
      simp only [mem_univ,true_and,hc,ite_true,ENNReal.ofReal_lt_top,hz,indicator_of_mem hzQ,w]
    · have hzQ : z∉QuantumZipper.H := hz
      simp only [mem_univ,true_and,hc,ite_true,ENNReal.ofReal_lt_top,hz,ite_false,indicator_of_notMem hzQ]
  have hleft : (∫ u in Ioo 0 (σ ω:ℝ),ambientTestedPoisson W σ φ ω u*C u.toNNReal ω) =
      ∫ u,∫ z,f (u,z) ∂Q ∂μ := by
    rw [show (∫ u,∫ z,f (u,z) ∂Q ∂μ)=∫ u in Ioc (0:ℝ) (σ ω:ℝ),∫ z,f (u,z) ∂Q from rfl,
      integral_Ioc_eq_integral_Ioo]
    apply setIntegral_congr_fun measurableSet_Ioo
    intro u hu
    change ambientTestedPoisson W σ φ ω u*C u.toNNReal ω=∫ z,f (u,z) ∂Q
    rw [show ambientTestedPoisson W σ φ ω u=against (fun z => -ambientProtectedCoeff W (fun _ => ⊤) σ univ z ω u) φ from rfl,
      hread,← integral_mul_const]
    exact integral_congr_ae (ae_of_all _ fun z => by change b z * (-ambientProtectedCoeff W (fun _ => ⊤) σ univ z ω u) * C u.toNNReal ω = f (u,z); rw [hpk z u hu]; dsimp [f]; ring)
  have hright : (∫ z,(∫ u in Ioo 0 (σ ω:ℝ),ambientActualDrift W C σ ω z u)*b z ∂Q) =
      ∫ z,∫ u,f (u,z) ∂μ ∂Q := by
    apply integral_congr_ae
    exact ae_of_all _ fun z => by
      change (∫ u in Ioo 0 (σ ω:ℝ),ambientActualDrift W C σ ω z u)*b z=∫ u,f (u,z) ∂μ
      rw [← integral_mul_const,show (∫ u,f (u,z) ∂μ)=∫ u in Ioc (0:ℝ) (σ ω:ℝ),f (u,z) from rfl,
        integral_Ioc_eq_integral_Ioo]
      apply setIntegral_congr_fun measurableSet_Ioo
      intro u hu
      change ambientActualDrift W C σ ω z u*b z=f (u,z)
      unfold ambientActualDrift
      rw [hpk z u hu]
      dsimp [f]
      ring
  rw [hbelow,hleft,hright,← integral_prod f hf,integral_prod_symm f hf]

end IGBlueprint.Lib.N4_1
