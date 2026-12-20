import IGBlueprint.Lib.N4_1AmbientDiscrepancy
import IGBlueprint.Lib.N4_1AmbientTestedPull
import IGBlueprint.Lib.N4_1AmbientDriftFubini

/-! Spatial averaging of the actual Poisson discrepancy is precisely the
original tested coefficient minus the transported image tested coefficient.
Time-integrability through loss suffices for the spatial Fubini step. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory Complex QuantumZipper InteractingSLE
open scoped NNReal ENNReal
namespace IGBlueprint.Lib.N4_1
open N2_2Green N2_2Adapt N2_2Integrand Classical
variable {Ω : Type} [MeasurableSpace Ω] {Q : Measure ℂ} [IsProbabilityMeasure Q]
    {W V D : ℝ≥0 → Ω → ℝ} {s : ℝ≥0 → Ω → ℝ≥0} {σ : Ω → ℝ≥0} {J : Set ℂ} {ψ : ℂ → ℂ}

set_option maxHeartbeats 600000 in
theorem ambient_tested_discrepancy_read (ω : Ω) (hW : Continuous (W · ω))
    (hs : StrictMono (s · ω)) (hQH : ∀ᵐ z ∂Q, z∈H) (hheight : Integrable Complex.im Q)
    {b : ℂ → ℝ} (hb : Measurable b) {K : ℝ} (hK : 0≤K)
    (hbK : ∀ z, |b z|≤K) (hbJ : ∀ z∉J, b z=0)
    (φ φ' : HTest) (hread : ∀ f, against f φ=∫ z,b z*f z ∂Q)
    (hpush : ∀ f, against f φ'=against (f ∘ ψ) φ)
    (hg : ∀ u, Measurable (fun z => ambientDiscrepancy W V D s σ J ψ ω z u))
    {L : ℝ} (hL : 0≤L) (hbound : ∀ z u, |ambientDiscrepancy W V D s σ J ψ ω z u|≤L) :
    (fun u => ∫ z,ambientDiscrepancy W V D s σ J ψ ω z u*b z ∂Q)
      =ᵐ[volume.restrict (Ioi 0)]
    (fun u => ambientTestedPoisson W σ φ ω u-
      ambientTestedPoisson V (fun ω => s (σ ω) ω) φ' ω (ambientRealClock (s · ω) u)*D u.toNNReal ω) := by
  let μ := volume.restrict (Ioc (0:ℝ) (σ ω:ℝ))
  let w := Ito.rpath (W · ω)
  have hw : Continuous w := hW.comp continuous_real_toNNReal
  obtain ⟨hi,_⟩ := ambient_drift_poisson_fubini (Q:=Q) hw hQH hheight (b:=fun _ => (1:ℝ))
    measurable_const zero_le_one (fun _ => by norm_num) (T:=σ ω)
  have hI : ∀ᵐ u ∂μ, Integrable (fun z => -pkP w u z) Q := by
    simpa only [one_mul] using hi.prod_right_ae
  have hI' : ∀ᵐ u ∂volume.restrict (Ioi 0), u∈Ioc (0:ℝ) (σ ω:ℝ) →
      Integrable (fun z => -pkP w u z) Q := by
    rw [ae_restrict_iff' measurableSet_Ioi]
    have h := (ae_restrict_iff' measurableSet_Ioc).1 hI
    exact h.mono fun _ hu _ => hu
  filter_upwards [hI',ae_restrict_mem (measurableSet_Ioi : MeasurableSet (Ioi (0:ℝ)))] with u hIu hu
  have hu0 : 0<u := hu
  let A (z : ℂ) := -ambientProtectedCoeff W (fun _ => ⊤) σ univ z ω u
  let B (z : ℂ) := -ambientProtectedCoeff V (fun _ => ⊤) (fun ω => s (σ ω) ω) univ z ω
    (ambientRealClock (s · ω) u)
  let g (z : ℂ) := ambientDiscrepancy W V D s σ J ψ ω z u
  have hreadA : ambientTestedPoisson W σ φ ω u=∫ z,A z*b z ∂Q := by
    rw [show ambientTestedPoisson W σ φ ω u=against A φ from rfl,hread]
    exact integral_congr_ae (ae_of_all _ fun z => mul_comm _ _)
  have hreadB : ambientTestedPoisson V (fun ω => s (σ ω) ω) φ' ω (ambientRealClock (s · ω) u)=
      ∫ z,B (ψ z)*b z ∂Q := by
    rw [show ambientTestedPoisson V (fun ω => s (σ ω) ω) φ' ω (ambientRealClock (s · ω) u)=against B φ' from rfl,
      hpush,hread]
    exact integral_congr_ae (ae_of_all _ fun z => mul_comm _ _)
  have hdis (z : ℂ) : g z*b z=A z*b z-(B (ψ z)*b z)*D u.toNNReal ω := by
    by_cases hz : z∈J
    · simp only [g,A,B,ambientDiscrepancy,hz,if_true,ambientRealClock_nonneg _ hu0.le]
      ring
    · simp [hbJ z hz]
  have hgi : Integrable (fun z => g z*b z) Q :=
    Integrable.of_bound ((hg u).mul hb).aestronglyMeasurable (L*K)
      (ae_of_all _ fun z => by
        rw [Real.norm_eq_abs,abs_mul]
        exact mul_le_mul (hbound _ _) (hbK _) (abs_nonneg _) hL)
  have hAi : Integrable (fun z => A z*b z) Q := by
    by_cases ht : u<(σ ω:ℝ)
    · have hcut := ofReal_lt_coe hu0.le ht
      have he (z : ℂ) : A z= -pkP w u z := by
        unfold A ambientProtectedCoeff pkW pkP
        rw [if_pos ⟨mem_univ _,hcut⟩]
        by_cases hz : z∈H
        · have hzQ : z∈QuantumZipper.H := hz
          simp only [mem_univ,true_and,ENNReal.ofReal_lt_top,hz,ite_true,indicator_of_mem hzQ,w]
        · have hzQ : z∉QuantumZipper.H := hz
          simp only [mem_univ,true_and,ENNReal.ofReal_lt_top,hz,ite_false,indicator_of_notMem hzQ,neg_zero]
      exact ((hIu ⟨hu0,ht.le⟩).bdd_mul hb.aestronglyMeasurable
        (ae_of_all _ fun z => by simpa only [Real.norm_eq_abs] using hbK z)).congr
        (ae_of_all _ fun z => by change b z * (-pkP w u z)=A z*b z; rw [he,mul_comm])
    · have hcut : ¬ ENNReal.ofReal u<(σ ω:ℝ≥0∞) := by
        rw [ENNReal.ofReal,ENNReal.coe_lt_coe]
        exact not_lt_of_ge (NNReal.le_toNNReal_of_coe_le (le_of_not_gt ht))
      simp [A,ambientProtectedCoeff,hcut]
  have hBi : Integrable (fun z => (B (ψ z)*b z)*D u.toNNReal ω) Q := by
    refine (hAi.sub hgi).congr (ae_of_all _ fun z => ?_)
    change A z*b z-g z*b z=_
    rw [hdis]
    ring
  rw [hreadA,hreadB,← integral_mul_const]
  calc
    (∫ z,g z*b z ∂Q) = ∫ z,A z*b z-(B (ψ z)*b z)*D u.toNNReal ω ∂Q :=
      integral_congr_ae (ae_of_all _ hdis)
    _ = _ := integral_sub hAi hBi

end IGBlueprint.Lib.N4_1
