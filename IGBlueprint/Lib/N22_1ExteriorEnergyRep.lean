import IGBlueprint.Lib.N22_1ExteriorEnergyApprox
import IGBlueprint.Lib.N22_1PlaneCollarRange
import IGBlueprint.Lib.N30_2EnergyHarmonic

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory TopologicalSpace
open scoped RealInnerProductSpace
open QuantumZipper QuantumZipper.K3 LQGMetric LQGMetric.MarkovZB LQGMetric.MarkovGauss
namespace IGBlueprint.Lib.N22_1
open IGBlueprint InteractingSLE.GFF N30_2EnergyTesting N30_2EnergyHarmonic N30_2EnergyDistribution N30_2MultiplierRiesz

/-- A bounded finite-energy smooth exterior function belongs to its
actual completed zero-boundary energy, with all ordinary and plane
mean-zero test pairings represented by that function. -/
theorem exterior_energy_rep {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {h : Ω→PlaneField} (hh : IsWholePlaneGFF h P)
    {D : Window} (hD : ZBAdmissible D) (hDne : (points D).Nonempty)
    {f : ℂ→ℝ} (hf : smooth f) (hfD : tsupport f⊆points D)
    (hE : Integrable (fun z=>‖fderiv ℝ f z‖^2)) {K : ℝ} (hK : 0≤K)
    (hb : ∀ z,|f z|≤K) :
    ∃ v : gradClosure D (zeroSpace D),EnergyRep v f ∧
      ∀ φ : TestC0,⟪(memLp_pair hh φ).toLp (pairProc h φ),cmIso hh D v⟫=∫ z,f z*φ.1 z := by
  obtain ⟨cut,hcut,hcut1,hLim⟩ := exterior_energy_approx hf hfD hE hK hb
  let F (n : ℕ) : zsSub D := ⟨fun z=>cut n z*f z,
    (hcut n).1.mul hf,(hcut n).2.1.mul_right,tsupport_mul_subset_right.trans hfD⟩
  have hmem : gradFeat (points D) f∈gradClosure D (zeroSpace D) :=
    (Submodule.isClosed_topologicalClosure _).mem_of_tendsto hLim
      (Eventually.of_forall fun n=>(gradLin D (F n)).2)
  let v : gradClosure D (zeroSpace D) := ⟨gradFeat (points D) f,hmem⟩
  have hV : Tendsto (fun n=>gradLin D (F n)) atTop (𝓝 v) :=
    tendsto_subtype_rng.2 hLim
  have hInt (φ : PlaneTest) : ∀ᶠ n : ℕ in atTop,(∫ z,(F n).1 z*φ z)=∫ z,f z*φ z := by
    obtain ⟨R,hR⟩ := φ.hasCompactSupport.isCompact.isBounded.subset_closedBall (0:ℂ)
    obtain ⟨N,hN⟩ := exists_nat_ge R
    filter_upwards [eventually_ge_atTop N] with n hn
    apply integral_congr_ae
    exact ae_of_all _ fun z=>by
      by_cases hz : z∈tsupport φ
      · have hz' := mem_closedBall_zero_iff.1 (hR hz)
        change cut n z*f z*φ z=f z*φ z
        rw [hcut1 n z (hz'.trans (hN.trans (Nat.cast_le.2 hn))),one_mul]
      · change (F n).1 z*φ z=f z*φ z
        rw [image_eq_zero_of_notMem_tsupport hz,mul_zero,mul_zero]
  refine ⟨v,?_,?_⟩
  · intro φ
    have h := (tendsto_const_nhds.inner hV : Tendsto (fun n=>⟪testVector φ,gradLin D (F n)⟫) atTop
        (𝓝 ⟪testVector φ,v⟫))
    have he (n : ℕ) : ⟪testVector φ,gradLin D (F n)⟫=∫ z,(F n).1 z*φ z :=
      inner_zbRiesz_gradFeat hD (exists_pos_energy_zeroSpace_m7d D.isOpen hDne) φ (F n).2
    simp_rw [he] at h
    let ψ := testIncl D ⊤ φ
    have hInt' : ∀ᶠ n in atTop,(∫ z,(F n).1 z*φ z)=∫ z,f z*φ z := by
      simpa only [show (ψ:ℂ→ℝ)=φ from coe_testIncl le_top φ] using hInt ψ
    exact tendsto_nhds_unique h (tendsto_const_nhds.congr' (hInt'.mono fun _ h=>h.symm))
  · intro φ
    have h := (tendsto_const_nhds.inner ((cmIso hh D).continuous.tendsto v |>.comp hV) :
      Tendsto (fun n=>⟪(memLp_pair hh φ).toLp _,cmIso hh D (gradLin D (F n))⟫) atTop
        (𝓝 ⟪(memLp_pair hh φ).toLp _,cmIso hh D v⟫))
    have he (n : ℕ) : ⟪(memLp_pair hh φ).toLp _,cmIso hh D (gradLin D (F n))⟫=∫ z,(F n).1 z*φ.1 z := by
      rw [real_inner_comm,inner_cmIso_gradLin]
      apply integral_congr_ae
      exact ae_of_all _ fun z=>mul_comm _ _
    simp_rw [he] at h
    exact tendsto_nhds_unique h (tendsto_const_nhds.congr' ((hInt φ.1).mono fun _ h=>h.symm))

end IGBlueprint.Lib.N22_1
