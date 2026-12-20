import IGBlueprint.Lib.N4_1ProtectedRaw
import IGBlueprint.Lib.N4_1AmbientPointIntegral

/-! The actual protected harmonic mean is the stochastic integral of the
pointwise Poisson factor, up to its deterministic initial value. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal
namespace IGBlueprint.Lib.N4_1
open N2_2Ito N2_2Integrand N2_2Green N2_2Adapt QuantumZipper InteractingSLE InteractingSLE.Ito InteractingSLE.Coupling
variable {Ω : Type} [mΩ : MeasurableSpace Ω] {q : ℝ} {w : Word} {P : Measure Ω}
  {F : Filtration ℝ≥0 mΩ} {X : Ω → Stage} {B : ℝ≥0 → Ω → ℝ} {h : Ω → HField}
  {ψ : HTest} {σ : Ω → ℝ≥0} {G : Set Ω} {δ R N : ℝ}

theorem protected_theta_square_drift (hp : IsProt P F q w X B ψ σ G δ R N)
    {z : ℂ} (hz : z ∈ tsupport ψ) {ω : Ω} (hω : ω ∈ G) (t : ℝ≥0) :
    driftT (fun ω u => thetaZ P X σ G z ω u ^ 2) (stopE σ) t ω =
      ∫ u in (0:ℝ)..((min t (σ ω):ℝ≥0):ℝ), ((2/fwdMap (fun s : ℝ => drvW X s.toNNReal ω) u z).im)^2 := by
  exact protected_raw_theta_drift_pow ψ.tsupport_subset hz hp.good (fun ω hω => (hp.sub hω).1) hω t 2

set_option maxHeartbeats 1000000 in
theorem protected_raw_mean_predSum {φ : ℂ → ℝ}
    (hφ : tsupport φ ⊆ H) (hφc : HasCompactSupport φ)
    (hgood : ∀ ω ∈ G, IsGoodTest q w.xL w.xR w.ρL w.ρR (drvW X) (drvL w X) (drvR w X) B
      (drvζ X) φ σ δ R N ω)
    (hGsub : G ⊆ goodSet P X ∩ contSet P B) (hGae : ∀ᵐ ω ∂P, ω ∈ G)
    (hstop : IsStoppingTime (filt F P) (stopE σ)) (hGm : MeasurableSet[filt F P 0] G)
    (hδ : 0 < δ) (hC : SignedCoupling q w P F X B h) (hq : 0 < q)
    {z : ℂ} (hz : z ∈ tsupport φ)
    {m : ℝ} (hm : ∀ᵐ ω ∂P,
      couplingMean q (fun s : ℝ => drvW X s.toNNReal ω) 0 (uExt q w X ω 0) z = m) :
    ∃ I : Ω → ℝ, MemLp I 2 P ∧
      Tendsto (fun n => eLpNorm
        (predSum (stoppedProcess (noiseC P B) (stopE σ)) (thetaZ P X σ G z) n-I) 2 P)
        atTop (𝓝 0) ∧
      I =ᵐ[P] fun ω => couplingMean q (fun s : ℝ => drvW X s.toNNReal ω)
        ((σ ω:ℝ≥0):ℝ) (uExt q w X ω (σ ω)) z-m := by
  haveI : IsProbabilityMeasure P := hC.1
  have hzH : 0 < z.im := hφ hz
  have hσp : ∀ᵐ ω ∂P, ((σ ω : ℝ≥0) : ℝ≥0∞) < drvζ X ω ∧
      (∃ u, IsForwardSol (rpath (drvW X · ω)) z (σ ω) u) ∧
      δ ≤ (fwdMap (rpath (drvW X · ω)) (σ ω) z).im ∧ (σ ω : ℝ) ≤ N ∧
      ∀ s ≤ σ ω, |drvW X s ω| ≤ R ∧ |B s ω| ≤ R ∧ (∀ i, |drvL w X i s ω| ≤ R) ∧
        ∀ i, |drvR w X i s ω| ≤ R := by
    filter_upwards [hGae] with ω hω
    obtain ⟨-, -, hσζ, hN, hR, hK⟩ := hgood ω hω
    exact ⟨hσζ,(hK z hz).1,(hK z hz).2,hN,hR⟩
  obtain ⟨M,hM,hMae⟩ := exists_martingale_couplingMean_usualAugmentation (evol hC) hq hzH
    hstop hδ hσp (uExt q w X) (uExt_spec q w X)
  obtain ⟨C,hCmart,hCae⟩ := exists_martingale_couplingMean_mul_B_usualAugmentation (evol hC) hq hzH
    hstop hδ hσp (uExt q w X) (uExt_spec q w X)
  obtain ⟨S,hS,hSae⟩ := exists_martingale_couplingMean_sq_usualAugmentation (evol hC) hq hzH
    hstop hδ hσp (uExt q w X) (uExt_spec q w X)
  obtain ⟨L,hL⟩ := exists_abs_meanVal_le (φ := φ) hφ hφc hδ
    (κ := q) (ρL := w.ρL) (ρR := w.ρR) (W := drvW X) (VL := drvL w X) (VR := drvR w X) (B := B)
    (ζ := drvζ X) (xL := w.xL) (xR := w.xR) (σ := σ) (R := R) (N := N)
  have hmeanG (ω : Ω) (hω : ω ∈ G) (t : ℝ≥0) :
      |couplingMean q (fun s : ℝ => drvW X s.toNNReal ω)
        ((min t (σ ω):ℝ≥0):ℝ) (uExt q w X ω (min t (σ ω))) z| ≤ L := by
    rw [(hgood ω hω).couplingMean_eq_meanVal hφ hz (min_le_right _ _)
      (uExt_spec q w X ω _)]
    exact hL ω (hgood ω hω) z hz _ (min_le_right _ _)
  let Y := stoppedProcess (noiseC P B) (stopE σ)
  let g := thetaZ P X σ G z
  let T := N.toNNReal
  let M' := fun t ω => M t ω-m
  let C' := fun t ω => C t ω-m*Y t ω
  let S' := fun t ω => S t ω-2*m*M t ω+m^2
  have hY := isSqMart_noiseC hC hstop
  have hg := protected_raw_theta_isIntegrand hφ hz hgood (fun ω hω => (hGsub hω).1) hδ hC hstop hGm
  have hM' : Martingale M' (filt F P) P := hM.sub (martingale_const _ _ m)
  have hC' : Martingale C' (filt F P) P := hCmart.sub (hY.mart.smul m)
  have hS' : Martingale S' (filt F P) P := (hS.sub (hM.smul (2*m))).add (martingale_const _ _ (m^2))
  have hMb (t : ℝ≥0) : ∀ᵐ ω ∂P, |M' t ω| ≤ L+|m| := by
    filter_upwards [hMae,hGae] with ω h1 h2
    exact (abs_sub _ _).trans (add_le_add (by rw [h1 t]; exact hmeanG ω h2 t) le_rfl)
  have hσT : ∀ ω ∈ G, σ ω ≤ T := fun ω hω =>
    NNReal.le_toNNReal_of_coe_le (hgood ω hω).2.2.2.1
  have hMf (t : ℝ≥0) (ht : T ≤ t) : M' t =ᵐ[P] M' T := by
    filter_upwards [hMae,hGae] with ω h1 h2
    dsimp [M']
    rw [h1 t,h1 T,min_eq_right ((hσT ω h2).trans ht),min_eq_right (hσT ω h2)]
  have hM0 : M' 0 =ᵐ[P] 0 := by
    filter_upwards [hMae,hm] with ω h1 h2
    simp [M',h1 0,h2]
  have hCr (t : ℝ≥0) : C' t =ᵐ[P] fun ω => M' t ω*Y t ω-driftT g (stopE σ) t ω := by
    filter_upwards [hMae,hCae,hGae] with ω h1 h2 h3
    dsimp [C', M',Y,g]
    have he := protected_raw_theta_drift_pow hφ hz hgood (fun ω hω => (hGsub hω).1) h3 t 1
    simp only [pow_one] at he
    rw [h1 t,h2 t,stoppedNoise_eq (hGsub h3).2,he]
    ring
  have hSr (t : ℝ≥0) : S' t =ᵐ[P] fun ω => M' t ω^2-driftT (fun ω u => g ω u^2) (stopE σ) t ω := by
    filter_upwards [hMae,hSae,hGae] with ω h1 h2 h3
    dsimp [S',M',g]
    rw [h1 t,h2 t,protected_raw_theta_drift_pow hφ hz hgood (fun ω hω => (hGsub hω).1) h3 t 2]
    ring
  have hD (t : ℝ≥0) : Integrable (driftT g (stopE σ) t) P := by
    have hi := integrable_bdd_mul_ae ((hY.memLp t).integrable one_le_two)
      (hM'.integrable t).aestronglyMeasurable (hMb t)
    refine (hi.sub (hC'.integrable t)).congr ?_
    filter_upwards [hCr t] with ω hω
    simp only [Pi.sub_apply,hω]
    ring
  have henergy : ∀ᵐ ω ∂P, driftT (fun ω u => g ω u^2) (stopE σ) T ω =
      ∫ u in below (stopE σ) ω ∩ Ioi 0,g ω u^2 := by
    filter_upwards [hGae] with ω hω
    have hset : Ioc 0 (T:ℝ) ∩ below (stopE σ) ω = below (stopE σ) ω ∩ Ioi 0 := by
      ext u
      simp only [mem_inter_iff]
      constructor
      · exact fun hu => ⟨hu.2,hu.1.1⟩
      · intro hu
        have h := (max_lt_of_ofReal_lt hu.1).le
        exact ⟨⟨hu.2,(le_max_left u 0).trans (h.trans (NNReal.coe_le_coe.2 (hσT ω hω)))⟩,hu.1⟩
    rw [driftT,hset]
  obtain ⟨I,hI,hIL,-⟩ := hY.exists_limit_predSum hstop.measurable' hg
  have hEq := protected_point_integral_eq hY hstop.measurable' hg hI hIL hM' hMb
    hMf hM0 (fun ω b => integrableOn_of_abs_le (measurable_thetaZ hC z ω) measure_Ioc_lt_top.ne
      (protected_raw_theta_bound hφ hz hgood (fun ω hω => (hGsub hω).1) hδ ω)) hD hC' hCr hS' hSr henergy
  refine ⟨I,hI,hIL,hEq.symm.trans ?_⟩
  filter_upwards [hMae,hGae] with ω h1 h2
  dsimp [M']
  rw [h1 T,min_eq_right (hσT ω h2)]

theorem protected_mean_predSum (hp : IsProt P F q w X B ψ σ G δ R N)
    (hC : SignedCoupling q w P F X B h) (hq : 0 < q) {z : ℂ} (hz : z ∈ tsupport ψ)
    {m : ℝ} (hm : ∀ᵐ ω ∂P,
      couplingMean q (fun s : ℝ => drvW X s.toNNReal ω) 0 (uExt q w X ω 0) z = m) :
    ∃ I : Ω → ℝ, MemLp I 2 P ∧
      Tendsto (fun n => eLpNorm
        (predSum (stoppedProcess (noiseC P B) (stopE σ)) (thetaZ P X σ G z) n-I) 2 P)
        atTop (𝓝 0) ∧
      I =ᵐ[P] fun ω => couplingMean q (fun s : ℝ => drvW X s.toNNReal ω)
        ((σ ω:ℝ≥0):ℝ) (uExt q w X ω (σ ω)) z-m :=
  protected_raw_mean_predSum ψ.tsupport_subset ψ.hasCompactSupport hp.good hp.sub hp.ae_mem
    hp.stopE_stop hp.meas hp.pos hC hq hz hm

end IGBlueprint.Lib.N4_1
