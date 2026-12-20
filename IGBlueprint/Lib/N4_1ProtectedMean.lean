import IGBlueprint.Lib.N4_1ProtectedIntegrand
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
  rw [intervalIntegral.integral_of_le (min t (σ ω)).coe_nonneg,driftT]
  have hset : ∀ u, u ∈ Ioc 0 (t:ℝ) ∩ below (stopE σ) ω ↔ 0 < u ∧ u ≤ t ∧ u < σ ω := by
    intro u
    simp only [mem_inter_iff,mem_Ioc,below,mem_setOf_eq,stopE]
    constructor
    · rintro ⟨⟨h1,h2⟩,h3⟩
      exact ⟨h1,h2,by simpa [max_eq_left h1.le] using max_lt_of_ofReal_lt h3⟩
    · rintro ⟨h1,h2,h3⟩
      exact ⟨⟨h1,h2⟩,ofReal_lt_coe h1.le h3⟩
  have hae : (Ioc 0 (t:ℝ) ∩ below (stopE σ) ω : Set ℝ) =ᵐ[volume]
      Ioo 0 ((min t (σ ω):ℝ≥0):ℝ) := by
    rcases lt_or_ge t (σ ω) with ht | ht
    · have e : Ioc 0 (t:ℝ) ∩ below (stopE σ) ω = Ioc 0 ((min t (σ ω):ℝ≥0):ℝ) := by
        ext u
        rw [hset,min_eq_left ht.le,mem_Ioc]
        constructor
        · rintro ⟨h1,h2,-⟩; exact ⟨h1,h2⟩
        · rintro ⟨h1,h2⟩; exact ⟨h1,h2,lt_of_le_of_lt h2 (by exact_mod_cast ht)⟩
      rw [e]
      exact Ioo_ae_eq_Ioc.symm
    · have e : Ioc 0 (t:ℝ) ∩ below (stopE σ) ω = Ioo 0 ((min t (σ ω):ℝ≥0):ℝ) := by
        ext u
        rw [hset,min_eq_right ht,mem_Ioo]
        constructor
        · rintro ⟨h1,-,h3⟩; exact ⟨h1,h3⟩
        · rintro ⟨h1,h3⟩; exact ⟨h1,h3.le.trans (by exact_mod_cast ht),h3⟩
      rw [e]
  rw [setIntegral_congr_set hae,integral_Ioc_eq_integral_Ioo]
  apply setIntegral_congr_fun measurableSet_Ioo
  intro u hu
  change thetaZ P X σ G z ω u ^ 2 = ((2/fwdMap (fun s : ℝ => drvW X s.toNNReal ω) u z).im)^2
  rw [hp.thetaZ_eq hz hω hu.1.le (lt_of_lt_of_le hu.2 (by exact_mod_cast min_le_right t (σ ω)))]

set_option maxHeartbeats 1000000 in
theorem protected_mean_predSum (hp : IsProt P F q w X B ψ σ G δ R N)
    (hC : SignedCoupling q w P F X B h) (hq : 0 < q) {z : ℂ} (hz : z ∈ tsupport ψ)
    {m : ℝ} (hm : ∀ᵐ ω ∂P,
      couplingMean q (fun s : ℝ => drvW X s.toNNReal ω) 0 (uExt q w X ω 0) z = m) :
    ∃ I : Ω → ℝ, MemLp I 2 P ∧
      Tendsto (fun n => eLpNorm
        (predSum (stoppedProcess (noiseC P B) (stopE σ)) (thetaZ P X σ G z) n-I) 2 P)
        atTop (𝓝 0) ∧
      I =ᵐ[P] fun ω => couplingMean q (fun s : ℝ => drvW X s.toNNReal ω)
        ((σ ω:ℝ≥0):ℝ) (uExt q w X ω (σ ω)) z-m := by
  haveI : IsProbabilityMeasure P := hC.1
  have hzH : 0 < z.im := ψ.tsupport_subset hz
  have hσp : ∀ᵐ ω ∂P, ((σ ω : ℝ≥0) : ℝ≥0∞) < drvζ X ω ∧
      (∃ u, IsForwardSol (rpath (drvW X · ω)) z (σ ω) u) ∧
      δ ≤ (fwdMap (rpath (drvW X · ω)) (σ ω) z).im ∧ (σ ω : ℝ) ≤ N ∧
      ∀ s ≤ σ ω, |drvW X s ω| ≤ R ∧ |B s ω| ≤ R ∧ (∀ i, |drvL w X i s ω| ≤ R) ∧
        ∀ i, |drvR w X i s ω| ≤ R := by
    filter_upwards [hp.ae_mem] with ω hω
    obtain ⟨-, -, hσζ, hN, hR, hK⟩ := hp.good ω hω
    exact ⟨hσζ,(hK z hz).1,(hK z hz).2,hN,hR⟩
  obtain ⟨M,hM,hMae⟩ := exists_martingale_couplingMean_usualAugmentation (evol hC) hq hzH
    hp.stop hp.pos hσp (uExt q w X) (uExt_spec q w X)
  obtain ⟨C,hCmart,hCae⟩ := exists_martingale_couplingMean_mul_B_usualAugmentation (evol hC) hq hzH
    hp.stop hp.pos hσp (uExt q w X) (uExt_spec q w X)
  obtain ⟨S,hS,hSae⟩ := exists_martingale_couplingMean_sq_usualAugmentation (evol hC) hq hzH
    hp.stop hp.pos hσp (uExt q w X) (uExt_spec q w X)
  obtain ⟨L,hL⟩ := exists_abs_meanVal_le (φ := ψ) ψ.tsupport_subset ψ.hasCompactSupport hp.pos
    (κ := q) (ρL := w.ρL) (ρR := w.ρR) (W := drvW X) (VL := drvL w X) (VR := drvR w X) (B := B)
    (ζ := drvζ X) (xL := w.xL) (xR := w.xR) (σ := σ) (R := R) (N := N)
  have hmeanG (ω : Ω) (hω : ω ∈ G) (t : ℝ≥0) :
      |couplingMean q (fun s : ℝ => drvW X s.toNNReal ω)
        ((min t (σ ω):ℝ≥0):ℝ) (uExt q w X ω (min t (σ ω))) z| ≤ L := by
    rw [(hp.good ω hω).couplingMean_eq_meanVal ψ.tsupport_subset hz (min_le_right _ _)
      (uExt_spec q w X ω _)]
    exact hL ω (hp.good ω hω) z hz _ (min_le_right _ _)
  let Y := stoppedProcess (noiseC P B) (stopE σ)
  let g := thetaZ P X σ G z
  let T := N.toNNReal
  let M' := fun t ω => M t ω-m
  let C' := fun t ω => C t ω-m*Y t ω
  let S' := fun t ω => S t ω-2*m*M t ω+m^2
  have hY := isSqMart_noiseC hC hp.stopE_stop
  have hg := protected_theta_isIntegrand hp hC hz
  have hM' : Martingale M' (filt F P) P := hM.sub (martingale_const _ _ m)
  have hC' : Martingale C' (filt F P) P := hCmart.sub (hY.mart.smul m)
  have hS' : Martingale S' (filt F P) P := (hS.sub (hM.smul (2*m))).add (martingale_const _ _ (m^2))
  have hMb (t : ℝ≥0) : ∀ᵐ ω ∂P, |M' t ω| ≤ L+|m| := by
    filter_upwards [hMae,hp.ae_mem] with ω h1 h2
    exact (abs_sub _ _).trans (add_le_add (by rw [h1 t]; exact hmeanG ω h2 t) le_rfl)
  have hσT : ∀ ω ∈ G, σ ω ≤ T := fun ω hω =>
    NNReal.le_toNNReal_of_coe_le (hp.good ω hω).2.2.2.1
  have hMf (t : ℝ≥0) (ht : T ≤ t) : M' t =ᵐ[P] M' T := by
    filter_upwards [hMae,hp.ae_mem] with ω h1 h2
    dsimp [M']
    rw [h1 t,h1 T,min_eq_right ((hσT ω h2).trans ht),min_eq_right (hσT ω h2)]
  have hM0 : M' 0 =ᵐ[P] 0 := by
    filter_upwards [hMae,hm] with ω h1 h2
    simp [M',h1 0,h2]
  have hCr (t : ℝ≥0) : C' t =ᵐ[P] fun ω => M' t ω*Y t ω-driftT g (stopE σ) t ω := by
    filter_upwards [hMae,hCae,hp.ae_mem] with ω h1 h2 h3
    dsimp [C', M',Y,g]
    rw [h1 t,h2 t,stoppedNoise_eq (hp.sub h3).2,hp.driftT_thetaZ_eq hz h3]
    ring
  have hSr (t : ℝ≥0) : S' t =ᵐ[P] fun ω => M' t ω^2-driftT (fun ω u => g ω u^2) (stopE σ) t ω := by
    filter_upwards [hMae,hSae,hp.ae_mem] with ω h1 h2 h3
    dsimp [S',M',g]
    rw [h1 t,h2 t,protected_theta_square_drift hp hz h3]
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
    filter_upwards [hp.ae_mem] with ω hω
    have hset : Ioc 0 (T:ℝ) ∩ below (stopE σ) ω = below (stopE σ) ω ∩ Ioi 0 := by
      ext u
      simp only [mem_inter_iff]
      constructor
      · exact fun hu => ⟨hu.2,hu.1.1⟩
      · intro hu
        have h := (max_lt_of_ofReal_lt hu.1).le
        exact ⟨⟨hu.2,(le_max_left u 0).trans (h.trans (NNReal.coe_le_coe.2 (hσT ω hω)))⟩,hu.1⟩
    rw [driftT,hset]
  obtain ⟨I,hI,hIL,-⟩ := hY.exists_limit_predSum hp.stopE_stop.measurable' hg
  have hEq := protected_point_integral_eq hY hp.stopE_stop.measurable' hg hI hIL hM' hMb
    hMf hM0 (fun ω b => integrableOn_of_abs_le (measurable_thetaZ hC z ω) measure_Ioc_lt_top.ne
      (hp.abs_thetaZ_le hz ω)) hD hC' hCr hS' hSr henergy
  refine ⟨I,hI,hIL,hEq.symm.trans ?_⟩
  filter_upwards [hMae,hp.ae_mem] with ω h1 h2
  dsimp [M']
  rw [h1 T,min_eq_right (hσT ω h2)]

end IGBlueprint.Lib.N4_1
