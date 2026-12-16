import IGBlueprint.Lib.N2_2Act4

/-!
# Node 2.2, item 4: the tested bracket of the mean at a point with the noise

At a protected stop and a point `z` of the support of the test, Leo's martingales of the stopped mean
`𝔥_{t∧σ}(z)` and of `𝔥_{t∧σ}(z) B_{t∧σ} − ∫_0^{t∧σ} Im(2/f_s(z)) ds` give the tested bracket of `𝔥_σ(z)` with the
stopped noise (`hasCross_mean`), and so the pairing of `𝔥_σ(z)` with the limit `I_σ(ψ)`
(`integral_mean_mul_ilimF`): `E[𝔥_σ(z) I_σ(ψ)] = E ∫_0^σ g_u θ_z(u) du`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory Function ProbabilityTheory
open scoped ENNReal NNReal Classical

namespace IGBlueprint.Lib.N2_2Integrand

open IGBlueprint IGBlueprint.Lib.N2_2Green IGBlueprint.Lib.N2_2Adapt IGBlueprint.Lib.N2_2Ito
  QuantumZipper InteractingSLE InteractingSLE.Coupling InteractingSLE.Ito

variable {Ω : Type} [mΩ : MeasurableSpace Ω] {q : ℝ} {w : Word} {P : Measure Ω}
  {F : Filtration ℝ≥0 mΩ} {X : Ω → Stage} {B : ℝ≥0 → Ω → ℝ} {h : Ω → HField}

theorem integrableOn_of_abs_le {f : ℝ → ℝ} (hf : Measurable f) {S : Set ℝ} (hS : volume S ≠ ⊤) {C : ℝ}
    (hC : ∀ u, |f u| ≤ C) : IntegrableOn f S := by
  haveI : IsFiniteMeasure (volume.restrict S) := isFiniteMeasure_restrict.2 hS
  exact (MemLp.of_bound hf.aestronglyMeasurable C
    (ae_of_all _ fun u => by rw [Real.norm_eq_abs]; exact hC u) : MemLp f 1 _).integrable le_rfl

theorem memLp_two_of_abs_le {f : ℝ → ℝ} (hf : Measurable f) {S : Set ℝ} (hS : volume S ≠ ⊤) {C : ℝ}
    (hC : ∀ u, |f u| ≤ C) : MemLp f 2 (volume.restrict S) := by
  haveI : IsFiniteMeasure (volume.restrict S) := isFiniteMeasure_restrict.2 hS
  exact MemLp.of_bound hf.aestronglyMeasurable C
    (ae_of_all _ fun u => by rw [Real.norm_eq_abs]; exact hC u)

/-- **The Poisson factor is jointly measurable in time, point and sample.** -/
theorem measurable_pkW_joint (hC : SignedCoupling q w P F X B h) :
    Measurable fun p : ℝ × (ℂ × Ω) => pkW (drvW X) (drvζ X) (goodSet P X) p.1 p.2 := by
  have hk : ∀ k : ℕ, Measurable fun p : ℝ × (ℂ × Ω) =>
      pkClamp (drvW X) (drvζ X) (goodSet P X) (k : ℝ≥0) p.1 p.2 := fun k =>
    (measurable_pkW_clamp (contOn_goodSet hC) (adaptedBefore_drv hC) (measurableSet_goodSet hC)
      (k : ℝ≥0)).mono (sup_le_sup le_rfl (MeasurableSpace.comap_mono
        (prod_mono_right _ ((filt F P).le _)))) le_rfl
  refine measurable_of_tendsto_metrizable hk (tendsto_pi_nhds.2 fun p => ?_)
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop ⌈p.1⌉₊] with k hk
  have hpk : p.1 ≤ ((k : ℝ≥0) : ℝ) := by
    simp only [NNReal.coe_natCast]
    exact (Nat.le_ceil p.1).trans (by exact_mod_cast hk)
  simp only [pkClamp, min_eq_left hpk]

section Prot

variable {ψ : HTest} {σ : Ω → ℝ≥0} {G : Set Ω} {δ R N : ℝ}

theorem IsProt.stopE_stop (hp : IsProt P F q w X B ψ σ G δ R N) :
    IsStoppingTime (filt F P) (stopE σ) := hp.stop

theorem IsProt.ae_mem (hp : IsProt P F q w X B ψ σ G δ R N) : ∀ᵐ ω ∂P, ω ∈ G := by
  rw [ae_iff]; exact hp.null

theorem measurable_thetaZ (hC : SignedCoupling q w P F X B h) (z : ℂ) (ω : Ω) :
    Measurable (thetaZ P X σ G z ω) := by
  have hpk : Measurable fun u : ℝ => pkW (drvW X) (drvζ X) (goodSet P X) u (z, ω) :=
    (measurable_pkW_joint hC).comp (measurable_id.prodMk measurable_const)
  by_cases hω : ω ∈ G
  · unfold thetaZ
    simp only [hω, true_and]
    exact Measurable.ite (measurableSet_lt ENNReal.measurable_ofReal measurable_const) hpk
      measurable_const
  · unfold thetaZ
    simp only [hω, false_and, ite_false]
    exact measurable_const

omit mΩ in
theorem below_inter_Ioi_subset (σ : Ω → ℝ≥0) (ω : Ω) :
    below (stopE σ) ω ∩ Ioi 0 ⊆ Ioc 0 (σ ω : ℝ) := fun u hu => by
  have := max_lt_of_ofReal_lt hu.1
  rw [max_eq_left (le_of_lt hu.2)] at this
  exact ⟨hu.2, this.le⟩

omit mΩ in
theorem volume_below_ne_top (σ : Ω → ℝ≥0) (ω : Ω) : volume (below (stopE σ) ω ∩ Ioi 0) ≠ ⊤ :=
  ((measure_mono (below_inter_Ioi_subset σ ω)).trans_lt measure_Ioc_lt_top).ne

/-- The tested Green energy of `θ_z` before `σ` is bounded. -/
theorem IsProt.setIntegral_thetaZ_sq_le (hp : IsProt P F q w X B ψ σ G δ R N)
    (hC : SignedCoupling q w P F X B h) {z : ℂ} (hz : z ∈ tsupport ψ) (ω : Ω) :
    ∫ u in below (stopE σ) ω ∩ Ioi 0, thetaZ P X σ G z ω u ^ 2 ≤ (2 / δ) ^ 2 * max N 0 := by
  by_cases hω : ω ∈ G
  · have hN : (σ ω : ℝ) ≤ max N 0 := ((hp.good ω hω).2.2.2.1).trans (le_max_left _ _)
    have hS := volume_below_ne_top σ ω
    have hint : IntegrableOn (fun u => thetaZ P X σ G z ω u ^ 2) (below (stopE σ) ω ∩ Ioi 0) :=
      integrableOn_of_abs_le ((measurable_thetaZ hC z ω).pow_const 2) hS (C := (2 / δ) ^ 2)
        fun u => by
          rw [abs_of_nonneg (sq_nonneg _), ← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) (hp.abs_thetaZ_le hz ω u) 2
    calc ∫ u in below (stopE σ) ω ∩ Ioi 0, thetaZ P X σ G z ω u ^ 2
        ≤ ∫ u in below (stopE σ) ω ∩ Ioi 0, (2 / δ) ^ 2 := by
          refine setIntegral_mono hint (integrableOn_const hS) fun u => ?_
          rw [← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) (hp.abs_thetaZ_le hz ω u) 2
      _ = (2 / δ) ^ 2 * volume.real (below (stopE σ) ω ∩ Ioi 0) := by
          rw [setIntegral_const, smul_eq_mul, mul_comm]
      _ ≤ (2 / δ) ^ 2 * max N 0 := by
          refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
          refine (measureReal_mono (below_inter_Ioi_subset σ ω) measure_Ioc_lt_top.ne).trans ?_
          rw [Real.volume_real_Ioc, sub_zero, max_eq_left (σ ω).coe_nonneg]
          exact hN
  · have e : ∀ u, thetaZ P X σ G z ω u = 0 := fun u => by simp [thetaZ, hω]
    simp only [e]
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, integral_zero]
    exact mul_nonneg (sq_nonneg _) (le_max_right _ _)

/-- **The pairing of the mean at a point with the limit `I_σ(ψ)`.** -/
theorem IsProt.integral_mean_mul_ilimF (hp : IsProt P F q w X B ψ σ G δ R N)
    (hC : SignedCoupling q w P F X B h) (hq : 0 < q) {z : ℂ} (hz : z ∈ tsupport ψ) :
    ∫ ω, couplingMean q (fun s : ℝ => drvW X s.toNNReal ω) ((σ ω : ℝ≥0) : ℝ)
        (uExt q w X ω (σ ω)) z * ilimF hC hp.stopE_stop ψ ω ∂P =
      ∫ ω, (∫ u in below (stopE σ) ω ∩ Ioi 0, integrand P X ψ ω u * thetaZ P X σ G z ω u) ∂P := by
  have : IsProbabilityMeasure P := hC.1
  have hzH : 0 < z.im := ψ.tsupport_subset hz
  have hσp : ∀ᵐ ω ∂P, ((σ ω : ℝ≥0) : ℝ≥0∞) < drvζ X ω ∧
      (∃ u, IsForwardSol (rpath (drvW X · ω)) z (σ ω) u) ∧
      δ ≤ (fwdMap (rpath (drvW X · ω)) (σ ω) z).im ∧ (σ ω : ℝ) ≤ N ∧
      ∀ s ≤ σ ω, |drvW X s ω| ≤ R ∧ |B s ω| ≤ R ∧ (∀ i, |drvL w X i s ω| ≤ R) ∧
        ∀ i, |drvR w X i s ω| ≤ R := by
    filter_upwards [hp.ae_mem] with ω hω
    obtain ⟨-, -, hσζ, hN, hR, hK⟩ := hp.good ω hω
    exact ⟨hσζ, (hK z hz).1, (hK z hz).2, hN, hR⟩
  obtain ⟨M, hM, hMae⟩ := exists_martingale_couplingMean_usualAugmentation (evol hC) hq hzH hp.stop
    hp.pos hσp (uExt q w X) (uExt_spec q w X)
  obtain ⟨M2, hM2, hM2ae⟩ := exists_martingale_couplingMean_mul_B_usualAugmentation (evol hC) hq hzH
    hp.stop hp.pos hσp (uExt q w X) (uExt_spec q w X)
  obtain ⟨C, hCb⟩ := exists_abs_meanVal_le (φ := ψ) ψ.tsupport_subset ψ.hasCompactSupport hp.pos
    (κ := q) (ρL := w.ρL) (ρR := w.ρR) (W := drvW X) (VL := drvL w X) (VR := drvR w X) (B := B)
    (ζ := drvζ X) (xL := w.xL) (xR := w.xR) (σ := σ) (R := R) (N := N)
  have hmeanG : ∀ ω ∈ G, ∀ t : ℝ≥0, |couplingMean q (fun s : ℝ => drvW X s.toNNReal ω)
      ((min t (σ ω) : ℝ≥0) : ℝ) (uExt q w X ω (min t (σ ω))) z| ≤ C := fun ω hω t => by
    rw [(hp.good ω hω).couplingMean_eq_meanVal ψ.tsupport_subset hz (min_le_right _ _)
      (uExt_spec q w X ω _)]
    exact hCb ω (hp.good ω hω) z hz _ (min_le_right _ _)
  have hMC : ∀ r, ∀ᵐ ω ∂P, |M r ω| ≤ C := fun r => by
    filter_upwards [hMae, hp.ae_mem] with ω h1 h2
    rw [h1 r]; exact hmeanG ω h2 r
  set N' : ℝ≥0 := N.toNNReal with hN'
  have hσN : ∀ ω ∈ G, σ ω ≤ N' := fun ω hω =>
    NNReal.le_toNNReal_of_coe_le (hp.good ω hω).2.2.2.1
  have hMN : ∀ T, N' ≤ T → M T =ᵐ[P] M N' := fun T hT => by
    filter_upwards [hMae, hp.ae_mem] with ω h1 h2
    rw [h1 T, h1 N', min_eq_right ((hσN ω h2).trans hT), min_eq_right (hσN ω h2)]
  set Y := stoppedProcess (noiseC P B) (stopE σ) with hYdef
  have hY : IsSqMart (filt F P) P Y (clockA (stopE σ)) := isSqMart_noiseC hC hp.stopE_stop
  have hrel : ∀ r, ∀ᵐ ω ∂P, M2 r ω = M r ω * Y r ω - driftT (thetaZ P X σ G z) (stopE σ) r ω :=
    fun r => by
      filter_upwards [hMae, hM2ae, hp.ae_mem] with ω h1 h2 h3
      rw [h2 r, h1 r, hYdef, stoppedNoise_eq (hp.sub h3).2, hp.driftT_thetaZ_eq hz h3]
  have hcross : HasCross (filt F P) P (M N') Y (thetaZ P X σ G z) (stopE σ) :=
    fun s t hst c hc Cc hcC => integral_mul_cross hY hM hMC hMN hM2 hrel hst hc hcC
  have hD : ∀ t, Integrable (driftT (thetaZ P X σ G z) (stopE σ) t) P := fun t => by
    have i1 := integrable_bdd_mul_ae ((hY.memLp t).integrable one_le_two)
      (hM.integrable t).aestronglyMeasurable (hMC t)
    refine (i1.sub (hM2.integrable t)).congr ?_
    filter_upwards [hrel t] with ω h
    simp only [Pi.sub_apply]; rw [h]; ring
  have hZ : MemLp (M N') 2 P := MemLp.of_bound (hM.integrable N').aestronglyMeasurable C
    ((hMC N').mono fun ω h => by rwa [Real.norm_eq_abs])
  have hθ : ∀ ω b, IntegrableOn (thetaZ P X σ G z ω) (Ioc 0 b) := fun ω b =>
    integrableOn_of_abs_le (measurable_thetaZ hC z ω) measure_Ioc_lt_top.ne (hp.abs_thetaZ_le hz ω)
  have hθ2 : ∀ ω, MemLp (thetaZ P X σ G z ω) 2 (volume.restrict (below (stopE σ) ω ∩ Ioi 0)) :=
    fun ω => memLp_two_of_abs_le (measurable_thetaZ hC z ω) (volume_below_ne_top σ ω)
      (hp.abs_thetaZ_le hz ω)
  have key := integral_mul_ilim hY (isIntegrand_coupling hC ψ) (ilimF_spec hC hp.stopE_stop ψ).2.1
    (ilimF_spec hC hp.stopE_stop ψ).1 hZ hcross hθ hD hθ2 (hp.setIntegral_thetaZ_sq_le hC hz)
  rw [← key]
  refine integral_congr_ae ?_
  filter_upwards [hMae, hp.ae_mem] with ω h1 h2
  rw [h1 N', min_eq_right (hσN ω h2)]

end Prot

end IGBlueprint.Lib.N2_2Integrand
