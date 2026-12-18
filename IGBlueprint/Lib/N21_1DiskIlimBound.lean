import IGBlueprint.Lib.N21_1DiskGaussLaw

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory InteractingSLE
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N21_1Pair

open IGBlueprint.Lib.N2_2Ito IGBlueprint.Lib.N2_2Avg
open IGBlueprint.Lib.N2_2Integrand (filt)

variable {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration ℝ≥0 mΩ}
  {X : Ω → Radial} {q μ : ℝ} {a : CircleWord} {B : ℝ≥0 → Ω → ℝ}

/-- The exact martingale bracket of Brownian motion stopped at any
augmented stopping time of the radial experiment. -/
theorem isSqMart_radial_stopped (hs : RadialSDE q μ a P F X B) (hBc : ∀ ω,Continuous (B · ω))
    {τ : Ω → ℝ≥0∞} (hτ : IsStoppingTime (filt F P) τ) :
    IsSqMart (filt F P) P (stoppedProcess B τ) (clockA τ) := by
  letI : IsProbabilityMeasure P := hs.1
  have hB := Ito.isFilteredBrownianReal_usualAugmentation hs.2.2.1
  have hh := isSqMart_stoppedNoise hB (fun t N hN h0 => Ito.measurableSet_usualAugmentation_of_null hN h0 t)
    (G := univ) MeasurableSet.univ (by simp) (fun ω _ => hBc ω) hτ
  have he : WholeField.noiseOn B univ=B := by funext t ω; simp [WholeField.noiseOn]
  rwa [he] at hh

/-- The stochastic integral limit obeys the initial disk Green energy
bound, uniformly over all augmented stops. -/
theorem diskIlim_eLpNorm_le (hq : 0<q) (ha : a.ordered)
    (hs : RadialSDE q μ a P F X B) (hLaw : P.map X=radial q μ a)
    (hc : ∀ ω,Continuous (X ω).W ∧ ∀ i,Continuous ((X ω).V i))
    (hBc : ∀ ω,Continuous (B · ω)) {τ : Ω → ℝ≥0∞} (hτ : IsStoppingTime (filt F P) τ)
    (φ : DiskTest) {J : Ω → ℝ}
    (hJ : TendstoInMeasure P (predSum (stoppedProcess B τ) (diskIntegrand a.data.length X φ)) atTop J) :
    eLpNorm J 2 P≤ENNReal.ofReal (Real.sqrt (greenCov D φ φ)) := by
  letI : IsProbabilityMeasure P := hs.1
  let g := diskIntegrand a.data.length X φ
  let Y := stoppedProcess B τ
  have hg := isIntegrand_radial hq ha hs hLaw hc φ
  have hX := isSqMart_radial_stopped hs hBc hτ
  have hS (n : ℕ) : MemLp (predSum Y g n) 2 P := hX.memLp_elemSum (hg.adapted n) (hg.abs_coef_le n)
  refine eLpNorm_le_of_tendstoInMeasure (Eventually.of_forall fun n => ?_) hJ (fun n => (hS n).1)
  rw [eLpNorm_two_eq_sqrt (hS n)]
  apply ENNReal.ofReal_le_ofReal
  apply Real.sqrt_le_sqrt
  have e := hX.integral_elemSum_mul_eq hτ.measurable' (hg.adapted n) (hg.adapted n) (hg.abs_coef_le n) (hg.abs_coef_le n)
  have e' : ∫ ω,predSum Y g n ω ^ 2 ∂P=∫ ω,(∫ u in below τ ω,stepF n (g ω) u ^ 2) ∂P := by
    simp only [sq]
    exact e
  rw [e']
  refine (integral_mono_of_nonneg (ae_of_all _ fun ω => setIntegral_nonneg_of_ae (ae_of_all _ fun u => sq_nonneg _))
    (integrable_const (greenCov D φ φ)) (ae_of_all _ fun ω => ?_)).trans (by simp)
  refine (setIntegral_le_integral ?_ (ae_of_all _ fun u => sq_nonneg _)).trans
    ((integral_stepF_sq_le n (hg.memLp ω)).trans (hg.bound ω))
  have hh := integrable_stepC_mul univ n n (avgB n (g ω)) (avgB n (g ω))
  rw [Measure.restrict_univ] at hh
  refine hh.congr (ae_of_all _ fun u => ?_)
  simp only [sq,stepF_eq_stepC]

/-- Uniform upper bound on each diagonal of the remaining Green form. -/
theorem diskVCov_le_initial {N : ℕ} (τ : Ω → ℝ≥0∞) (φ : DiskTest) (ω : Ω) :
    diskVCov N X τ φ φ ω≤greenCov D φ φ := by
  unfold diskVCov
  exact sub_le_self _ (setIntegral_nonneg_of_ae (ae_of_all _ fun u => mul_self_nonneg _))

/-- Continuity estimate for arbitrary finite or infinite remaining
covariance matrices, uniformly in the trajectory. -/
theorem diskVCov_abs_sub_le {N : ℕ} {ω : Ω} (hc : Continuous (X ω).W ∧ ∀ i,Continuous ((X ω).V i))
    (hInt : ∀ φ : DiskTest,MemLp (diskIntegrand N X φ ω) 2 (volume.restrict (Ioi 0)))
    (τ : Ω → ℝ≥0∞) (φ ψ : DiskTest) :
    |diskVCov N X τ φ φ ω-diskVCov N X τ ψ ψ ω|≤
      Real.sqrt (greenCov D (φ-ψ : DiskTest) (φ-ψ : DiskTest))*
        Real.sqrt (greenCov D (φ+ψ : DiskTest) (φ+ψ : DiskTest)) := by
  let Q : DiskTest → DiskTest → ℝ := fun φ ψ => diskVCov N X τ φ ψ ω
  have hsub (x y z : DiskTest) : Q (x-y) z=Q x z-Q y z := by
    have h := diskVCov_add_left hc hInt τ (x-y) y z
    rw [sub_add_cancel] at h
    change Q x z=Q (x-y) z+Q y z at h
    linarith
  have hadd (x y z : DiskTest) : Q x (y+z)=Q x y+Q x z := by
    unfold Q
    rw [diskVCov_comm τ x _,diskVCov_add_left hc hInt,diskVCov_comm τ y x,diskVCov_comm τ z x]
  have hsymm (x y : DiskTest) : Q x y=Q y x := diskVCov_comm τ x y
  have hpos (x : DiskTest) : 0≤Q x x := diskVCov_self_nonneg hc hInt τ x
  have hcs (x y : DiskTest) : (Q x y)^2≤Q x x*Q y y := by
    have hq' (t : ℝ) : 0≤Q y y*(t*t)+2*Q x y*t+Q x x := by
      have h := hpos (x+t • y)
      unfold Q at h
      rw [diskVCov_add_left hc hInt,diskVCov_smul_left hc hInt] at h
      change 0≤Q x (x+t • y)+t*Q y (x+t • y) at h
      rw [hadd,hadd,hsymm y x,hsymm x (t • y),hsymm y (t • y)] at h
      have he1 : Q (t • y) x=t*Q y x := diskVCov_smul_left hc hInt τ t y x
      have he2 : Q (t • y) y=t*Q y y := diskVCov_smul_left hc hInt τ t y y
      rw [he1,he2,hsymm y x] at h
      nlinarith
    have h := discrim_le_zero hq'
    rw [discrim] at h
    nlinarith
  have he : Q φ φ-Q ψ ψ=Q (φ-ψ) (φ+ψ) := by
    rw [hsub,hadd,hadd,hsymm ψ φ]
    ring
  change |Q φ φ-Q ψ ψ|≤_
  rw [he,← Real.sqrt_sq_eq_abs,← Real.sqrt_mul (disk_greenCov_self_nonneg RadGen.isOpen_D subset_rfl _)]
  apply Real.sqrt_le_sqrt
  refine (hcs _ _).trans ?_
  exact mul_le_mul (diskVCov_le_initial τ _ ω) (diskVCov_le_initial τ _ ω) (hpos _) (disk_greenCov_self_nonneg RadGen.isOpen_D subset_rfl _)

end IGBlueprint.Lib.N21_1Pair
