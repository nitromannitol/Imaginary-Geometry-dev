import IGBlueprint.Lib.N21_1DiskCutoff

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory Metric
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N21_1Pair

open QuantumZipper QuantumZipper.K3 LQGMetric

/-- Bounded densities supported in a disk subdomain are admissible
for its zero-boundary Dirichlet space even at its boundary. -/
theorem disk_density_admissible {O : Set ℂ} (hO : IsOpen O) (hOD : O⊆D)
    {g : ℂ → ℝ≥0∞} (hgm : Measurable g) {M : ℝ≥0∞} (hM : M<⊤) (hgb : ∀ z,g z≤M)
    (hgO : ∀ z∉O,g z=0) : IsAdmissibleDual O (zeroSpace O) (volume.withDensity g) := by
  have hgD : ∀ z∉D,g z=0 := fun z hz => hgO z (fun h => hz (hOD h))
  have hf := isFiniteMeasure_withDensity_bdd hM hgb (R := 1) fun z hz =>
    hgD z (fun h => hz (Metric.ball_subset_closedBall h))
  have hK : IsCompact (closure O) := isCompact_of_isClosed_isBounded isClosed_closure
    ((Metric.isBounded_ball (x := (0:ℂ)) (r := 1)).subset hOD).closure
  obtain ⟨w,hw⟩ := exists_affOpens_one_subset_H (U := dWin) (by rw [show (dWin:Set ℂ)=D from points_diskWin,D];exact Metric.isBounded_ball)
  have hb := disk_density_bound hgm hM hgb hgD hw
  exact ⟨hf,⟨closure O,hK,subset_rfl,withDensity_compl_null isClosed_closure.measurableSet
    (fun z hz => hgO z (fun h => hz (subset_closure h)))⟩,
    ((dualNormSq_zeroSpace_mono hO hOD).trans hb.1).trans_lt hb.2⟩

/-- The dual Dirichlet norm of a bounded density converges under
smooth cutoffs which approach one at each point of the subdomain. -/
theorem disk_dualNormSq_cutoff_tendsto {O : Set ℂ} (hO : IsOpen O) (hOD : O⊆D)
    {g : ℂ → ℝ≥0∞} (hgm : Measurable g) {M : ℝ≥0∞} (hM : M<⊤) (hgb : ∀ z,g z≤M)
    {χ : ℕ → ℂ → ℝ} (hχm : ∀ n,Measurable (χ n)) (hχ : ∀ n z,χ n z∈Icc 0 1)
    (hχone : ∀ z∈O,∀ᶠ n in atTop,χ n z=1) :
    Tendsto (fun n => (dualNormSq O (zeroSpace O) (volume.withDensity fun z => ENNReal.ofReal (χ n z)*g z)).toReal)
      atTop (𝓝 (dualNormSq O (zeroSpace O) (volume.withDensity g)).toReal) := by
  let g₀ := O.indicator g
  let g₁ (n : ℕ) (z : ℂ) := ENNReal.ofReal (χ n z)*g₀ z
  let g₂ (n : ℕ) (z : ℂ) := ENNReal.ofReal (1-χ n z)*g₀ z
  have h₀m : Measurable g₀ := hgm.indicator hO.measurableSet
  have h₁m (n : ℕ) : Measurable (g₁ n) := (ENNReal.measurable_ofReal.comp (hχm n)).mul h₀m
  have h₂m (n : ℕ) : Measurable (g₂ n) := (ENNReal.measurable_ofReal.comp (measurable_const.sub (hχm n))).mul h₀m
  have h₀b (z : ℂ) : g₀ z≤M := (indicator_le_self _ _ _).trans (hgb z)
  have h₁b (n : ℕ) (z : ℂ) : g₁ n z≤M := by
    calc g₁ n z≤1*g₀ z := mul_le_mul' (by simpa using ENNReal.ofReal_le_ofReal (hχ n z).2) le_rfl
      _≤M := by simpa using h₀b z
  have h₂b (n : ℕ) (z : ℂ) : g₂ n z≤M := by
    calc g₂ n z≤1*g₀ z := mul_le_mul' (by simpa using ENNReal.ofReal_le_ofReal (show 1-χ n z≤1 by linarith [(hχ n z).1])) le_rfl
      _≤M := by simpa using h₀b z
  have h₀z (z : ℂ) (hz : z∉O) : g₀ z=0 := indicator_of_notMem hz _
  have h₁z (n : ℕ) (z : ℂ) (hz : z∉O) : g₁ n z=0 := by simp [g₁,h₀z z hz]
  have h₂z (n : ℕ) (z : ℂ) (hz : z∉O) : g₂ n z=0 := by simp [g₂,h₀z z hz]
  have h₁a (n : ℕ) := disk_density_admissible hO hOD (h₁m n) hM (h₁b n) (h₁z n)
  have h₂a (n : ℕ) := disk_density_admissible hO hOD (h₂m n) hM (h₂b n) (h₂z n)
  have hsplit (n : ℕ) : volume.withDensity g₀=volume.withDensity (g₁ n)+volume.withDensity (g₂ n) := by
    rw [← withDensity_add_left (h₁m n)]
    congr 1
    funext z
    change g₀ z=ENNReal.ofReal (χ n z)*g₀ z+ENNReal.ofReal (1-χ n z)*g₀ z
    rw [← add_mul,← ENNReal.ofReal_add (hχ n z).1 (sub_nonneg.2 (hχ n z).2)]
    simp
  have h₂lim (z : ℂ) : Tendsto (fun n => g₂ n z) atTop (𝓝 0) := by
    by_cases hz : z∈O
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [hχone z hz] with n hn
      simp [g₂,hn]
    · exact tendsto_const_nhds.congr fun n => (h₂z n z hz).symm
  have hzero := disk_dualNormSq_tendsto_zero hO hOD h₂m hM h₂b (fun n z hz => h₂z n z (fun h => hz (hOD h))) h₂lim
  have hzero' : Tendsto (fun n => Real.sqrt (dualNormSq O (zeroSpace O) (volume.withDensity (g₂ n))).toReal) atTop (𝓝 0) := by
    simpa using ((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hzero).sqrt
  let c := (dualNormSq O (zeroSpace O) (volume.withDensity g₀)).toReal
  let c₁ (n : ℕ) := (dualNormSq O (zeroSpace O) (volume.withDensity (g₁ n))).toReal
  have htri (n : ℕ) : |Real.sqrt c-Real.sqrt (c₁ n)|≤Real.sqrt (dualNormSq O (zeroSpace O) (volume.withDensity (g₂ n))).toReal := by
    change |Real.sqrt (dualNormSq O (zeroSpace O) (volume.withDensity g₀)).toReal-
      Real.sqrt (dualNormSq O (zeroSpace O) (volume.withDensity (g₁ n))).toReal|≤_
    rw [hsplit n]
    exact abs_sqrt_dualNormSq_add_sub_le (h₁a n) (h₂a n)
  have hd : Tendsto (fun n => Real.sqrt c-Real.sqrt (c₁ n)) atTop (𝓝 0) :=
    squeeze_zero_norm (fun n => by rw [Real.norm_eq_abs];exact htri n) hzero'
  have hs : Tendsto (fun n => Real.sqrt (c₁ n)) atTop (𝓝 (Real.sqrt c)) := by
    simpa only [sub_sub_cancel,sub_zero] using (tendsto_const_nhds (x := Real.sqrt c)).sub hd
  have hcl : Tendsto c₁ atTop (𝓝 c) := by
    have h := hs.pow 2
    simp only [c₁,c,Real.sq_sqrt ENNReal.toReal_nonneg] at h
    exact h
  -- The restriction to O does not affect pairings with its zero-space.
  have hres (d : ℂ → ℝ≥0∞) : dualNormSq O (zeroSpace O) (volume.withDensity d) =
      dualNormSq O (zeroSpace O) (volume.withDensity (O.indicator d)) := by
    unfold dualNormSq
    refine iSup_congr fun f => iSup_congr fun hf => ?_
    have he : ∫ z,f z ∂volume.withDensity d = ∫ z,f z ∂volume.withDensity (O.indicator d) := by
      rw [withDensity_indicator hO.measurableSet,← restrict_withDensity hO.measurableSet,setIntegral_eq_integral_of_forall_compl_eq_zero]
      intro z hz
      exact image_eq_zero_of_notMem_tsupport (fun h => hz (hf.1.2.2 h))
    rw [he]
  have he (n : ℕ) : O.indicator (fun z => ENNReal.ofReal (χ n z)*g z)=g₁ n := by
    funext z
    by_cases hz : z∈O <;> simp [g₁,g₀,hz]
  have hconst := hres g
  rw [hconst]
  refine hcl.congr fun n => ?_
  change c₁ n=(dualNormSq O (zeroSpace O) (volume.withDensity fun z => ENNReal.ofReal (χ n z)*g z)).toReal
  rw [hres,he]

/-- Polarization transfers the density convergence to covariance. -/
theorem disk_dualCov_cutoff_tendsto {O : Set ℂ} (hO : IsOpen O) (hOD : O⊆D)
    {g h : ℂ → ℝ≥0∞} (hgm : Measurable g) (hhm : Measurable h) {M N : ℝ≥0∞}
    (hM : M<⊤) (hN : N<⊤) (hgb : ∀ z,g z≤M) (hhb : ∀ z,h z≤N)
    {χ : ℕ → ℂ → ℝ} (hχm : ∀ n,Measurable (χ n)) (hχ : ∀ n z,χ n z∈Icc 0 1)
    (hχone : ∀ z∈O,∀ᶠ n in atTop,χ n z=1) :
    Tendsto (fun n => dualCov O (zeroSpace O)
      (volume.withDensity fun z => ENNReal.ofReal (χ n z)*g z)
      (volume.withDensity fun z => ENNReal.ofReal (χ n z)*h z)) atTop
      (𝓝 (dualCov O (zeroSpace O) (volume.withDensity g) (volume.withDensity h))) := by
  have h₁ := disk_dualNormSq_cutoff_tendsto hO hOD hgm hM hgb hχm hχ hχone
  have h₂ := disk_dualNormSq_cutoff_tendsto hO hOD hhm hN hhb hχm hχ hχone
  have h₃ := disk_dualNormSq_cutoff_tendsto hO hOD (hgm.add hhm) (ENNReal.add_lt_top.2 ⟨hM,hN⟩)
    (fun z => add_le_add (hgb z) (hhb z)) hχm hχ hχone
  have he (n : ℕ) : (volume.withDensity fun z => ENNReal.ofReal (χ n z)*(g+h) z)=
      (volume.withDensity fun z => ENNReal.ofReal (χ n z)*g z)+(volume.withDensity fun z => ENNReal.ofReal (χ n z)*h z) := by
    have hm : Measurable (fun z => ENNReal.ofReal (χ n z)*g z) := (ENNReal.measurable_ofReal.comp (hχm n)).mul hgm
    rw [← withDensity_add_left hm]
    congr 1
    funext z
    simp only [Pi.add_apply,mul_add]
  have ha := (h₃.sub h₁ |>.sub h₂).div_const 2
  unfold dualCov
  rw [← withDensity_add_left hgm]
  refine ha.congr fun n => ?_
  rw [he]

/-- Ambient signed test covariance converges as the tests are cut off
inside an arbitrary open subdomain that contains the covariance domain. -/
theorem disk_covariance_cutoff_tendsto {U : Window} (hUD : (U:Set ℂ)⊆D) {O : Set ℂ}
    (hO : IsOpen O) (hOU : O⊆U) (χ : ℕ → Test U) (hχ : ∀ n z,χ n z∈Icc 0 1)
    (hχone : ∀ z∈U,∀ᶠ n in atTop,χ n z=1) (φ ψ : DiskTest) :
    Tendsto (fun n => greenCov O (diskCutTestAmbient hUD (χ n) φ) (diskCutTestAmbient hUD (χ n) ψ)) atTop
      (𝓝 (greenCov O φ ψ)) := by
  have hχm (n : ℕ) : Measurable (χ n : ℂ → ℝ) := (χ n).continuous.measurable
  have hpair {f g : ℂ → ℝ} (hf : Continuous f) (hfc : HasCompactSupport f) (hg : Continuous g) (hgc : HasCompactSupport g) :
      Tendsto (fun n => dualCov O (zeroSpace O)
        (testMeasPos fun z => χ n z*f z) (testMeasPos fun z => χ n z*g z)) atTop
        (𝓝 (dualCov O (zeroSpace O) (testMeasPos f) (testMeasPos g))) := by
    obtain ⟨M,hm⟩ := hfc.exists_bound_of_continuous hf
    obtain ⟨N,hn⟩ := hgc.exists_bound_of_continuous hg
    have hMb (z : ℂ) : ENNReal.ofReal (f z)≤ENNReal.ofReal M := ENNReal.ofReal_le_ofReal ((le_abs_self _).trans (by simpa only [Real.norm_eq_abs] using hm z))
    have hNb (z : ℂ) : ENNReal.ofReal (g z)≤ENNReal.ofReal N := ENNReal.ofReal_le_ofReal ((le_abs_self _).trans (by simpa only [Real.norm_eq_abs] using hn z))
    have hh := disk_dualCov_cutoff_tendsto hO (hOU.trans hUD) (ENNReal.measurable_ofReal.comp hf.measurable)
      (ENNReal.measurable_ofReal.comp hg.measurable) ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top hMb hNb hχm hχ
      (fun z hz => hχone z (hOU hz))
    refine hh.congr fun n => ?_
    unfold testMeasPos
    simp only [ENNReal.ofReal_mul (hχ n _).1,Function.comp_apply]
  have hPP := hpair φ.continuous φ.hasCompactSupport ψ.continuous ψ.hasCompactSupport
  have hPN := hpair φ.continuous φ.hasCompactSupport ψ.continuous.neg ψ.hasCompactSupport.neg
  have hNP := hpair φ.continuous.neg φ.hasCompactSupport.neg ψ.continuous ψ.hasCompactSupport
  have hNN := hpair φ.continuous.neg φ.hasCompactSupport.neg ψ.continuous.neg ψ.hasCompactSupport.neg
  have hh := (hPP.sub hPN |>.sub hNP).add hNN
  refine hh.congr fun n => ?_
  unfold greenCov zeroGFFTestCov testMeasNeg
  change _ = dualCov O (zeroSpace O) (testMeasPos fun z => χ n z*φ z) (testMeasPos fun z => χ n z*ψ z)-
    dualCov O (zeroSpace O) (testMeasPos fun z => χ n z*φ z) (testMeasPos fun z => -(χ n z*ψ z))-
    dualCov O (zeroSpace O) (testMeasPos fun z => -(χ n z*φ z)) (testMeasPos fun z => χ n z*ψ z)+
    dualCov O (zeroSpace O) (testMeasPos fun z => -(χ n z*φ z)) (testMeasPos fun z => -(χ n z*ψ z))
  simp only [mul_neg,Pi.neg_apply]

end IGBlueprint.Lib.N21_1Pair
