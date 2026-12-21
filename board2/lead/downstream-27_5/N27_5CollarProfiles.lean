import IGBlueprint.Lib.N27_5CollarRescale
import IGBlueprint.Lib.N59_2ThinTest
import IGBlueprint.S04Path

/-! A fixed smooth cutoff on a rescaled bank controls all compactly
supported bounded profile families there. The test identity uses the
actual change of coordinates, including the factor of height. This
is the simultaneous input to local reflected chart comparisons. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal ContDiff Real Distributions
open LQGMetric InteractingSLE.Sobolev

namespace IGBlueprint.Lib.N27_5CollarProfiles
open N28_3 N27_5CollarRescale

/-- The actual test after compressing the vertical coordinate at a dyadic scale. -/
def localThin (Φ : PlaneTest) (n : ℕ) (z : ℂ) : ℝ :=
  let d := (2:ℝ)^n
  d*Φ (z.re+(d*z.im:ℝ)*Complex.I)

/-- A bound in the frozen real H³ convention also bounds the H² norm
used for local transverse noise. -/
theorem transverse_H2_le_real_H3 (Φ : PlaneTest) :
    InteractingSLE.Sobolev.sobolevSq 2 (Φ : ℂ→ℝ)≤
      ENNReal.ofReal (IGBlueprint.sobolevSq 3 Φ) := by
  have h23 : InteractingSLE.Sobolev.sobolevSq 2 (Φ : ℂ→ℝ)≤
      InteractingSLE.Sobolev.sobolevSq 3 (Φ : ℂ→ℝ) := by
    unfold InteractingSLE.Sobolev.sobolevSq
    refine lintegral_mono fun ξ=>ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_ (sq_nonneg _))
    unfold sobWeight
    exact Real.rpow_le_rpow_of_exponent_le (by positivity) (by norm_num)
  have hπ : (1:ℝ≥0∞)≤ENNReal.ofReal ((2*Real.pi)^2) := by
    rw [←ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (by nlinarith [Real.pi_gt_three])
  have h := N4_7Reg.sobolevSq_le_sobIG Φ.contDiff Φ.hasCompactSupport (s:=3) (by norm_num)
  calc
    _≤InteractingSLE.Sobolev.sobolevSq 3 (Φ : ℂ→ℝ) := h23
    _≤ENNReal.ofReal ((2*Real.pi)^2)*InteractingSLE.Sobolev.sobolevSq 3 (Φ : ℂ→ℝ) := by
      simpa only [one_mul] using mul_le_mul_right' hπ (InteractingSLE.Sobolev.sobolevSq 3 (Φ : ℂ→ℝ))
    _≤_ := h


/-- The same localized negative norm bounds every profile family on
the region where the chosen cutoff is constant. -/
theorem all_local_profiles_zero {U V : Window} (g : Fld U) (N : ℕ)
    (hGeo : ∀ n : ℕ, (verticalScale ((2:ℝ)^(n+N)) (by positivity)) ⁻¹' points V⊆points U)
    (ζ : Test V) {c : ℝ} (hc : 0<c) {K : Set ℂ} (hK : IsCompact K) (hKV : K⊆points V)
    (hflat : ∀ z∈K,ζ z=c)
    (hN : Tendsto (fun n=>negSobolevSq 2
      (localRescale ((2:ℝ)^(n+N)) (by positivity) (hGeo n) g) ζ) atTop (𝓝 0)) :
    ∀ (Φ : ℕ→PlaneTest) (hΦ : ∀ n,tsupport (Φ n)⊆K) (B : ℝ≥0∞),B≠⊤ →
      (∀ n,InteractingSLE.Sobolev.sobolevSq 2 (Φ n : ℂ→ℝ)≤B) →
      (∀ᶠ n in atTop,tsupport (localThin (Φ n) n)⊆points U) ∧
      Tendsto (fun n=>g (asTest U (localThin (Φ n) n))) atTop (𝓝 0) := by
  intro Φ hΦ B hB hnorm
  let d (n : ℕ) := (2:ℝ)^(n+N)
  have hd (n : ℕ) : 0<d n := by dsimp [d];positivity
  let A (n : ℕ) := verticalScale (d n) (hd n).ne'
  let T (n : ℕ) := localRescale (d n) (hd n) (hGeo n) g
  let φ (n : ℕ) : Test V :=
    ⟨Φ (n+N),(Φ (n+N)).contDiff,(Φ (n+N)).hasCompactSupport,(hΦ (n+N)).trans hKV⟩
  have heq (n : ℕ) : mulTest ζ (Φ (n+N)).contDiff = c • φ n := by
    ext z
    change ζ z*Φ (n+N) z=c*Φ (n+N) z
    by_cases hz : z∈K
    · rw [hflat z hz]
    · rw [image_eq_zero_of_notMem_tsupport (fun h=>hz (hΦ (n+N) h)),mul_zero,mul_zero]
  have ht := all_bounded_profiles_zero T ζ hN
    (fun n=> (Φ (n+N):ℂ→ℝ)) (fun n=>(Φ (n+N)).contDiff)
    (fun n=>(Φ (n+N)).hasCompactSupport) B hB (fun n=>hnorm (n+N))
  simp_rw [heq,map_smul,smul_eq_mul] at ht
  have hlim : Tendsto (fun n=>T n (φ n)) atTop (𝓝 0) := by
    have h := ht.const_mul c⁻¹
    simp only [mul_zero] at h
    refine h.congr fun n=>?_ 
    rw [←mul_assoc,inv_mul_cancel₀ hc.ne',one_mul]
  let ψ (n : ℕ) : Test U := d n • localComp (A n) (hGeo n) (φ n)
  have hψ (n : ℕ) : (ψ n : ℂ→ℝ)=localThin (Φ (n+N)) (n+N) := by
    funext z
    change d n*Φ (n+N) ((z.re:ℂ)+(d n*z.im:ℝ)*Complex.I)=_
    rfl
  have hs (n : ℕ) : tsupport (localThin (Φ (n+N)) (n+N))⊆points U := by
    rw [←hψ n]
    exact (ψ n).tsupport_subset
  refine ⟨?_,(tendsto_add_atTop_iff_nat N).1 ?_⟩
  · refine eventually_atTop.2 ⟨N,fun n hn=>?_⟩
    simpa only [Nat.sub_add_cancel hn] using hs (n-N)
  · refine hlim.congr fun n=>?_
    have he : asTest U (localThin (Φ (n+N)) (n+N))=ψ n := by
      ext z
      rw [N59_2.thin_asTest_apply (Φ (n+N)) (hd n) (hs n)]
      exact congrFun (hψ n).symm z
    rw [he]
    change d n*g (localComp (A n) (hGeo n) (φ n))=g (ψ n)
    rw [show ψ n=d n • localComp (A n) (hGeo n) (φ n) from rfl,map_smul,smul_eq_mul]

end IGBlueprint.Lib.N27_5CollarProfiles

#print axioms IGBlueprint.Lib.N27_5CollarProfiles.all_local_profiles_zero
#print axioms IGBlueprint.Lib.N27_5CollarProfiles.transverse_H2_le_real_H3
