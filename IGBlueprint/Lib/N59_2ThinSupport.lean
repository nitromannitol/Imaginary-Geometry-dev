import IGBlueprint.Lib.N59_2RescaleTest
import IGBlueprint.Lib.N28_3MobiusRescaled
import IGBlueprint.Lib.N28_3MobiusBank
import IGBlueprint.RealReadings

set_option autoImplicit false
noncomputable section
open Set Filter Topology Complex Metric
namespace IGBlueprint.Lib.N59_2
open N28_3

theorem thinTest_support_compact {K : Set ℂ} (hK : IsCompact K)
    {Φ : PlaneTest} (hΦ : tsupport Φ⊆K) (n : ℕ) :
    tsupport (thinTest Φ n)⊆(fun z => restoreHeight (((2:ℝ)^n)⁻¹,z)) '' K := by
  let d := (2:ℝ)^n
  have hd : 0<d := by dsimp [d]; positivity
  let A := verticalScale d hd.ne'
  let T := fun z : ℂ => restoreHeight (d⁻¹,z)
  have hT : Continuous T := contDiff_restoreHeight.continuous.comp (continuous_const.prodMk continuous_id)
  apply closure_minimal _ (hK.image hT).isClosed
  intro z hz
  have he : thinTest Φ n z=d*Φ (A z) := by
    change d*Φ ((z.re:ℂ)+(d*z.im:ℝ)*I)=_
    have hEq : (z.re:ℂ)+(d*z.im:ℝ)*I=A z := by
      apply Complex.ext <;> simp [A]
    rw [hEq]
  have hΦ' : Φ (A z)≠0 := fun h => hz (by rw [he,h,mul_zero])
  exact ⟨A z,hΦ (subset_tsupport _ hΦ'),restoreHeight_verticalScale d hd z⟩

/-- Thin tests supported over a compact subinterval of a real collar
eventually belong to its open half-disk. -/
theorem thinTest_eventually_halfDisk {K : Set ℂ} (hK : IsCompact K)
    (hKH : K⊆H) {x ε : ℝ} (hε : 0<ε)
    (hKI : Complex.re '' K⊆Ioo (x-ε) (x+ε))
    (Φ : ℕ→PlaneTest) (hΦ : ∀ n,tsupport (Φ n)⊆K) :
    ∀ᶠ n in atTop,tsupport (thinTest (Φ n) n)⊆ball (x:ℂ) ε∩H := by
  let R := restoreHeight
  let O := R ⁻¹' ball (x:ℂ) ε
  have hO : IsOpen O := isOpen_ball.preimage contDiff_restoreHeight.continuous
  have hsub : ({0}:Set ℝ)×ˢK⊆O := by
    rintro ⟨t,z⟩ ⟨ht,hz⟩
    have ht' : t=0 := ht
    subst t
    have hzI := hKI (mem_image_of_mem _ hz)
    have he : R (0,z)=(z.re:ℂ) := by apply Complex.ext <;> simp [R]
    change R (0,z)∈ball (x:ℂ) ε
    rw [he,mem_ball,dist_eq_norm,←Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,abs_lt]
    constructor <;> linarith [hzI.1,hzI.2]
  obtain ⟨U,V,hU,hV,hU0,hVK,hUV⟩ := generalized_tube_lemma isCompact_singleton hK hO hsub
  have hlim : Tendsto (fun n : ℕ => ((2:ℝ)^n)⁻¹) atTop (𝓝 0) := by
    simpa only [inv_pow] using tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : 0≤(2:ℝ)⁻¹) (by norm_num : (2:ℝ)⁻¹<1)
  filter_upwards [hlim.eventually (hU.mem_nhds (hU0 (mem_singleton 0)))] with n hn
  intro z hz
  obtain ⟨w,hw,rfl⟩ := thinTest_support_compact hK (hΦ n) n hz
  refine ⟨hUV ⟨hn,hVK hw⟩,?_⟩
  change 0<(restoreHeight (((2:ℝ)^n)⁻¹,w)).im
  rw [restoreHeight_im]
  exact mul_pos (by positivity) (hKH hw)

end IGBlueprint.Lib.N59_2
