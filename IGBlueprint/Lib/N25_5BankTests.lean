import IGBlueprint.Lib.N25_5BankCovariance
import IGBlueprint.Lib.N26_6OddBase

/-! The actual frozen dyadic transverse tests, with squared norm of
order the reciprocal collar width and Green variance of order the
collar width on any surviving subdomain. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory Metric
open scoped ENNReal
open IGBlueprint QuantumZipper LQGMetric
open SupercriticalConformalCovariance

open scoped N25Bank

namespace IGBlueprint.Lib.N25_5BankTests

open N25_5BankRectangle N25_5BankPairing N25_5BankCovariance N26_6

/-- The straight rectangle is contained in the disk whose radius
exceeds the horizontal half-length plus collar width. -/
theorem bankRect_subset_ball {ρ e s : ℝ} (hρ : 0 ≤ ρ) (he : 0 ≤ e)
    (hs : ρ+e < s) : bankRect (-ρ) ρ e ⊆ ball 0 s := by
  intro z hz
  have hz' : z.re ∈ Ioc (-ρ) ρ ∧ z.im ∈ Ioc 0 e := hz
  have hx : |z.re| ≤ ρ := abs_le.2 ⟨hz'.1.1.le,hz'.1.2⟩
  have hy : |z.im| ≤ e := by rw [abs_of_pos hz'.2.1]; exact hz'.2.2
  exact mem_ball_zero_iff.2 ((Complex.norm_le_abs_re_add_abs_im z).trans_lt (by linarith))

/-- Compact support of the actual smooth transverse product, with a
positive lower vertical bound and reciprocal upper vertical bound. -/
theorem transverse_support {ψ : ℝ → ℝ} {ρ d : ℝ} (hd : 0 < d)
    (hψ : tsupport ψ ⊆ Ioo (-ρ) ρ) :
    tsupport (gb bb ψ d) ⊆ {z | z.re ∈ tsupport ψ ∧ z.im ∈ Icc (1/(2*d)) d⁻¹} := by
  have hclosed : IsClosed {z : ℂ | z.re ∈ tsupport ψ ∧ z.im ∈ Icc (1/(2*d)) d⁻¹} :=
    (isClosed_tsupport ψ).preimage Complex.continuous_re |>.inter (isClosed_Icc.preimage Complex.continuous_im)
  apply closure_minimal ?_ hclosed
  intro z hz
  have hx : z.re ∈ Function.support ψ := by
    by_contra h
    have hx0 : ψ z.re = 0 := not_not.mp h
    exact hz (by simp [gb,hx0])
  have hy : d*z.im ∈ Ioo (1/2:ℝ) 1 := by
    by_contra h
    exact hz (by simp [gb,bb_spec.2.1 _ h])
  refine ⟨subset_tsupport _ hx,⟨?_,?_⟩⟩
  · rw [div_le_iff₀ (by positivity)]
    linarith [hy.1]
  · rw [← one_div,le_div_iff₀ hd]
    linarith [hy.2]

/-- The transverse product lies in the actual width rectangle. -/
theorem transverse_support_rect {ψ : ℝ → ℝ} {ρ d : ℝ} (hd : 0 < d)
    (hψ : tsupport ψ ⊆ Ioo (-ρ) ρ) :
    tsupport (gb bb ψ d) ⊆ bankRect (-ρ) ρ d⁻¹ := by
  intro z hz
  obtain ⟨hx,hy⟩ := transverse_support hd hψ hz
  exact ⟨⟨(hψ hx).1,(hψ hx).2.le⟩,⟨(by positivity : 0 < 1/(2*d)).trans_le hy.1,hy.2⟩⟩

/-- The exact product is smooth. -/
theorem transverse_smooth {ψ : ℝ → ℝ} (hψ : smoothReal ψ) (d : ℝ) : smooth (gb bb ψ d) :=
  ((hψ.comp Complex.reCLM.contDiff).mul contDiff_const).mul
    (bb_spec.1.comp (contDiff_const.mul Complex.imCLM.contDiff))

/-- The exact transverse product has compact support. -/
theorem transverse_compact {ψ : ℝ → ℝ} {ρ d : ℝ} (hρ : 0 ≤ ρ) (hd : 0 < d)
    (hψ : tsupport ψ ⊆ Ioo (-ρ) ρ) : HasCompactSupport (gb bb ψ d) := by
  have hK : tsupport (gb bb ψ d) ⊆ closedBall (0 : ℂ) (ρ+d⁻¹) := by
    intro z hz
    have hz' : z.re ∈ Ioc (-ρ) ρ ∧ z.im ∈ Ioc 0 d⁻¹ := transverse_support_rect hd hψ hz
    have hx : |z.re| ≤ ρ := abs_le.2 ⟨hz'.1.1.le,hz'.1.2⟩
    have hy : |z.im| ≤ d⁻¹ := by rw [abs_of_pos hz'.2.1]; exact hz'.2.2
    exact mem_closedBall_zero_iff.2 ((Complex.norm_le_abs_re_add_abs_im z).trans (by linarith))
  exact (isCompact_closedBall _ _).of_isClosed_subset (isClosed_tsupport _) hK

/-- Exact squared norm of the normalized transverse product in
ordinary planar volume. -/
theorem transverse_integral_sq {ψ : ℝ → ℝ} {ρ d : ℝ} (hρ : 0 ≤ ρ) (hd : 0 < d)
    (hψ : Continuous ψ) (hψS : tsupport ψ ⊆ Ioo (-ρ) ρ) :
    ∫ z, (gb bb ψ d z)^2 = d*(∫ x in -ρ..ρ, (ψ x)^2)*(∫ y in (0:ℝ)..1, (bb y)^2) := by
  have hc : Continuous (fun z => (gb bb ψ d z)^2) :=
    (((hψ.comp Complex.continuous_re).mul continuous_const).mul
      (bb_spec.1.continuous.comp (continuous_const.mul Complex.continuous_im))).pow 2
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := bankRect (-ρ) ρ d⁻¹)
    (f := fun z => (gb bb ψ d z)^2) (fun z hz => by
      rw [image_eq_zero_of_notMem_tsupport (fun h => hz (transverse_support_rect hd hψS h)),zero_pow two_ne_zero]),
    integral_bankRect hc (by linarith) (inv_nonneg.2 hd.le)]
  have hrow (x : ℝ) : (∫ y in (0:ℝ)..d⁻¹, (gb bb ψ d ((x:ℂ)+y*Complex.I))^2) =
      d*(ψ x)^2*(∫ y in (0:ℝ)..1, (bb y)^2) := by
    have hz (y : ℝ) : gb bb ψ d ((x:ℂ)+y*Complex.I) = ψ x*d*bb (d*y) := by
      unfold gb
      simp
    have hpoint (y : ℝ) : (gb bb ψ d ((x:ℂ)+y*Complex.I))^2 = ((ψ x)^2*d^2)*(bb (d*y))^2 := by
      rw [hz]
      ring
    simp_rw [hpoint]
    rw [intervalIntegral.integral_const_mul,
      intervalIntegral.integral_comp_mul_left (f := fun t => bb t^2) hd.ne']
    simp only [mul_zero,mul_inv_cancel₀ hd.ne',smul_eq_mul]
    field_simp
    <;> ring
  simp_rw [hrow]
  rw [intervalIntegral.integral_mul_const,intervalIntegral.integral_const_mul]

/-- The genuine test used by the frozen boundary read agrees with
the smooth transverse product once the support fits inside the cap. -/
theorem bankTest_exact {ψ : ℝ → ℝ} {ρ r : ℝ} (hρ : 0 ≤ ρ)
    (hψ : smoothReal ψ) (hψS : tsupport ψ ⊆ Ioo (-ρ) ρ) {n : ℕ}
    (hn : ρ+((2:ℝ)^n)⁻¹ < r) :
    (bankTest (hCap r) ψ n : ℂ → ℝ) = gb bb ψ (2^n) := by
  have hd : (0:ℝ) < 2^n := by positivity
  have hRect := bankRect_subset_ball hρ (inv_nonneg.2 hd.le) hn
  have hU : tsupport (gb bb ψ (2^n)) ⊆ (hCap r : Set ℂ) := by
    show _ ⊆ interior (halfDisk r)
    rw [(N26_2.isOpen_halfDisk r).interior_eq]
    intro z hz
    have h := transverse_support_rect hd hψS hz
    have h' : z.re ∈ Ioc (-ρ) ρ ∧ z.im ∈ Ioc 0 ((2:ℝ)^n)⁻¹ := h
    exact ⟨h'.2.1,hRect h⟩
  exact funext (Classical.epsilon_spec
    (p := fun φ : Test (hCap r) => ∀ z, φ z = gb bb ψ (2^n) z)
    ⟨⟨gb bb ψ (2^n),transverse_smooth hψ _,transverse_compact hρ hd hψS,hU⟩,fun _ => rfl⟩)

/-- Green variance of the actual transverse test through an exposed
bank decreases geometrically, also for any smaller surviving window. -/
theorem bankTest_cov_decay {A B : Window} {r : ℝ} {f : ℂ → ℂ}
    (hf : BankChartHyp[points A, r, f]) (hBA : B ≤ A)
    {ψ : ℝ → ℝ} {ρ s : ℝ} (hρ : 0 ≤ ρ) (hψ : smoothReal ψ)
    (hψS : tsupport ψ ⊆ Ioo (-ρ) ρ) {n : ℕ} (hn : ρ+((2:ℝ)^n)⁻¹ < s) (hs : s < r) :
    let χ := confPushTest (bankBijection hf) (bankTest (hCap r) ψ n)
    0 ≤ greenCov (points B) χ χ ∧ greenCov (points B) χ χ ≤
      ((2*Real.pi)*(∫ x in -ρ..ρ, (ψ x)^2)*(∫ y in (0:ℝ)..1, (bb y)^2))*((2:ℝ)^n)⁻¹ := by
  dsimp only
  have hd : (0:ℝ) < 2^n := by positivity
  have hRect := bankRect_subset_ball hρ (inv_nonneg.2 hd.le) hn
  have hφ := bankTest_exact hρ hψ hψS (hn.trans hs)
  have hS : tsupport (bankTest (hCap r) ψ n : ℂ → ℝ) ⊆ bankRect (-ρ) ρ ((2:ℝ)^n)⁻¹ := by
    rw [hφ]
    exact transverse_support_rect hd hψS
  have h := bankPush_cov_le hf hBA (bankTest (hCap r) ψ n)
    (by linarith : -ρ ≤ ρ) (inv_nonneg.2 hd.le) hs hRect hS
  refine ⟨h.1,h.2.trans_eq ?_⟩
  rw [hφ]
  change 2*Real.pi*((2:ℝ)^n)⁻¹^2*(∫ z, (gb bb ψ (2^n) z)^2) = _
  rw [transverse_integral_sq hρ hd hψ.continuous hψS]
  field_simp
  <;> ring

end IGBlueprint.Lib.N25_5BankTests
