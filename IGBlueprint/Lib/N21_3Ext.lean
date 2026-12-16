import IGBlueprint.Lib.N21_3Avg
import SupercriticalConformalCovariance.GM24.Bridge

set_option autoImplicit false
noncomputable section

open Complex Set Metric MeasureTheory TopologicalSpace Filter Topology Function

open SupercriticalConformalCovariance (IsConformalBijection confPushTest)
open QuantumZipper (zeroGFFTestCov)
open SmallGammaGeodesics.CC (confPullFun confPullFun_of_mem confPullFun_of_notMem)

/-! # Node 21.3: harmonic averaging in an exterior chart

The plane form of the harmonic averaging step of 21.3. Let `F` map the punctured disc
`𝔻 \ {0}` conformally onto a plane domain `W₁` (the exterior chart at the base time `s`, sending
`0` to `∞`), let `W₂ = F(U \ {0})` for an open `U ⊆ 𝔻` containing `B̄(0, δ)` (the domain at a later
time `t`), and let `Φ : U → 𝔻` be conformal with `Φ(0) = 0`. For a radial test `a ≥ 0` supported in
an annulus `δ₀ ≤ |w| ≤ δ` and its push `p = F_* a` to the plane,

  `Var_{W₁}(p) − Var_{W₂}(p) = (∫ a)² log|Φ'(0)|`   (`zeroGFFTestCov_ext_sub`).

With `Φ = g_t⁻¹ ∘ g_s`, `g_r = 1/F_r`, `g_r'(0) = e^{-r}`, the chain rule gives
`log|Φ'(0)| = t − s` (`log_norm_deriv_eq_sub`): this is `G_pp(t) = G_pp(s) − (t − s)` of IG.tex. -/

namespace IGBlueprint.Lib.N21_3

/-- `invFunOn` on a smaller set agrees with `invFunOn` on a larger set where `F` is injective. -/
theorem invFunOn_eq_of_subset {F : ℂ → ℂ} {P P' : Set ℂ} (hinj : InjOn F P) (hPP : P' ⊆ P)
    {y : ℂ} (hy : y ∈ F '' P') : invFunOn F P' y = invFunOn F P y := by
  obtain ⟨x, hx, rfl⟩ := hy
  have h1 : ∃ x' ∈ P', F x' = F x := ⟨x, hx, rfl⟩
  have h2 : ∃ x' ∈ P, F x' = F x := ⟨x, hPP hx, rfl⟩
  exact hinj (hPP (invFunOn_mem h1)) (invFunOn_mem h2)
    ((invFunOn_eq h1).trans (invFunOn_eq h2).symm)

/-- **Restricting the source of a push.** -/
theorem coe_confPushTest_restrict {F : ℂ → ℂ} {P P' V V' : Opens ℂ}
    (hF : IsConformalBijection F P V) (hF' : IsConformalBijection F P' V')
    (hPP : (P' : Set ℂ) ⊆ P) (g : LQGMetric.TestOn P) (g' : LQGMetric.TestOn P')
    (hg : ⇑g = ⇑g') : ⇑(confPushTest hF' g') = ⇑(confPushTest hF g) := by
  funext y
  change confPullFun (invFunOn F (P' : Set ℂ)) V' g' y = confPullFun (invFunOn F (P : Set ℂ)) V g y
  have hV' : (V' : Set ℂ) = F '' P' := hF'.2.image_eq.symm
  have hV : (V : Set ℂ) = F '' P := hF.2.image_eq.symm
  by_cases hy : y ∈ (V' : Set ℂ)
  · have hyV : y ∈ (V : Set ℂ) := by
      rw [hV', ] at hy; rw [hV]; exact image_mono hPP hy
    rw [confPullFun_of_mem hy, confPullFun_of_mem hyV]
    have he : invFunOn F (P' : Set ℂ) =ᶠ[𝓝 y] invFunOn F (P : Set ℂ) :=
      eventuallyEq_of_mem (V'.isOpen.mem_nhds hy) fun y' hy' =>
        invFunOn_eq_of_subset hF.2.injOn hPP (hV' ▸ hy')
    rw [he.deriv_eq, he.eq_of_nhds, hg]
  · rw [confPullFun_of_notMem hy]
    by_cases hyV : y ∈ (V : Set ℂ)
    · rw [confPullFun_of_mem hyV]
      have hex : ∃ x ∈ (P : Set ℂ), F x = y := by rw [hV] at hyV; exact hyV
      have hx : invFunOn F (P : Set ℂ) y ∉ (P' : Set ℂ) := fun h =>
        hy (by rw [hV']; exact ⟨_, h, invFunOn_eq hex⟩)
      have : g (invFunOn F (P : Set ℂ) y) = 0 := by
        rw [hg]
        exact image_eq_zero_of_notMem_tsupport fun h => hx (g'.tsupport_subset h)
      rw [this, mul_zero]
    · rw [confPullFun_of_notMem hyV]

/-- The punctured unit disc. -/
def puncDisc : Opens ℂ := ⟨ball 0 1 \ {0}, isOpen_ball.sdiff isClosed_singleton⟩

theorem tsupport_subset_annulus {a : ℂ → ℝ} {δ₀ δ : ℝ} (hsupp : ∀ x, δ < ‖x‖ → a x = 0)
    (hin : ∀ x, ‖x‖ < δ₀ → a x = 0) : tsupport a ⊆ closedBall 0 δ ∩ {x | δ₀ ≤ ‖x‖} := by
  refine closure_minimal (fun x hx => ⟨?_, ?_⟩)
    (isClosed_closedBall.inter (isClosed_le continuous_const continuous_norm))
  · rw [mem_closedBall, dist_zero_right]
    by_contra h; exact hx (hsupp x (not_le.1 h))
  · show δ₀ ≤ ‖x‖
    by_contra h; exact hx (hin x (not_le.1 h))

/-- **Harmonic averaging in an exterior chart.** -/
theorem zeroGFFTestCov_ext_sub {W₁ W₂ : Opens ℂ} {F : ℂ → ℂ}
    (hF : IsConformalBijection F puncDisc W₁) {U : Set ℂ} (hU : IsOpen U) (hUD : U ⊆ ball 0 1)
    (hUW : F '' (U \ {0}) = W₂) {Φ : ℂ → ℂ} (hΦ : IsConformalBijection Φ U (ball 0 1))
    (hΦ0 : Φ 0 = 0) {δ₀ δ : ℝ} (hδ₀ : 0 < δ₀) (hδ : 0 ≤ δ) (hB : closedBall 0 δ ⊆ U) {a : ℂ → ℝ}
    (hac : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) a) (ha0 : ∀ x, 0 ≤ a x)
    (hsupp : ∀ x, δ < ‖x‖ → a x = 0) (hin : ∀ x, ‖x‖ < δ₀ → a x = 0)
    (hrad : ∀ (c : Circle) (y : ℂ), a (c * y) = a y) :
    ∃ p : ℂ → ℝ, zeroGFFTestCov W₁ p p - zeroGFFTestCov W₂ p p =
      (∫ x, a x) ^ 2 * Real.log ‖deriv Φ 0‖ ∧
      ∃ aP : LQGMetric.TestOn puncDisc, ⇑aP = a ∧ p = ⇑(confPushTest hF aP) := by
  have hts := tsupport_subset_annulus hsupp hin
  have hcs : HasCompactSupport a :=
    (isCompact_closedBall 0 δ).of_isClosed_subset (isClosed_tsupport a)
      (hts.trans inter_subset_left)
  have hts0 : tsupport a ⊆ U \ {0} := fun x hx =>
    ⟨hB (hts hx).1, fun h => by
      have h2 : δ₀ ≤ ‖x‖ := (hts hx).2
      rw [mem_singleton_iff.1 h, norm_zero] at h2
      linarith⟩
  have hBD : closedBall (0 : ℂ) δ ⊆ ball 0 1 := hB.trans hUD
  let P' : Opens ℂ := ⟨U \ {0}, hU.sdiff isClosed_singleton⟩
  have hPP : (P' : Set ℂ) ⊆ puncDisc := fun x hx => ⟨hUD hx.1, hx.2⟩
  let aP : LQGMetric.TestOn puncDisc :=
    ⟨a, hac, hcs, hts0.trans hPP⟩
  let aP' : LQGMetric.TestOn P' := ⟨a, hac, hcs, hts0⟩
  have hF' : IsConformalBijection F P' W₂ := by
    refine ⟨hF.1.mono hPP, ?_⟩
    rw [← hUW]
    exact (hF.2.injOn.mono hPP).bijOn_image
  refine ⟨⇑(confPushTest hF aP), ?_, aP, rfl, rfl⟩
  have c1 : zeroGFFTestCov W₁ (confPushTest hF aP) (confPushTest hF aP) =
      zeroGFFTestCov (ball 0 1) a a := by
    rw [SupercriticalConformalCovariance.ZBConformal.zeroGFFTestCov_conformal hF aP aP]
    exact zeroGFFTestCov_disc_diff_zero isOpen_ball subset_rfl hac hcs
      (hts0.trans (sdiff_subset_sdiff_left hUD))
  have c2 : zeroGFFTestCov W₂ (confPushTest hF aP) (confPushTest hF aP) =
      zeroGFFTestCov U a a := by
    rw [← coe_confPushTest_restrict hF hF' hPP aP aP' rfl,
      SupercriticalConformalCovariance.ZBConformal.zeroGFFTestCov_conformal hF' aP' aP']
    exact zeroGFFTestCov_disc_diff_zero hU hUD hac hcs hts0
  rw [c1, c2]
  exact zeroGFFTestCov_disc_sub hU hUD hΦ hΦ0 hδ hB hac ha0 hsupp hrad

/-- **The chain rule for the normalized charts.** If `g₂ ∘ Φ = g₁` near `0`, `Φ(0) = 0`,
`g₁'(0) = e^{-s}` and `g₂'(0) = e^{-t}`, then `log|Φ'(0)| = t − s`. -/
theorem log_norm_deriv_eq_sub {g₁ g₂ Φ : ℂ → ℂ} (hΦd : DifferentiableAt ℂ Φ 0) (hΦ0 : Φ 0 = 0)
    (hg₂ : DifferentiableAt ℂ g₂ 0) (heq : g₂ ∘ Φ =ᶠ[𝓝 0] g₁) {s t : ℝ}
    (h₁ : deriv g₁ 0 = (Real.exp (-s) : ℂ)) (h₂ : deriv g₂ 0 = (Real.exp (-t) : ℂ)) :
    Real.log ‖deriv Φ 0‖ = t - s := by
  have hg₂' : DifferentiableAt ℂ g₂ (Φ 0) := by rw [hΦ0]; exact hg₂
  have hc : deriv (g₂ ∘ Φ) 0 = deriv g₂ (Φ 0) * deriv Φ 0 := deriv_comp 0 hg₂' hΦd
  rw [heq.deriv_eq, h₁, hΦ0, h₂] at hc
  have hne : (Real.exp (-t) : ℂ) ≠ 0 := by exact_mod_cast (Real.exp_pos _).ne'
  have hΦ' : deriv Φ 0 = (Real.exp (t - s) : ℂ) := by
    rw [← mul_right_inj' hne, ← hc, ← ofReal_mul, ← Real.exp_add]
    congr 2; ring
  rw [hΦ', norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, Real.log_exp]

end IGBlueprint.Lib.N21_3
