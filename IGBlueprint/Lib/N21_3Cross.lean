import IGBlueprint.Lib.N21_3Avg

set_option autoImplicit false
noncomputable section

open Complex Set Metric MeasureTheory TopologicalSpace

open SupercriticalConformalCovariance (IsConformalBijection)
open QuantumZipper (H greenH zeroGFFTestCov)
open QuantumZipper.CA (cayley cayleyInv)
open scoped ComplexConjugate

/-! # Node 21.3: the cross covariance with the averaging test (integrated Hadamard variation)

IG.tex 9195-9200 uses `dG_{fp} = −P_t(f) dt` for an arbitrary field test `f` against the radial
averaging test `p`. Its integrated form is proved here. For `U ⊆ ℍ`, `ψ : U → 𝔻` conformal with
`ψ(z) = 0`, a radial test `a ≥ 0` about `z` in `B̄(z, δ) ⊆ U` and any test `f` on `U`:

  `G_ℍ(f, a) − G_U(f, a) = (∫ a) ∫ f(x) greenDiff ψ z x dx`   (`zeroGFFTestCov_cross_sub`),

by the mean value property in the second variable only. For two domains with `ψᵢ(z) = 0`
(`zeroGFFTestCov_cross_sub_of_two`):

  `G_{U₂}(f, a) − G_{U₁}(f, a) = (∫ a) ∫ f(x) (log|ψ₁ x| − log|ψ₂ x|) dx`,

and in the disc with `Φ : U → 𝔻`, `Φ(0) = 0` (`zeroGFFTestCov_cross_disc_sub`):

  `G_𝔻(f, a) − G_U(f, a) = (∫ a) ∫ f(w) log|Φ(w)/w| dw`.

With `Φ = Φ_t` the comparison map of `N21_3Cmp`, the time derivative of `log|Φ_t(w)/w|` is the
real part of the radial Loewner vector field, the kernel `P_t`. -/

namespace IGBlueprint.Lib.N21_3

open InteractingSLE InteractingSLE.Sec6

/-- A test function on `U` from a smooth function with compact support in `U`. -/
def testOf {U : Opens ℂ} {f : ℂ → ℝ} (hf : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f)
    (hcs : HasCompactSupport f) (hts : tsupport f ⊆ U) : LQGMetric.TestOn U :=
  ⟨f, hf, hcs, hts⟩

theorem coe_testOf {U : Opens ℂ} {f : ℂ → ℝ} (hf : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f)
    (hcs : HasCompactSupport f) (hts : tsupport f ⊆ U) : ⇑(testOf hf hcs hts) = f := rfl

/-- Integrability of the Green integrand of a signed test against a nonnegative one. -/
theorem integrable_green_mul_signed {V : Opens ℂ} (hVH : (V : Set ℂ) ⊆ H) {m : ℂ → ℂ}
    (hm : QuantumZipper.K3.IsConformalOnto m V H) (f a : LQGMetric.TestOn V)
    (ha : ∀ x, 0 ≤ a x) :
    Integrable (fun p : ℂ × ℂ => f p.1 * a p.2 * greenH (m p.1) (m p.2))
      ((volume : Measure ℂ).prod volume) := by
  have hf0 : ∀ x ∉ (V : Set ℂ), f x = 0 := fun x hx => f.zero_on_compl hx
  have hfn0 : ∀ x ∉ (V : Set ℂ), -f x = 0 := fun x hx => by rw [hf0 x hx, neg_zero]
  have ha0 : ∀ x ∉ (V : Set ℂ), a x = 0 := fun x hx => a.zero_on_compl hx
  obtain ⟨M1, R1, b1⟩ := LQGMetric.bddDens_test f.continuous f.hasCompactSupport
  obtain ⟨M2, R2, b2⟩ := LQGMetric.bddDens_test f.continuous.neg f.hasCompactSupport.neg
  obtain ⟨M3, R3, b3⟩ := LQGMetric.bddDens_test a.continuous a.hasCompactSupport
  have i1 := LQGMetric.integrable_greenDensProd hm f.continuous a.continuous hf0 ha0
    (LQGMetric.kerInt_ne_top hm hVH b1 b3)
  have i2 := LQGMetric.integrable_greenDensProd hm (g := fun x => a x) (f := fun x => -f x)
    f.continuous.neg a.continuous hfn0 ha0 (LQGMetric.kerInt_ne_top hm hVH b2 b3)
  refine (i1.sub i2).congr (Filter.Eventually.of_forall fun p => ?_)
  simp only [LQGMetric.greenDensProd, Pi.sub_apply]
  by_cases h1 : p.1 ∈ (V : Set ℂ)
  · by_cases h2 : p.2 ∈ (V : Set ℂ)
    · rw [QuantumZipper.K3.confMod_eqOn h1, QuantumZipper.K3.confMod_eqOn h2,
        max_eq_left (ha _)]
      rcases le_total 0 (f p.1) with h | h
      · rw [max_eq_left h, max_eq_right (by linarith)]; ring
      · rw [max_eq_right h, max_eq_left (by linarith)]; ring
    · simp [ha0 _ h2]
  · simp [hf0 _ h1]

/-- **The cross covariance with a radial test.** -/
theorem zeroGFFTestCov_cross_sub {U : Opens ℂ} (hUH : (U : Set ℂ) ⊆ H)
    {ψ : ℂ → ℂ} (hψ : IsConformalBijection ψ U (ball 0 1)) {z : ℂ}
    {δ : ℝ} (hδ : 0 ≤ δ) (hB : closedBall z δ ⊆ U) (fU aU : LQGMetric.TestOn U)
    (ha0 : ∀ x, 0 ≤ aU x) (hsupp : ∀ x, δ < ‖x - z‖ → aU x = 0)
    (hrad : ∀ (c : Circle) (y : ℂ), aU (z + c * y) = aU (z + y)) :
    zeroGFFTestCov upperHalfPlaneOpens fU aU - zeroGFFTestCov U fU aU =
      (∫ x, aU x) * ∫ x, fU x * greenDiff ψ z x ∧
    Integrable (fun x => (∫ x, aU x) * (fU x * greenDiff ψ z x)) := by
  set b : ℂ → ℝ := ⇑aU with hb
  set f : ℂ → ℝ := ⇑fU with hfdef
  set M := ∫ x, b x with hM
  have hsuppU : ∀ x, b x ≠ 0 → x ∈ (U : Set ℂ) := fun x hx => hB (by
    rw [mem_closedBall, dist_eq_norm]
    by_contra h
    exact hx (hsupp x (not_le.1 h)))
  have hfU : ∀ x, f x ≠ 0 → x ∈ (U : Set ℂ) := fun x hx => by
    by_contra h; exact hx (fU.zero_on_compl h)
  let bH : LQGMetric.TestOn upperHalfPlaneOpens :=
    ⟨aU, aU.contDiff, aU.hasCompactSupport, aU.tsupport_subset.trans hUH⟩
  let fH : LQGMetric.TestOn upperHalfPlaneOpens :=
    ⟨fU, fU.contDiff, fU.hasCompactSupport, fU.tsupport_subset.trans hUH⟩
  set m : ℂ → ℂ := cayleyInv ∘ ψ with hmdef
  have hmB : IsConformalBijection m U H :=
    isConformalBijection_comp isConformalBijection_cayleyInv hψ
  have hm : QuantumZipper.K3.IsConformalOnto m U H :=
    (isConformalBijection_iff_isConformalOnto U.isOpen).1 hmB
  have g1 := LQGMetric.zeroGFFTestCov_eq_green (V := upperHalfPlaneOpens) subset_rfl
    GFF.isConformalOnto_id_H fH bH
  have g2 := LQGMetric.zeroGFFTestCov_eq_green (V := U) hUH hm fU aU
  have i1 := integrable_green_mul_signed (V := upperHalfPlaneOpens) subset_rfl
    GFF.isConformalOnto_id_H fH bH (fun x => ha0 x)
  have i2 := integrable_green_mul_signed (V := U) hUH hm fU aU ha0
  have hfH : ⇑fH = f := rfl
  have hbH : ⇑bH = b := rfl
  rw [hfH, hbH] at g1 i1
  simp only [id] at g1 i1
  rw [show zeroGFFTestCov upperHalfPlaneOpens fU aU = zeroGFFTestCov upperHalfPlaneOpens fH bH
    from rfl, hfH, hbH, g1, g2, ← integral_sub i1 i2]
  have hae : (fun p : ℂ × ℂ => f p.1 * b p.2 * greenH p.1 p.2 -
      f p.1 * b p.2 * greenH (m p.1) (m p.2)) =ᵐ[(volume : Measure ℂ).prod volume]
      fun p => f p.1 * b p.2 * greenDiff ψ p.1 p.2 := by
    filter_upwards [LQGMetric.ae_ne_diag] with p hp
    by_cases h1 : f p.1 = 0
    · simp [h1]
    by_cases h2 : b p.2 = 0
    · simp [h2]
    rw [← mul_sub]
    congr 1
    exact greenH_sub_greenH_cayleyInv_eq_greenDiff hψ.2.injOn hψ.2.mapsTo (hfU _ h1)
      (hsuppU _ h2) hp
  have hint := (i1.sub i2).congr hae
  rw [integral_congr_ae hae, integral_prod _ hint]
  have hinner : ∀ x, ∫ y, f x * b y * greenDiff ψ x y = M * (f x * greenDiff ψ z x) := by
    intro x
    by_cases hx : f x = 0
    · simp [hx]
    have hxU := hfU x hx
    have hmv := integral_mul_radial U.isOpen
      (harmonicOnNhd_greenDiff U.isOpen hUH hψ.1 hψ.2.injOn hψ.2.mapsTo hxU) hB
      aU.continuous hsupp hrad
    have e : (fun y => f x * b y * greenDiff ψ x y) =
        fun y => f x * (greenDiff ψ y x * b y) := by
      funext y; rw [greenDiff_comm ψ x y]; ring
    rw [e, integral_const_mul, hmv]
    ring
  have hI := hint.integral_prod_left
  simp_rw [hinner] at hI ⊢
  exact ⟨integral_const_mul _ _, hI⟩

/-- `greenDiff ψ z x` for `ψ(z) = 0`, `x ≠ z` and `ψ(x) ≠ 0`. -/
theorem greenDiff_center {ψ : ℂ → ℂ} {z x : ℂ} (hψz : ψ z = 0) (hx : x ≠ z) (hψx : ψ x ≠ 0) :
    greenDiff ψ z x = Real.log ‖z - conj x‖ + Real.log ‖ψ x‖ - Real.log ‖x - z‖ := by
  have hd : ‖dslope ψ x z‖ = ‖ψ x‖ / ‖x - z‖ := by
    rw [dslope_of_ne _ (Ne.symm hx), slope_def_field, hψz, zero_sub, norm_div, norm_neg,
      norm_sub_rev]
  unfold greenDiff
  rw [hψz, zero_mul, sub_zero, norm_one, Real.log_one, sub_zero, hd,
    Real.log_div (norm_ne_zero_iff.2 hψx) (norm_ne_zero_iff.2 (sub_ne_zero.2 hx))]
  ring

/-- **Two domains.** -/
theorem zeroGFFTestCov_cross_sub_of_two {U₁ U₂ : Opens ℂ} (h₁ : (U₁ : Set ℂ) ⊆ H)
    (h₂ : (U₂ : Set ℂ) ⊆ H) (h₂₁ : (U₂ : Set ℂ) ⊆ U₁) {ψ₁ ψ₂ : ℂ → ℂ}
    (hψ₁ : IsConformalBijection ψ₁ U₁ (ball 0 1)) (hψ₂ : IsConformalBijection ψ₂ U₂ (ball 0 1))
    {z : ℂ} (hz₁ : ψ₁ z = 0) (hz₂ : ψ₂ z = 0) {δ : ℝ} (hδ : 0 ≤ δ) (hB : closedBall z δ ⊆ U₂)
    {f a : ℂ → ℝ} (hf : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f) (hfc : HasCompactSupport f)
    (hfs : tsupport f ⊆ U₂) (hac : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) a) (ha0 : ∀ x, 0 ≤ a x)
    (hsupp : ∀ x, δ < ‖x - z‖ → a x = 0)
    (hrad : ∀ (c : Circle) (y : ℂ), a (z + c * y) = a (z + y)) :
    zeroGFFTestCov U₂ f a - zeroGFFTestCov U₁ f a =
      (∫ x, a x) * ∫ x, f x * (Real.log ‖ψ₁ x‖ - Real.log ‖ψ₂ x‖) := by
  obtain ⟨e₁, i₁⟩ := zeroGFFTestCov_cross_sub h₁ hψ₁ hδ (hB.trans h₂₁)
    (testOf hf hfc (hfs.trans h₂₁)) (ballTest hac hsupp (hB.trans h₂₁)) ha0 hsupp hrad
  obtain ⟨e₂, i₂⟩ := zeroGFFTestCov_cross_sub h₂ hψ₂ hδ hB
    (testOf hf hfc hfs) (ballTest hac hsupp hB) ha0 hsupp hrad
  simp only [coe_testOf, coe_ballTest] at e₁ e₂ i₁ i₂
  set M := ∫ x, a x
  have hzU₂ : z ∈ (U₂ : Set ℂ) := hB (mem_closedBall_self hδ)
  have hpt : ∀ᵐ x, f x * (greenDiff ψ₁ z x - greenDiff ψ₂ z x) =
      f x * (Real.log ‖ψ₁ x‖ - Real.log ‖ψ₂ x‖) := by
    have hne : ∀ᵐ x : ℂ, x ≠ z := by
      rw [ae_iff]; simp [measure_singleton]
    filter_upwards [hne] with x hx
    by_cases hfx : f x = 0
    · simp [hfx]
    have hx₂ : x ∈ (U₂ : Set ℂ) := hfs (subset_tsupport f hfx)
    have hψ₂x : ψ₂ x ≠ 0 := fun h =>
      hx (hψ₂.2.injOn hx₂ hzU₂ (h.trans hz₂.symm))
    have hψ₁x : ψ₁ x ≠ 0 := fun h =>
      hx (hψ₁.2.injOn (h₂₁ hx₂) (h₂₁ hzU₂) (h.trans hz₁.symm))
    rw [greenDiff_center hz₁ hx hψ₁x, greenDiff_center hz₂ hx hψ₂x]
    ring
  by_cases hM : M = 0
  · rw [hM, zero_mul] at e₁ e₂ ⊢
    linarith
  have j₁ : Integrable (fun x => f x * greenDiff ψ₁ z x) :=
    (i₁.const_mul M⁻¹).congr (.of_forall fun x => by simp only; field_simp)
  have j₂ : Integrable (fun x => f x * greenDiff ψ₂ z x) :=
    (i₂.const_mul M⁻¹).congr (.of_forall fun x => by simp only; field_simp)
  have hsub : (∫ x, f x * greenDiff ψ₁ z x) - ∫ x, f x * greenDiff ψ₂ z x =
      ∫ x, f x * (Real.log ‖ψ₁ x‖ - Real.log ‖ψ₂ x‖) := by
    rw [← integral_sub j₁ j₂]
    exact integral_congr_ae (hpt.mono fun x hx => by simp only; rw [← hx]; ring)
  rw [← hsub]
  linear_combination e₁ - e₂

theorem zeroGFFTestCov_translate_cross (D : Set ℂ) (c : ℂ) {f a : ℂ → ℝ} (hfc : Continuous f)
    (hac : Continuous a) :
    zeroGFFTestCov ((fun z => z - c) ⁻¹' D) (fun z => f (z - c)) (fun z => a (z - c)) =
      zeroGFFTestCov D f a := by
  have h := WholeField.zeroGFFTestCov_comp_add c ((fun z => z - c) ⁻¹' D)
    (ρ := fun z => f (z - c)) (σ := fun z => a (z - c))
    (hfc.comp (continuous_sub_right c)) (hac.comp (continuous_sub_right c))
  simp only [add_sub_cancel_right] at h
  rw [← h]
  congr 1
  ext z; simp

/-- **The disc.** For `Φ : U → 𝔻` conformal with `Φ(0) = 0`, a radial test `a ≥ 0` about `0` and
a test `f` on `U`: `G_𝔻(f, a) − G_U(f, a) = (∫ a) ∫ f(x) (log|Φ x| − log|x|) dx`. -/
theorem zeroGFFTestCov_cross_disc_sub {U : Set ℂ} (hU : IsOpen U) (hUD : U ⊆ ball 0 1)
    {Φ : ℂ → ℂ} (hΦ : IsConformalBijection Φ U (ball 0 1)) (hΦ0 : Φ 0 = 0) {δ : ℝ} (hδ : 0 ≤ δ)
    (hB : closedBall 0 δ ⊆ U) {f a : ℂ → ℝ} (hf : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f)
    (hfc : HasCompactSupport f) (hfs : tsupport f ⊆ U)
    (hac : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) a) (ha0 : ∀ x, 0 ≤ a x)
    (hsupp : ∀ x, δ < ‖x‖ → a x = 0) (hrad : ∀ (c : Circle) (y : ℂ), a (c * y) = a y) :
    zeroGFFTestCov (ball 0 1) f a - zeroGFFTestCov U f a =
      (∫ x, a x) * ∫ x, f x * (Real.log ‖Φ x‖ - Real.log ‖x‖) := by
  set c := shiftH
  let U₁ : Opens ℂ := ⟨(fun z => z - c) ⁻¹' ball 0 1, isOpen_ball.preimage (continuous_sub_right c)⟩
  let U₂ : Opens ℂ := ⟨(fun z => z - c) ⁻¹' U, hU.preimage (continuous_sub_right c)⟩
  have hd : DifferentiableOn ℂ (fun z => z - c) univ :=
    (differentiable_id.sub_const c).differentiableOn
  have hψ₂ : IsConformalBijection (fun z => Φ (z - c)) U₂ (ball 0 1) :=
    ⟨hΦ.1.comp (hd.mono (subset_univ _)) (fun _ h => h), hΦ.2.comp (bijOn_sub_preimage U c)⟩
  have hψ₁ : IsConformalBijection (fun z => z - c) U₁ (ball 0 1) :=
    ⟨hd.mono (subset_univ _), bijOn_sub_preimage (ball 0 1) c⟩
  have hB' : closedBall c δ ⊆ (fun z => z - c) ⁻¹' U := fun x hx => hB (by
    rw [mem_closedBall, dist_eq_norm] at hx ⊢; simpa using hx)
  have hfs' : tsupport (fun x => f (x - c)) ⊆ (fun z => z - c) ⁻¹' U := by
    rw [show (fun x => f (x - c)) = f ∘ (Homeomorph.subRight c) from rfl,
      tsupport_comp_eq_preimage]
    exact preimage_mono hfs
  have key := zeroGFFTestCov_cross_sub_of_two (U₁ := U₁) (U₂ := U₂)
    (preimage_sub_shiftH_subset_H subset_rfl) (preimage_sub_shiftH_subset_H hUD)
    (fun x hx => hUD hx) hψ₁ hψ₂ (z := c) (by simp) (by simp [hΦ0]) hδ hB'
    (f := fun x => f (x - c)) (a := fun z => a (z - c))
    (hf.comp (contDiff_id.sub contDiff_const))
    (hfc.comp_homeomorph (Homeomorph.subRight c)) hfs'
    (hac.comp (contDiff_id.sub contDiff_const))
    (fun x => ha0 _) (fun x hx => hsupp _ hx)
    (fun u y => by simp only [add_sub_cancel_left]; exact hrad u y)
  change zeroGFFTestCov ((fun z => z - c) ⁻¹' U) (fun z => f (z - c)) (fun z => a (z - c))
    - zeroGFFTestCov ((fun z => z - c) ⁻¹' ball 0 1) (fun z => f (z - c)) (fun z => a (z - c))
    = _ at key
  rw [zeroGFFTestCov_translate_cross U c hf.continuous hac.continuous,
    zeroGFFTestCov_translate_cross (ball 0 1) c hf.continuous hac.continuous,
    integral_sub_right_eq_self a c,
    integral_sub_right_eq_self (fun x => f x * (Real.log ‖x‖ - Real.log ‖Φ x‖)) c] at key
  have hneg : ∫ x, f x * (Real.log ‖Φ x‖ - Real.log ‖x‖) =
      -∫ x, f x * (Real.log ‖x‖ - Real.log ‖Φ x‖) := by
    rw [← integral_neg]; congr 1; funext x; ring
  rw [hneg]
  linear_combination -key

end IGBlueprint.Lib.N21_3
