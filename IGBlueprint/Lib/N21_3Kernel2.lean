import IGBlueprint.Lib.N21_3Cross
import IGBlueprint.Lib.N21_3Fixed

set_option autoImplicit false
noncomputable section

open Complex Set Metric MeasureTheory TopologicalSpace Function
open SupercriticalConformalCovariance (IsConformalBijection confPushTest)
open QuantumZipper (H greenH zeroGFFTestCov)
open QuantumZipper.CA (cayley cayleyInv)
open scoped ComplexConjugate

/-! # Node 21.3: the variance of a test that is radial in another coordinate

`zeroGFFTestCov_cross_sub` (N21_3Cross) needs one test radial in the ambient coordinate. For the
fixed test of the printed route (IG.tex 9160-9170), radial in the reciprocal coordinate, both
slots are general. Here:

* `zeroGFFTestCov_sub_kernel`: for `U ⊆ ℍ`, `ψ : U → 𝔻` conformal and tests `f`, `a ≥ 0`,
  `G_ℍ(f, a) − G_U(f, a) = ∬ f(x) a(y) greenDiff ψ x y`, with the integrand integrable;
* `zeroGFFTestCov_sub_two`: for `U₂ ⊆ U₁ ⊆ ℍ`,
  `G_{U₁}(f, a) − G_{U₂}(f, a) = ∬ f a (greenDiff ψ₂ − greenDiff ψ₁)`;
* `integral_prod_radial`: for a kernel `K` harmonic in each variable on `V`, an analytic
  `Λ : Z → V` and a radial `b` about `0` with `B̄(0, δ) ⊆ Z`, a test `q` with
  `∫ u q = ∫ (u ∘ Λ) b` has `∬ q(x) q(y) K(x, y) = (∫ b)² K(Λ 0, Λ 0)` (two changes of variables
  and two mean values);
* `zeroGFFTestCov_sub_radial`: the resulting variance difference for `U₂ ⊆ U₁ ⊆ ℍ`. -/

namespace IGBlueprint.Lib.N21_3

open InteractingSLE InteractingSLE.Sec6

/-- **The covariance difference as a kernel integral**, for two general tests. -/
theorem zeroGFFTestCov_sub_kernel {U : Opens ℂ} (hUH : (U : Set ℂ) ⊆ H)
    {ψ : ℂ → ℂ} (hψ : IsConformalBijection ψ U (ball 0 1)) (fU aU : LQGMetric.TestOn U)
    (ha0 : ∀ x, 0 ≤ aU x) :
    zeroGFFTestCov upperHalfPlaneOpens fU aU - zeroGFFTestCov U fU aU =
      ∫ p, fU p.1 * aU p.2 * greenDiff ψ p.1 p.2 ∂((volume : Measure ℂ).prod volume) ∧
    Integrable (fun p : ℂ × ℂ => fU p.1 * aU p.2 * greenDiff ψ p.1 p.2)
      ((volume : Measure ℂ).prod volume) := by
  set b : ℂ → ℝ := ⇑aU with hb
  set f : ℂ → ℝ := ⇑fU with hfdef
  have hbU : ∀ x, b x ≠ 0 → x ∈ (U : Set ℂ) := fun x hx => by
    by_contra h; exact hx (aU.zero_on_compl h)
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
      (hbU _ h2) hp
  exact ⟨integral_congr_ae hae, (i1.sub i2).congr hae⟩

/-- **Two nested domains.** -/
theorem zeroGFFTestCov_sub_two {U₁ U₂ : Opens ℂ} (h₁ : (U₁ : Set ℂ) ⊆ H)
    (h₂₁ : (U₂ : Set ℂ) ⊆ U₁) {ψ₁ ψ₂ : ℂ → ℂ}
    (hψ₁ : IsConformalBijection ψ₁ U₁ (ball 0 1)) (hψ₂ : IsConformalBijection ψ₂ U₂ (ball 0 1))
    (f a : LQGMetric.TestOn U₂) (ha0 : ∀ x, 0 ≤ a x) :
    zeroGFFTestCov U₁ f a - zeroGFFTestCov U₂ f a =
      ∫ p, f p.1 * a p.2 * (greenDiff ψ₂ p.1 p.2 - greenDiff ψ₁ p.1 p.2)
        ∂((volume : Measure ℂ).prod volume) ∧
    Integrable (fun p : ℂ × ℂ => f p.1 * a p.2 * (greenDiff ψ₂ p.1 p.2 - greenDiff ψ₁ p.1 p.2))
      ((volume : Measure ℂ).prod volume) := by
  let f₁ : LQGMetric.TestOn U₁ := ⟨f, f.contDiff, f.hasCompactSupport, f.tsupport_subset.trans h₂₁⟩
  let a₁ : LQGMetric.TestOn U₁ := ⟨a, a.contDiff, a.hasCompactSupport, a.tsupport_subset.trans h₂₁⟩
  obtain ⟨e₁, i₁⟩ := zeroGFFTestCov_sub_kernel h₁ hψ₁ f₁ a₁ ha0
  obtain ⟨e₂, i₂⟩ := zeroGFFTestCov_sub_kernel (h₂₁.trans h₁) hψ₂ f a ha0
  have hf : ⇑f₁ = ⇑f := rfl
  have ha : ⇑a₁ = ⇑a := rfl
  rw [hf, ha] at e₁ i₁
  have hint := i₂.sub i₁
  refine ⟨?_, hint.congr (Filter.Eventually.of_forall fun p => by simp only [Pi.sub_apply]; ring)⟩
  rw [show (fun p : ℂ × ℂ => f p.1 * a p.2 * (greenDiff ψ₂ p.1 p.2 - greenDiff ψ₁ p.1 p.2)) =
      fun p => f p.1 * a p.2 * greenDiff ψ₂ p.1 p.2 - f p.1 * a p.2 * greenDiff ψ₁ p.1 p.2 from
      funext fun p => by ring, integral_sub i₂ i₁, ← e₁, ← e₂]
  ring

/-- **Two changes of variables and two mean values.** `q` is the push of `b` by `Λ` in the weak
sense `∫ u q = ∫ (u ∘ Λ) b`. -/
theorem integral_prod_radial {Z V : Set ℂ} (hZ : IsOpen Z) (hV : IsOpen V) {Λ : ℂ → ℂ}
    (hΛa : ∀ z ∈ Z, AnalyticAt ℂ Λ z) (hΛm : MapsTo Λ Z V)
    {K : ℂ → ℂ → ℝ} (hK1 : ∀ y ∈ V, InnerProductSpace.HarmonicOnNhd (fun x => K x y) V)
    (hKs : ∀ x y, K x y = K y x) {q b : ℂ → ℝ}
    (hq : ∀ u : ℂ → ℝ, ∫ y, u y * q y = ∫ x, u (Λ x) * b x) (hqV : ∀ x ∉ V, q x = 0)
    (hbc : Continuous b) {δ : ℝ} (hδ : 0 ≤ δ)
    (hB : closedBall (0 : ℂ) δ ⊆ Z) (hsupp : ∀ x, δ < ‖x‖ → b x = 0)
    (hrad : ∀ (c : Circle) (y : ℂ), b (c * y) = b y)
    (hint : Integrable (fun p : ℂ × ℂ => q p.1 * q p.2 * K p.1 p.2)
      ((volume : Measure ℂ).prod volume)) :
    ∫ p, q p.1 * q p.2 * K p.1 p.2 ∂((volume : Measure ℂ).prod volume) =
      (∫ z, b z) ^ 2 * K (Λ 0) (Λ 0) := by
  set M := ∫ z, b z
  have h0Z : (0 : ℂ) ∈ Z := hB (mem_closedBall_self hδ)
  have hmv : ∀ y ∈ V, ∫ z, K (Λ z) y * b z = K (Λ 0) y * M := by
    intro y hy
    have hg : InnerProductSpace.HarmonicOnNhd (fun z => K (Λ z) y) Z := fun z hz =>
      harmonicAt_comp hV (hK1 y hy) (hΛa z hz) (hΛm hz)
    exact integral_mul_radial hZ hg hB hbc
      (fun x hx => hsupp x (by rwa [sub_zero] at hx))
      (fun c y => by simp only [zero_add]; exact hrad c y)
  have hinner : ∀ x, ∫ y, q x * q y * K x y = q x * (K x (Λ 0) * M) := by
    intro x
    by_cases hx : q x = 0
    · simp [hx]
    have hxV : x ∈ V := by
      by_contra h; exact hx (hqV x h)
    have e1 : (fun y => q x * q y * K x y) = fun y => q x * (K y x * q y) := by
      funext y; rw [hKs x y]; ring
    rw [e1, integral_const_mul, hq, hmv x hxV, hKs]
  rw [integral_prod _ hint]
  simp_rw [hinner]
  have e2 : (fun x => q x * (K x (Λ 0) * M)) = fun x => M * (K x (Λ 0) * q x) := by
    funext x; ring
  rw [e2, integral_const_mul, hq, hmv (Λ 0) (hΛm h0Z)]
  ring

/-- **The variance difference of a weakly pushed radial test.** For `U₂ ⊆ U₁ ⊆ ℍ` with
conformal maps `ψᵢ : Uᵢ → 𝔻` vanishing at `Λ 0`, a test `q ≥ 0` on `U₂` with
`∫ u q = ∫ (u ∘ Λ) b` for a radial `b` about `0`, `Λ` analytic on `Z ⊇ B̄(0, δ)` into `U₂`:
`G_{U₁}(q, q) − G_{U₂}(q, q) = (∫ b)² (log|ψ₂'(Λ 0)| − log|ψ₁'(Λ 0)|)`. -/
theorem zeroGFFTestCov_sub_radial {U₁ U₂ : Opens ℂ} {Z : Set ℂ} (h₁ : (U₁ : Set ℂ) ⊆ H)
    (h₂₁ : (U₂ : Set ℂ) ⊆ U₁) {ψ₁ ψ₂ : ℂ → ℂ}
    (hψ₁ : IsConformalBijection ψ₁ U₁ (ball 0 1)) (hψ₂ : IsConformalBijection ψ₂ U₂ (ball 0 1))
    (hZ : IsOpen Z) {Λ : ℂ → ℂ} (hΛa : ∀ z ∈ Z, AnalyticAt ℂ Λ z) (hΛm : MapsTo Λ Z U₂)
    (h1 : ψ₁ (Λ 0) = 0) (h2 : ψ₂ (Λ 0) = 0)
    (q : LQGMetric.TestOn U₂) (hq0 : ∀ x, 0 ≤ q x) {b : ℂ → ℝ}
    (hq : ∀ u : ℂ → ℝ, ∫ y, u y * q y = ∫ x, u (Λ x) * b x) (hbc : Continuous b)
    {δ : ℝ} (hδ : 0 ≤ δ) (hB : closedBall (0 : ℂ) δ ⊆ Z) (hsupp : ∀ x, δ < ‖x‖ → b x = 0)
    (hrad : ∀ (c : Circle) (y : ℂ), b (c * y) = b y) :
    zeroGFFTestCov U₁ q q - zeroGFFTestCov U₂ q q =
      (∫ z, b z) ^ 2 * (Real.log ‖deriv ψ₂ (Λ 0)‖ - Real.log ‖deriv ψ₁ (Λ 0)‖) := by
  obtain ⟨e, hint⟩ := zeroGFFTestCov_sub_two h₁ h₂₁ hψ₁ hψ₂ q q hq0
  set K : ℂ → ℂ → ℝ := fun x y => greenDiff ψ₂ x y - greenDiff ψ₁ x y with hK
  have hK1 : ∀ y ∈ (U₂ : Set ℂ), InnerProductSpace.HarmonicOnNhd (fun x => K x y) U₂ := by
    intro y hy x hx
    exact (harmonicOnNhd_greenDiff U₂.isOpen (h₂₁.trans h₁) hψ₂.1 hψ₂.2.injOn hψ₂.2.mapsTo hy x
      hx).sub (harmonicOnNhd_greenDiff U₁.isOpen h₁ hψ₁.1 hψ₁.2.injOn hψ₁.2.mapsTo (h₂₁ hy) x
      (h₂₁ hx))
  have hKs : ∀ x y, K x y = K y x := fun x y => by
    simp only [hK, greenDiff_comm ψ₂ x y, greenDiff_comm ψ₁ x y]
  rw [e, integral_prod_radial hZ U₂.isOpen hΛa hΛm hK1 hKs hq (fun x hx => q.zero_on_compl hx)
    hbc hδ hB hsupp hrad hint]
  have hz : 0 < (Λ 0).im := h₁ (h₂₁ (hΛm (hB (mem_closedBall_self hδ))))
  simp only [hK, greenDiff_self hz h2, greenDiff_self hz h1]
  ring

end IGBlueprint.Lib.N21_3
