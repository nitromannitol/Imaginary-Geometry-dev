import IGBlueprint.Lib.N21_3CharMart

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric MeasureTheory Complex
open scoped Real

/-! # Node 21.3: the linear-mode means are martingales with bracket `−dG` (IG.tex (firstS))

For a mass-zero plane test `φ` every real multiple is resonant, so the conditional characters
`J[χ(ξφ) | 𝓡_u]` form a martingale in `u` (`exists_charMart`). If they are the Gaussian characters
`charGaussian(ξ m_u, ξ² V_u)`, then on every record set `A ∈ 𝓡_s` where `m, V` are bounded,
`∫_A m_t = ∫_A m_s` and `∫_A (m_t² + V_t) = ∫_A (m_s² + V_s)` (`setIntegral_mean_of_char`):
`m` is a martingale and `m² + V` is a martingale, i.e. `d⟨m⟩ = −dV`.

For the cosine and sine tests the conditional characters are given by `condExp_char_mode_re`,
`_im` with `V_u = greenCov(outside u)(φ, φ)` (`condExp_char_mode_re'`, `_im'`), so the linear
coefficient `J_u` of the mean (`first_eq`) has martingale real and imaginary parts
(`setIntegral_mode_re`, `setIntegral_mode_im`). -/

namespace IGBlueprint.Lib.N21_3

open IGBlueprint

variable {p : Seed} {J : Measure (PlanePair p)} (hJ : PlanePrescription p J)

theorem resonant_smul_of_mass_zero {φ : PlaneTest} (hφ : mass φ = 0) (ξ : ℝ) :
    resonant p.r (ξ • φ) := ⟨0, by
  simp only [mass, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
  rw [integral_const_mul, show ∫ z, φ z = mass φ from rfl, hφ]
  simp⟩

include hJ in
/-- **Martingale and bracket of a mean from its conditional characters.** -/
theorem setIntegral_mean_of_char {φ : PlaneTest} (hφ : mass φ = 0) {T : ℝ}
    {m V : ℝ → PlanePair p → ℝ}
    (hchar : ∀ (ξ u : ℝ), u ≤ T →
      J[fun x : PlanePair p => x.2.character (ξ • φ) | recFilt J p.ρ u] =ᵐ[J]
        fun x => charGaussian (ξ * m u x) (ξ ^ 2 * V u x))
    {s t : ℝ} (hst : s ≤ t) (htT : t ≤ T) {A : Set (PlanePair p)}
    (hA : MeasurableSet[recFilt J p.ρ s] A) {K : ℝ}
    (hb : ∀ x ∈ A, |m t x| ≤ K ∧ |V t x| ≤ K ∧ |m s x| ≤ K ∧ |V s x| ≤ K) :
    ∫ x in A, m t x ∂J = ∫ x in A, m s x ∂J ∧
      ∫ x in A, (m t x ^ 2 + V t x) ∂J = ∫ x in A, (m s x ^ 2 + V s x) ∂J := by
  haveI : IsProbabilityMeasure J := hJ.1
  obtain ⟨M, -, hmart⟩ := exists_charMart J hJ
  have hA' : MeasurableSet A := (recFilt J p.ρ).le s A hA
  have hm : ∀ u, u ≤ T → ∀ ξ : ℝ,
      AEStronglyMeasurable (fun x => charGaussian (ξ * m u x) (ξ ^ 2 * V u x)) J := fun u hu ξ =>
    (stronglyMeasurable_condExp.aestronglyMeasurable.mono ((recFilt J p.ρ).le u)).congr
      (hchar ξ u hu)
  refine setIntegral_eq_of_charGaussian hA' hb (hm t htT) (hm s (hst.trans htT)) fun ξ => ?_
  have hM := (hmart _ (resonant_smul_of_mass_zero hφ ξ)).1
  rw [← setIntegral_congr_ae hA' ((hchar ξ t htT).mono fun x hx _ => hx),
    ← setIntegral_congr_ae hA' ((hchar ξ s (hst.trans htT)).mono fun x hx _ => hx)]
  exact (hM.setIntegral_eq hst hA).symm

section Mode

variable {δ T : ℝ} (hδ0 : 0 ≤ δ) (hδ : δ < QuantumZipper.CA.Koebe.koebeCovConst * Real.exp (-T))
  {a : ℂ → ℝ} (hac : Continuous a) (hsupp : ∀ x, δ < ‖x‖ → a x = 0)
  (hrad : ∀ (c : Circle) (y : ℂ), a (c * y) = a y)

/-- The cosine-mode mean: `Im J_u / 2 · ∫ a|z|²` in terms of the chart. -/
def modeRe (p : Seed) (a : ℂ → ℝ) (u : ℝ) (x : PlanePair p) : ℝ :=
  (deriv (firstH x.1 p u) 0 * deriv (cInv x.1 u) 0).re / 2 * ∫ z, a z * ‖z‖ ^ 2

/-- The sine-mode mean: `Re J_u / 2 · ∫ a|z|²` in terms of the chart. -/
def modeIm (p : Seed) (a : ℂ → ℝ) (u : ℝ) (x : PlanePair p) : ℝ :=
  -((deriv (firstH x.1 p u) 0 * deriv (cInv x.1 u) 0).im / 2) * ∫ z, a z * ‖z‖ ^ 2

/-- The conditional variance of a plane test. -/
def modeVar (p : Seed) (φ : PlaneTest) (u : ℝ) (x : PlanePair p) : ℝ :=
  greenCov (x.1.outside u) φ φ

include hJ hδ hsupp in
theorem greenCov_mode_smul (bP : LQGMetric.TestOn puncPlane) {c : ℂ → ℝ}
    (hb : ∀ z, bP z = a z * c z) (ξ : ℝ) {u : ℝ} (hu : u ≤ T) :
    ∀ᵐ x ∂J, greenCov (x.1.outside u) (ξ • planeTest bP) (ξ • planeTest bP) =
      ξ ^ 2 * modeVar p (planeTest bP) u x := by
  filter_upwards [hJ.2.2.1] with x he
  have hB : tsupport bP ⊆ closedBall 0 δ :=
    tsupport_subset_closedBall (z := 0) fun y hy => by
      rw [hb, hsupp y (by rwa [sub_zero] at hy), zero_mul]
  exact greenCov_planeTest_smul (reciprocalDisk_inv he u) (isClosed_trace_of_admissible he u) bP
    (hB.trans (closedBall_subset_of_le he hδ hu)) ξ

include hJ hδ0 hδ hac hsupp hrad in
/-- **The cosine-mode mean is a martingale, with bracket `−dV`** (IG.tex (firstS)). -/
theorem setIntegral_mode_re (bP : LQGMetric.TestOn puncPlane) (hb : ∀ z, bP z = a z * z.re)
    {s t : ℝ} (hst : s ≤ t) (htT : t ≤ T) {A : Set (PlanePair p)}
    (hA : MeasurableSet[recFilt J p.ρ s] A) {K : ℝ}
    (hK : ∀ x ∈ A, |modeRe p a t x| ≤ K ∧ |modeVar p (planeTest bP) t x| ≤ K ∧
      |modeRe p a s x| ≤ K ∧ |modeVar p (planeTest bP) s x| ≤ K) :
    ∫ x in A, modeRe p a t x ∂J = ∫ x in A, modeRe p a s x ∂J ∧
      ∫ x in A, (modeRe p a t x ^ 2 + modeVar p (planeTest bP) t x) ∂J =
        ∫ x in A, (modeRe p a s x ^ 2 + modeVar p (planeTest bP) s x) ∂J := by
  refine setIntegral_mean_of_char hJ (mass_planeTest_re hrad bP hb) (T := T)
    (fun ξ u hu => ?_) hst htT hA hK
  filter_upwards [condExp_char_mode_re hJ hδ0 hδ hac hsupp hrad bP hb ξ hu,
    greenCov_mode_smul hJ hδ hsupp bP hb ξ hu] with x hx hv
  rw [hx, hv]; rfl

include hJ hδ0 hδ hac hsupp hrad in
/-- **The sine-mode mean is a martingale, with bracket `−dV`** (IG.tex (firstS)). -/
theorem setIntegral_mode_im (bP : LQGMetric.TestOn puncPlane) (hb : ∀ z, bP z = a z * z.im)
    {s t : ℝ} (hst : s ≤ t) (htT : t ≤ T) {A : Set (PlanePair p)}
    (hA : MeasurableSet[recFilt J p.ρ s] A) {K : ℝ}
    (hK : ∀ x ∈ A, |modeIm p a t x| ≤ K ∧ |modeVar p (planeTest bP) t x| ≤ K ∧
      |modeIm p a s x| ≤ K ∧ |modeVar p (planeTest bP) s x| ≤ K) :
    ∫ x in A, modeIm p a t x ∂J = ∫ x in A, modeIm p a s x ∂J ∧
      ∫ x in A, (modeIm p a t x ^ 2 + modeVar p (planeTest bP) t x) ∂J =
        ∫ x in A, (modeIm p a s x ^ 2 + modeVar p (planeTest bP) s x) ∂J := by
  refine setIntegral_mean_of_char hJ (mass_planeTest_im hrad bP hb) (T := T)
    (fun ξ u hu => ?_) hst htT hA hK
  filter_upwards [condExp_char_mode_im hJ hδ0 hδ hac hsupp hrad bP hb ξ hu,
    greenCov_mode_smul hJ hδ hsupp bP hb ξ hu] with x hx hv
  rw [hx, hv]; rfl

end Mode

end IGBlueprint.Lib.N21_3
