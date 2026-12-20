import IGBlueprint.Lib.N21_3CenterChart
import IGBlueprint.Lib.N21_3Cmp
import IGBlueprint.Lib.N21_3Ray
import IGBlueprint.Lib.N21_3Avg
import IGBlueprint.Lib.N21_3Kern

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Function MeasureTheory
open scoped Real

open SupercriticalConformalCovariance (IsConformalBijection confPushTest)
open InnerProductSpace (HarmonicOnNhd HarmonicAt)

/-! # Node 21.3: the mean at the centre against a fixed test (IG.tex 9160-9170)

The printed route reads `N` with a fixed smooth radial test `p` on an annulus about `0` in the
reciprocal coordinate `z = 1/ζ`, inside the reciprocal image of the disc. In the plane the test is
its push `p̃` by the inversion (`invPlane`). Then (`integral_extMean_invPush`)

  `∫ extMean(ζ) p̃(ζ) dζ = N_s ∫ p`,  `N_s = harmonic(lifted)(0) + b s − π σ`.

* `harmonicAt_comp`: a harmonic function composed with a holomorphic map is harmonic (locally the
  real part of a holomorphic function, Mathlib `exists_analyticOnNhd_ball_re_eq`).
* In `z`, the mean is `meanDisc ∘ c` with `c` the inverse of `recipChart` on its image of the disc
  (`extMean_inv_eq`); it is harmonic there, with value `meanDisc 0 = N_s` at `0`.
* The radial mean value property (`integral_mul_radial`) and the conformal substitution
  (`integral_mul_confPushTest`) finish.

For the prescription (`apply_fixed`, `condExp_character_fixed`): a field represented on the
outside by `mean + n r` takes the value `(N_s + n r) ∫ p` at `p̃`, and for a resonant frequency `ξ`
(`r ξ ∫ p ∈ 2πℤ`) the conditional character of `ξ p̃` is `exp(i ξ N_s ∫ p − G(ξp̃, ξp̃)/2)`: the
integer `n` drops out. -/

namespace IGBlueprint.Lib.N21_3

open IGBlueprint

/-- A harmonic function composed with a holomorphic map is harmonic. -/
theorem harmonicAt_comp {f : ℂ → ℝ} {S : Set ℂ} (hS : IsOpen S) (hf : HarmonicOnNhd f S)
    {g : ℂ → ℂ} {z : ℂ} (hg : AnalyticAt ℂ g z) (hgz : g z ∈ S) : HarmonicAt (f ∘ g) z := by
  obtain ⟨R, hR, hRS⟩ := Metric.isOpen_iff.1 hS (g z) hgz
  obtain ⟨F, hF, hFe⟩ := (hf.mono hRS).exists_analyticOnNhd_ball_re_eq
  have hFg : AnalyticAt ℂ (F ∘ g) z := (hF (g z) (mem_ball_self hR)).comp hg
  have hev : (fun w => (F (g w)).re) =ᶠ[𝓝 z] f ∘ g := by
    have : ∀ᶠ w in 𝓝 z, g w ∈ ball (g z) R :=
      hg.continuousAt.preimage_mem_nhds (isOpen_ball.mem_nhds (mem_ball_self hR))
    filter_upwards [this] with w hw using hFe hw
  exact (InnerProductSpace.harmonicAt_congr_nhds hev).1 hFg.harmonicAt_re

/-- The punctured plane. -/
def puncPlane : TopologicalSpace.Opens ℂ := ⟨{0}ᶜ, isOpen_compl_singleton⟩

/-- **The inversion is a conformal bijection of the punctured plane.** -/
theorem invPlane : IsConformalBijection (fun z : ℂ => z⁻¹) puncPlane puncPlane := by
  refine ⟨fun z hz => (differentiableAt_inv (show z ≠ 0 from hz)).differentiableWithinAt,
    fun z hz => inv_ne_zero (show z ≠ 0 from hz), fun z _ w _ h => inv_injective h,
    fun z hz => ⟨z⁻¹, inv_ne_zero (show z ≠ 0 from hz), inv_inv z⟩⟩

section Chart

variable {e : PlaneRay} {s : ℝ}

/-- The inverse of the reciprocal chart on its image of the disc. -/
def cInv (e : PlaneRay) (s : ℝ) : ℂ → ℂ := invFunOn (recipChart (e.inv s)) (ball 0 1)

variable (hf : reciprocalDisk (e.trace s) s (e.inv s))
include hf

theorem cInv_spec : ∀ w ∈ ball (0 : ℂ) 1, cInv e s (recipChart (e.inv s) w) = w :=
  fun _ hw => (injOn_recipChart hf (zero_mem_trace e s)).leftInvOn_invFunOn hw

theorem isOpen_recipImage : IsOpen (recipChart (e.inv s) '' ball 0 1) :=
  SmallGammaGeodesics.CC.isOpen_image_conf isOpen_ball
    (differentiableOn_recipChart hf (zero_mem_trace e s)) (injOn_recipChart hf (zero_mem_trace e s))

/-- The mean in the reciprocal coordinate is harmonic on the reciprocal image of the disc. -/
theorem harmonicOnNhd_meanRecip (p : Seed) :
    HarmonicOnNhd (meanDisc e p s ∘ cInv e s) (recipChart (e.inv s) '' ball 0 1) := by
  intro z hz
  have hd := SmallGammaGeodesics.CC.differentiableOn_leftInv isOpen_ball
    (differentiableOn_recipChart hf (zero_mem_trace e s)) (injOn_recipChart hf (zero_mem_trace e s))
    (cInv_spec hf)
  have ha : AnalyticAt ℂ (cInv e s) z :=
    (hd.analyticOnNhd (isOpen_recipImage hf)) z hz
  exact harmonicAt_comp isOpen_ball (harmonicOnNhd_meanDisc hf p) ha
    (SmallGammaGeodesics.CC.leftInv_mem (cInv_spec hf) hz)

/-- In the reciprocal coordinate the regular mean is `meanDisc ∘ c`. -/
theorem extMean_inv_eq (p : Seed) {z : ℂ} (hz : z ∈ recipChart (e.inv s) '' ball 0 1)
    (hz0 : z ≠ 0) : e.extMean p s z⁻¹ = meanDisc e p s (cInv e s z) := by
  have hw := SmallGammaGeodesics.CC.leftInv_mem (cInv_spec hf) hz
  have hrw := SmallGammaGeodesics.CC.apply_leftInv (cInv_spec hf) hz
  have hw0 : cInv e s z ≠ 0 := by
    intro h
    rw [h, recipChart_zero hf] at hrw
    exact hz0 hrw.symm
  have hpw : cInv e s z ∈ (puncDisc : Set ℂ) := ⟨hw, hw0⟩
  rw [meanDisc_eq hf p hpw]
  congr 1
  have h := recipChart_eq hf hpw
  rw [hrw] at h
  exact (congrArg (fun x : ℂ => x⁻¹) h).trans (inv_inv _)

theorem cInv_zero : cInv e s 0 = 0 := by
  have h := cInv_spec hf 0 (mem_ball_self one_pos)
  rwa [recipChart_zero hf] at h

/-- **The mean at the centre against a fixed radial test in the reciprocal coordinate.** -/
theorem integral_extMean_invPush (p : Seed) {δ : ℝ}
    (hB : closedBall 0 δ ⊆ recipChart (e.inv s) '' ball 0 1) (ψ : LQGMetric.TestOn puncPlane)
    (hsupp : ∀ x, δ < ‖x‖ → ψ x = 0) (hrad : ∀ (c : Circle) (y : ℂ), ψ (c * y) = ψ y) (c : ℝ) :
    ∫ y, (e.extMean p s y + c) * (confPushTest invPlane ψ) y =
      ((e.lifted p.ρ s).harmonic p.q p.C 0 + p.b * s - π * p.σ + c) * ∫ z, ψ z := by
  rw [SupercriticalConformalCovariance.ZBConformal.integral_mul_confPushTest]
  have hpt : (fun z => (e.extMean p s z⁻¹ + c) * ψ z) =
      fun z => (fun z => (meanDisc e p s ∘ cInv e s) z + c) z * ψ z := by
    funext z
    by_cases hψ : ψ z = 0
    · rw [hψ, mul_zero, mul_zero]
    have hz0 : z ≠ 0 := by
      intro h
      apply hψ
      refine image_eq_zero_of_notMem_tsupport fun hz => ?_
      have := ψ.tsupport_subset hz
      exact this (show z ∈ ({0} : Set ℂ) from h)
    have hzB : z ∈ closedBall (0 : ℂ) δ := by
      rw [mem_closedBall, dist_zero_right]
      by_contra h
      exact hψ (hsupp z (lt_of_not_ge h))
    rw [extMean_inv_eq hf p (hB hzB) hz0]
    rfl
  have hH : HarmonicOnNhd (fun z => (meanDisc e p s ∘ cInv e s) z + c)
      (recipChart (e.inv s) '' ball 0 1) := fun z hz =>
    (harmonicOnNhd_meanRecip hf p z hz).add (harmonicAt_const c z)
  rw [hpt, integral_mul_radial (isOpen_recipImage hf) hH hB
    ψ.continuous (fun x hx => hsupp x (by rwa [sub_zero] at hx))
    (fun c y => by simp only [zero_add]; exact hrad c y), comp_apply, cInv_zero hf, meanDisc_zero]

/-- A point of the exterior in the reciprocal coordinate. -/
theorem inv_mem_exterior {z : ℂ} (hz : z ∈ recipChart (e.inv s) '' ball 0 1) (hz0 : z ≠ 0) :
    z⁻¹ ∈ e.exterior s := by
  obtain ⟨w, hw, rfl⟩ := hz
  have hw0 : w ≠ 0 := fun h => hz0 (by rw [h, recipChart_zero hf])
  have hpw : w ∈ (puncDisc : Set ℂ) := ⟨hw, hw0⟩
  rw [recipChart_eq hf hpw, inv_inv]
  exact (isConformalBijection_chart hf).2.mapsTo hpw

end Chart

theorem confPush_inv_apply (ψ : LQGMetric.TestOn puncPlane) (y : ℂ) :
    confPushTest invPlane ψ y = (puncPlane : Set ℂ).indicator
      (fun y => ‖deriv (invFunOn (fun z : ℂ => z⁻¹) (puncPlane : Set ℂ)) y‖ ^ 2 *
        ψ (invFunOn (fun z : ℂ => z⁻¹) (puncPlane : Set ℂ) y)) y := rfl

theorem invFunOn_inv {y : ℂ} (hy : y ≠ 0) :
    invFunOn (fun z : ℂ => z⁻¹) (puncPlane : Set ℂ) y = y⁻¹ := by
  have hex : ∃ z ∈ (puncPlane : Set ℂ), z⁻¹ = y := ⟨y⁻¹, inv_ne_zero hy, inv_inv y⟩
  exact inv_eq_iff_eq_inv.mp (invFunOn_eq hex)

/-- The push of a test by the inversion vanishes off the inverted support. -/
theorem tsupport_invPush (ψ : LQGMetric.TestOn puncPlane) :
    tsupport (confPushTest invPlane ψ) ⊆ (fun z : ℂ => z⁻¹) '' tsupport ψ := by
  have hK : IsCompact ((fun z : ℂ => z⁻¹) '' tsupport ψ) :=
    ψ.hasCompactSupport.isCompact.image_of_continuousOn fun z hz =>
      (continuousAt_inv₀ (show z ≠ 0 from ψ.tsupport_subset hz)).continuousWithinAt
  refine closure_minimal (fun y hy => ?_) hK.isClosed
  rw [mem_support, confPush_inv_apply] at hy
  have hyU : y ∈ (puncPlane : Set ℂ) := by
    by_contra h
    exact hy (indicator_of_notMem h _)
  rw [indicator_of_mem hyU, invFunOn_inv hyU] at hy
  exact ⟨y⁻¹, subset_tsupport _ (right_ne_zero_of_mul hy), inv_inv y⟩

section Chart2

variable {e : PlaneRay} {s : ℝ} (hf : reciprocalDisk (e.trace s) s (e.inv s))
include hf

/-- **The pushed test lies in the exterior.** -/
theorem tsupport_invPush_subset {δ : ℝ}
    (hB : closedBall 0 δ ⊆ recipChart (e.inv s) '' ball 0 1) (ψ : LQGMetric.TestOn puncPlane)
    (hsupp : ∀ x, δ < ‖x‖ → ψ x = 0) :
    tsupport (confPushTest invPlane ψ) ⊆ e.exterior s := by
  refine (tsupport_invPush ψ).trans ?_
  rintro _ ⟨z, hz, rfl⟩
  have hzB : z ∈ closedBall (0 : ℂ) δ :=
    tsupport_subset_closedBall (z := 0) (fun x hx => hsupp x (by rwa [sub_zero] at hx)) hz
  exact inv_mem_exterior hf (hB hzB) (ψ.tsupport_subset hz)

/-- The pushed test as a test of the plane. -/
def planeTest (ψ : LQGMetric.TestOn puncPlane) : PlaneTest where
  toFun := confPushTest invPlane ψ
  contDiff' := (confPushTest invPlane ψ).contDiff
  hasCompactSupport' := (confPushTest invPlane ψ).hasCompactSupport
  tsupport_subset' := fun _ _ => trivial

theorem exterior_subset_outside : e.exterior s ⊆ e.outside s := fun z hz hzt =>
  unboundedComp_subset _ hz ⟨z, hzt, rfl⟩

/-- **The prescribed field at the fixed test.** -/
theorem apply_fixed (p : Seed) {δ : ℝ} (hB : closedBall 0 δ ⊆ recipChart (e.inv s) '' ball 0 1)
    (ψ : LQGMetric.TestOn puncPlane) (hsupp : ∀ x, δ < ‖x‖ → ψ x = 0)
    (hrad : ∀ (c : Circle) (y : ℂ), ψ (c * y) = ψ y) {M : PlaneField} {n : ℤ}
    (hM : Represents M (e.outside s) (fun z => e.mean p s z + n * p.r)) :
    M (planeTest ψ) =
      ((e.lifted p.ρ s).harmonic p.q p.C 0 + p.b * s - π * p.σ + n * p.r) * ∫ z, ψ z := by
  have hts := tsupport_invPush_subset hf hB ψ hsupp
  rw [hM (planeTest ψ) (hts.trans (exterior_subset_outside hf)), ← integral_extMean_invPush hf p hB ψ
    hsupp hrad]
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  show (e.mean p s z + n * p.r) * confPushTest invPlane ψ z =
    (e.extMean p s z + n * p.r) * confPushTest invPlane ψ z
  by_cases hz : confPushTest invPlane ψ z = 0
  · rw [hz, mul_zero, mul_zero]
  · have hze : z ∈ e.exterior s := hts (subset_tsupport _ hz)
    rw [PlaneRay.mean, if_pos hze]

end Chart2

/-- **The test ball from the radius estimate.** If the complement of the domain at `s` lies in
`|ζ| ≤ 4 e^s`, the closed ball of radius `δ < e^{-s}/4` lies in the reciprocal image of the disc. -/
theorem closedBall_subset_recipImage {e : PlaneRay} {s : ℝ}
    (hf : reciprocalDisk (e.trace s) s (e.inv s))
    (hrad : ∀ z : ℂ, pt z ∉ e.domain s → ‖z‖ ≤ 4 * Real.exp s) {δ : ℝ}
    (hδ : δ < Real.exp (-s) / 4) :
    closedBall 0 δ ⊆ recipChart (e.inv s) '' ball 0 1 := by
  rw [image_recipChart hf (zero_mem_trace e s)]
  intro z hz
  show invert (pt z) ∈ unboundedComp (e.trace s)
  rw [invert_pt]
  split_ifs with h0
  · exact pole_mem_unboundedComp _
  · by_contra hn
    have h1 := hrad z⁻¹ hn
    rw [mem_closedBall, dist_zero_right] at hz
    have hz0 : 0 < ‖z‖ := norm_pos_iff.2 h0
    rw [norm_inv] at h1
    have h2 : ‖z‖⁻¹ * ‖z‖ ≤ 4 * Real.exp s * ‖z‖ := mul_le_mul_of_nonneg_right h1 hz0.le
    rw [inv_mul_cancel₀ hz0.ne'] at h2
    have h3 : 4 * Real.exp s * ‖z‖ < 4 * Real.exp s * (Real.exp (-s) / 4) := by
      have := Real.exp_pos s
      nlinarith
    have h4 : 4 * Real.exp s * (Real.exp (-s) / 4) = 1 := by
      rw [Real.exp_neg]; field_simp
    linarith

/-- **The conditional character at a resonant frequency.** The integer part of the mean drops
out. -/
theorem condExp_character_fixed {U : Window} {r : ℝ} {Ω : Type} {G : MeasurableSpace Ω}
    [mΩ : MeasurableSpace Ω] {P : Measure Ω} {h : Ω → ModField U r} {M : Ω → Fld U}
    {A : Ω → Set ℂ} (hM : @ModGreenGiven U r Ω mΩ P G h M A) (φ : Test U) {ξ : ℝ}
    (hres : ∃ k : ℤ, r * (ξ * mass φ) = 2 * π * k) {N : Ω → ℝ} {n : Ω → ℤ}
    (hMφ : ∀ᵐ x ∂P, M x φ = (N x + n x * r) * mass φ) :
    P[fun x => (h x).character (ξ • φ) | G] =ᵐ[P]
      fun x => charGaussian (ξ * N x * mass φ) (greenCov (A x) (ξ • φ) (ξ • φ)) := by
  obtain ⟨k, hk⟩ := hres
  have hmass : mass (ξ • φ) = ξ * mass φ := by
    simp only [mass, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
    exact integral_const_mul ξ _
  have hr : resonant r (ξ • φ) := ⟨k, by rw [hmass, hk]⟩
  filter_upwards [hM.2.2 _ hr, hMφ] with x hx hxm
  rw [hx, map_smul, hxm, smul_eq_mul]
  unfold charGaussian
  have he : Complex.I * ((ξ * ((N x + n x * r) * mass φ) : ℝ) : ℂ) =
      Complex.I * ((ξ * N x * mass φ : ℝ) : ℂ) + (n x * k : ℤ) * (2 * π * Complex.I) := by
    have : ξ * ((N x + n x * r) * mass φ) = ξ * N x * mass φ + n x * (r * (ξ * mass φ)) := by ring
    rw [this, hk]
    push_cast
    ring
  rw [he, add_sub_right_comm, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  rfl



end IGBlueprint.Lib.N21_3
