import InteractingSLE.Spec.Analysis.SchwarzHarmonic
import InteractingSLE.Spec.Supplement.R6RefPhase
import IGBlueprint.Lib.N27_1FinSlit

/-!
# Node 27.1: charts that flatten a boundary interval

A conformal map of a half-disk into the half-plane whose imaginary part tends to zero at the real
diameter extends to an injective holomorphic map of the whole disk, real with positive derivative
on the diameter (`exists_flat_ext`).
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped ComplexConjugate

namespace IGBlueprint.Lib.N27_1Fin

open IGBlueprint

/-- `G` is conformal on a disk about the real point `x`, preserves the real line and the upper and
lower sides, and has positive derivative on the real diameter. -/
structure FlatAt (G : ℂ → ℂ) (x r : ℝ) : Prop where
  diff : DifferentiableOn ℂ G (ball (x : ℂ) r)
  inj : InjOn G (ball (x : ℂ) r)
  up : ∀ z ∈ ball (x : ℂ) r, 0 < z.im → 0 < (G z).im
  real : ∀ z ∈ ball (x : ℂ) r, z.im = 0 → (G z).im = 0
  down : ∀ z ∈ ball (x : ℂ) r, z.im < 0 → (G z).im < 0
  pos : ∀ t : ℝ, (t : ℂ) ∈ ball (x : ℂ) r → (deriv G t).im = 0 ∧ 0 < (deriv G t).re

theorem FlatAt.mono {G : ℂ → ℂ} {x r r' : ℝ} (h : FlatAt G x r) {x' : ℝ}
    (hs : ball (x' : ℂ) r' ⊆ ball (x : ℂ) r) : FlatAt G x' r' :=
  ⟨h.diff.mono hs, h.inj.mono hs, fun z hz => h.up z (hs hz), fun z hz => h.real z (hs hz),
    fun z hz => h.down z (hs hz), fun t ht => h.pos t (hs ht)⟩

theorem im_zero_const {f : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U) (hc : IsPreconnected U)
    (hf : DifferentiableOn ℂ f U) (h0 : ∀ z ∈ U, (f z).im = 0) : ∃ c : ℝ, ∀ z ∈ U, f z = c := by
  rcases U.eq_empty_or_nonempty with rfl | ⟨z₀, hz₀⟩
  · exact ⟨0, fun z hz => hz.elim⟩
  rcases (hf.analyticOnNhd hU).is_constant_or_isOpen hc with ⟨w, hw⟩ | h
  · refine ⟨w.re, fun z hz => ?_⟩
    rw [hw z hz]
    have := h0 z hz
    rw [hw z hz] at this
    exact Complex.ext rfl this
  · exfalso
    have h1 := h U subset_rfl hU
    obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.1 h1 (f z₀) ⟨z₀, hz₀, rfl⟩
    have h2 : f z₀ + (ε / 2 : ℝ) * Complex.I ∈ ball (f z₀) ε := by
      rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_I, mul_one,
        Complex.norm_real, Real.norm_of_nonneg (by linarith)]
      linarith
    obtain ⟨w, hw, he⟩ := hb h2
    have h3 := h0 w hw
    rw [he, Complex.add_im, h0 z₀ hz₀] at h3
    simp at h3
    linarith

/-- **Flattening.** -/
theorem exists_flat_ext {φ : ℂ → ℂ} {x r : ℝ} (hr : 0 < r)
    (hd : DifferentiableOn ℂ φ (H ∩ ball (x : ℂ) r)) (hi : InjOn φ (H ∩ ball (x : ℂ) r))
    (hm : MapsTo φ (H ∩ ball (x : ℂ) r) H)
    (him : ∀ t : ℝ, (t : ℂ) ∈ ball (x : ℂ) r →
      Tendsto (fun z => (φ z).im) (𝓝[ball (x : ℂ) r ∩ H] (t : ℂ)) (𝓝 0)) :
    ∃ G : ℂ → ℂ, FlatAt G x r ∧ EqOn G φ (H ∩ ball (x : ℂ) r) := by
  have hBo : IsOpen (H ∩ ball (x : ℂ) r) := isOpen_H.inter isOpen_ball
  have hBc : Convex ℝ (H ∩ ball (x : ℂ) r) := convex_H.inter (convex_ball _ _)
  have hconj : ∀ z ∈ ball (x : ℂ) r, conj z ∈ ball (x : ℂ) r := fun z hz =>
    QuantumZipper.CA.conj_mem_ball_ofReal hz
  have hu : InnerProductSpace.HarmonicOnNhd (fun z => (φ z).im) (ball (x : ℂ) r ∩ H) := by
    intro z hz
    exact (hd.analyticAt (hBo.mem_nhds ⟨hz.2, hz.1⟩)).harmonicAt_im
  have hv := InteractingSLE.Analysis.SchwarzHarmonic.harmonicOnNhd_oddExtension isOpen_ball hconj hu him
  set v := InteractingSLE.Analysis.SchwarzHarmonic.oddExtension fun z => (φ z).im
  obtain ⟨F, hF, hFv⟩ := hv.exists_analyticOnNhd_ball_re_eq
  have hFd : DifferentiableOn ℂ F (ball (x : ℂ) r) := hF.differentiableOn
  have hv1 : ∀ z : ℂ, 0 < z.im → v z = (φ z).im := fun z hz =>
    InteractingSLE.Analysis.SchwarzHarmonic.oddExtension_of_pos hz
  have hv0 : ∀ z : ℂ, z.im = 0 → v z = 0 := fun z hz => by
    show InteractingSLE.Analysis.SchwarzHarmonic.oddReflection _ z = 0
    rw [InteractingSLE.Analysis.SchwarzHarmonic.oddReflection_of_nonneg hz.ge]
    exact ite_eq_right (by rw [hz]; exact lt_irrefl 0)
  have hIm : ∀ z ∈ ball (x : ℂ) r, (Complex.I * F z).im = v z := fun z hz => by
    have := hFv hz
    beta_reduce at this
    rw [← this]; simp
  obtain ⟨c, hc⟩ := im_zero_const hBo hBc.isPreconnected
    (f := fun z => Complex.I * F z - φ z) (((hFd.mono inter_subset_right).const_mul _).sub hd)
    fun z hz => by
      show (Complex.I * F z - φ z).im = 0
      rw [Complex.sub_im, hIm z hz.2, hv1 z hz.1, sub_self]
  let G : ℂ → ℂ := fun z => Complex.I * F z - c
  have hGd : DifferentiableOn ℂ G (ball (x : ℂ) r) := (hFd.const_mul _).sub_const _
  have hGφ : EqOn G φ (H ∩ ball (x : ℂ) r) := fun z hz => by
    have h := hc z hz
    show Complex.I * F z - c = φ z
    rw [← h]; ring
  have hG0 : ∀ z ∈ ball (x : ℂ) r, z.im = 0 → (G z).im = 0 := fun z hz h0 => by
    show (Complex.I * F z - c).im = 0
    rw [Complex.sub_im, hIm z hz, hv0 z h0]; simp
  have hR : InteractingSLE.R16.IsRealBoundaryConformal G x r :=
    ⟨hGd.mono inter_subset_right, hGd.continuousOn.mono inter_subset_right, hG0,
      fun z hz => by rw [hGφ hz]; exact hm hz, hi.congr hGφ.symm⟩
  have hS := hR.differentiableOn_schwarzReflect
  have hEq : EqOn (QuantumZipper.CA.schwarzReflect G) G (ball (x : ℂ) r) := by
    let z₀ : ℂ := x + (r / 2 : ℝ) * Complex.I
    have hz₀ : z₀ ∈ H ∩ ball (x : ℂ) r := by
      constructor
      · show 0 < z₀.im
        simp [z₀]; linarith
      · rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_I, mul_one,
          Complex.norm_real, Real.norm_of_nonneg (by linarith)]
        linarith
    refine (hS.analyticOnNhd isOpen_ball).eqOn_of_preconnected_of_eventuallyEq
      (hGd.analyticOnNhd isOpen_ball) (convex_ball _ _).isPreconnected hz₀.2 ?_
    filter_upwards [hBo.mem_nhds hz₀] with z hz
    unfold QuantumZipper.CA.schwarzReflect
    exact ite_eq_left (le_of_lt hz.1)
  have hder : ∀ t : ℝ, (t : ℂ) ∈ ball (x : ℂ) r →
      deriv (QuantumZipper.CA.schwarzReflect G) t = deriv G t := fun t ht =>
    (hEq.eventuallyEq_of_mem (isOpen_ball.mem_nhds ht)).deriv_eq
  refine ⟨G, ⟨hGd, ?_, ?_, hG0, ?_, ?_⟩, hGφ⟩
  · exact hR.injOn_schwarzReflect.congr hEq
  · intro z hz h
    have := (hR.im_schwarzReflect hz).1 h
    rwa [hEq hz] at this
  · intro z hz h
    have := (hR.im_schwarzReflect hz).2.2 h
    rwa [hEq hz] at this
  · intro t ht
    have := hR.deriv_schwarzReflect_pos ht
    rwa [hder t ht] at this

end IGBlueprint.Lib.N27_1Fin
