import IGBlueprint.Lib.N11_1FinStpDefs
import InteractingSLE.Spec.Sec5.Aux61TwoSReflect

/-! # Node 11.1, `Step`: conformal maps of the half-plane at real boundary points

`Rim F J`: `F` is conformal from the half-plane into itself and its imaginary part vanishes at the real points
of the open set `J`. By reflection it has real boundary values `bd F` on `J`, continuous, injective and
increasing on every interval, and it is open at `J`. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Complex
open scoped ComplexConjugate

namespace IGBlueprint.Lib.N11_1FinStpRim

open IGBlueprint InteractingSLE.Sec5.Aux61TwoS

structure Rim (F : ℂ → ℂ) (J : Set ℝ) : Prop where
  diff : DifferentiableOn ℂ F H
  inj : InjOn F H
  maps : MapsTo F H H
  op : IsOpen J
  im : ∀ x ∈ J, Tendsto (fun z => (F z).im) (𝓝[H] (x : ℂ)) (𝓝 0)

/-- The real boundary value. -/
def bd (F : ℂ → ℂ) (x : ℝ) : ℝ := (limUnder (𝓝[H] (x : ℂ)) F).re

instance neBot (x : ℝ) : (𝓝[H] (x : ℂ)).NeBot := InteractingSLE.FiniteEndpoint.neBot_nhdsWithin_H (by simp)

theorem isOpen_H : IsOpen H := QuantumZipper.isOpen_H

theorem mem_H {z : ℂ} : z ∈ H ↔ 0 < z.im := Iff.rfl

namespace Rim

variable {F : ℂ → ℂ} {J : Set ℝ} (h : Rim F J)
include h

/-- The reflection at a point of `J`. -/
theorem refl {x : ℝ} (hx : x ∈ J) : ∃ r > 0, (∀ y : ℝ, (y : ℂ) ∈ ball (x : ℂ) r → y ∈ J) ∧
    ∃ G, IsPosReflect F G x r ∧ ∀ y : ℝ, (y : ℂ) ∈ ball (x : ℂ) r → G y = (bd F y : ℂ) := by
  obtain ⟨r, hr, hs⟩ := Metric.isOpen_iff.1 h.op x hx
  have hb : ∀ y : ℝ, (y : ℂ) ∈ ball (x : ℂ) r → y ∈ J := fun y hy => hs (by
    rw [mem_ball, Complex.dist_of_im_eq (by simp)] at hy
    simpa using hy)
  obtain ⟨G, hG⟩ := exists_isPosReflect (Ξ := F) (v := x) hr (h.diff.mono inter_subset_left)
    (h.maps.mono_left inter_subset_left) (h.inj.mono inter_subset_left) fun y hy => h.im y (hb y hy)
  refine ⟨r, hr, hb, G, hG, fun y hy => ?_⟩
  have hne : (𝓝[QuantumZipper.H] (y : ℂ)).NeBot := neBot y
  have e : limUnder (𝓝[H] (y : ℂ)) F = G y := (hG.tendsto hy).limUnder_eq
  refine Complex.ext (by rw [ofReal_re, bd, e]) (by rw [hG.im_eq_zero hy, ofReal_im])

theorem tend {x : ℝ} (hx : x ∈ J) : Tendsto F (𝓝[H] (x : ℂ)) (𝓝 (bd F x : ℂ)) := by
  obtain ⟨r, hr, -, G, hG, he⟩ := h.refl hx
  rw [← he x (mem_ball_self hr)]
  exact hG.tendsto (mem_ball_self hr)

theorem hasDerivAt {x : ℝ} (hx : x ∈ J) : ∃ d : ℝ, 0 < d ∧ HasDerivAt (bd F) d x := by
  obtain ⟨r, hr, -, G, hG, he⟩ := h.refl hx
  have hxb := mem_ball_self (x := (x : ℂ)) hr
  obtain ⟨h1, h2⟩ := hG.deriv_pos hxb
  have hd := (hG.diff.differentiableAt (isOpen_ball.mem_nhds hxb)).hasDerivAt.comp_ofReal
  refine ⟨_, h2, ?_⟩
  have h3 := (Complex.reCLM.hasFDerivAt.comp_hasDerivAt x hd)
  refine h3.congr_of_eventuallyEq ?_
  have : ∀ᶠ y : ℝ in 𝓝 x, (y : ℂ) ∈ ball (x : ℂ) r :=
    continuous_ofReal.continuousAt.eventually (isOpen_ball.mem_nhds hxb)
  filter_upwards [this] with y hy
  simp [he y hy]

theorem cont : ContinuousOn (bd F) J := fun _ hx =>
  (h.hasDerivAt hx).choose_spec.2.continuousAt.continuousWithinAt

theorem mono {S : Set ℝ} (hS : S.OrdConnected) (hSJ : S ⊆ J) : StrictMonoOn (bd F) S := by
  refine strictMonoOn_of_deriv_pos hS.convex (h.cont.mono hSJ) fun x hx => ?_
  obtain ⟨d, hd, hd'⟩ := h.hasDerivAt (hSJ (interior_subset hx))
  rwa [hd'.deriv]

/-- The map is open at a boundary point. -/
theorem open_at {x : ℝ} (hx : x ∈ J) {N : Set ℂ} (hN : N ∈ 𝓝 (x : ℂ)) : ∃ ε > 0,
    (∀ w ∈ ball (bd F x : ℂ) ε, 0 < w.im → ∃ z ∈ N ∩ H, F z = w) ∧
    ∀ v : ℝ, (v : ℂ) ∈ ball (bd F x : ℂ) ε → ∃ y ∈ J, (y : ℂ) ∈ N ∧ bd F y = v := by
  obtain ⟨r, hr, hJ, G, hG, he⟩ := h.refl hx
  have hxb := mem_ball_self (x := (x : ℂ)) hr
  have hd0 : deriv G x ≠ 0 := fun h0 => by
    have := (hG.deriv_pos hxb).2
    rw [h0, zero_re] at this
    exact lt_irrefl _ this
  have hs := (hG.diff.analyticAt (isOpen_ball.mem_nhds hxb)).hasStrictDerivAt
  have h1 : G '' (N ∩ ball (x : ℂ) r) ∈ 𝓝 (G x) := by
    rw [← hs.map_nhds_eq hd0]
    exact image_mem_map (inter_mem hN (isOpen_ball.mem_nhds hxb))
  rw [he x hxb] at h1
  obtain ⟨ε, hε, hsub⟩ := Metric.mem_nhds_iff.1 h1
  have hup : ∀ z ∈ ball (x : ℂ) r, 0 < z.im → 0 < (G z).im := fun z hz h0 => hG.conf.2.2.2.1 ⟨h0, hz⟩
  have hlow : ∀ z ∈ ball (x : ℂ) r, z.im < 0 → (G z).im < 0 := fun z hz h0 => by
    have h2 := hup _ (QuantumZipper.CA.conj_mem_ball_ofReal hz) (by rw [conj_im]; linarith)
    rw [hG.conj_eq z hz, conj_im] at h2
    linarith
  have hre : ∀ z ∈ ball (x : ℂ) r, z.im = 0 → (G z).im = 0 := fun z hz h0 => hG.conf.2.2.1 z hz h0
  refine ⟨ε, hε, fun w hw h0 => ?_, fun v hv => ?_⟩
  · obtain ⟨z, ⟨hzN, hz⟩, hzw⟩ := hsub hw
    have hzH : 0 < z.im := by
      rcases lt_trichotomy z.im 0 with hh | hh | hh
      · have := hlow z hz hh; rw [hzw] at this; linarith
      · have := hre z hz hh; rw [hzw] at this; linarith
      · exact hh
    exact ⟨z, ⟨hzN, hzH⟩, (hG.eqOn ⟨hzH, hz⟩).symm.trans hzw⟩
  · obtain ⟨z, ⟨hzN, hz⟩, hzw⟩ := hsub hv
    have hzH : z.im = 0 := by
      rcases lt_trichotomy z.im 0 with hh | hh | hh
      · have := hlow z hz hh; rw [hzw, ofReal_im] at this; linarith
      · exact hh
      · have := hup z hz hh; rw [hzw, ofReal_im] at this; linarith
    have e : ((z.re : ℝ) : ℂ) = z := Complex.ext (by simp) (by simp [hzH])
    refine ⟨z.re, hJ _ (by rwa [e]), by rwa [e], ?_⟩
    have := he z.re (by rwa [e])
    rw [e, hzw] at this
    exact_mod_cast this.symm

/-- Points in the half-plane near the boundary value come from points near the boundary point. -/
theorem back {x : ℝ} (hx : x ∈ J) {N : Set ℂ} (hN : N ∈ 𝓝 (x : ℂ)) :
    ∀ᶠ w in 𝓝 (bd F x : ℂ), ∀ z ∈ H, F z = w → z ∈ N := by
  obtain ⟨ε, hε, h1, -⟩ := h.open_at hx hN
  filter_upwards [ball_mem_nhds _ hε] with w hw z hz hzw
  obtain ⟨z', ⟨h2, h3⟩, h4⟩ := h1 w hw (by rw [← hzw]; exact h.maps hz)
  rwa [← h.inj h3 hz (h4.trans hzw.symm)]

theorem injOn : InjOn (bd F) J := by
  intro x hx y hy hxy
  by_contra hne
  have hne' : (x : ℂ) ≠ y := fun hh => hne (by exact_mod_cast hh)
  obtain ⟨U, V, hU, hV, hxU, hyV, hd⟩ := t2_separation hne'
  have h1 := h.back hx (hU.mem_nhds hxU)
  have h2 := h.back hy (hV.mem_nhds hyV)
  rw [← hxy] at h2
  have h3 := h.tend hx
  obtain ⟨z, h4, hz⟩ := ((h3.eventually (h1.and h2)).and self_mem_nhdsWithin).exists
  exact disjoint_left.1 hd (h4.1 z hz rfl) (h4.2 z hz rfl)

end Rim

end IGBlueprint.Lib.N11_1FinStpRim
