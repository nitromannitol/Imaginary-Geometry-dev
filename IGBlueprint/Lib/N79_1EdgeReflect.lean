import InteractingSLE.Spec.Supplement.R6RefPhase
import QuantumZipper.Proofs.Complex.BasicsUnivalent

/-!
# Transport of a boundary line, the chart (79.1)

The chart which reads the grown strip in the old strip is reflected across a piece of the edge which it sends to the
edge. In the coordinate `ζ = i w` of the half discs the reflected map is conformal in a whole disc and real on the real
axis, which is what `n4_1` asks of the embedding of a launch.
-/

namespace IGBlueprint.Lib.N79_1EdgeReflect

open Complex Set Metric Filter Topology
open QuantumZipper (H Hbar)
open InteractingSLE.R16

/-- A continuous solution of `f ∘ Φ = g`, with `f` holomorphic and locally injective, is holomorphic. -/
theorem differentiableOn_of_comp {S T : Set ℂ} (hS : IsOpen S) (hT : IsOpen T) {f g Φ : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f T) (hg : DifferentiableOn ℂ g S) (hΦ : ContinuousOn Φ S) (hm : MapsTo Φ S T)
    (he : ∀ w ∈ S, f (Φ w) = g w) (hinj : ∀ z ∈ T, ∃ ρ > (0 : ℝ), InjOn f (ball z ρ)) :
    DifferentiableOn ℂ Φ S := by
  intro w hw
  obtain ⟨ρ, hρ, hi⟩ := hinj (Φ w) (hm hw)
  have hU : IsOpen (ball (Φ w) ρ ∩ T) := isOpen_ball.inter hT
  have hzU : Φ w ∈ ball (Φ w) ρ ∩ T := ⟨mem_ball_self hρ, hm hw⟩
  have hfU : DifferentiableOn ℂ f (ball (Φ w) ρ ∩ T) := hf.mono inter_subset_right
  have hd : deriv f (Φ w) ≠ 0 :=
    QuantumZipper.CA.deriv_ne_zero_of_injOn hU hfU (hi.mono inter_subset_left) hzU
  have hstrict : HasStrictDerivAt f (deriv f (Φ w)) (Φ w) := ((hfU.analyticOnNhd hU) _ hzU).hasStrictDerivAt
  have hΦc : ContinuousAt Φ w := hΦ.continuousAt (hS.mem_nhds hw)
  have heq : ∀ᶠ y in 𝓝 w, f (Φ y) = g y := by
    filter_upwards [hS.mem_nhds hw] with y hy using he y hy
  have hgd : HasDerivAt g (deriv g w) w := (hg.differentiableAt (hS.mem_nhds hw)).hasDerivAt
  have h1 : ∀ᶠ z in 𝓝 (Φ w), hstrict.localInverse f _ _ hd (f z) = z :=
    (hstrict.hasStrictFDerivAt_equiv hd).eventually_left_inverse
  have h2 : Φ =ᶠ[𝓝 w] fun y => hstrict.localInverse f _ _ hd (g y) := by
    filter_upwards [hΦc.eventually h1, heq] with y a b
    rw [← b, a]
  have h3 := (hstrict.to_localInverse hd).hasDerivAt
  rw [he w hw] at h3
  exact ((h3.comp w hgd).congr_of_eventuallyEq h2).differentiableAt.differentiableWithinAt

/-- **The reflected chart.** `Φ` is holomorphic on the strip `0 < re < m`, injective and with values of positive real
part near the point `y0 i` of the edge, and it has limits on the imaginary axis at the points `y i` near `y0 i`. Then
`ζ ↦ i Φ(-i ζ)` is a conformal boundary chart at `-y0`, of the radius `r`. -/
theorem edge_reflect {Φ : ℂ → ℂ} {m y0 r : ℝ} (hr : r ≤ m)
    (hd : DifferentiableOn ℂ Φ (re ⁻¹' Ioo 0 m))
    (hi : InjOn Φ (re ⁻¹' Ioo 0 m ∩ ball (y0*I) r))
    (hpos : ∀ w ∈ re ⁻¹' Ioo 0 m ∩ ball (y0*I) r, 0 < (Φ w).re)
    (hlim : ∀ y : ℝ, |y-y0| < r → ∃ s : ℝ, Tendsto Φ (𝓝[re ⁻¹' Ioo 0 m] (y*I)) (𝓝 (s*I))) :
    ∃ φ : ℂ → ℂ, IsRealBoundaryConformal φ (-y0) r ∧
      (∀ ζ ∈ H ∩ ball ((-y0 : ℝ) : ℂ) r, φ ζ = I * Φ (-I*ζ)) ∧
      ∀ y : ℝ, |y-y0| < r → ∀ s : ℝ, Tendsto Φ (𝓝[re ⁻¹' Ioo 0 m] (y*I)) (𝓝 (s*I)) → φ (-y : ℝ) = (-s : ℝ) := by
  set S : Set ℂ := re ⁻¹' Ioo 0 m with hSdef
  have hS : IsOpen S := isOpen_Ioo.preimage continuous_re
  set B : Set ℂ := ball ((-y0 : ℝ) : ℂ) r with hB
  set g : ℂ → ℂ := fun ζ => I * Φ (-I*ζ) with hg
  have hnorm : ∀ ζ : ℂ, ‖-I*ζ - (y0 : ℂ)*I‖ = ‖ζ - ((-y0 : ℝ) : ℂ)‖ := by
    intro ζ
    have e : -I*ζ - (y0 : ℂ)*I = -I*(ζ - ((-y0 : ℝ) : ℂ)) := by push_cast; ring
    rw [e, norm_mul, norm_neg, Complex.norm_I, one_mul]
  have hmaps : MapsTo (fun ζ => -I*ζ) (H ∩ B) (S ∩ ball ((y0 : ℂ)*I) r) := by
    intro ζ hζ
    have h1 : ‖ζ - ((-y0 : ℝ) : ℂ)‖ < r := by
      have := mem_ball.1 hζ.2
      rwa [dist_eq_norm] at this
    have h2 : ζ.im < r := by
      have h := (Complex.abs_im_le_norm (ζ - ((-y0 : ℝ) : ℂ))).trans_lt h1
      simp only [sub_im, ofReal_im, sub_zero] at h
      exact (le_abs_self _).trans_lt h
    have hre : (-I*ζ).re = ζ.im := by simp
    refine ⟨?_, ?_⟩
    · show (-I*ζ).re ∈ Ioo 0 m
      rw [hre]
      exact ⟨hζ.1, h2.trans_le hr⟩
    · rw [mem_ball, dist_eq_norm, hnorm]
      exact h1
  have hHo : IsOpen (H ∩ B) := (isOpen_lt continuous_const continuous_im).inter isOpen_ball
  have hgd : DifferentiableOn ℂ g (H ∩ B) :=
    ((hd.comp (differentiable_id.const_mul (-I)).differentiableOn fun ζ hζ => (hmaps hζ).1).const_mul I)
  have hreal : ∀ y : ℝ, ∀ s : ℝ, Tendsto Φ (𝓝[S] (y*I)) (𝓝 (s*I)) →
      Tendsto g (𝓝[H ∩ B] ((-y : ℝ) : ℂ)) (𝓝 ((-s : ℝ) : ℂ)) := by
    intro y s h
    have e : -I*((-y : ℝ) : ℂ) = (y : ℂ)*I := by push_cast; ring
    have hc : Tendsto (fun ζ => -I*ζ) (𝓝[H ∩ B] ((-y : ℝ) : ℂ)) (𝓝[S] ((y : ℂ)*I)) := by
      rw [← e]
      exact (continuous_const.mul continuous_id).continuousWithinAt.tendsto_nhdsWithin fun ζ hζ => (hmaps hζ).1
    have h' := (h.comp hc).const_mul I
    have e2 : I*((s : ℂ)*I) = ((-s : ℝ) : ℂ) := by
      push_cast
      linear_combination (s : ℂ) * Complex.I_mul_I
    rwa [e2] at h'
  have hcl : Hbar ∩ B ⊆ closure (H ∩ B) := by
    rintro z ⟨h1, h2⟩
    have h3 : z ∈ closure H := by
      show z ∈ closure {w : ℂ | (0 : ℝ) < w.im}
      rw [Complex.closure_setOf_lt_im]
      exact h1
    rw [inter_comm]
    exact isOpen_ball.inter_closure ⟨h2, h3⟩
  have hreal_mem : ∀ z ∈ B, z.im = 0 → z = ((-(-z.re) : ℝ) : ℂ) ∧ |(-z.re) - y0| < r := by
    intro z hz h0
    have e : z = (z.re : ℂ) := Complex.ext (by simp) (by simp [h0])
    refine ⟨by rw [neg_neg]; exact e, ?_⟩
    have h1 : ‖z - ((-y0 : ℝ) : ℂ)‖ < r := by
      have := mem_ball.1 hz
      rwa [dist_eq_norm] at this
    rw [e, ← ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at h1
    have e3 : (-z.re) - y0 = -(z.re - -y0) := by ring
    rw [e3, abs_neg]
    exact h1
  have hex : ∀ z ∈ Hbar ∩ B, ∃ v, Tendsto g (𝓝[H ∩ B] z) (𝓝 v) := by
    rintro z ⟨h1, h2⟩
    have h1' : (0 : ℝ) ≤ z.im := h1
    rcases h1'.lt_or_eq with h | h
    · exact ⟨g z, (hgd.continuousOn z ⟨h, h2⟩)⟩
    · obtain ⟨e, hy⟩ := hreal_mem z h2 h.symm
      obtain ⟨s, hs⟩ := hlim (-z.re) hy
      refine ⟨((-s : ℝ) : ℂ), ?_⟩
      rw [e]
      simpa only [ofReal_neg, ofReal_re, neg_re, neg_neg] using hreal (-z.re) s hs
  set φ := extendFrom (H ∩ B) g with hφ
  have hφg : ∀ ζ ∈ H ∩ B, φ ζ = g ζ := fun ζ hζ =>
    extendFrom_eq (subset_closure hζ) (hgd.continuousOn ζ hζ)
  have hφr : ∀ y : ℝ, |y-y0| < r → ∀ s : ℝ, Tendsto Φ (𝓝[S] (y*I)) (𝓝 (s*I)) → φ (-y : ℝ) = (-s : ℝ) := by
    intro y hy s hs
    have hmem : ((-y : ℝ) : ℂ) ∈ Hbar ∩ B := by
      refine ⟨by show (0 : ℝ) ≤ (((-y : ℝ) : ℂ)).im; simp, ?_⟩
      rw [hB, mem_ball, dist_eq_norm, ← ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
      have e3 : (-y) - (-y0) = -(y - y0) := by ring
      rwa [e3, abs_neg]
    exact extendFrom_eq (hcl hmem) (hreal y s hs)
  refine ⟨φ, ⟨hgd.congr hφg, continuousOn_extendFrom hcl hex, ?_, ?_, ?_⟩, hφg, hφr⟩
  · intro z hz h0
    obtain ⟨e, hy⟩ := hreal_mem z hz h0
    obtain ⟨s, hs⟩ := hlim (-z.re) hy
    rw [e, hφr _ hy s hs]
    exact ofReal_im _
  · intro ζ hζ
    rw [hφg ζ hζ]
    show (0 : ℝ) < (I * Φ (-I*ζ)).im
    simpa using hpos _ (hmaps hζ)
  · intro a ha b hb hab
    rw [hφg a ha, hφg b hb] at hab
    have h := hi (hmaps ha) (hmaps hb) (mul_left_cancel₀ I_ne_zero hab)
    exact mul_left_cancel₀ (neg_ne_zero.2 I_ne_zero) h

end IGBlueprint.Lib.N79_1EdgeReflect

#print axioms IGBlueprint.Lib.N79_1EdgeReflect.differentiableOn_of_comp
#print axioms IGBlueprint.Lib.N79_1EdgeReflect.edge_reflect
