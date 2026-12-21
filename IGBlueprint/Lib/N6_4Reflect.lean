import IGBlueprint.Lib.N6_4Turn
import IGBlueprint.Lib.N6_4FieldMob

/-! Node 6.4, reflection at matched real points. A map of the half-plane into
itself, injective and holomorphic, continuous up to an open real set on which it
is real, extends by reflection across every point of that set. It is then
turn regular there and has a positive real derivative, so it increases along
each interval of the set. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Complex

namespace IGBlueprint.Lib.N6_4

open IGBlueprint IGBlueprint.Lib

section
variable {F : ℂ → ℂ} {a : ℂ → ℝ} {I : Set ℝ}

theorem ball_real_mem {x r : ℝ} (hr : ball x r ⊆ I) {z : ℂ} (hz : z ∈ ball (x : ℂ) r)
    (him : z.im = 0) : z = (z.re : ℂ) ∧ z.re ∈ I := by
  have e : z = (z.re : ℂ) := Complex.ext (by simp) (by simp [him])
  refine ⟨e, hr ?_⟩
  rw [mem_ball, Real.dist_eq]
  rw [mem_ball, dist_eq_norm, e, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at hz
  simpa using hz

variable (hI : IsOpen I) (hc : ContinuousOn F (QuantumZipper.H ∪ Complex.ofReal '' I))
  (hd : DifferentiableOn ℂ F QuantumZipper.H) (hreal : ∀ x ∈ I, (F x).im = 0)
  (hm : MapsTo F QuantumZipper.H QuantumZipper.H) (hi : InjOn F QuantumZipper.H)
include hI hc hd hreal hm hi

/-- **Reflection across a matched real point.** -/
theorem exists_reflect {x : ℝ} (hx : x ∈ I) :
    ∃ r > 0, ∃ G : ℂ → ℂ, DifferentiableOn ℂ G (ball (x : ℂ) r) ∧
      EqOn G F (QuantumZipper.Hbar ∩ ball (x : ℂ) r) ∧
      (∀ z ∈ ball (x : ℂ) r, z.im = 0 → (G z).im = 0) ∧
      MapsTo G (ball (x : ℂ) r ∩ QuantumZipper.H) QuantumZipper.H ∧
      InjOn G (ball (x : ℂ) r ∩ QuantumZipper.H) := by
  obtain ⟨r, hr, hrI⟩ := Metric.isOpen_iff.1 hI x hx
  have hsub : QuantumZipper.Hbar ∩ ball (x : ℂ) r ⊆ QuantumZipper.H ∪ Complex.ofReal '' I := by
    rintro z ⟨hz0, hzb⟩
    rcases (show (0 : ℝ) ≤ z.im from hz0).lt_or_eq with h | h
    · exact Or.inl h
    · obtain ⟨e, hre⟩ := ball_real_mem hrI hzb h.symm
      exact Or.inr ⟨z.re, hre, e.symm⟩
  have hreal' : ∀ z ∈ ball (x : ℂ) r, z.im = 0 → (F z).im = 0 := fun z hz him => by
    obtain ⟨e, hre⟩ := ball_real_mem hrI hz him
    rw [e]
    exact hreal _ hre
  obtain ⟨G, hG, hGe, -⟩ := QuantumZipper.CA.exists_reflection_extension
    (hd.mono inter_subset_left) (hc.mono hsub) hreal'
  have hHb : ∀ z ∈ ball (x : ℂ) r ∩ QuantumZipper.H, z ∈ QuantumZipper.Hbar ∩ ball (x : ℂ) r :=
    fun z hz => ⟨le_of_lt (show (0 : ℝ) < z.im from hz.2), hz.1⟩
  refine ⟨r, hr, G, hG, hGe, fun z hz him => ?_, fun z hz => ?_, fun z hz w hw he => ?_⟩
  · rw [hGe ⟨show (0 : ℝ) ≤ z.im by rw [him], hz⟩]
    exact hreal' z hz him
  · rw [hGe (hHb z hz)]
    exact hm hz.2
  · rw [hGe (hHb z hz), hGe (hHb w hw)] at he
    exact hi hz.2 hw.2 he

theorem turnRegular_of (hl : Lift QuantumZipper.H F a) {x : ℝ} (hx : x ∈ I) : TurnRegular F a x := by
  obtain ⟨r, hr, G, hG, hGe, hGr, hGm, hGi⟩ := exists_reflect hI hc hd hreal hm hi hx
  exact ⟨r, hr, G, ⟨hl.1.mono inter_subset_right, fun z hz => hl.2 z hz.2⟩, hG,
    fun z hz => hGe ⟨le_of_lt (show (0 : ℝ) < z.im from hz.2), hz.1⟩, hGr, hGm, hGi⟩

/-- A positive real derivative at a matched real point. -/
theorem hasDerivAt_re_pos {x : ℝ} (hx : x ∈ I) :
    ∃ e : ℝ, 0 < e ∧ HasDerivAt (fun t : ℝ => (F t).re) e x := by
  obtain ⟨r, hr, G, hG, hGe, hGr, hGm, hGi⟩ := exists_reflect hI hc hd hreal hm hi hx
  obtain ⟨e, he0, hde⟩ := N4_6PositiveReal.reflected_deriv_positive hr hG hGr hGm hGi
  have hGd : HasDerivAt G (deriv G x) x :=
    (hG.differentiableAt (isOpen_ball.mem_nhds (mem_ball_self hr))).hasDerivAt
  have h1 := hGd.real_of_complex
  rw [hde, Complex.ofReal_re] at h1
  refine ⟨e, he0, h1.congr_of_eventuallyEq ?_⟩
  have hev : ∀ᶠ t : ℝ in 𝓝 x, (t : ℂ) ∈ ball (x : ℂ) r :=
    (Complex.continuous_ofReal.tendsto x).eventually (isOpen_ball.mem_nhds (mem_ball_self hr))
  filter_upwards [hev] with t ht
  show (F t).re = (G t).re
  rw [hGe ⟨show (0 : ℝ) ≤ (t : ℂ).im by simp, ht⟩]

/-- **Increase along matched intervals.** -/
theorem strictMonoOn_re {J : Set ℝ} (hJ : Convex ℝ J) (hJI : J ⊆ I) :
    StrictMonoOn (fun t : ℝ => (F t).re) J := by
  apply strictMonoOn_of_deriv_pos hJ
  · intro t ht
    have h1 : ContinuousWithinAt F (QuantumZipper.H ∪ Complex.ofReal '' I) (t : ℂ) :=
      hc _ (Or.inr ⟨t, hJI ht, rfl⟩)
    have h2 : ContinuousWithinAt (fun s : ℝ => F s) J t :=
      h1.comp Complex.continuous_ofReal.continuousWithinAt fun s hs => Or.inr ⟨s, hJI hs, rfl⟩
    exact Complex.continuous_re.continuousAt.comp_continuousWithinAt h2
  · intro t ht
    obtain ⟨e, he0, he⟩ := hasDerivAt_re_pos hI hc hd hreal hm hi (hJI (interior_subset ht))
    rw [he.deriv]
    exact he0

end

end IGBlueprint.Lib.N6_4
