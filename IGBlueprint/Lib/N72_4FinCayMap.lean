import IGBlueprint.Lib.N72_4FinMrgPts
import IGBlueprint.Lib.N4_1Refl

/-!
# Node 72.4, part 7: the coordinate near its flat side

A coordinate `Θ` of `Crd` is real on the flat side `J`; by Schwarz reflection it is holomorphic and injective near each point of `J`. So it is open, up to the
boundary (`Crd.nbd`, `Crd.sph`), and it takes null sets of `J` to null sets (`Crd.null`). `Crd.turn`: the coordinate `Θ - ξ` for the field `shiftField ξ F`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical ComplexConjugate

namespace IGBlueprint.Lib.N72_4Fin.Mg

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N5_2Fin (shiftField)

variable {k : ℝ} {V : Window} {J : Set ℝ} {f : Fld V} {Θ : ℂ → ℂ} {θ : ℂ → ℝ} {F : HField}

theorem Flt.im (h : Flt V J) {w : ℂ} (hw : w ∈ dJ V J) : 0 ≤ w.im := by
  rcases hw with hw | ⟨y, -, rfl⟩
  · exact le_of_lt (h.up hw)
  · simp

theorem Flt.mem_real (h : Flt V J) {y : ℝ} (hw : (y : ℂ) ∈ dJ V J) : y ∈ J := by
  rcases hw with hw | ⟨y', hy, e⟩
  · exact absurd (h.up hw) (by show ¬ (0:ℝ) < (y:ℂ).im; simp)
  · exact Complex.ofReal_injective e ▸ hy

theorem Flt.mem_up (_ : Flt V J) {w : ℂ} (hw : w ∈ dJ V J) (hi : 0 < w.im) : w ∈ points V := by
  rcases hw with hw | ⟨y', hy, rfl⟩
  · exact hw
  · simp at hi

theorem Crd.eq_re (h : Crd k J f Θ θ F) {y : ℝ} (hy : y ∈ J) : Θ y = (((Θ y).re : ℝ) : ℂ) :=
  Complex.ext (by simp) (by rw [h.real y hy]; simp)

theorem Crd.im_nonneg (h : Crd k J f Θ θ F) {w : ℂ} (hw : w ∈ dJ V J) : 0 ≤ (Θ w).im := by
  rcases hw with hw | ⟨y, hy, rfl⟩
  · exact le_of_lt (h.maps hw)
  · rw [h.real y hy]

/-- A point with a real image is real. -/
theorem Crd.real_of (h : Crd k J f Θ θ F) {w : ℂ} (hw : w ∈ dJ V J) (hi : (Θ w).im = 0) : ∃ y ∈ J, w = (y : ℂ) := by
  rcases hw with hw | ⟨y, hy, rfl⟩
  · exact absurd (h.maps hw) (by show ¬ (0:ℝ) < (Θ w).im; rw [hi]; exact lt_irrefl _)
  · exact ⟨y, hy, rfl⟩

/-- **The reflection of the coordinate** at a point of the flat side. -/
theorem Crd.refl (h : Crd k J f Θ θ F) {x : ℝ} (hx : x ∈ J) : ∃ δ > 0, ∃ g : ℂ → ℂ, DifferentiableOn ℂ g (ball (x:ℂ) δ) ∧ InjOn g (ball (x:ℂ) δ) ∧
    (∀ z ∈ ball (x:ℂ) δ, 0 ≤ z.im → z ∈ dJ V J ∧ g z = Θ z) ∧ ∀ z ∈ ball (x:ℂ) δ, z.im < 0 → (g z).im < 0 := by
  obtain ⟨δ, hδ, h1⟩ := Metric.mem_nhdsWithin_iff.1 (h.flt.nbd x hx)
  have hin : ball (x:ℂ) δ ∩ {z | 0 ≤ z.im} ⊆ dJ V J := h1
  have hup : ball (x:ℂ) δ ∩ {z | 0 < z.im} ⊆ points V := fun z hz => h.flt.mem_up (hin ⟨hz.1, le_of_lt (show 0 < z.im from hz.2)⟩) hz.2
  have hr : ∀ z ∈ ball (x:ℂ) δ, z.im = 0 → (Θ z).im = 0 := by
    intro z hz hi
    have e : z = ((z.re : ℝ) : ℂ) := Complex.ext (by simp) (by simp [hi])
    have := hin ⟨hz, hi.ge⟩
    rw [e] at this ⊢
    exact h.real _ (h.flt.mem_real this)
  obtain ⟨g, h2, h3, h4⟩ := N4_1.reflection_conj Θ x δ hδ (h.cont.mono hin) (h.diff.mono hup) hr
  have hu : ∀ z ∈ ball (x:ℂ) δ, 0 < z.im → 0 < (Θ z).im := fun z hz hi => h.maps (hup ⟨hz, hi⟩)
  exact ⟨δ, hδ, g, h2, N4_1.injOn_reflection hu hr (h.inj.mono hin) h3 h4, fun z hz hi => ⟨hin ⟨hz, hi⟩, h3 z hz hi⟩, fun z hz hi =>
    N4_1.im_neg_of_lower hu h4 hz hi⟩

/-- **The coordinate is open up to the flat side.** -/
theorem Crd.nbd (h : Crd k J f Θ θ F) {w₀ : ℂ} (hw₀ : w₀ ∈ dJ V J) {ε : ℝ} (hε : 0 < ε) :
    ∃ O : Set ℂ, IsOpen O ∧ Θ w₀ ∈ O ∧ ∀ w ∈ O, 0 ≤ w.im → ∃ z ∈ dJ V J, z ∈ ball w₀ ε ∧ Θ z = w := by
  rcases hw₀ with hV | ⟨x, hx, rfl⟩
  · refine ⟨Θ '' (points V ∩ ball w₀ ε), QuantumZipper.CA.isOpen_image_of_injOn' (V.isOpen.inter isOpen_ball) (h.diff.mono inter_subset_left)
      (h.inj.mono fun z hz => .inl hz.1), ⟨w₀, ⟨hV, mem_ball_self hε⟩, rfl⟩, ?_⟩
    rintro _ ⟨z, hz, rfl⟩ -
    exact ⟨z, .inl hz.1, hz.2, rfl⟩
  · obtain ⟨δ, hδ, g, h1, h2, h3, h4⟩ := h.refl hx
    have hs : ball (x:ℂ) (min δ ε) ⊆ ball (x:ℂ) δ := ball_subset_ball (min_le_left _ _)
    have hx0 : (x:ℂ) ∈ ball (x:ℂ) δ := mem_ball_self hδ
    refine ⟨g '' ball (x:ℂ) (min δ ε), QuantumZipper.CA.isOpen_image_of_injOn' isOpen_ball (h1.mono hs) (h2.mono hs),
      ⟨x, mem_ball_self (lt_min hδ hε), (h3 x hx0 (by simp)).2⟩, ?_⟩
    rintro _ ⟨z, hz, rfl⟩ hi
    have hz0 : 0 ≤ z.im := by
      by_contra hn
      exact absurd (h4 z (hs hz) (not_le.1 hn)) (not_lt.2 hi)
    exact ⟨z, (h3 z (hs hz) hz0).1, ball_subset_ball (min_le_right _ _) hz, (h3 z (hs hz) hz0).2.symm⟩

/-- The same on the sphere. -/
theorem Crd.sph (h : Crd k J f Θ θ F) {w₀ : ℂ} (hw₀ : w₀ ∈ dJ V J) {ε : ℝ} (hε : 0 < ε) :
    ∃ O : Set Sph, IsOpen O ∧ pt (Θ w₀) ∈ O ∧ ∀ p ∈ O, p ∈ closure half → ∃ z ∈ dJ V J, z ∈ ball w₀ ε ∧ p = pt (Θ z) := by
  obtain ⟨O, h1, h2, h3⟩ := h.nbd hw₀ hε
  refine ⟨pt '' O, OnePoint.isOpenEmbedding_coe.isOpenMap _ h1, ⟨_, h2, rfl⟩, ?_⟩
  rintro _ ⟨w, hw, rfl⟩ hp
  obtain ⟨z, h4, h5, h6⟩ := h3 w hw (N1_1.mem_closure_half hp)
  exact ⟨z, h4, h5, by rw [h6]⟩

/-- **Null sets of the flat side go to null sets.** -/
theorem Crd.null (h : Crd k J f Θ θ F) {N : Set ℝ} (hN : volume N = 0) : volume ((fun y : ℝ => (Θ y).re) '' (N ∩ J)) = 0 := by
  refine addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume (fun x hx => ?_) (measure_mono_null inter_subset_left hN)
  obtain ⟨δ, hδ, g, h1, -, h3, -⟩ := h.refl hx.2
  have h4 : HasDerivAt g (deriv g x) ((x:ℝ):ℂ) := (h1.differentiableAt (isOpen_ball.mem_nhds (mem_ball_self hδ))).hasDerivAt
  have h5 : HasDerivAt (fun y : ℝ => (g y).re) (deriv g x).re x := h4.real_of_complex
  refine (h5.congr_of_eventuallyEq ?_).differentiableAt.differentiableWithinAt
  have h6 : ∀ᶠ y : ℝ in 𝓝 x, (y:ℂ) ∈ ball (x:ℂ) δ := Complex.continuous_ofReal.continuousAt.preimage_mem_nhds (isOpen_ball.mem_nhds (mem_ball_self hδ))
  filter_upwards [h6] with y hy
  rw [(h3 y hy (by simp)).2]

/-- **The coordinate with another base point.** -/
theorem Crd.turn (h : Crd k J f Θ θ F) (ξ : ℝ) : Crd k J f (fun z => Θ z - (ξ:ℂ)) θ (shiftField ξ F) where
  flt := h.flt
  cont := h.cont.sub continuousOn_const
  inj := fun _ ha _ hb e => h.inj ha hb (sub_left_injective e)
  diff := h.diff.sub_const _
  maps := fun z hz => by
    have h1 : (0:ℝ) < (Θ z).im := h.maps hz
    show (0:ℝ) < (Θ z - (ξ:ℂ)).im
    simpa using h1
  real := fun y hy => by simp [h.real y hy]
  mono := fun a ha b hb hab => by
    have := h.mono ha hb hab
    simp only [Complex.sub_re, Complex.ofReal_re] at this ⊢
    linarith
  lift := ⟨h.lift.1, fun z hz => by
    have : deriv (fun z => Θ z - (ξ:ℂ)) z = deriv Θ z := deriv_sub_const _
    rw [this]; exact h.lift.2 z hz⟩
  zero := h.zero
  field := by
    have hm : MapsTo (fun z => Θ z - (ξ:ℂ)) (points V) (points hWin) := fun z hz => by
      have h1 : (0:ℝ) < (Θ z).im := h.maps hz
      show (0:ℝ) < (Θ z - (ξ:ℂ)).im
      simpa using h1
    rw [show shiftField ξ F = coordField hWin (fun z => z + (ξ : ℂ)) (fun _ => 0) (chi k) F from (N5_2Fin.coordField_scale hWin _ (chi k) F).symm, h.field]
    exact (N14_1.coordField_comp_on (chi k) (N5_2Fin.shift_diff ξ).differentiableOn (N5_2Fin.shift_injOn ξ) (N5_2Fin.shift_mapsTo ξ) continuousOn_const
      (h.diff.sub_const _) (fun a ha b hb e => h.inj (.inl ha) (.inl hb) (sub_left_injective e)) hm h.lift.1
      (fun z _ => sub_add_cancel _ _) (fun z _ => zero_add _) F).symm

end IGBlueprint.Lib.N72_4Fin.Mg
