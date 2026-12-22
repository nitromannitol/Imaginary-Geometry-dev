import IGBlueprint.Lib.N29_8FinLog
import IGBlueprint.Lib.N29_4FinMean
import IGBlueprint.Lib.N26_2R
import IGBlueprint.LensFields

/-!
# Node 29.8: the mean of a crossed lens

`force_eq`: a function which is harmonic off a half path, has the logarithmic bound in every bank chart and
has the four constant values on the old and the new banks is the mean of the forces of the cone word.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric Complex
open scoped NNReal Real

namespace IGBlueprint.Lib.N29_8Fin
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N29_4Fin InteractingSLE IGBlueprint.Lib.N29_7Fin
open IGBlueprint.Lib.N26_2 (chartBound removable_access)

variable {X : HalfPath} {s : ℝ≥0}

/-- A chart of the half plane at the line gives a chart of the exterior of the path. -/
theorem bank_Fi (ha : X.valid) {r : ℝ} (hr : 0 < r) {m : ℂ → ℂ} (hd : DifferentiableOn ℂ m (halfDisk r))
    (hi : InjOn m (halfDisk r)) (hm : MapsTo m (halfDisk r) H)
    (hp : ∀ x ∈ Ioo (-r) r, ∀ L ⊆ H, IsCompact L → ∀ᶠ w in 𝓝[halfDisk r] (x : ℂ), m w ∉ L) :
    bankChart (H \ Kf X s) r (Fi X s ∘ m) := by
  have hF := Fi_conf ha s
  refine ⟨hr, hF.1.comp hd hm, fun u hu v hv h => hi hu hv (hF.2.injOn (hm hu) (hm hv) h),
    fun u hu => hF.2.mapsTo (hm hu), fun x hx L hL hLc => ?_⟩
  have h1 : IsCompact (Gf X s '' L) := hLc.image_of_continuousOn ((mapOut ha s).1.1.continuousOn.mono hL)
  filter_upwards [hp x hx _ (by rintro _ ⟨v, hv, rfl⟩; exact (mapOut ha s).1.2.mapsTo (hL hv)) h1,
    self_mem_nhdsWithin] with w hw hwr hwL
  exact hw ⟨_, hwL, Gf_Fi ha (hm hwr)⟩

theorem compact_low {L : Set ℂ} (hL : L ⊆ H) (hc : IsCompact L) :
    ∃ ε > 0, ∃ R : ℝ, ∀ v ∈ L, ε ≤ v.im ∧ ‖v‖ ≤ R := by
  obtain ⟨R, hR⟩ := hc.isBounded.exists_norm_le
  rcases L.eq_empty_or_nonempty with rfl | hne
  · exact ⟨1, one_pos, 0, fun v hv => absurd hv (notMem_empty v)⟩
  · obtain ⟨v, hv, hmin⟩ := hc.exists_isMinOn hne Complex.continuous_im.continuousOn
    exact ⟨v.im, hL hv, R, fun w hw => ⟨hmin hw, hR w hw⟩⟩

theorem bank_shift (ha : X.valid) (y₀ : ℝ) {r : ℝ} (hr : 0 < r) :
    bankChart (H \ Kf X s) r (Fi X s ∘ fun w => (y₀ : ℂ) + w) := by
  refine bank_Fi ha hr (by fun_prop) (fun u _ v _ h => add_left_cancel h) (fun w hw => ?_) fun x hx L hL hLc => ?_
  · show 0 < ((y₀ : ℂ) + w).im
    have : 0 < w.im := hw.1
    simpa using this
  · obtain ⟨ε, hε, R, h⟩ := compact_low hL hLc
    have h1 : ∀ᶠ w in 𝓝 (x : ℂ), w.im < ε :=
      (isOpen_lt Complex.continuous_im continuous_const).mem_nhds (by show (x : ℂ).im < ε; simpa using hε)
    filter_upwards [mem_nhdsWithin_of_mem_nhds h1] with w hw hwL
    have := (h _ hwL).1
    simp at this; linarith

theorem im_neg_inv (w : ℂ) : (-w⁻¹).im = w.im / Complex.normSq w := by
  rw [Complex.neg_im, Complex.inv_im]; ring

theorem bank_inv (ha : X.valid) {r : ℝ} (hr : 0 < r) :
    bankChart (H \ Kf X s) r (Fi X s ∘ fun w => -w⁻¹) := by
  have h0 : ∀ w ∈ halfDisk r, w ≠ 0 := fun w hw h => by
    have : 0 < w.im := hw.1
    rw [h] at this; simp at this
  refine bank_Fi ha hr (fun w hw => ((differentiableAt_id.inv (h0 w hw)).neg).differentiableWithinAt)
    (fun u _ v _ h => inv_injective (neg_injective h)) (fun w hw => ?_) fun x hx L hL hLc => ?_
  · show 0 < (-w⁻¹).im
    rw [im_neg_inv]; exact div_pos hw.1 (Complex.normSq_pos.2 (h0 w hw))
  · obtain ⟨ε, hε, R, h⟩ := compact_low hL hLc
    by_cases hx0 : x = 0
    · subst hx0
      have h1 : ball (0 : ℂ) (1 / (|R| + 1)) ∈ 𝓝 ((0 : ℝ) : ℂ) := by
        rw [Complex.ofReal_zero]; exact ball_mem_nhds _ (by positivity)
      filter_upwards [mem_nhdsWithin_of_mem_nhds h1, self_mem_nhdsWithin] with w hw hwr hwL
      have h2 := (h _ hwL).2
      rw [norm_neg, norm_inv] at h2
      rw [mem_ball_zero_iff, lt_div_iff₀ (by positivity)] at hw
      have h3 : 0 < ‖w‖ := norm_pos_iff.2 (h0 w hwr)
      rw [inv_le_iff_one_le_mul₀ h3] at h2
      nlinarith [le_abs_self R]
    · have h1 : ContinuousAt (fun w : ℂ => (-w⁻¹).im) (x : ℂ) :=
        Complex.continuous_im.continuousAt.comp (continuousAt_inv₀ (Complex.ofReal_ne_zero.2 hx0)).neg
      have h2 : (-((x : ℂ))⁻¹).im < ε := by rw [im_neg_inv]; simpa using hε
      filter_upwards [mem_nhdsWithin_of_mem_nhds (h1.eventually (Iio_mem_nhds h2))] with w hw hwL
      exact absurd (h _ hwL).1 (not_le.2 hw)

/-- **Uniqueness.** A harmonic function with zero limits at all but three points of the line, for which
the exceptional points and infinity are removable, vanishes. -/
theorem zero_of_limits {D : ℂ → ℝ} (hD : InnerProductSpace.HarmonicOnNhd D H)
    (h0 : ∀ x : ℝ, Tendsto D (𝓝[H] (x : ℂ)) (𝓝 0)) (hi : Tendsto D (cocompact ℂ ⊓ 𝓟 H) (𝓝 0)) :
    ∀ y ∈ H, D y = 0 := by
  have hDc : ContinuousOn D H := fun y hy => (hD y hy).1.continuousAt.continuousWithinAt
  have hb : ∃ C : ℝ, ∀ z ∈ H, |D z| ≤ C := by
    obtain ⟨K, hK, hKs⟩ := Filter.mem_cocompact.1 (Filter.mem_inf_principal.1 (hi.eventually (ball_mem_nhds 0 one_pos)))
    obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall 0
    have hl : ∀ q ∈ {z : ℂ | 0 ≤ z.im}, ∃ y, Tendsto D (𝓝[H] q) (𝓝 y) := fun q hq => by
      rcases eq_or_lt_of_le (show 0 ≤ q.im from hq) with h | h
      · have : ((q.re : ℝ) : ℂ) = q := Complex.ext (by simp) (by simp [← h])
        exact ⟨0, by rw [← this]; exact h0 _⟩
      · exact ⟨_, hDc q h⟩
    have hE := continuousOn_extendFrom (B := {z : ℂ | 0 ≤ z.im}) (fun q hq => H_mem_closure hq) hl
    have hcp : IsCompact (closedBall (0 : ℂ) R ∩ {z : ℂ | 0 ≤ z.im}) :=
      (isCompact_closedBall _ _).inter_right (isClosed_le continuous_const Complex.continuous_im)
    obtain ⟨C, hC⟩ := hcp.exists_bound_of_continuousOn (hE.mono inter_subset_right)
    refine ⟨max C 1, fun z hz => ?_⟩
    by_cases hzR : z ∈ K
    · have := hC z ⟨hR hzR, le_of_lt (show 0 < z.im from hz)⟩
      rw [extendFrom_eq (subset_closure hz) (hDc z hz), Real.norm_eq_abs] at this
      exact this.trans (le_max_left _ _)
    · have := hKs hzR hz
      simp only [dist_zero_right, Real.norm_eq_abs] at this
      exact this.le.trans (le_max_right _ _)
  have h1 : Impl.IsBoundedHarmonicExtension (fun _ => 0) ∅ D := ⟨hD, hb, fun x _ => h0 x⟩
  have h2 : Impl.IsBoundedHarmonicExtension (fun _ => 0) ∅ (fun _ : ℂ => (0 : ℝ)) :=
    ⟨fun y _ => InnerProductSpace.harmonicAt_const 0, ⟨0, fun _ _ => by simp⟩, fun x _ => tendsto_const_nhds⟩
  exact fun y hy => PiecewiseConstant.eqOn_of_isBoundedHarmonicExtension Set.finite_empty h2 h1 hy

end IGBlueprint.Lib.N29_8Fin
