import IGBlueprint.Lib.N27_1_BankPlace
import IGBlueprint.Lib.N27_1_RealPair
import SmallGammaGeodesics.CC.Pullback

/-! Node 27.1, piece 11c: the transition map between two charts of the same side of an arc. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric
open scoped Real Classical

namespace IGBlueprint.Lib.N27_1
open IGBlueprint IGBlueprint.Lib LQGMetric

theorem continuousOn_compactInv {A : Set ℂ} (hA : IsCompact A) {E : ℂ → ℂ} (hE : ContinuousOn E A)
    (hi : InjOn E A) : ContinuousOn (Function.invFunOn E A) (E '' A) := by
  rw [continuousOn_iff_isClosed]
  intro t ht
  refine ⟨E '' (A ∩ t), ((hA.inter_right ht).image_of_continuousOn
    (hE.mono inter_subset_left)).isClosed, ?_⟩
  ext y
  constructor
  · rintro ⟨hy, hyA⟩
    exact ⟨⟨_, ⟨Function.invFunOn_mem hyA, hy⟩, Function.invFunOn_eq hyA⟩, hyA⟩
  · rintro ⟨⟨x, ⟨hx, hxt⟩, rfl⟩, hyA⟩
    refine ⟨?_, hyA⟩
    change Function.invFunOn E A (E x) ∈ t
    rwa [hi (Function.invFunOn_mem hyA) hx (Function.invFunOn_eq hyA)]

/-- The closed half-disk with its circular side. -/
def capDisk (r : ℝ) : Set ℂ := {z | 0 ≤ z.im} ∩ closedBall 0 r

theorem isCompact_capDisk (r : ℝ) : IsCompact (capDisk r) :=
  (isCompact_closedBall _ _).inter_left (isClosed_le continuous_const Complex.continuous_im)

theorem capDisk_subset {r R : ℝ} (h : r < R) : capDisk r ⊆ lidDisk R := fun _ hz =>
  ⟨hz.1, closedBall_subset_ball h hz.2⟩

/-- A boundary chart lying on one side of the real line covers that side near the image of zero. -/
theorem cover_side {φ : ℂ → ℂ} {e : Side} {R r : ℝ} (hr : 0 < r) (hrR : r < R)
    (hc : ContinuousOn φ (lidDisk R)) (hi : InjOn φ (lidDisk R)) (h0 : φ 0 = 0)
    (ho : IsOpen (φ '' halfDisk r))
    (hside : ∀ z ∈ halfDisk R, 0 < e.sign * (-φ z).im)
    (hreal : ∀ z ∈ lidDisk R, z.im = 0 → (φ z).im = 0) :
    ∃ η > 0, (∀ ζ ∈ ball (0:ℂ) η, 0 < e.sign * (-ζ).im → ζ ∈ φ '' halfDisk r) ∧
      ∀ ζ ∈ ball (0:ℂ) η, 0 ≤ e.sign * (-ζ).im → ζ ∈ φ '' capDisk r := by
  have hR : 0 < R := hr.trans hrR
  have hKc : IsCompact (φ '' capDisk r) :=
    (isCompact_capDisk r).image_of_continuousOn (hc.mono (capDisk_subset hrR))
  have hhalf : halfDisk r ⊆ capDisk r := fun z hz =>
    ⟨(show (0:ℝ) < z.im from hz.1).le, ball_subset_closedBall hz.2⟩
  have h0R : (0:ℂ) ∈ lidDisk R := zero_mem_lidDisk hR
  -- the circular side stays away from zero
  let A : Set ℂ := {z | 0 ≤ z.im} ∩ sphere 0 r
  have hA : IsCompact A :=
    (isCompact_sphere _ _).inter_left (isClosed_le continuous_const Complex.continuous_im)
  have hAR : A ⊆ lidDisk R := fun z hz => capDisk_subset hrR ⟨hz.1, sphere_subset_closedBall hz.2⟩
  have hφA : IsClosed (φ '' A) := (hA.image_of_continuousOn (hc.mono hAR)).isClosed
  have h0A : (0:ℂ) ∉ φ '' A := by
    rintro ⟨z, hz, hz0⟩
    have h1 : z = 0 := hi (hAR hz) h0R (hz0.trans h0.symm)
    have h2 := hz.2
    rw [h1, mem_sphere, dist_self] at h2
    exact hr.ne h2
  obtain ⟨η, hη, hball⟩ := Metric.isOpen_iff.1 hφA.isOpen_compl 0 h0A
  let C : Set ℂ := ball (0:ℂ) η ∩ {ζ | 0 < e.sign * (-ζ).im}
  have hlin : ∀ ζ : ℂ, e.sign * (-ζ).im = -(e.sign * ζ.im) := fun ζ => by
    rw [Complex.neg_im]; ring
  have hCc : IsPreconnected C := by
    refine ((convex_ball (0:ℂ) η).inter ?_).isPreconnected
    intro x hx y hy a b ha hb hab
    have hx' : 0 < e.sign * (-x).im := hx
    have hy' : 0 < e.sign * (-y).im := hy
    show 0 < e.sign * (-(a • x + b • y)).im
    rw [hlin] at hx' hy' ⊢
    have h1 : (a • x + b • y).im = a * x.im + b * y.im := by simp
    rw [h1]
    rcases ha.eq_or_lt with rfl | ha
    · have : b = 1 := by linarith
      subst this
      linarith
    · have h2 := mul_pos ha hx'
      have h3 := mul_nonneg hb hy'.le
      nlinarith
  have hCO : C ⊆ φ '' halfDisk r := by
    refine hCc.subset_of_closure_inter_subset ho ?_ ?_
    · -- small heights
      have h1 : Tendsto (fun t : ℝ => (t:ℂ) * Complex.I) (𝓝[>] 0) (𝓝[lidDisk R] 0) := by
        refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
        · have h2 : Continuous fun t : ℝ => (t:ℂ) * Complex.I := by fun_prop
          simpa using (h2.tendsto 0).mono_left nhdsWithin_le_nhds
        · filter_upwards [lidDisk_push h0R] with t ht
          simpa using halfDisk_subset_lidDisk R ht
      have h2 : Tendsto (fun t : ℝ => φ (t * Complex.I)) (𝓝[>] 0) (𝓝 0) := by
        have := (hc 0 h0R).tendsto.comp h1
        rwa [h0] at this
      have h3 := h2.eventually (isOpen_ball.mem_nhds (mem_ball_self hη))
      have h4 := lidDisk_push (r := r) (z := 0) (zero_mem_lidDisk hr)
      obtain ⟨t, ht1, ht2⟩ := (h3.and h4).exists
      rw [zero_add] at ht2
      have ht3 : (t:ℂ) * Complex.I ∈ halfDisk R := ⟨ht2.1, ball_subset_ball hrR.le ht2.2⟩
      exact ⟨_, ⟨ht1, hside _ ht3⟩, mem_image_of_mem _ ht2⟩
    · rintro ζ ⟨hζ, hζC⟩
      obtain ⟨z, hz, rfl⟩ := closure_minimal (image_mono hhalf) hKc.isClosed hζ
      have hzR := capDisk_subset hrR hz
      have h1 : z.im ≠ 0 := fun h2 => by
        have h3 : 0 < e.sign * (-φ z).im := hζC.2
        rw [hlin, hreal z hzR h2, mul_zero, neg_zero] at h3
        exact lt_irrefl _ h3
      have h2 : ‖z‖ ≠ r := fun h3 =>
        hball hζC.1 (mem_image_of_mem _ ⟨hz.1, mem_sphere_zero_iff_norm.2 h3⟩)
      refine mem_image_of_mem _ ⟨lt_of_le_of_ne hz.1 (Ne.symm h1), ?_⟩
      exact mem_ball_zero_iff.2 (lt_of_le_of_ne (mem_closedBall_zero_iff.1 hz.2) h2)
  refine ⟨η, hη, fun ζ h1 h2 => hCO ⟨h1, h2⟩, fun ζ h1 h2 => ?_⟩
  have h3 : ζ ∈ closure C := by
    have h4 : Continuous fun t : ℝ => ζ - (t * e.sign : ℝ) * Complex.I := by fun_prop
    have h5 : Tendsto (fun t : ℝ => ζ - (t * e.sign : ℝ) * Complex.I) (𝓝[>] 0) (𝓝 ζ) := by
      simpa using (h4.tendsto 0).mono_left nhdsWithin_le_nhds
    refine mem_closure_of_tendsto h5 ?_
    filter_upwards [h5.eventually (isOpen_ball.mem_nhds h1), self_mem_nhdsWithin] with t ht ht0
    refine ⟨ht, ?_⟩
    show 0 < e.sign * (-(ζ - (t * e.sign : ℝ) * Complex.I)).im
    have h6 : (ζ - (t * e.sign : ℝ) * Complex.I).im = ζ.im - t * e.sign := by
      simp
    rw [hlin] at h2 ⊢
    rw [h6]
    have h7 : e.sign * e.sign = 1 := by cases e <;> simp [Side.sign]
    have h8 : (0:ℝ) < t := ht0
    nlinarith
  exact closure_minimal (hCO.trans (image_mono hhalf)) hKc.isClosed h3

/-- The transition map between two charts of the same side. -/
theorem transition {g₁ g₂ : ℂ → ℂ} {f : ℂ ≃ₜ ℂ} {e : Side} {R₁ R₂ : ℝ} (hR₁ : 0 < R₁) (hR₂ : 0 < R₂)
    (hc₁ : ContinuousOn g₁ (lidDisk R₁)) (hi₁ : InjOn g₁ (lidDisk R₁))
    (hd₁ : DifferentiableOn ℂ g₁ (halfDisk R₁))
    (hc₂ : ContinuousOn g₂ (lidDisk R₂)) (hi₂ : InjOn g₂ (lidDisk R₂))
    (hd₂ : DifferentiableOn ℂ g₂ (halfDisk R₂))
    (h0₁ : f (g₁ 0) = 0) (h0₂ : f (g₂ 0) = 0)
    (hs₁ : ∀ z ∈ halfDisk R₁, 0 < e.sign * (-f (g₁ z)).im)
    (hs₂ : ∀ z ∈ halfDisk R₂, 0 < e.sign * (-f (g₂ z)).im)
    (hr₁ : ∀ z ∈ lidDisk R₁, z.im = 0 → (f (g₁ z)).im = 0)
    (hr₂ : ∀ z ∈ lidDisk R₂, z.im = 0 → (f (g₂ z)).im = 0) :
    ∃ ρ, 0 < ρ ∧ ρ ≤ R₂ ∧ ∃ h : ℂ → ℂ, (∀ z ∈ lidDisk ρ, h z ∈ lidDisk R₁ ∧ g₁ (h z) = g₂ z) ∧
      ContinuousOn h (lidDisk ρ) ∧ InjOn h (lidDisk ρ) ∧ DifferentiableOn ℂ h (halfDisk ρ) ∧
      MapsTo h (halfDisk ρ) (halfDisk R₁) ∧ (∀ z ∈ lidDisk ρ, z.im = 0 → (h z).im = 0) ∧
      h 0 = 0 := by
  have hr : 0 < R₁ / 2 := half_pos hR₁
  have hrR : R₁ / 2 < R₁ := half_lt_self hR₁
  have hhO : ∀ r, IsOpen (halfDisk r) := fun r =>
    (isOpen_lt continuous_const Complex.continuous_im).inter isOpen_ball
  have hhr : halfDisk (R₁/2) ⊆ halfDisk R₁ := fun z hz => ⟨hz.1, ball_subset_ball hrR.le hz.2⟩
  have hdr : DifferentiableOn ℂ g₁ (halfDisk (R₁/2)) := hd₁.mono hhr
  have hir : InjOn g₁ (halfDisk (R₁/2)) := hi₁.mono (hhr.trans (halfDisk_subset_lidDisk R₁))
  have ho : IsOpen ((fun z => f (g₁ z)) '' halfDisk (R₁/2)) := by
    have h1 := f.isOpenMap _ (SmallGammaGeodesics.CC.isOpen_image_conf (hhO _) hdr hir)
    rwa [← image_comp] at h1
  obtain ⟨η, hη, hO, hK⟩ := cover_side (φ := fun z => f (g₁ z)) (e := e) hr hrR
    (f.continuous.comp_continuousOn hc₁) (f.injective.comp_injOn hi₁) h0₁ ho hs₁ hr₁
  have h0R : (0:ℂ) ∈ lidDisk R₂ := zero_mem_lidDisk hR₂
  -- the small radius
  have h1 : ∀ᶠ z in 𝓝[lidDisk R₂] (0:ℂ), f (g₂ z) ∈ ball (0:ℂ) η := by
    have h2 : ContinuousWithinAt (fun z => f (g₂ z)) (lidDisk R₂) 0 :=
      f.continuous.continuousAt.comp_continuousWithinAt (hc₂ 0 h0R)
    exact h2.eventually (isOpen_ball.mem_nhds (by
      show f (g₂ 0) ∈ ball (0:ℂ) η
      rw [h0₂]
      exact mem_ball_self hη))
  obtain ⟨ρ₀, hρ₀, hρ₀'⟩ := Metric.mem_nhdsWithin_iff.1 h1
  have hρ : 0 < min ρ₀ R₂ := lt_min hρ₀ hR₂
  have hsub : lidDisk (min ρ₀ R₂) ⊆ lidDisk R₂ := fun z hz =>
    ⟨hz.1, ball_subset_ball (min_le_right _ _) hz.2⟩
  have hsubh : halfDisk (min ρ₀ R₂) ⊆ halfDisk R₂ := fun z hz =>
    ⟨hz.1, ball_subset_ball (min_le_right _ _) hz.2⟩
  have hη' : ∀ z ∈ lidDisk (min ρ₀ R₂), f (g₂ z) ∈ ball (0:ℂ) η := fun z hz =>
    hρ₀' ⟨ball_subset_ball (min_le_left _ _) hz.2, hsub hz⟩
  have hside : ∀ z ∈ lidDisk (min ρ₀ R₂), 0 ≤ e.sign * (-f (g₂ z)).im := by
    intro z hz
    rcases (show 0 ≤ z.im from hz.1).eq_or_lt with h2 | h2
    · rw [Complex.neg_im, hr₂ z (hsub hz) h2.symm]
      simp
    · exact (hs₂ z ⟨h2, (hsub hz).2⟩).le
  have himg : ∀ z ∈ lidDisk (min ρ₀ R₂), g₂ z ∈ g₁ '' capDisk (R₁/2) := by
    intro z hz
    obtain ⟨u, hu, hu'⟩ := hK _ (hη' z hz) (hside z hz)
    exact ⟨u, hu, f.injective hu'⟩
  have himg' : ∀ z ∈ halfDisk (min ρ₀ R₂), g₂ z ∈ g₁ '' halfDisk (R₁/2) := by
    intro z hz
    obtain ⟨u, hu, hu'⟩ := hO _ (hη' z (halfDisk_subset_lidDisk _ hz)) (hs₂ z (hsubh hz))
    exact ⟨u, hu, f.injective hu'⟩
  have hcapi : InjOn g₁ (capDisk (R₁/2)) := hi₁.mono (capDisk_subset hrR)
  have hhalfcap : halfDisk (R₁/2) ⊆ capDisk (R₁/2) := fun z hz =>
    ⟨(show (0:ℝ) < z.im from hz.1).le, ball_subset_closedBall hz.2⟩
  let ψ : ℂ → ℂ := Function.invFunOn g₁ (capDisk (R₁/2))
  have hψ : ∀ u ∈ capDisk (R₁/2), ψ (g₁ u) = u := fun u hu =>
    hcapi (Function.invFunOn_mem ⟨u, hu, rfl⟩) hu (Function.invFunOn_eq ⟨u, hu, rfl⟩)
  have hmem : ∀ z ∈ lidDisk (min ρ₀ R₂), ψ (g₂ z) ∈ capDisk (R₁/2) ∧ g₁ (ψ (g₂ z)) = g₂ z :=
    fun z hz => ⟨Function.invFunOn_mem (himg z hz), Function.invFunOn_eq (himg z hz)⟩
  have hmem' : ∀ z ∈ halfDisk (min ρ₀ R₂), ψ (g₂ z) ∈ halfDisk (R₁/2) := by
    intro z hz
    obtain ⟨u, hu, hu'⟩ := himg' z hz
    rw [← hu', hψ u (hhalfcap hu)]
    exact hu
  have h00 : (0:ℂ) ∈ lidDisk (min ρ₀ R₂) := zero_mem_lidDisk hρ
  refine ⟨min ρ₀ R₂, hρ, min_le_right _ _, fun z => ψ (g₂ z),
    fun z hz => ⟨capDisk_subset hrR (hmem z hz).1, (hmem z hz).2⟩, ?_, ?_, ?_,
    fun z hz => hhr (hmem' z hz), ?_, ?_⟩
  · exact (continuousOn_compactInv (isCompact_capDisk _) (hc₁.mono (capDisk_subset hrR)) hcapi).comp
      (hc₂.mono hsub) himg
  · intro z hz w hw hzw
    refine hi₂ (hsub hz) (hsub hw) ?_
    rw [← (hmem z hz).2, ← (hmem w hw).2]
    exact congrArg g₁ hzw
  · exact (SmallGammaGeodesics.CC.differentiableOn_leftInv (hhO _) hdr hir
      fun u hu => hψ u (hhalfcap hu)).comp (hd₂.mono hsubh) himg'
  · intro z hz h2
    by_contra h3
    have h4 := hmem z hz
    have h5 : ψ (g₂ z) ∈ halfDisk R₁ :=
      ⟨lt_of_le_of_ne h4.1.1 (Ne.symm h3), (capDisk_subset hrR h4.1).2⟩
    have h6 := hs₁ _ h5
    rw [h4.2, Complex.neg_im, hr₂ z (hsub hz) h2] at h6
    simp at h6
  · have h2 := hmem 0 h00
    refine hi₁ (capDisk_subset hrR h2.1) (zero_mem_lidDisk hR₁) (f.injective ?_)
    rw [h2.2, h0₁, h0₂]

end IGBlueprint.Lib.N27_1
