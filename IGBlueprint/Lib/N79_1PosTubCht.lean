import IGBlueprint.Lib.N79_1PosTubGeo

/-!
# Step 1a of 79.1, part `TubeStep`: the chart of a parallelogram

`par_chart`: a chart of the parallelogram from the half-plane, from the start of the middle line to its end, with the argument of its derivative (it
goes down at the start), and the places of the four corners.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped Real

namespace IGBlueprint.Lib.N79_1Pos

open IGBlueprint IGBlueprint.Lib.N4_5 IGBlueprint.Lib.N4_5B

/-- What is needed of the chart `f` with argument `A`: the corners are at `x₁`, `x₂` and `-y₁`, `-y₂`. -/
structure Fine (s a m b : ℝ) (f : SphereMap) (A : ℂ → ℝ) (x₁ x₂ y₁ y₂ : ℝ) : Prop where
  chord : ChordChart f (pt '' par s a m b) (pt (mid a m 0)) (pt (mid a m s))
  lift : Lift H (localCoord f) A
  start : Tendsto A (𝓝[H] 0) (𝓝 (-(π / 2)))
  real : ∀ x : ℝ, f (realPt x) = pt (localCoord f x) ∧ localCoord f x ∈ rim s a m b
  hx : 0 < x₁ ∧ x₁ < x₂
  hy : 0 < y₁ ∧ y₁ < y₂
  low : ∀ x : ℝ, 0 < x → hgt a m (localCoord f x) < 0
  high : ∀ x : ℝ, x < 0 → 0 < hgt a m (localCoord f x)
  low₁ : ∀ x : ℝ, 0 < x → x < x₁ → (localCoord f x).re = 0
  low₂ : ∀ x : ℝ, x₁ < x → x < x₂ → (localCoord f x).re ∈ Ioo 0 s
  low₃ : ∀ x : ℝ, x₂ < x → (localCoord f x).re = s
  high₁ : ∀ x : ℝ, x < 0 → -y₁ < x → (localCoord f x).re = 0
  high₂ : ∀ x : ℝ, x < -y₁ → -y₂ < x → (localCoord f x).re ∈ Ioo 0 s
  high₃ : ∀ x : ℝ, x < -y₂ → (localCoord f x).re = s

/-- A continuous function without zeros on a connected set keeps its sign. -/
theorem keep_sign {S : Set ℝ} (hS : IsPreconnected S) {g : ℝ → ℝ} (hg : ContinuousOn g S) (h0 : ∀ x ∈ S, g x ≠ 0) {y : ℝ} (hy : y ∈ S)
    (h : 0 < g y) : ∀ x ∈ S, 0 < g x := fun x hx => by
  by_contra hn
  obtain ⟨z, hz, e⟩ := hS.intermediate_value hx hy hg ⟨not_lt.1 hn, h.le⟩
  exact h0 z hz e

theorem tendsto_realPt : Tendsto realPt atTop (𝓝 pole) ∧ Tendsto (fun x => realPt (-x)) atTop (𝓝 pole) := by
  have h : Tendsto realPt (cocompact ℝ) (𝓝 pole) := by
    have h1 : Tendsto (fun z : ℂ => pt z) (cocompact ℂ) (𝓝 pole) := by
      rw [← coclosedCompact_eq_cocompact]; exact OnePoint.tendsto_coe_infty
    exact h1.comp Complex.isometry_ofReal.isClosedEmbedding.tendsto_cocompact
  exact ⟨h.mono_left atTop_le_cocompact, (h.mono_left atBot_le_cocompact).comp tendsto_neg_atTop_atBot⟩

variable {s a m b : ℝ}

/-- The turn at the start: the chart goes down there. -/
theorem start_turn (hs : 0 < s) (hb : 0 < b) {F : ℂ → ℂ} (hd : DifferentiableOn ℂ F H) (hH : ∀ z ∈ H, F z ∈ par s a m b)
    (hc : ContinuousOn F {z | 0 ≤ z.im}) (hi : InjOn F {z | 0 ≤ z.im}) (h0 : F 0 = mid a m 0) (hr : ∀ x : ℝ, F x ∈ rim s a m b) :
    ∃ A : ℂ → ℝ, Lift H F A ∧ Tendsto A (𝓝[H] 0) (𝓝 (-(π / 2))) ∧
      ∃ δ > 0, ∀ x : ℝ, |x| < δ → (0 ≤ x → hgt a m (F x) ≤ 0) ∧ (x ≤ 0 → 0 ≤ hgt a m (F x)) := by
  have hcR : Continuous fun x : ℝ => F x := hc.comp_continuous Complex.continuous_ofReal fun x => by simp
  -- near 0 the frontier point is on the first edge
  obtain ⟨δ, hδ, hre⟩ : ∃ δ > 0, ∀ x : ℝ, |x| < δ → (F x).re = 0 := by
    have ho : IsOpen {x : ℝ | (F x).re < s ∧ |hgt a m (F x)| < b} :=
      (isOpen_lt (Complex.continuous_re.comp hcR) continuous_const).inter (isOpen_lt (continuous_hgt.comp hcR).abs continuous_const)
    have hm : (0 : ℝ) ∈ {x : ℝ | (F x).re < s ∧ |hgt a m (F x)| < b} := by
      show (F ((0 : ℝ) : ℂ)).re < s ∧ |hgt a m (F ((0 : ℝ) : ℂ))| < b
      rw [Complex.ofReal_zero, h0, mid_re, hgt_mid, abs_zero]; exact ⟨hs, hb⟩
    obtain ⟨δ, hδ, h⟩ := Metric.isOpen_iff.1 ho 0 hm
    refine ⟨δ, hδ, fun x hx => ?_⟩
    have h1 := h (show x ∈ Metric.ball (0 : ℝ) δ by rwa [Metric.mem_ball, Real.dist_eq, sub_zero])
    rcases (hr x).2.2 with h2 | h2 | h2
    · exact h2
    · exact absurd h2 h1.1.ne
    · exact absurd h2 h1.2.ne
  set G : ℂ → ℂ := fun z => Complex.I * F z + a with hG
  have hsub : H ∪ (fun r : ℝ => (r : ℂ)) '' Ioo (-δ) δ ⊆ {z : ℂ | 0 ≤ z.im} := by
    rintro z (hz | ⟨r, -, rfl⟩)
    · exact le_of_lt (show 0 < z.im from hz)
    · simp
  have hGc : ContinuousOn G (H ∪ (fun r : ℝ => (r : ℂ)) '' Ioo (-δ) δ) :=
    (continuousOn_const.mul (hc.mono hsub)).add continuousOn_const
  have hGd : DifferentiableOn ℂ G H := (hd.const_mul _).add_const _
  obtain ⟨A, hA, hA0⟩ := exists_lift_calibrated (F := G) (I := Ioo (-δ) δ) hGd (fun z hz => by
      show 0 < (Complex.I * F z + a).im
      have := (hH z hz).1.1
      simpa using this) isOpen_Ioo isPreconnected_Ioo hGc (fun z hz w hw e => hi (hsub hz) (hsub hw) (by
        have := add_right_cancel e
        exact mul_left_cancel₀ Complex.I_ne_zero this)) fun t ht => by
      show (Complex.I * F t + a).im = 0
      have := hre t (abs_lt.2 ht)
      simpa using this
  have h0m : (0 : ℝ) ∈ Ioo (-δ) δ := ⟨by linarith, hδ⟩
  refine ⟨fun z => A z - π / 2, ⟨hA.1.sub continuousOn_const, fun z hz => ?_⟩, ?_, δ, hδ, fun x hx => ?_⟩
  · have h1 : deriv G z = Complex.I * deriv F z := by
      have hz' : DifferentiableAt ℂ F z := (hd z hz).differentiableAt (isOpen_QH.mem_nhds hz)
      exact ((hz'.hasDerivAt.const_mul Complex.I).add_const (a : ℂ)).deriv
    obtain ⟨h2, h3⟩ := hA.2 z hz
    rw [h1] at h2 h3
    refine ⟨right_ne_zero_of_mul h2, ?_⟩
    rw [norm_mul, Complex.norm_I, one_mul] at h3
    have h4 : cis (A z - π / 2) = -Complex.I * cis (A z) := by
      unfold cis
      rw [Complex.ofReal_sub, sub_mul, Complex.exp_sub]
      push_cast
      rw [Complex.exp_pi_div_two_mul_I, Complex.div_I]; ring
    rw [h4]
    linear_combination (-Complex.I) * h3 + deriv F z * Complex.I_mul_I
  · have := (hA0 0 h0m).sub_const (π / 2)
    rwa [zero_sub, Complex.ofReal_zero] at this
  · have hx' := abs_lt.1 hx
    have hpos : ∀ t ∈ Ioo (-δ) δ, ∀ᶠ z in 𝓝[QuantumZipper.H] (t : ℂ), 0 ≤ (deriv G z).re := fun t ht => eventually_re_nonneg hA (hA0 t ht)
    have hGre : ∀ x : ℝ, |x| < δ → (G x).re = -hgt a m (F x) := fun x hx => by
      show (Complex.I * F x + a).re = _
      unfold hgt; rw [hre x hx]; simp; ring
    have hG0 : (G ((0 : ℝ) : ℂ)).re = 0 := by
      rw [hGre 0 (by rwa [abs_zero]), Complex.ofReal_zero, h0, hgt_mid, neg_zero]
    constructor
    · intro h
      have := re_le_of_deriv hGd hGc h (fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩) hpos
      rw [hG0, hGre x hx] at this; linarith
    · intro h
      have := re_le_of_deriv hGd hGc h (fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩) hpos
      rw [hG0, hGre x hx] at this; linarith

theorem par_chart (hs : 0 < s) (hb : 0 < b) (a m : ℝ) : ∃ f A x₁ x₂ y₁ y₂, Fine s a m b f A x₁ x₂ y₁ y₂ := by
  obtain ⟨hz, hcomp⟩ := comp_par (a := a) (m := m) hs hb
  have hne : mid a m 0 ≠ mid a m s := fun h => by
    have := congrArg Complex.re h
    rw [mid_re, mid_re] at this; exact hs.ne this
  obtain ⟨f, hf, himg, hfr⟩ := exists_stripChart (jordan_par hs hb) hz (by rw [hcomp]; exact bounded_par)
    (mid_frontier (x := 0) hs hb ⟨le_rfl, hs.le⟩ (Or.inl rfl)) (mid_frontier (x := s) hs hb ⟨hs.le, le_rfl⟩ (Or.inr rfl)) hne
  rw [hcomp] at hf himg
  obtain ⟨⟨⟨⟨h1, h2, hbij, hfc, hdiff⟩, hcont⟩, hf0, hfp⟩, hinj⟩ := hf
  have hcl : ∀ z : ℂ, 0 ≤ z.im → pt z ∈ closure half := fun z hz => pt_mem_closure_half hz
  have hfin : ∀ z : ℂ, 0 ≤ z.im → f (pt z) ≠ pole := fun z hz h => by
    obtain ⟨w, -, hw⟩ : f (pt z) ∈ pt '' (par s a m b ∪ frontier (par s a m b)) := himg ▸ mem_image_of_mem f (hcl z hz)
    rw [h] at hw
    exact OnePoint.coe_ne_infty w hw
  have hpt : ∀ z : ℂ, 0 ≤ z.im → pt (localCoord f z) = f (pt z) := fun z hz => pt_value' (hfin z hz)
  have hH : ∀ z ∈ H, localCoord f z ∈ par s a m b := fun z hz => by
    obtain ⟨w, hw, e⟩ := hbij.mapsTo (pt_mem_half hz)
    have : localCoord f z = w := by show value (f (pt z)) = w; rw [← e]; rfl
    rwa [this]
  have hR : ∀ x : ℝ, localCoord f x ∈ rim s a m b := fun x => by
    obtain ⟨w, hw, e⟩ : f (realPt x) ∈ pt '' frontier (par s a m b) := hfr ▸ mem_image_of_mem f (realPt_mem_frontier x)
    have : localCoord f x = w := by show value (f (realPt x)) = w; rw [← e]; rfl
    rw [this]; exact frontier_par hw
  have hc : ContinuousOn (localCoord f) {z | 0 ≤ z.im} := fun z hz => by
    have h3 : ContinuousWithinAt (f ∘ pt) {z | 0 ≤ z.im} z :=
      (hcont (pt z) (hcl z hz)).comp OnePoint.continuous_coe.continuousWithinAt fun w hw => hcl w hw
    exact ContinuousAt.comp_continuousWithinAt (g := value) (f := f ∘ pt) (continuousAt_value (hfin z hz)) h3
  have hi : InjOn (localCoord f) {z | 0 ≤ z.im} := fun z hz w hw e =>
    OnePoint.coe_injective (hinj (hcl z hz) (hcl w hw) (by
      have e' := congrArg pt e
      rwa [hpt z hz, hpt w hw] at e'))
  have hd : DifferentiableOn ℂ (localCoord f) H := fun z hz =>
    (hdiff z (pt_mem_half hz) (hfin z (le_of_lt (show 0 < z.im from hz)))).differentiableWithinAt
  have h0 : localCoord f 0 = mid a m 0 := by show value (f (pt 0)) = _; rw [hf0]; rfl
  obtain ⟨A, hA, hA0, δ, hδ, hsg⟩ := start_turn hs hb hd hH hc hi h0 hR
  have hcR : Continuous fun x : ℝ => localCoord f x := hc.comp_continuous Complex.continuous_ofReal fun x => by simp
  have hiR : ∀ x y : ℝ, localCoord f x = localCoord f y → x = y := fun x y e => by
    exact_mod_cast hi (show 0 ≤ (x : ℂ).im by simp) (show 0 ≤ (y : ℂ).im by simp) e
  have hlim : ∀ u : ℝ → ℝ, Tendsto (fun x => realPt (u x)) atTop (𝓝 pole) →
      Tendsto (fun x => localCoord f (u x)) atTop (𝓝 (mid a m s)) := fun u hu => by
    have h3 : Tendsto (fun x => f (realPt (u x))) atTop (𝓝 (f pole)) :=
      (hcont pole pole_mem_closure_half).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨hu, Eventually.of_forall fun x => hcl _ (by simp)⟩)
    rw [hfp] at h3
    exact (continuousAt_value (p := pt (mid a m s)) (OnePoint.coe_ne_infty _)).tendsto.comp h3
  -- off the ends the frontier point is off the middle line
  have hend : ∀ x : ℝ, localCoord f x ≠ mid a m s := fun x h => by
    have h3 : f (realPt x) = f pole := by rw [hfp, ← h]; exact (hpt x (by simp)).symm
    exact OnePoint.coe_ne_infty _ (hinj (hcl _ (by simp)) pole_mem_closure_half h3)
  have hoff : ∀ x : ℝ, x ≠ 0 → hgt a m (localCoord f x) ≠ 0 := fun x hx h => by
    have e : localCoord f x = mid a m (localCoord f x).re := by
      refine Complex.ext (by rw [mid_re]) ?_
      unfold hgt at h
      simp only [mid, Complex.add_im, Complex.ofReal_im, Complex.im_ofReal_mul, Complex.I_im, mul_one, zero_add]
      linarith
    rcases (hR x).2.2 with h3 | h3 | h3
    · rw [h3, ← h0] at e
      exact hx (hiR x 0 (by rw [Complex.ofReal_zero]; exact e))
    · rw [h3] at e; exact hend x e
    · rw [h, abs_zero] at h3; exact hb.ne h3
  have hhc : Continuous fun x : ℝ => hgt a m (localCoord f x) := continuous_hgt.comp hcR
  have hlow : ∀ x : ℝ, 0 < x → hgt a m (localCoord f x) < 0 := fun x hx => by
    have hd2 : |δ / 2| < δ := by rw [abs_of_pos (by linarith)]; linarith
    have h3 : 0 < -hgt a m (localCoord f (δ / 2 : ℝ)) :=
      neg_pos.2 (lt_of_le_of_ne ((hsg _ hd2).1 (by linarith)) (hoff _ (by linarith)))
    have := keep_sign isPreconnected_Ioi (g := fun x : ℝ => -hgt a m (localCoord f x)) hhc.neg.continuousOn
      (fun x hx => neg_ne_zero.2 (hoff x (ne_of_gt hx))) (show δ / 2 ∈ Ioi (0 : ℝ) by simpa using hδ) h3 x hx
    exact neg_pos.1 this
  have hhigh : ∀ x : ℝ, x < 0 → 0 < hgt a m (localCoord f x) := fun x hx => by
    have hd2 : |-(δ / 2)| < δ := by rw [abs_neg, abs_of_pos (by linarith)]; linarith
    have h3 : 0 < hgt a m (localCoord f (-(δ / 2) : ℝ)) :=
      lt_of_le_of_ne ((hsg _ hd2).2 (by linarith)) (hoff _ (by linarith)).symm
    exact keep_sign isPreconnected_Iio (g := fun x : ℝ => hgt a m (localCoord f x)) hhc.continuousOn
      (fun x hx => hoff x (ne_of_lt hx)) (show -(δ / 2) ∈ Iio (0 : ℝ) by simpa using hδ) h3 x hx
  obtain ⟨x₁, x₂, a1, a2, a3, a4, a5⟩ := half_run hs hb (F := fun x : ℝ => localCoord f x) hcR.continuousOn (fun x _ y _ e => hiR x y e)
    (fun x _ => hR x) (by simpa using h0) (hlim id tendsto_realPt.1) (σ := -1) fun x hx => by have := hlow x hx; linarith
  obtain ⟨y₁, y₂, b1, b2, b3, b4, b5⟩ := half_run hs hb (F := fun x : ℝ => localCoord f (-x : ℝ)) (hcR.comp continuous_neg).continuousOn
    (fun x _ y _ e => neg_injective (hiR _ _ e)) (fun x _ => hR _) (by simpa using h0) (hlim (fun x => -x) tendsto_realPt.2) (σ := 1)
    fun x hx => by have := hhigh (-x) (by linarith); linarith
  refine ⟨f, A, x₁, x₂, y₁, y₂, ⟨⟨⟨h1, h2, hbij, hfc, hdiff⟩, hcont⟩, hf0, hfp⟩, hA, hA0, fun x => ⟨(hpt x (by simp)).symm, hR x⟩,
    ⟨a1, a2⟩, ⟨b1, b2⟩, hlow, hhigh, a3, a4, a5, fun x hx h => ?_, fun x hx h => ?_, fun x h => ?_⟩
  · have := b3 (-x) (by linarith) (by linarith); simpa only [neg_neg] using this
  · have := b4 (-x) (by linarith) (by linarith); simpa only [neg_neg] using this
  · have := b5 (-x) (by linarith); simpa only [neg_neg] using this

end IGBlueprint.Lib.N79_1Pos
