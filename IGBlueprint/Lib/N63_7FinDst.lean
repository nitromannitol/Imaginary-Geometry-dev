import IGBlueprint.Lib.N27_6FinKoe
import IGBlueprint.Lib.N4_1Refl
import IGBlueprint.Lib.N57_2FinTrn
import QuantumZipper.Proofs.Complex.KoebeBasic

/-!
# Node 63.7: a univalent map of a large half-disk

`Hch G ρ`: a univalent map `G` of the half-disk of radius `ρ` into the half-plane, real and not zero on the diameter. `Hch.arg_base`: a lift of the
angle of `G'` which is small at a point `p` vanishes at the diameter, if `ρ` is large. `Hch.pos_base`, `Hch.neg_base`: then the angle of `G p` gives the
sign of `G` on the diameter. The proofs are the Koebe estimates for the reflected map and for its logarithm.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Complex
open scoped Real ComplexConjugate

namespace IGBlueprint.Lib.N63_7Fin

open IGBlueprint IGBlueprint.Lib
open QuantumZipper.CA.Koebe (koebeDistExp koebeDistExp_pos koebeCovConst koebeCovConst_pos koebeCovConst_mul_le_infDist exists_log_of_ne_zero_ball)

/-- The half-disk with its diameter. -/
def hd0 (ρ : ℝ) : Set ℂ := ball (0:ℂ) ρ ∩ {z | 0 ≤ z.im}

/-- A univalent map of a half-disk into the half-plane, real and not zero on the diameter. -/
structure Hch (G : ℂ → ℂ) (ρ : ℝ) : Prop where
  pos : 0 < ρ
  cont : ContinuousOn G (hd0 ρ)
  inj : InjOn G (hd0 ρ)
  hol : DifferentiableOn ℂ G (halfDisk ρ)
  up : MapsTo G (halfDisk ρ) H
  re : ∀ z ∈ hd0 ρ, z.im = 0 → (G z).im = 0
  ne : ∀ z ∈ hd0 ρ, G z ≠ 0

variable {G : ℂ → ℂ} {ρ : ℝ}

/-- The constant of the estimates. -/
def Kd : ℝ := 2 * koebeDistExp + 2 * π / koebeCovConst

theorem Kd_pos : 0 < Kd := by
  have := koebeDistExp_pos; have := koebeCovConst_pos; have := Real.pi_pos
  unfold Kd; positivity

/-- The reflected map. -/
structure Rf (G g : ℂ → ℂ) (ρ : ℝ) : Prop where
  hol : DifferentiableOn ℂ g (ball 0 ρ)
  inj : InjOn g (ball 0 ρ)
  eq : ∀ z ∈ hd0 ρ, g z = G z
  ne : ∀ z ∈ ball (0:ℂ) ρ, g z ≠ 0

theorem Hch.refl (h : Hch G ρ) : ∃ g, Rf G g ρ := by
  have z0 : ((0:ℝ):ℂ) = 0 := ofReal_zero
  have hup : ∀ z ∈ ball (0:ℂ) ρ, 0 < z.im → 0 < (G z).im := fun z hz hi => h.up ⟨hi, hz⟩
  have hre : ∀ z ∈ ball (0:ℂ) ρ, z.im = 0 → (G z).im = 0 := fun z hz hi => h.re z ⟨hz, hi.ge⟩ hi
  obtain ⟨g, g1, g2, g3⟩ := N4_1.reflection_conj G 0 ρ h.pos (by rw [z0]; exact h.cont)
    (by rw [z0]; exact h.hol.mono fun z hz => ⟨hz.2, hz.1⟩) (by rw [z0]; exact hre)
  have g4 := N4_1.injOn_reflection (f := G) (g := g) (x := 0) (δ := ρ) (by rw [z0]; exact hup) (by rw [z0]; exact hre)
    (by rw [z0]; exact h.inj) g2 g3
  rw [z0] at g1 g2 g3 g4
  refine ⟨g, g1, g4, fun z hz => g2 z hz.1 hz.2, fun z hz => ?_⟩
  rcases lt_or_ge z.im 0 with hi | hi
  · rw [g3 z hz hi]
    intro e
    refine h.ne (conj z) ⟨by rw [mem_ball_zero_iff, norm_conj]; exact mem_ball_zero_iff.1 hz, ?_⟩ ((map_eq_zero _).1 e)
    show 0 ≤ (conj z).im
    rw [conj_im]; linarith
  · rw [g2 z hz hi]; exact h.ne z ⟨hz, hi⟩

/-- A function with a bounded derivative moves little. -/
theorem move_le {L : ℂ → ℂ} (hL : DifferentiableOn ℂ L (ball 0 ρ)) {B : ℝ} (hB : ∀ y r, 0 < r → ball y r ⊆ ball (0:ℂ) ρ → ‖deriv L y‖ ≤ B / r) {p : ℂ} (hp : ‖p‖ < ρ / 2) : ‖L p - L 0‖ ≤ 2 * B * ‖p‖ / ρ := by
  have hρ : 0 < ρ := by linarith [norm_nonneg p]
  have h1 : ∀ y ∈ ball (0:ℂ) (ρ/2), ‖deriv L y‖ ≤ B / (ρ/2) := fun y hy => hB y (ρ/2) (by linarith) fun w hw => by
    rw [mem_ball_zero_iff] at hy ⊢
    have : ‖w - y‖ < ρ/2 := mem_ball_iff_norm.1 hw
    calc ‖w‖ = ‖(w - y) + y‖ := by rw [sub_add_cancel]
      _ ≤ ‖w - y‖ + ‖y‖ := norm_add_le _ _
      _ < ρ := by linarith
  have h2 := (convex_ball (0:ℂ) (ρ/2)).norm_image_sub_le_of_norm_deriv_le (f := L) (C := B / (ρ/2)) (fun y hy =>
    hL.differentiableAt (isOpen_ball.mem_nhds (ball_subset_ball (by linarith) hy))) h1 (mem_ball_self (by linarith)) (mem_ball_zero_iff.2 hp)
  rw [sub_zero] at h2
  refine h2.trans (le_of_eq ?_)
  field_simp

/-- The derivative of the logarithm of a univalent map without zeros. -/
theorem log_deriv {g m : ℂ → ℂ} {O : Set ℂ} (hm : DifferentiableOn ℂ m O) (he : ∀ z ∈ O, exp (m z) = g z) (hi : InjOn g O) {y : ℂ} {r : ℝ} (hr : 0 < r)
    (hs : ball y r ⊆ O) : ‖deriv m y‖ ≤ (π / koebeCovConst) / r := by
  have hmi : InjOn m (ball y r) := fun a ha b hb e => hi (hs ha) (hs hb) (by rw [← he a (hs ha), ← he b (hs hb), e])
  have h1 := koebeCovConst_mul_le_infDist hr (hm.mono hs) hmi
  have h2 : infDist (m y) (m '' ball y r)ᶜ ≤ π := by
    by_contra hc
    push Not at hc
    have h3 : ∀ q, dist (m y) q ≤ π → q ∈ m '' ball y r := fun q hq => by
      by_contra hn
      exact absurd ((infDist_le_dist_of_mem hn).trans hq) (not_le.2 hc)
    have h4 : ‖(π:ℂ) * I‖ = π := by rw [norm_mul, norm_I, mul_one, norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos]
    obtain ⟨a, ha, ha'⟩ := h3 (m y + π * I) (by rw [dist_eq_norm, sub_add_cancel_left, norm_neg, h4])
    obtain ⟨b, hb, hb'⟩ := h3 (m y - π * I) (by rw [dist_eq_norm, sub_sub_cancel, h4])
    have h5 : g a = g b := by
      rw [← he a (hs ha), ← he b (hs hb), ha', hb', exp_add, exp_sub, exp_pi_mul_I]; ring
    have h6 := hi (hs ha) (hs hb) h5
    rw [h6, hb'] at ha'
    have h7 := congrArg im ha'
    simp at h7
    linarith [Real.pi_pos]
  have hk := koebeCovConst_pos
  rw [div_div, le_div_iff₀ (by positivity)]
  calc ‖deriv m y‖ * (koebeCovConst * r) = koebeCovConst * r * ‖deriv m y‖ := by ring
    _ ≤ π := h1.trans h2

theorem mem_half {z : ℂ} (h : z ∈ halfDisk ρ) : z ∈ hd0 ρ := ⟨h.2, (show 0 < z.im from h.1).le⟩

theorem hd0_conv : Convex ℝ (hd0 ρ) := (convex_ball _ _).inter (convex_halfSpace_im_ge 0)

theorem halfDisk_conv : Convex ℝ (halfDisk ρ) := (convex_halfSpace_im_gt 0).inter (convex_ball _ _)

/-- A continuous function on a connected set with values in the multiples of `c` is constant. -/
theorem const_of {A : Set ℂ} (hA : IsPreconnected A) {f : ℂ → ℝ} (hf : ContinuousOn f A) {c : ℝ} (hc : 0 < c) (h : ∀ z ∈ A, ∃ n : ℤ, f z = n * c)
    {x y : ℂ} (hx : x ∈ A) (hy : y ∈ A) : f x = f y := by
  have h1 : ContinuousOn (fun z => f z / c) A := hf.div_const c
  have h2 : MapsTo (fun z => f z / c) A (range ((↑) : ℤ → ℝ)) := fun z hz => by
    obtain ⟨n, hn⟩ := h z hz
    exact ⟨n, by show _ = f z / c; rw [hn, mul_div_cancel_right₀ _ hc.ne']⟩
  have h4 : IsDiscrete (range ((↑) : ℤ → ℝ)) := ⟨(Int.isClosedEmbedding_coe_real.isEmbedding.toHomeomorph).symm.isEmbedding.discreteTopology⟩
  have h3 := hA.constant_of_mapsTo h4 h1 h2 hx hy
  simpa [div_left_inj' hc.ne'] using h3

theorem im_real_of_exp {w : ℂ} (h : (exp w).im = 0) : ∃ n : ℤ, w.im = n * π := by
  rw [exp_im] at h
  have : Real.sin w.im = 0 := (mul_eq_zero.1 h).resolve_left (Real.exp_pos _).ne'
  obtain ⟨n, hn⟩ := Real.sin_eq_zero_iff.1 this
  exact ⟨n, hn.symm⟩

theorem zero_mem (hρ : 0 < ρ) : (0:ℂ) ∈ hd0 ρ := ⟨mem_ball_self hρ, le_refl (0:ℝ)⟩

theorem base_conv : Convex ℝ (hd0 ρ ∩ {z | z.im = 0}) := hd0_conv.inter (convex_hyperplane ⟨add_im, fun c a => by simp⟩ 0)

/-- **A logarithm of the reflected map or of its derivative** which is real modulo `iπ` on the diameter: its imaginary part is constant there. -/
theorem base_im {L : ℂ → ℂ} (hL : DifferentiableOn ℂ L (ball 0 ρ)) (h : ∀ z ∈ hd0 ρ, z.im = 0 → (exp (L z)).im = 0) (hρ : 0 < ρ)
    {x : ℂ} (hx : x ∈ hd0 ρ) (h0 : x.im = 0) : (L x).im = (L 0).im ∧ ∃ n : ℤ, (L 0).im = n * π :=
  ⟨const_of base_conv.isPreconnected (f := fun z => (L z).im) (c := π)
    (continuous_im.comp_continuousOn (hL.continuousOn.mono fun _ hz => hz.1.1)) Real.pi_pos
    (fun z hz => im_real_of_exp (h z hz.1 hz.2)) ⟨hx, h0⟩ ⟨zero_mem hρ, rfl⟩, im_real_of_exp (h 0 (zero_mem hρ) rfl)⟩

theorem argOf_im {x : ℝ} {w l : ℂ} (h : ArgOf x w) (he : exp l = w) : ∃ n : ℤ, x - l.im = n * (2 * π) := by
  have h1 := h.2
  have h2 : cis x = cis l.im := by
    have h3 : w = (‖w‖:ℂ) * cis l.im := by
      rw [← he, norm_exp]
      conv_lhs => rw [← re_add_im l, exp_add]
      rw [ofReal_exp]; rfl
    exact mul_left_cancel₀ (ofReal_ne_zero.2 (norm_ne_zero_iff.2 h.1)) (h1.symm.trans h3)
  unfold cis at h2
  obtain ⟨n, hn⟩ := exp_eq_exp_iff_exists_int.1 h2
  refine ⟨n, ?_⟩
  have h4 : ((x:ℂ) - l.im) * I = (n * (2 * π)) * I := by linear_combination hn
  have h5 := mul_right_cancel₀ I_ne_zero h4
  exact_mod_cast h5

/-- The derivative of the reflected map at the diameter is real and not negative. -/
theorem Rf.deriv_base {g : ℂ → ℂ} (hg : Rf G g ρ) (h : Hch G ρ) {x : ℂ} (hx : x ∈ hd0 ρ) (h0 : x.im = 0) :
    (deriv g x).im = 0 ∧ 0 ≤ (deriv g x).re := by
  have hd := (hg.hol.differentiableAt (isOpen_ball.mem_nhds hx.1)).hasDerivAt
  have hgx : (g x).im = 0 := by rw [hg.eq x hx]; exact h.re x hx h0
  have hs : ∀ w : ℂ, w ≠ 0 → Tendsto (fun t : ℝ => ((t:ℂ) * w)⁻¹ * (g (x + t * w) - g x)) (𝓝[>] 0) (𝓝 (deriv g x)) := fun w hw => by
    have h1 := hasDerivAt_iff_tendsto_slope_zero.1 hd
    have h2 : Tendsto (fun t : ℝ => (t:ℂ) * w) (𝓝[>] 0) (𝓝[≠] 0) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, eventually_mem_nhdsWithin.mono fun t ht => mul_ne_zero (ofReal_ne_zero.2 (ne_of_gt ht)) hw⟩
      have : Tendsto (fun t : ℝ => (t:ℂ) * w) (𝓝 0) (𝓝 (((0:ℝ):ℂ) * w)) := (continuous_ofReal.mul continuous_const).tendsto 0
      rw [ofReal_zero, zero_mul] at this
      exact this.mono_left nhdsWithin_le_nhds
    exact h1.comp h2
  have hball : ∀ w : ℂ, ∀ᶠ t : ℝ in 𝓝[>] 0, x + t * w ∈ ball (0:ℂ) ρ := fun w => by
    have : Tendsto (fun t : ℝ => x + (t:ℂ) * w) (𝓝 0) (𝓝 (x + ((0:ℝ):ℂ) * w)) := (continuous_const.add (continuous_ofReal.mul continuous_const)).tendsto 0
    rw [ofReal_zero, zero_mul, add_zero] at this
    exact (this.eventually (isOpen_ball.mem_nhds hx.1)).filter_mono nhdsWithin_le_nhds
  constructor
  · have h1 := (continuous_im.tendsto _).comp (hs 1 one_ne_zero)
    refine tendsto_nhds_unique h1 (tendsto_const_nhds.congr' ?_)
    filter_upwards [hball 1] with t ht
    have h2 : (x + t * 1).im = 0 := by simp [h0]
    have h3 : (g (x + t * 1)).im = 0 := by rw [hg.eq _ ⟨ht, h2.ge⟩]; exact h.re _ ⟨ht, h2.ge⟩ h2
    show 0 = _
    have h4 : ((t:ℂ) * 1)⁻¹ = ((t⁻¹ : ℝ) : ℂ) := by push_cast; rw [mul_one]
    simp only [Function.comp, h4, im_ofReal_mul, sub_im, h3, hgx, sub_zero, mul_zero]
  · have h1 := (continuous_re.tendsto _).comp (hs I I_ne_zero)
    refine ge_of_tendsto h1 ?_
    filter_upwards [hball I, eventually_mem_nhdsWithin] with t ht ht0
    have ht0 : 0 < t := ht0
    have h2 : (x + t * I).im = t := by simp [h0]
    have h3 : 0 < (g (x + t * I)).im := by rw [hg.eq _ ⟨ht, by show 0 ≤ (_:ℂ).im; rw [h2]; exact ht0.le⟩]; exact h.up ⟨by show 0 < (_:ℂ).im; rw [h2]; exact ht0, ht⟩
    have h4 : ((t:ℂ) * I)⁻¹ = -(((t⁻¹ : ℝ) : ℂ) * I) := by push_cast; rw [mul_inv, inv_I]; ring
    have h5 : (((t:ℂ) * I)⁻¹ * (g (x + t * I) - g x)).re = t⁻¹ * (g (x + t * I)).im := by
      rw [h4]; simp [hgx]
    show 0 ≤ (((t:ℂ) * I)⁻¹ * (g (x + t * I) - g x)).re
    rw [h5]; positivity

/-- **The angle of the derivative vanishes at the diameter.** -/
theorem Hch.arg_base (h : Hch G ρ) {α : ℂ → ℝ} (hα : Lift (halfDisk ρ) G α) {p : ℂ} (hp : p ∈ halfDisk ρ) (hr : Kd * ‖p‖ < ρ) (hr' : ‖p‖ < ρ / 2)
    (h0 : |α p| < 1) {x : ℂ} (hx : x ∈ hd0 ρ) (hx0 : x.im = 0) : Tendsto α (𝓝[halfDisk ρ] x) (𝓝 0) := by
  obtain ⟨g, hg⟩ := h.refl
  have hpi := Real.pi_gt_three
  have hdg := hg.hol.deriv isOpen_ball
  have hne : ∀ z ∈ ball (0:ℂ) ρ, deriv g z ≠ 0 := fun z hz => QuantumZipper.CA.deriv_ne_zero_of_injOn isOpen_ball hg.hol hg.inj hz
  obtain ⟨L, hL, hLe⟩ := exists_log_of_ne_zero_ball hdg hne
  have hz := zero_mem h.pos
  obtain ⟨hb, -⟩ := base_im hL (fun z hz h0 => by rw [hLe z hz.1]; exact (hg.deriv_base h hz h0).1) h.pos hx hx0
  obtain ⟨n, hn⟩ : ∃ n : ℤ, (L 0).im = n * (2 * π) := by
    obtain ⟨h1, h2⟩ := hg.deriv_base h hz rfl
    have h3 : 0 < (deriv g 0).re := h2.lt_of_ne fun e => hne 0 hz.1 (Complex.ext e.symm h1)
    have h4 : ArgOf 0 (deriv g 0) := ⟨hne 0 hz.1, by
      have e : deriv g 0 = ((deriv g 0).re : ℂ) := Complex.ext rfl (by simp [h1])
      have h5 : cis 0 = 1 := by unfold cis; simp
      rw [h5, mul_one, e, norm_real, Real.norm_of_nonneg h3.le]⟩
    obtain ⟨n, hn⟩ := argOf_im h4 (hLe 0 hz.1)
    exact ⟨-n, by push_cast; linarith⟩
  have hda : ∀ z ∈ halfDisk ρ, deriv g z = deriv G z := fun z hz => by
    refine Filter.EventuallyEq.deriv_eq ?_
    filter_upwards [((isOpen_lt continuous_const continuous_im).inter isOpen_ball).mem_nhds hz] with w hw using hg.eq w (mem_half hw)
  have hc : ∀ z ∈ halfDisk ρ, α z - (L z).im = α p - (L p).im := fun z hz =>
    const_of halfDisk_conv.isPreconnected (f := fun z => α z - (L z).im) (c := 2 * π)
      (hα.1.sub (continuous_im.comp_continuousOn (hL.continuousOn.mono fun z hz => hz.2))) (by positivity)
      (fun z hz => argOf_im (hα.2 z hz) (by rw [hLe z hz.2, hda z hz])) hz hp
  obtain ⟨m, hm⟩ := argOf_im (hα.2 p hp) (by rw [hLe p hp.2, hda p hp])
  have hk := koebeDistExp_pos
  have hc0 := koebeCovConst_pos
  have h1 : ‖L p - L 0‖ < 1 := by
    refine (move_le hL (fun y r hr hs => N27_6Fin.klog_deriv isOpen_ball hg.hol hg.inj hL.continuousOn hLe hr hs) hr').trans_lt ?_
    rw [div_lt_one h.pos]
    refine lt_of_le_of_lt (mul_le_mul_of_nonneg_right ?_ (norm_nonneg p)) hr
    unfold Kd
    have : 0 < 2 * π / koebeCovConst := by positivity
    linarith
  have h2 : |(L p).im - (L 0).im| < 1 := by
    rw [← sub_im]; exact (abs_im_le_norm _).trans_lt h1
  have h3 : m + n = 0 := by
    have h4 : |((m + n : ℤ) : ℝ) * (2 * π)| < 2 := by
      have e : ((m + n : ℤ) : ℝ) * (2 * π) = α p - ((L p).im - (L 0).im) := by push_cast; linarith
      rw [e]
      exact (abs_sub _ _).trans_lt (by linarith)
    by_contra hne
    have h5 : (1:ℝ) ≤ |((m + n : ℤ) : ℝ)| := by exact_mod_cast Int.one_le_abs hne
    rw [abs_mul, abs_of_pos (by positivity : 0 < 2 * π)] at h4
    nlinarith
  have h3' : (m:ℝ) + n = 0 := by exact_mod_cast h3
  have he : ∀ z ∈ halfDisk ρ, (L z).im - (L x).im = α z := fun z hz => by
    have h4 := hc z hz
    rw [hm] at h4
    rw [hb, hn]
    linear_combination -h4 - (2 * π) * h3'
  have h5 : Tendsto (fun z => (L z).im - (L x).im) (𝓝[halfDisk ρ] x) (𝓝 0) := by
    have h6 : Tendsto (fun z => (L z).im - (L x).im) (𝓝 x) (𝓝 ((L x).im - (L x).im)) :=
      ((continuous_im.tendsto _).comp (hL.continuousOn.continuousAt (isOpen_ball.mem_nhds hx.1))).sub_const _
    rw [sub_self] at h6
    exact h6.mono_left nhdsWithin_le_nhds
  exact h5.congr' (eventually_mem_nhdsWithin.mono he)

/-- **The side of the diameter.** -/
theorem Hch.sign_base (h : Hch G ρ) {p : ℂ} (hp : p ∈ halfDisk ρ) (hr : Kd * ‖p‖ < ρ) (hr' : ‖p‖ < ρ / 2) {x : ℂ} (hx : x ∈ hd0 ρ) (hx0 : x.im = 0) :
    ((G p).arg < 1 → 0 < (G x).re) ∧ (π - 1 < (G p).arg → (G x).re < 0) := by
  obtain ⟨g, hg⟩ := h.refl
  have hpi := Real.pi_gt_three
  obtain ⟨L, hL, hLe⟩ := exists_log_of_ne_zero_ball hg.hol hg.ne
  have hz := zero_mem h.pos
  obtain ⟨hb, -⟩ := base_im hL (fun z hz h0 => by rw [hLe z hz.1, hg.eq z hz]; exact h.re z hz h0) h.pos hx hx0
  have him : ∀ z ∈ hd0 ρ, 0 ≤ (G z).im := fun z hz => by
    rcases (show 0 ≤ z.im from hz.2).eq_or_lt with h1 | h1
    · exact (h.re z hz h1.symm).ge
    · exact (show 0 < (G z).im from h.up ⟨h1, hz.1⟩).le
  have hac : ContinuousOn (fun z => (G z).arg) (hd0 ρ) := fun z hz =>
    ContinuousWithinAt.comp (N57_2Fin.arg_cl (him z hz) (h.ne z hz)) (h.cont z hz) him
  have hc := const_of hd0_conv.isPreconnected (f := fun z => (G z).arg - (L z).im) (c := 2 * π)
    (hac.sub (continuous_im.comp_continuousOn (hL.continuousOn.mono fun _ hz => hz.1))) (by positivity)
    (fun z hz => argOf_im (l := L z) (w := G z) ⟨h.ne z hz, by
      have h1 := Complex.norm_mul_exp_arg_mul_I (G z)
      exact h1.symm⟩ (by rw [hLe z hz.1, hg.eq z hz])) hx (mem_half hp)
  have hk := koebeDistExp_pos
  have hc0 := koebeCovConst_pos
  have h1 : ‖L p - L 0‖ < 1 := by
    refine (move_le hL (fun y r hr hs => log_deriv hL hLe hg.inj hr hs) hr').trans_lt ?_
    rw [div_lt_one h.pos]
    refine lt_of_le_of_lt (mul_le_mul_of_nonneg_right ?_ (norm_nonneg p)) hr
    unfold Kd
    have : 2 * (π / koebeCovConst) = 2 * π / koebeCovConst := by ring
    linarith
  have h2 : |(L p).im - (L 0).im| < 1 := by
    rw [← sub_im]; exact (abs_im_le_norm _).trans_lt h1
  have h3 := abs_lt.1 h2
  have h4 : (G x).im = 0 := h.re x hx hx0
  have h6 : (G x).re ≠ 0 := fun e => h.ne x hx (Complex.ext e h4)
  constructor
  · intro h5
    by_contra hn
    have h7 : (G x).arg = π := arg_eq_pi_iff.2 ⟨(not_lt.1 hn).lt_of_ne h6, h4⟩
    linarith [h3.1, h3.2]
  · intro h5
    by_contra hn
    have h7 : (G x).arg = 0 := arg_eq_zero_iff.2 ⟨not_lt.1 hn, h4⟩
    linarith [h3.1, h3.2]

end IGBlueprint.Lib.N63_7Fin
