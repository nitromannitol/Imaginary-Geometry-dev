import IGBlueprint.Lib.N29_3E
import InteractingSLE.Foundations.Loewner.ConformalImageFullRate
import InteractingSLE.Spec.Sec7.R5LiftOrder

/-!
# Node 29.3: boundary values of a mapping-out function on the outer rays

(IG.tex, Lemma "Real marks on a growing hull", lines 12239-12246: "Its outer rays correspond
exactly to the two untouched real rays by reflection in both directions. Indeed `f_t` has positive
real derivative there".)

For a hull `E` with mapping-out function `g` and the boundary value `bv g x = lim_{z → x, z ∈ ℍ} g z`:

* `tendsto_bv`, `im_bv`, `hasDerivAt_bv`: at a real point with a disc missing `E`, `g` has a real
  boundary value, and `x ↦ Re (bv g x)` has a positive derivative there (Schwarz reflection and the
  positive reflected derivative of Leo's library);
* `strictMonoOn_bv`: hence it is strictly increasing on every interval of such points;
* `abs_bv_sub_le`: bounded displacement;
* `disjoint_ball_fillH`: beyond the outermost real point of a compact track there are discs of a
  common radius missing the filling;
* `tendsto_bv_Ioi`, `tendsto_bv_Iio`: the one-sided limits at the support ends exist.
-/

noncomputable section

open Set Filter Topology Metric
open scoped NNReal

namespace IGBlueprint.Lib.N29_3R

open IGBlueprint InteractingSLE

local notation "QH" => QuantumZipper.H

/-- The boundary value from `ℍ` at a real point. -/
def bv (g : ℂ → ℂ) (x : ℝ) : ℂ := limUnder (𝓝[QH] (x : ℂ)) g

theorem neBot (x : ℝ) : (𝓝[QH] (x : ℂ)).NeBot :=
  mem_closure_iff_nhdsWithin_neBot.1 (N29_3E.real_mem_closure_H x)

section Local

variable {E : Set ℂ} {g : ℂ → ℂ} (hE : IsHPHull E) (hg : IsMapOut E g) {x ρ : ℝ} (hρ : 0 < ρ)
  (hd : Disjoint (ball (x : ℂ) ρ) E)

include hE hg hρ hd

/-- The reflected extension at a real point off the hull. -/
theorem local_ext : ∃ G : ℂ → ℂ, DifferentiableOn ℂ G (ball (x : ℂ) (ρ / 2)) ∧
    (∀ y : ℝ, (y : ℂ) ∈ ball (x : ℂ) (ρ / 2) → Tendsto g (𝓝[QH] (y : ℂ)) (𝓝 (G y))) ∧
    (∀ y : ℝ, (y : ℂ) ∈ ball (x : ℂ) (ρ / 2) → (G y).im = 0) ∧
    (deriv G x).im = 0 ∧ 0 < (deriv G x).re ∧ (deriv G x).re ≤ 1 := by
  obtain ⟨G, hGd, hGg, -, -, -, hinj, hup, -, hreal⟩ := ConformalImageFull.IsMapOut.exists_reflection_full hE hg hρ hd
  set B := ball (x : ℂ) (ρ / 2) with hB
  have hxB : (x : ℂ) ∈ B := mem_ball_self (by positivity)
  have htend : ∀ y : ℝ, (y : ℂ) ∈ B → Tendsto g (𝓝[QH] (y : ℂ)) (𝓝 (G y)) := by
    intro y hy
    have hc : Tendsto G (𝓝[QH] (y : ℂ)) (𝓝 (G y)) :=
      ((hGd.continuousOn.continuousAt (isOpen_ball.mem_nhds hy)).tendsto).mono_left
        nhdsWithin_le_nhds
    refine hc.congr' ?_
    have h1 : B ∩ QH ∈ 𝓝[QH] (y : ℂ) :=
      Filter.inter_mem (mem_nhdsWithin_of_mem_nhds (isOpen_ball.mem_nhds hy)) self_mem_nhdsWithin
    exact Filter.mem_of_superset h1 fun z hz => hGg hz
  refine ⟨G, hGd, htend, fun y hy => hreal _ hy (by simp), ?_⟩
  obtain ⟨b, hb, hlim⟩ := Sec7.R5Lift.exists_pos_tendsto_deriv_of_reflect' (x := x) (r := ρ / 2)
    (by positivity) (hGd.mono inter_subset_right) (hGd.continuousOn.mono inter_subset_right)
    hreal (fun z hz => hup z hz.2 hz.1) (hinj.mono inter_subset_right)
  have hcd : ContinuousAt (deriv G) (x : ℂ) :=
    (hGd.analyticAt (isOpen_ball.mem_nhds hxB)).deriv.continuousAt
  have := neBot x
  have heq : deriv G x = (b : ℂ) :=
    tendsto_nhds_unique (hcd.tendsto.mono_left nhdsWithin_le_nhds) hlim
  have hG' : HasDerivAt G (deriv G x) ((x : ℂ) + ((0 : ℝ) : ℂ) * Complex.I) := by
    rw [Complex.ofReal_zero, zero_mul, add_zero]
    exact (hGd.differentiableAt (isOpen_ball.mem_nhds hxB)).hasDerivAt
  have hline : HasDerivAt (fun w : ℂ => (x : ℂ) + w * Complex.I) Complex.I ((0 : ℝ) : ℂ) := by
    simpa using ((hasDerivAt_id ((0 : ℝ) : ℂ)).mul_const Complex.I).const_add (x : ℂ)
  have hcomp := ((HasDerivAt.comp (h := fun w : ℂ => (x : ℂ) + w * Complex.I) ((0 : ℝ) : ℂ)
    hG' hline).const_mul (-Complex.I)).real_of_complex
  have hslope := hcomp.tendsto_slope_zero_right
  have hle : (deriv G x).re ≤ 1 := by
    have hval : (-Complex.I * (deriv G x * Complex.I)).re = (deriv G x).re := by
      simp [Complex.mul_re, Complex.mul_im]
    rw [← hval]
    refine le_of_tendsto hslope ?_
    have hmem : Ioo (0 : ℝ) (ρ / 2) ∈ 𝓝[>] (0 : ℝ) := Ioo_mem_nhdsGT (by positivity)
    filter_upwards [hmem] with ε hε
    have hzB : (x : ℂ) + (ε : ℂ) * Complex.I ∈ B := by
      rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_I, mul_one,
        Complex.norm_real, Real.norm_eq_abs, abs_of_pos hε.1]
      exact hε.2
    have hzH : (x : ℂ) + (ε : ℂ) * Complex.I ∈ QH := by
      show 0 < ((x : ℂ) + (ε : ℂ) * Complex.I).im
      simpa using hε.1
    have hzE : (x : ℂ) + (ε : ℂ) * Complex.I ∉ E := fun h =>
      Set.disjoint_left.1 hd (ball_subset_ball (by linarith) hzB) h
    have him := hg.im_le hE ⟨hzH, hzE⟩
    rw [← hGg ⟨hzB, hzH⟩] at him
    have h0 : (G x).im = 0 := hreal _ hxB (by simp)
    simp only [Function.comp_apply, Complex.ofReal_zero, zero_add, zero_mul, add_zero,
      smul_eq_mul, Complex.mul_re, Complex.neg_re, Complex.I_re, Complex.I_im,
      zero_mul, neg_zero, zero_sub, neg_mul, one_mul, neg_neg, h0, sub_zero]
    have hzim : ((x : ℂ) + (ε : ℂ) * Complex.I).im = ε := by simp
    rw [hzim] at him
    rw [inv_mul_le_iff₀ hε.1, mul_one]
    exact him
  rw [heq] at hle ⊢
  exact ⟨Complex.ofReal_im b, by rw [Complex.ofReal_re]; exact hb, hle⟩

theorem tendsto_bv : Tendsto g (𝓝[QH] (x : ℂ)) (𝓝 (bv g x)) := by
  obtain ⟨G, -, htend, -⟩ := local_ext hE hg hρ hd
  have h := htend x (mem_ball_self (by positivity))
  have := neBot x
  rw [bv, h.limUnder_eq]
  exact h

theorem im_bv : (bv g x).im = 0 := by
  obtain ⟨G, -, htend, hreal, -⟩ := local_ext hE hg hρ hd
  have h := htend x (mem_ball_self (by positivity))
  have := neBot x
  rw [bv, h.limUnder_eq]
  exact hreal x (mem_ball_self (by positivity))

/-- The real boundary values have a derivative in `(0, 1]`. -/
theorem hasDerivAt_bv : ∃ b > 0, b ≤ 1 ∧ HasDerivAt (fun y : ℝ => (bv g y).re) b x := by
  obtain ⟨G, hGd, htend, -, -, hpos, hle⟩ := local_ext hE hg hρ hd
  have hxB : (x : ℂ) ∈ ball (x : ℂ) (ρ / 2) := mem_ball_self (by positivity)
  have hG : HasDerivAt G (deriv G x) (x : ℂ) :=
    (hGd.differentiableAt (isOpen_ball.mem_nhds hxB)).hasDerivAt
  refine ⟨_, hpos, hle, hG.real_of_complex.congr_of_eventuallyEq ?_⟩
  have hev : ∀ᶠ y : ℝ in 𝓝 x, (y : ℂ) ∈ ball (x : ℂ) (ρ / 2) := by
    have : ball x (ρ / 2) ∈ 𝓝 x := ball_mem_nhds x (by positivity)
    refine Filter.mem_of_superset this fun y hy => ?_
    show (y : ℂ) ∈ ball (x : ℂ) (ρ / 2)
    rw [mem_ball, Complex.dist_eq, ← Complex.ofReal_sub, Complex.norm_real]
    exact hy
  refine hev.mono fun y hy => ?_
  have := neBot y
  show (bv g y).re = (G y).re
  rw [bv, (htend y hy).limUnder_eq]

end Local

variable {E : Set ℂ} {g : ℂ → ℂ}

/-- **Strictly increasing boundary values** on an interval of points off the hull. -/
theorem strictMonoOn_bv (hE : IsHPHull E) (hg : IsMapOut E g) {D : Set ℝ} (hD : Convex ℝ D)
    (hdisj : ∀ x ∈ D, ∃ ρ > 0, Disjoint (ball (x : ℂ) ρ) E) :
    StrictMonoOn (fun y => (bv g y).re) D := by
  refine strictMonoOn_of_deriv_pos hD (fun x hx => ?_) (fun x hx => ?_)
  · obtain ⟨ρ, hρ, hd⟩ := hdisj x hx
    obtain ⟨b, -, -, h⟩ := hasDerivAt_bv hE hg hρ hd
    exact h.continuousAt.continuousWithinAt
  · obtain ⟨ρ, hρ, hd⟩ := hdisj x (interior_subset hx)
    obtain ⟨b, hb, -, h⟩ := hasDerivAt_bv hE hg hρ hd
    rw [h.deriv]
    exact hb

/-- **Bounded displacement** of the boundary values. -/
theorem abs_bv_sub_le (hE : IsHPHull E) (hg : IsMapOut E g) :
    ∃ M, ∀ x : ℝ, (∃ ρ > 0, Disjoint (ball (x : ℂ) ρ) E) → |(bv g x).re - x| ≤ M := by
  obtain ⟨M, hM⟩ := hg.exists_norm_sub_le hE
  refine ⟨M, fun x ⟨ρ, hρ, hd⟩ => ?_⟩
  have := neBot x
  have h1 : Tendsto (fun z => g z - z) (𝓝[QH] (x : ℂ)) (𝓝 (bv g x - x)) :=
    (tendsto_bv hE hg hρ hd).sub (tendsto_id.mono_left nhdsWithin_le_nhds)
  have h2 : ‖bv g x - x‖ ≤ M := by
    refine le_of_tendsto h1.norm ?_
    have h3 : ball (x : ℂ) ρ ∩ QH ∈ 𝓝[QH] (x : ℂ) :=
      Filter.inter_mem (mem_nhdsWithin_of_mem_nhds (ball_mem_nhds _ hρ)) self_mem_nhdsWithin
    refine Filter.mem_of_superset h3 fun z hz => hM z ⟨hz.2, fun hzE => ?_⟩
    exact Set.disjoint_left.1 hd hz.1 hzE
  calc |(bv g x).re - x| = |(bv g x - x).re| := by simp
    _ ≤ ‖bv g x - x‖ := Complex.abs_re_le_norm _
    _ ≤ M := h2

/-- **Discs of a common radius beyond the outermost real point** of a compact set miss its
filling. -/
theorem disjoint_ball_fillH {A : Set ℂ} (hA : IsCompact A) {σ r : ℝ} (hσ : σ = 1 ∨ σ = -1)
    (hr : ∀ y : ℝ, r ≤ σ * y → (y : ℂ) ∉ A) :
    ∃ δ > 0, ∀ x : ℝ, r ≤ σ * x → Disjoint (ball (x : ℂ) δ) (fillH A) := by
  have hσσ := N29_3E.sq_sign hσ
  have hσa := N29_3E.abs_sign hσ
  set F := {z : ℂ | z.im = 0 ∧ r ≤ σ * z.re}
  have hF : IsClosed F :=
    (isClosed_eq Complex.continuous_im continuous_const).inter
      (isClosed_le continuous_const (continuous_const.mul Complex.continuous_re))
  have hAF : Disjoint A F := by
    rw [Set.disjoint_left]
    intro z hzA hzF
    have hz : z = ((z.re : ℝ) : ℂ) := Complex.ext (by simp) (by simp [hzF.1])
    exact hr z.re hzF.2 (hz ▸ hzA)
  obtain ⟨δ, hδ, hdis⟩ := hAF.exists_thickenings hA hF
  refine ⟨δ / 2, by positivity, fun x hx => Set.disjoint_left.2 fun z hz hzK => ?_⟩
  have hzH : 0 < z.im := hzK.1
  rw [mem_ball, Complex.dist_eq] at hz
  have him : z.im < δ / 2 := by
    have := Complex.abs_im_le_norm (z - x)
    simp only [Complex.sub_im, Complex.ofReal_im, sub_zero] at this
    linarith [le_abs_self z.im]
  have hre : |z.re - x| < δ / 2 := by
    have := Complex.abs_re_le_norm (z - x)
    simp only [Complex.sub_re, Complex.ofReal_re] at this
    linarith
  have h3 : σ * z.re - σ * x = σ * (z.re - x) := by ring
  have h4 : |σ * (z.re - x)| < δ / 2 := by rw [abs_mul, hσa, one_mul]; exact hre
  refine N29_3E.collar_notMem_fillH hA hσ hδ hdis ⟨hzH, him, ?_⟩ hzK
  linarith [(abs_lt.1 h4).1]

/-- **The right support end exists** as a monotone limit. -/
theorem tendsto_bv_Ioi (hE : IsHPHull E) (hg : IsMapOut E g) {B : ℝ}
    (hdisj : ∀ x ∈ Ioi B, ∃ ρ > 0, Disjoint (ball (x : ℂ) ρ) E) :
    Tendsto (fun y => (bv g y).re) (𝓝[>] B)
      (𝓝 (sInf ((fun y => (bv g y).re) '' Ioi B))) := by
  refine (strictMonoOn_bv hE hg (convex_Ioi B) hdisj).monotoneOn.tendsto_nhdsGT ?_
  obtain ⟨M, hM⟩ := abs_bv_sub_le hE hg
  refine ⟨B - M, ?_⟩
  rintro _ ⟨y, hy, rfl⟩
  have := hM y (hdisj y hy)
  have hy' : B < y := hy
  linarith [(abs_le.1 this).1]

/-- **The left support end exists** as a monotone limit. -/
theorem tendsto_bv_Iio (hE : IsHPHull E) (hg : IsMapOut E g) {B : ℝ}
    (hdisj : ∀ x ∈ Iio B, ∃ ρ > 0, Disjoint (ball (x : ℂ) ρ) E) :
    Tendsto (fun y => (bv g y).re) (𝓝[<] B)
      (𝓝 (sSup ((fun y => (bv g y).re) '' Iio B))) := by
  refine (strictMonoOn_bv hE hg (convex_Iio B) hdisj).monotoneOn.tendsto_nhdsLT ?_
  obtain ⟨M, hM⟩ := abs_bv_sub_le hE hg
  refine ⟨B + M, ?_⟩
  rintro _ ⟨y, hy, rfl⟩
  have := hM y (hdisj y hy)
  have hy' : y < B := hy
  linarith [(abs_le.1 this).2]

/-- Boundary values approach the identity far out. -/
theorem exists_abs_bv_sub_le (hE : IsHPHull E) (hg : IsMapOut E g) {ε : ℝ} (hε : 0 < ε) :
    ∃ R, ∀ x : ℝ, (∃ ρ > 0, Disjoint (ball (x : ℂ) ρ) E) → R ≤ |x| →
      |(bv g x).re - x| ≤ ε := by
  obtain ⟨R, hR⟩ := eventually_cobounded_inf_principal_iff.1
    (hg.2.eventually (Metric.ball_mem_nhds (0 : ℂ) hε))
  refine ⟨R + 1, fun x ⟨ρ, hρ, hd⟩ hx => ?_⟩
  have := neBot x
  have h1 : Tendsto (fun z => g z - z) (𝓝[QH] (x : ℂ)) (𝓝 (bv g x - x)) :=
    (tendsto_bv hE hg hρ hd).sub (tendsto_id.mono_left nhdsWithin_le_nhds)
  have h2 : ‖bv g x - x‖ ≤ ε := by
    refine le_of_tendsto h1.norm ?_
    have h3 : ball (x : ℂ) (min ρ 1) ∩ QH ∈ 𝓝[QH] (x : ℂ) :=
      Filter.inter_mem (mem_nhdsWithin_of_mem_nhds (ball_mem_nhds _ (lt_min hρ one_pos)))
        self_mem_nhdsWithin
    refine Filter.mem_of_superset h3 fun z hz => ?_
    have hzE : z ∈ QH \ E := ⟨hz.2, fun hzE =>
      Set.disjoint_left.1 hd (ball_subset_ball (min_le_left _ _) hz.1) hzE⟩
    have hzR : R ≤ ‖z‖ := by
      have h4 : ‖z - x‖ < 1 := by
        have := hz.1; rw [mem_ball, dist_eq_norm] at this; exact this.trans_le (min_le_right _ _)
      have h5 : ‖(x : ℂ)‖ ≤ ‖z‖ + ‖z - x‖ := by
        calc ‖(x : ℂ)‖ = ‖z - (z - x)‖ := by ring_nf
          _ ≤ ‖z‖ + ‖z - x‖ := norm_sub_le _ _
      rw [Complex.norm_real, Real.norm_eq_abs] at h5
      linarith
    have := hR z hzE hzR
    rw [dist_zero_right] at this
    exact this.le
  calc |(bv g x).re - x| = |(bv g x - x).re| := by simp
    _ ≤ ‖bv g x - x‖ := Complex.abs_re_le_norm _
    _ ≤ ε := h2

/-- Freedom is open: a free point has a neighbourhood of free points. -/
theorem eventually_free {x : ℝ} {ρ : ℝ} (hρ : 0 < ρ) (hd : Disjoint (ball (x : ℂ) ρ) E) :
    ∀ᶠ y : ℝ in 𝓝 x, Disjoint (ball (y : ℂ) (ρ / 2)) E := by
  have : ball x (ρ / 2) ∈ 𝓝 x := ball_mem_nhds x (by positivity)
  refine Filter.mem_of_superset this fun y hy => ?_
  refine Set.disjoint_of_subset_left (fun z hz => ?_) hd
  rw [mem_ball] at hz hy ⊢
  have : dist (y : ℂ) (x : ℂ) = dist y x := by
    rw [Complex.dist_eq, ← Complex.ofReal_sub, Complex.norm_real, Real.dist_eq, Real.norm_eq_abs]
  linarith [dist_triangle z (y : ℂ) (x : ℂ)]

section Comp

variable {A B : Set ℂ} {g gB h : ℂ → ℂ} (hA : IsHPHull A) (hB : IsHPHull B) (hAB : A ⊆ B)
  (hg : IsMapOut A g) (hgB : IsMapOut B gB) (hh : IsMapOut (g '' (B \ A)) h)
  {x ρ : ℝ} (hρ : 0 < ρ) (hd : Disjoint (ball (x : ℂ) ρ) B)

include hA hB hAB hg hgB hh hρ hd

/-- **Boundary values compose**: off the larger hull, `g_B = h ∘ g_A` also on the real line, and
the image of a free real point is free for the image hull. -/
theorem bv_comp : (∃ ρ' > 0, Disjoint (ball (((bv g x).re : ℝ) : ℂ) ρ') (g '' (B \ A))) ∧
    bv gB x = bv h (bv g x).re := by
  have hdA : Disjoint (ball (x : ℂ) ρ) A := Set.disjoint_of_subset_right hAB hd
  obtain ⟨G, hGd, hGg, -, hGx, -, hinj, hup, hlow, hreal⟩ :=
    ConformalImageFull.IsMapOut.exists_reflection_full hA hg hρ hdA
  set U := ball (x : ℂ) (ρ / 2) with hU
  have hxU : (x : ℂ) ∈ U := mem_ball_self (by positivity)
  have := neBot x
  have hbv : bv g x = G x := by rw [bv, hGx]
  have hGreal : G x = (((bv g x).re : ℝ) : ℂ) := by
    rw [← hbv]; exact Complex.ext (by simp) (by simp [im_bv hA hg hρ hdA])
  have hopen : IsOpen (G '' U) :=
    QuantumZipper.CA.isOpen_image_of_injOn isOpen_ball hGd hinj isOpen_ball subset_rfl
  obtain ⟨ρ', hρ', hball⟩ := Metric.isOpen_iff.1 hopen (G x) ⟨x, hxU, rfl⟩
  have hfree : Disjoint (ball (((bv g x).re : ℝ) : ℂ) ρ') (g '' (B \ A)) := by
    rw [← hGreal]
    refine Set.disjoint_left.2 fun w hw hwC => ?_
    obtain ⟨z, hzU, rfl⟩ := hball hw
    obtain ⟨z', hz', hzz'⟩ := hwC
    have hz'H : z' ∈ QH := hB.1 hz'.1
    have hGzH : 0 < (G z).im := by rw [← hzz']; exact hg.1.2.mapsTo ⟨hz'H, hz'.2⟩
    have hzH : 0 < z.im := by
      rcases lt_trichotomy z.im 0 with h1 | h1 | h1
      · exact absurd (hlow z hzU h1) (not_lt.2 hGzH.le)
      · exact absurd (hreal z hzU h1) hGzH.ne'
      · exact h1
    have hzB : z ∉ B := fun h => Set.disjoint_left.1 hd (ball_subset_ball (by linarith) hzU) h
    have hzA : z ∉ A := fun h => hzB (hAB h)
    have := hg.1.2.injOn ⟨hz'H, hz'.2⟩ ⟨hzH, hzA⟩ (hzz'.trans (hGg ⟨hzU, hzH⟩))
    exact hzB (this ▸ hz'.1)
  refine ⟨⟨ρ', hρ', hfree⟩, ?_⟩
  have hcomp : IsMapOut B (h ∘ g) := hg.comp hA hB hAB hh
  have hgt : Tendsto g (𝓝[QH] (x : ℂ)) (𝓝[QH] (((bv g x).re : ℝ) : ℂ)) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · rw [← hGreal, ← hbv]; exact tendsto_bv hA hg hρ hdA
    · have h3 : ball (x : ℂ) ρ ∩ QH ∈ 𝓝[QH] (x : ℂ) :=
        Filter.inter_mem (mem_nhdsWithin_of_mem_nhds (ball_mem_nhds _ hρ)) self_mem_nhdsWithin
      refine Filter.mem_of_superset h3 fun z hz => ?_
      exact hg.1.2.mapsTo ⟨hz.2, fun h => Set.disjoint_left.1 hdA hz.1 h⟩
  have hC := hg.isHPHull_image hA hB hAB
  have hlim : Tendsto gB (𝓝[QH] (x : ℂ)) (𝓝 (bv h (bv g x).re)) := by
    refine ((tendsto_bv hC hh hρ' hfree).comp hgt).congr' ?_
    have h3 : ball (x : ℂ) ρ ∩ QH ∈ 𝓝[QH] (x : ℂ) :=
      Filter.inter_mem (mem_nhdsWithin_of_mem_nhds (ball_mem_nhds _ hρ)) self_mem_nhdsWithin
    refine Filter.mem_of_superset h3 fun z hz => ?_
    exact (IsMapOut.eqOn hB hgB hcomp ⟨hz.2, fun h => Set.disjoint_left.1 hd hz.1 h⟩).symm
  rw [bv, hlim.limUnder_eq]

end Comp

/-- **Outward motion**: beyond a ray of points free for the larger hull, the boundary values of the
larger mapping-out function lie further out. -/
theorem outward {A B : Set ℂ} {g gB h : ℂ → ℂ} (hA : IsHPHull A) (hB : IsHPHull B) (hAB : A ⊆ B)
    (hg : IsMapOut A g) (hgB : IsMapOut B gB) (hh : IsMapOut (g '' (B \ A)) h) {σ x₀ : ℝ}
    (hσ : σ = 1 ∨ σ = -1)
    (hfree : ∀ x : ℝ, σ * x₀ ≤ σ * x → ∃ ρ > 0, Disjoint (ball (x : ℂ) ρ) B) :
    0 ≤ σ * ((bv gB x₀).re - (bv g x₀).re) := by
  have hC := hg.isHPHull_image hA hB hAB
  set D := {x : ℝ | σ * x₀ ≤ σ * x} with hDdef
  have hDc : Convex ℝ D := by
    rcases hσ with rfl | rfl
    · have : D = Ici x₀ := by ext; simp [hDdef]
      rw [this]; exact convex_Ici x₀
    · have : D = Iic x₀ := by ext; simp [hDdef]
      rw [this]; exact convex_Iic x₀
  set ψ := fun x : ℝ => (bv gB x).re - (bv g x).re with hψ
  have hderiv : ∀ x ∈ D, ∃ d ≤ 0, HasDerivAt ψ d x := by
    intro x hx
    obtain ⟨ρ, hρ, hd⟩ := hfree x hx
    have hdA : Disjoint (ball (x : ℂ) ρ) A := Set.disjoint_of_subset_right hAB hd
    obtain ⟨⟨ρ', hρ', hfC⟩, -⟩ := bv_comp hA hB hAB hg hgB hh hρ hd
    obtain ⟨dg, hdg0, -, hdg⟩ := hasDerivAt_bv hA hg hρ hdA
    obtain ⟨dh, -, hdh1, hdh⟩ := hasDerivAt_bv hC hh hρ' hfC
    have hcomp := hdh.comp x hdg
    have hev : (fun y : ℝ => (bv gB y).re) =ᶠ[𝓝 x]
        ((fun y : ℝ => (bv h y).re) ∘ fun y : ℝ => (bv g y).re) := by
      refine (eventually_free hρ hd).mono fun y hy => ?_
      simp only [Function.comp_apply]
      rw [(bv_comp hA hB hAB hg hgB hh (by positivity : (0 : ℝ) < ρ / 2) hy).2]
    refine ⟨dh * dg - dg, ?_, (hcomp.congr_of_eventuallyEq hev).sub hdg⟩
    nlinarith
  have hanti : AntitoneOn ψ D := by
    refine antitoneOn_of_deriv_nonpos hDc (fun x hx => ?_) (fun x hx => ?_) (fun x hx => ?_)
    · obtain ⟨d, -, h⟩ := hderiv x hx; exact h.continuousAt.continuousWithinAt
    · obtain ⟨d, -, h⟩ := hderiv x (interior_subset hx)
      exact h.differentiableAt.differentiableWithinAt
    · obtain ⟨d, hd, h⟩ := hderiv x (interior_subset hx); rw [h.deriv]; exact hd
  have hσσ : σ * σ = 1 := by rcases hσ with rfl | rfl <;> norm_num
  have hσa : |σ| = 1 := by rcases hσ with rfl | rfl <;> norm_num
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨R₁, hR₁⟩ := exists_abs_bv_sub_le hB hgB (half_pos hε)
  obtain ⟨R₂, hR₂⟩ := exists_abs_bv_sub_le hA hg (half_pos hε)
  set M := |x₀| + |R₁| + |R₂| with hM
  set x' := σ * M with hx'
  have hσx' : σ * x' = M := by rw [hx', ← mul_assoc, hσσ, one_mul]
  have hx'D : x' ∈ D := by
    show σ * x₀ ≤ σ * x'
    rw [hσx']
    have : σ * x₀ ≤ |x₀| := by
      calc σ * x₀ ≤ |σ * x₀| := le_abs_self _
        _ = |x₀| := by rw [abs_mul, hσa, one_mul]
    linarith [abs_nonneg R₁, abs_nonneg R₂]
  have habs : |x'| = M := by
    rw [hx', abs_mul, hσa, one_mul, abs_of_nonneg (by positivity)]
  obtain ⟨ρ, hρ, hd⟩ := hfree x' hx'D
  have hM1 : R₁ ≤ |x'| := by
    rw [habs]; linarith [le_abs_self R₁, abs_nonneg x₀, abs_nonneg R₂]
  have hM2 : R₂ ≤ |x'| := by
    rw [habs]; linarith [le_abs_self R₂, abs_nonneg x₀, abs_nonneg R₁]
  have h1 := hR₁ x' ⟨ρ, hρ, hd⟩ hM1
  have h2 := hR₂ x' ⟨ρ, hρ, Set.disjoint_of_subset_right hAB hd⟩ hM2
  have hψx' : |ψ x'| ≤ ε := by
    have : ψ x' = ((bv gB x').re - x') - ((bv g x').re - x') := by simp only [hψ]; ring
    rw [this]
    calc _ ≤ |(bv gB x').re - x'| + |(bv g x').re - x'| := abs_sub _ _
      _ ≤ ε := by linarith
  have hx₀D : x₀ ∈ D := show σ * x₀ ≤ σ * x₀ from le_rfl
  rcases hσ with rfl | rfl
  · have hle : x₀ ≤ x' := by have := hx'D; simp only [hDdef, mem_ofPred_eq, one_mul] at this; exact this
    have := hanti hx₀D hx'D hle
    have := (abs_le.1 hψx').1
    simp only [hψ] at *
    linarith
  · have hle : x' ≤ x₀ := by
      have := hx'D; simp only [hDdef, mem_ofPred_eq, neg_mul, one_mul, neg_le_neg_iff] at this
      exact this
    have := hanti hx'D hx₀D hle
    have := (abs_le.1 hψx').2
    simp only [hψ] at *
    linarith

end IGBlueprint.Lib.N29_3R
