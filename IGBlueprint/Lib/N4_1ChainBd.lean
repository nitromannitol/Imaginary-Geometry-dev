import InteractingSLE.Spec.Supplement.SB2FmComp

/-!
# Boundary values of mapping-out functions, compared for two hulls

For the image chain (`N4_1Chain`). For a compact hull `K ⊆ ℍ` write `g_K` for its mapping-out function and `bv K x`
for its real boundary value at a real point `x` away from `K` (`IsFree K x`).

* `im_mapOut_le`: `Im g_M ≤ Im g_K` off `M` when `K ⊆ M`;
* `sub_le_sub_bv`: on an interval free of `M` the increments of `bv M` are at most those of `bv K`;
* `bv_lt_bv`: the order of boundary values across the hull.
-/

set_option autoImplicit false

noncomputable section

open Set Metric Filter Topology Complex
open scoped ComplexConjugate
open InteractingSLE hiding isMapOut_mapOut
open InteractingSLE.ConformalImage InteractingSLE.Sec7
open QuantumZipper (H Hbar)

namespace IGBlueprint.Lib.N4_1Chain

/-- The real boundary value of the mapping-out function. -/
abbrev bv (A : Set ℂ) (x : ℝ) : ℝ := InteractingSLE.Theorem14.SB.Fm.bdryVal A x

/-- A real point with a ball missing the hull. -/
def IsFree (A : Set ℂ) (x : ℝ) : Prop := ∃ r > 0, Disjoint (ball (x : ℂ) r) A

theorem IsFree.mono {A B : Set ℂ} {x : ℝ} (h : IsFree B x) (hAB : A ⊆ B) : IsFree A x := by
  obtain ⟨r, hr, hd⟩ := h
  exact ⟨r, hr, hd.mono_right hAB⟩

theorem mapOut_mem {A : Set ℂ} (hA : IsHPHull A) {z : ℂ} (hz : z ∈ H \ A) : mapOut A z ∈ H :=
  (isMapOut_mapOut hA).1.2.mapsTo hz

theorem im_mapOut_le {K M : Set ℂ} (hK : IsHPHull K) (hM : IsHPHull M) (hKM : K ⊆ M) {z : ℂ}
    (hz : z ∈ H \ M) : (mapOut M z).im ≤ (mapOut K z).im := by
  have hg := isMapOut_mapOut hK
  have hL : IsHPHull (mapOut K '' (M \ K)) := hg.isHPHull_image hK hM hKM
  have hcomp : IsMapOut M (mapOut (mapOut K '' (M \ K)) ∘ mapOut K) :=
    hg.comp hK hM hKM (isMapOut_mapOut hL)
  have hzK : z ∈ H \ K := ⟨hz.1, fun h => hz.2 (hKM h)⟩
  rw [(isMapOut_mapOut hM).eqOn hM hcomp hz]
  refine (isMapOut_mapOut hL).im_le hL ⟨mapOut_mem hK hzK, ?_⟩
  rintro ⟨w, hw, hwz⟩
  have : w = z := hg.1.2.injOn ⟨hM.1 hw.1, hw.2⟩ hzK hwz
  exact hz.2 (this ▸ hw.1)

/-- The imaginary part along the vertical through a real point sees the derivative. -/
theorem tendsto_im_div {G : ℂ → ℂ} {d : ℂ} {x : ℝ} (hG : HasDerivAt G d (x : ℂ))
    (h0 : (G x).im = 0) :
    Tendsto (fun t : ℝ => (G ((x : ℂ) + (t : ℂ) * I)).im / t) (𝓝[>] 0) (𝓝 d.re) := by
  have h1 : HasDerivAt (fun t : ℝ => (x : ℂ) + (t : ℂ) * I) I (0 : ℝ) := by
    have := ((Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).mul_const I).const_add (x : ℂ)
    simpa using this
  have h2 : HasDerivAt G d ((x : ℂ) + ((0 : ℝ) : ℂ) * I) := by simpa using hG
  have h3 : HasDerivAt (fun t : ℝ => G ((x : ℂ) + (t : ℂ) * I)) (d * I) (0 : ℝ) := h2.comp (0 : ℝ) h1
  have h4 : HasDerivAt (fun t : ℝ => (G ((x : ℂ) + (t : ℂ) * I)).im) (d * I).im (0 : ℝ) :=
    (Complex.imCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ) h3)
  have h5 := (hasDerivAt_iff_tendsto_slope.1 h4).mono_left
    (nhdsWithin_mono (0 : ℝ) (fun t (ht : t ∈ Ioi (0 : ℝ)) => ne_of_gt ht))
  have e : (d * I).im = d.re := by simp
  rw [e] at h5
  refine h5.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t _
  rw [slope_def_field]
  simp [h0]

theorem hasDerivAt_bv_le {K M : Set ℂ} (hK : IsHPHull K) (hM : IsHPHull M) (hKM : K ⊆ M) {x : ℝ}
    (hx : IsFree M x) : ∃ d e : ℝ, HasDerivAt (bv K) d x ∧ HasDerivAt (bv M) e x ∧ 0 < e ∧ e ≤ d := by
  obtain ⟨r, hr, hdM⟩ := hx
  have hdK : Disjoint (ball (x : ℂ) r) K := hdM.mono_right hKM
  have key : ∀ {A : Set ℂ}, IsHPHull A → Disjoint (ball (x : ℂ) r) A → ∃ G : ℂ → ℂ,
      IsBdryReflection A (mapOut A) G x (r / 2) ∧ HasDerivAt G (deriv G x) (x : ℂ) ∧
        HasDerivAt (bv A) (deriv G x).re x ∧ 0 < (deriv G x).re := by
    intro A hA hd
    have hg := isMapOut_mapOut hA
    obtain ⟨G, hG⟩ := exists_isBdryReflection hA hg hr hd
    have hx : (x : ℂ) ∈ ball (x : ℂ) (r / 2) := mem_ball_self hG.pos
    have hGd : HasDerivAt G (deriv G x) (x : ℂ) :=
      (hG.diff.differentiableAt (isOpen_ball.mem_nhds hx)).hasDerivAt
    refine ⟨G, hG, hGd, ?_, (hG.deriv_im_eq_zero_and_re_pos hg).2⟩
    refine hGd.real_of_complex.congr_of_eventuallyEq ?_
    have hev : ∀ᶠ s : ℝ in 𝓝 x, (s : ℂ) ∈ ball (x : ℂ) (r / 2) :=
      (Complex.continuous_ofReal.tendsto x).eventually (isOpen_ball.mem_nhds hx)
    filter_upwards [hev] with s hs
    exact InteractingSLE.Theorem14.SB.Fm.bdryVal_eq_of_reflection hG hs
  obtain ⟨G, hG, hGd, hGb, -⟩ := key hK hdK
  obtain ⟨F, hF, hFd, hFb, hF0⟩ := key hM hdM
  refine ⟨_, _, hGb, hFb, hF0, ?_⟩
  have hx : (x : ℂ) ∈ ball (x : ℂ) (r / 2) := mem_ball_self hG.pos
  refine le_of_tendsto_of_tendsto (tendsto_im_div hFd (hF.real_of_im _ hx (by simp)))
    (tendsto_im_div hGd (hG.real_of_im _ hx (by simp))) ?_
  filter_upwards [Ioo_mem_nhdsGT (half_pos hr)] with t ht
  have hzB : (x : ℂ) + (t : ℂ) * I ∈ ball (x : ℂ) (r / 2) := by
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_I, mul_one,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht.1]
    exact ht.2
  have hzH : (x : ℂ) + (t : ℂ) * I ∈ H := by
    show 0 < ((x : ℂ) + (t : ℂ) * I).im
    simpa using ht.1
  have hzM : (x : ℂ) + (t : ℂ) * I ∈ H \ M :=
    ⟨hzH, Set.disjoint_left.1 hdM (ball_subset_ball (by linarith) hzB)⟩
  have h := im_mapOut_le hK hM hKM hzM
  rw [← hF.eqOn ⟨hzB, hzH⟩, ← hG.eqOn ⟨hzB, hzH⟩] at h
  exact div_le_div_of_nonneg_right h ht.1.le

theorem strictMonoOn_bv {K : Set ℂ} (hK : IsHPHull K) {S : Set ℝ} (hS : Convex ℝ S)
    (hf : ∀ x ∈ S, IsFree K x) : StrictMonoOn (bv K) S := by
  refine strictMonoOn_of_deriv_pos hS (fun x hx => ?_) (fun x hx => ?_)
  · obtain ⟨d, e, hd, -⟩ := hasDerivAt_bv_le hK hK subset_rfl (hf x hx)
    exact hd.continuousAt.continuousWithinAt
  · obtain ⟨d, e, hd, -, he, hed⟩ := hasDerivAt_bv_le hK hK subset_rfl (hf x (interior_subset hx))
    rw [hd.deriv]
    linarith

theorem sub_le_sub_bv {K M : Set ℂ} (hK : IsHPHull K) (hM : IsHPHull M) (hKM : K ⊆ M) {x y : ℝ}
    (hxy : x ≤ y) (hf : ∀ u ∈ Icc x y, IsFree M u) : bv M y - bv M x ≤ bv K y - bv K x := by
  have hmono : MonotoneOn (fun u => bv K u - bv M u) (Icc x y) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc x y) (fun u hu => ?_) (fun u hu => ?_) (fun u hu => ?_)
    · obtain ⟨d, e, hd, he, -⟩ := hasDerivAt_bv_le hK hM hKM (hf u hu)
      exact (hd.sub he).continuousAt.continuousWithinAt
    · obtain ⟨d, e, hd, he, -⟩ := hasDerivAt_bv_le hK hM hKM (hf u (interior_subset hu))
      exact (hd.sub he).differentiableAt.differentiableWithinAt
    · obtain ⟨d, e, hd, he, -, hed⟩ := hasDerivAt_bv_le hK hM hKM (hf u (interior_subset hu))
      have := (hd.sub he).deriv
      change 0 ≤ deriv (bv K - bv M) u
      rw [this]
      linarith
  have := hmono (left_mem_Icc.2 hxy) (right_mem_Icc.2 hxy) hxy
  simp only at this
  linarith

theorem tendsto_bv {K : Set ℂ} (hK : IsHPHull K) {x : ℝ} (hx : IsFree K x) :
    Tendsto (mapOut K) (𝓝[H] (x : ℂ)) (𝓝 ((bv K x : ℝ) : ℂ)) := by
  obtain ⟨r, hr, hd⟩ := hx
  exact InteractingSLE.Theorem14.SB.Fm.tendsto_mapOut_bdryVal hK hr hd

/-- The image of any half-neighbourhood of a free real point contains a half-neighbourhood of the boundary value. -/
theorem exists_mem_image {K : Set ℂ} (hK : IsHPHull K) {x : ℝ} (hx : IsFree K x) {N : Set ℂ}
    (hN : N ∈ 𝓝 (x : ℂ)) :
    ∃ ε > 0, ∀ w ∈ ball ((bv K x : ℝ) : ℂ) ε, 0 < w.im → ∃ z ∈ N ∩ (H \ K), mapOut K z = w := by
  obtain ⟨r, hr, hd⟩ := hx
  have hg := isMapOut_mapOut hK
  obtain ⟨G, hG⟩ := exists_isBdryReflection hK hg hr hd
  have hxB : (x : ℂ) ∈ ball (x : ℂ) (r / 2) := mem_ball_self hG.pos
  have hbv : ((bv K x : ℝ) : ℂ) = G x := InteractingSLE.Theorem14.SB.Fm.ofReal_bdryVal_of_reflection hG hxB
  have hne : deriv G x ≠ 0 := fun h => by
    have := (hG.deriv_im_eq_zero_and_re_pos hg).2
    rw [h] at this
    simp at this
  have hopen : 𝓝 (G x) ≤ map G (𝓝 (x : ℂ)) := by
    have han : AnalyticAt ℂ G x := hG.diff.analyticAt (isOpen_ball.mem_nhds hxB)
    rcases han.eventually_constant_or_nhds_le_map_nhds with h | h
    · exfalso
      apply hne
      have : G =ᶠ[𝓝 (x : ℂ)] fun _ => G x := h
      rw [this.deriv_eq, deriv_const]
    · exact h
  have hmem : G '' (N ∩ ball (x : ℂ) (r / 2)) ∈ 𝓝 (G x) :=
    hopen (image_mem_map (inter_mem hN (isOpen_ball.mem_nhds hxB)))
  obtain ⟨ε, hε, hεs⟩ := Metric.mem_nhds_iff.1 hmem
  refine ⟨ε, hε, fun w hw hw0 => ?_⟩
  rw [hbv] at hw
  obtain ⟨z, ⟨hzN, hzB⟩, rfl⟩ := hεs hw
  have hzi : 0 < z.im := by
    rcases lt_trichotomy z.im 0 with h | h | h
    · exact absurd (hG.im_neg hg hzB h) (not_lt.2 hw0.le)
    · exact absurd (hG.real_of_im _ hzB h) hw0.ne'
    · exact h
  have hzH := hG.subset ⟨hzB, hzi⟩
  exact ⟨z, ⟨hzN, hzH⟩, (hG.eqOn ⟨hzB, hzi⟩).symm⟩

theorem bv_ne_bv {K : Set ℂ} (hK : IsHPHull K) {x y : ℝ} (hx : IsFree K x) (hy : IsFree K y)
    (hxy : x ≠ y) : bv K x ≠ bv K y := by
  intro h
  have hδ : 0 < |x - y| / 2 := half_pos (abs_pos.2 (sub_ne_zero.2 hxy))
  obtain ⟨ε₁, hε₁, h₁⟩ := exists_mem_image hK hx (ball_mem_nhds (x : ℂ) hδ)
  obtain ⟨ε₂, hε₂, h₂⟩ := exists_mem_image hK hy (ball_mem_nhds (y : ℂ) hδ)
  rw [← h] at h₂
  have hε : 0 < min ε₁ ε₂ / 2 := half_pos (lt_min hε₁ hε₂)
  set w : ℂ := ((bv K x : ℝ) : ℂ) + ((min ε₁ ε₂ / 2 : ℝ) : ℂ) * I with hw
  have hwn : dist w ((bv K x : ℝ) : ℂ) = min ε₁ ε₂ / 2 := by
    rw [dist_eq_norm, hw, add_sub_cancel_left, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos hε]
  have hw0 : 0 < w.im := by rw [hw]; simpa using hε
  obtain ⟨z₁, ⟨hz₁, hz₁K⟩, hz₁w⟩ := h₁ w
    (by rw [mem_ball, hwn]; linarith [min_le_left ε₁ ε₂, lt_min hε₁ hε₂]) hw0
  obtain ⟨z₂, ⟨hz₂, hz₂K⟩, hz₂w⟩ := h₂ w
    (by rw [mem_ball, hwn]; linarith [min_le_right ε₁ ε₂, lt_min hε₁ hε₂]) hw0
  have : z₁ = z₂ := (isMapOut_mapOut hK).1.2.injOn hz₁K hz₂K (hz₁w.trans hz₂w.symm)
  rw [this] at hz₁
  have hd := dist_triangle_left (x : ℂ) (y : ℂ) z₂
  rw [mem_ball] at hz₁ hz₂
  rw [dist_eq_norm (x : ℂ) y, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at hd
  linarith

/-- Boundary values keep the order across the hull. -/
theorem bv_lt_bv {K : Set ℂ} (hK : IsHPHull K) {x y m : ℝ} (hxy : x < y)
    (hl : ∀ u ≤ x, IsFree K u) (hy : IsFree K y) (hm : ∀ z ∈ H \ K, ‖mapOut K z - z‖ ≤ m) :
    bv K x < bv K y := by
  by_contra hcon
  rw [not_lt] at hcon
  have hb : ∀ u, IsFree K u → |bv K u - u| ≤ m := fun u hu => by
    obtain ⟨r, hr, hd⟩ := hu
    exact InteractingSLE.Theorem14.SB.Fm.abs_bdryVal_sub_le hK hm hr hd
  set u : ℝ := min x (bv K y - m) with hu
  have hux : u ≤ x := min_le_left _ _
  have huv : bv K u ≤ bv K y := by
    have h1 := (abs_le.1 (hb u (hl u hux))).2
    have h2 : u ≤ bv K y - m := min_le_right _ _
    linarith
  have hc : ContinuousOn (bv K) (Icc u x) := fun s hs => by
    obtain ⟨d, e, hd, -⟩ := hasDerivAt_bv_le hK hK subset_rfl (hl s hs.2)
    exact hd.continuousAt.continuousWithinAt
  obtain ⟨s, hs, hsy⟩ := intermediate_value_Icc hux hc ⟨huv, hcon⟩
  exact bv_ne_bv hK (hl s hs.2) hy (by linarith [hs.2]) hsy

end IGBlueprint.Lib.N4_1Chain
