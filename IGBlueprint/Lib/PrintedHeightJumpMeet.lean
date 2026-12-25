import IGBlueprint.Lib.PrintedHeightJumpOverlap

/-! Inverses, logarithms and common image points for two maps of half disks. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric Complex
open scoped Real ComplexConjugate

namespace IGBlueprint.PrintedHeightJump.Wind
open IGBlueprint

lemma add_I_ne {s : ℂ} (hs : 0 ≤ s.im) : s + I ≠ 0 := by
  intro e
  have := congrArg Complex.im e
  simp at this; linarith

lemma cayley_lt {s : ℂ} (s0 : 0 < s.im) : ‖(s - I) / (s + I)‖ < 1 := by
  rw [norm_div, div_lt_one (norm_pos_iff.2 (add_I_ne s0.le)),
    ← sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _), ← normSq_eq_norm_sq, ← normSq_eq_norm_sq,
    normSq_apply, normSq_apply]
  simp only [sub_re, sub_im, add_re, add_im, I_re, I_im, sub_zero, add_zero]
  nlinarith

lemma cayley_inv {s : ℂ} (hs : 0 ≤ s.im) :
    I * (1 + (s - I) / (s + I)) / (1 - (s - I) / (s + I)) = s := by
  have h1 := add_I_ne hs
  have h2 : 1 - (s - I) / (s + I) = 2 * I / (s + I) := by field_simp; ring
  have h3 : 1 + (s - I) / (s + I) = 2 * s / (s + I) := by field_simp; ring
  rw [h2, h3]; field_simp

/-- The inverse of an injective holomorphic function on the half plane is holomorphic. -/
lemma inv_holo {ψ : ℂ → ℂ} (hd : DifferentiableOn ℂ ψ {z | 0 < z.im})
    (hi : InjOn ψ {z | 0 < z.im}) :
    DifferentiableOn ℂ (Function.invFunOn ψ {z | 0 < z.im}) (ψ '' {z | 0 < z.im}) := by
  have ho : IsOpen {z : ℂ | 0 < z.im} := isOpen_lt continuous_const continuous_im
  rintro _ ⟨z, hz, rfl⟩
  set χ := Function.invFunOn ψ {z : ℂ | 0 < z.im}
  have left : ∀ y ∈ {z : ℂ | 0 < z.im}, χ (ψ y) = y := fun y hy => hi.leftInvOn_invFunOn hy
  have hd0 : deriv ψ z ≠ 0 := Lib.N79_1Ring.deriv_ne_zero_of_injOn ho hd hi hz
  have hs : HasStrictDerivAt ψ (deriv ψ z) z :=
    (hd.analyticAt (ho.mem_nhds hz)).hasStrictDerivAt
  have map := hs.map_nhds_eq hd0
  have cont : ContinuousAt χ (ψ z) := by
    rw [ContinuousAt, left z hz, ← map, tendsto_map'_iff]
    refine tendsto_id.congr' ?_
    filter_upwards [ho.mem_nhds hz] with y hy
    exact (left y hy).symm
  have right : ∀ᶠ v in 𝓝 (ψ z), ψ (χ v) = v := by
    rw [← map, eventually_map]
    filter_upwards [ho.mem_nhds hz] with y hy
    rw [left y hy]
  have := hs.hasDerivAt
  rw [← left z hz] at this
  exact (HasDerivAt.of_local_left_inverse cont this (by rwa [left z hz]) right
    ).differentiableAt.differentiableWithinAt

/-- A nonvanishing holomorphic function on a half disk has a holomorphic logarithm. -/
lemma holo_log {r : ℝ} (hr : 0 < r) {T : ℂ → ℂ} (hT : DifferentiableOn ℂ T (hd 0 r))
    (h0 : ∀ z ∈ hd 0 r, T z ≠ 0) :
    ∃ g : ℂ → ℂ, DifferentiableOn ℂ g (hd 0 r) ∧ ∀ z ∈ hd 0 r, Complex.exp (g z) = T z := by
  have ne : (hd 0 r).Nonempty := by
    refine ⟨(r/2 : ℝ) * I, by simpa using half_pos hr, ?_⟩
    rw [ofReal_zero, sub_zero, norm_mul, norm_I, mul_one, norm_real,
      Real.norm_of_nonneg (by linarith)]
    linarith
  obtain ⟨θ, hθ, ha⟩ := exists_arg (convex_hd 0 r) ne hT.continuousOn h0
  set g : ℂ → ℂ := fun z => (Real.log ‖T z‖ : ℂ) + θ z * I with hg
  have ex : ∀ z ∈ hd 0 r, Complex.exp (g z) = T z := fun z hz => argOf_exp (ha z hz)
  have gc : ContinuousOn g (hd 0 r) :=
    (continuous_ofReal.comp_continuousOn ((hT.continuousOn.norm).log
      fun z hz => norm_ne_zero_iff.2 (h0 z hz))).add
      ((continuous_ofReal.comp_continuousOn hθ).mul continuousOn_const)
  refine ⟨g, fun z hz => DifferentiableAt.differentiableWithinAt ?_, ex⟩
  have nb : hd 0 r ∈ 𝓝 z := (isOpen_hd 0 r).mem_nhds hz
  have ga := gc.continuousAt nb
  have ev : g =ᶠ[𝓝 z] fun w => g z + Complex.log (T w / T z) := by
    have : ∀ᶠ w in 𝓝 z, ‖g w - g z‖ < 1 := by
      have := (ga.sub (continuousAt_const (y := g z))).norm
      refine this.eventually_lt_const ?_
      simp
    filter_upwards [this, nb] with w h1 hw
    have im : |(g w - g z).im| < 1 := (abs_im_le_norm _).trans_lt h1
    have := abs_lt.1 im
    rw [← ex w hw, ← ex z hz, ← Complex.exp_sub, Complex.log_exp
      (by linarith [this.1, Real.pi_gt_three]) (by linarith [this.2, Real.pi_gt_three])]
    ring
  refine DifferentiableAt.congr_of_eventuallyEq ?_ ev
  refine (differentiableAt_const _).add (DifferentiableAt.clog ?_ ?_)
  · exact (hT.differentiableAt nb).div_const _
  · rw [div_self (h0 z hz)]; exact one_mem_slitPlane

/-- Near a point of the common boundary the two half disks have a common image point. -/
lemma meet {r0 : ℝ} {φ ψ : ℂ → ℂ} (φc : ContinuousOn φ (kd 0 r0))
    (φi : InjOn φ (kd 0 r0)) (φd : DifferentiableOn ℂ φ (hd 0 r0))
    (ψd : DifferentiableOn ℂ ψ {z | 0 < z.im})
    (ψc : ContinuousOn ψ ({z | 0 < z.im} ∪ ((↑) : ℝ → ℂ) '' Icc 0 1))
    (ψi : InjOn ψ ({z | 0 < z.im} ∪ ((↑) : ℝ → ℂ) '' Icc 0 1))
    {h : ℝ → ℝ} (hc : ContinuousOn h (Icc 0 r0)) (hm : StrictMonoOn h (Icc 0 r0))
    (h01 : MapsTo h (Icc 0 r0) (Icc 0 1)) (he : ∀ x ∈ Icc 0 r0, φ x = ψ (h x))
    {x0 e : ℝ} (e0 : 0 < e) (ex : e < x0) (xr : x0 + e ≤ r0) :
    ∃ w ∈ hd x0 e, ∃ z : ℂ, 0 < z.im ∧ ψ z = φ w ∧
      ‖z - h x0‖ ≤ (h (x0 + e) - h x0) + (h x0 - h (x0 - e)) := by
  set U : Set ℂ := {z | 0 < z.im} with hU
  have x00 : 0 < x0 := e0.trans ex
  have x0r : x0 < r0 := by linarith
  have m1 : x0 - e ∈ Icc 0 r0 := ⟨by linarith, by linarith⟩
  have m2 : x0 + e ∈ Icc 0 r0 := ⟨by linarith, by linarith⟩
  have m0 : x0 ∈ Icc 0 r0 := ⟨x00.le, x0r.le⟩
  have l1 : h (x0 - e) < h x0 := hm m1 m0 (by linarith)
  have l2 : h x0 < h (x0 + e) := hm m0 m2 (by linarith)
  set c2 : ℝ := (h (x0 - e) + h (x0 + e))/2 with hc2
  set r2 : ℝ := (h (x0 + e) - h (x0 - e))/2 with hr2
  have r20 : 0 < r2 := by rw [hr2]; linarith
  have big : Icc (x0 - e) (x0 + e) ⊆ Icc 0 r0 := Icc_subset_Icc m1.1 m2.2
  have kψ : kd c2 r2 ⊆ U ∪ ((↑) : ℝ → ℂ) '' Icc 0 1 := by
    intro w hw
    rcases hw.1.eq_or_lt with him | him
    · have wr : w = (w.re : ℂ) := by
        apply Complex.ext
        · simp
        · simp [← him]
      refine Or.inr ⟨w.re, ?_, wr.symm⟩
      have := hw.2
      rw [wr, ← ofReal_sub, norm_real, Real.norm_eq_abs, abs_le] at this
      have a := (h01 m1).1
      have b := (h01 m2).2
      rw [hc2, hr2] at this
      exact ⟨by linarith [this.1], by linarith [this.2]⟩
    · exact Or.inl him
  have kφ : kd x0 e ⊆ kd 0 r0 := by
    intro w hw
    refine ⟨hw.1, ?_⟩
    have : ‖w - ((0:ℝ):ℂ)‖ ≤ ‖w - x0‖ + ‖(x0:ℂ)‖ := by
      simpa using norm_le_norm_sub_add w (x0:ℂ)
    rw [norm_real, Real.norm_of_nonneg x00.le] at this
    linarith [hw.2]
  have hφ : hd x0 e ⊆ hd 0 r0 := by
    intro w hw
    refine ⟨hw.1, ?_⟩
    have : ‖w - ((0:ℝ):ℂ)‖ ≤ ‖w - x0‖ + ‖(x0:ℂ)‖ := by
      simpa using norm_le_norm_sub_add w (x0:ℂ)
    rw [norm_real, Real.norm_of_nonneg x00.le] at this
    linarith [hw.2]
  set y : ℝ → ℝ := fun t => (diam x0 e t).re with hy
  have ym : ∀ t ∈ Icc (0:ℝ) 1, y t ∈ Icc (x0 - e) (x0 + e) := by
    intro t ht
    show x0 - e + 2*e*t ∈ Icc (x0 - e) (x0 + e)
    constructor <;> nlinarith [ht.1, ht.2]
  set k : ℝ → ℝ := fun t => (h (y t) - h (x0 - e))/(2*r2) with hk
  have kc : ContinuousOn k (Icc 0 1) := by
    have yc : Continuous y := continuous_re.comp (continuous_diam x0 e)
    exact ((hc.comp yc.continuousOn fun t ht => big (ym t ht)).sub
      continuousOn_const).div_const _
  have two : 2 * r2 = h (x0 + e) - h (x0 - e) := by rw [hr2]; ring
  have km : MapsTo k (Icc 0 1) (Icc 0 1) := by
    intro t ht
    have a := hm.monotoneOn m1 (big (ym t ht)) (ym t ht).1
    have b := hm.monotoneOn (big (ym t ht)) m2 (ym t ht).2
    refine ⟨div_nonneg (by linarith) (by linarith), ?_⟩
    rw [hk]; simp only
    rw [div_le_one (by linarith)]
    linarith
  have y0 : y 0 = x0 - e := by simp [hy, diam]
  have y1 : y 1 = x0 + e := by
    show x0 - e + 2*e*1 = x0 + e
    ring
  have k0 : k 0 = 0 := by simp [hk, y0]
  have k1 : k 1 = 1 := by
    rw [hk]; simp only
    rw [y1, two]
    exact div_self (by linarith)
  have match' : ∀ t ∈ Icc (0:ℝ) 1, φ (diam x0 e t) = ψ (diam c2 r2 (k t)) := by
    intro t ht
    have dk : diam c2 r2 (k t) = ((h (y t) : ℝ) : ℂ) := by
      rw [diam]; congr 1
      rw [hk]; simp only
      rw [mul_div_cancel₀ _ (by positivity : (2:ℝ) * r2 ≠ 0), hc2, hr2]; ring
    rw [dk]
    exact he (y t) (big (ym t ht))
  obtain ⟨z, hz, w, hw, eq⟩ := overlap r20 e0 (ψc.mono kψ) (ψi.mono kψ)
    (ψd.mono fun z hz => hz.1) (φc.mono kφ) (φi.mono kφ) (φd.mono hφ) kc km k0 k1 match'
  refine ⟨w, hw, z, hz.1, eq.symm, ?_⟩
  have : ‖z - h x0‖ ≤ ‖z - c2‖ + ‖(c2:ℂ) - h x0‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
  refine this.trans ?_
  have : ‖(c2:ℂ) - h x0‖ ≤ r2 := by
    rw [← ofReal_sub, norm_real, Real.norm_eq_abs, abs_le, hc2, hr2]
    constructor <;> linarith
  have := hz.2
  linarith

end IGBlueprint.PrintedHeightJump.Wind
