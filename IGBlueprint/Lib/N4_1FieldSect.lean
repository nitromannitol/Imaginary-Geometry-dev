import IGBlueprint.Lib.N4_1JumpBranch
import IGBlueprint.Lib.N4_1GapFlat

/-! # Node 4.1, fact 7: harmonic functions with one angle term at a real point

`Sect g c J k`: near the real point `c` the function `g` on the half plane is `J arg (z - c) + k` up to
an error that tends to zero at `c`, and at the real points near `c` it tends to `k` on the right and to
`k + J π` on the left. Constants, sums and the functions `arg (F z - y)` for a chart `F` that is real on
the real line are of this kind (`sect_arg`). Such a function which is small on one side of `c` and along
one path to `c` that is not tangential has `J = k = 0` (`Sect.vanish_left`, `Sect.vanish_right`). -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Complex
open scoped Real

namespace IGBlueprint.Lib.N4_1Field

open IGBlueprint.Lib.N4_1

/-- One angle term at the real point `c`. -/
def Sect (g : ℂ → ℝ) (c J k : ℝ) : Prop :=
  Tendsto (fun z => g z - J * arg (z - c)) (𝓝[QuantumZipper.H] (c : ℂ)) (𝓝 k) ∧
  (∀ᶠ t : ℝ in 𝓝[>] c, Tendsto g (𝓝[QuantumZipper.H] (t : ℂ)) (𝓝 k)) ∧
  ∀ᶠ t : ℝ in 𝓝[<] c, Tendsto g (𝓝[QuantumZipper.H] (t : ℂ)) (𝓝 (k + J * π))

theorem sect_flat {g : ℂ → ℝ} {c k : ℝ}
    (h : ∀ᶠ t : ℝ in 𝓝 c, Tendsto g (𝓝[QuantumZipper.H] (t : ℂ)) (𝓝 k)) : Sect g c 0 k := by
  refine ⟨by simpa using h.self_of_nhds, h.filter_mono nhdsWithin_le_nhds, ?_⟩
  simpa using h.filter_mono nhdsWithin_le_nhds

theorem Sect.add {g g' : ℂ → ℝ} {c J J' k k' : ℝ} (h : Sect g c J k) (h' : Sect g' c J' k') :
    Sect (fun z => g z + g' z) c (J + J') (k + k') := by
  refine ⟨(h.1.add h'.1).congr fun z => by ring, ?_, ?_⟩
  · filter_upwards [h.2.1, h'.2.1] with t h1 h2 using h1.add h2
  · filter_upwards [h.2.2, h'.2.2] with t h1 h2
    have := h1.add h2
    rwa [show k + J * π + (k' + J' * π) = k + k' + (J + J') * π by ring] at this

theorem Sect.smul {g : ℂ → ℝ} {c J k : ℝ} (a : ℝ) (h : Sect g c J k) :
    Sect (fun z => a * g z) c (a * J) (a * k) := by
  refine ⟨(h.1.const_mul a).congr fun z => by ring, ?_, ?_⟩
  · filter_upwards [h.2.1] with t h1 using h1.const_mul a
  · filter_upwards [h.2.2] with t h1
    have := h1.const_mul a
    rwa [show a * (k + J * π) = a * k + a * J * π by ring] at this

/-- An event near `c` in the half plane is an event near all real points near `c`. -/
theorem eventually_real {p : ℂ → Prop} {c : ℝ} (h : ∀ᶠ z in 𝓝[QuantumZipper.H] (c : ℂ), p z) :
    ∀ᶠ t : ℝ in 𝓝 c, ∀ᶠ z in 𝓝[QuantumZipper.H] (t : ℂ), p z := by
  rw [Filter.Eventually, mem_nhdsWithin] at h
  obtain ⟨U, hU, hc, hs⟩ := h
  filter_upwards [Complex.continuous_ofReal.continuousAt.preimage_mem_nhds (hU.mem_nhds hc)] with t ht
  exact mem_nhdsWithin.2 ⟨U, hU, ht, hs⟩

theorem Sect.congr {g g' : ℂ → ℝ} {c J k : ℝ} (h : Sect g c J k)
    (he : ∀ᶠ z in 𝓝[QuantumZipper.H] (c : ℂ), g z = g' z) : Sect g' c J k := by
  have hr := eventually_real he
  refine ⟨h.1.congr' (he.mono fun z hz => by rw [hz]), ?_, ?_⟩
  · filter_upwards [h.2.1, hr.filter_mono nhdsWithin_le_nhds] with t h1 h2 using h1.congr' h2
  · filter_upwards [h.2.2, hr.filter_mono nhdsWithin_le_nhds] with t h1 h2 using h1.congr' h2

/-- Sums of functions with angle terms. -/
theorem sect_sum {ι : Type} [DecidableEq ι] (s : Finset ι) {g : ι → ℂ → ℝ} {c : ℝ}
    (h : ∀ i, ∃ J k, Sect (g i) c J k) : ∃ J k, Sect (fun z => ∑ i ∈ s, g i z) c J k := by
  induction s using Finset.induction_on with
  | empty => exact ⟨0, 0, sect_flat (Eventually.of_forall fun t => by simp)⟩
  | insert i s hi ih =>
    obtain ⟨J, k, h1⟩ := ih
    obtain ⟨J', k', h2⟩ := h i
    exact ⟨_, _, (h2.add h1).congr (Eventually.of_forall fun z => by rw [Finset.sum_insert hi])⟩

/-! ### Charts that are real on the real line -/

variable {F : ℂ → ℂ} {c δ : ℝ}

/-- **The derivative of an upper chart at a real point is positive.** -/
theorem deriv_real_pos (hδ : 0 < δ) (hd : DifferentiableOn ℂ F (ball (c : ℂ) δ))
    (hH : ∀ z ∈ ball (c : ℂ) δ, 0 < z.im → 0 < (F z).im)
    (hR : ∀ t : ℝ, (t : ℂ) ∈ ball (c : ℂ) δ → (F t).im = 0) (h0 : deriv F c ≠ 0) :
    (deriv F c).im = 0 ∧ 0 < (deriv F c).re := by
  have hcb : (c : ℂ) ∈ ball (c : ℂ) δ := mem_ball_self hδ
  have hD : HasDerivAt F (deriv F c) (c : ℂ) :=
    (hd.differentiableAt (isOpen_ball.mem_nhds hcb)).hasDerivAt
  set D := deriv F c with hDdef
  have him : D.im = 0 := by
    have h1 : HasDerivAt (fun t : ℝ => F t) D c := hD.comp_ofReal
    have h2 : HasDerivAt (fun t : ℝ => (F t).im) D.im c :=
      (Complex.imCLM.hasFDerivAt.comp_hasDerivAt c h1)
    have h3 : (fun t : ℝ => (F t).im) =ᶠ[𝓝 c] fun _ => 0 := by
      filter_upwards [Complex.continuous_ofReal.continuousAt.preimage_mem_nhds
        (isOpen_ball.mem_nhds hcb)] with t ht using hR t ht
    exact h2.unique ((hasDerivAt_const c (0 : ℝ)).congr_of_eventuallyEq h3)
  refine ⟨him, ?_⟩
  have hre : 0 ≤ D.re := by
    have h1 : HasDerivAt (fun s : ℝ => (c : ℂ) + s * I) I 0 := by
      have := ((Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).mul_const I).const_add (c : ℂ)
      simpa using this
    have h2 : HasDerivAt (fun s : ℝ => F ((c : ℂ) + s * I)) (D * I) 0 := by
      have hD' : HasDerivAt F D ((c : ℂ) + ((0 : ℝ) : ℂ) * I) := by simpa using hD
      exact hD'.comp (0 : ℝ) h1
    have h3 : HasDerivAt (fun s : ℝ => (F ((c : ℂ) + s * I)).im) (D * I).im 0 :=
      Complex.imCLM.hasFDerivAt.comp_hasDerivAt 0 h2
    have h4 := h3.hasDerivWithinAt (s := Ioi 0)
    rw [hasDerivWithinAt_iff_tendsto_slope' (by simp)] at h4
    have e : (D * I).im = D.re := by simp
    rw [e] at h4
    refine ge_of_tendsto h4 ?_
    filter_upwards [Ioo_mem_nhdsGT hδ] with s hs
    rw [slope_def_field]
    have hz : (c : ℂ) + s * I ∈ ball (c : ℂ) δ := by
      rw [mem_ball, dist_eq_norm]
      simpa [abs_of_pos hs.1] using hs.2
    have h5 := hH _ hz (by simpa using hs.1)
    have h6 : (F ((c : ℂ) + ((0 : ℝ) : ℂ) * I)).im = 0 := by simpa using hR c hcb
    rw [h6]
    have := hs.1
    simp only [sub_zero]
    positivity
  exact hre.lt_of_ne fun h => h0 (Complex.ext h.symm him)

/-- The limit of the argument at a real point which is not zero, from above. -/
theorem tendsto_arg_real {y : ℝ} (hy : y ≠ 0) :
    Tendsto arg (𝓝[{z | 0 ≤ z.im}] (y : ℂ)) (𝓝 (if 0 < y then 0 else π)) := by
  rcases hy.lt_or_gt with h | h
  · rw [ite_eq_right (not_lt.2 h.le)]
    exact tendsto_arg_nhdsWithin_im_nonneg_of_re_neg_of_im_zero (by simpa using h) (by simp)
  · rw [ite_eq_left h]
    have h1 := (continuousAt_arg (x := (y : ℂ)) (Or.inl (by simpa using h))).tendsto
    rw [arg_ofReal_of_nonneg h.le] at h1
    exact h1.mono_left nhdsWithin_le_nhds

/-- **The angle of an upper chart about a real point.** -/
theorem sect_arg (hδ : 0 < δ) (hd : DifferentiableOn ℂ F (ball (c : ℂ) δ))
    (hH : ∀ z ∈ ball (c : ℂ) δ, 0 < z.im → 0 < (F z).im)
    (hR : ∀ t : ℝ, (t : ℂ) ∈ ball (c : ℂ) δ → (F t).im = 0) (h0 : deriv F c ≠ 0) (y : ℝ) :
    ∃ J k, Sect (fun z => arg (F z - y)) c J k := by
  have hcb : (c : ℂ) ∈ ball (c : ℂ) δ := mem_ball_self hδ
  obtain ⟨hDi, hDr⟩ := deriv_real_pos hδ hd hH hR h0
  have hD : HasDerivAt F (deriv F c) (c : ℂ) :=
    (hd.differentiableAt (isOpen_ball.mem_nhds hcb)).hasDerivAt
  have hreal : ∀ t : ℝ, (t : ℂ) ∈ ball (c : ℂ) δ → F t = ((F t).re : ℂ) := fun t ht =>
    Complex.ext rfl (by simpa using hR t ht)
  have hball : ∀ᶠ t : ℝ in 𝓝 c, (t : ℂ) ∈ ball (c : ℂ) δ :=
    Complex.continuous_ofReal.continuousAt.preimage_mem_nhds (isOpen_ball.mem_nhds hcb)
  -- the limit at a real point whose value is not `y`
  have key : ∀ t : ℝ, (t : ℂ) ∈ ball (c : ℂ) δ → (F t).re ≠ y →
      Tendsto (fun z => arg (F z - y)) (𝓝[QuantumZipper.H] (t : ℂ))
        (𝓝 (if 0 < (F t).re - y then 0 else π)) := by
    intro t ht hne
    refine (tendsto_arg_real (sub_ne_zero.2 hne)).comp (tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩)
    · have h1 : Tendsto (fun z => F z - y) (𝓝 (t : ℂ)) (𝓝 (F t - y)) :=
        ((hd.differentiableAt (isOpen_ball.mem_nhds ht)).continuousAt).sub continuousAt_const
      rw [hreal t ht, ← Complex.ofReal_sub] at h1
      exact h1.mono_left nhdsWithin_le_nhds
    · filter_upwards [mem_nhdsWithin_of_mem_nhds (isOpen_ball.mem_nhds ht), self_mem_nhdsWithin]
        with z h1 h2
      have := hH z h1 h2
      simpa using this.le
  have hcont : ContinuousAt (fun t : ℝ => (F t).re) c :=
    Complex.continuous_re.continuousAt.comp
      (hD.continuousAt.comp (f := fun t : ℝ => (t : ℂ)) Complex.continuous_ofReal.continuousAt)
  rcases lt_trichotomy (F c).re y with h | h | h
  · refine ⟨0, π, sect_flat ?_⟩
    filter_upwards [hball, hcont.eventually (gt_mem_nhds h)] with t h1 h2
    simpa [not_lt.2 (sub_nonpos.2 h2.le)] using key t h1 h2.ne
  · subst h
    refine ⟨1, 0, ?_, ?_, ?_⟩
    · have hq : Tendsto (fun z => arg (slope F c z)) (𝓝[QuantumZipper.H] (c : ℂ)) (𝓝 0) := by
        have h1 := (continuousAt_arg (x := deriv F c) (Or.inl hDr)).tendsto.comp
          (hasDerivAt_iff_tendsto_slope.1 hD)
        rw [show deriv F c = (((deriv F c).re : ℝ) : ℂ) from Complex.ext rfl (by simpa using hDi),
          arg_ofReal_of_nonneg hDr.le] at h1
        refine h1.mono_left (nhdsWithin_mono _ fun z hz h' => ?_)
        rw [mem_singleton_iff.1 h'] at hz
        exact absurd hz (by simp [QuantumZipper.H])
      refine hq.congr' ?_
      filter_upwards [mem_nhdsWithin_of_mem_nhds (isOpen_ball.mem_nhds hcb), self_mem_nhdsWithin]
        with z h1 h2
      have h3 : (F c).im < (F z).im := by rw [hR c hcb]; exact hH z h1 h2
      have h4 : (c : ℂ).im < z.im := by rw [ofReal_im]; exact h2
      obtain ⟨-, h5⟩ := log_ratio_upper (u := F z - F c) (v := z - c)
        (by rw [sub_im]; exact sub_pos.2 h3) (by rw [sub_im]; exact sub_pos.2 h4)
      have h6 := congrArg Complex.im h5
      rw [sub_im, log_im, log_im, log_im] at h6
      rw [slope_def_field, h6, hreal c hcb, one_mul]
      simp
    · have hs : ∀ᶠ t : ℝ in 𝓝[>] c, 0 < (F t).re - (F c).re := by
        have h1 : HasDerivAt (fun t : ℝ => (F t).re) (deriv F c).re c :=
          Complex.reCLM.hasFDerivAt.comp_hasDerivAt c hD.comp_ofReal
        have h2 := (hasDerivWithinAt_iff_tendsto_slope' (by simp)).1 (h1.hasDerivWithinAt (s := Ioi c))
        filter_upwards [h2.eventually (lt_mem_nhds hDr), self_mem_nhdsWithin] with t h3 h4
        rw [slope_def_field] at h3
        have h5 : 0 < t - c := sub_pos.2 h4
        have := mul_pos h3 h5
        rwa [div_mul_cancel₀ _ h5.ne'] at this
      filter_upwards [hball.filter_mono nhdsWithin_le_nhds, hs] with t h1 h2
      simpa [h2] using key t h1 (sub_ne_zero.1 h2.ne')
    · have hs : ∀ᶠ t : ℝ in 𝓝[<] c, (F t).re - (F c).re < 0 := by
        have h1 : HasDerivAt (fun t : ℝ => (F t).re) (deriv F c).re c :=
          Complex.reCLM.hasFDerivAt.comp_hasDerivAt c hD.comp_ofReal
        have h2 := (hasDerivWithinAt_iff_tendsto_slope' (by simp)).1 (h1.hasDerivWithinAt (s := Iio c))
        filter_upwards [h2.eventually (lt_mem_nhds hDr), self_mem_nhdsWithin] with t h3 h4
        rw [slope_def_field] at h3
        have h5 : t - c < 0 := sub_neg.2 h4
        have := mul_neg_of_pos_of_neg h3 h5
        rwa [div_mul_cancel₀ _ h5.ne] at this
      filter_upwards [hball.filter_mono nhdsWithin_le_nhds, hs] with t h1 h2
      simpa [not_lt.2 h2.le] using key t h1 (sub_ne_zero.1 h2.ne)
  · refine ⟨0, 0, sect_flat ?_⟩
    filter_upwards [hball, hcont.eventually (lt_mem_nhds h)] with t h1 h2
    simpa [h2] using key t h1 h2.ne'

/-! ### Vanishing -/

theorem Sect.eventually {g : ℂ → ℝ} {c : ℝ} (h : Sect g c 0 0) :
    ∀ᶠ t : ℝ in 𝓝 c, Tendsto g (𝓝[QuantumZipper.H] (t : ℂ)) (𝓝 0) := by
  have h0 : Tendsto g (𝓝[QuantumZipper.H] (c : ℂ)) (𝓝 0) := by simpa using h.1
  have h1 := h.2.1
  have h2 := h.2.2
  simp only [zero_mul, add_zero] at h2
  rw [eventually_nhdsWithin_iff] at h1 h2
  filter_upwards [h1, h2] with t h3 h4
  rcases lt_trichotomy t c with h' | rfl | h'
  · exact h4 h'
  · exact h0
  · exact h3 h'

/-- A path to `c` that is not tangential, along which the function is small. -/
def SmallPath (g : ℂ → ℝ) (c : ℝ) : Prop :=
  ∃ (L : Filter ℝ) (p : ℝ → ℂ) (θ : ℝ), L.NeBot ∧ θ ∈ Ioo 0 π ∧
    Tendsto p L (𝓝[QuantumZipper.H] (c : ℂ)) ∧ Tendsto (fun u => arg (p u - c)) L (𝓝 θ) ∧
      Tendsto (fun u => g (p u)) L (𝓝 0)

theorem Sect.path {g : ℂ → ℝ} {c J k : ℝ} (h : Sect g c J k) (hp : SmallPath g c) :
    ∃ θ ∈ Ioo 0 π, k + J * θ = 0 := by
  obtain ⟨L, p, θ, hL, hθ, h1, h2, h3⟩ := hp
  refine ⟨θ, hθ, ?_⟩
  have h4 := (h.1.comp h1).add (h2.const_mul J)
  refine tendsto_nhds_unique h4 (h3.congr fun n => ?_)
  simp

instance neBot_half (x : ℝ) : (𝓝[QuantumZipper.H] (x : ℂ)).NeBot := N4_1Gap.neBot_real x

theorem Sect.vanish_right {g : ℂ → ℝ} {c J k : ℝ} (h : Sect g c J k) (hp : SmallPath g c)
    (hr : ∃ᶠ t : ℝ in 𝓝[>] c, Tendsto g (𝓝[QuantumZipper.H] (t : ℂ)) (𝓝 0)) :
    ∀ᶠ t : ℝ in 𝓝 c, Tendsto g (𝓝[QuantumZipper.H] (t : ℂ)) (𝓝 0) := by
  obtain ⟨t, h1, h2⟩ := (hr.and_eventually h.2.1).exists
  have hk : k = 0 := tendsto_nhds_unique h2 h1
  obtain ⟨θ, hθ, h3⟩ := h.path hp
  have hJ : J = 0 := by
    rw [hk, zero_add] at h3
    exact (mul_eq_zero.1 h3).resolve_right hθ.1.ne'
  subst hk hJ
  exact h.eventually

theorem Sect.vanish_left {g : ℂ → ℝ} {c J k : ℝ} (h : Sect g c J k) (hp : SmallPath g c)
    (hr : ∃ᶠ t : ℝ in 𝓝[<] c, Tendsto g (𝓝[QuantumZipper.H] (t : ℂ)) (𝓝 0)) :
    ∀ᶠ t : ℝ in 𝓝 c, Tendsto g (𝓝[QuantumZipper.H] (t : ℂ)) (𝓝 0) := by
  obtain ⟨t, h1, h2⟩ := (hr.and_eventually h.2.2).exists
  have hk : k + J * π = 0 := tendsto_nhds_unique h2 h1
  obtain ⟨θ, hθ, h3⟩ := h.path hp
  have hJ : J = 0 := by
    have h4 : J * (π - θ) = 0 := by linarith
    exact (mul_eq_zero.1 h4).resolve_right (sub_pos.2 hθ.2).ne'
  subst hJ
  rw [zero_mul, add_zero] at hk
  subst hk
  exact h.eventually

end IGBlueprint.Lib.N4_1Field
