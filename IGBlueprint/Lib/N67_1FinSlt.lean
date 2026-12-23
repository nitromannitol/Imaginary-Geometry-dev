import IGBlueprint.Lib.N67_1FinMob

/-!
# Node 67.1: a slit chart after a change of the point at infinity

`plate_mob`, `Slit.mob`: the new chart `mf c d q p f` of `N67_1FinMob` is a chart of a slit domain in the new plane.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Bornology
open scoped Real ComplexConjugate ComplexOrder

namespace IGBlueprint.Lib.N67_1Fin

open IGBlueprint.Lib.N59_1Fin
open IGBlueprint.Lib.N27_4Fin (Plate)
open IGBlueprint.Lib.N59_2Fin (isOpen_uh)
open QuantumZipper (Hbar)

variable {c d q p r : ℝ} {T T' : Set ℂ} {a : ℂ} {f : ℂ → ℂ} {θ : ℂ → ℝ}

theorem mf_of {z : ℂ} (h : z ≠ ((-p : ℝ) : ℂ)) : mf c d q p f z = jp c d q (f (np p z)) := by
  classical
  exact ite_eq_right h

theorem mf_pole : mf c d q p f ((-p : ℝ) : ℂ) = c := by
  classical
  exact ite_eq_left rfl

theorem jp_far (c d q : ℝ) : Tendsto (jp c d q) (cobounded ℂ) (𝓝 (c : ℂ)) := by
  have h1 : Tendsto (fun ζ : ℂ => ζ - q) (cobounded ℂ) (cobounded ℂ) := by
    refine tendsto_norm_atTop_iff_cobounded.1 (tendsto_atTop_mono (f := fun ζ : ℂ => ‖ζ‖ - ‖(q : ℂ)‖) (fun ζ => norm_sub_norm_le _ _) ?_)
    exact tendsto_atTop_add_const_right _ _ tendsto_norm_cobounded_atTop
  have h2 := ((tendsto_inv₀_cobounded.comp h1).const_mul (d : ℂ)).const_sub (c : ℂ)
  rw [mul_zero, sub_zero] at h2
  exact h2

theorem np_far (hp : p ≠ 0) : Tendsto (np p) (𝓝[≠] ((-p : ℝ) : ℂ)) (cobounded ℂ) := by
  have h1 : Tendsto (fun z : ℂ => z + p) (𝓝[≠] ((-p : ℝ) : ℂ)) (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have h2 : ContinuousAt (fun z : ℂ => z + p) ((-p : ℝ) : ℂ) := by fun_prop
      have h3 := h2.tendsto.mono_left (nhdsWithin_le_nhds (s := {((-p : ℝ) : ℂ)}ᶜ))
      simpa using h3
    · filter_upwards [self_mem_nhdsWithin] with z hz using add_ne hz
  have h2 := tendsto_norm_cobounded_atTop.comp (tendsto_inv₀_nhdsNE_zero.comp h1)
  have h3 : Tendsto (fun z : ℂ => |p| ^ 2 * ‖(z + p)⁻¹‖ - |p|) (𝓝[≠] ((-p : ℝ) : ℂ)) atTop :=
    tendsto_atTop_add_const_right _ _ (h2.const_mul_atTop (by positivity))
  refine tendsto_norm_atTop_iff_cobounded.1 (tendsto_atTop_mono' _ ?_ h3)
  filter_upwards [self_mem_nhdsWithin] with z hz
  have h4 := np_sub (p := p) hz
  have h5 : ‖(p : ℂ) ^ 2 / (z + p)‖ = |p| ^ 2 * ‖(z + p)⁻¹‖ := by
    rw [div_eq_mul_inv, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs]
  have h6 : ‖np p z - p‖ ≤ ‖np p z‖ + ‖(p : ℂ)‖ := norm_sub_le _ _
  rw [h4, norm_neg, h5, Complex.norm_real, Real.norm_eq_abs] at h6
  linarith

theorem ev_ne (w : ℂ) : ∀ᶠ z : ℂ in cobounded ℂ, z ≠ w := by
  have h3 : ({w}ᶜ : Set ℂ) ∈ cobounded ℂ := (Bornology.isBounded_singleton (x := w)).compl
  filter_upwards [h3] with z hz using hz

theorem np_near (_hp : p ≠ 0) : Tendsto (np p) (cobounded ℂ) (𝓝 (p : ℂ)) := by
  have h1 := jp_far p (p ^ 2) (-p)
  refine h1.congr' ?_
  filter_upwards [ev_ne ((-p : ℝ) : ℂ)] with z hz
  have h3 := np_sub (p := p) hz
  have h4 : z - ((-p : ℝ) : ℂ) = z + p := by push_cast; ring
  unfold jp
  rw [h4]; push_cast; linear_combination -h3

/-- The limit of an argument at a real point. -/
theorem arg_lim {g : ℂ → ℂ} {x s w : ℝ} (hg : Tendsto g (𝓝[H] (x : ℂ)) (𝓝 (w : ℂ))) (hs : 0 < s * w) :
    Tendsto (fun z => -2 * Complex.arg (s * g z)) (𝓝[H] (x : ℂ)) (𝓝 0) := by
  have h1 : Tendsto (fun z => (s : ℂ) * g z) (𝓝[H] (x : ℂ)) (𝓝 ((s * w : ℝ) : ℂ)) := by push_cast; exact hg.const_mul _
  have h2 : ContinuousAt Complex.arg ((s * w : ℝ) : ℂ) := Complex.continuousAt_arg (Or.inl (by rwa [Complex.ofReal_re]))
  have h3 := (h2.tendsto.comp h1).const_mul (-2 : ℝ)
  rw [Complex.arg_ofReal_of_nonneg hs.le, mul_zero] at h3
  exact h3

/-- The limit of an argument at a negative real point, from one side. -/
theorem arg_lim' {g : ℂ → ℂ} {x s w : ℝ} (hg : Tendsto g (𝓝[H] (x : ℂ)) (𝓝 (w : ℂ))) (hs : s * w < 0) {e : ℝ} (he : e = 1 ∨ e = -1)
    (hi : ∀ z ∈ H, 0 < e * (s * (g z).im)) : Tendsto (fun z => -2 * Complex.arg (s * g z)) (𝓝[H] (x : ℂ)) (𝓝 (-2 * (e * π))) := by
  have h1 : Tendsto (fun z => (s : ℂ) * g z) (𝓝[H] (x : ℂ)) (𝓝 ((s * w : ℝ) : ℂ)) := by push_cast; exact hg.const_mul _
  refine Tendsto.const_mul (-2 : ℝ) ?_
  rcases he with rfl | rfl
  · rw [one_mul]
    have h2 := Complex.tendsto_arg_nhdsWithin_im_nonneg_of_re_neg_of_im_zero (z := ((s * w : ℝ) : ℂ)) (by rwa [Complex.ofReal_re]) (Complex.ofReal_im _)
    refine h2.comp (tendsto_nhdsWithin_iff.2 ⟨h1, ?_⟩)
    filter_upwards [self_mem_nhdsWithin] with z hz
    show 0 ≤ ((s : ℂ) * g z).im
    rw [Complex.im_ofReal_mul]; have := hi z hz; linarith
  · rw [neg_one_mul]
    have h2 := Complex.tendsto_arg_nhdsWithin_im_neg_of_re_neg_of_im_zero (z := ((s * w : ℝ) : ℂ)) (by rwa [Complex.ofReal_re]) (Complex.ofReal_im _)
    refine h2.comp (tendsto_nhdsWithin_iff.2 ⟨h1, ?_⟩)
    filter_upwards [self_mem_nhdsWithin] with z hz
    show ((s : ℂ) * g z).im < 0
    rw [Complex.im_ofReal_mul]; have := hi z hz; linarith

section
variable (h : Slit r T a f θ) (hq : f p = q) (hqT : (q : ℂ) ∉ T) (hp : p ≠ 0)
include h hq hqT hp

theorem out_ne {z : ℂ} (hz : z ∈ Hbar) (h1 : z ≠ ((-p : ℝ) : ℂ)) : f (np p z) ≠ q := fun h2 =>
  np_ne hp h1 (h.single (np_hbar hp hz) (real_mem p) (h2.trans hq.symm) (by rw [h2]; exact hqT))

theorem plate_mob (hd : 0 < d) : Plate (mf c d q p f) (ma q p f θ) := by
  have hH : ∀ {z : ℂ}, z ∈ H → z ≠ ((-p : ℝ) : ℂ) := fun hz => ne_real hz _
  have hdc : (d : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hd.ne'
  have hder : ∀ z ∈ H, HasDerivAt (mf c d q p f)
      ((d : ℂ) / (f (np p z) - q) ^ 2 * (deriv f (np p z) * (((p ^ 2 : ℝ) : ℂ) / (z + p) ^ 2))) z := by
    intro z hz
    have h1 := np_deriv (p := p) (hH hz)
    have h2 := (h.plate.hol.differentiableAt (isOpen_uh.mem_nhds (np_up hp hz))).hasDerivAt
    have h3 := jp_deriv (c := c) (d := d) (out_ne h hq hqT hp (H_sub hz) (hH hz))
    refine (h3.comp z (h2.comp z h1)).congr_of_eventuallyEq ?_
    filter_upwards [isOpen_uh.mem_nhds hz] with w hw using mf_of (hH hw)
  refine ⟨?_, fun z hz => (hder z hz).differentiableAt.differentiableWithinAt, ?_, ?_, ?_, ?_, ?_⟩
  · intro z hz
    by_cases h1 : z = ((-p : ℝ) : ℂ)
    · subst h1
      rw [← continuousWithinAt_sdiff_self]
      show Tendsto _ _ (𝓝 (mf c d q p f ((-p : ℝ) : ℂ)))
      rw [mf_pole]
      have h2 : Tendsto (np p) (𝓝[Hbar \ {((-p : ℝ) : ℂ)}] ((-p : ℝ) : ℂ)) (cobounded ℂ ⊓ 𝓟 Hbar) := by
        refine tendsto_inf.2 ⟨(np_far hp).mono_left (nhdsWithin_mono _ fun w hw => hw.2), tendsto_principal.2 ?_⟩
        filter_upwards [self_mem_nhdsWithin] with w hw using np_hbar hp hw.1
      have h3 := (jp_far c d q).comp (tendsto_norm_atTop_iff_cobounded.1 (h.plate.far.comp h2))
      refine h3.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with w hw using (mf_of hw.2).symm
    · have h2 : ContinuousWithinAt (fun w => jp c d q (f (np p w))) Hbar z := by
        have h3 : ContinuousWithinAt (fun w => f (np p w)) Hbar z :=
          (h.plate.cont _ (np_hbar hp hz)).comp (np_cont h1).continuousWithinAt fun w hw => np_hbar hp hw
        exact ContinuousAt.comp_continuousWithinAt (g := jp c d q) (jp_cont (out_ne h hq hqT hp hz h1)) h3
      refine h2.congr_of_eventuallyEq ?_ (mf_of h1)
      filter_upwards [nhdsWithin_le_nhds (isOpen_ne.mem_nhds h1)] with w hw using mf_of hw
  · intro z hz w hw he
    rw [mf_of (hH hz), mf_of (hH hw)] at he
    exact np_inj hp (hH hz) (hH hw) (h.plate.inj (np_up hp hz) (np_up hp hw)
      (jp_inj hd.ne' (out_ne h hq hqT hp (H_sub hz) (hH hz)) (out_ne h hq hqT hp (H_sub hw) (hH hw)) he))
  · intro z hz
    rw [mf_of (hH hz)]; exact jp_up hd (h.plate.up (np_up hp hz))
  · have h1 : Tendsto (np p) (cobounded ℂ ⊓ 𝓟 Hbar) (𝓝[Hbar] (p : ℂ)) := by
      refine tendsto_nhdsWithin_iff.2 ⟨(np_near hp).mono_left inf_le_left, ?_⟩
      exact mem_inf_of_right (mem_principal.2 fun w hw => np_hbar hp hw)
    have h2 := (h.plate.cont _ (real_mem p)).tendsto.comp h1
    rw [hq] at h2
    have h3 : ∀ᶠ z in cobounded ℂ ⊓ 𝓟 Hbar, z ∈ Hbar ∧ z ≠ ((-p : ℝ) : ℂ) := by
      have a1 : ∀ᶠ z in cobounded ℂ ⊓ 𝓟 Hbar, z ∈ Hbar := mem_inf_of_right (mem_principal_self _)
      have a2 : ∀ᶠ z in cobounded ℂ ⊓ 𝓟 Hbar, z ≠ ((-p : ℝ) : ℂ) := (ev_ne _).filter_mono inf_le_left
      exact a1.and a2
    have h4 : Tendsto (fun z => f (np p z) - q) (cobounded ℂ ⊓ 𝓟 Hbar) (𝓝[≠] 0) := by
      refine tendsto_nhdsWithin_iff.2 ⟨by simpa using h2.sub_const (q : ℂ), ?_⟩
      filter_upwards [h3] with z hz using sub_ne_zero.2 (out_ne h hq hqT hp hz.1 hz.2)
    have h5 := tendsto_norm_cobounded_atTop.comp (tendsto_inv₀_nhdsNE_zero.comp h4)
    refine tendsto_atTop_mono' _ ?_ (tendsto_atTop_add_const_right _ (-|c|) (h5.const_mul_atTop hd))
    filter_upwards [h3] with z hz
    rw [mf_of hz.2]
    have h6 : ‖(d : ℂ) / (f (np p z) - q)‖ ≤ ‖(c : ℂ)‖ + ‖jp c d q (f (np p z))‖ := by
      have : (d : ℂ) / (f (np p z) - q) = c - jp c d q (f (np p z)) := by unfold jp; ring
      rw [this]; exact norm_sub_le _ _
    rw [div_eq_mul_inv, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg hd.le, Real.norm_eq_abs] at h6
    show d * ‖(f (np p z) - q)⁻¹‖ + -|c| ≤ _
    linarith
  · have harg : ∀ {g : ℂ → ℂ} {s : ℝ}, s ≠ 0 → ContinuousOn g H → (∀ z ∈ H, (g z).im ≠ 0) →
        ContinuousOn (fun z => -2 * Complex.arg (s * g z)) H := by
      intro g s hs hg hi z hz
      have h1 : (s : ℂ) * g z ∈ Complex.slitPlane := Or.inr (by rw [Complex.im_ofReal_mul]; exact mul_ne_zero hs (hi z hz))
      have h2 : ContinuousWithinAt (fun z => (s : ℂ) * g z) H z := continuousWithinAt_const.mul (hg z hz)
      exact continuousWithinAt_const.mul (ContinuousAt.comp_continuousWithinAt (g := Complex.arg) (Complex.continuousAt_arg h1) h2)
    have hn : ContinuousOn (np p) H := fun z hz => (np_cont (hH hz)).continuousWithinAt
    have hm : MapsTo (np p) H H := fun z hz => np_up hp hz
    refine ((h.plate.lift.1.comp hn hm).add (harg hp ?_ ?_)).add (harg hp (by fun_prop) ?_)
    · exact continuousOn_const.sub ((h.plate.hol.continuousOn).comp hn hm)
    · intro z hz
      have h1 : 0 < (f (np p z)).im := h.plate.up (hm hz)
      rw [Complex.sub_im, Complex.ofReal_im]; linarith
    · intro z hz
      have h1 : 0 < z.im := hz
      rw [Complex.add_im, Complex.ofReal_im]; linarith
  · intro z hz
    rw [(hder z hz).deriv]
    have h1 := h.plate.lift.2 _ (np_up hp hz)
    have h2 := argOf_sq hd hp (sub_ne_zero.2 (out_ne h hq hqT hp (H_sub hz) (hH hz)).symm)
    have h3 := argOf_sq (e := p ^ 2) (by positivity) hp (add_ne (hH hz))
    have h4 := N4_5X.argOf_mul (N4_5X.argOf_mul h1 h2) h3
    have h5 : ((q : ℂ) - f (np p z)) ^ 2 = (f (np p z) - q) ^ 2 := by ring
    rw [h5] at h4
    unfold ma
    convert h4 using 1; ring

/-- The new values at real points. -/
theorem out_real {x : ℝ} (hx0 : x ≠ 0) (hx : x ≠ -p) (hr : 0 < p * (q - r)) (hf : f (np p x) ∉ T) :
    ∃ v : ℝ, f (np p x) = v ∧ v ≠ q ∧ v ≠ r ∧ 0 < x * ((v - r) / ((r - q) * (v - q))) ∧ (v - q) * (x + p) < 0 := by
  have he : x + p ≠ 0 := fun h1 => hx (by linarith)
  have hxC : (x : ℂ) ≠ ((-p : ℝ) : ℂ) := fun h1 => hx (Complex.ofReal_injective h1)
  have h0 := out_ne h hq hqT hp (real_mem x) hxC
  rw [np_real] at hf h0 ⊢
  set y : ℝ := p * x / (x + p) with hy
  obtain ⟨h1, h2, h3⟩ := h.free_real hf
  have h4 := real_of h2
  set v := (f y).re with hv
  have hvq : v ≠ q := fun h5 => h0 (by rw [h4, h5])
  have A1 : 0 < (v - r) * y := by
    rcases h1.lt_or_gt with h5 | h5
    · have := h3 .left (by show (0 : ℝ) < -1 * y; linarith)
      have h6 : (0 : ℝ) < -1 * (v - r) := this
      nlinarith
    · have := h3 .right (by show (0 : ℝ) < 1 * y; linarith)
      have h6 : (0 : ℝ) < 1 * (v - r) := this
      nlinarith
  have hyp : y - p = -(p ^ 2 / (x + p)) := by rw [hy]; field_simp; ring
  have hyp' : y ≠ p := fun h5 => by
    rw [h5, sub_self] at hyp
    have : p ^ 2 / (x + p) ≠ 0 := by positivity
    exact this (by linarith)
  have hpT : f p ∉ T := by rw [hq]; exact hqT
  have A2 : 0 < (v - q) * (y - p) := by
    rcases hyp'.lt_or_gt with h5 | h5
    · have h6 := free_mono h h5 hf hpT
      rw [hq, Complex.ofReal_re] at h6
      exact mul_pos_of_neg_of_neg (by linarith) (by linarith)
    · have h6 := free_mono h h5 hpT hf
      rw [hq, Complex.ofReal_re] at h6
      exact mul_pos (by linarith) (by linarith)
  have hvr : v ≠ r := fun h5 => by rw [h5, sub_self, zero_mul] at A1; exact lt_irrefl _ A1
  have hrq : r - q ≠ 0 := fun h5 => by rw [show q - r = 0 by linarith, mul_zero] at hr; exact lt_irrefl _ hr
  have he2 : 0 < (x + p) ^ 2 := by positivity
  have hp2 : 0 < p ^ 2 := by positivity
  have B1 : 0 < (v - r) * (p * x) * (x + p) := by
    have h5 : (v - r) * (p * x) * (x + p) = (v - r) * y * (x + p) ^ 2 := by rw [hy]; field_simp
    rw [h5]; exact mul_pos A1 he2
  have B2 : (v - q) * (x + p) < 0 := by
    have h5 : (v - q) * (x + p) * p ^ 2 = -((v - q) * (y - p) * (x + p) ^ 2) := by rw [hyp]; field_simp
    have h6 := mul_pos A2 he2
    by_contra hn
    have := mul_nonneg (not_lt.1 hn) hp2.le
    linarith
  refine ⟨v, h4, hvq, hvr, ?_, B2⟩
  have h7 : 0 < (r - q) ^ 2 * (v - q) ^ 2 := mul_pos (by positivity) (by have := sub_ne_zero.2 hvq; positivity)
  have h8 : x * ((v - r) / ((r - q) * (v - q))) = x * (v - r) * ((r - q) * (v - q)) / ((r - q) ^ 2 * (v - q) ^ 2) := by
    have := sub_ne_zero.2 hvq
    field_simp
  rw [h8]
  refine div_pos ?_ h7
  have h9 : 0 < (v - r) * (p * x) * (x + p) * (-((v - q) * (x + p))) * (p * (q - r)) := mul_pos (mul_pos B1 (by linarith)) hr
  have h10 : (v - r) * (p * x) * (x + p) * (-((v - q) * (x + p))) * (p * (q - r)) =
      x * (v - r) * ((r - q) * (v - q)) * (p ^ 2 * (x + p) ^ 2) := by ring
  rw [h10] at h9
  exact (mul_pos_iff_of_pos_right (mul_pos hp2 he2)).1 h9

theorem flat_out {x : ℝ} (hx0 : x ≠ 0) (hx : x ≠ -p) (hr : 0 < p * (q - r)) (hf : f (np p x) ∉ T) :
    Tendsto (ma q p f θ) (𝓝[H] (x : ℂ)) (𝓝 0) := by
  obtain ⟨v, h1, h2, h3, h4, h5⟩ := out_real h hq hqT hp hx0 hx hr hf
  have hxC : (x : ℂ) ≠ ((-p : ℝ) : ℂ) := fun h1 => hx (Complex.ofReal_injective h1)
  have he : x + p ≠ 0 := fun h1 => hx (by linarith)
  have hn : Tendsto (np p) (𝓝[H] (x : ℂ)) (𝓝[H] (np p x)) :=
    tendsto_nhdsWithin_iff.2 ⟨(np_cont hxC).tendsto.mono_left nhdsWithin_le_nhds, by
      filter_upwards [self_mem_nhdsWithin] with z hz using np_up hp hz⟩
  have hv : Tendsto (fun z => f (np p z)) (𝓝[H] (x : ℂ)) (𝓝 (v : ℂ)) := by
    rw [np_real] at hn h1
    have := (tendsto_real h.plate _).comp hn
    rwa [h1] at this
  have t1 : Tendsto (fun z => θ (np p z)) (𝓝[H] (x : ℂ)) (𝓝 0) := by
    rw [np_real] at hn hf
    exact (h.flat _ (h.free_real hf).1 hf).comp hn
  have t2 : Tendsto (fun z => (q : ℂ) - f (np p z)) (𝓝[H] (x : ℂ)) (𝓝 ((q - v : ℝ) : ℂ)) := by push_cast; exact hv.const_sub _
  have t3 : Tendsto (fun z : ℂ => z + p) (𝓝[H] (x : ℂ)) (𝓝 ((x + p : ℝ) : ℂ)) := by
    have h6 : ContinuousAt (fun z : ℂ => z + p) (x : ℂ) := by fun_prop
    push_cast; exact h6.tendsto.mono_left nhdsWithin_le_nhds
  have hp2 : 0 < p ^ 2 := by positivity
  have h6 : 0 < p * (q - v) * (p * (x + p)) := by
    have : p * (q - v) * (p * (x + p)) = p ^ 2 * -((v - q) * (x + p)) := by ring
    rw [this]; exact mul_pos hp2 (by linarith)
  have key : ∀ l₁ l₂ : ℝ, l₁ + l₂ = 0 → Tendsto (fun z => -2 * Complex.arg (p * ((q : ℂ) - f (np p z)))) (𝓝[H] (x : ℂ)) (𝓝 l₁) →
      Tendsto (fun z : ℂ => -2 * Complex.arg (p * (z + p))) (𝓝[H] (x : ℂ)) (𝓝 l₂) → Tendsto (ma q p f θ) (𝓝[H] (x : ℂ)) (𝓝 0) := by
    intro l₁ l₂ h7 h8 h9
    have := (t1.add h8).add h9
    rwa [zero_add, h7] at this
  rcases lt_or_gt_of_ne (mul_ne_zero hp he) with h7 | h7
  · have h8 : p * (q - v) < 0 := by
      by_contra hn; have := mul_nonneg_of_nonpos_of_nonpos (a := -(p * (q - v))) (b := p * (x + p)) (by linarith) h7.le; linarith
    have i1 : ∀ z ∈ H, ((q : ℂ) - f (np p z)).im = -(f (np p z)).im := fun z _ => by rw [Complex.sub_im, Complex.ofReal_im]; ring
    have i2 : ∀ z : ℂ, (z + p).im = z.im := fun z => by rw [Complex.add_im, Complex.ofReal_im]; ring
    have i3 : ∀ z ∈ H, 0 < (f (np p z)).im := fun z hz => h.plate.up (np_up hp hz)
    rcases hp.lt_or_gt with h9 | h9
    · refine key _ _ ?_ (arg_lim' t2 h8 (Or.inl rfl) fun z hz => ?_) (arg_lim' t3 h7 (Or.inr rfl) fun z hz => ?_)
      · ring
      · rw [i1 z hz]; have := i3 z hz; nlinarith
      · rw [i2 z]; have h10 : 0 < z.im := hz; nlinarith
    · refine key _ _ ?_ (arg_lim' t2 h8 (Or.inr rfl) fun z hz => ?_) (arg_lim' t3 h7 (Or.inl rfl) fun z hz => ?_)
      · ring
      · rw [i1 z hz]; have := i3 z hz; nlinarith
      · rw [i2 z]; have h10 : 0 < z.im := hz; nlinarith
  · have h8 : 0 < p * (q - v) := (mul_pos_iff_of_pos_right h7).1 h6
    exact key 0 0 (add_zero 0) (arg_lim t2 h8) (arg_lim t3 h7)

/-- **The new chart is a chart of a slit domain.** -/
theorem Slit.mob (hd : 0 < d) (hr : 0 < p * (q - r)) (hT' : IsClosed T') (hTT : ∀ ζ : ℂ, ζ ≠ q → (jp c d q ζ ∈ T' ↔ ζ ∈ T)) :
    Slit (c - d / (r - q)) T' (jp c d q a) (mf c d q p f) (ma q p f θ) := by
  have hpl := plate_mob (c := c) h hq hqT hp hd
  have h0 : (0 : ℂ) ≠ ((-p : ℝ) : ℂ) := fun h1 => hp (by
    have : (0 : ℝ) = -p := Complex.ofReal_injective (by rw [← h1, Complex.ofReal_zero])
    linarith)
  have hrq : r - q ≠ 0 := fun h5 => by rw [show q - r = 0 by linarith, mul_zero] at hr; exact lt_irrefl _ hr
  have hC : ∀ x : ℝ, x ≠ -p → (x : ℂ) ≠ ((-p : ℝ) : ℂ) := fun x hx h1 => hx (Complex.ofReal_injective h1)
  have hmem : ∀ x : ℝ, x ≠ -p → (mf c d q p f x ∈ T' ↔ f (np p x) ∈ T) := fun x hx => by
    rw [mf_of (hC x hx)]; exact hTT _ (out_ne h hq hqT hp (real_mem x) (hC x hx))
  have hval : ∀ x : ℝ, x ≠ 0 → mf c d q p f x ∉ T' → (mf c d q p f x).im = 0 ∧ 0 < x * ((mf c d q p f x).re - (c - d / (r - q))) := by
    intro x hx0 hx
    by_cases hxp : x = -p
    · subst hxp
      rw [mf_pole, Complex.ofReal_im, Complex.ofReal_re]
      refine ⟨rfl, ?_⟩
      have h1 : -p * (c - (c - d / (r - q))) = d * (p * (q - r)) / (r - q) ^ 2 := by field_simp; ring
      rw [h1]; positivity
    · obtain ⟨v, h1, h2, h3, h4, -⟩ := out_real h hq hqT hp hx0 hxp hr (fun h1 => hx ((hmem x hxp).2 h1))
      rw [mf_of (hC x hxp), h1, jp_real, Complex.ofReal_im, Complex.ofReal_re]
      refine ⟨rfl, ?_⟩
      have h5 := sub_ne_zero.2 h2
      have h6 : x * (c - d / (v - q) - (c - d / (r - q))) = d * (x * ((v - r) / ((r - q) * (v - q)))) := by field_simp; ring
      rw [h6]; exact mul_pos hd h4
  refine ⟨hpl, hT', fun z hz => ?_, ?_, ?_, fun s x hx => ?_, fun x hx0 hx => ?_⟩
  · rw [mf_of (ne_real hz _), hTT _ (out_ne h hq hqT hp (H_sub hz) (ne_real hz _))]
    exact h.disj _ (np_up hp hz)
  · rw [mf_of h0, np_zero, h.tip]
  · exact (hTT a fun h1 => hqT (h1 ▸ h.mem)).2 h.mem
  · refine (em _).imp_right fun h1 => ?_
    have hx0 : x ≠ 0 := fun h2 => by rw [h2] at hx; exact absurd (show (0 : ℝ) < s.sign * 0 from hx) (by simp)
    obtain ⟨h2, h3⟩ := hval x hx0 h1
    refine ⟨h2, ?_⟩
    have hx' : 0 < s.sign * x := hx
    cases s <;> simp only [Side.sign, neg_one_mul, one_mul] at hx' ⊢
    · have := neg_of_mul_pos_right h3 (by linarith); linarith
    · exact (mul_pos_iff_of_pos_left hx').1 h3
  · by_cases hxp : x = -p
    · subst hxp
      refine flat_near hpl hT' (fun y hy => ?_) hx fun y hy hyT => ?_
      · by_cases hy0 : y = 0
        · exact absurd ((hTT a fun h1 => hqT (h1 ▸ h.mem)).2 h.mem) (by
            rw [hy0, Complex.ofReal_zero, mf_of h0, np_zero, h.tip] at hy; exact hy)
        · exact (hval y hy0 hy).1
      · have hy0 : y ≠ 0 := fun hy0 => hyT (by
          rw [hy0, Complex.ofReal_zero, mf_of h0, np_zero, h.tip]; exact (hTT a fun h1 => hqT (h1 ▸ h.mem)).2 h.mem)
        exact flat_out h hq hqT hp hy0 hy hr fun h1 => hyT ((hmem y hy).2 h1)
    · exact flat_out h hq hqT hp hx0 hxp hr fun h1 => hx ((hmem x hxp).2 h1)

end

end IGBlueprint.Lib.N67_1Fin
