import IGBlueprint.Lib.N24_3FinWin
import MoT.S06O2A
import MoT.Anc8Def

/-!
# Piece 8g, part A: the strip with its two ends

`mob a b`: the conformal map of the strip onto the unit disk with the ends `-∞ ↦ a`, `+∞ ↦ b`, as an explicit formula in the two points of
the circle; it is a homeomorphism of the closed strip onto the closed disk without `a`, `b`.
`translate_of_auto`: a conformal bijection of the strip which keeps both ends is a horizontal translation.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
open Set Filter Topology Metric IGBlueprint
open scoped Real ComplexConjugate

namespace MoT.S08G
open Anc8

theorem mem_S {z : ℂ} : z ∈ S ↔ 0 < z.im ∧ z.im < π := S06O2.mem_strip

theorem isOpen_S : IsOpen S := quantumStrip.isOpen

/-- The closed strip. -/
def Sb : Set ℂ := {z | 0 ≤ z.im ∧ z.im ≤ π}

theorem S_sub : S ⊆ Sb := fun _ hz => ⟨(mem_S.1 hz).1.le, (mem_S.1 hz).2.le⟩

theorem add_mem_S {z : ℂ} (c : ℝ) : z + c ∈ S ↔ z ∈ S := by simp [mem_S]

theorem tendsto_re_neg : Tendsto Complex.re endNeg atBot := tendsto_comap.mono_left inf_le_left
theorem tendsto_re_pos : Tendsto Complex.re endPos atTop := tendsto_comap.mono_left inf_le_left
theorem mem_endNeg : S ∈ endNeg := mem_inf_of_right (mem_principal_self S)
theorem mem_endPos : S ∈ endPos := mem_inf_of_right (mem_principal_self S)

theorem tendsto_endPos {X : Type*} {l : Filter X} {f : X → ℂ} :
    Tendsto f l endPos ↔ Tendsto (fun x => (f x).re) l atTop ∧ ∀ᶠ x in l, f x ∈ S := by
  rw [endPos, tendsto_inf, tendsto_comap_iff, tendsto_principal]; rfl

theorem tendsto_endNeg {X : Type*} {l : Filter X} {f : X → ℂ} :
    Tendsto f l endNeg ↔ Tendsto (fun x => (f x).re) l atBot ∧ ∀ᶠ x in l, f x ∈ S := by
  rw [endNeg, tendsto_inf, tendsto_comap_iff, tendsto_principal]; rfl

/-! ### Exponential and logarithm -/

theorem exp_mem_H {z : ℂ} (hz : z ∈ S) : 0 < (Complex.exp z).im := by
  rw [Complex.exp_im]; exact mul_pos (Real.exp_pos _) (Real.sin_pos_of_pos_of_lt_pi (mem_S.1 hz).1 (mem_S.1 hz).2)

theorem exp_im_nonneg {z : ℂ} (hz : z ∈ Sb) : 0 ≤ (Complex.exp z).im := by
  rw [Complex.exp_im]; exact mul_nonneg (Real.exp_pos _).le (Real.sin_nonneg_of_nonneg_of_le_pi hz.1 hz.2)

theorem log_exp_Sb {z : ℂ} (hz : z ∈ Sb) : Complex.log (Complex.exp z) = z :=
  Complex.log_exp (by linarith [hz.1, Real.pi_pos]) hz.2

theorem log_mem_S {w : ℂ} (hw : 0 < w.im) : Complex.log w ∈ S := by
  rw [mem_S, Complex.log_im]
  refine ⟨lt_of_le_of_ne (Complex.arg_nonneg_iff.2 hw.le) fun h => ?_, lt_of_le_of_ne (Complex.arg_le_pi w) fun h => ?_⟩
  · exact hw.ne' (Complex.arg_eq_zero_iff.1 h.symm).2
  · exact hw.ne' (Complex.arg_eq_pi_iff.1 h).2

theorem log_mem_Sb {w : ℂ} (hw : 0 ≤ w.im) : Complex.log w ∈ Sb := by
  rw [Sb, mem_ofPred_eq, Complex.log_im]
  exact ⟨Complex.arg_nonneg_iff.2 hw, Complex.arg_le_pi w⟩

theorem exp_neg_tendsto : Tendsto Complex.exp endNeg (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  simp only [Complex.norm_exp]
  exact Real.tendsto_exp_atBot.comp tendsto_re_neg

theorem exp_pos_tendsto : Tendsto (fun z => ‖Complex.exp z‖) endPos atTop := by
  simp only [Complex.norm_exp]
  exact Real.tendsto_exp_atTop.comp tendsto_re_pos

theorem log_zero_tendsto {X : Type*} {l : Filter X} {f : X → ℂ} (hf : Tendsto f l (𝓝 0)) (hH : ∀ᶠ x in l, 0 < (f x).im) :
    Tendsto (fun x => Complex.log (f x)) l endNeg := by
  refine tendsto_endNeg.2 ⟨?_, hH.mono fun x hx => log_mem_S hx⟩
  simp only [Complex.log_re]
  refine Real.tendsto_log_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.2 ⟨by simpa using hf.norm, hH.mono fun x hx => ?_⟩)
  exact norm_pos_iff.2 fun h => by rw [h] at hx; simp at hx

theorem log_top_tendsto {X : Type*} {l : Filter X} {f : X → ℂ} (hf : Tendsto (fun x => ‖f x‖) l atTop) (hH : ∀ᶠ x in l, 0 < (f x).im) :
    Tendsto (fun x => Complex.log (f x)) l endPos := by
  refine tendsto_endPos.2 ⟨?_, hH.mono fun x hx => log_mem_S hx⟩
  simp only [Complex.log_re]
  exact Real.tendsto_log_atTop.comp hf

/-! ### Automorphisms which keep the ends -/

/-- A real Möbius map of `ℍ` with the boundary values `0` at `0` and `∞` at `∞` is a dilation. -/
theorem mobius_scale {p q r s : ℝ} {g : ℂ → ℂ} (h : 0 < p * s - q * r) (hg : ∀ w ∈ H, g w = QuantumZipper.CA.realMobius p q r s w)
    (h0 : Tendsto g (𝓝[H] 0) (𝓝 0)) (h1 : Tendsto (fun w => ‖g w‖) (Bornology.cobounded ℂ ⊓ 𝓟 H) atTop) :
    ∃ μ : ℝ, 0 < μ ∧ ∀ w ∈ H, g w = μ * w := by
  have hden : ∀ w ∈ H, (r : ℂ) * w + s ≠ 0 := fun w hw => QuantumZipper.CA.realMobius_denom_ne_zero h hw
  have key : ∀ w ∈ H, ((r : ℂ) * w + s) * g w = p * w + q := fun w hw => by
    rw [hg w hw, QuantumZipper.CA.realMobius, mul_div_cancel₀ _ (hden w hw)]
  -- the path `i t`
  have hT : ∀ t : ℝ, 0 < t → (t : ℂ) * Complex.I ∈ H := fun t ht => show 0 < ((t : ℂ) * Complex.I).im by simpa using ht
  have t0 : Tendsto (fun t : ℝ => (t : ℂ) * Complex.I) (𝓝[>] 0) (𝓝[H] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, by filter_upwards [self_mem_nhdsWithin] with t ht using hT t ht⟩
    have : Continuous fun t : ℝ => (t : ℂ) * Complex.I := by fun_prop
    simpa using (this.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  have t1 : Tendsto (fun t : ℝ => (t : ℂ) * Complex.I) atTop (Bornology.cobounded ℂ ⊓ 𝓟 H) := by
    refine tendsto_inf.2 ⟨tendsto_norm_atTop_iff_cobounded.1 ?_, tendsto_principal.2 ?_⟩
    · refine tendsto_id.congr' ?_
      filter_upwards [eventually_gt_atTop 0] with t ht
      simp [abs_of_pos ht]
    · filter_upwards [eventually_gt_atTop 0] with t ht using hT t ht
  have hq : q = 0 := by
    have e1 : Tendsto (fun t : ℝ => ((r : ℂ) * (t * Complex.I) + s) * g (t * Complex.I)) (𝓝[>] 0) (𝓝 ((r * 0 + s) * 0)) :=
      ((tendsto_const_nhds.mul (t0.mono_right nhdsWithin_le_nhds)).add tendsto_const_nhds).mul (h0.comp t0)
    have e2 : Tendsto (fun t : ℝ => (p : ℂ) * (t * Complex.I) + q) (𝓝[>] 0) (𝓝 (p * 0 + q)) :=
      (tendsto_const_nhds.mul (t0.mono_right nhdsWithin_le_nhds)).add tendsto_const_nhds
    have e3 := tendsto_nhds_unique (e1.congr' (by filter_upwards [self_mem_nhdsWithin] with t ht using key _ (hT t ht))) e2
    simp only [mul_zero, zero_add] at e3
    exact_mod_cast e3.symm
  subst hq
  have hr : r = 0 := by
    by_contra hr
    have e0 : Tendsto (fun t : ℝ => ((t : ℂ) * Complex.I)⁻¹) atTop (𝓝 0) :=
      tendsto_inv₀_cobounded.comp (t1.mono_right inf_le_left)
    have e1 : Tendsto (fun t : ℝ => (p : ℂ) / (r + s * ((t : ℂ) * Complex.I)⁻¹)) atTop (𝓝 (p / (r + s * 0))) :=
      tendsto_const_nhds.div (tendsto_const_nhds.add (tendsto_const_nhds.mul e0)) (by simpa using hr)
    refine not_tendsto_nhds_of_tendsto_atTop (h1.comp t1) ‖(p : ℂ) / (r + s * 0)‖ (e1.norm.congr' ?_)
    filter_upwards [eventually_gt_atTop 0] with t ht
    have hw := hT t ht
    have hw0 : (t : ℂ) * Complex.I ≠ 0 := by simpa using ht.ne'
    have h2 := key _ hw
    have h3 : g ((t : ℂ) * Complex.I) = p * ((t : ℂ) * Complex.I) / (r * ((t : ℂ) * Complex.I) + s) := by
      rw [eq_div_iff (hden _ hw), mul_comm, h2]; simp
    show ‖_‖ = ‖_‖
    rw [h3]
    congr 1
    have h4 := hden _ hw
    have h5 : (r : ℂ) + s * ((t : ℂ) * Complex.I)⁻¹ = (r * ((t : ℂ) * Complex.I) + s) / ((t : ℂ) * Complex.I) := by
      rw [add_div, mul_div_cancel_right₀ _ hw0, div_eq_mul_inv (s : ℂ)]
    rw [h5, div_div_eq_mul_div]
  subst hr
  have hps : 0 < p * s := by simpa using h
  have hs : s ≠ 0 := fun h => by simp [h] at hps
  refine ⟨p / s, ?_, fun w hw => ?_⟩
  · have : p / s = p * s / (s * s) := by field_simp
    rw [this]; exact div_pos hps (mul_self_pos.2 hs)
  · have h2 := key w hw
    have hs' : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hs
    push_cast
    field_simp
    simpa [mul_comm] using h2

/-- **A conformal bijection of the strip which keeps both ends is a translation.** -/
theorem translate_of_auto {τ : ℂ → ℂ} (hd : DifferentiableOn ℂ τ S) (hb : BijOn τ S S) (h0 : Tendsto τ endNeg endNeg)
    (h1 : Tendsto τ endPos endPos) : ∃ c : ℝ, ∀ z ∈ S, τ z = z + c := by
  set g : ℂ → ℂ := fun w => Complex.exp (τ (Complex.log w)) with hg
  have hlog : ∀ w ∈ H, Complex.log w ∈ S := fun w hw => log_mem_S hw
  have hne : ∀ w ∈ H, w ≠ 0 := fun w hw h => by rw [h] at hw; exact lt_irrefl _ (show (0 : ℝ) < (0 : ℂ).im from hw)
  have hgd : DifferentiableOn ℂ g H := by
    refine DifferentiableOn.cexp (hd.comp (fun w hw => ?_) hlog)
    exact (Complex.differentiableAt_log (Or.inr (ne_of_gt (show 0 < w.im from hw)))).differentiableWithinAt
  have hgb : BijOn g H H := by
    refine ⟨fun w hw => exp_mem_H (hb.mapsTo (hlog w hw)), fun w hw w' hw' h => ?_, fun w hw => ?_⟩
    · have h2 := congrArg Complex.log h
      simp only [hg] at h2
      rw [log_exp_Sb (S_sub (hb.mapsTo (hlog w hw))), log_exp_Sb (S_sub (hb.mapsTo (hlog w' hw')))] at h2
      have h3 := congrArg Complex.exp (hb.injOn (hlog w hw) (hlog w' hw') h2)
      rwa [Complex.exp_log (hne w hw), Complex.exp_log (hne w' hw')] at h3
    · obtain ⟨z, hz, he⟩ := hb.surjOn (hlog w hw)
      refine ⟨Complex.exp z, exp_mem_H hz, ?_⟩
      simp only [hg]
      rw [log_exp_Sb (S_sub hz), he, Complex.exp_log (hne w hw)]
  obtain ⟨p, q, r, s, hdet, he⟩ := QuantumZipper.CA.exists_realMobius_of_bijOn_H hgd hgb
  have l0 : Tendsto g (𝓝[H] 0) (𝓝 0) := exp_neg_tendsto.comp (h0.comp
    (log_zero_tendsto (f := id) (tendsto_id.mono_left nhdsWithin_le_nhds) (by filter_upwards [self_mem_nhdsWithin] with w hw using hw)))
  have l1 : Tendsto (fun w => ‖g w‖) (Bornology.cobounded ℂ ⊓ 𝓟 H) atTop := exp_pos_tendsto.comp (h1.comp
    (log_top_tendsto (f := id) (tendsto_norm_cobounded_atTop.mono_left inf_le_left)
      (mem_inf_of_right (mem_principal_self H))))
  obtain ⟨μ, hμ, hs⟩ := mobius_scale hdet he l0 l1
  refine ⟨Real.log μ, fun z hz => ?_⟩
  have h2 : Complex.exp (τ z) = Complex.exp (z + Real.log μ) := by
    have h3 := hs _ (show Complex.exp z ∈ H from exp_mem_H hz)
    simp only [hg] at h3
    rw [log_exp_Sb (S_sub hz)] at h3
    rw [h3, Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log hμ, mul_comm]
  have h4 := congrArg Complex.log h2
  rwa [log_exp_Sb (S_sub (hb.mapsTo hz)), log_exp_Sb (S_sub ((add_mem_S _).2 hz))] at h4

/-- **Two charts of one domain with the same ends differ by a translation.** `g` is an inverse of `f₁`. -/
theorem translate_of_charts {f₁ f₂ g : ℂ → ℂ} {X : Set ℂ} {A B : Filter ℂ} (d₁ : DifferentiableOn ℂ f₁ S) (b₁ : BijOn f₁ S X)
    (d₂ : DifferentiableOn ℂ f₂ S) (b₂ : BijOn f₂ S X) (hg : ∀ y ∈ X, g y ∈ S ∧ f₁ (g y) = y)
    (g0 : Tendsto g (A ⊓ 𝓟 X) endNeg) (g1 : Tendsto g (B ⊓ 𝓟 X) endPos)
    (h0 : Tendsto f₂ endNeg A) (h1 : Tendsto f₂ endPos B) : ∃ c : ℝ, ∀ z ∈ S, f₂ z = f₁ (z + c) := by
  have hX : f₁ '' S = X := b₁.image_eq
  have hgd : DifferentiableOn ℂ g X := by
    have h2 := SmallGammaGeodesics.CC.differentiableOn_leftInv isOpen_S d₁ b₁.injOn (ψ := g) fun z hz =>
      b₁.injOn (hg _ (b₁.mapsTo hz)).1 hz (hg _ (b₁.mapsTo hz)).2
    rwa [hX] at h2
  obtain ⟨c, hc⟩ := translate_of_auto (τ := g ∘ f₂) (hgd.comp d₂ b₂.mapsTo)
    ⟨fun z hz => (hg _ (b₂.mapsTo hz)).1, fun z hz z' hz' h => b₂.injOn hz hz' (by
      rw [← (hg _ (b₂.mapsTo hz)).2, ← (hg _ (b₂.mapsTo hz')).2]; exact congrArg f₁ h), fun z hz => by
      obtain ⟨z', hz', he⟩ := b₂.surjOn (b₁.mapsTo hz)
      exact ⟨z', hz', b₁.injOn (hg _ (b₂.mapsTo hz')).1 hz (by rw [(hg _ (b₂.mapsTo hz')).2, he])⟩⟩
    (g0.comp (tendsto_inf.2 ⟨h0, tendsto_principal.2 (by filter_upwards [mem_endNeg] with z hz using b₂.mapsTo hz)⟩))
    (g1.comp (tendsto_inf.2 ⟨h1, tendsto_principal.2 (by filter_upwards [mem_endPos] with z hz using b₂.mapsTo hz)⟩))
  exact ⟨c, fun z hz => by rw [← hc z hz, Function.comp_apply, (hg _ (b₂.mapsTo hz)).2]⟩

/-! ### The disk with two marked points of the circle -/

/-- The point `β` of the upper half of the circle with `β² = a / b`. -/
def root (a b : ℂ) : ℂ := Complex.exp (((Complex.arg (-(a / b)) + π) / 2 : ℝ) * Complex.I)

/-- The conformal map of the strip onto the disk with `-∞ ↦ a`, `+∞ ↦ b`. -/
def mob (a b z : ℂ) : ℂ := b * (Complex.exp z - root a b) / (Complex.exp z - conj (root a b))

/-- Its inverse. -/
def bom (a b w : ℂ) : ℂ := Complex.log ((conj (root a b) * w - root a b * b) / (w - b))

theorem measurable_mob : Measurable fun p : (ℂ × ℂ) × ℂ => mob p.1.1 p.1.2 p.2 := by
  unfold mob root
  fun_prop

section Marks
variable {a b : ℂ} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hab : a ≠ b)

theorem norm_root (a b : ℂ) : ‖root a b‖ = 1 := by unfold root; exact Complex.norm_exp_ofReal_mul_I _

include ha hb in
theorem root_sq : b * root a b ^ 2 = a := by
  have hb0 : b ≠ 0 := fun h => by simp [h] at hb
  have h1 : ‖-(a / b)‖ = 1 := by rw [norm_neg, norm_div, ha, hb, div_one]
  have h2 : root a b ^ 2 = a / b := by
    unfold root
    rw [← Complex.exp_nat_mul, show ((2 : ℕ) : ℂ) * ((((Complex.arg (-(a / b)) + π) / 2 : ℝ) : ℂ) * Complex.I) =
      Complex.arg (-(a / b)) * Complex.I + π * Complex.I by push_cast; ring, Complex.exp_add, Complex.exp_pi_mul_I]
    have h3 := Complex.norm_mul_exp_arg_mul_I (-(a / b))
    rw [h1, Complex.ofReal_one, one_mul] at h3
    rw [h3]; ring
  rw [h2]; field_simp

include hb hab ha in
theorem root_im : 0 < (root a b).im := by
  have h2 : Complex.arg (-(a / b)) ≠ π := fun h => by
    have h1 := root_sq ha hb
    have h3 : root a b = -1 := by
      unfold root
      rw [h, show (((π + π) / 2 : ℝ) : ℂ) = π by push_cast; ring, Complex.exp_pi_mul_I]
    rw [h3] at h1
    exact hab (by simpa using h1.symm)
  unfold root
  rw [Complex.exp_ofReal_mul_I_im]
  have h1 := Complex.neg_pi_lt_arg (-(a / b))
  have h3 := lt_of_le_of_ne (Complex.arg_le_pi (-(a / b))) h2
  exact Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)

theorem normSq_sub_conj (x β : ℂ) : ‖x - conj β‖ ^ 2 - ‖x - β‖ ^ 2 = 4 * x.im * β.im := by
  rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
  simp; ring

include ha hb hab

theorem den_ne {x : ℂ} (hx : 0 ≤ x.im) : x - conj (root a b) ≠ 0 := fun h => by
  have h1 := root_im ha hb hab
  have h2 := congrArg Complex.im h
  simp at h2
  linarith

theorem root_conj_ne : conj (root a b) - root a b ≠ 0 := fun h => by
  have h1 := root_im ha hb hab
  have h2 := congrArg Complex.im h
  simp at h2
  linarith

theorem norm_mob_lt {z : ℂ} (hz : 0 < (Complex.exp z).im) : ‖mob a b z‖ < 1 := by
  have h1 := normSq_sub_conj (Complex.exp z) (root a b)
  have h2 := norm_pos_iff.2 (den_ne ha hb hab hz.le)
  have h3 : 0 < 4 * (Complex.exp z).im * (root a b).im := by have := root_im ha hb hab; positivity
  rw [mob, norm_div, norm_mul, hb, one_mul, div_lt_one h2]
  exact lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) (by linarith)

theorem norm_mob_eq {z : ℂ} (hz : (Complex.exp z).im = 0) : ‖mob a b z‖ = 1 := by
  have h1 := normSq_sub_conj (Complex.exp z) (root a b)
  have h2 := norm_pos_iff.2 (den_ne ha hb hab hz.ge)
  rw [hz, mul_zero, zero_mul, sub_eq_zero] at h1
  rw [mob, norm_div, norm_mul, hb, one_mul, (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 h1.symm, div_self h2.ne']

theorem bom_mob {z : ℂ} (hz : z ∈ Sb) : bom a b (mob a b z) = z := by
  have h1 := den_ne ha hb hab (exp_im_nonneg hz)
  have h2 := root_conj_ne ha hb hab
  have hb0 : b ≠ 0 := fun h => by simp [h] at hb
  have h3 : mob a b z - b = b * (conj (root a b) - root a b) / (Complex.exp z - conj (root a b)) := by
    rw [mob]; field_simp; ring
  have h4 : conj (root a b) * mob a b z - root a b * b =
      Complex.exp z * (b * (conj (root a b) - root a b) / (Complex.exp z - conj (root a b))) := by
    rw [mob]; field_simp; ring
  rw [bom, h4, h3, mul_div_cancel_right₀ _ (div_ne_zero (mul_ne_zero hb0 h2) h1), log_exp_Sb hz]

theorem conj_root_mul : conj (root a b) * a = root a b * b := by
  have h1 : conj (root a b) * root a b = 1 := by
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_root]; simp
  have h2 := root_sq ha hb
  linear_combination root a b * b * h1 - conj (root a b) * h2

/-- The inverse of `mob` before the logarithm. -/
theorem quot_spec {w : ℂ} (hwb : w ≠ b) (hwa : w ≠ a) : (conj (root a b) * w - root a b * b) / (w - b) ≠ 0 ∧
    ‖w‖ * ‖(conj (root a b) * w - root a b * b) / (w - b) - conj (root a b)‖ =
      ‖(conj (root a b) * w - root a b * b) / (w - b) - root a b‖ ∧
    b * ((conj (root a b) * w - root a b * b) / (w - b) - root a b) = w * ((conj (root a b) * w - root a b * b) / (w - b) - conj (root a b)) := by
  have h2 := root_conj_ne ha hb hab
  have h0 : w - b ≠ 0 := sub_ne_zero.2 hwb
  have h3 : conj (root a b) ≠ 0 := by
    rw [Ne, ← norm_eq_zero, RCLike.norm_conj, norm_root]; exact one_ne_zero
  have e : b * ((conj (root a b) * w - root a b * b) / (w - b) - root a b) =
      w * ((conj (root a b) * w - root a b * b) / (w - b) - conj (root a b)) := by
    field_simp; ring
  refine ⟨div_ne_zero (fun h => hwa ?_) h0, ?_, e⟩
  · rw [← conj_root_mul ha hb hab, ← mul_sub, mul_eq_zero] at h
    exact sub_eq_zero.1 (h.resolve_left h3)
  · rw [← norm_mul, ← e, norm_mul, hb, one_mul]

theorem quot_im {w : ℂ} (hw : ‖w‖ ≤ 1) (hwb : w ≠ b) (hwa : w ≠ a) :
    0 ≤ ((conj (root a b) * w - root a b * b) / (w - b)).im := by
  obtain ⟨-, h1, -⟩ := quot_spec ha hb hab hwb hwa
  set x := (conj (root a b) * w - root a b * b) / (w - b)
  have h2 := normSq_sub_conj x (root a b)
  have h3 := root_im ha hb hab
  have h4 : ‖x - root a b‖ ≤ ‖x - conj (root a b)‖ := h1 ▸ mul_le_of_le_one_left (norm_nonneg _) hw
  have h5 := pow_le_pow_left₀ (norm_nonneg _) h4 2
  by_contra! h6
  nlinarith [mul_neg_of_neg_of_pos h6 h3]

theorem mob_bom {w : ℂ} (hw : ‖w‖ ≤ 1) (hwb : w ≠ b) (hwa : w ≠ a) : mob a b (bom a b w) = w ∧ bom a b w ∈ Sb := by
  obtain ⟨h0, -, h1⟩ := quot_spec ha hb hab hwb hwa
  have h2 := quot_im ha hb hab hw hwb hwa
  refine ⟨?_, log_mem_Sb h2⟩
  rw [mob, bom, Complex.exp_log h0, h1, mul_div_cancel_right₀ _ (den_ne ha hb hab h2)]

theorem quot_im_pos {w : ℂ} (hw : ‖w‖ < 1) : 0 < ((conj (root a b) * w - root a b * b) / (w - b)).im := by
  have hwb : w ≠ b := fun h => by rw [h, hb] at hw; exact lt_irrefl _ hw
  have hwa : w ≠ a := fun h => by rw [h, ha] at hw; exact lt_irrefl _ hw
  refine lt_of_le_of_ne (quot_im ha hb hab hw.le hwb hwa) fun h => ?_
  obtain ⟨h0, -, h1⟩ := quot_spec ha hb hab hwb hwa
  have h2 := norm_mob_eq ha hb hab (z := bom a b w) (by rw [bom, Complex.exp_log h0]; exact h.symm)
  rw [(mob_bom ha hb hab hw.le hwb hwa).1] at h2
  exact hw.ne h2

theorem bom_mem_S {w : ℂ} (hw : ‖w‖ < 1) : bom a b w ∈ S := log_mem_S (quot_im_pos ha hb hab hw)

theorem mob_bom_ball {w : ℂ} (hw : ‖w‖ < 1) : mob a b (bom a b w) = w :=
  (mob_bom ha hb hab hw.le (fun h => by rw [h, hb] at hw; exact lt_irrefl _ hw) fun h => by rw [h, ha] at hw; exact lt_irrefl _ hw).1

theorem mob_ne {z : ℂ} (hz : z ∈ Sb) : mob a b z ≠ a ∧ mob a b z ≠ b := by
  have h1 := den_ne ha hb hab (exp_im_nonneg hz)
  have hb0 : b ≠ 0 := fun h => by simp [h] at hb
  have h2 := conj_root_mul ha hb hab
  constructor <;> intro h <;> rw [mob, div_eq_iff h1] at h
  · exact mul_ne_zero (sub_ne_zero.2 hab) (Complex.exp_ne_zero z) (by linear_combination -h + h2)
  · exact mul_ne_zero hb0 (root_conj_ne ha hb hab) (by linear_combination h)

theorem mob_mem {z : ℂ} (hz : z ∈ Sb) : mob a b z ∈ closedBall (0 : ℂ) 1 := by
  rw [mem_closedBall_zero_iff]
  rcases (exp_im_nonneg hz).eq_or_lt with h | h
  · exact (norm_mob_eq ha hb hab h.symm).le
  · exact (norm_mob_lt ha hb hab h).le

theorem mob_bijOn : BijOn (mob a b) S (ball 0 1) :=
  ⟨fun z hz => mem_ball_zero_iff.2 (norm_mob_lt ha hb hab (exp_mem_H hz)),
    fun z hz z' hz' h => by rw [← bom_mob ha hb hab (S_sub hz), h, bom_mob ha hb hab (S_sub hz')],
    fun w hw => ⟨_, bom_mem_S ha hb hab (mem_ball_zero_iff.1 hw), mob_bom_ball ha hb hab (mem_ball_zero_iff.1 hw)⟩⟩

theorem mob_cont : ContinuousOn (mob a b) Sb := by
  unfold mob
  exact (by fun_prop : Continuous fun z => b * (Complex.exp z - root a b)).continuousOn.div (by fun_prop)
    fun z hz => den_ne ha hb hab (exp_im_nonneg hz)

theorem mob_diff : DifferentiableOn ℂ (mob a b) S := by
  unfold mob
  exact (by fun_prop : Differentiable ℂ fun z => b * (Complex.exp z - root a b)).differentiableOn.div (by fun_prop)
    fun z hz => den_ne ha hb hab (exp_im_nonneg (S_sub hz))

theorem mob_neg : Tendsto (mob a b) endNeg (𝓝 a) := by
  have h3 : conj (root a b) ≠ 0 := by
    rw [Ne, ← norm_eq_zero, RCLike.norm_conj, norm_root]; exact one_ne_zero
  have h := ((exp_neg_tendsto.sub_const (root a b)).const_mul b).div (exp_neg_tendsto.sub_const (conj (root a b))) (by simpa using h3)
  have e : b * (0 - root a b) / (0 - conj (root a b)) = a := by
    rw [zero_sub, zero_sub, mul_neg, neg_div_neg_eq, div_eq_iff h3, mul_comm a, conj_root_mul ha hb hab, mul_comm]
  rw [e] at h; exact h

theorem mob_pos : Tendsto (mob a b) endPos (𝓝 b) := by
  have h1 : Tendsto (fun z => (Complex.exp z - conj (root a b))⁻¹) endPos (𝓝 0) := by
    refine tendsto_inv₀_cobounded.comp ((tendsto_sub_const_cobounded _).comp (tendsto_norm_atTop_iff_cobounded.1 exp_pos_tendsto))
  have h2 : Tendsto (fun z => b + b * (conj (root a b) - root a b) * (Complex.exp z - conj (root a b))⁻¹) endPos (𝓝 (b + _ * 0)) :=
    tendsto_const_nhds.add (h1.const_mul _)
  rw [mul_zero, add_zero] at h2
  refine h2.congr' ?_
  filter_upwards [mem_endPos] with z hz
  have := den_ne ha hb hab (exp_im_nonneg (S_sub hz))
  rw [mob]; field_simp; ring

theorem bom_neg {X : Type*} {l : Filter X} {f : X → ℂ} (hf : Tendsto f l (𝓝 a)) (hD : ∀ᶠ x in l, ‖f x‖ < 1) :
    Tendsto (fun x => bom a b (f x)) l endNeg := by
  refine log_zero_tendsto ?_ (hD.mono fun x hx => quot_im_pos ha hb hab hx)
  have h := ((hf.const_mul (conj (root a b))).sub_const (root a b * b)).div (hf.sub_const b) (sub_ne_zero.2 hab)
  rwa [conj_root_mul ha hb hab, sub_self, zero_div] at h

theorem bom_pos {X : Type*} {l : Filter X} {f : X → ℂ} (hf : Tendsto f l (𝓝 b)) (hD : ∀ᶠ x in l, ‖f x‖ < 1) :
    Tendsto (fun x => bom a b (f x)) l endPos := by
  refine log_top_tendsto ?_ (hD.mono fun x hx => quot_im_pos ha hb hab hx)
  have hb0 : b ≠ 0 := fun h => by simp [h] at hb
  have h1 : Tendsto (fun x => ‖conj (root a b) * f x - root a b * b‖) l (𝓝 ‖conj (root a b) * b - root a b * b‖) :=
    ((hf.const_mul _).sub_const _).norm
  have h2 : Tendsto (fun x => ‖f x - b‖⁻¹) l atTop := by
    refine tendsto_inv_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.2 ⟨by simpa using (hf.sub_const b).norm, hD.mono fun x hx => ?_⟩)
    exact norm_pos_iff.2 (sub_ne_zero.2 fun h => by rw [h, hb] at hx; exact lt_irrefl _ hx)
  refine (h1.pos_mul_atTop (norm_pos_iff.2 ?_) h2).congr fun x => by rw [norm_div, div_eq_mul_inv]
  rw [← sub_mul]; exact mul_ne_zero (root_conj_ne ha hb hab) hb0

end Marks

end MoT.S08G
