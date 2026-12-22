import IGBlueprint.Lenses

/-!
# Node 29.5: the half-plane chart of a disk and its divided-difference lift

A Möbius map carries the upper half-plane to the unit disk, with `0` and `∞` going to two
chosen points of the circle. The divided differences of a map which is continuous and injective
on the closed half-plane without `0`, and holomorphic inside, have a continuous symmetric
argument.
-/

open Set Filter Topology Complex Metric Bornology
open scoped Real

namespace IGBlueprint.Lib.N29_5

noncomputable section
open IGBlueprint

/-! ## The half-plane -/

theorem closure_H : closure H = {z : ℂ | 0 ≤ z.im} := by
  show closure {z : ℂ | 0 < z.im} = _
  exact Complex.closure_setOf_lt_im 0

theorem isOpen_H' : IsOpen H := isOpen_lt continuous_const Complex.continuous_im

theorem closure_half : closure half = insert pole (pt '' {z : ℂ | 0 ≤ z.im}) := by
  have hc : Continuous pt := OnePoint.continuous_coe
  refine Subset.antisymm (closure_minimal ?_ ?_) ?_
  · rintro _ ⟨z, hz, rfl⟩
    have hz' : (0 : ℝ) < z.im := hz
    exact Or.inr ⟨z, hz'.le, rfl⟩
  · refine isOpen_compl_iff.1 ?_
    have : (insert pole (pt '' {z : ℂ | 0 ≤ z.im}))ᶜ = pt '' {z : ℂ | z.im < 0} := by
      ext s
      induction s using OnePoint.rec with
      | infty =>
        refine ⟨fun h => (h (Or.inl rfl)).elim, ?_⟩
        rintro ⟨z, -, hz⟩
        exact (OnePoint.coe_ne_infty z hz).elim
      | coe w =>
        constructor
        · intro h
          refine ⟨w, show w.im < 0 from lt_of_not_ge fun hw => h (Or.inr ⟨w, hw, rfl⟩), rfl⟩
        · rintro ⟨z, hz, e⟩ (h | ⟨z', hz', e'⟩)
          · exact OnePoint.coe_ne_infty w h
          · have h1 : z = w := OnePoint.coe_injective e
            have h2 : z' = w := OnePoint.coe_injective e'
            rw [h1] at hz
            rw [h2] at hz'
            exact absurd (show w.im < 0 from hz) (not_lt.2 hz')
    rw [this]
    exact OnePoint.isOpen_image_coe.2 (isOpen_lt Complex.continuous_im continuous_const)
  · rintro s (rfl | ⟨z, hz, rfl⟩)
    · have h1 : Tendsto (fun n : ℕ => pt (((n : ℝ) + 1 : ℝ) * I)) atTop (𝓝 pole) := by
        refine OnePoint.tendsto_coe_infty.comp ?_
        rw [coclosedCompact_eq_cocompact, ← Metric.cobounded_eq_cocompact,
          ← tendsto_norm_atTop_iff_cobounded]
        refine tendsto_atTop_add_const_right atTop (1 : ℝ) tendsto_natCast_atTop_atTop
          |>.congr fun n => ?_
        rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_of_nonneg
          (by positivity)]
      refine mem_closure_of_tendsto h1 (Eventually.of_forall fun n => ?_)
      refine ⟨_, ?_, rfl⟩
      show (0 : ℝ) < ((((n : ℝ) + 1 : ℝ) : ℂ) * I).im
      rw [Complex.im_ofReal_mul, Complex.I_im, mul_one]
      positivity
    · have : z ∈ closure H := by rw [closure_H]; exact hz
      exact image_closure_subset_closure_image hc ⟨z, this, rfl⟩

/-! ## The Möbius map -/

/-- Half-plane to disk: `0 ↦ cis t`, `∞ ↦ cis (t + 2α)`, the positive reals go to the
counterclockwise arc between them. -/
def mob (t α : ℝ) (z : ℂ) : ℂ := (cis (t + 2 * α) * z + cis (t + α)) / (z + cis α)

theorem norm_cis (t : ℝ) : ‖cis t‖ = 1 := Complex.norm_exp_ofReal_mul_I t

theorem cis_add (s t : ℝ) : cis (s + t) = cis s * cis t := by
  unfold cis
  rw [← Complex.exp_add]
  push_cast
  ring_nf

theorem cis_im (t : ℝ) : (cis t).im = Real.sin t := Complex.exp_ofReal_mul_I_im t

theorem cis_ne_zero' (t : ℝ) : cis t ≠ 0 := Complex.exp_ne_zero _

variable {t α : ℝ}

theorem mob_den (hα : α ∈ Ioo 0 π) {z : ℂ} (hz : 0 ≤ z.im) : z + cis α ≠ 0 := by
  intro h
  have := congrArg Complex.im h
  rw [add_im, cis_im, zero_im] at this
  linarith [Real.sin_pos_of_pos_of_lt_pi hα.1 hα.2]

theorem cis_two_ne (hα : α ∈ Ioo 0 π) : cis (t + 2 * α) ≠ cis t := by
  intro h
  rw [cis_add] at h
  have h1 : cis (2 * α) = 1 := mul_left_cancel₀ (cis_ne_zero' t) (h.trans (mul_one _).symm)
  have h2 : cis (2 * α) = cis α * cis α := by rw [two_mul, cis_add]
  rw [h2] at h1
  rcases mul_self_eq_one_iff.1 h1 with h3 | h3 <;>
  · have := congrArg Complex.im h3
    rw [cis_im] at this
    simp at this
    linarith [Real.sin_pos_of_pos_of_lt_pi hα.1 hα.2]

theorem mob_zero : mob t α 0 = cis t := by
  unfold mob
  rw [mul_zero, zero_add, zero_add, cis_add, mul_div_cancel_right₀ _ (cis_ne_zero' α)]

theorem normSq_mob (z : ℂ) :
    normSq (cis (t + 2 * α) * z + cis (t + α)) = normSq (z + cis α) - 4 * Real.sin α * z.im := by
  have h1 : cis (t + 2 * α) * z + cis (t + α) = cis (t + α) * (cis α * z + 1) := by
    rw [show t + 2 * α = (t + α) + α by ring, cis_add (t + α) α]
    ring
  have h2 : normSq (cis (t + α)) = 1 := by
    rw [normSq_eq_norm_sq, norm_cis, one_pow]
  have h3 : Real.cos α * Real.cos α + Real.sin α * Real.sin α = 1 := by
    have := Real.sin_sq_add_cos_sq α
    nlinarith
  have h4 : cis α = ⟨Real.cos α, Real.sin α⟩ :=
    Complex.ext (Complex.exp_ofReal_mul_I_re α) (cis_im α)
  rw [h1, normSq_mul, h2, one_mul, h4]
  simp only [normSq_apply, mul_re, mul_im, add_re, add_im, one_re, one_im]
  linear_combination (z.re * z.re + z.im * z.im - 1) * h3

theorem norm_mob_le (hα : α ∈ Ioo 0 π) {z : ℂ} (hz : 0 ≤ z.im) : ‖mob t α z‖ ≤ 1 := by
  unfold mob
  rw [norm_div, div_le_one (norm_pos_iff.2 (mob_den hα hz)),
    ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), ← normSq_eq_norm_sq, ← normSq_eq_norm_sq,
    normSq_mob]
  have := Real.sin_pos_of_pos_of_lt_pi hα.1 hα.2
  nlinarith

theorem norm_mob_lt (hα : α ∈ Ioo 0 π) {z : ℂ} (hz : 0 < z.im) : ‖mob t α z‖ < 1 := by
  unfold mob
  rw [norm_div, div_lt_one (norm_pos_iff.2 (mob_den hα hz.le)),
    ← sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _), ← normSq_eq_norm_sq, ← normSq_eq_norm_sq,
    normSq_mob]
  have := mul_pos (Real.sin_pos_of_pos_of_lt_pi hα.1 hα.2) hz
  nlinarith

theorem norm_mob_real (hα : α ∈ Ioo 0 π) (x : ℝ) : ‖mob t α x‖ = 1 := by
  have hz : (0 : ℝ) ≤ (x : ℂ).im := (ofReal_im x).ge
  unfold mob
  rw [norm_div, div_eq_one_iff_eq (norm_ne_zero_iff.2 (mob_den hα hz)),
    ← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), ← normSq_eq_norm_sq, ← normSq_eq_norm_sq,
    normSq_mob]
  simp

theorem mob_ne_top (hα : α ∈ Ioo 0 π) {z : ℂ} (hz : 0 ≤ z.im) :
    mob t α z ≠ cis (t + 2 * α) := by
  intro h
  unfold mob at h
  rw [div_eq_iff (mob_den hα hz), mul_add] at h
  have h1 := add_left_cancel h
  rw [← cis_add] at h1
  have : cis (t + 2 * α + α) = cis (t + α) * cis (2 * α) := by
    rw [← cis_add]
    ring_nf
  rw [this] at h1
  have h2 : cis (2 * α) = 1 :=
    mul_left_cancel₀ (cis_ne_zero' (t + α)) (h1.symm.trans (mul_one _).symm)
  exact cis_two_ne (t := t) hα (by rw [cis_add, h2, mul_one])

theorem mob_injOn (hα : α ∈ Ioo 0 π) : InjOn (mob t α) {z : ℂ | 0 ≤ z.im} := by
  intro z hz w hw h
  unfold mob at h
  rw [div_eq_div_iff (mob_den hα hz) (mob_den hα hw)] at h
  have h1 : (cis (t + 2 * α) * cis α - cis (t + α)) * (z - w) = 0 := by linear_combination h
  refine sub_eq_zero.1 ((mul_eq_zero.1 h1).resolve_left fun h2 => ?_)
  have e : cis (t + 2 * α) * cis α = cis (t + 2 * α + α) := (cis_add _ _).symm
  rw [e, sub_eq_zero, show t + 2 * α + α = (t + α) + 2 * α by ring] at h2
  exact cis_two_ne hα h2

/-- The inverse of `mob`. -/
def mobInv (t α : ℝ) (w : ℂ) : ℂ := cis α * (w - cis t) / (cis (t + 2 * α) - w)

theorem mob_mobInv (hα : α ∈ Ioo 0 π) {w : ℂ} (hw : w ≠ cis (t + 2 * α)) :
    mob t α (mobInv t α w) = w := by
  have h1 : cis (t + 2 * α) - w ≠ 0 := sub_ne_zero.2 hw.symm
  have h2 : mobInv t α w + cis α =
      cis α * (cis (t + 2 * α) - cis t) / (cis (t + 2 * α) - w) := by
    unfold mobInv
    rw [eq_div_iff h1, add_mul, div_mul_cancel₀ _ h1]
    ring
  have h3 : mobInv t α w + cis α ≠ 0 := by
    rw [h2]
    exact div_ne_zero (mul_ne_zero (cis_ne_zero' α) (sub_ne_zero.2 (cis_two_ne hα))) h1
  unfold mob
  rw [div_eq_iff h3, cis_add t α]
  unfold mobInv
  field_simp
  ring

theorem mobInv_im (hα : α ∈ Ioo 0 π) {w : ℂ} (hw : w ≠ cis (t + 2 * α)) (h : ‖w‖ ≤ 1) :
    0 ≤ (mobInv t α w).im := by
  set z := mobInv t α w with hz
  have h1 : cis (t + 2 * α) - w ≠ 0 := sub_ne_zero.2 hw.symm
  have h3 : z + cis α ≠ 0 := by
    have h2 : z + cis α = cis α * (cis (t + 2 * α) - cis t) / (cis (t + 2 * α) - w) := by
      rw [hz]
      unfold mobInv
      rw [eq_div_iff h1, add_mul, div_mul_cancel₀ _ h1]
      ring
    rw [h2]
    exact div_ne_zero (mul_ne_zero (cis_ne_zero' α) (sub_ne_zero.2 (cis_two_ne hα))) h1
  have h4 : ‖mob t α z‖ ≤ 1 := by rw [hz, mob_mobInv hα hw]; exact h
  unfold mob at h4
  rw [norm_div, div_le_one (norm_pos_iff.2 h3),
    ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), ← normSq_eq_norm_sq, ← normSq_eq_norm_sq,
    normSq_mob] at h4
  have := Real.sin_pos_of_pos_of_lt_pi hα.1 hα.2
  exact nonneg_of_mul_nonneg_right (a := 4 * Real.sin α) (by linarith) (by positivity)

theorem mobInv_mob (hα : α ∈ Ioo 0 π) {z : ℂ} (hz : 0 ≤ z.im) : mobInv t α (mob t α z) = z := by
  have h1 := mob_ne_top (t := t) hα hz
  have h2 := norm_mob_le (t := t) hα hz
  exact mob_injOn hα (mobInv_im hα h1 h2) hz (mob_mobInv hα h1)

theorem cis_sub_cis (a b : ℝ) : cis b - cis a = cis ((a + b) / 2) * (2 * I * Real.sin ((b - a) / 2)) := by
  have h1 : cis b = cis ((a + b) / 2) * cis ((b - a) / 2) := by rw [← cis_add]; ring_nf
  have h2 : cis a = cis ((a + b) / 2) * cis (-((b - a) / 2)) := by rw [← cis_add]; ring_nf
  have h3 : ∀ x : ℝ, cis x - cis (-x) = 2 * I * Real.sin x := by
    intro x
    unfold cis
    rw [exp_mul_I, exp_mul_I, ofReal_neg, Complex.cos_neg, Complex.sin_neg, ofReal_sin]
    ring
  rw [h1, h2, ← mul_sub, h3]

theorem mobInv_cis (hα : α ∈ Ioo 0 π) (θ : ℝ) :
    mobInv t α (cis θ) = (Real.sin ((θ - t) / 2) / Real.sin ((t + 2 * α - θ) / 2) : ℝ) := by
  have h1 : cis α * cis ((t + θ) / 2) = cis ((θ + (t + 2 * α)) / 2) := by
    rw [← cis_add]; ring_nf
  unfold mobInv
  rw [cis_sub_cis t θ, cis_sub_cis θ (t + 2 * α), ← mul_assoc, h1, ofReal_div,
    mul_div_mul_left _ _ (cis_ne_zero' _), mul_div_mul_left _ _ (by simp [I_ne_zero])]

/-- The positive reals cover the counterclockwise arc from `0` to `∞`. -/
theorem mob_arc_pos (hα : α ∈ Ioo 0 π) {θ : ℝ} (h : θ ∈ Ioo t (t + 2 * α)) :
    ∃ x : ℝ, 0 < x ∧ mob t α x = cis θ := by
  have s1 : 0 < Real.sin ((θ - t) / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith [h.1]) (by linarith [h.2, hα.2])
  have s2 : 0 < Real.sin ((t + 2 * α - θ) / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith [h.2]) (by linarith [h.1, hα.2])
  refine ⟨_, div_pos s1 s2, ?_⟩
  have hne : cis θ ≠ cis (t + 2 * α) := fun e => by
    have := mobInv_cis (t := t) hα θ
    rw [e] at this
    unfold mobInv at this
    rw [sub_self, div_zero] at this
    exact (div_pos s1 s2).ne (by exact_mod_cast this)
  rw [← mobInv_cis hα, mob_mobInv hα hne]

theorem mob_arc_neg (hα : α ∈ Ioo 0 π) {θ : ℝ} (h : θ ∈ Ioo (t + 2 * α) (t + 2 * π)) :
    ∃ x : ℝ, x < 0 ∧ mob t α x = cis θ := by
  have s1 : 0 < Real.sin ((θ - t) / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith [h.1, hα.1]) (by linarith [h.2])
  have s2 : Real.sin ((t + 2 * α - θ) / 2) < 0 :=
    Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [h.1]) (by linarith [h.2, hα.1])
  have s3 := div_neg_of_pos_of_neg s1 s2
  refine ⟨_, s3, ?_⟩
  have hne : cis θ ≠ cis (t + 2 * α) := fun e => by
    have := mobInv_cis (t := t) hα θ
    rw [e] at this
    unfold mobInv at this
    rw [sub_self, div_zero] at this
    exact s3.ne' (by exact_mod_cast this)
  rw [← mobInv_cis hα, mob_mobInv hα hne]

theorem mob_pos_arc (hα : α ∈ Ioo 0 π) {x : ℝ} (hx : 0 < x) :
    ∃ θ ∈ Ioo t (t + 2 * α), mob t α x = cis θ := by
  set w := mob t α x with hw
  have hz : (0 : ℝ) ≤ (x : ℂ).im := (ofReal_im x).ge
  have hw1 : ‖w‖ = 1 := norm_mob_real hα x
  have hcarg : cis w.arg = w := by
    have := Complex.norm_mul_exp_arg_mul_I w
    rwa [hw1, ofReal_one, one_mul] at this
  set θ := toIcoMod Real.two_pi_pos t w.arg with hθ
  have hθI : θ ∈ Ico t (t + 2 * π) := toIcoMod_mem_Ico _ _ _
  have hct : cis θ = w := by
    rw [← hcarg, hθ, toIcoMod]
    unfold cis
    rw [show ((w.arg - toIcoDiv Real.two_pi_pos t w.arg • (2 * π) : ℝ) : ℂ) * I =
        (w.arg : ℂ) * I - (toIcoDiv Real.two_pi_pos t w.arg : ℂ) * (2 * π * I) by
      push_cast [zsmul_eq_mul]; ring, Complex.exp_sub, Complex.exp_int_mul_two_pi_mul_I, div_one]
  have hinv : mobInv t α (cis θ) = x := by rw [hct, hw, mobInv_mob hα hz]
  rw [mobInv_cis hα] at hinv
  have hr : Real.sin ((θ - t) / 2) / Real.sin ((t + 2 * α - θ) / 2) = x := by exact_mod_cast hinv
  have h1 : θ ≠ t := fun h => by
    rw [h, sub_self, zero_div, Real.sin_zero, zero_div] at hr
    exact hx.ne hr
  have h2 : θ ≠ t + 2 * α := fun h => by
    rw [h, sub_self, zero_div, Real.sin_zero, div_zero] at hr
    exact hx.ne hr
  refine ⟨θ, ⟨lt_of_le_of_ne hθI.1 h1.symm, lt_of_not_ge fun h3 => ?_⟩, hct.symm⟩
  have h4 : t + 2 * α < θ := lt_of_le_of_ne h3 h2.symm
  have s1 : 0 < Real.sin ((θ - t) / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith [hα.1]) (by linarith [hθI.2])
  have s2 : Real.sin ((t + 2 * α - θ) / 2) < 0 :=
    Real.sin_neg_of_neg_of_neg_pi_lt (by linarith) (by linarith [hθI.2, hα.1])
  linarith [div_neg_of_pos_of_neg s1 s2]

theorem mob_neg_arc (hα : α ∈ Ioo 0 π) {x : ℝ} (hx : x < 0) :
    ∃ θ ∈ Ioo (t + 2 * α) (t + 2 * π), mob t α x = cis θ := by
  set w := mob t α x with hw
  have hz : (0 : ℝ) ≤ (x : ℂ).im := (ofReal_im x).ge
  have hw1 : ‖w‖ = 1 := norm_mob_real hα x
  have hcarg : cis w.arg = w := by
    have := Complex.norm_mul_exp_arg_mul_I w
    rwa [hw1, ofReal_one, one_mul] at this
  set θ := toIcoMod Real.two_pi_pos t w.arg with hθ
  have hθI : θ ∈ Ico t (t + 2 * π) := toIcoMod_mem_Ico _ _ _
  have hct : cis θ = w := by
    rw [← hcarg, hθ, toIcoMod]
    unfold cis
    rw [show ((w.arg - toIcoDiv Real.two_pi_pos t w.arg • (2 * π) : ℝ) : ℂ) * I =
        (w.arg : ℂ) * I - (toIcoDiv Real.two_pi_pos t w.arg : ℂ) * (2 * π * I) by
      push_cast [zsmul_eq_mul]; ring, Complex.exp_sub, Complex.exp_int_mul_two_pi_mul_I, div_one]
  have hinv : mobInv t α (cis θ) = x := by rw [hct, hw, mobInv_mob hα hz]
  rw [mobInv_cis hα] at hinv
  have hr : Real.sin ((θ - t) / 2) / Real.sin ((t + 2 * α - θ) / 2) = x := by exact_mod_cast hinv
  have h1 : θ ≠ t := fun h => by
    rw [h, sub_self, zero_div, Real.sin_zero, zero_div] at hr
    exact hx.ne' hr
  have h2 : θ ≠ t + 2 * α := fun h => by
    rw [h, sub_self, zero_div, Real.sin_zero, div_zero] at hr
    exact hx.ne' hr
  refine ⟨θ, ⟨lt_of_not_ge fun h3 => ?_, hθI.2⟩, hct.symm⟩
  have h4 : θ < t + 2 * α := lt_of_le_of_ne h3 h2
  have h5 : t < θ := lt_of_le_of_ne hθI.1 h1.symm
  have s1 : 0 < Real.sin ((θ - t) / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [hα.2])
  have s2 : 0 < Real.sin ((t + 2 * α - θ) / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [hα.2])
  linarith [div_pos s1 s2]

theorem tendsto_mob : Tendsto (mob t α) (cobounded ℂ) (𝓝 (cis (t + 2 * α))) := by
  have h1 : Tendsto (fun z : ℂ => z + cis α) (cobounded ℂ) (cobounded ℂ) :=
    tendsto_add_const_cobounded (cis α)
  have h2 := (tendsto_inv₀_cobounded.comp h1).const_mul
    (cis (t + α) - cis (t + 2 * α) * cis α)
  rw [mul_zero] at h2
  have h3 := h2.const_add (cis (t + 2 * α))
  rw [add_zero] at h3
  refine h3.congr' ?_
  filter_upwards [h1.eventually_ne_cobounded 0] with z hz
  simp only [Function.comp_apply, mob]
  field_simp
  ring

/-! ## Divided differences -/

/-- The closed upper half-plane without the origin. -/
def Slot : Set ℂ := {z | 0 ≤ z.im ∧ z ≠ 0}

/-- A continuous symmetric argument of the divided differences. -/
theorem exists_pairLift_slot {T : ℂ → ℂ} (hc : ContinuousOn T Slot) (hi : InjOn T Slot)
    (hd : DifferentiableOn ℂ T H) : ∃ L, PairLift Slot T L := by
  classical
  set H1 : Set ℂ := {z | 1 ≤ z.im} with hH1
  have sub : H1 ⊆ H := fun z (hz : 1 ≤ z.im) => show (0 : ℝ) < z.im by linarith
  have subS : H1 ⊆ Slot := fun z (hz : 1 ≤ z.im) =>
    ⟨by linarith, fun h => by rw [h, zero_im] at hz; linarith⟩
  have conv : Convex ℝ H1 := convex_halfSpace_im_ge 1
  have dC : ContinuousOn (deriv T) H := (hd.deriv isOpen_H').continuousOn
  have dat : ∀ z ∈ H, HasDerivAt T (deriv T z) z := fun z hz =>
    (hd.differentiableAt (isOpen_H'.mem_nhds hz)).hasDerivAt
  set pr : ℂ → ℂ := fun z => ⟨z.re, max z.im 1⟩ with hpr
  have prc : Continuous pr := by
    have : pr = fun z : ℂ => (z.re : ℂ) + (max z.im 1 : ℝ) * I := by
      funext z
      exact Complex.ext (by simp [hpr]) (by simp [hpr])
    rw [this]
    fun_prop
  have prm : ∀ z, pr z ∈ H1 := fun z => le_max_right z.im 1
  have pr_of : ∀ z ∈ H1, pr z = z := fun z (hz : 1 ≤ z.im) =>
    Complex.ext rfl (max_eq_left hz)
  set seg : ℂ → ℂ → ℝ → ℂ := fun z w s =>
    pr z + ((projIcc (0 : ℝ) 1 zero_le_one s : ℝ) : ℂ) * (pr w - pr z) with hseg
  have segm : ∀ z w s, seg z w s ∈ H1 := by
    intro z w s
    have h := (projIcc (0 : ℝ) 1 zero_le_one s).2
    have := conv.add_smul_sub_mem (prm z) (prm w) h
    simpa [hseg, Complex.real_smul] using this
  set G : ℂ × ℂ → ℂ := fun p => ∫ s in (0 : ℝ)..1, deriv T (seg p.1 p.2 s) with hG
  have Gc : Continuous G := by
    have hs : Continuous fun q : (ℂ × ℂ) × ℝ => seg q.1.1 q.1.2 q.2 := by
      have h1 : Continuous fun q : (ℂ × ℂ) × ℝ => pr q.1.1 := prc.comp (by fun_prop)
      have h2 : Continuous fun q : (ℂ × ℂ) × ℝ => pr q.1.2 := prc.comp (by fun_prop)
      have h3 : Continuous fun q : (ℂ × ℂ) × ℝ =>
          ((projIcc (0 : ℝ) 1 zero_le_one q.2 : ℝ) : ℂ) :=
        continuous_ofReal.comp (continuous_subtype_val.comp
          (continuous_projIcc.comp continuous_snd))
      exact h1.add (h3.mul (h2.sub h1))
    exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun p : ℂ × ℂ => fun s => deriv T (seg p.1 p.2 s))
      (dC.comp_continuous hs fun q => sub (segm _ _ _)) 0 1
  have GFTC : ∀ z w : ℂ, G (z, w) * (pr w - pr z) = T (pr w) - T (pr z) := by
    intro z w
    have h1 : ∀ s ∈ uIcc (0 : ℝ) 1, HasDerivAt
        (fun s : ℝ => T (pr z + (s : ℂ) * (pr w - pr z)))
        (deriv T (seg z w s) * (pr w - pr z)) s := by
      intro s hs
      rw [uIcc_of_le zero_le_one] at hs
      have e : seg z w s = pr z + (s : ℂ) * (pr w - pr z) := by
        simp only [hseg, projIcc_of_mem zero_le_one hs]
      have hm : pr z + (s : ℂ) * (pr w - pr z) ∈ H := e ▸ sub (segm z w s)
      have h2 : HasDerivAt (fun s : ℝ => pr z + (s : ℂ) * (pr w - pr z)) (pr w - pr z) s := by
        simpa using ((hasDerivAt_id s).ofReal_comp.mul_const (pr w - pr z)).const_add (pr z)
      rw [e]
      exact (dat _ hm).comp s h2
    have h3 : IntervalIntegrable (fun s => deriv T (seg z w s) * (pr w - pr z))
        MeasureTheory.volume 0 1 := by
      refine Continuous.intervalIntegrable ?_ 0 1
      refine Continuous.mul ?_ continuous_const
      refine dC.comp_continuous ?_ fun s => sub (segm _ _ _)
      exact continuous_const.add ((continuous_ofReal.comp (continuous_subtype_val.comp
        continuous_projIcc)).mul continuous_const)
    have h4 := intervalIntegral.integral_eq_sub_of_hasDerivAt h1 h3
    rw [intervalIntegral.integral_mul_const] at h4
    rw [hG]
    simpa using h4
  have Gdiag : ∀ z : ℂ, G (z, z) = deriv T (pr z) := by
    intro z
    have : ∀ s, seg z z s = pr z := fun s => by simp [hseg]
    simp [hG, this]
  have G0 : ∀ p, G p ≠ 0 := by
    rintro ⟨z, w⟩ h
    by_cases e : pr z = pr w
    · have e2 : G (z, w) = G (z, z) := by
        have : ∀ s, seg z w s = seg z z s := fun s => by simp [hseg, e]
        simp only [hG, this]
      rw [e2, Gdiag] at h
      exact QuantumZipper.CA.deriv_ne_zero_of_injOn isOpen_H' hd
        (fun a ha b hb hab => hi ⟨le_of_lt (show 0 < a.im from ha),
          fun h0 => (show 0 < a.im from ha).ne' (by rw [h0, zero_im])⟩
          ⟨le_of_lt (show 0 < b.im from hb),
          fun h0 => (show 0 < b.im from hb).ne' (by rw [h0, zero_im])⟩ hab) (sub (prm z)) h
    · have := GFTC z w
      rw [h, zero_mul] at this
      exact e (hi (subS (prm w)) (subS (prm z)) (sub_eq_zero.1 this.symm)).symm
  have Gsymm : ∀ z w : ℂ, G (z, w) = G (w, z) := by
    intro z w
    by_cases e : pr z = pr w
    · have : ∀ s, seg z w s = seg w z s := fun s => by simp [hseg, e]
      simp only [hG, this]
    · have h1 := GFTC z w
      have h2 := GFTC w z
      refine mul_right_cancel₀ (sub_ne_zero.2 (Ne.symm e)) ?_
      rw [h1]
      linear_combination h2
  -- a logarithm of the divided differences of the upper part
  set p : ℂ → {z : ℂ // z ≠ 0} := fun z => ⟨_, z.exp_ne_zero⟩ with hp
  have cov : IsCoveringMap p := Complex.isCoveringMap_exp
  set Gm : C(ℂ × ℂ, {z : ℂ // z ≠ 0}) := ⟨fun q => ⟨G q, G0 q⟩, Gc.subtype_mk _⟩ with hGm
  have base : p (Complex.log (G (0, 0))) = Gm (0, 0) := Subtype.ext (Complex.exp_log (G0 _))
  obtain ⟨L1, ⟨L10, L1p⟩, -⟩ := cov.existsUnique_continuousMap_lifts Gm (0, 0) _ base
  have L1e : ∀ q, Complex.exp (L1 q) = G q := fun q =>
    congrArg Subtype.val (congrFun L1p q)
  have L1s : ∀ z w : ℂ, L1 (w, z) = L1 (z, w) := by
    have h := cov.eq_of_comp_eq (g₁ := fun q : ℂ × ℂ => L1 q.swap) (g₂ := fun q => L1 q)
      (L1.continuous.comp continuous_swap) L1.continuous
      (funext fun q => Subtype.ext (by
        show Complex.exp (L1 q.swap) = Complex.exp (L1 q)
        rw [L1e, L1e]; exact Gsymm _ _)) (0, 0) rfl
    exact fun z w => congrFun h (z, w)
  -- push the pairs down to the real axis
  set X : Set (ℂ × ℂ) := {q | q.1 ∈ Slot ∧ q.2 ∈ Slot ∧ q.1 ≠ q.2} with hX
  have mv : ∀ (s : unitInterval) (z : ℂ), z ∈ Slot → z + ((1 - (s : ℝ) : ℝ) : ℂ) * Complex.I ∈ Slot := by
    intro s z hz
    have him : (z + ((1 - (s : ℝ) : ℝ) : ℂ) * Complex.I).im = z.im + (1 - (s : ℝ)) := by simp
    have h1 : (0 : ℝ) ≤ 1 - (s : ℝ) := sub_nonneg.2 s.2.2
    refine ⟨by rw [him]; linarith [hz.1], fun h => ?_⟩
    have h2 := congrArg Complex.im h
    rw [him, zero_im] at h2
    have h3 : 1 - (s : ℝ) = 0 := by linarith [hz.1]
    rw [h3, ofReal_zero, zero_mul, add_zero] at h
    exact hz.2 h
  set sh : unitInterval × X → ℂ × ℂ := fun q =>
    (q.2.1.1 + ((1 - (q.1 : ℝ) : ℝ) : ℂ) * Complex.I,
      q.2.1.2 + ((1 - (q.1 : ℝ) : ℝ) : ℂ) * Complex.I) with hsh
  have shc : Continuous sh := by
    have h0 : Continuous fun q : unitInterval × X => ((1 - (q.1 : ℝ) : ℝ) : ℂ) * Complex.I :=
      (continuous_ofReal.comp (continuous_const.sub
        (continuous_subtype_val.comp continuous_fst))).mul continuous_const
    exact ((continuous_fst.comp (continuous_subtype_val.comp continuous_snd)).add h0).prodMk
      ((continuous_snd.comp (continuous_subtype_val.comp continuous_snd)).add h0)
  have shm : ∀ q : unitInterval × X, (sh q).1 ∈ Slot ∧ (sh q).2 ∈ Slot ∧ (sh q).2 - (sh q).1 ≠ 0 ∧
      T (sh q).2 - T (sh q).1 ≠ 0 := by
    rintro ⟨s, ⟨z, w⟩, hz, hw, hne⟩
    have m1 := mv s z hz
    have m2 := mv s w hw
    have h1 : z + ((1 - (s : ℝ) : ℝ) : ℂ) * Complex.I ≠
        w + ((1 - (s : ℝ) : ℝ) : ℂ) * Complex.I := fun h => hne (add_right_cancel h)
    exact ⟨m1, m2, sub_ne_zero.2 h1.symm, sub_ne_zero.2 fun h => h1 (hi m2 m1 h).symm⟩
  set Q : unitInterval × X → {z : ℂ // z ≠ 0} := fun q =>
    ⟨(T (sh q).2 - T (sh q).1) / ((sh q).2 - (sh q).1),
      div_ne_zero (shm q).2.2.2 (shm q).2.2.1⟩ with hQ
  have Qc : Continuous Q := by
    refine Continuous.subtype_mk (Continuous.div ?_ ?_ fun q => (shm q).2.2.1) _
    · exact (hc.comp_continuous (continuous_snd.comp shc) fun q => (shm q).2.1).sub
        (hc.comp_continuous (continuous_fst.comp shc) fun q => (shm q).1)
    · exact (continuous_snd.comp shc).sub (continuous_fst.comp shc)
  set f0 : C(X, ℂ) := ⟨fun a => L1 (a.1.1 + Complex.I, a.1.2 + Complex.I), by
    refine L1.continuous.comp (Continuous.prodMk ?_ ?_)
    · exact (continuous_fst.comp continuous_subtype_val).add continuous_const
    · exact (continuous_snd.comp continuous_subtype_val).add continuous_const⟩ with hf0
  have H0 : ∀ a : X, (⟨Q, Qc⟩ : C(unitInterval × X, {z : ℂ // z ≠ 0})) (0, a) = p (f0 a) := by
    intro a
    obtain ⟨⟨z, w⟩, hz, hw, hne⟩ := a
    refine Subtype.ext ?_
    have e1 : z + Complex.I ∈ H1 := show (1 : ℝ) ≤ (z + Complex.I).im by
      rw [add_im, I_im]; linarith [hz.1]
    have e2 : w + Complex.I ∈ H1 := show (1 : ℝ) ≤ (w + Complex.I).im by
      rw [add_im, I_im]; linarith [hw.1]
    have h1 := GFTC (z + Complex.I) (w + Complex.I)
    rw [pr_of _ e1, pr_of _ e2] at h1
    show (T (sh (0, _)).2 - T (sh (0, _)).1) / ((sh (0, _)).2 - (sh (0, _)).1) =
      Complex.exp (L1 (z + Complex.I, w + Complex.I))
    simp only [hsh, Set.Icc.coe_zero, sub_zero, ofReal_one, one_mul]
    rw [L1e, ← h1, mul_div_cancel_right₀]
    intro h
    exact hne (add_right_cancel (sub_eq_zero.1 h)).symm
  set Λ := cov.liftHomotopy ⟨Q, Qc⟩ f0 H0 with hΛ
  have Λp : ∀ q, Complex.exp (Λ q) = (Q q : ℂ) := fun q =>
    congrArg Subtype.val (congrFun (cov.liftHomotopy_lifts ⟨Q, Qc⟩ f0 H0) q)
  have Λ0 : ∀ a, Λ (0, a) = f0 a := cov.liftHomotopy_zero ⟨Q, Qc⟩ f0 H0
  have Λsymm : ∀ a b : X, a.1.1 = b.1.2 → a.1.2 = b.1.1 → Λ (1, a) = Λ (1, b) := by
    intro a b e1 e2
    have Qs : ∀ s : unitInterval, Q (s, a) = Q (s, b) := by
      intro s
      refine Subtype.ext ?_
      show (T (a.1.2 + _) - T (a.1.1 + _)) / ((a.1.2 + _) - (a.1.1 + _)) =
        (T (b.1.2 + _) - T (b.1.1 + _)) / ((b.1.2 + _) - (b.1.1 + _))
      rw [← e1, ← e2, ← neg_div_neg_eq, neg_sub, neg_sub]
    have h := cov.eq_of_comp_eq (g₁ := fun s : unitInterval => Λ (s, a)) (g₂ := fun s => Λ (s, b))
      (Λ.continuous.comp (continuous_id.prodMk continuous_const))
      (Λ.continuous.comp (continuous_id.prodMk continuous_const))
      (funext fun s => Subtype.ext (by
        show Complex.exp (Λ (s, a)) = Complex.exp (Λ (s, b))
        rw [Λp, Λp, Qs])) 0 (by
        rw [Λ0, Λ0]
        show L1 (a.1.1 + Complex.I, a.1.2 + Complex.I) = L1 (b.1.1 + Complex.I, b.1.2 + Complex.I)
        rw [← e1, ← e2, L1s])
    exact congrFun h 1
  refine ⟨fun z w => if h : (z, w) ∈ X then (Λ (1, ⟨(z, w), h⟩)).im else 0, ?_, ?_⟩
  · show ContinuousOn _ X
    rw [continuousOn_iff_continuous_restrict]
    have h0 : Continuous fun a : X => (Λ (1, a)).im :=
      Complex.continuous_im.comp (Λ.continuous.comp (continuous_const.prodMk continuous_id))
    refine h0.congr fun a => ?_
    obtain ⟨⟨z, w⟩, h⟩ := a
    show _ = (if h' : (z, w) ∈ X then (Λ (1, ⟨(z, w), h'⟩)).im else 0)
    rw [dif_pos h]
  · intro z hz w hw hne
    have h1 : (z, w) ∈ X := ⟨hz, hw, hne⟩
    have h2 : (w, z) ∈ X := ⟨hw, hz, hne.symm⟩
    simp only [dif_pos h1, dif_pos h2]
    constructor
    · have e : Complex.exp (Λ (1, ⟨(z, w), h1⟩)) = (T w - T z) / (w - z) := by
        rw [Λp]
        show (T (sh (1, _)).2 - T (sh (1, _)).1) / ((sh (1, _)).2 - (sh (1, _)).1) = _
        simp [hsh]
      rw [← e]
      refine ⟨Complex.exp_ne_zero _, ?_⟩
      unfold cis
      rw [Complex.norm_exp, Complex.ofReal_exp, ← Complex.exp_add, Complex.re_add_im]
    · rw [Λsymm ⟨(z, w), h1⟩ ⟨(w, z), h2⟩ rfl rfl]

end

end IGBlueprint.Lib.N29_5
