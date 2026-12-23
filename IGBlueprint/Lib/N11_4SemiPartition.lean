import IGBlueprint.Lib.N11_4SemiGate

/-!
# Node 11.4: the partition with one half annulus gate

With the gate a half annulus about a real point, the common part is the half disc or its exterior,
and the core is an explicit inverse Joukowski map. So `validW` asks of the alternative chord only
that it is good and bounded, that the marks miss the gate, and the clearance of its middle point.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Complex Metric SupercriticalConformalCovariance

namespace IGBlueprint
namespace Lib.N11_4

/-- A square root on the closed upper half plane, continuous everywhere. -/
def sqrtUp (z : ℂ) : ℂ := ⟨Real.sqrt ((‖z‖ + z.re) / 2), Real.sqrt ((‖z‖ - z.re) / 2)⟩

theorem sqrtUp_re_nonneg (z : ℂ) : 0 ≤ (sqrtUp z).re := Real.sqrt_nonneg _

theorem sqrtUp_im_nonneg (z : ℂ) : 0 ≤ (sqrtUp z).im := Real.sqrt_nonneg _

theorem sqrtUp_sq {z : ℂ} (hz : 0 ≤ z.im) : sqrtUp z ^ 2 = z := by
  have h1 := abs_le.1 (abs_re_le_norm z)
  have hp : 0 ≤ (‖z‖ + z.re) / 2 := by linarith [h1.1]
  have hm : 0 ≤ (‖z‖ - z.re) / 2 := by linarith [h1.2]
  rw [sq]
  apply Complex.ext
  · rw [mul_re]
    show Real.sqrt _ * Real.sqrt _ - Real.sqrt _ * Real.sqrt _ = z.re
    rw [Real.mul_self_sqrt hp, Real.mul_self_sqrt hm]
    ring
  · rw [mul_im]
    show Real.sqrt _ * Real.sqrt _ + Real.sqrt _ * Real.sqrt _ = z.im
    have h2 : Real.sqrt ((‖z‖ + z.re) / 2) * Real.sqrt ((‖z‖ - z.re) / 2) = z.im / 2 := by
      rw [← Real.sqrt_mul hp]
      have e : (‖z‖ + z.re) / 2 * ((‖z‖ - z.re) / 2) = (z.im / 2) ^ 2 := by
        have h3 : ‖z‖ ^ 2 = z.re * z.re + z.im * z.im := by
          rw [← normSq_eq_norm_sq, normSq_apply]
        linear_combination (1 / 4 : ℝ) * h3
      rw [e, Real.sqrt_sq (by linarith)]
    rw [mul_comm (Real.sqrt ((‖z‖ - z.re) / 2)), h2]
    ring

theorem continuous_sqrtUp : Continuous sqrtUp := by
  have e : sqrtUp = fun z => (Real.sqrt ((‖z‖ + z.re) / 2) : ℂ) +
      (Real.sqrt ((‖z‖ - z.re) / 2) : ℂ) * I := by
    funext z
    apply Complex.ext <;> simp [sqrtUp]
  rw [e]
  fun_prop

theorem differentiableAt_sqrtUp {z : ℂ} (hz : 0 < z.im) : DifferentiableAt ℂ sqrtUp z := by
  have hne : sqrtUp z ≠ 0 := by
    intro h
    have h2 := sqrtUp_sq hz.le
    rw [h, zero_pow two_ne_zero] at h2
    rw [← h2] at hz
    simp at hz
  have hd : HasDerivAt (fun y : ℂ => y ^ 2) (2 * sqrtUp z) (sqrtUp z) := by
    simpa using hasDerivAt_pow 2 (sqrtUp z)
  refine (HasDerivAt.of_local_left_inverse (f := fun y : ℂ => y ^ 2) (g := sqrtUp)
    continuous_sqrtUp.continuousAt hd (mul_ne_zero two_ne_zero hne) ?_).differentiableAt
  filter_upwards [(isOpen_lt continuous_const continuous_im).mem_nhds hz] with y hy
  exact sqrtUp_sq (le_of_lt hy)

/-- The root of `t + 1/t = w` outside the unit disc, for `w` in the closed upper half plane. -/
def jouk (w : ℂ) : ℂ := (w + sqrtUp (w - 2) * sqrtUp (w + 2)) / 2

theorem jouk_quad {w : ℂ} (hw : 0 ≤ w.im) : jouk w * jouk w - w * jouk w + 1 = 0 := by
  have h1 := sqrtUp_sq (z := w - 2) (by simpa using hw)
  have h2 := sqrtUp_sq (z := w + 2) (by simpa using hw)
  have h : (sqrtUp (w - 2) * sqrtUp (w + 2)) ^ 2 = (w - 2) * (w + 2) := by
    rw [mul_pow, h1, h2]
  unfold jouk
  linear_combination (1 / 4 : ℂ) * h

theorem jouk_ne_zero {w : ℂ} (hw : 0 ≤ w.im) : jouk w ≠ 0 := by
  intro h
  have h1 := jouk_quad hw
  rw [h] at h1
  simp at h1

theorem jouk_add_inv {w : ℂ} (hw : 0 ≤ w.im) : jouk w + (jouk w)⁻¹ = w := by
  have h0 := jouk_ne_zero hw
  have h1 := jouk_quad hw
  field_simp
  linear_combination h1

theorem jouk_bounds {w : ℂ} (hw : 0 ≤ w.im) : 1 ≤ ‖jouk w‖ ∧ 0 ≤ (jouk w).im := by
  set α := sqrtUp (w - 2) with hα
  set β := sqrtUp (w + 2) with hβ
  have h1 : α ^ 2 = w - 2 := sqrtUp_sq (by simpa using hw)
  have h2 : β ^ 2 = w + 2 := sqrtUp_sq (by simpa using hw)
  have e : jouk w = ((α + β) / 2) ^ 2 := by
    unfold jouk
    rw [← hα, ← hβ]
    linear_combination (-(1 / 4) : ℂ) * h1 - (1 / 4 : ℂ) * h2
  have ha1 : 0 ≤ α.re := sqrtUp_re_nonneg _
  have ha2 : 0 ≤ α.im := sqrtUp_im_nonneg _
  have hb1 : 0 ≤ β.re := sqrtUp_re_nonneg _
  have hb2 : 0 ≤ β.im := sqrtUp_im_nonneg _
  have h4 : 4 ≤ ‖α‖ ^ 2 + ‖β‖ ^ 2 := by
    have h : ‖β ^ 2 - α ^ 2‖ = 4 := by
      rw [h1, h2, show w + 2 - (w - 2) = 4 by ring]
      norm_num
    have h' := norm_sub_le (β ^ 2) (α ^ 2)
    rw [h, norm_pow, norm_pow] at h'
    linarith
  constructor
  · rw [e, norm_pow, norm_div, Complex.norm_two, div_pow]
    have h5 : ‖α‖ ^ 2 + ‖β‖ ^ 2 ≤ ‖α + β‖ ^ 2 := by
      rw [← normSq_eq_norm_sq, ← normSq_eq_norm_sq, ← normSq_eq_norm_sq, normSq_apply,
        normSq_apply, normSq_apply, add_re, add_im]
      nlinarith [mul_nonneg ha1 hb1, mul_nonneg ha2 hb2]
    rw [le_div_iff₀ (by norm_num)]
    linarith
  · have e2 : (((α + β) / 2) ^ 2).im =
        (α.re + β.re) * (α.im + β.im) / 2 := by
      have e3 : (α + β) / 2 = (((α.re + β.re) / 2 : ℝ) : ℂ) +
          (((α.im + β.im) / 2 : ℝ) : ℂ) * I := by
        apply Complex.ext <;> simp
      rw [e3, sq, mul_im]
      simp only [add_re, add_im, ofReal_re, ofReal_im, mul_re, mul_im, I_re, I_im, mul_zero,
        mul_one, sub_zero, add_zero, zero_add]
      ring
    rw [e, e2]
    have := mul_nonneg (add_nonneg ha1 hb1) (add_nonneg ha2 hb2)
    linarith

/-- On the open half plane both bounds are strict. -/
theorem jouk_strict {w : ℂ} (hw : 0 < w.im) : 1 < ‖jouk w‖ ∧ 0 < (jouk w).im := by
  obtain ⟨h1, h2⟩ := jouk_bounds hw.le
  have h3 := jouk_add_inv hw.le
  have him : (jouk w).im + ((jouk w)⁻¹).im = w.im := by rw [← add_im, h3]
  constructor
  · refine lt_of_le_of_ne h1 fun h => ?_
    have hn : normSq (jouk w) = 1 := by rw [normSq_eq_norm_sq, ← h, one_pow]
    rw [inv_im, hn, div_one] at him
    linarith
  · refine lt_of_le_of_ne h2 fun h => ?_
    rw [inv_im, ← h, neg_zero, zero_div, add_zero] at him
    linarith

/-- `jouk` takes the value `ζ` at `ζ + 1/ζ` when `ζ` is outside the unit disc. -/
theorem jouk_eq {ζ : ℂ} (h1 : 1 ≤ ‖ζ‖) (hw : 0 ≤ (ζ + ζ⁻¹).im)
    (h : 1 < ‖ζ‖ ∨ ζ.im = 0) : jouk (ζ + ζ⁻¹) = ζ := by
  have hz : ζ ≠ 0 := fun h0 => by
    rw [h0, norm_zero] at h1
    linarith
  have hq := jouk_quad hw
  have hprod : (jouk (ζ + ζ⁻¹) - ζ) * (jouk (ζ + ζ⁻¹) - ζ⁻¹) = 0 := by
    have hi : ζ * ζ⁻¹ = 1 := mul_inv_cancel₀ hz
    linear_combination hq + hi
  rcases mul_eq_zero.1 hprod with h' | h'
  · exact sub_eq_zero.1 h'
  have e := sub_eq_zero.1 h'
  have hb := (jouk_bounds hw).1
  rw [e, norm_inv] at hb
  have h2 : ‖ζ‖ ≤ 1 := by
    have := (one_le_inv_iff₀.1 hb).2
    exact this
  have h3 : ‖ζ‖ = 1 := le_antisymm h2 h1
  rcases h with h | h
  · exact absurd h3 (ne_of_gt h)
  have h4 : ζ⁻¹ = ζ := by
    have hn : normSq ζ = 1 := by rw [normSq_eq_norm_sq, h3, one_pow]
    rw [inv_def, hn, inv_one, ofReal_one, mul_one]
    exact Complex.conj_eq_iff_im.2 h
  rw [e, h4]

theorem continuous_jouk : Continuous jouk := by
  have h1 := continuous_sqrtUp.comp (continuous_id.sub (continuous_const (y := (2 : ℂ))))
  have h2 := continuous_sqrtUp.comp (continuous_id.add (continuous_const (y := (2 : ℂ))))
  exact (continuous_id.add (h1.mul h2)).div_const 2

theorem differentiableAt_jouk {w : ℂ} (hw : 0 < w.im) : DifferentiableAt ℂ jouk w := by
  have h1 : DifferentiableAt ℂ (fun y => sqrtUp (y - 2)) w :=
    (differentiableAt_sqrtUp (z := w - 2) (by simpa using hw)).comp w
      (differentiableAt_id.sub_const 2)
  have h2 : DifferentiableAt ℂ (fun y => sqrtUp (y + 2)) w :=
    (differentiableAt_sqrtUp (z := w + 2) (by simpa using hw)).comp w
      (differentiableAt_id.add_const 2)
  exact (differentiableAt_id.add (h1.mul h2)).div_const 2

/-- The core: the outer root for `ε = -1`, minus its reciprocal for `ε = 1`. -/
def semiRoot (ε : ℝ) (w : ℂ) : ℂ := if ε = 1 then -(jouk w)⁻¹ else jouk w

def semiCore (p ρ ε c : ℝ) : SphereMap := fun q =>
  q.elim (if ε = 1 then pt p else pole)
    fun w => pt ((p : ℂ) + (ρ : ℂ) * semiRoot ε (w + c))

/-- The half disc, or its exterior, in the upper half plane. -/
def semiSide (p ρ ε : ℝ) : Set ℂ := {z | 0 < z.im ∧ ε * ‖z - p‖ < ε * ρ}

section

variable {p ρ ε c : ℝ}

theorem semiRoot_bounds (hε : ε = 1 ∨ ε = -1) {w : ℂ} (hw : 0 < w.im) :
    0 < (semiRoot ε w).im ∧ ε * ‖semiRoot ε w‖ < ε := by
  obtain ⟨h1, h2⟩ := jouk_strict hw
  have h0 := jouk_ne_zero hw.le
  rcases hε with rfl | rfl
  · refine ⟨?_, ?_⟩
    · rw [semiRoot, if_pos rfl, neg_im, inv_im, neg_div, neg_neg]
      exact div_pos h2 (normSq_pos.2 h0)
    · rw [semiRoot, if_pos rfl, norm_neg, norm_inv, one_mul]
      exact inv_lt_one_of_one_lt₀ h1
  · have hne : ¬ (-1 : ℝ) = 1 := by norm_num
    refine ⟨by rwa [semiRoot, if_neg hne], ?_⟩
    rw [semiRoot, if_neg hne]
    linarith

theorem semiRoot_injOn (hε : ε = 1 ∨ ε = -1) : InjOn (semiRoot ε) {w | 0 ≤ w.im} := by
  intro x hx y hy h
  have hj : jouk x = jouk y := by
    rcases hε with rfl | rfl
    · rw [semiRoot, semiRoot, if_pos rfl, if_pos rfl, neg_inj, inv_inj] at h
      exact h
    · have hne : ¬ (-1 : ℝ) = 1 := by norm_num
      rwa [semiRoot, semiRoot, if_neg hne, if_neg hne] at h
  rw [← jouk_add_inv hx, ← jouk_add_inv hy, hj]

theorem continuousOn_semiRoot : ContinuousOn (semiRoot ε) {w | 0 ≤ w.im} := by
  unfold semiRoot
  split
  · exact (continuous_jouk.continuousOn.inv₀ fun w hw => jouk_ne_zero hw).neg
  · exact continuous_jouk.continuousOn

theorem differentiableAt_semiRoot {w : ℂ} (hw : 0 < w.im) :
    DifferentiableAt ℂ (semiRoot ε) w := by
  unfold semiRoot
  split
  · exact ((differentiableAt_jouk hw).inv (jouk_ne_zero hw.le)).neg
  · exact differentiableAt_jouk hw

theorem semiRoot_surj (hε : ε = 1 ∨ ε = -1) {ζ : ℂ} (hi : 0 < ζ.im) (hn : ε * ‖ζ‖ < ε) :
    ∃ w : ℂ, 0 < w.im ∧ semiRoot ε w = ζ := by
  have hz : ζ ≠ 0 := fun h => by
    rw [h] at hi
    simp at hi
  have key : ∀ x : ℂ, 1 < ‖x‖ → 0 < x.im → 0 < (x + x⁻¹).im ∧ jouk (x + x⁻¹) = x := by
    intro x hx hxi
    have hx0 : x ≠ 0 := fun h => by
      rw [h] at hxi
      simp at hxi
    have hsq : 1 < normSq x := by
      rw [normSq_eq_norm_sq]
      nlinarith
    have him : 0 < (x + x⁻¹).im := by
      rw [add_im, inv_im, neg_div, ← sub_eq_add_neg, sub_pos, div_lt_iff₀ (normSq_pos.2 hx0)]
      nlinarith
    exact ⟨him, jouk_eq hx.le him.le (Or.inl hx)⟩
  rcases hε with rfl | rfl
  · rw [one_mul] at hn
    have h1 : 1 < ‖-ζ⁻¹‖ := by
      rw [norm_neg, norm_inv]
      exact (one_lt_inv₀ (norm_pos_iff.2 hz)).2 hn
    have h2 : 0 < (-ζ⁻¹).im := by
      rw [neg_im, inv_im, neg_div, neg_neg]
      exact div_pos hi (normSq_pos.2 hz)
    obtain ⟨hw, e⟩ := key _ h1 h2
    refine ⟨_, hw, ?_⟩
    rw [semiRoot, if_pos rfl, e, inv_neg, inv_inv, neg_neg]
  · have hne : ¬ (-1 : ℝ) = 1 := by norm_num
    obtain ⟨hw, e⟩ := key ζ (by linarith) hi
    exact ⟨_, hw, by rw [semiRoot, if_neg hne, e]⟩

theorem semiSide_eq (hε : ε = 1 ∨ ε = -1) (hρ : 0 < ρ) {z : ℂ} :
    z ∈ semiSide p ρ ε ↔ 0 < ((z - p) / ρ).im ∧ ε * ‖(z - p) / ρ‖ < ε := by
  have h1 : ((z - p) / (ρ : ℂ)).im = z.im / ρ := by
    rw [div_ofReal_im, sub_im, ofReal_im, sub_zero]
  have h2 : ‖(z - p) / (ρ : ℂ)‖ = ‖z - p‖ / ρ := by
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hρ.le]
  rw [h1, h2, ← mul_div_assoc, div_lt_iff₀ hρ, semiSide]
  exact and_congr ⟨fun h => div_pos h hρ, fun h => by
    have := mul_pos h hρ
    rwa [div_mul_cancel₀ _ hρ.ne'] at this⟩ Iff.rfl

theorem semiCore_bijOn (hε : ε = 1 ∨ ε = -1) (hρ : 0 < ρ) :
    BijOn (semiCore p ρ ε c) half (pt '' semiSide p ρ ε) := by
  have hρ0 : (ρ : ℂ) ≠ 0 := ofReal_ne_zero.2 hρ.ne'
  have hshift : ∀ z : ℂ, z ∈ QuantumZipper.H → 0 < (z + c).im := fun z hz => by
    rw [add_im, ofReal_im, add_zero]
    exact hz
  refine ⟨?_, ?_, ?_⟩
  · rintro x ⟨z, hz, rfl⟩
    refine mem_image_of_mem pt ((semiSide_eq hε hρ).2 ?_)
    rw [add_sub_cancel_left, mul_div_cancel_left₀ _ hρ0]
    exact semiRoot_bounds hε (hshift z hz)
  · rintro x ⟨z, hz, rfl⟩ y ⟨w, hw, rfl⟩ h
    have h' := add_left_cancel (OnePoint.coe_injective h)
    have h'' := semiRoot_injOn hε (hshift z hz).le (hshift w hw).le (mul_left_cancel₀ hρ0 h')
    exact congrArg pt (add_right_cancel h'')
  · rintro x ⟨z, hz, rfl⟩
    obtain ⟨h1, h2⟩ := (semiSide_eq hε hρ).1 hz
    obtain ⟨w, hw, e⟩ := semiRoot_surj hε h1 h2
    refine ⟨pt (w - c), mem_image_of_mem pt (show 0 < (w - c).im by simpa using hw), ?_⟩
    show pt ((p : ℂ) + (ρ : ℂ) * semiRoot ε (w - c + c)) = pt z
    rw [sub_add_cancel, e, mul_div_cancel₀ _ hρ0, add_sub_cancel]

end

/-! ### The partition -/

theorem norm_le_jouk {w : ℂ} (hw : 0 ≤ w.im) : ‖w‖ - 1 ≤ ‖jouk w‖ := by
  have h1 := (jouk_bounds hw).1
  have h2 : ‖w‖ ≤ ‖jouk w‖ + ‖(jouk w)⁻¹‖ := by
    conv_lhs => rw [← jouk_add_inv hw]
    exact norm_add_le _ _
  have h3 : ‖(jouk w)⁻¹‖ ≤ 1 := by
    rw [norm_inv]
    exact inv_le_one_of_one_le₀ h1
  linarith

theorem im_nonneg_of_mem_closure_half {w : ℂ} (h : pt w ∈ closure half) : 0 ≤ w.im := by
  by_contra hw
  have hopen : IsOpen (pt '' {z : ℂ | z.im < 0}) :=
    OnePoint.isOpenEmbedding_coe.isOpenMap _ (isOpen_lt continuous_im continuous_const)
  obtain ⟨x, ⟨z, hz, rfl⟩, z', hz', e⟩ := mem_closure_iff.1 h _ hopen
    (mem_image_of_mem _ (not_le.1 hw))
  obtain rfl := OnePoint.coe_injective e
  exact absurd (show 0 < z'.im from hz') (not_lt.2 (le_of_lt hz))

section

variable {p ρ ε c : ℝ}

theorem continuousOn_semiCore (hε : ε = 1 ∨ ε = -1) (hρ : 0 < ρ) :
    ContinuousOn (semiCore p ρ ε c) (closure half) := by
  have hpt : Continuous pt := OnePoint.continuous_coe
  have hshift : MapsTo (fun w : ℂ => w + c) {w | 0 ≤ w.im} {w | 0 ≤ w.im} := fun w hw => by
    show 0 ≤ (w + c).im
    rw [add_im, ofReal_im, add_zero]
    exact hw
  have hfin : ContinuousOn (fun w : ℂ => pt ((p : ℂ) + (ρ : ℂ) * semiRoot ε (w + c)))
      {w | 0 ≤ w.im} :=
    hpt.comp_continuousOn (continuousOn_const.add (continuousOn_const.mul
      (continuousOn_semiRoot.comp (by fun_prop) hshift)))
  intro q hq
  induction q using OnePoint.rec with
  | coe w =>
    have hw : 0 ≤ w.im := im_nonneg_of_mem_closure_half hq
    have h1 : 𝓝[closure half] (pt w) ≤ map pt (𝓝[{w : ℂ | 0 ≤ w.im}] w) := by
      have e : map pt (𝓝[{w : ℂ | 0 ≤ w.im}] w) = 𝓝[pt '' {w : ℂ | 0 ≤ w.im}] (pt w) :=
        OnePoint.isOpenEmbedding_coe.isEmbedding.map_nhdsWithin_eq _ w
      rw [e]
      have hr : range pt ∈ 𝓝 (pt w) :=
        OnePoint.isOpenEmbedding_coe.isOpen_range.mem_nhds (mem_range_self w)
      refine nhdsWithin_le_of_mem ?_
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds hr] with x hx hxr
      obtain ⟨z, rfl⟩ := hxr
      exact mem_image_of_mem _ (im_nonneg_of_mem_closure_half hx)
    have h2 : Tendsto (semiCore p ρ ε c ∘ pt) (𝓝[{w : ℂ | 0 ≤ w.im}] w)
        (𝓝 (semiCore p ρ ε c (pt w))) := hfin w hw
    exact Tendsto.mono_left (tendsto_map'_iff.2 h2) h1
  | infty =>
    have h1 : 𝓝[closure half] (pole : Sph) ≤
        map pt (coclosedCompact ℂ ⊓ 𝓟 {w : ℂ | 0 ≤ w.im}) ⊔ pure pole := by
      intro s hs
      obtain ⟨hs1, hs2⟩ := mem_sup.1 hs
      rw [mem_map, mem_inf_principal] at hs1
      have h3 : (pt '' {w : ℂ | 0 ≤ w.im → pt w ∈ s} ∪ {pole}) ∈ 𝓝 (pole : Sph) := by
        show _ ∈ 𝓝 (OnePoint.infty : OnePoint ℂ)
        rw [OnePoint.nhds_infty_eq]
        refine mem_sup.2 ⟨mem_map.2 (mem_of_superset hs1 fun w hw => ?_), Or.inr rfl⟩
        exact Or.inl (mem_image_of_mem _ hw)
      refine mem_of_superset (inter_mem_nhdsWithin _ h3) ?_
      rintro x ⟨hx, ⟨w, hw, rfl⟩ | h⟩
      · exact hw (im_nonneg_of_mem_closure_half hx)
      · rw [mem_singleton_iff.1 h]
        exact hs2
    refine Tendsto.mono_left (Tendsto.sup (tendsto_map'_iff.2 ?_) (tendsto_pure_nhds _ _)) h1
    rw [coclosedCompact_eq_cocompact, ← Metric.cobounded_eq_cocompact]
    have hbig : Tendsto (fun w : ℂ => ‖jouk (w + c)‖)
        (Bornology.cobounded ℂ ⊓ 𝓟 {w : ℂ | 0 ≤ w.im}) atTop := by
      have h2 : Tendsto (fun w : ℂ => ‖w‖ + -(‖(c : ℂ)‖ + 1))
          (Bornology.cobounded ℂ ⊓ 𝓟 {w : ℂ | 0 ≤ w.im}) atTop :=
        tendsto_atTop_add_const_right _ _ (tendsto_norm_cobounded_atTop.mono_left inf_le_left)
      refine tendsto_atTop_mono' _ ?_ h2
      refine eventually_inf_principal.2 (Eventually.of_forall fun w hw => ?_)
      have h3 := norm_le_jouk (hshift hw)
      have h4 := norm_sub_norm_le w (-(c : ℂ))
      rw [sub_neg_eq_add, norm_neg] at h4
      linarith
    show Tendsto (fun w : ℂ => pt ((p : ℂ) + (ρ : ℂ) * semiRoot ε (w + c))) _
      (𝓝 (if ε = 1 then pt p else pole))
    by_cases h : ε = 1
    · rw [if_pos h]
      have h2 : Tendsto (fun w : ℂ => (jouk (w + c))⁻¹)
          (Bornology.cobounded ℂ ⊓ 𝓟 {w : ℂ | 0 ≤ w.im}) (𝓝 0) :=
        tendsto_inv₀_cobounded.comp (tendsto_norm_atTop_iff_cobounded.1 hbig)
      have h3 := (hpt.tendsto ((p : ℂ) + (ρ : ℂ) * -0)).comp
        (tendsto_const_nhds.add (tendsto_const_nhds.mul h2.neg))
      rw [neg_zero, mul_zero, add_zero] at h3
      refine h3.congr fun w => ?_
      simp only [Function.comp_apply, semiRoot, if_pos h]
    · rw [if_neg h]
      have h2 : Tendsto (fun w : ℂ => (p : ℂ) + (ρ : ℂ) * jouk (w + c))
          (Bornology.cobounded ℂ ⊓ 𝓟 {w : ℂ | 0 ≤ w.im}) (Bornology.cobounded ℂ) := by
        rw [← tendsto_norm_atTop_iff_cobounded]
        have h3 : Tendsto (fun w : ℂ => ρ * ‖jouk (w + c)‖ + -‖(p : ℂ)‖)
            (Bornology.cobounded ℂ ⊓ 𝓟 {w : ℂ | 0 ≤ w.im}) atTop :=
          tendsto_atTop_add_const_right _ _ (hbig.const_mul_atTop hρ)
        refine tendsto_atTop_mono (fun w => ?_) h3
        have h4 := norm_sub_norm_le ((ρ : ℂ) * jouk (w + c)) (-(p : ℂ))
        rw [sub_neg_eq_add, norm_neg, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg hρ.le, add_comm ((ρ : ℂ) * _)] at h4
        linarith
      have h5 : Tendsto (fun w : ℂ => (p : ℂ) + (ρ : ℂ) * jouk (w + c))
          (Bornology.cobounded ℂ ⊓ 𝓟 {w : ℂ | 0 ≤ w.im}) (coclosedCompact ℂ) := by
        rw [coclosedCompact_eq_cocompact, ← Metric.cobounded_eq_cocompact]
        exact h2
      refine (OnePoint.tendsto_coe_infty.comp h5).congr fun w => ?_
      simp only [Function.comp_apply, semiRoot, if_neg h]
      rfl

theorem injOn_semiCore (hε : ε = 1 ∨ ε = -1) (hρ : 0 < ρ) :
    InjOn (semiCore p ρ ε c) (closure half) := by
  have hρ0 : (ρ : ℂ) ≠ 0 := ofReal_ne_zero.2 hρ.ne'
  have hshift : ∀ w : ℂ, pt w ∈ closure half → 0 ≤ (w + c).im := fun w hw => by
    rw [add_im, ofReal_im, add_zero]
    exact im_nonneg_of_mem_closure_half hw
  have hfp : ∀ w : ℂ, pt w ∈ closure half → semiCore p ρ ε c (pt w) ≠ semiCore p ρ ε c pole := by
    intro w hw h
    by_cases he : ε = 1
    · have h' : pt ((p : ℂ) + (ρ : ℂ) * semiRoot ε (w + c)) = pt (p : ℂ) := by
        have e : semiCore p ρ ε c pole = pt (p : ℂ) := by
          show (if ε = 1 then pt p else pole) = _
          rw [if_pos he]
        exact h.trans e
      have h2 := add_left_cancel ((OnePoint.coe_injective h').trans (add_zero (p : ℂ)).symm)
      have h3 : semiRoot ε (w + c) = 0 := (mul_eq_zero.1 h2).resolve_left hρ0
      rw [semiRoot, if_pos he, neg_eq_zero, inv_eq_zero] at h3
      exact jouk_ne_zero (hshift w hw) h3
    · have e : semiCore p ρ ε c pole = pole := by
        show (if ε = 1 then pt p else pole) = _
        rw [if_neg he]
      exact OnePoint.coe_ne_infty _ (h.trans e)
  intro x hx y hy h
  induction x using OnePoint.rec with
  | coe z =>
    induction y using OnePoint.rec with
    | coe w =>
      have h' := add_left_cancel (OnePoint.coe_injective h)
      have h'' := semiRoot_injOn hε (hshift z hx) (hshift w hy) (mul_left_cancel₀ hρ0 h')
      exact congrArg pt (add_right_cancel h'')
    | infty => exact absurd h (hfp z hx)
  | infty =>
    induction y using OnePoint.rec with
    | coe w => exact absurd h.symm (hfp w hy)
    | infty => rfl

end

/-- The shift of the core which keeps `0` fixed. -/
def semiShift (p ρ ε : ℝ) : ℝ :=
  (if ε = 1 then ρ / p else -p / ρ) + (if ε = 1 then ρ / p else -p / ρ)⁻¹

/-- The partition with one half annulus gate. -/
def semiPartition (d : ChordData) (p ρ ε a : ℝ) : Partition 1 :=
  ⟨d, semiCore p ρ ε (semiShift p ρ ε), fun _ => semiGate p ρ ε a⟩

theorem semiCore_zero {p ρ ε : ℝ} (hε : ε = 1 ∨ ε = -1) (hρ : 0 < ρ) (hp : p ≠ 0)
    (hin : ε * |p| < ε * ρ) : semiCore p ρ ε (semiShift p ρ ε) (pt 0) = pt 0 := by
  set g : ℝ := if ε = 1 then ρ / p else -p / ρ with hg
  have hg1 : 1 < |g| := by
    rcases hε with rfl | rfl
    · rw [hg, if_pos rfl, abs_div, abs_of_pos hρ, one_lt_div (abs_pos.2 hp)]
      linarith
    · have hne : ¬ (-1 : ℝ) = 1 := by norm_num
      rw [hg, if_neg hne, abs_div, abs_neg, abs_of_pos hρ, one_lt_div hρ]
      linarith
  have hj : jouk ((semiShift p ρ ε : ℝ) : ℂ) = (g : ℂ) := by
    have e : ((semiShift p ρ ε : ℝ) : ℂ) = (g : ℂ) + (g : ℂ)⁻¹ := by
      unfold semiShift
      rw [← hg]
      push_cast
      rfl
    have hn : ‖(g : ℂ)‖ = |g| := by rw [Complex.norm_real, Real.norm_eq_abs]
    rw [e]
    refine jouk_eq (by rw [hn]; exact hg1.le) ?_ (Or.inl (by rw [hn]; exact hg1))
    rw [← e, ofReal_im]
  show pt ((p : ℂ) + (ρ : ℂ) * semiRoot ε (0 + (semiShift p ρ ε : ℂ))) = pt 0
  have hρ0 : (ρ : ℂ) ≠ 0 := ofReal_ne_zero.2 hρ.ne'
  have hp0 : (p : ℂ) ≠ 0 := ofReal_ne_zero.2 hp
  have hroot : semiRoot ε ((semiShift p ρ ε : ℝ) : ℂ) = -(p : ℂ) / (ρ : ℂ) := by
    rcases hε with h | h
    · rw [semiRoot, if_pos h, hj, hg, if_pos h]
      push_cast
      rw [inv_div, neg_div]
    · have hne : ¬ ε = 1 := by rw [h]; norm_num
      rw [semiRoot, if_neg hne, hj, hg, if_neg hne]
      push_cast
      rfl
  rw [zero_add, hroot, mul_div_cancel₀ _ hρ0, add_neg_cancel]

/-- **The partition is valid** as soon as the chord is good and bounded, the marks miss the gate,
and the middle point of the gate has clearance. -/
theorem semiPartition_validW {d : ChordData} (hd : d.good) {N : ℕ} {B δ : ℝ}
    (hb : d.bounded N B) (hδ : 0 < δ) {p ρ ε a : ℝ} (hε : ε = 1 ∨ ε = -1) (hρ : 0 < ρ)
    (hp : p ≠ 0) (hin : ε * |p| < ε * ρ) (ha : a ∈ Icc (min δ 1) 1)
    (h0 : |p| ∉ Icc (ρ * Real.exp (-(4 * Real.pi * a))) (ρ * Real.exp (4 * Real.pi * a)))
    (hm : ∀ x ∈ d.w.marks,
      |x - p| ∉ Icc (ρ * Real.exp (-(4 * Real.pi * a))) (ρ * Real.exp (4 * Real.pi * a)))
    {r : ℝ} (hr : 0 < r)
    (hbr : ∀ v ∈ ball (value (d.f (pt ((p : ℂ) + (ρ : ℂ) * I)))) r, pt v ∈ d.region)
    (hcl : δ * ‖value (d.f (pt ((p : ℂ) + (ρ : ℂ) * I)))‖ ≤ Real.pi * r / 2) :
    Partition.validW (semiPartition d p ρ ε a) N B δ := by
  have hpt : Continuous pt := OnePoint.continuous_coe
  have hopen : ∀ s : Set ℂ, IsOpen s → IsOpen (pt '' s) := fun s hs =>
    OnePoint.isOpenEmbedding_coe.isOpenMap s hs
  have ha0 : 0 < a := lt_of_lt_of_le (lt_min hδ one_pos) ha.1
  have hpi := Real.pi_pos
  have hclear : clearW (semiGate p ρ ε a) d δ :=
    semiGate_clearW hd hδ hε hρ ha h0 hm hr hbr hcl
  set c := semiShift p ρ ε with hc
  set core := semiCore p ρ ε c with hcore
  have hbij : BijOn core half (pt '' semiSide p ρ ε) := semiCore_bijOn hε hρ
  have hcom : (semiPartition d p ρ ε a).common = pt '' semiSide p ρ ε := hbij.image_eq
  have hcont : ContinuousOn core (closure half) := continuousOn_semiCore hε hρ
  have hHc : IsConnected QuantumZipper.H :=
    (convex_halfSpace_im_gt 0).isConnected ⟨I, by show (0 : ℝ) < I.im; simp⟩
  have hhalf : IsRegion half := ⟨hopen _ N1_1.isOpen_H, hHc.image _ hpt.continuousOn⟩
  have hside : ∀ e : ℝ, IsOpen {z : ℂ | 0 < z.im ∧ e * ‖z - p‖ < e * ρ} := fun e =>
    (isOpen_lt continuous_const continuous_im).inter
      (isOpen_lt
      (continuous_const.mul (continuous_id.sub (continuous_const (y := (p : ℂ)))).norm)
      continuous_const)
  have hreg : IsRegion (pt '' semiSide p ρ ε) :=
    ⟨hopen _ (hside ε), hbij.image_eq ▸ hhalf.2.image _ (hcont.mono subset_closure)⟩
  have hdiff : ∀ z, pt z ∈ half → core (pt z) ≠ pole → DifferentiableAt ℂ (localCoord core) z := by
    rintro z ⟨z', hz', e⟩ -
    obtain rfl := OnePoint.coe_injective e
    have e2 : localCoord core = fun z => (p : ℂ) + (ρ : ℂ) * semiRoot ε (z + c) := rfl
    rw [e2]
    have hi : 0 < (z' + (c : ℂ)).im := by
      rw [add_im, ofReal_im, add_zero]
      exact hz'
    exact (((differentiableAt_semiRoot hi).comp z' (differentiableAt_id.add_const (c : ℂ))
      ).const_mul (ρ : ℂ)).const_add (p : ℂ)
  have hchart : StripChart core (pt '' semiSide p ρ ε) (pt 0) (core pole) :=
    ⟨⟨⟨⟨hhalf, hreg, hbij, hcont.mono subset_closure, hdiff⟩, hcont⟩,
      semiCore_zero hε hρ hp hin, rfl⟩, injOn_semiCore hε hρ⟩
  have hnorm : ∀ z : ℂ, ‖semiPt p ρ ε a z - p‖ = ρ * Real.exp (ε * Real.pi * (a * z.re)) :=
    fun z => norm_semiPt_sub hε hρ.le z
  -- the wall is the half circle
  have hwall : ∀ z : ℂ, 0 < z.im → ‖z - p‖ = ρ → pt z ∈ (semiPartition d p ρ ε a).wall := by
    intro z hz hzρ
    set θ := Complex.arg (z - p) with hθ
    have hzp : (z - (p : ℂ)).im = z.im := by rw [sub_im, ofReal_im, sub_zero]
    have hθ0 : 0 ≤ θ := Complex.arg_nonneg_iff.2 (by rw [hzp]; exact hz.le)
    have hθ1 : θ ≤ Real.pi := Complex.arg_le_pi _
    have hz' : (p : ℂ) + (ρ : ℂ) * Complex.exp ((θ : ℂ) * I) = z := by
      have h := Complex.norm_mul_exp_arg_mul_I (z - p)
      rw [hzρ, ← hθ] at h
      rw [h, add_sub_cancel]
    set t : ℝ := if ε = 1 then θ / Real.pi else 1 - θ / Real.pi with ht
    have ht0 : 0 ≤ θ / Real.pi := div_nonneg hθ0 hpi.le
    have ht1 : θ / Real.pi ≤ 1 := (div_le_one hpi).2 hθ1
    have htm : t ∈ Icc (0 : ℝ) 1 := by
      rw [ht]
      split
      · exact ⟨ht0, ht1⟩
      · exact ⟨by linarith, by linarith⟩
    refine mem_iUnion.2 ⟨0, ⟨0, t⟩, ⟨⟨by norm_num, htm⟩, rfl⟩, ?_⟩
    show pt (semiPt p ρ ε a ⟨0, t⟩) = pt z
    refine congrArg pt ?_
    have hπ : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.2 hpi.ne'
    have e0 : (⟨0, t⟩ : ℂ).re = 0 := rfl
    have e1 : (⟨0, t⟩ : ℂ).im = t := rfl
    rcases hε with h | h
    · have htv : t = θ / Real.pi := by rw [ht, if_pos h]
      have e : (((ε * Real.pi : ℝ)) : ℂ) * (((a * (0 : ℝ) : ℝ) : ℂ) + (t : ℂ) * I) =
          (θ : ℂ) * I := by
        rw [h, htv]
        push_cast
        field_simp
        ring
      rw [semiPt, e0, e1, e, h, one_mul]
      exact hz'
    · have hne : ¬ ε = 1 := by rw [h]; norm_num
      have htv : t = 1 - θ / Real.pi := by rw [ht, if_neg hne]
      have e : (((ε * Real.pi : ℝ)) : ℂ) * (((a * (0 : ℝ) : ℝ) : ℂ) + (t : ℂ) * I) =
          (θ : ℂ) * I - (Real.pi : ℂ) * I := by
        rw [h, htv]
        push_cast
        field_simp
        ring
      rw [semiPt, e0, e1, e, Complex.exp_sub, Complex.exp_pi_mul_I, h, ← hz']
      push_cast
      ring
  have hwall' : ∀ q ∈ (semiPartition d p ρ ε a).wall, q ∉ pt '' {z : ℂ | ‖z - p‖ ≠ ρ} := by
    intro q hq ⟨z, hz, e⟩
    obtain ⟨i, w, hw, h⟩ := mem_iUnion.1 hq
    have h' : semiPt p ρ ε a w = z := OnePoint.coe_injective (h.trans e.symm)
    refine hz ?_
    rw [← h', hnorm, hw.2, mul_zero, mul_zero, Real.exp_zero, mul_one]
  have hsub : pt '' semiSide p ρ ε ⊆ half \ (semiPartition d p ρ ε a).wall := by
    rintro q ⟨z, hz, rfl⟩
    refine ⟨mem_image_of_mem pt hz.1, fun h => hwall' _ h ⟨z, fun e => ?_, rfl⟩⟩
    have h2 := hz.2
    rw [e] at h2
    exact lt_irrefl _ h2
  have hcomp : IsComp (half \ (semiPartition d p ρ ε a).wall) (pt '' semiSide p ρ ε) := by
    obtain ⟨z0, hz0⟩ := hreg.2.nonempty
    refine ⟨z0, hsub hz0, Subset.antisymm
      (hreg.2.isPreconnected.subset_connectedComponentIn hz0 hsub) ?_⟩
    have hs2 : {z : ℂ | 0 < z.im ∧ (-ε) * ‖z - p‖ < (-ε) * ρ} =
        {z : ℂ | 0 < z.im ∧ ε * ρ < ε * ‖z - p‖} := by
      ext z
      simp only [mem_setOf_eq, neg_mul, neg_lt_neg_iff]
    refine (isPreconnected_connectedComponentIn).subset_left_of_subset_union (hreg.1)
      (hopen _ (hs2 ▸ hside (-ε))) ?_ ?_ ⟨z0, mem_connectedComponentIn (hsub hz0), hz0⟩
    · refine disjoint_left.2 fun q ⟨z, hz, e⟩ ⟨w, hw, e'⟩ => ?_
      obtain rfl := OnePoint.coe_injective (e'.trans e.symm)
      exact lt_asymm hz.2 hw.2
    · intro q hq
      obtain ⟨⟨z, hz, rfl⟩, hnw⟩ := connectedComponentIn_subset _ _ hq
      have hz' : 0 < z.im := hz
      have hne : ε * ‖z - p‖ ≠ ε * ρ := by
        intro h
        have hε0 : ε ≠ 0 := by rcases hε with rfl | rfl <;> norm_num
        exact hnw (hwall z hz' (mul_left_cancel₀ hε0 h))
      rcases lt_or_gt_of_ne hne with h | h
      · exact Or.inl (mem_image_of_mem pt ⟨hz', h⟩)
      · exact Or.inr (mem_image_of_mem pt ⟨hz', h⟩)
  refine ⟨hd, hb, fun _ => hclear, fun i j h => absurd (Subsingleton.elim i j) h, ?_, ?_, ?_⟩
  · rw [hcom]
    exact hchart
  · rw [hcom]
    exact hcomp
  · intro i z hz
    rw [hcom]
    have hzH : 0 < (semiPt p ρ ε a z).im := by
      have h := hclear.2.2.1 hz
      obtain ⟨w, hw, e⟩ := h
      have e' : w = semiPt p ρ ε a z := OnePoint.coe_injective e
      exact e' ▸ hw
    have hmem : semiGate p ρ ε a z ∈ pt '' semiSide p ρ ε ↔ ε * ‖semiPt p ρ ε a z - p‖ < ε * ρ := by
      refine ⟨fun ⟨w, hw, e⟩ => ?_, fun h => mem_image_of_mem pt ⟨hzH, h⟩⟩
      have e' : w = semiPt p ρ ε a z := OnePoint.coe_injective e
      exact e' ▸ hw.2
    show semiGate p ρ ε a z ∈ pt '' semiSide p ρ ε ↔ z.re < 0
    rw [hmem, hnorm]
    have hk : 0 < Real.pi * a := mul_pos hpi ha0
    rcases hε with rfl | rfl
    · rw [one_mul, one_mul, one_mul, mul_lt_iff_lt_one_right hρ, Real.exp_lt_one_iff,
        ← mul_assoc]
      exact ⟨fun h => neg_of_mul_neg_right h hk.le, fun h => mul_neg_of_pos_of_neg hk h⟩
    · simp only [neg_one_mul, neg_mul, one_mul, neg_lt_neg_iff]
      rw [lt_mul_iff_one_lt_right hρ, Real.one_lt_exp_iff, neg_pos, ← mul_assoc]
      exact ⟨fun h => neg_of_mul_neg_right h hk.le, fun h => mul_neg_of_pos_of_neg hk h⟩

end Lib.N11_4
end IGBlueprint
