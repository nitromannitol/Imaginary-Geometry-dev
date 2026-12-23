import IGBlueprint.Lib.N23_1FinFlow
import IGBlueprint.Lib.N24_5Ray
import IGBlueprint.Lib.RadSewC

/-!
# A radial tip which returns to nothing does not disconnect the disc

If after every rational restart the tip stays inside the open disc at positive times, then the tip is injective
(`tip_injective`) and the domain at every time is the disc without the tips (`dom_eq`). For the second statement the
disc without one point is mapped to the plane without `0` so that the tips together with `0` become an arc.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric Function
open scoped NNReal

namespace IGBlueprint.Lib.N39_2Fin
open IGBlueprint IGBlueprint.Lib RadSew N23_1Fin

/-- The tip stays inside after every rational restart. -/
def Stays (W : Angle) : Prop := ∀ u : ℚ, ∀ t : ℝ≥0, 0 < t → radialTip (shiftW W (u : ℝ).toNNReal) t ∈ D

variable {W : Angle}

theorem tip_mem (h : Stays W) {t : ℝ≥0} (ht : 0 < t) : radialTip W t ∈ D := by
  have h1 := h 0 t ht
  have h2 : shiftW W ((0 : ℚ) : ℝ).toNNReal = W := by
    funext s
    simp [shiftW]
  rwa [h2] at h1

theorem dom_cc (hA : AllGen W) (t : ℝ≥0) :
    radialDomain W t = connectedComponentIn (D \ radialTip W '' Icc 0 t) 0 := (hA.gen0 t).2.2.2.2.2

theorem tip_injective (hA : AllGen W) (h : Stays W) : Function.Injective (radialTip W) := by
  have key : ∀ u v : ℝ≥0, u < v → radialTip W u ≠ radialTip W v := by
    intro u v huv he
    obtain ⟨c, hc1, hc2⟩ := exists_rat_btwn (NNReal.coe_lt_coe.2 huv)
    let d : ℝ≥0 := (c : ℝ).toNNReal
    have hd : (d : ℝ) = c := Real.coe_toNNReal _ (u.coe_nonneg.trans hc1.le)
    have h1 : d < v := by rw [← NNReal.coe_lt_coe, hd]; exact hc2
    have h2 : u ≤ d := by rw [← NNReal.coe_le_coe, hd]; exact hc1.le
    have h3 := radialTip_add hA.cont (s := d) (r := v - d) (hA.gen0 d).1 (hA.gen d _).1
    rw [add_tsub_cancel_of_le h1.le] at h3
    have h4 : radialTip W v ∈ radialDomain W d := by
      rw [h3]
      exact (hA.gen0 d).2.2.1.mapsTo (h c _ (tsub_pos_of_lt h1))
    rw [dom_cc hA, ← he] at h4
    exact (connectedComponentIn_subset _ _ h4).2 ⟨u, ⟨zero_le, h2⟩, rfl⟩
  intro u v he
  rcases lt_trichotomy u v with h1 | h1 | h1
  · exact absurd he (key u v h1)
  · exact h1
  · exact absurd he.symm (key v u h1)

/-! ### The change of coordinates -/

/-- The denominator of `opn`. -/
def dn (a z : ℂ) : ℂ := z * (1 - ‖a‖ : ℝ) - (1 - ‖z‖ : ℝ) * a

/-- The disc without `a` in the plane without `0`. The circle goes to `0`. -/
def opn (a z : ℂ) : ℂ := (1 - ‖z‖ : ℝ) / dn a z

/-- The inverse of `opn`. -/
def cls (a u : ℂ) : ℂ :=
  let q := (a + u⁻¹) / (1 - ‖a‖ : ℝ)
  q / (1 + ‖q‖ : ℝ)

theorem scale_inj {a z : ℂ} (hz : ‖z‖ ≤ 1) (ha : ‖a‖ < 1) (h : z * (1 - ‖a‖ : ℝ) = (1 - ‖z‖ : ℝ) * a) : z = a := by
  have h1 := congrArg norm h
  rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg (by linarith),
    Real.norm_of_nonneg (by linarith)] at h1
  have h2 : ‖z‖ = ‖a‖ := by linarith
  rw [h2, mul_comm] at h
  exact mul_left_cancel₀ (Complex.ofReal_ne_zero.2 (by linarith)) h

theorem dn_ne {a z : ℂ} (hz : ‖z‖ ≤ 1) (ha : ‖a‖ < 1) (hza : z ≠ a) : dn a z ≠ 0 := fun h =>
  hza (scale_inj hz ha (sub_eq_zero.1 h))

theorem opn_circle {a z : ℂ} (hz : ‖z‖ = 1) : opn a z = 0 := by simp [opn, hz]

theorem opn_ne {a z : ℂ} (hz : ‖z‖ < 1) (ha : ‖a‖ < 1) (hza : z ≠ a) : opn a z ≠ 0 :=
  div_ne_zero (Complex.ofReal_ne_zero.2 (by linarith)) (dn_ne hz.le ha hza)

theorem cls_opn {a z : ℂ} (hz : ‖z‖ < 1) (ha : ‖a‖ < 1) : cls a (opn a z) = z := by
  have h1 : ((1 - ‖z‖ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (by linarith)
  have h2 : ((1 - ‖a‖ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (by linarith)
  have h3 : (a + (opn a z)⁻¹) / (1 - ‖a‖ : ℝ) = z / (1 - ‖z‖ : ℝ) := by
    rw [opn, inv_div, div_eq_div_iff h2 h1, add_mul, div_mul_cancel₀ _ h1, dn]
    ring
  have h4 : ‖z / ((1 - ‖z‖ : ℝ) : ℂ)‖ = ‖z‖ / (1 - ‖z‖) := by
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
  have h5 : (1 + ‖z‖ / (1 - ‖z‖) : ℝ) = 1 / (1 - ‖z‖) := by
    have : (1 - ‖z‖) ≠ 0 := by linarith
    field_simp
    ring
  simp only [cls]
  rw [h3, h4, h5, Complex.ofReal_div, Complex.ofReal_one, div_div, mul_one_div_cancel h1, div_one]

theorem cls_mem (a u : ℂ) : ‖cls a u‖ < 1 := by
  simp only [cls]
  set q := (a + u⁻¹) / ((1 - ‖a‖ : ℝ) : ℂ)
  have h0 : 0 < 1 + ‖q‖ := by positivity
  rw [norm_div, Complex.norm_real, Real.norm_of_nonneg h0.le, div_lt_one h0]
  linarith

theorem opn_cls {a u : ℂ} (ha : ‖a‖ < 1) : opn a (cls a u) = u := by
  have h2 : ((1 - ‖a‖ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (by linarith)
  set q := (a + u⁻¹) / ((1 - ‖a‖ : ℝ) : ℂ) with hq
  have h0 : 0 < 1 + ‖q‖ := by positivity
  have h0' : ((1 + ‖q‖ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 h0.ne'
  have h1 : cls a u = q / (1 + ‖q‖ : ℝ) := rfl
  have h3 : (1 - ‖cls a u‖ : ℝ) = 1 / (1 + ‖q‖) := by
    rw [h1, norm_div, Complex.norm_real, Real.norm_of_nonneg h0.le]
    field_simp
    ring
  have h4 : dn a (cls a u) = u⁻¹ / (1 + ‖q‖ : ℝ) := by
    have h5 : q * ((1 - ‖a‖ : ℝ) : ℂ) = a + u⁻¹ := by rw [hq, div_mul_cancel₀ _ h2]
    rw [dn, h3, h1, Complex.ofReal_div, Complex.ofReal_one, div_mul_eq_mul_div, h5]
    ring
  rw [opn, h4, h3, Complex.ofReal_div, Complex.ofReal_one, div_div_div_cancel_right₀ h0', one_div, inv_inv]

theorem continuousOn_opn {a : ℂ} (ha : ‖a‖ < 1) : ContinuousOn (opn a) (closedBall 0 1 \ {a}) := by
  have h1 : Continuous fun z : ℂ => ((1 - ‖z‖ : ℝ) : ℂ) := Complex.continuous_ofReal.comp (continuous_const.sub continuous_norm)
  refine h1.continuousOn.div ?_ fun z hz => dn_ne (mem_closedBall_zero_iff.1 hz.1) ha hz.2
  exact ((continuous_id.mul continuous_const).sub (h1.mul continuous_const)).continuousOn

theorem continuousOn_cls (a : ℂ) : ContinuousOn (cls a) {0}ᶜ := by
  have h1 : ContinuousOn (fun u : ℂ => (a + u⁻¹) / ((1 - ‖a‖ : ℝ) : ℂ)) {0}ᶜ :=
    (continuousOn_const.add continuousOn_inv₀).div_const _
  refine h1.div (Complex.continuous_ofReal.comp_continuousOn (continuousOn_const.add h1.norm)) fun u _ => ?_
  exact Complex.ofReal_ne_zero.2 (by positivity)

/-- **The domain is the disc without the tips.** -/
theorem dom_eq (hA : AllGen W) (h : Stays W) (h0 : radialTip W 0 ∈ circle) (τ : ℝ≥0) :
    radialDomain W τ = D \ radialTip W '' Icc 0 τ := by
  have hcirc : ‖radialTip W 0‖ = 1 := mem_sphere_zero_iff_norm.1 h0
  have hcc := dom_cc hA τ
  refine Subset.antisymm (by rw [hcc]; exact connectedComponentIn_subset _ _) ?_
  rintro z ⟨hzD, hzA⟩
  have hz0D : (0 : ℂ) ∈ radialDomain W τ := (hA.gen0 τ).2.2.1.image_eq ▸
    ⟨0, mem_ball_self one_pos, radialInv_zero (hA.cont.comp continuous_real_toNNReal).continuousOn⟩
  have h0A : (0 : ℂ) ∈ D \ radialTip W '' Icc 0 τ := by
    rw [hcc] at hz0D; exact connectedComponentIn_subset _ _ hz0D
  rcases eq_or_ne τ 0 with rfl | hτ
  · rw [hcc]
    have h1 : D \ radialTip W '' Icc 0 0 = D := by
      refine Subset.antisymm sdiff_subset fun v hv => ⟨hv, ?_⟩
      rintro ⟨t, ht, rfl⟩
      rw [show t = 0 from le_antisymm ht.2 ht.1] at hv
      exact absurd (mem_ball_zero_iff.1 hv) (by rw [hcirc]; exact lt_irrefl _)
    rw [h1]
    exact (convex_ball (0 : ℂ) 1).isPreconnected.subset_connectedComponentIn (mem_ball_self one_pos) subset_rfl hzD
  have hτ0 : (0 : ℝ) < τ := NNReal.coe_pos.2 (pos_iff_ne_zero.2 hτ)
  -- the point sent to infinity
  obtain ⟨a, ha, ha0, haz⟩ : ∃ a ∈ D \ radialTip W '' Icc 0 τ, a ≠ 0 ∧ a ≠ z := by
    have hO : IsOpen (radialDomain W τ) := RadGen.isOpen_radialDomain (hA.cont.comp continuous_real_toNNReal).continuousOn
    have h1 : (radialDomain W τ).Infinite := infinite_of_mem_nhds 0 (hO.mem_nhds hz0D)
    obtain ⟨a, ha, h2⟩ := h1.exists_notMem_finite (toFinite ({0, z} : Set ℂ))
    simp only [mem_insert_iff, mem_singleton_iff, not_or] at h2
    exact ⟨a, by rw [hcc] at ha; exact connectedComponentIn_subset _ _ ha, h2.1, h2.2⟩
  have ha1 : ‖a‖ < 1 := mem_ball_zero_iff.1 ha.1
  let e : ℝ → ℝ≥0 := fun x => (τ * x).toNNReal
  have he : ∀ x ∈ Icc (0 : ℝ) 1, e x ∈ Icc 0 τ := fun x hx => ⟨zero_le, by
    rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ (mul_nonneg hτ0.le hx.1)]
    nlinarith [hx.2]⟩
  have he' : ∀ t ∈ Icc 0 τ, ∃ x ∈ Icc (0 : ℝ) 1, e x = t := fun t ht => ⟨t / τ, ⟨by positivity,
    (div_le_one hτ0).2 (NNReal.coe_le_coe.2 ht.2)⟩, by
      simp only [e]
      rw [mul_div_cancel₀ _ hτ0.ne', Real.toNNReal_coe]⟩
  have hD : ∀ t, radialTip W t ∈ closedBall (0 : ℂ) 1 := fun t => by
    have := tip_mem_closure hA.cont (hA.gen0 t)
    rwa [D, closure_ball _ one_ne_zero] at this
  have hne : ∀ t ∈ Icc 0 τ, radialTip W t ≠ a := fun t ht h1 => ha.2 ⟨t, ht, h1⟩
  let g : ℝ → ℂ := fun x => opn a (radialTip W (e x))
  have hgc : ContinuousOn g (Icc 0 1) := (continuousOn_opn ha1).comp
    (hA.tip0.comp (continuous_real_toNNReal.comp (continuous_const.mul continuous_id))).continuousOn
    fun x hx => ⟨hD _, hne _ (he x hx)⟩
  have hin : ∀ t, t ≠ 0 → ‖radialTip W t‖ < 1 := fun t ht => mem_ball_zero_iff.1 (tip_mem h (pos_iff_ne_zero.2 ht))
  have hinj : ∀ t ∈ Icc 0 τ, ∀ t' ∈ Icc 0 τ, opn a (radialTip W t) = opn a (radialTip W t') → t = t' := by
    intro t ht t' ht' h1
    rcases eq_or_ne t 0 with rfl | h2 <;> rcases eq_or_ne t' 0 with rfl | h3
    · rfl
    · rw [opn_circle hcirc] at h1
      exact absurd h1.symm (opn_ne (hin _ h3) ha1 (hne _ ht'))
    · rw [opn_circle hcirc] at h1
      exact absurd h1 (opn_ne (hin _ h2) ha1 (hne _ ht))
    · have h4 := congrArg (cls a) h1
      rw [cls_opn (hin _ h2) ha1, cls_opn (hin _ h3) ha1] at h4
      exact tip_injective hA h h4
  have hgi : InjOn g (Icc 0 1) := fun x hx x' hx' h1 => by
    have h2 := hinj _ (he x hx) _ (he x' hx') h1
    have h3 := (Real.toNNReal_eq_toNNReal_iff (mul_nonneg hτ0.le hx.1) (mul_nonneg hτ0.le hx'.1)).1 h2
    exact mul_left_cancel₀ hτ0.ne' h3
  have hoff : ∀ v ∈ D \ radialTip W '' Icc 0 τ, v ≠ a → opn a v ∉ g '' Icc 0 1 := by
    rintro v ⟨hv, hvA⟩ hva ⟨x, hx, hxv⟩
    have hv1 := mem_ball_zero_iff.1 hv
    rcases eq_or_ne (e x) 0 with h2 | h2
    · simp only [g, h2, opn_circle hcirc] at hxv
      exact opn_ne hv1 ha1 hva hxv.symm
    · have h4 := congrArg (cls a) hxv
      rw [cls_opn (hin _ h2) ha1, cls_opn hv1 ha1] at h4
      exact hvA ⟨_, he x hx, h4⟩
  have h0g : (0 : ℂ) ∈ g '' Icc 0 1 := by
    obtain ⟨x, hx, hx0⟩ := he' 0 ⟨le_rfl, zero_le⟩
    exact ⟨x, hx, by simp only [g, hx0, opn_circle hcirc]⟩
  have hcon := N24_5Ray.mem_cc_of_arc hgc hgi (hoff 0 h0A ha0.symm) (hoff z ⟨hzD, hzA⟩ haz.symm)
  set G := connectedComponentIn (g '' Icc 0 1)ᶜ (opn a 0)
  have hGs : G ⊆ (g '' Icc 0 1)ᶜ := connectedComponentIn_subset _ _
  have hG0 : ∀ u ∈ G, u ≠ 0 := fun u hu h1 => hGs hu (h1 ▸ h0g)
  have hS : IsPreconnected (cls a '' G) := isPreconnected_connectedComponentIn.image _
    ((continuousOn_cls a).mono fun u hu => hG0 u hu)
  have hSs : cls a '' G ⊆ D \ radialTip W '' Icc 0 τ := by
    rintro _ ⟨u, hu, rfl⟩
    refine ⟨mem_ball_zero_iff.2 (cls_mem a u), ?_⟩
    rintro ⟨t, ht, htu⟩
    obtain ⟨x, hx, hxt⟩ := he' t ht
    refine hGs hu ⟨x, hx, ?_⟩
    simp only [g]
    rw [hxt, htu, opn_cls ha1]
  have h1 : (0 : ℂ) ∈ cls a '' G := ⟨_, mem_connectedComponentIn (hoff 0 h0A ha0.symm),
    cls_opn (by simp) ha1⟩
  have h2 : z ∈ cls a '' G := ⟨_, hcon, cls_opn (mem_ball_zero_iff.1 hzD) ha1⟩
  rw [hcc]
  exact hS.subset_connectedComponentIn h1 hSs h2

end IGBlueprint.Lib.N39_2Fin
