import IGBlueprint.Lib.N11_1WidFrm
import IGBlueprint.Lib.N11_1WidBase

/-! # Node 11.1 for wider gates: gates of one common shape

Let the gate `i` have the width `a i` (`Width`), with `1 ≤ Hh * a i`. In the unit `1 / Hh` its rectangle is
`|re| < 4 Hh a i`, `0 < im < Hh`. `tallP` keeps only `|re| < 4` of it. All gates then have the shape `8 : Hh`. The
walls and the reading of a curve do not change, and the excluded rectangles are smaller.
`width_unique`: the width of a gate is determined by its physical place. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped Classical

namespace IGBlueprint.Lib.N11_1Wid

open IGBlueprint
open IGBlueprint.Lib.N11_1FinFin (rect_rails)
open IGBlueprint.Lib.Wid (Hh one_le_Hh Hh_pos Hh_ne Tall)

variable {n : ℕ} {P P' : Partition n} {N N' : ℕ} {B δ δ' a a' : ℝ}

/-- The gate `i` has the width `a`. -/
def Width (P : Partition n) (δ : ℝ) (i : Fin n) (a : ℝ) : Prop :=
  0 < a ∧ DifferentiableOn ℂ (value ∘ P.gate i ∘ stretch a) {z : ℂ | |z.re| < 4 * a ∧ z.im ∈ Ioo 0 1} ∧
    δ ≤ ‖deriv (value ∘ P.d.f ∘ P.gate i ∘ stretch a) rCenter‖ /
      ‖(value ∘ P.d.f ∘ P.gate i ∘ stretch a) rCenter‖

theorem exists_width (h : Partition.valid' P N B δ) (i : Fin n) : ∃ a ∈ Icc (min δ 1) 1, Width P δ i a := by
  obtain ⟨-, -, -, -, a, h1, h2, h3, h4⟩ := h.2.2.1 i
  exact ⟨a, h1, h2, h3, h4⟩

theorem rCenter_re : rCenter.re = 0 := by simp [rCenter]
theorem rCenter_im : rCenter.im = 1 / 2 := by simp [rCenter]

theorem rCenter_rect : rCenter ∈ rect :=
  ⟨by rw [rCenter_re]; norm_num, by rw [rCenter_im]; norm_num⟩

theorem isOpen_rect : IsOpen rect :=
  (isOpen_lt (continuous_abs.comp Complex.continuous_re) continuous_const).inter
    (isOpen_Ioo.preimage Complex.continuous_im)

theorem stretch_center (a : ℝ) : stretch a rCenter = rCenter :=
  Complex.ext (by show rCenter.re / a = _; rw [rCenter_re, zero_div]) rfl

theorem stretch_cont (a : ℝ) : Continuous (stretch a) := by
  have e : stretch a = fun z => (((z.re / a : ℝ) : ℂ) + ((z.im : ℝ) : ℂ) * Complex.I) := by
    funext z; exact (Complex.mk_eq_add_mul_I _ _)
  rw [e]
  exact (Complex.continuous_ofReal.comp (Complex.continuous_re.div_const a)).add
    ((Complex.continuous_ofReal.comp Complex.continuous_im).mul continuous_const)

/-- The derivatives in two directions which are read at the same places. -/
theorem same_dir {i : Fin n} (he : EqOn (P.place i) (P'.place i) withRails) (hδ : 0 < δ) (hδ' : 0 < δ')
    (h : Width P δ i a) (h' : Width P' δ' i a') {v w : ℂ}
    (hw : ∀ t : ℝ, stretch a (rCenter + t * w) = stretch a' (rCenter + t * v)) :
    deriv (value ∘ P.d.f ∘ P.gate i ∘ stretch a) rCenter * w =
      deriv (value ∘ P'.d.f ∘ P'.gate i ∘ stretch a') rCenter * v := by
  have key : ∀ {Q : Partition n} {η b : ℝ}, 0 < η → Width Q η i b → ∀ u : ℂ,
      HasDerivAt (fun t : ℝ => (value ∘ Q.d.f ∘ Q.gate i ∘ stretch b) (rCenter + t * u))
        (deriv (value ∘ Q.d.f ∘ Q.gate i ∘ stretch b) rCenter * u) 0 := by
    intro Q η b hη hQ u
    have h1 : deriv (value ∘ Q.d.f ∘ Q.gate i ∘ stretch b) rCenter ≠ 0 := fun h0 => by
      have := hQ.2.2
      rw [h0, norm_zero, zero_div] at this
      linarith
    have h2 := (differentiableAt_of_deriv_ne_zero h1).hasDerivAt
    have h3 : HasDerivAt (fun t : ℂ => rCenter + t * u) u ((0 : ℝ) : ℂ) := by
      simpa using ((hasDerivAt_id (((0 : ℝ) : ℂ))).mul_const u).const_add rCenter
    have h4 : HasDerivAt (value ∘ Q.d.f ∘ Q.gate i ∘ stretch b)
        (deriv (value ∘ Q.d.f ∘ Q.gate i ∘ stretch b) rCenter) (rCenter + ((0 : ℝ) : ℂ) * u) := by
      simpa using h2
    exact (HasDerivAt.comp ((0 : ℝ) : ℂ) h4 h3).comp_ofReal
  have h1 := key hδ h w
  have h2 := key hδ' h' v
  refine h1.unique (h2.congr_of_eventuallyEq ?_)
  have h3 : Continuous fun t : ℝ => stretch a' (rCenter + t * v) :=
    (stretch_cont a').comp (continuous_const.add (Complex.continuous_ofReal.mul continuous_const))
  have h4 : ∀ᶠ t : ℝ in 𝓝 0, stretch a' (rCenter + t * v) ∈ rect := by
    refine h3.continuousAt.eventually (isOpen_rect.mem_nhds ?_)
    simpa [stretch_center] using rCenter_rect
  filter_upwards [h4] with t ht
  show value (P.place i (stretch a (rCenter + t * w))) = value (P'.place i (stretch a' (rCenter + t * v)))
  rw [hw, he (rect_rails ht)]

/-- **The width of a gate is determined by its place.** -/
theorem width_unique {i : Fin n} (he : EqOn (P.place i) (P'.place i) withRails) (hδ : 0 < δ) (hδ' : 0 < δ')
    (h : Width P δ i a) (h' : Width P' δ' i a') : a = a' := by
  have ha := h.1.ne'
  have ha' := h'.1.ne'
  have h1 := same_dir he hδ hδ' h h' (v := Complex.I) (w := Complex.I) fun t => by
    simp [stretch, rCenter_re]
  have h2 := same_dir he hδ hδ' h h' (v := 1) (w := ((a / a' : ℝ) : ℂ)) fun t => by
    have : a' * a ≠ 0 := mul_ne_zero ha' ha
    simp only [stretch, Complex.add_re, Complex.add_im, Complex.re_ofReal_mul, Complex.im_ofReal_mul,
      Complex.ofReal_re, Complex.ofReal_im, rCenter_re, zero_add, mul_one]
    apply Complex.ext
    · show t * (a / a') / a = t / a'
      field_simp
    · show rCenter.im + t * 0 = rCenter.im + 0
      rw [mul_zero]
  have h3 := mul_right_cancel₀ Complex.I_ne_zero h1
  have h0 : deriv (value ∘ P.d.f ∘ P.gate i ∘ stretch a) rCenter ≠ 0 := fun h0 => by
    have := h.2.2
    rw [h0, norm_zero, zero_div] at this
    linarith
  rw [← h3, mul_one] at h2
  have h4 : ((a / a' : ℝ) : ℂ) = 1 := mul_left_cancel₀ h0 (by rw [h2, mul_one])
  exact (div_eq_one_iff_eq ha').1 (by exact_mod_cast h4)

/-! ### The change of the coordinate -/

variable [Tall]

/-- The coordinate of the tall rectangle in the old rectangle. -/
def sig (a : ℝ) (z : ℂ) : ℂ := ⟨z.re / (Hh * a), z.im / Hh⟩

theorem sig_eq (a : ℝ) (z : ℂ) : sig a z = stretch a (((Hh⁻¹ : ℝ) : ℂ) * z) := by
  apply Complex.ext
  · simp only [sig, stretch, Complex.re_ofReal_mul]
    rw [div_mul_eq_div_div]; ring
  · simp only [sig, stretch, Complex.im_ofReal_mul]; ring

theorem sig_cont (a : ℝ) : Continuous (sig a) := by
  have e : sig a = fun z => stretch a (((Hh⁻¹ : ℝ) : ℂ) * z) := funext (sig_eq a)
  rw [e]; exact (stretch_cont a).comp (continuous_const.mul continuous_id)

theorem sig_re_lt (ha : 1 ≤ Hh * a) {z : ℂ} (hz : |z.re| < 4) : |(sig a z).re| < 4 := by
  show |z.re / (Hh * a)| < 4
  rw [abs_div, abs_of_pos (by linarith : 0 < Hh * a), div_lt_iff₀ (by linarith)]
  linarith

theorem sig_im (a : ℝ) (z : ℂ) : (sig a z).im = z.im / Hh := rfl

theorem sig_im_iff (a : ℝ) (z : ℂ) : (sig a z).im ∈ Ioo (0 : ℝ) 1 ↔ z.im ∈ Ioo 0 Hh := by
  rw [sig_im, mem_Ioo, mem_Ioo, div_lt_one Hh_pos, div_pos_iff_of_pos_right Hh_pos]

theorem sig_im_iff' (a : ℝ) (z : ℂ) : (sig a z).im ∈ Icc (0 : ℝ) 1 ↔ z.im ∈ Icc 0 Hh := by
  rw [sig_im, mem_Icc, mem_Icc, div_le_one Hh_pos, le_div_iff₀ Hh_pos, zero_mul]

theorem sig_rails (ha : 1 ≤ Hh * a) : MapsTo (sig a) Wid.withRails withRails := fun z hz =>
  ⟨sig_re_lt ha hz.1, (sig_im_iff' a z).2 hz.2⟩

theorem sig_rect (ha : 1 ≤ Hh * a) : MapsTo (sig a) Wid.rect rect := fun z hz =>
  ⟨sig_re_lt ha hz.1, (sig_im_iff a z).2 hz.2⟩

theorem sig_edge (ha : 1 ≤ Hh * a) : MapsTo (sig a) (Wid.withRails \ Wid.rect) (withRails \ rect) :=
  fun z hz => ⟨sig_rails ha hz.1, fun h => hz.2 ⟨hz.1.1, (sig_im_iff a z).1 h.2⟩⟩

theorem sig_inj (ha : 1 ≤ Hh * a) : Function.Injective (sig a) := fun z w h => by
  have h1 : z.re / (Hh * a) = w.re / (Hh * a) := congrArg Complex.re h
  have h2 : z.im / Hh = w.im / Hh := congrArg Complex.im h
  exact Complex.ext ((div_left_inj' (by linarith : Hh * a ≠ 0)).1 h1) ((div_left_inj' Hh_ne).1 h2)

theorem sig_center (a : ℝ) : sig a Wid.rCenter = rCenter := by
  apply Complex.ext
  · show 0 / (Hh * a) = _; rw [zero_div, rCenter_re]
  · show Hh / 2 / Hh = _
    rw [rCenter_im]; have := Hh_ne; field_simp

theorem sig_re_pos (ha : 1 ≤ Hh * a) (z : ℂ) : (sig a z).re < 0 ↔ z.re < 0 := by
  show z.re / (Hh * a) < 0 ↔ _
  rw [div_lt_iff₀ (by linarith), zero_mul]

theorem sig_trans (ha : 1 ≤ Hh * a) : sig a '' Wid.transverse = transverse := by
  apply subset_antisymm
  · rintro _ ⟨z, hz, rfl⟩
    refine ⟨sig_rails ha hz.1, ?_⟩
    show z.re / (Hh * a) = 0
    rw [hz.2, zero_div]
  · intro z hz
    have e : sig a ⟨0, Hh * z.im⟩ = z := by
      apply Complex.ext
      · show 0 / (Hh * a) = _; rw [zero_div, hz.2]
      · show Hh * z.im / Hh = _; rw [mul_div_cancel_left₀ _ Hh_ne]
    refine ⟨⟨0, Hh * z.im⟩, ⟨⟨by simp, ?_⟩, rfl⟩, e⟩
    rw [← sig_im_iff' a, e]; exact hz.1.2

/-! ### The partition with tall gates -/

/-- The partition with tall gates. -/
def tallP (P : Partition n) (a : Fin n → ℝ) : Wid.Partition n where
  d := P.d
  core := P.core
  gate i := P.gate i ∘ sig (a i)

variable {b : Fin n → ℝ}

theorem tall_wall (hb : ∀ i, 1 ≤ Hh * b i) (P : Partition n) : (tallP P b).wall = P.wall :=
  iUnion_congr fun i => by
    show (P.gate i ∘ sig (b i)) '' Wid.transverse = _
    rw [image_comp, sig_trans (hb i)]

theorem tall_excl (hb : ∀ i, 1 ≤ Hh * b i) (P : Partition n) : (tallP P b).excluded ⊆ P.excluded :=
  iUnion_mono fun i => by
    show (P.gate i ∘ sig (b i)) '' Wid.withRails ⊆ _
    rw [image_comp]; exact image_mono (sig_rails (hb i)).image_subset

theorem tall_read (hb : ∀ i, 1 ≤ Hh * b i) (P : Partition n) (S : PrefixStop) (c : Curve) :
    (tallP P b).read S c = P.read S c := by
  simp only [Wid.Partition.read, Partition.read, tall_wall hb]
  rfl

theorem tall_nearby (P : Partition n) (R : ℝ) : (tallP P b).nearby R = P.nearby R :=
  iUnion_congr fun i => by
    show band (level (P.d.f (P.gate i (sig (b i) Wid.rCenter)))) R = _
    rw [sig_center]; rfl

/-- The right half of a gate lies in one component off its cut. -/
theorem tall_cap (hb : ∀ i, 1 ≤ Hh * b i) (h : Partition.valid' P N B δ) (i : Fin n) (z : Sph) :
    (tallP P b).inCap i z ↔ P.inCap i z := by
  have e : (P.gate i ∘ sig (b i)) '' Wid.transverse = P.gate i '' transverse := by
    rw [image_comp, sig_trans (hb i)]
  show z ∈ connectedComponentIn (closure half \ (P.gate i ∘ sig (b i)) '' Wid.transverse)
    (P.gate i (sig (b i) (1 + Wid.rCenter))) ↔ z ∈ connectedComponentIn _ (P.gate i (1 + rCenter))
  rw [e]
  have hg := h.2.2.1 i
  set O : Set ℂ := Ioo (0 : ℝ) 4 ×ℂ Ioo 0 1 with hO
  have hOr : O ⊆ rect := fun w hw => ⟨abs_lt.2 ⟨by linarith [hw.1.1], hw.1.2⟩, hw.2⟩
  have h1 : IsPreconnected (P.gate i '' O) :=
    (Convex.isPreconnected (((convex_Ioo (0 : ℝ) 4).is_linear_preimage Complex.reCLM.isLinear).inter
      ((convex_Ioo (0 : ℝ) 1).is_linear_preimage Complex.imCLM.isLinear))).image _
      (hg.1.mono (hOr.trans rect_rails))
  have h2 : P.gate i '' O ⊆ closure half \ P.gate i '' transverse := by
    rintro _ ⟨w, hw, rfl⟩
    refine ⟨subset_closure (hg.2.2.1 (hOr hw)), ?_⟩
    rintro ⟨v, hv, e'⟩
    rw [hg.2.1 hv.1 (rect_rails (hOr hw)) e'] at hv
    exact hw.1.1.ne' hv.2
  have h3 : sig (b i) (1 + Wid.rCenter) ∈ O := by
    have h4 : 0 < Hh * b i := by linarith [hb i]
    refine ⟨?_, ?_⟩
    · show (1 + Wid.rCenter).re / (Hh * b i) ∈ Ioo (0 : ℝ) 4
      have : (1 + Wid.rCenter).re = 1 := by simp [Wid.rCenter]
      rw [this]
      exact ⟨by positivity, by rw [div_lt_iff₀ h4]; linarith [hb i]⟩
    · refine (sig_im_iff (b i) _).2 ?_
      have : (1 + Wid.rCenter).im = Hh / 2 := by simp [Wid.rCenter]
      rw [this]
      exact ⟨by linarith [one_le_Hh], by linarith [one_le_Hh]⟩
  have h5 : 1 + rCenter ∈ O := by
    refine ⟨?_, ?_⟩
    · show (1 + rCenter).re ∈ Ioo (0 : ℝ) 4
      rw [Complex.add_re, rCenter_re]; norm_num
    · show (1 + rCenter).im ∈ Ioo (0 : ℝ) 1
      rw [Complex.add_im, rCenter_im]; norm_num
  have h6 := h1.subset_connectedComponentIn (mem_image_of_mem _ h3) h2 (mem_image_of_mem _ h5)
  rw [connectedComponentIn_eq h6]

/-- **The tall partition is valid.** -/
theorem tall_valid (hb : ∀ i, 1 ≤ Hh * b i) (h : Partition.valid' P N B δ) (hw : ∀ i, Width P δ i (b i)) :
    (tallP P b).valid N B (δ / Hh) := by
  refine ⟨h.1, h.2.1, fun i => ?_, fun i j hij => ?_, h.2.2.2.2.1, ?_, fun i z hz => ?_⟩
  · obtain ⟨h1, h2, h3, h4, -⟩ := h.2.2.1 i
    obtain ⟨w1, w2, w3⟩ := hw i
    refine ⟨h1.comp (sig_cont _).continuousOn (sig_rails (hb i)), h2.comp (sig_inj (hb i)).injOn
      (sig_rails (hb i)), h3.comp (sig_rect (hb i)), ?_, fun z hz => h4 _ (sig_edge (hb i) hz), ?_⟩
    · have e : value ∘ (P.gate i ∘ sig (b i)) =
          (value ∘ P.gate i ∘ stretch (b i)) ∘ fun z => ((Hh⁻¹ : ℝ) : ℂ) * z := by
        funext z; simp only [Function.comp_apply, sig_eq]
      show DifferentiableOn ℂ (value ∘ (P.gate i ∘ sig (b i))) _
      rw [e]
      refine w2.comp (differentiable_id.const_mul _).differentiableOn fun z hz => ⟨?_, ?_⟩
      · rw [Complex.re_ofReal_mul, abs_mul, abs_of_pos (inv_pos.2 Hh_pos), inv_mul_lt_iff₀ Hh_pos]
        have := hz.1
        nlinarith [hb i]
      · have := (sig_im_iff (b i) z).2 hz.2
        rwa [sig_im, div_eq_inv_mul, ← Complex.im_ofReal_mul] at this
    · have e : value ∘ P.d.f ∘ (P.gate i ∘ sig (b i)) =
          fun z => (value ∘ P.d.f ∘ P.gate i ∘ stretch (b i)) (((Hh⁻¹ : ℝ) : ℂ) * z) := by
        funext z; simp only [Function.comp_apply, sig_eq]
      have ec : ((Hh⁻¹ : ℝ) : ℂ) * Wid.rCenter = rCenter := by
        apply Complex.ext
        · rw [Complex.re_ofReal_mul, rCenter_re]; exact mul_zero _
        · rw [Complex.im_ofReal_mul, rCenter_im]
          show Hh⁻¹ * (Hh / 2) = _
          have := Hh_ne; field_simp
      show δ / Hh ≤ ‖deriv (value ∘ P.d.f ∘ (P.gate i ∘ sig (b i))) Wid.rCenter‖ /
        ‖(value ∘ P.d.f ∘ (P.gate i ∘ sig (b i))) Wid.rCenter‖
      rw [e, deriv_comp_mul_left]
      simp only [ec]
      rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.2 Hh_pos), mul_div_assoc,
        div_eq_inv_mul]
      exact mul_le_mul_of_nonneg_left w3 (inv_pos.2 Hh_pos).le
  · have e : ∀ i, (tallP P b).gate i '' Wid.withRails ⊆ P.gate i '' withRails := fun i => by
      show (P.gate i ∘ sig (b i)) '' Wid.withRails ⊆ _
      rw [image_comp]; exact image_mono (sig_rails (hb i)).image_subset
    exact (h.2.2.2.1 i j hij).mono (e i) (e j)
  · rw [tall_wall hb]; exact h.2.2.2.2.2.1
  · exact (h.2.2.2.2.2.2 i _ (sig_rect (hb i) hz)).trans (sig_re_pos (hb i) z)

end IGBlueprint.Lib.N11_1Wid
