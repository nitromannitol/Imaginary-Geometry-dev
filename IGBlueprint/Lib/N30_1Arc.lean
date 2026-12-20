import InteractingSLE.Foundations.Topology.Schoenflies.Plane
import InteractingSLE.Foundations.Topology.ThetaCurve
import IGBlueprint.Lib.N4_5B

/-!
# Node 30.1: one-sided accesses from Jordan faces

The basic step of the finite-arc argument of 30.1 ("the disk argument"): a simple subarc of a
traversal which, together with a crosscut, bounds a Jordan face inside the component gives a
one-sided access at each of its interior points that is approached from that face.

* `homeo_of_radial`: a homeomorphism of the unit circle extends radially to a homeomorphism of
  `ℂ` preserving the disk (Alexander trick);
* `exists_homeo_param`: a parametrization of a Jordan curve by the circle extends to a
  homeomorphism of `ℂ` taking the disk onto the inside (Schoenflies);
* `loop`: two arcs from `a` to `b` meeting only at `a, b` as a parametrization by the circle;
* `jordanIn_model`: the inside of the boundary of the half-disk is `H ∩ D`;
* `exists_straighten`: a homeomorphism of `ℂ` taking `0`, the open segment `(-1, 1)` and the
  half-disk `H ∩ D` to `u (1/2)`, the open arc of `u` and the inside of `arc u ∪ arc v`;
* `partArc_spec`: the planar arc of a finite, injective part of a traversal.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Bornology

namespace IGBlueprint.Lib.N30_1Arc

open IGBlueprint
open InteractingSLE.Foundations.Schoenflies InteractingSLE.Foundations.ThetaCurve
open LQGMetric.JordanMap (IsJordanCurve)
open InteractingSLE.WangWu (jordanIn jordanOut)

/-! ## Radial extension -/

/-- **Alexander trick, as a homeomorphism.** -/
theorem homeo_of_radial {ψ : ℂ → ℂ} (hc : ContinuousOn ψ (sphere 0 1))
    (hm : MapsTo ψ (sphere 0 1) (sphere 0 1)) (hi : InjOn ψ (sphere 0 1))
    (hs : SurjOn ψ (sphere 0 1) (sphere 0 1)) :
    ∃ Ψ : ℂ ≃ₜ ℂ, (∀ z ∈ sphere (0 : ℂ) 1, Ψ z = ψ z) ∧ Ψ '' ball 0 1 = ball 0 1 := by
  set R := radialExt ψ
  have hRc : Continuous R := continuous_radialExt hc hm
  have hRn : ∀ z, ‖R z‖ = ‖z‖ := norm_radialExt hm
  have hRi : Function.Injective R := injective_radialExt hm hi
  have hRs : Function.Surjective R := surjective_radialExt hs
  have hRt : Tendsto R (cobounded ℂ) (cobounded ℂ) := by
    rw [← comap_norm_atTop, tendsto_comap_iff]
    have : (fun z => ‖R z‖) = fun z => ‖z‖ := funext hRn
    rw [Function.comp_def, this]
    exact tendsto_comap
  have hRp : IsProperMap R := isProperMap_iff_tendsto_cocompact.mpr
    ⟨hRc, by simpa only [← Metric.cobounded_eq_cocompact] using hRt⟩
  refine ⟨(Equiv.ofBijective R ⟨hRi, hRs⟩).toHomeomorphOfContinuousClosed hRc hRp.isClosedMap,
    fun z hz => radialExt_of_mem_sphere hz, ?_⟩
  show R '' ball 0 1 = ball 0 1
  have := image_norm_preimage hRn hRs (Iio 1)
  convert this using 2 <;> ext <;> simp

/-! ## Parametrized Schoenflies -/

/-- **Schoenflies with a prescribed parametrization.** -/
theorem exists_homeo_param {γ : ℂ → ℂ} (hc : ContinuousOn γ (sphere 0 1))
    (hi : InjOn γ (sphere 0 1)) :
    ∃ G : ℂ ≃ₜ ℂ, (∀ z ∈ sphere (0 : ℂ) 1, G z = γ z) ∧
      G '' ball 0 1 = jordanIn (γ '' sphere 0 1) := by
  set Γ := γ '' sphere 0 1
  have hΓ : IsJordanCurve Γ := ⟨γ, hc, hi, rfl⟩
  obtain ⟨x₁, hx₁, -, -, hb, -⟩ :=
    InteractingSLE.Foundations.Jordan.jordan_curve_components_complex hΓ
  obtain ⟨h, hs, hball, -, -⟩ := schoenflies_plane hΓ hx₁ hb
  set ψ : ℂ → ℂ := fun z => h.symm (γ z)
  have hmem : ∀ z ∈ sphere (0 : ℂ) 1, h.symm (γ z) ∈ sphere (0 : ℂ) 1 := by
    intro z hz
    have : γ z ∈ h '' sphere 0 1 := by rw [hs]; exact mem_image_of_mem γ hz
    obtain ⟨w, hw, hwz⟩ := this
    rw [← hwz, Homeomorph.symm_apply_apply]; exact hw
  have hψc : ContinuousOn ψ (sphere 0 1) := h.symm.continuous.comp_continuousOn hc
  have hψm : MapsTo ψ (sphere 0 1) (sphere 0 1) := hmem
  have hψi : InjOn ψ (sphere 0 1) := fun z hz w hw he => hi hz hw (h.symm.injective he)
  have hψs : SurjOn ψ (sphere 0 1) (sphere 0 1) := by
    intro w hw
    have : h w ∈ Γ := by rw [← hs]; exact mem_image_of_mem h hw
    obtain ⟨z, hz, hzw⟩ := this
    exact ⟨z, hz, by simp only [ψ, hzw, Homeomorph.symm_apply_apply]⟩
  obtain ⟨Ψ, hΨ, hΨb⟩ := homeo_of_radial hψc hψm hψi hψs
  refine ⟨Ψ.trans h, fun z hz => ?_, ?_⟩
  · simp only [Homeomorph.trans_apply, hΨ z hz, ψ, Homeomorph.apply_symm_apply]
  · rw [show ⇑(Ψ.trans h) = h ∘ Ψ from rfl, image_comp, hΨb, hball]
    exact connectedComponentIn_eq_jordanIn hΓ ⟨hx₁, hb⟩

/-! ## Two arcs as a loop on the circle -/

open scoped Classical in
/-- Two arcs from `a` to `b` read on the circle: the closed upper half follows `v`, the open
lower half follows `u`, both by the real part. -/
def loop (u v : ℝ → ℂ) (z : ℂ) : ℂ :=
  if 0 ≤ z.im then v ((1 + z.re) / 2) else u ((1 + z.re) / 2)

/-- The point of the upper half circle with real part `x`. -/
def up (x : ℝ) : ℂ := ⟨x, √(1 - x ^ 2)⟩

/-- The point of the lower half circle with real part `x`. -/
def lo (x : ℝ) : ℂ := ⟨x, -√(1 - x ^ 2)⟩

lemma re_sq_add_im_sq {z : ℂ} (hz : z ∈ sphere (0 : ℂ) 1) : z.re ^ 2 + z.im ^ 2 = 1 := by
  have h1 : ‖z‖ = 1 := by simpa using hz
  have h2 := Complex.sq_norm z
  rw [h1, Complex.normSq_apply] at h2
  nlinarith

lemma abs_re_le {z : ℂ} (hz : z ∈ sphere (0 : ℂ) 1) : |z.re| ≤ 1 := by
  have := re_sq_add_im_sq hz
  rw [abs_le]; constructor <;> nlinarith [sq_nonneg z.im, sq_nonneg (z.re + 1), sq_nonneg (z.re - 1)]

lemma mem_Icc_half {z : ℂ} (hz : z ∈ sphere (0 : ℂ) 1) : (1 + z.re) / 2 ∈ Icc (0 : ℝ) 1 := by
  have := abs_le.1 (abs_re_le hz)
  constructor <;> linarith

lemma up_mem {x : ℝ} (hx : |x| ≤ 1) : up x ∈ sphere (0 : ℂ) 1 := by
  have h1 : 0 ≤ 1 - x ^ 2 := by nlinarith [abs_le.1 hx, sq_abs x]
  have h2 : ‖up x‖ ^ 2 = 1 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [up]
    rw [← sq, ← sq, Real.sq_sqrt h1]
    ring
  rw [mem_sphere_zero_iff_norm]
  nlinarith [norm_nonneg (up x)]

lemma lo_mem {x : ℝ} (hx : |x| ≤ 1) : lo x ∈ sphere (0 : ℂ) 1 := by
  have h1 : 0 ≤ 1 - x ^ 2 := by nlinarith [abs_le.1 hx, sq_abs x]
  have h2 : ‖lo x‖ ^ 2 = 1 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [lo]
    rw [neg_mul_neg, ← sq, ← sq, Real.sq_sqrt h1]
    ring
  rw [mem_sphere_zero_iff_norm]
  nlinarith [norm_nonneg (lo x)]

lemma lo_im_neg {x : ℝ} (hx : x ∈ Ioo (-1 : ℝ) 1) : (lo x).im < 0 := by
  have h1 : 0 < 1 - x ^ 2 := by nlinarith [hx.1, hx.2]
  simp only [lo, neg_lt_zero]
  exact Real.sqrt_pos.2 h1

lemma eq_up {z : ℂ} (hz : z ∈ sphere (0 : ℂ) 1) (him : 0 ≤ z.im) : z = up z.re := by
  have h := re_sq_add_im_sq hz
  apply Complex.ext
  · rfl
  · simp only [up]
    rw [show 1 - z.re ^ 2 = z.im ^ 2 by linarith, Real.sqrt_sq him]

lemma eq_lo {z : ℂ} (hz : z ∈ sphere (0 : ℂ) 1) (him : z.im < 0) : z = lo z.re := by
  have h := re_sq_add_im_sq hz
  apply Complex.ext
  · rfl
  · simp only [lo]
    rw [show 1 - z.re ^ 2 = (-z.im) ^ 2 by linarith, Real.sqrt_sq (by linarith)]
    ring

lemma re_ne_of_im_neg {z : ℂ} (hz : z ∈ sphere (0 : ℂ) 1) (him : z.im < 0) :
    (1 + z.re) / 2 ∈ Ioo (0 : ℝ) 1 := by
  have h := re_sq_add_im_sq hz
  have h2 : z.re ^ 2 < 1 := by nlinarith
  constructor <;> nlinarith [sq_nonneg (z.re + 1), sq_nonneg (z.re - 1)]

variable {u v : ℝ → ℂ} {a b : ℂ}

lemma continuousOn_loop (hu : IsArcFrom u a b) (hv : IsArcFrom v a b) :
    ContinuousOn (loop u v) (sphere 0 1) := by
  classical
  have hτ : Continuous fun z : ℂ => (1 + z.re) / 2 := by fun_prop
  refine ContinuousOn.if ?_ ?_ ?_
  · intro z ⟨hz, hzf⟩
    have him : z.im = 0 := by
      have := frontier_le_subset_eq continuous_const Complex.continuous_im hzf
      exact this.symm
    have h := re_sq_add_im_sq hz
    rw [him] at h
    have hre : z.re = 1 ∨ z.re = -1 := by
      have : (z.re - 1) * (z.re + 1) = 0 := by nlinarith
      rcases mul_eq_zero.1 this with h1 | h1
      · left; linarith
      · right; linarith
    rcases hre with hre | hre
    · simp only [hre]; norm_num; rw [hu.2.2.2, hv.2.2.2]
    · simp only [hre]; norm_num; rw [hu.2.2.1, hv.2.2.1]
  · exact hv.1.comp hτ.continuousOn fun z hz => mem_Icc_half hz.1
  · exact hu.1.comp hτ.continuousOn fun z hz => mem_Icc_half hz.1

lemma injOn_loop (hu : IsArcFrom u a b) (hv : IsArcFrom v a b) (huv : arc u ∩ arc v ⊆ {a, b}) :
    InjOn (loop u v) (sphere 0 1) := by
  classical
  -- a point of the open lower half is not on the other arc
  have hcross : ∀ z ∈ sphere (0 : ℂ) 1, z.im < 0 → ∀ τ ∈ Icc (0 : ℝ) 1,
      u ((1 + z.re) / 2) ≠ v τ := by
    intro z hz him τ hτ he
    have hm := re_ne_of_im_neg hz him
    have hmem : u ((1 + z.re) / 2) ∈ arc u ∩ arc v :=
      ⟨mem_image_of_mem u (Ioo_subset_Icc_self hm), he ▸ mem_image_of_mem v hτ⟩
    rcases huv hmem with h | h
    · rw [← hu.2.2.1] at h
      have := hu.2.1 (Ioo_subset_Icc_self hm) (left_mem_Icc.2 zero_le_one) h
      linarith [hm.1]
    · rw [← hu.2.2.2] at h
      have := hu.2.1 (Ioo_subset_Icc_self hm) (right_mem_Icc.2 zero_le_one) h
      linarith [hm.2]
  intro z hz w hw he
  by_cases hz0 : 0 ≤ z.im <;> by_cases hw0 : 0 ≤ w.im <;> simp only [loop, hz0, hw0, ite_true,
    ite_false] at he
  · have := hv.2.1 (mem_Icc_half hz) (mem_Icc_half hw) he
    rw [eq_up hz hz0, eq_up hw hw0]; congr 1; linarith
  · exact absurd he.symm (hcross w hw (not_le.1 hw0) _ (mem_Icc_half hz))
  · exact absurd he (hcross z hz (not_le.1 hz0) _ (mem_Icc_half hw))
  · have := hu.2.1 (mem_Icc_half hz) (mem_Icc_half hw) he
    rw [eq_lo hz (not_le.1 hz0), eq_lo hw (not_le.1 hw0)]; congr 1; linarith

lemma loop_up (x : ℝ) : loop u v (up x) = v ((1 + x) / 2) := by
  simp [loop, up, Real.sqrt_nonneg]

lemma loop_lo {x : ℝ} (hx : x ∈ Ioo (-1 : ℝ) 1) : loop u v (lo x) = u ((1 + x) / 2) := by
  have := lo_im_neg hx
  simp only [loop, not_le.2 this, ite_false]
  rfl

lemma image_loop (hu : IsArcFrom u a b) (hv : IsArcFrom v a b) :
    loop u v '' sphere 0 1 = arc u ∪ arc v := by
  classical
  apply Subset.antisymm
  · rintro _ ⟨z, hz, rfl⟩
    by_cases h0 : 0 ≤ z.im
    · right; simp only [loop, h0, ite_true]; exact mem_image_of_mem v (mem_Icc_half hz)
    · left; simp only [loop, h0, ite_false]; exact mem_image_of_mem u (mem_Icc_half hz)
  · have hx : ∀ τ ∈ Icc (0 : ℝ) 1, |2 * τ - 1| ≤ 1 := fun τ hτ => by
      rw [abs_le]; constructor <;> linarith [hτ.1, hτ.2]
    rintro _ (⟨τ, hτ, rfl⟩ | ⟨τ, hτ, rfl⟩)
    · rcases eq_or_lt_of_le hτ.1 with h0 | h0
      · subst h0
        refine ⟨up (-1), up_mem (by norm_num), ?_⟩
        rw [loop_up]; norm_num; rw [hu.2.2.1, hv.2.2.1]
      rcases eq_or_lt_of_le hτ.2 with h1 | h1
      · subst h1
        refine ⟨up 1, up_mem (by norm_num), ?_⟩
        rw [loop_up]; norm_num; rw [hu.2.2.2, hv.2.2.2]
      refine ⟨lo (2 * τ - 1), lo_mem (hx τ hτ), ?_⟩
      rw [loop_lo ⟨by linarith, by linarith⟩]; congr 1; ring
    · refine ⟨up (2 * τ - 1), up_mem (hx τ hτ), ?_⟩
      rw [loop_up]; congr 1; ring

/-! ## The model half-disk -/

/-- The segment `[-1, 1]`. -/
def u₀ (τ : ℝ) : ℂ := ((2 * τ - 1 : ℝ) : ℂ)

/-- The upper half circle from `-1` to `1`. -/
def v₀ (τ : ℝ) : ℂ := up (2 * τ - 1)

lemma isArc_u₀ : IsArcFrom u₀ (-1) 1 := by
  refine ⟨by unfold u₀; fun_prop, fun x _ y _ h => ?_, by simp [u₀], by norm_num [u₀]⟩
  have := Complex.ofReal_injective h
  linarith

lemma isArc_v₀ : IsArcFrom v₀ (-1) 1 := by
  refine ⟨?_, fun x _ y _ h => ?_, ?_, ?_⟩
  · have : v₀ = fun τ : ℝ => ((2 * τ - 1 : ℝ) : ℂ) + ((√(1 - (2 * τ - 1) ^ 2) : ℝ) : ℂ) * Complex.I := by
      funext τ; apply Complex.ext <;> simp [v₀, up]
    rw [this]
    exact Continuous.continuousOn (by fun_prop)
  · have := congrArg Complex.re h
    simp only [v₀, up] at this
    linarith
  · apply Complex.ext <;> norm_num [v₀, up]
  · apply Complex.ext <;> norm_num [v₀, up]

lemma disjoint_u₀_v₀ : arc u₀ ∩ arc v₀ ⊆ {-1, 1} := by
  rintro _ ⟨⟨τ, hτ, rfl⟩, ⟨σ, hσ, he⟩⟩
  have hre := congrArg Complex.re he
  have him := congrArg Complex.im he
  simp only [v₀, up, u₀, Complex.ofReal_re, Complex.ofReal_im] at hre him
  have h1 : 0 ≤ 1 - (2 * σ - 1) ^ 2 := by nlinarith [hσ.1, hσ.2]
  have h2 : 1 - (2 * σ - 1) ^ 2 = 0 := by
    have := (Real.sqrt_eq_zero h1).1 him
    exact this
  have h3 : (2 * τ - 1) ^ 2 = 1 := by rw [← hre]; linarith
  have h4 : (2 * τ - 1 - 1) * (2 * τ - 1 + 1) = 0 := by nlinarith
  rcases mul_eq_zero.1 h4 with h | h
  · right; simp only [u₀]; rw [show 2 * τ - 1 = 1 by linarith]; simp
  · left; simp only [u₀]; rw [show 2 * τ - 1 = -1 by linarith]; simp

/-- The boundary of the half-disk. -/
def Γ₀ : Set ℂ := arc u₀ ∪ arc v₀

lemma Γ₀_eq : loop u₀ v₀ '' sphere 0 1 = Γ₀ := image_loop isArc_u₀ isArc_v₀

lemma im_nonneg_of_Γ₀ {z : ℂ} (hz : z ∈ Γ₀) : 0 ≤ z.im := by
  rcases hz with ⟨τ, -, rfl⟩ | ⟨τ, -, rfl⟩
  · simp [u₀]
  · simp only [v₀, up]; exact Real.sqrt_nonneg _

lemma norm_le_of_Γ₀ {z : ℂ} (hz : z ∈ Γ₀) : ‖z‖ ≤ 1 := by
  rcases hz with ⟨τ, hτ, rfl⟩ | ⟨τ, hτ, rfl⟩
  · simp only [u₀, Complex.norm_real, Real.norm_eq_abs, abs_le]
    constructor <;> linarith [hτ.1, hτ.2]
  · have : |2 * τ - 1| ≤ 1 := by rw [abs_le]; constructor <;> linarith [hτ.1, hτ.2]
    have := up_mem this
    simp only [v₀]
    exact (mem_sphere_zero_iff_norm.1 this).le

/-- The outside of the half-disk boundary, in two convenient pieces. -/
def E₀ : Set ℂ := {z | 1 < ‖z‖} ∪ {z | z.im < 0}

lemma isOpen_E₀ : IsOpen E₀ :=
  (isOpen_lt continuous_const continuous_norm).union (isOpen_lt Complex.continuous_im continuous_const)

lemma isOpen_HD : IsOpen (H ∩ D) :=
  (isOpen_lt continuous_const Complex.continuous_im).inter isOpen_ball

lemma disjoint_HD_E₀ : Disjoint (H ∩ D) E₀ := by
  rw [Set.disjoint_left]
  rintro z ⟨hH, hD⟩ (h | h)
  · have : ‖z‖ < 1 := by simpa [D] using hD
    exact absurd h (not_lt.2 this.le)
  · exact absurd hH (by simp only [H, QuantumZipper.H, mem_ofPred_eq, not_lt]; exact h.le)

lemma HD_disjoint_Γ₀ : Disjoint (H ∩ D) Γ₀ := by
  rw [Set.disjoint_left]
  rintro z ⟨hH, hD⟩ (⟨τ, -, rfl⟩ | ⟨τ, hτ, rfl⟩)
  · simp [H, QuantumZipper.H, u₀] at hH
  · have : |2 * τ - 1| ≤ 1 := by rw [abs_le]; constructor <;> linarith [hτ.1, hτ.2]
    have h1 := mem_sphere_zero_iff_norm.1 (up_mem this)
    have h2 : ‖v₀ τ‖ < 1 := by simpa [D] using hD
    simp only [v₀] at h2
    linarith

lemma compl_Γ₀_subset : Γ₀ᶜ ⊆ (H ∩ D) ∪ E₀ := by
  intro z hz
  by_contra hc
  simp only [mem_union, E₀, mem_ofPred_eq, not_or, not_lt, mem_inter_iff, not_and] at hc
  obtain ⟨hHD, hn, him⟩ := hc
  rcases eq_or_lt_of_le him with h0 | h0
  · -- on the real segment
    apply hz
    left
    refine ⟨(1 + z.re) / 2, ⟨?_, ?_⟩, ?_⟩
    · have : |z.re| ≤ ‖z‖ := Complex.abs_re_le_norm z
      linarith [abs_le.1 (this.trans hn)]
    · have : |z.re| ≤ ‖z‖ := Complex.abs_re_le_norm z
      linarith [abs_le.1 (this.trans hn)]
    · apply Complex.ext
      · simp [u₀]; ring
      · simp [u₀, ← h0]
  · rcases eq_or_lt_of_le hn with h1 | h1
    · apply hz
      right
      have hzs : z ∈ sphere (0 : ℂ) 1 := mem_sphere_zero_iff_norm.2 h1
      refine ⟨(1 + z.re) / 2, mem_Icc_half hzs, ?_⟩
      conv_rhs => rw [eq_up hzs h0.le]
      simp only [v₀]; congr 1; ring
    · exact hHD (by simpa [H, QuantumZipper.H] using h0) (by simpa [D] using h1)

lemma not_isBounded_ray {z w : ℂ} (hw : w ≠ 0) :
    ¬ IsBounded ((fun t : ℝ => z + (t : ℂ) * w) '' Ici 0) := by
  intro hb
  obtain ⟨R, hR⟩ := isBounded_iff_forall_norm_le.1 hb
  set t := (R + ‖z‖ + 1) / ‖w‖
  have hwpos : 0 < ‖w‖ := norm_pos_iff.2 hw
  have ht : 0 ≤ t := by
    have : 0 ≤ R := (norm_nonneg _).trans (hR _ ⟨0, mem_Ici.2 le_rfl, rfl⟩)
    positivity
  have h1 := hR _ ⟨t, ht, rfl⟩
  have h2 : ‖(t : ℂ) * w‖ = R + ‖z‖ + 1 := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht]
    simp only [t]
    rw [div_mul_cancel₀ _ hwpos.ne']
  have h3 : ‖(t : ℂ) * w‖ ≤ ‖z + (t : ℂ) * w‖ + ‖z‖ := by
    calc ‖(t : ℂ) * w‖ = ‖(z + (t : ℂ) * w) - z‖ := by ring_nf
      _ ≤ _ := norm_sub_le _ _
  linarith

lemma isPreconnected_ray (z w : ℂ) :
    IsPreconnected ((fun t : ℝ => z + (t : ℂ) * w) '' Ici 0) :=
  isPreconnected_Ici.image _ (by fun_prop)

/-- **The inside of the half-disk boundary is the half-disk.** -/
theorem jordanIn_model : jordanIn Γ₀ = H ∩ D := by
  ext z
  constructor
  · rintro ⟨hz, hb⟩
    rcases compl_Γ₀_subset hz with h | h
    · exact h
    exfalso
    -- an unbounded ray off `Γ₀` from `z`
    obtain ⟨w, hw, hray⟩ : ∃ w : ℂ, w ≠ 0 ∧ (fun t : ℝ => z + (t : ℂ) * w) '' Ici 0 ⊆ Γ₀ᶜ := by
      rcases h with h | h
      · refine ⟨z, ?_, ?_⟩
        · intro h0; simp [h0] at h; linarith
        · rintro _ ⟨t, ht, rfl⟩ hmem
          have := norm_le_of_Γ₀ hmem
          have h2 : ‖z + (t : ℂ) * z‖ = (1 + t) * ‖z‖ := by
            rw [show z + (t : ℂ) * z = ((1 + t : ℝ) : ℂ) * z by push_cast; ring, norm_mul,
              Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith [mem_Ici.1 ht])]
          simp only [mem_ofPred_eq] at h
          nlinarith [mem_Ici.1 ht]
      · refine ⟨-Complex.I, by simp, ?_⟩
        rintro _ ⟨t, ht, rfl⟩ hmem
        have := im_nonneg_of_Γ₀ hmem
        simp only [mem_ofPred_eq] at h
        simp at this
        linarith [mem_Ici.1 ht]
    have hsub : (fun t : ℝ => z + (t : ℂ) * w) '' Ici 0 ⊆ connectedComponentIn Γ₀ᶜ z :=
      (isPreconnected_ray z w).subset_connectedComponentIn ⟨0, mem_Ici.2 le_rfl, by simp⟩ hray
    exact not_isBounded_ray hw (hb.subset hsub)
  · intro hz
    have hz' : z ∉ Γ₀ := fun h => Set.disjoint_left.1 HD_disjoint_Γ₀ hz h
    refine ⟨hz', ?_⟩
    have hsub : connectedComponentIn Γ₀ᶜ z ⊆ H ∩ D :=
      isPreconnected_connectedComponentIn.subset_left_of_subset_union isOpen_HD isOpen_E₀
        disjoint_HD_E₀ ((connectedComponentIn_subset _ _).trans compl_Γ₀_subset)
        ⟨z, mem_connectedComponentIn hz', hz⟩
    exact (isBounded_ball.subset inter_subset_right).subset hsub

/-! ## Straightening an arc with a crosscut -/

/-- **Straightening.** Two arcs from `a` to `b` meeting only at their ends: a homeomorphism of
`ℂ` takes `0`, the open segment `(-1, 1)` and the half-disk `H ∩ D` to `u (1/2)`, the open arc
of `u` and the inside of `arc u ∪ arc v`. -/
theorem exists_straighten (hu : IsArcFrom u a b) (hv : IsArcFrom v a b)
    (huv : arc u ∩ arc v ⊆ {a, b}) :
    ∃ F : ℂ ≃ₜ ℂ, F 0 = u (1 / 2) ∧ F '' (Complex.ofReal '' Ioo (-1) 1) = arcInt u ∧
      F '' (H ∩ D) = jordanIn (arc u ∪ arc v) := by
  obtain ⟨G₀, hG₀, hG₀b⟩ := exists_homeo_param (continuousOn_loop isArc_u₀ isArc_v₀)
    (injOn_loop isArc_u₀ isArc_v₀ disjoint_u₀_v₀)
  obtain ⟨G₁, hG₁, hG₁b⟩ := exists_homeo_param (continuousOn_loop hu hv) (injOn_loop hu hv huv)
  rw [Γ₀_eq, jordanIn_model] at hG₀b
  rw [image_loop hu hv] at hG₁b
  have hsi : ∀ S, G₀.symm '' (G₀ '' S) = S := fun S => G₀.toEquiv.symm_image_image S
  refine ⟨G₀.symm.trans G₁, ?_, ?_, ?_⟩
  · have hm : lo 0 ∈ sphere (0 : ℂ) 1 := lo_mem (by norm_num)
    have h0 : G₀ (lo 0) = 0 := by
      rw [hG₀ _ hm, loop_lo (by norm_num)]; simp [u₀]
    have : G₀.symm 0 = lo 0 := by rw [← h0, Homeomorph.symm_apply_apply]
    simp only [Homeomorph.trans_apply, this, hG₁ _ hm, loop_lo (show (0 : ℝ) ∈ Ioo (-1) 1 by
      norm_num)]
    norm_num
  · have hseg : Complex.ofReal '' Ioo (-1) 1 = G₀ '' (lo '' Ioo (-1) 1) := by
      rw [image_image]
      apply image_congr
      intro x hx
      rw [hG₀ _ (lo_mem (abs_le.2 ⟨hx.1.le, hx.2.le⟩)), loop_lo hx]
      simp only [u₀]; congr 1; ring
    rw [hseg, show ⇑(G₀.symm.trans G₁) = G₁ ∘ G₀.symm from rfl, image_comp,
      hsi, image_image]
    unfold arcInt
    ext w
    constructor
    · rintro ⟨x, hx, rfl⟩
      show G₁ (lo x) ∈ _
      rw [hG₁ _ (lo_mem (abs_le.2 ⟨hx.1.le, hx.2.le⟩)), loop_lo hx]
      exact ⟨(1 + x) / 2, ⟨by linarith [hx.1], by linarith [hx.2]⟩, rfl⟩
    · rintro ⟨τ, hτ, rfl⟩
      have hx : 2 * τ - 1 ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
      refine ⟨2 * τ - 1, hx, ?_⟩
      show G₁ (lo (2 * τ - 1)) = _
      rw [hG₁ _ (lo_mem (abs_le.2 ⟨hx.1.le, hx.2.le⟩)), loop_lo hx]
      congr 1; ring
  · rw [← hG₀b, show ⇑(G₀.symm.trans G₁) = G₁ ∘ G₀.symm from rfl, image_comp,
      hsi, hG₁b]

/-! ## Simple parts of curves as plane arcs -/

/-- The plane arc of the part of `c` on `[s, t]`. -/
def partArc (c : Curve) (s t : ℝ) (τ : ℝ) : ℂ := value (c.run (s + (t - s) * τ))

lemma mem_Icc_affine {s t τ : ℝ} (hst : s < t) (hτ : τ ∈ Icc (0 : ℝ) 1) :
    s + (t - s) * τ ∈ Icc s t := by
  constructor <;> nlinarith [hτ.1, hτ.2]

lemma partP_injective {c : Curve} {s t : ℝ} (hst : s < t)
    (hinj : InjOn c.run (Icc s t)) : Function.Injective (N4_5B.partP c s t) := by
  intro τ τ' he
  have := hinj (mem_Icc_affine hst τ.2) (mem_Icc_affine hst τ'.2) he
  exact Subtype.ext (mul_left_cancel₀ (sub_ne_zero.2 hst.ne') (add_left_cancel this))

/-- **A simple finite part of a curve is a plane arc**, whose open arc is the open trace. -/
theorem partArc_spec {c : Curve} {s t : ℝ} (hst : s < t)
    (hinj : InjOn c.run (Icc s t)) (hpole : ∀ r ∈ Icc s t, c.run r ≠ pole) :
    IsArcFrom (partArc c s t) (partArc c s t 0) (partArc c s t 1) ∧
      pt ⁻¹' (c.part s t).openTrace = arcInt (partArc c s t) ∧ (c.part s t).Simple := by
  have hP := partP_injective hst hinj
  have hpt : ∀ τ ∈ Icc (0 : ℝ) 1, pt (partArc c s t τ) = c.run (s + (t - s) * τ) := fun τ hτ =>
    N17_2Chart.pt_value (hpole _ (mem_Icc_affine hst hτ))
  refine ⟨⟨?_, ?_, rfl, rfl⟩, ?_, ?_⟩
  · intro τ hτ
    refine ContinuousAt.continuousWithinAt ?_
    have hv : ContinuousAt value (c.run (s + (t - s) * τ)) := by
      have hx := hpole _ (mem_Icc_affine hst hτ)
      rw [← N17_2Chart.pt_value hx]
      show ContinuousAt value ((value (c.run (s + (t - s) * τ)) : OnePoint ℂ))
      rw [OnePoint.continuousAt_coe]
      exact continuousAt_id
    have haff : ContinuousAt (fun τ : ℝ => s + (t - s) * τ) τ := by fun_prop
    have hr : ContinuousAt (fun τ : ℝ => c.run (s + (t - s) * τ)) τ :=
      ContinuousAt.comp (g := c.run) (f := fun τ : ℝ => s + (t - s) * τ)
        (N17_2Window.continuous_run c).continuousAt haff
    exact ContinuousAt.comp (g := value) (f := fun τ : ℝ => c.run (s + (t - s) * τ)) hv hr
  · intro τ hτ τ' hτ' he
    have h1 := congrArg pt he
    rw [hpt τ hτ, hpt τ' hτ'] at h1
    have := hinj (mem_Icc_affine hst hτ) (mem_Icc_affine hst hτ') h1
    exact mul_left_cancel₀ (sub_ne_zero.2 hst.ne') (add_left_cancel this)
  · rw [N4_5B.part_eq, N4_5B.openTrace_ofRaw hP]
    ext z
    simp only [mem_preimage, mem_ofPred_eq]
    constructor
    · rintro ⟨τ, hτ, hz⟩
      refine ⟨τ, hτ, ?_⟩
      have h1 : pt (partArc c s t τ) = pt z := by
        rw [hpt τ (Ioo_subset_Icc_self hτ)]; exact hz
      exact OnePoint.coe_injective h1
    · rintro ⟨τ, hτ, rfl⟩
      exact ⟨⟨τ, Ioo_subset_Icc_self hτ⟩, hτ, (hpt τ (Ioo_subset_Icc_self hτ)).symm⟩
  · rw [N4_5B.part_eq]; exact N4_5B.simple_ofRaw hP

end IGBlueprint.Lib.N30_1Arc
