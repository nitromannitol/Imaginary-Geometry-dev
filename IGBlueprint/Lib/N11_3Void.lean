import IGBlueprint.BoxData
import IGBlueprint.Lib.Koebe
import IGBlueprint.Lib.N10_7Start

/-!
# The frozen `Gate.clear` leaves no front meeting a rear curve for a true stage

`departure_void` (ig-max's words, `Gate113` part 2, proved here by length and area): under
`F.departure`, if the true stage keeps its end reading `r s ≠ 0` on the whole bank `s` (`hb`, a
real hypothesis, not part of `departure`), then no front curve `c` of the chart of `alt` and rear
curve `e` of the reversed chart have a point in common. One hypothesis is added to ig-max's words:
`F.fixed.w = Word.bare` (part of `BoxData.valid`).

Read with `small.beyond` this says that `departure` then has no slit front of positive mass, so it
can hold only emptily. That second step (a slit front has a rear curve meeting it) is argued on
paper only and is NOT in this file. Fronts which touch the boundary are not covered by it, and
nothing here says that no comparison `A` exists.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N11_3.Gate

/-! ## Length and area -/

theorem sq_lintegral_le {μ : Measure ℝ} {f : ℝ → ℝ≥0∞} (hf : AEMeasurable f μ) :
    (∫⁻ x, f x ∂μ) ^ 2 ≤ μ univ * ∫⁻ x, f x ^ 2 ∂μ := by
  have h := ENNReal.lintegral_mul_le_Lp_mul_Lq μ Real.HolderConjugate.two_two hf
    (g := fun _ => 1) aemeasurable_const
  simp only [Pi.mul_apply, mul_one, ENNReal.one_rpow, lintegral_const, one_mul] at h
  have h2 := pow_le_pow_left' h 2
  rw [mul_pow] at h2
  have e : ∀ a : ℝ≥0∞, (a ^ (1 / 2 : ℝ)) ^ 2 = a := by
    intro a
    rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
    norm_num
  rw [e, e, mul_comm] at h2
  simpa only [ENNReal.rpow_two] using h2

theorem plane_eq (f : ℂ → ℝ≥0∞) (hf : Measurable f) :
    ∫⁻ z, f z = ∫⁻ y : ℝ, ∫⁻ x : ℝ, f ⟨x, y⟩ := by
  have hm : Measurable fun p : ℝ × ℝ => f (Complex.measurableEquivRealProd.symm p) :=
    hf.comp Complex.measurableEquivRealProd.symm.measurable
  rw [← (Complex.volume_preserving_equiv_real_prod.symm _).lintegral_comp hf,
    Measure.volume_eq_prod, lintegral_prod_symm _ hm.aemeasurable]
  rfl

theorem no_segments (σ : ℂ → ℝ≥0∞) (hm : Measurable σ) (hA : ∫⁻ z, σ z ^ 2 ≤ 8)
    (h : ∀ x ∈ Ioo (0 : ℝ) (π / 3), ENNReal.ofReal (15 / 2) ≤
      ENNReal.ofReal (√2) * ∫⁻ t in Ioo 0 π, σ ⟨x - t, t⟩) : False := by
  have hmk : Measurable fun p : ℝ × ℝ => σ ⟨p.1 - p.2, p.2⟩ ^ 2 := by
    have : Measurable fun p : ℝ × ℝ => Complex.measurableEquivRealProd.symm (p.1 - p.2, p.2) :=
      Complex.measurableEquivRealProd.symm.measurable.comp
        ((measurable_fst.sub measurable_snd).prodMk measurable_snd)
    exact (hm.comp this).pow_const 2
  have hx : ∀ x ∈ Ioo (0 : ℝ) (π / 3), ENNReal.ofReal (225 / 4) ≤
      ENNReal.ofReal (2 * π) * ∫⁻ t in Ioo 0 π, σ ⟨x - t, t⟩ ^ 2 := by
    intro x hx
    have h1 := pow_le_pow_left' (h x hx) 2
    have hmt : Measurable fun t : ℝ => σ ⟨x - t, t⟩ := by
      have : Measurable fun t : ℝ => Complex.measurableEquivRealProd.symm (x - t, t) :=
        Complex.measurableEquivRealProd.symm.measurable.comp
          ((measurable_const.sub measurable_id).prodMk measurable_id)
      exact hm.comp this
    have h2 := sq_lintegral_le (μ := volume.restrict (Ioo 0 π)) hmt.aemeasurable
    rw [mul_pow] at h1
    rw [Measure.restrict_apply_univ, Real.volume_Ioo, sub_zero] at h2
    have e : ENNReal.ofReal (15 / 2) ^ 2 = ENNReal.ofReal (225 / 4) := by
      rw [← ENNReal.ofReal_pow (by norm_num)]; norm_num
    have e2 : ENNReal.ofReal (√2) ^ 2 = ENNReal.ofReal 2 := by
      rw [← ENNReal.ofReal_pow (Real.sqrt_nonneg _), Real.sq_sqrt (by norm_num)]
    rw [e, e2] at h1
    refine h1.trans ?_
    rw [ENNReal.ofReal_mul (by norm_num), mul_assoc]
    gcongr
  have h1 : ENNReal.ofReal (225 / 4) * ENNReal.ofReal (π / 3) ≤
      ENNReal.ofReal (2 * π) * ∫⁻ x in Ioo 0 (π / 3), ∫⁻ t in Ioo 0 π, σ ⟨x - t, t⟩ ^ 2 := by
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    have := setLIntegral_mono' (μ := volume) measurableSet_Ioo hx
    rwa [setLIntegral_const, Real.volume_Ioo, sub_zero] at this
  have h2 : ∫⁻ x in Ioo 0 (π / 3), ∫⁻ t in Ioo 0 π, σ ⟨x - t, t⟩ ^ 2 ≤ 8 := by
    refine le_trans ?_ hA
    rw [plane_eq (fun z => σ z ^ 2) (hm.pow_const 2), lintegral_lintegral_swap hmk.aemeasurable]
    refine (setLIntegral_le_lintegral _ _).trans (lintegral_mono fun t => ?_)
    refine (setLIntegral_le_lintegral _ _).trans (le_of_eq ?_)
    exact lintegral_sub_right_eq_self (fun u : ℝ => σ ⟨u, t⟩ ^ 2) t
  have h3 := h1.trans (mul_le_mul' le_rfl h2)
  rw [← ENNReal.ofReal_mul (by norm_num), show (8 : ℝ≥0∞) = ENNReal.ofReal 8 by norm_num,
    ← ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_le_ofReal_iff (by positivity)] at h3
  nlinarith [Real.pi_pos]

theorem no_circles (σ : ℂ → ℝ≥0∞) (hm : Measurable σ) (hA : ∫⁻ z, σ z ^ 2 ≤ 8)
    (h : ∀ r ∈ Ioo (π / 3) π, ENNReal.ofReal (15 / 2) ≤
      ENNReal.ofReal r * ∫⁻ θ in Ioo 0 π, σ (r * Complex.exp (θ * Complex.I))) : False := by
  have hcm : Continuous fun p : ℝ × ℝ => (p.1 : ℂ) * Complex.exp (p.2 * Complex.I) := by
    fun_prop
  have hmk : Measurable fun p : ℝ × ℝ => σ (p.1 * Complex.exp (p.2 * Complex.I)) ^ 2 :=
    (hm.comp hcm.measurable).pow_const 2
  have hr : ∀ r ∈ Ioo (π / 3) π, ENNReal.ofReal (225 / 4) ≤ ENNReal.ofReal (π ^ 2) *
      (ENNReal.ofReal r * ∫⁻ θ in Ioo 0 π, σ (r * Complex.exp (θ * Complex.I)) ^ 2) := by
    intro r hr
    have hr0 : 0 < r := lt_trans (by positivity) hr.1
    have h1 := pow_le_pow_left' (h r hr) 2
    have hmt : Measurable fun θ : ℝ => σ (r * Complex.exp (θ * Complex.I)) :=
      hm.comp (hcm.comp (Continuous.prodMk_right r)).measurable
    have h2 := sq_lintegral_le (μ := volume.restrict (Ioo 0 π)) hmt.aemeasurable
    rw [mul_pow] at h1
    rw [Measure.restrict_apply_univ, Real.volume_Ioo, sub_zero] at h2
    have e : ENNReal.ofReal (15 / 2) ^ 2 = ENNReal.ofReal (225 / 4) := by
      rw [← ENNReal.ofReal_pow (by norm_num)]; norm_num
    rw [e] at h1
    refine (h1.trans (mul_le_mul' le_rfl h2)).trans ?_
    rw [← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_pow hr0.le,
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    refine mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) le_rfl
    have : r * π ≤ π ^ 2 := by nlinarith [hr.2, Real.pi_pos]
    calc r ^ 2 * π = (r * π) * r := by ring
      _ ≤ π ^ 2 * r := mul_le_mul_of_nonneg_right this hr0.le
  have h1 : ENNReal.ofReal (225 / 4) * ENNReal.ofReal (π - π / 3) ≤ ENNReal.ofReal (π ^ 2) *
      ∫⁻ r in Ioo (π / 3) π, ENNReal.ofReal r *
        ∫⁻ θ in Ioo 0 π, σ (r * Complex.exp (θ * Complex.I)) ^ 2 := by
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    have := setLIntegral_mono' (μ := volume) measurableSet_Ioo hr
    rwa [setLIntegral_const, Real.volume_Ioo] at this
  have h2 : ∫⁻ r in Ioo (π / 3) π, ENNReal.ofReal r *
      ∫⁻ θ in Ioo 0 π, σ (r * Complex.exp (θ * Complex.I)) ^ 2 ≤ 8 := by
    refine le_trans ?_ hA
    rw [← Complex.lintegral_comp_polarCoord_symm (fun z => σ z ^ 2), polarCoord_target,
      Measure.volume_eq_prod, ← Measure.prod_restrict, lintegral_prod]
    swap
    · refine (Measurable.smul (ENNReal.measurable_ofReal.comp measurable_fst)
      ((hm.pow_const 2).comp ?_)).aemeasurable
      have : ⇑Complex.polarCoord.symm =
          fun p : ℝ × ℝ => (p.1 : ℂ) * (Real.cos p.2 + Real.sin p.2 * Complex.I) := by
        funext p; rw [Complex.polarCoord_symm_apply]
      rw [this]
      exact (by fun_prop : Continuous fun p : ℝ × ℝ =>
        (p.1 : ℂ) * (Real.cos p.2 + Real.sin p.2 * Complex.I)).measurable
    refine le_trans ?_ (lintegral_mono_set (s := Ioo (π / 3) π)
      (Ioo_subset_Ioi_self.trans (Ioi_subset_Ioi (by positivity))))
    refine setLIntegral_mono' measurableSet_Ioo fun r _ => ?_
    have hmt : Measurable fun θ : ℝ => σ (r * Complex.exp (θ * Complex.I)) ^ 2 :=
      (hm.comp (hcm.comp (Continuous.prodMk_right r)).measurable).pow_const 2
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine le_trans (le_of_eq ?_) (lintegral_mono_set
      (Ioo_subset_Ioo_left (by linarith [Real.pi_pos] : -π ≤ 0)))
    refine lintegral_congr fun θ => ?_
    rw [Complex.polarCoord_symm_apply, smul_eq_mul, Complex.exp_mul_I,
      Complex.ofReal_cos, Complex.ofReal_sin]
  have h3 := h1.trans (mul_le_mul' le_rfl h2)
  have hp : (0 : ℝ) ≤ π - π / 3 := by linarith [Real.pi_pos]
  rw [← ENNReal.ofReal_mul (by norm_num), show (8 : ℝ≥0∞) = ENNReal.ofReal 8 by norm_num,
    ← ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_le_ofReal_iff (by positivity)] at h3
  have hp4 := Real.pi_lt_four
  nlinarith [Real.pi_pos, mul_lt_mul_of_pos_left hp4 Real.pi_pos]

/-! ## Area of a holomorphic image -/

theorem area_image {S : Set ℂ} (hS : IsOpen S) {G : ℂ → ℂ} (hG : DifferentiableOn ℂ G S)
    (hi : InjOn G S) (φ : ℂ → ℝ≥0∞) :
    ∫⁻ w in G '' S, φ w =
      ∫⁻ z in S, ENNReal.ofReal (Complex.normSq (deriv G z)) * φ (G z) := by
  let L : ℂ → ℂ →L[ℝ] ℂ := fun z =>
    ((1 : ℂ →L[ℂ] ℂ).smulRight (deriv G z)).restrictScalars ℝ
  have hL : ∀ z ∈ S, HasFDerivWithinAt G (L z) S z := by
    intro z hz
    have h := (hG.differentiableAt (hS.mem_nhds hz)).hasDerivAt
    exact (h.hasFDerivAt.restrictScalars ℝ).hasFDerivWithinAt
  rw [lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hS.measurableSet hL hi]
  refine setLIntegral_congr_fun hS.measurableSet fun z _ => ?_
  have hd : (L z).det = Complex.normSq (deriv G z) := by
    show LinearMap.det ((((1 : ℂ →L[ℂ] ℂ).smulRight (deriv G z)) : ℂ →ₗ[ℂ] ℂ).restrictScalars ℝ)
      = _
    rw [LinearMap.det_restrictScalars, Algebra.norm_complex_apply]
    congr 1
    have : (((1 : ℂ →L[ℂ] ℂ).smulRight (deriv G z)) : ℂ →ₗ[ℂ] ℂ) =
        (deriv G z) • (LinearMap.id : ℂ →ₗ[ℂ] ℂ) := by
      ext
      simp
    rw [this, LinearMap.det_smul, LinearMap.det_id]
    simp
  simp only [hd, abs_of_nonneg (Complex.normSq_nonneg _)]

theorem volume_rect : volume rect = 8 := by
  have h : rect = Complex.measurableEquivRealProd ⁻¹' (Ioo (-4) 4 ×ˢ Ioo 0 1) := by
    ext z
    simp [rect, abs_lt, Complex.measurableEquivRealProd_apply]
  rw [h, Complex.volume_preserving_equiv_real_prod.measure_preimage
    (measurableSet_Ioo.prod measurableSet_Ioo).nullMeasurableSet, Measure.volume_eq_prod,
    Measure.prod_prod, Real.volume_Ioo, Real.volume_Ioo]
  norm_num

theorem isOpen_rect : IsOpen rect := by
  have h : rect = {z : ℂ | |z.re| < 4} ∩ ({z : ℂ | 0 < z.im} ∩ {z : ℂ | z.im < 1}) := rfl
  rw [h]
  exact (isOpen_lt (continuous_abs.comp Complex.continuous_re) continuous_const).inter
    ((isOpen_lt continuous_const Complex.continuous_im).inter
      (isOpen_lt Complex.continuous_im continuous_const))

/-! ## One gate: its coordinate, and the common domain read in the plane -/

def G (P : Partition 1) (z : ℂ) : ℂ := value (P.gate 0 z)
def Hinv (P : Partition 1) : ℂ → ℂ := Function.invFunOn (G P) withRails
def O (P : Partition 1) : Set ℂ := {w | pt w ∈ P.common}
def W (P : Partition 1) : Set ℂ := G P '' transverse
def K : Set ℂ := {z | |z.re| ≤ 15 / 4 ∧ 0 ≤ z.im ∧ z.im ≤ 1}

def ρ (P : Partition 1) : ℂ → ℝ≥0∞ :=
  (G P '' rect).indicator fun w => ENNReal.ofReal ‖(deriv (G P) (Hinv P w))⁻¹‖

theorem rect_sub : rect ⊆ withRails := fun _ h => ⟨h.1, Ioo_subset_Icc_self h.2⟩
theorem K_sub : K ⊆ withRails := fun _ h => ⟨lt_of_le_of_lt h.1 (by norm_num), h.2⟩

theorem K_compact : IsCompact K := by
  have h : K = Icc (-(15 / 4) : ℝ) (15 / 4) ×ℂ Icc (0 : ℝ) 1 := by
    ext z
    simp [K, Complex.mem_reProdIm, abs_le, and_assoc]
  rw [h]
  exact isCompact_Icc.reProdIm isCompact_Icc

theorem common_sub (P : Partition 1) {N : ℕ} {B δ : ℝ} (hv : P.valid N B δ) :
    P.common ⊆ half \ P.wall := by
  obtain ⟨z0, _, h⟩ := hv.2.2.2.2.2.1
  rw [h]
  exact connectedComponentIn_subset _ _

section
variable {P : Partition 1} {N : ℕ} {B δ : ℝ} (hv : P.valid N B δ)
include hv

theorem gate_eq {z : ℂ} (hz : z ∈ withRails) : P.gate 0 z = pt (G P z) := by
  obtain ⟨_, _, hm, _, hr, _⟩ := hv.2.2.1 0
  unfold G
  by_cases h : z ∈ rect
  · obtain ⟨w, _, hw⟩ := hm h
    rw [← hw]
    rfl
  · obtain ⟨_, x, _, hx, _⟩ := hr z ⟨hz, h⟩
    rw [hx]
    rfl

theorem G_cont : ContinuousOn (G P) withRails :=
  (OnePoint.isOpenEmbedding_coe.isEmbedding.continuousOn_iff).2
    ((hv.2.2.1 0).1.congr fun _ hz => (gate_eq hv hz).symm)

theorem G_inj : InjOn (G P) withRails := by
  intro x hx y hy h
  apply (hv.2.2.1 0).2.1 hx hy
  rw [gate_eq hv hx, gate_eq hv hy, h]

theorem G_im_pos {z : ℂ} (hz : z ∈ rect) : 0 < (G P z).im := by
  obtain ⟨w, hw, h⟩ := (hv.2.2.1 0).2.2.1 hz
  have e : G P z = w := by unfold G; rw [← h]; rfl
  rw [e]
  exact hw

theorem G_im_rail {z : ℂ} (hz : z ∈ withRails \ rect) : (G P z).im = 0 := by
  obtain ⟨_, x, _, hx, _⟩ := (hv.2.2.1 0).2.2.2.2.1 z hz
  have e : G P z = x := by unfold G; rw [hx]; rfl
  rw [e]
  exact Complex.ofReal_im x

theorem G_diff : DifferentiableOn ℂ (G P) rect := (hv.2.2.1 0).2.2.2.1

theorem G_ne {z : ℂ} (hz : z ∈ rect) : deriv (G P) z ≠ 0 :=
  QuantumZipper.CA.deriv_ne_zero_of_injOn isOpen_rect (G_diff hv)
    ((G_inj hv).mono rect_sub) hz

theorem G_nhds {z : ℂ} (hz : z ∈ rect) : map (G P) (𝓝 z) = 𝓝 (G P z) :=
  ((G_diff hv).analyticOnNhd isOpen_rect z hz).hasStrictDerivAt.map_nhds_eq (G_ne hv hz)

theorem G_open {s : Set ℂ} (hs : IsOpen s) (h : s ⊆ rect) : IsOpen (G P '' s) := by
  rw [isOpen_iff_mem_nhds]
  rintro w ⟨z, hz, rfl⟩
  rw [← G_nhds hv (h hz)]
  exact image_mem_map (hs.mem_nhds hz)

theorem H_left {z : ℂ} (hz : z ∈ withRails) : Hinv P (G P z) = z :=
  (G_inj hv).leftInvOn_invFunOn hz

theorem H_deriv {z : ℂ} (hz : z ∈ rect) :
    HasDerivAt (Hinv P) (deriv (G P) z)⁻¹ (G P z) := by
  have hzr := isOpen_rect.mem_nhds hz
  have hc : ContinuousAt (Hinv P) (G P z) := by
    rw [ContinuousAt, H_left hv (rect_sub hz), ← G_nhds hv hz, tendsto_map'_iff]
    refine tendsto_id.congr' ?_
    filter_upwards [hzr] with x hx
    exact (H_left hv (rect_sub hx)).symm
  refine HasDerivAt.of_local_left_inverse (f := G P) hc ?_ (G_ne hv hz) ?_
  · rw [H_left hv (rect_sub hz)]
    exact ((G_diff hv).differentiableAt hzr).hasDerivAt
  · rw [← G_nhds hv hz, eventually_map]
    filter_upwards [hzr] with x hx
    rw [H_left hv (rect_sub hx)]

theorem rho_meas : Measurable (ρ P) := by
  unfold ρ
  rw [← piecewise_eq_indicator]
  refine ContinuousOn.measurable_piecewise ?_ continuousOn_const
    (G_open hv isOpen_rect Subset.rfl).measurableSet
  rintro w ⟨z, hz, rfl⟩
  refine (ENNReal.continuous_ofReal.continuousAt.comp ?_).continuousWithinAt
  refine (ContinuousAt.inv₀ ?_ ?_).norm
  · refine ContinuousAt.comp (g := deriv (G P)) ?_ (H_deriv hv hz).continuousAt
    rw [H_left hv (rect_sub hz)]
    exact (((G_diff hv).analyticOnNhd isOpen_rect).deriv z hz).continuousAt
  · rw [H_left hv (rect_sub hz)]
    exact G_ne hv hz

theorem rho_area : ∫⁻ w, ρ P w ^ 2 = 8 := by
  have e : (fun w => ρ P w ^ 2) = (G P '' rect).indicator
      fun w => ENNReal.ofReal ‖(deriv (G P) (Hinv P w))⁻¹‖ ^ 2 := by
    funext w
    unfold ρ
    by_cases h : w ∈ G P '' rect <;> simp [h]
  rw [e, lintegral_indicator (G_open hv isOpen_rect Subset.rfl).measurableSet,
    area_image isOpen_rect (G_diff hv) ((G_inj hv).mono rect_sub)]
  have h1 : ∫⁻ z in rect, ENNReal.ofReal (Complex.normSq (deriv (G P) z)) *
      ENNReal.ofReal ‖(deriv (G P) (Hinv P (G P z)))⁻¹‖ ^ 2 = ∫⁻ _ in rect, 1 := by
    refine setLIntegral_congr_fun isOpen_rect.measurableSet fun z hz => ?_
    have hn := G_ne hv hz
    rw [H_left hv (rect_sub hz), ← ENNReal.ofReal_pow (norm_nonneg _),
      ← ENNReal.ofReal_mul (Complex.normSq_nonneg _), Complex.normSq_eq_norm_sq, norm_inv,
      inv_pow, mul_inv_cancel₀ (pow_ne_zero _ (norm_ne_zero_iff.2 hn)), ENNReal.ofReal_one]
  rw [h1, setLIntegral_one, volume_rect]

theorem O_im {w : ℂ} (hw : w ∈ O P) : 0 < w.im := by
  obtain ⟨z, hz, h⟩ := (common_sub P hv hw).1
  rw [← OnePoint.coe_injective h]
  exact hz

theorem wall_eq : P.wall = P.gate 0 '' transverse := by
  ext x
  simp [Partition.wall]

theorem mem_wall {w : ℂ} : pt w ∈ P.wall ↔ w ∈ W P := by
  have ht : transverse ⊆ withRails := fun _ h => h.1
  rw [wall_eq hv]
  constructor
  · rintro ⟨z, hz, h⟩
    rw [gate_eq hv (ht hz)] at h
    exact ⟨z, hz, OnePoint.coe_injective h⟩
  · rintro ⟨z, hz, rfl⟩
    exact ⟨z, hz, gate_eq hv (ht hz)⟩

theorem W_sub : W P ⊆ G P '' K := by
  rintro _ ⟨z, hz, rfl⟩
  refine ⟨z, ⟨?_, hz.1.2⟩, rfl⟩
  rw [hz.2]
  norm_num

theorem W_closed : IsClosed (W P) := by
  have h : transverse = (fun y : ℝ => (⟨0, y⟩ : ℂ)) '' Icc 0 1 := by
    ext z
    constructor
    · intro hz
      refine ⟨z.im, hz.1.2, ?_⟩
      apply Complex.ext
      · exact hz.2.symm
      · rfl
    · rintro ⟨y, hy, rfl⟩
      exact ⟨⟨by norm_num, hy⟩, rfl⟩
  have hc : Continuous fun y : ℝ => (⟨0, y⟩ : ℂ) := by
    have : (fun y : ℝ => (⟨0, y⟩ : ℂ)) = fun y : ℝ => (y : ℂ) * Complex.I := by
      funext y
      apply Complex.ext <;> simp
    rw [this]
    fun_prop
  have hk : IsCompact transverse := h ▸ isCompact_Icc.image hc
  exact (hk.image_of_continuousOn ((G_cont hv).mono fun _ h => h.1)).isClosed

theorem grow {T : Set ℂ} (hT : IsPreconnected T) (hu : ∀ w ∈ T, 0 < w.im ∧ w ∉ W P)
    (hn : (T ∩ O P).Nonempty) : T ⊆ O P := by
  obtain ⟨w1, h1, h2⟩ := hn
  obtain ⟨z0, _, hc⟩ := hv.2.2.2.2.2.1
  have hsub : pt '' T ⊆ half \ P.wall := by
    rintro _ ⟨w, hw, rfl⟩
    exact ⟨⟨w, (hu w hw).1, rfl⟩, fun h => (hu w hw).2 ((mem_wall hv).1 h)⟩
  have hp : IsPreconnected (pt '' T) := hT.image _ OnePoint.continuous_coe.continuousOn
  have h3 := hp.subset_connectedComponentIn (mem_image_of_mem pt h1) hsub
  have h4 : pt w1 ∈ connectedComponentIn (half \ P.wall) z0 := hc ▸ h2
  rw [← connectedComponentIn_eq h4, ← hc] at h3
  exact fun w hw => h3 (mem_image_of_mem pt hw)

theorem U_open : IsOpen {w : ℂ | 0 < w.im ∧ w ∉ W P} :=
  (isOpen_lt continuous_const Complex.continuous_im).inter (W_closed hv).isOpen_compl

theorem O_rel {w : ℂ} (hw : w ∈ closure (O P)) (h1 : 0 < w.im) (h2 : w ∉ W P) : w ∈ O P := by
  obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.1 (U_open hv) w ⟨h1, h2⟩
  obtain ⟨y, hy, hd⟩ := Metric.mem_closure_iff.1 hw ε hε
  exact grow hv (convex_ball w ε).isPreconnected (fun x hx => hb hx)
    ⟨y, by rwa [mem_ball'], hy⟩ (mem_ball_self hε)

theorem O_open : IsOpen (O P) := by
  rw [Metric.isOpen_iff]
  intro w hw
  have h1 := O_im hv hw
  have h2 : w ∉ W P := fun h => (common_sub P hv hw).2 ((mem_wall hv).2 h)
  obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.1 (U_open hv) w ⟨h1, h2⟩
  exact ⟨ε, hε, grow hv (convex_ball w ε).isPreconnected (fun x hx => hb hx)
    ⟨w, mem_ball_self hε, hw⟩⟩

theorem O_real {w : ℂ} (hw : w ∈ closure (O P)) (h1 : w.im = 0) (h2 : w ∉ W P) :
    ∃ ε > 0, ∀ x ∈ ball w ε, 0 ≤ x.im → x ∈ closure (O P) := by
  obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.1 (W_closed hv).isOpen_compl w h2
  have hconv : Convex ℝ (ball w ε ∩ {x : ℂ | 0 < x.im}) :=
    (convex_ball w ε).inter (convex_halfSpace_im_gt 0)
  obtain ⟨y, hy, hd⟩ := Metric.mem_closure_iff.1 hw ε hε
  have hsub : ball w ε ∩ {x : ℂ | 0 < x.im} ⊆ O P :=
    grow hv hconv.isPreconnected (fun x hx => ⟨hx.2, hb hx.1⟩)
      ⟨y, ⟨by rwa [mem_ball'], O_im hv hy⟩, hy⟩
  refine ⟨ε, hε, fun x hx hx0 => closure_mono hsub ?_⟩
  have ht : Tendsto (fun n : ℕ => x + ((1 / ((n : ℝ) + 1) : ℝ) : ℂ) * Complex.I) atTop (𝓝 x) := by
    have h := ((Complex.continuous_ofReal.tendsto 0).comp
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))).mul_const Complex.I
    simpa using h.const_add x
  refine mem_closure_of_tendsto ht ?_
  filter_upwards [ht.eventually (isOpen_ball.mem_nhds hx)] with n hn
  have him : (x + ((1 / ((n : ℝ) + 1) : ℝ) : ℂ) * Complex.I).im = x.im + 1 / ((n : ℝ) + 1) := by
    rw [Complex.add_im, Complex.mul_I_im, Complex.ofReal_re]
  have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
  refine ⟨hn, ?_⟩
  show (0 : ℝ) < _
  rw [him]
  linarith

theorem gate_side {z : ℂ} (hz : z ∈ rect) : G P z ∈ O P ↔ z.re < 0 := by
  have h := hv.2.2.2.2.2.2 0 z hz
  rwa [gate_eq hv (rect_sub hz)] at h

/-! ## A path from a far bank point to the common domain is long -/

def Φ (P : Partition 1) (w : ℂ) : ℝ :=
  if w ∈ G P '' K then (Hinv P w).re else if w ∈ closure (O P) then -(15 / 4) else 15 / 4

theorem Phi_rect {z : ℂ} (hz : z ∈ rect) :
    Φ P (G P z) = max (-(15 / 4)) (min z.re (15 / 4)) := by
  by_cases h : |z.re| ≤ 15 / 4
  · have hk : z ∈ K := ⟨h, hz.2.1.le, hz.2.2.le⟩
    have h' := abs_le.1 h
    rw [Φ, if_pos (mem_image_of_mem _ hk), H_left hv (rect_sub hz), min_eq_left h'.2,
      max_eq_right h'.1]
  · have hk : G P z ∉ G P '' K := by
      rintro ⟨z', hz', e⟩
      have := G_inj hv (K_sub hz') (rect_sub hz) e
      exact h (this ▸ hz'.1)
    rw [Φ, if_neg hk]
    rcases lt_or_gt_of_ne (show z.re ≠ 0 from fun e => h (by rw [e]; norm_num)) with hn | hp
    · have hlt : z.re < -(15 / 4) := by
        rw [abs_of_neg hn] at h
        linarith
      rw [if_pos (subset_closure ((gate_side hv hz).2 hn)),
        min_eq_left (by linarith), max_eq_left hlt.le]
    · have hlt : 15 / 4 < z.re := by
        rw [abs_of_pos hp] at h
        linarith
      have hc : G P z ∉ closure (O P) := by
        intro hc
        have hw : G P z ∉ W P := fun hw => hk (W_sub hv hw)
        have := (gate_side hv hz).1 (O_rel hv hc (G_im_pos hv hz) hw)
        linarith
      rw [if_neg hc, min_eq_right hlt.le, max_eq_right (by norm_num)]

theorem Phi_range (w : ℂ) : Φ P w ∈ Icc (-(15 / 4) : ℝ) (15 / 4) := by
  unfold Φ
  split_ifs with h1 h2
  · obtain ⟨z, hz, rfl⟩ := h1
    rw [H_left hv (K_sub hz)]
    exact abs_le.1 hz.1
  · exact ⟨le_rfl, by norm_num⟩
  · exact ⟨by norm_num, le_rfl⟩

theorem Phi_cont {w0 : ℂ} (h : 0 < w0.im ∨ (w0.im = 0 ∧ w0 ∉ G P '' K)) :
    ContinuousWithinAt (Φ P) {w : ℂ | 0 ≤ w.im} w0 := by
  by_cases hk : w0 ∈ G P '' K
  · have him : 0 < w0.im := h.resolve_right fun c => c.2 hk
    obtain ⟨z0, hz0, rfl⟩ := hk
    have hr : z0 ∈ rect := by
      by_contra hn
      exact him.ne' (G_im_rail hv ⟨K_sub hz0, hn⟩)
    refine ContinuousAt.continuousWithinAt ?_
    rw [ContinuousAt, ← G_nhds hv hr, tendsto_map'_iff, Phi_rect hv hr]
    have hc : Continuous fun z : ℂ => max (-(15 / 4) : ℝ) (min z.re (15 / 4)) := by fun_prop
    refine (hc.tendsto z0).congr' ?_
    filter_upwards [isOpen_rect.mem_nhds hr] with z hz
    exact (Phi_rect hv hz).symm
  · have hcl : IsClosed (G P '' K) :=
      (K_compact.image_of_continuousOn ((G_cont hv).mono K_sub)).isClosed
    have hev : ∀ᶠ w in 𝓝 w0, w ∉ G P '' K := hcl.isOpen_compl.mem_nhds hk
    by_cases hc : w0 ∈ closure (O P)
    · have hw : w0 ∉ W P := fun e => hk (W_sub hv e)
      have hin : ∀ᶠ w in 𝓝[{w : ℂ | 0 ≤ w.im}] w0, w ∈ closure (O P) := by
        rcases h with h | h
        · refine nhdsWithin_le_nhds ?_
          exact mem_of_superset ((O_open hv).mem_nhds (O_rel hv hc h hw)) subset_closure
        · obtain ⟨ε, hε, hs⟩ := O_real hv hc h.1 hw
          filter_upwards [nhdsWithin_le_nhds (ball_mem_nhds w0 hε), self_mem_nhdsWithin]
            with w h1 h2
          exact hs w h1 h2
      have e : Φ P w0 = -(15 / 4) := by rw [Φ, if_neg hk, if_pos hc]
      rw [ContinuousWithinAt, e]
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [hin, nhdsWithin_le_nhds hev] with w h1 h2
      rw [Φ, if_neg h2, if_pos h1]
    · refine ContinuousAt.continuousWithinAt ?_
      have e : Φ P w0 = 15 / 4 := by rw [Φ, if_neg hk, if_neg hc]
      rw [ContinuousAt, e]
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [hev, isClosed_closure.isOpen_compl.mem_nhds hc] with w h1 h2
      rw [Φ, if_neg h1, if_neg h2]

theorem path_long (γ γ' : ℝ → ℂ) {T : ℝ} (hT : 0 < T) (hd : ∀ t, HasDerivAt γ (γ' t) t)
    (hin : ∀ t ∈ Ioo 0 T, 0 < (γ t).im) (h0im : (γ 0).im = 0) (h0 : γ 0 ∉ G P '' K)
    (h0' : γ 0 ∉ closure (O P)) (h1im : 0 ≤ (γ T).im) (h1 : γ T ∉ G P '' K)
    (h1' : γ T ∈ closure (O P)) :
    ENNReal.ofReal (15 / 2) ≤ ∫⁻ t in Ioo 0 T, ρ P (γ t) * ENNReal.ofReal ‖γ' t‖ := by
  have hγ : Continuous γ := continuous_iff_continuousAt.2 fun t => (hd t).continuousAt
  have hpt : ∀ t ∈ Icc 0 T, 0 < (γ t).im ∨ ((γ t).im = 0 ∧ γ t ∉ G P '' K) := by
    intro t ht
    rcases eq_or_lt_of_le ht.1 with rfl | ht0
    · exact Or.inr ⟨h0im, h0⟩
    rcases eq_or_lt_of_le ht.2 with rfl | htT
    · rcases eq_or_lt_of_le h1im with e | e
      · exact Or.inr ⟨e.symm, h1⟩
      · exact Or.inl e
    exact Or.inl (hin t ⟨ht0, htT⟩)
  set f : ℝ → ℝ := fun t => Φ P (γ t) with hf
  have hfc : ContinuousOn f (Icc 0 T) := by
    intro t ht
    refine (Phi_cont hv (hpt t ht)).comp hγ.continuousWithinAt fun s hs => ?_
    rcases hpt s hs with h | h
    · exact le_of_lt h
    · exact h.1.ge
  have f0 : f 0 = 15 / 4 := by simp only [hf, Φ, if_neg h0, if_neg h0']
  have fT : f T = -(15 / 4) := by simp only [hf, Φ, if_neg h1, if_pos h1']
  have hA : IsCompact (Icc 0 T ∩ f ⁻¹' {15 / 4}) :=
    isCompact_Icc.of_isClosed_subset
      (hfc.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton) inter_subset_left
  obtain ⟨a, ⟨haI, ha⟩, hamax⟩ := hA.exists_isGreatest ⟨0, ⟨le_rfl, hT.le⟩, f0⟩
  have hsub : Icc a T ⊆ Icc 0 T := Icc_subset_Icc_left haI.1
  have hD : IsCompact (Icc a T ∩ f ⁻¹' {-(15 / 4)}) :=
    isCompact_Icc.of_isClosed_subset
      ((hfc.mono hsub).preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton)
      inter_subset_left
  obtain ⟨d, ⟨hdI, hdv⟩, hdmin⟩ := hD.exists_isLeast ⟨T, ⟨haI.2, le_rfl⟩, fT⟩
  have ha' : f a = 15 / 4 := ha
  have hd' : f d = -(15 / 4) := hdv
  have had : a ≤ d := hdI.1
  have hI : ∀ t ∈ Ioo a d, ∃ z ∈ rect, γ t = G P z ∧
      HasDerivAt f (γ' t * (deriv (G P) z)⁻¹).re t := by
    intro t ht
    have ht0 : t ∈ Ioo 0 T := ⟨lt_of_le_of_lt haI.1 ht.1, lt_of_lt_of_le ht.2 hdI.2⟩
    have n1 : f t ≠ 15 / 4 := fun e =>
      absurd (hamax ⟨Ioo_subset_Icc_self ht0, e⟩) (not_le.2 ht.1)
    have n2 : f t ≠ -(15 / 4) := fun e =>
      absurd (hdmin ⟨⟨ht.1.le, ht0.2.le⟩, e⟩) (not_le.2 ht.2)
    have hk : γ t ∈ G P '' K := by
      by_contra hn
      simp only [hf, Φ, if_neg hn] at n1 n2
      split_ifs at n1 n2 <;> contradiction
    obtain ⟨z, hz, e⟩ := hk
    have hr : z ∈ rect := by
      by_contra hn
      exact (hin t ht0).ne' (e ▸ G_im_rail hv ⟨K_sub hz, hn⟩)
    have hfz : f t = z.re := by
      simp only [hf, Φ, if_pos (show γ t ∈ G P '' K from ⟨z, hz, e⟩)]
      rw [← e, H_left hv (K_sub hz)]
    have hz' : |z.re| < 15 / 4 := by
      refine lt_of_le_of_ne hz.1 fun c => ?_
      rcases (abs_eq (by norm_num : (0 : ℝ) ≤ 15 / 4)).1 c with c | c
      · exact n1 (hfz.trans c)
      · exact n2 (hfz.trans c)
    refine ⟨z, hr, e.symm, ?_⟩
    set V : Set ℂ := rect ∩ {x | |x.re| < 15 / 4} with hV
    have hVo : IsOpen V := isOpen_rect.inter
      (isOpen_lt (continuous_abs.comp Complex.continuous_re) continuous_const)
    have hev : f =ᶠ[𝓝 t] fun s => (Hinv P (γ s)).re := by
      have : ∀ᶠ s in 𝓝 t, γ s ∈ G P '' V :=
        hγ.continuousAt.preimage_mem_nhds
          ((G_open hv hVo inter_subset_left).mem_nhds ⟨z, ⟨hr, hz'⟩, e⟩)
      filter_upwards [this] with s hs
      obtain ⟨x, hx, ex⟩ := hs
      have hk : x ∈ K := ⟨le_of_lt hx.2, hx.1.2.1.le, hx.1.2.2.le⟩
      simp only [hf, Φ, if_pos (show γ s ∈ G P '' K from ⟨x, hk, ex⟩)]
    have h2 : HasDerivAt (Hinv P) (deriv (G P) z)⁻¹ (γ t) := e ▸ H_deriv hv hr
    have h3 := (h2.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt t (hd t)
    have h4 := Complex.reCLM.hasFDerivAt.comp_hasDerivAt t h3
    refine HasDerivAt.congr_of_eventuallyEq ?_ hev
    simpa [Function.comp_def, mul_comm] using h4
  have hbound : ∀ t ∈ Ioo a d, ‖deriv f t‖ₑ ≤ ρ P (γ t) * ENNReal.ofReal ‖γ' t‖ := by
    intro t ht
    obtain ⟨z, hz, e, h⟩ := hI t ht
    have hr : ρ P (γ t) = ENNReal.ofReal ‖(deriv (G P) z)⁻¹‖ := by
      rw [ρ, indicator_of_mem (show γ t ∈ G P '' rect from ⟨z, hz, e.symm⟩), e,
        H_left hv (rect_sub hz)]
    rw [h.deriv, hr, ← ENNReal.ofReal_mul (norm_nonneg _), ← ofReal_norm_eq_enorm]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [Real.norm_eq_abs, mul_comm, ← norm_mul]
    exact Complex.abs_re_le_norm _
  set I := ∫⁻ t in Ioo a d, ρ P (γ t) * ENNReal.ofReal ‖γ' t‖ with hIdef
  have hIle : I ≤ ∫⁻ t in Ioo 0 T, ρ P (γ t) * ENNReal.ofReal ‖γ' t‖ :=
    lintegral_mono_set (Ioo_subset_Ioo haI.1 hdI.2)
  refine le_trans ?_ hIle
  by_cases htop : I = ⊤
  · rw [htop]
    exact le_top
  have hL : ∫⁻ t in Ioo a d, ‖deriv f t‖ₑ ≤ I := setLIntegral_mono' measurableSet_Ioo hbound
  have hint : IntervalIntegrable (deriv f) volume a d := by
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le had]
    exact ⟨(measurable_deriv f).aestronglyMeasurable,
      lt_of_le_of_lt hL (lt_top_iff_ne_top.2 htop)⟩
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le had
    (hfc.mono (Icc_subset_Icc haI.1 hdI.2))
    (fun t ht => by
      obtain ⟨_, _, _, h⟩ := hI t ht
      exact h.differentiableAt.hasDerivAt) hint
  rw [intervalIntegral.integral_of_le had, integral_Ioc_eq_integral_Ioo, ha', hd'] at hftc
  have h5 := enorm_integral_le_lintegral_enorm (μ := volume.restrict (Ioo a d)) (deriv f)
  rw [hftc] at h5
  refine le_trans (le_of_eq ?_) (h5.trans hL)
  rw [← ofReal_norm_eq_enorm]
  norm_num

end

/-! ## No front curve beyond the reading -/

def M (s : Side) : ℂ →L[ℝ] ℂ :=
  s.select (-(Complex.conjCLE : ℂ →L[ℝ] ℂ)) (ContinuousLinearMap.id ℝ ℂ)

theorem M_im (s : Side) (w : ℂ) : (M s w).im = w.im := by cases s <;> simp [M, Side.select]
theorem M_norm (s : Side) (w : ℂ) : ‖M s w‖ = ‖w‖ := by cases s <;> simp [M, Side.select]
theorem M_M (s : Side) (w : ℂ) : M s (M s w) = w := by cases s <;> simp [M, Side.select]
theorem M_real (s : Side) (x : ℝ) : M s x = ((s.sign * x : ℝ) : ℂ) := by
  cases s <;> simp [M, Side.select, Side.sign]

theorem M_mp (s : Side) : MeasurePreserving (M s) := by
  cases s
  · have : ⇑(M .left) = (fun w : ℂ => -w) ∘ Complex.conjLIE := by
      funext w
      simp [M, Side.select]
    rw [this]
    exact (Measure.measurePreserving_neg volume).comp Complex.conjLIE.measurePreserving
  · have : ⇑(M .right) = id := by
      funext w
      simp [M, Side.select]
    rw [this]
    exact MeasurePreserving.id _

def strip : Set ℂ := {z | 0 < z.im ∧ z.im < π}

def σ (s : Side) (b : ℝ) (ρ0 : ℂ → ℝ≥0∞) : ℂ → ℝ≥0∞ :=
  strip.indicator fun ζ =>
    ρ0 (M s (b * Complex.exp ζ)) * ENNReal.ofReal (b * Real.exp ζ.re)

theorem isOpen_strip : IsOpen strip :=
  (isOpen_lt continuous_const Complex.continuous_im).inter
    (isOpen_lt Complex.continuous_im continuous_const)

theorem sigma_meas (s : Side) (b : ℝ) {ρ0 : ℂ → ℝ≥0∞} (h : Measurable ρ0) :
    Measurable (σ s b ρ0) := by
  refine Measurable.indicator (Measurable.mul (h.comp ?_) ?_) isOpen_strip.measurableSet
  · exact ((M s).continuous.comp (continuous_const.mul Complex.continuous_exp)).measurable
  · exact (ENNReal.continuous_ofReal.comp (continuous_const.mul
      (Real.continuous_exp.comp Complex.continuous_re))).measurable

theorem sigma_area (s : Side) {b : ℝ} (hb : 0 < b) {ρ0 : ℂ → ℝ≥0∞} (h : Measurable ρ0) :
    ∫⁻ z, σ s b ρ0 z ^ 2 ≤ ∫⁻ w, ρ0 w ^ 2 := by
  have e : (fun z => σ s b ρ0 z ^ 2) = strip.indicator fun ζ =>
      ENNReal.ofReal (b * Real.exp ζ.re) ^ 2 * ρ0 (M s (b * Complex.exp ζ)) ^ 2 := by
    funext z
    unfold σ
    by_cases hz : z ∈ strip <;> simp [hz, mul_pow, mul_comm]
  have hd : ∀ ζ : ℂ, HasDerivAt (fun ζ => (b : ℂ) * Complex.exp ζ) (b * Complex.exp ζ) ζ :=
    fun ζ => (Complex.hasDerivAt_exp ζ).const_mul _
  have hi : InjOn (fun ζ => (b : ℂ) * Complex.exp ζ) strip := by
    intro x hx y hy hxy
    have hb' : (b : ℂ) ≠ 0 := by exact_mod_cast hb.ne'
    exact Complex.exp_inj_of_neg_pi_lt_of_le_pi (lt_trans (neg_lt_zero.2 Real.pi_pos) hx.1)
      hx.2.le (lt_trans (neg_lt_zero.2 Real.pi_pos) hy.1) hy.2.le (mul_left_cancel₀ hb' hxy)
  have hA := area_image isOpen_strip
    (fun ζ _ => (hd ζ).differentiableAt.differentiableWithinAt) hi (fun w => ρ0 (M s w) ^ 2)
  rw [e, lintegral_indicator isOpen_strip.measurableSet]
  have hcongr : ∫⁻ ζ in strip, ENNReal.ofReal (b * Real.exp ζ.re) ^ 2 *
        ρ0 (M s (b * Complex.exp ζ)) ^ 2 =
      ∫⁻ w in (fun ζ => (b : ℂ) * Complex.exp ζ) '' strip, ρ0 (M s w) ^ 2 := by
    rw [hA]
    refine setLIntegral_congr_fun isOpen_strip.measurableSet fun ζ _ => ?_
    rw [(hd ζ).deriv, Complex.normSq_eq_norm_sq, norm_mul, Complex.norm_exp,
      Complex.norm_real, Real.norm_of_nonneg hb.le,
      ENNReal.ofReal_pow (by positivity)]
  rw [hcongr]
  refine (setLIntegral_le_lintegral _ _).trans (le_of_eq ?_)
  exact (M_mp s).lintegral_comp (h.pow_const 2)

theorem arg_cont : ContinuousOn Complex.arg {z : ℂ | 0 ≤ z.im ∧ z ≠ 0} := by
  intro z hz
  by_cases h : z ∈ Complex.slitPlane
  · exact (Complex.continuousAt_arg h).continuousWithinAt
  · rw [Complex.mem_slitPlane_iff, not_or, not_lt, not_not] at h
    have hre : z.re < 0 := lt_of_le_of_ne h.1 fun e => hz.2 (Complex.ext e h.2)
    exact (Complex.continuousWithinAt_arg_of_re_neg_of_im_zero hre h.2).mono fun _ hx => hx.1

theorem gate_void {P : Partition 1} {N : ℕ} {B δ : ℝ} (hv : P.valid N B δ) (s : Side)
    {b : ℝ} (hb : 0 < b)
    (hreal : ∀ y ∈ s.ray, realPt y ∈ closure P.common → |y| ≤ b)
    (hrail : ∀ z ∈ withRails \ rect, ∀ y ∈ s.ray, P.gate 0 z = realPt y → |y| ≤ b)
    (c : Curve) (hc : c.Simple) (hc0 : c.start = pt 0) (hch : c.trace ⊆ closure half)
    (hcc : c.trace ⊆ closure P.common) (hcx : Disjoint c.trace P.excluded)
    (hfar : ∃ t ∈ unitInterval, c.run t = pole ∨ b ≤ ‖value (c.run t)‖) : False := by
  have hrc : ContinuousOn c.run unitInterval := N1_2.continuousOn_run c
  have hptc : Continuous pt := OnePoint.continuous_coe
  have hFclosed : IsClosed (pt '' ball (0 : ℂ) b)ᶜ :=
    (OnePoint.isOpenEmbedding_coe.isOpenMap _ isOpen_ball).isClosed_compl
  have hF : IsCompact (unitInterval ∩ c.run ⁻¹' (pt '' ball (0 : ℂ) b)ᶜ) :=
    isCompact_Icc.of_isClosed_subset
      (hrc.preimage_isClosed_of_isClosed isClosed_Icc hFclosed) inter_subset_left
  have hFne : (unitInterval ∩ c.run ⁻¹' (pt '' ball (0 : ℂ) b)ᶜ).Nonempty := by
    obtain ⟨t, ht, h⟩ := hfar
    refine ⟨t, ht, ?_⟩
    rintro ⟨w, hw, e⟩
    rw [mem_ball_zero_iff] at hw
    have e' : c.run t = pt w := e.symm
    rcases h with h | h
    · exact OnePoint.coe_ne_infty w (e'.symm.trans h)
    · rw [e'] at h
      exact absurd hw (not_lt.2 h)
  obtain ⟨τ, ⟨hτI, hτ⟩, hτmin⟩ := hF.exists_isLeast hFne
  have h00 : c.run 0 = pt 0 := hc0
  have hτ0 : 0 < τ := by
    refine lt_of_le_of_ne hτI.1 fun e => hτ ?_
    exact ⟨0, mem_ball_self hb, h00.symm.trans (by rw [e])⟩
  have hsub : Icc 0 τ ⊆ unitInterval := Icc_subset_Icc_right hτI.2
  have hlt : ∀ t ∈ Ico 0 τ, c.run t ∈ pt '' ball (0 : ℂ) b := by
    intro t ht
    by_contra h
    exact absurd (hτmin ⟨hsub ⟨ht.1, ht.2.le⟩, h⟩) (not_le.2 ht.2)
  have hle : ∀ t ∈ Icc 0 τ, c.run t ∈ pt '' closedBall (0 : ℂ) b := by
    have hcl : IsClosed (pt '' closedBall (0 : ℂ) b) :=
      ((isCompact_closedBall _ _).image hptc).isClosed
    have h : Icc 0 τ ∩ c.run ⁻¹' (pt '' closedBall (0 : ℂ) b) = Icc 0 τ := by
      refine Subset.antisymm inter_subset_left ?_
      have h1 : Ico 0 τ ⊆ Icc 0 τ ∩ c.run ⁻¹' (pt '' closedBall (0 : ℂ) b) := fun t ht =>
        ⟨Ico_subset_Icc_self ht, image_mono ball_subset_closedBall (hlt t ht)⟩
      have h2 := closure_minimal h1
        ((hrc.mono hsub).preimage_isClosed_of_isClosed isClosed_Icc hcl)
      rwa [closure_Ico hτ0.ne] at h2
    intro t ht
    rw [← h] at ht
    exact ht.2
  set w : ℝ → ℂ := fun t => value (c.run t) with hw
  have hrun : ∀ t ∈ Icc 0 τ, c.run t = pt (w t) ∧ ‖w t‖ ≤ b := by
    intro t ht
    obtain ⟨x, hx, e⟩ := hle t ht
    have e1 : w t = x := by simp only [hw]; rw [← e]; rfl
    rw [e1]
    exact ⟨e.symm, mem_closedBall_zero_iff.1 hx⟩
  have hwc : ContinuousOn w (Icc 0 τ) := by
    refine (OnePoint.isOpenEmbedding_coe.isEmbedding.continuousOn_iff).2 ?_
    exact (hrc.mono hsub).congr fun t ht => (hrun t ht).1.symm
  have hwτ : ‖w τ‖ = b := by
    refine le_antisymm (hrun τ ⟨hτ0.le, le_rfl⟩).2 (not_lt.1 fun h => hτ ?_)
    exact ⟨w τ, mem_ball_zero_iff.2 h, (hrun τ ⟨hτ0.le, le_rfl⟩).1.symm⟩
  have hw0 : w 0 = 0 := by simp only [hw]; rw [h00]; rfl
  have hwne : ∀ t ∈ Ioc 0 τ, w t ≠ 0 := by
    intro t ht h
    have h1 := (hrun t (Ioc_subset_Icc_self ht)).1
    rw [h] at h1
    have := hc (hsub (Ioc_subset_Icc_self ht)) (show (0 : ℝ) ∈ unitInterval by simp)
      (h1.trans h00.symm)
    exact ht.1.ne' this
  have htr : ∀ t ∈ Icc 0 τ, pt (w t) ∈ c.trace := fun t ht =>
    ⟨t, hsub ht, (hrun t ht).1⟩
  have hwim : ∀ t ∈ Icc 0 τ, 0 ≤ (w t).im := by
    intro t ht
    have h := hch (htr t ht)
    have hp := (OnePoint.isOpenEmbedding_coe.isOpenMap.preimage_closure_eq_closure_preimage
      OnePoint.continuous_coe half)
    have h1 : w t ∈ (OnePoint.some : ℂ → Sph) ⁻¹' closure half := h
    rw [hp] at h1
    have h2 : (OnePoint.some ⁻¹' half : Set ℂ) = {z : ℂ | 0 < z.im} := by
      exact preimage_image_eq _ OnePoint.coe_injective
    rw [h2, Complex.closure_setOf_lt_im] at h1
    exact h1
  set u : ℝ → ℝ := fun t => Real.log (‖w t‖ / b) with hu
  set v : ℝ → ℝ := fun t => Complex.arg (M s (w t)) with hvv
  have hIoc : Ioc 0 τ ⊆ Icc 0 τ := Ioc_subset_Icc_self
  have hnorm : ∀ t ∈ Ioc 0 τ, 0 < ‖w t‖ / b := fun t ht =>
    div_pos (norm_pos_iff.2 (hwne t ht)) hb
  have huc : ContinuousOn u (Ioc 0 τ) :=
    (((hwc.mono hIoc).norm).div_const b).log fun t ht => (hnorm t ht).ne'
  have hvc : ContinuousOn v (Ioc 0 τ) := by
    refine arg_cont.comp ((M s).continuous.comp_continuousOn (hwc.mono hIoc)) fun t ht => ?_
    refine ⟨by rw [M_im]; exact hwim t (hIoc ht), fun h => hwne t ht ?_⟩
    have := congrArg (M s) h
    rwa [M_M, map_zero] at this
  have hu0 : ∀ t ∈ Ioc 0 τ, u t ≤ 0 := by
    intro t ht
    exact Real.log_nonpos (hnorm t ht).le
      ((div_le_one hb).2 (hrun t (hIoc ht)).2)
  have huτ : u τ = 0 := by simp only [hu]; rw [hwτ, div_self hb.ne', Real.log_one]
  have hv01 : ∀ t ∈ Ioc 0 τ, 0 ≤ v t ∧ v t ≤ π := fun t ht =>
    ⟨Complex.arg_nonneg_iff.2 (by rw [M_im]; exact hwim t (hIoc ht)), Complex.arg_le_pi _⟩
  have hinv : ∀ t ∈ Ioc 0 τ, M s (b * Complex.exp (⟨u t, v t⟩ : ℂ)) = w t := by
    intro t ht
    have e : (⟨u t, v t⟩ : ℂ) = (u t : ℂ) + (v t : ℂ) * Complex.I := by
      apply Complex.ext <;> simp
    have h1 : (b : ℂ) * Complex.exp (⟨u t, v t⟩ : ℂ) = M s (w t) := by
      rw [e, Complex.exp_add, ← Complex.ofReal_exp]
      simp only [hu, hvv]
      rw [Real.exp_log (hnorm t ht), ← mul_assoc, ← Complex.ofReal_mul,
        mul_div_cancel₀ _ hb.ne', ← M_norm s (w t), Complex.norm_mul_exp_arg_mul_I]
    rw [h1, M_M]
  obtain ⟨t0, ht0, ht0u⟩ : ∃ t0 ∈ Ioo 0 τ, u t0 < -π := by
    have h1 : Tendsto w (𝓝[Icc 0 τ] 0) (𝓝 0) := by
      have := hwc 0 ⟨le_rfl, hτ0.le⟩
      rwa [ContinuousWithinAt, hw0] at this
    have h2 : ∀ᶠ t in 𝓝[Ioo 0 τ] (0 : ℝ), ‖w t‖ < b * Real.exp (-π) := by
      have h3 : 𝓝[Ioo 0 τ] (0 : ℝ) ≤ 𝓝[Icc 0 τ] 0 := nhdsWithin_mono _ Ioo_subset_Icc_self
      have := (h1.mono_left h3).norm
      rw [norm_zero] at this
      exact this.eventually_lt_const (by positivity)
    haveI : (𝓝[Ioo 0 τ] (0 : ℝ)).NeBot := left_nhdsWithin_Ioo_neBot hτ0
    obtain ⟨t, h3, h4⟩ := (h2.and self_mem_nhdsWithin).exists
    refine ⟨t, h4, ?_⟩
    have h5 := hnorm t ⟨h4.1, h4.2.le⟩
    have h6 : ‖w t‖ / b < Real.exp (-π) := by rwa [div_lt_iff₀ hb, mul_comm]
    simpa [hu] using Real.log_lt_log h5 h6
  have hJ : Icc t0 τ ⊆ Ioc 0 τ := fun t ht => ⟨lt_of_lt_of_le ht0.1 ht.1, ht.2⟩
  have hτm : τ ∈ Ioc 0 τ := ⟨hτ0, le_rfl⟩
  have hρ := rho_meas hv
  have hA : ∫⁻ z, σ s b (ρ P) z ^ 2 ≤ 8 := (sigma_area s hb hρ).trans (rho_area hv).le
  have hstart : ∀ x : ℝ, 0 < x → M s ((b * Real.exp x : ℝ) : ℂ) ∉ G P '' K ∧
      M s ((b * Real.exp x : ℝ) : ℂ) ∉ closure (O P) := by
    intro x hx
    set y := s.sign * (b * Real.exp x) with hy
    have hyr : y ∈ s.ray := by
      show 0 < s.sign * y
      have : s.sign * s.sign = 1 := by cases s <;> simp [Side.sign]
      rw [hy, ← mul_assoc, this, one_mul]
      positivity
    have hyb : b < |y| := by
      have : |s.sign| = 1 := by cases s <;> simp [Side.sign]
      rw [hy, abs_mul, this, one_mul, abs_of_pos (by positivity)]
      exact lt_mul_of_one_lt_right hb (Real.one_lt_exp_iff.2 hx)
    rw [M_real, ← hy]
    constructor
    · rintro ⟨z, hz, e⟩
      have hg : P.gate 0 z = realPt y := by rw [gate_eq hv (K_sub hz), e]; rfl
      refine absurd (hrail z ⟨K_sub hz, fun h => ?_⟩ y hyr hg) (not_le.2 hyb)
      have := G_im_pos hv h
      rw [e, Complex.ofReal_im] at this
      exact lt_irrefl _ this
    · intro h
      refine absurd (hreal y hyr ?_) (not_le.2 hyb)
      have hp := (OnePoint.isOpenEmbedding_coe.isOpenMap.preimage_closure_eq_closure_preimage
        OnePoint.continuous_coe P.common)
      have h1 : (y : ℂ) ∈ OnePoint.some ⁻¹' closure P.common := by rw [hp]; exact h
      exact h1
  have hend : ∀ t ∈ Icc 0 τ, w t ∉ G P '' K ∧ w t ∈ closure (O P) := by
    intro t ht
    constructor
    · rintro ⟨z, hz, e⟩
      refine Set.disjoint_left.1 hcx (htr t ht) (mem_iUnion.2 ⟨0, z, K_sub hz, ?_⟩)
      rw [gate_eq hv (K_sub hz), e]
    · have hp := (OnePoint.isOpenEmbedding_coe.isOpenMap.preimage_closure_eq_closure_preimage
        OnePoint.continuous_coe P.common)
      have h1 : w t ∈ OnePoint.some ⁻¹' closure P.common := hcc (htr t ht)
      rw [hp] at h1
      exact h1
  have hfinal : ∀ (ζ ζ' : ℝ → ℂ) (T t1 : ℝ), 0 < T → t1 ∈ Ioc 0 τ →
      (∀ t, HasDerivAt ζ (ζ' t) t) → (∀ t ∈ Ioo 0 T, ζ t ∈ strip) →
      (∃ x : ℝ, 0 < x ∧ ζ 0 = x) → ζ T = ⟨u t1, v t1⟩ →
      ENNReal.ofReal (15 / 2) ≤ ∫⁻ t in Ioo 0 T, σ s b (ρ P) (ζ t) * ENNReal.ofReal ‖ζ' t‖ := by
    intro ζ ζ' T t1 hT ht1 hd hs h0 h1
    obtain ⟨x, hx, h0⟩ := h0
    set γ : ℝ → ℂ := fun t => M s (b * Complex.exp (ζ t)) with hγ
    set γ' : ℝ → ℂ := fun t => M s (b * (Complex.exp (ζ t) * ζ' t)) with hγ'
    have hγd : ∀ t, HasDerivAt γ (γ' t) t := fun t =>
      (M s).hasFDerivAt.comp_hasDerivAt t (((hd t).cexp).const_mul _)
    have e0 : γ 0 = M s ((b * Real.exp x : ℝ) : ℂ) := by
      simp only [hγ, h0]
      rw [Complex.ofReal_mul, Complex.ofReal_exp]
    have eT : γ T = w t1 := by simp only [hγ, h1]; exact hinv t1 ht1
    have him : ∀ t ∈ Ioo 0 T, 0 < (γ t).im := by
      intro t ht
      simp only [hγ, M_im]
      rw [Complex.im_ofReal_mul, Complex.exp_im]
      have := Real.sin_pos_of_pos_of_lt_pi (hs t ht).1 (hs t ht).2
      positivity
    have h := path_long hv γ γ' hT hγd him
      (by rw [e0, M_im, Complex.ofReal_im]) (e0 ▸ (hstart x hx).1) (e0 ▸ (hstart x hx).2)
      (eT ▸ hwim t1 (hIoc ht1)) (eT ▸ (hend t1 (hIoc ht1)).1) (eT ▸ (hend t1 (hIoc ht1)).2)
    refine h.trans (le_of_eq (setLIntegral_congr_fun measurableSet_Ioo fun t ht => ?_))
    have e : ‖γ' t‖ = b * Real.exp (ζ t).re * ‖ζ' t‖ := by
      simp only [hγ', M_norm]
      rw [norm_mul, norm_mul, Complex.norm_exp, Complex.norm_real, Real.norm_of_nonneg hb.le,
        mul_assoc]
    rw [e, σ, indicator_of_mem (hs t ht), ENNReal.ofReal_mul (by positivity), mul_assoc]
  by_cases hcase : π / 3 ≤ v τ
  · refine no_segments _ (sigma_meas s b hρ) hA fun x hx => ?_
    set φ : ℝ → ℝ := fun t => u t + v t with hφ
    have h1 : φ t0 ≤ x := by
      have := (hv01 t0 (hJ ⟨le_rfl, ht0.2.le⟩)).2
      have := hx.1
      simp only [hφ]
      linarith
    have h2 : x ≤ φ τ := by
      simp only [hφ, huτ, zero_add]
      exact le_trans hx.2.le hcase
    obtain ⟨t1, ht1, e⟩ := intermediate_value_Icc ht0.2.le
      ((huc.mono hJ).add (hvc.mono hJ)) ⟨h1, h2⟩
    have e' : u t1 + v t1 = x := e
    have ht1' := hJ ht1
    have hT : 0 < v t1 := by
      have := hu0 t1 ht1'
      have := hx.1
      linarith
    have h := hfinal (fun t => (x : ℂ) + (t : ℂ) * (-1 + Complex.I)) (fun _ => -1 + Complex.I)
      (v t1) t1 hT ht1'
      (fun t => by
        have := ((hasDerivAt_id t).ofReal_comp.mul_const (-1 + Complex.I)).const_add (x : ℂ)
        simpa using this)
      (fun t ht => by
        have him : ((x : ℂ) + (t : ℂ) * (-1 + Complex.I)).im = t := by simp
        exact ⟨by rw [him]; exact ht.1,
          by rw [him]; exact lt_of_lt_of_le ht.2 (hv01 t1 ht1').2⟩)
      ⟨x, hx.1, by simp⟩
      (by apply Complex.ext <;> simp <;> linarith)
    have hn : ‖(-1 + Complex.I : ℂ)‖ = √2 := by
      rw [Complex.norm_def, Complex.normSq_apply]
      norm_num
    rw [hn, lintegral_mul_const' _ _ ENNReal.ofReal_ne_top, mul_comm] at h
    refine h.trans (mul_le_mul' le_rfl ?_)
    refine le_trans (le_of_eq (setLIntegral_congr_fun measurableSet_Ioo fun t _ => ?_))
      (lintegral_mono_set (Ioo_subset_Ioo_right (hv01 t1 ht1').2))
    congr 1
    apply Complex.ext <;> simp
    ring
  · push Not at hcase
    refine no_circles _ (sigma_meas s b hρ) hA fun r hr => ?_
    have hr0 : 0 < r := lt_trans (by positivity) hr.1
    set ψ : ℝ → ℝ := fun t => ‖(u t : ℂ) + (v t : ℂ) * Complex.I‖ with hψ
    have hψc : ContinuousOn ψ (Icc t0 τ) :=
      (((Complex.continuous_ofReal.comp_continuousOn (huc.mono hJ))).add
        ((Complex.continuous_ofReal.comp_continuousOn (hvc.mono hJ)).mul continuousOn_const)).norm
    have h1 : ψ τ ≤ r := by
      simp only [hψ, huτ, Complex.ofReal_zero, zero_add, norm_mul, Complex.norm_I, mul_one,
        Complex.norm_real]
      rw [Real.norm_of_nonneg (hv01 τ hτm).1]
      exact le_of_lt (lt_trans hcase hr.1)
    have h2 : r ≤ ψ t0 := by
      have h3 := Complex.abs_re_le_norm ((u t0 : ℂ) + (v t0 : ℂ) * Complex.I)
      have h4 : ((u t0 : ℂ) + (v t0 : ℂ) * Complex.I).re = u t0 := by simp
      rw [h4] at h3
      have h5 := neg_le_abs (u t0)
      have := hr.2
      simp only [hψ]
      linarith
    obtain ⟨t1, ht1, e⟩ := intermediate_value_Icc' ht0.2.le hψc ⟨h1, h2⟩
    have ht1' := hJ ht1
    set q : ℂ := (u t1 : ℂ) + (v t1 : ℂ) * Complex.I with hq
    have hqr : ‖q‖ = r := e
    have hqre : q.re = u t1 := by simp [hq]
    have hqim : q.im = v t1 := by simp [hq]
    set θ := Complex.arg q with hθ
    have hθ0 : 0 ≤ θ := Complex.arg_nonneg_iff.2 (by rw [hqim]; exact (hv01 t1 ht1').1)
    have hθπ : θ ≤ π := Complex.arg_le_pi _
    have hθpos : 0 < θ := by
      refine lt_of_le_of_ne hθ0 fun h => ?_
      obtain ⟨h3, h4⟩ := Complex.arg_eq_zero_iff.1 h.symm
      have h5 : u t1 = 0 := le_antisymm (hu0 t1 ht1') (hqre ▸ h3)
      have h6 : q = 0 := Complex.ext (by rw [hqre, h5]; rfl) h4
      rw [h6, norm_zero] at hqr
      exact hr0.ne hqr
    have hqe : (r : ℂ) * Complex.exp (θ * Complex.I) = q := by
      rw [← hqr]
      exact Complex.norm_mul_exp_arg_mul_I q
    have h := hfinal (fun t => (r : ℂ) * Complex.exp (t * Complex.I))
      (fun t => (r : ℂ) * (Complex.exp (t * Complex.I) * Complex.I)) θ t1 hθpos ht1'
      (fun t => by
        have := (((hasDerivAt_id t).ofReal_comp.mul_const Complex.I).cexp).const_mul (r : ℂ)
        simpa using this)
      (fun t ht => by
        have him : ((r : ℂ) * Complex.exp (t * Complex.I)).im = r * Real.sin t := by
          rw [Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im]
        have h3 := Real.sin_pos_of_pos_of_lt_pi ht.1 (lt_of_lt_of_le ht.2 hθπ)
        have h4 : r * Real.sin t ≤ r := mul_le_of_le_one_right hr0.le (Real.sin_le_one t)
        exact ⟨by rw [him]; positivity, by rw [him]; exact lt_of_le_of_lt h4 hr.2⟩)
      ⟨r, hr0, by simp⟩
      (by
        show (r : ℂ) * Complex.exp (θ * Complex.I) = _
        rw [hqe]
        apply Complex.ext <;> simp [hq])
    have hn : ∀ t : ℝ, ‖(r : ℂ) * (Complex.exp (t * Complex.I) * Complex.I)‖ = r := by
      intro t
      rw [norm_mul, norm_mul, Complex.norm_exp_ofReal_mul_I, Complex.norm_I, Complex.norm_real,
        Real.norm_of_nonneg hr0.le]
      ring
    simp only [hn] at h
    rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top, mul_comm] at h
    exact h.trans (mul_le_mul' le_rfl (lintegral_mono_set (Ioo_subset_Ioo_right hθπ)))

/-! ## The departure comparison -/

theorem cum_eq (w : Word) (s : Side) (x : ℝ) :
    w.cum s x = ((w.atSide s).map fun p => if |p.1| ≤ x then p.2 else 0).sum := by
  unfold Word.cum
  simp only [List.get_eq_getElem]
  rw [← List.sum_ofFn]
  congr 1
  exact List.ofFn_getElem_eq_map (w.atSide s) fun p => if |p.1| ≤ x then p.2 else 0

theorem cum_bare (s : Side) (x : ℝ) : Word.bare.cum s x = 0 := by
  rw [cum_eq]
  cases s <;> rfl

theorem read_right {a b : ChordData} {u : Sph} {s : Side} {y : ℝ} (hy : y ∈ s.ray)
    (h : a.sameReading b u (realPt y)) :
    ∃ x ∈ s.ray, u = realPt x ∧ a.w.cum s |x| = b.w.cum s |y| := by
  have hy0 : y ≠ 0 := by
    intro e
    have h1 : 0 < s.sign * y := hy
    rw [e, mul_zero] at h1
    exact lt_irrefl _ h1
  rcases h with ⟨_, h⟩ | ⟨_, h⟩ | ⟨s', x, hx, y', hy', e1, e2, e3⟩
  · exact absurd h (OnePoint.coe_ne_infty _)
  · exact absurd (Complex.ofReal_eq_zero.1 (OnePoint.coe_injective h)) hy0
  · have e : y = y' := Complex.ofReal_injective (OnePoint.coe_injective e2)
    subst e
    have hs : s' = s := by
      have h1 : 0 < s.sign * y := hy
      have h2 : 0 < s'.sign * y := hy'
      cases s <;> cases s' <;> simp [Side.sign] at h1 h2 ⊢ <;> linarith
    subst hs
    exact ⟨x, hx, e1, e3⟩

theorem read_left {a b : ChordData} {v : Sph} {s : Side} {y : ℝ} (hy : y ∈ s.ray)
    (h : a.sameReading b (realPt y) v) :
    ∃ x ∈ s.ray, v = realPt x ∧ a.w.cum s |y| = b.w.cum s |x| := by
  have h' : b.sameReading a v (realPt y) := by
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨s', x, hx, y', hy', e1, e2, e3⟩
    · exact Or.inl ⟨h2, h1⟩
    · exact Or.inr (Or.inl ⟨h2, h1⟩)
    · exact Or.inr (Or.inr ⟨s', y', hy', x, hx, e2, e1, e3.symm⟩)
  obtain ⟨x, hx, e1, e2⟩ := read_right hy h'
  exact ⟨x, hx, e1, e2.symm⟩

/-- A real point of the closed common domain is read on the boundary, either on a rail
or through the core. -/
theorem core_point {P : Partition 1} {N : ℕ} {B δ : ℝ} (hv : P.valid N B δ) {y : ℝ}
    (hy : realPt y ∈ closure P.common) :
    ∃ z ∈ closure half \ half, P.core z = realPt y := by
  have hco : ContinuousOn P.core (closure half) := hv.2.2.2.2.1.1.1.2
  have hcl : IsClosed (P.core '' closure half) :=
    ((isClosed_closure.isCompact).image_of_continuousOn hco).isClosed
  obtain ⟨z, hz, e⟩ := closure_minimal (image_mono subset_closure) hcl hy
  refine ⟨z, ⟨hz, fun h => ?_⟩, e⟩
  have h1 := (common_sub P hv (show P.core z ∈ P.common from ⟨z, h, rfl⟩)).1
  rw [e] at h1
  obtain ⟨x, hx, ex⟩ := h1
  have e' : x = (y : ℂ) := OnePoint.coe_injective ex
  have : 0 < x.im := hx
  rw [e', Complex.ofReal_im] at this
  exact lt_irrefl _ this

theorem rail_of_wall {P : Partition 1} {N : ℕ} {B δ : ℝ} (hv : P.valid N B δ) {y : ℝ}
    (h : realPt y ∈ P.wall) : ∃ z ∈ withRails \ rect, P.gate 0 z = realPt y := by
  rw [wall_eq hv] at h
  obtain ⟨z, hz, e⟩ := h
  refine ⟨z, ⟨hz.1, fun hr => ?_⟩, e⟩
  have h1 := G_im_pos hv hr
  have h2 : G P z = y := by unfold G; rw [e]; rfl
  rw [h2, Complex.ofReal_im] at h1
  exact lt_irrefl _ h1

theorem wall_transfer {P Q : Partition 1} {N : ℕ} {B δ : ℝ} (hP : P.valid N B δ)
    (hQ : Q.valid N B δ) (heq : EqOn (P.d.f ∘ P.core) (Q.d.f ∘ Q.core) (closure half))
    (hpl : EqOn (P.place 0) (Q.place 0) withRails) {z : Sph} (hz : z ∈ closure half)
    (h : P.core z ∈ P.wall) : Q.core z ∈ Q.wall := by
  rw [wall_eq hP] at h
  obtain ⟨z0, hz0, e0⟩ := h
  rw [wall_eq hQ]
  refine ⟨z0, hz0, ?_⟩
  set zk : ℕ → ℂ := fun k => ⟨-(1 / ((k : ℝ) + 2)),
    z0.im * ((k : ℝ) / ((k : ℝ) + 2)) + 1 / ((k : ℝ) + 2)⟩ with hzk
  have hz01 := hz0.1.2
  have hk : ∀ k, zk k ∈ rect ∧ (zk k).re < 0 := by
    intro k
    have h2 : (0 : ℝ) < (k : ℝ) + 2 := by positivity
    have h3 : (0 : ℝ) < 1 / ((k : ℝ) + 2) := by positivity
    have h4 : 1 / ((k : ℝ) + 2) ≤ 1 / 2 :=
      one_div_le_one_div_of_le (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) k])
    have h5 : (0 : ℝ) ≤ (k : ℝ) / ((k : ℝ) + 2) := by positivity
    have h6 : (k : ℝ) / ((k : ℝ) + 2) + 2 * (1 / ((k : ℝ) + 2)) = 1 := by field_simp
    refine ⟨⟨?_, ?_, ?_⟩, by simp only [hzk]; linarith⟩
    · simp only [hzk, abs_neg]
      rw [abs_of_pos h3]
      linarith
    · simp only [hzk]
      have := mul_nonneg hz01.1 h5
      linarith
    · simp only [hzk]
      have := mul_le_of_le_one_left h5 hz01.2
      linarith
  have hlim : Tendsto zk atTop (𝓝 z0) := by
    have h1 : Tendsto (fun k : ℕ => 1 / ((k : ℝ) + 2)) atTop (𝓝 0) := by
      have := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1)
      refine this.congr fun k => ?_
      simp only [Function.comp_apply, Nat.cast_add, Nat.cast_one]
      ring
    have h2 : Tendsto (fun k : ℕ => (k : ℝ) / ((k : ℝ) + 2)) atTop (𝓝 1) := by
      have := (h1.const_mul 2).const_sub 1
      rw [mul_zero, sub_zero] at this
      refine this.congr fun k => ?_
      have : (0 : ℝ) < (k : ℝ) + 2 := by positivity
      field_simp
      ring
    have e : zk = fun k : ℕ => (((-(1 / ((k : ℝ) + 2))) : ℝ) : ℂ) +
        ((z0.im * ((k : ℝ) / ((k : ℝ) + 2)) + 1 / ((k : ℝ) + 2) : ℝ) : ℂ) * Complex.I := by
      funext k
      apply Complex.ext <;> simp [hzk, Complex.add_re, Complex.add_im, -Complex.ofReal_add,
        -Complex.ofReal_div, -Complex.ofReal_neg, -Complex.ofReal_mul]
    have hz : z0 = ((0 : ℝ) : ℂ) + ((z0.im * 1 + 0 : ℝ) : ℂ) * Complex.I := by
      apply Complex.ext
      · simp [hz0.2]
      · simp
    rw [e, hz]
    have h3 := h1.neg
    rw [neg_zero] at h3
    have h4 := (Complex.continuous_ofReal.tendsto _).comp h3
    have h5 := (Complex.continuous_ofReal.tendsto _).comp ((h2.const_mul z0.im).add h1)
    have h6 := h4.add (h5.mul_const Complex.I)
    simpa [Function.comp_def] using h6
  have hz0r : z0 ∈ withRails := hz0.1
  have hgl : ∀ R : Partition 1, R.valid N B δ → Tendsto (fun k => R.gate 0 (zk k)) atTop
      (𝓝 (R.gate 0 z0)) := by
    intro R hR
    refine ((hR.2.2.1 0).1 z0 hz0r).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨hlim, ?_⟩)
    exact Eventually.of_forall fun k => rect_sub (hk k).1
  have hw : ∀ k, ∃ x ∈ half, P.core x = P.gate 0 (zk k) := fun k =>
    (hP.2.2.2.2.2.2 0 (zk k) (hk k).1).2 (hk k).2
  choose x hx hxe using hw
  set U : Ultrafilter ℕ := Ultrafilter.of atTop with hU
  have hUle : (U : Filter ℕ) ≤ atTop := Ultrafilter.of_le _
  obtain ⟨x0, hx0, hx0l⟩ := (isClosed_closure (s := half)).isCompact.ultrafilter_le_nhds (U.map x)
    (le_principal_iff.2 (mem_map.2 (Eventually.of_forall fun k => subset_closure (hx k))))
  have hxl : Tendsto x U (𝓝[closure half] x0) :=
    tendsto_nhdsWithin_iff.2 ⟨hx0l, Eventually.of_forall fun k => subset_closure (hx k)⟩
  have hPco : ContinuousOn P.core (closure half) := hP.2.2.2.2.1.1.1.2
  have hQco : ContinuousOn Q.core (closure half) := hQ.2.2.2.2.1.1.1.2
  have h1 : Tendsto (fun k => P.gate 0 (zk k)) U (𝓝 (P.core x0)) :=
    ((hPco x0 hx0).tendsto.comp hxl).congr hxe
  have h2 : P.core x0 = P.gate 0 z0 := tendsto_nhds_unique h1 ((hgl P hP).mono_left hUle)
  have h3 : x0 = z := hP.2.2.2.2.1.2 hx0 hz (h2.trans e0)
  have hQe : ∀ k, Q.core (x k) = Q.gate 0 (zk k) := by
    intro k
    have hinj : InjOn Q.d.f half := hQ.1.2.1.1.2.2.1.injOn
    have hQmem : Q.core (x k) ∈ half :=
      (common_sub Q hQ (show Q.core (x k) ∈ Q.common from ⟨x k, hx k, rfl⟩)).1
    have hQg : Q.gate 0 (zk k) ∈ half := (hQ.2.2.1 0).2.2.1 (hk k).1
    refine hinj hQmem hQg ?_
    have a1 := heq (subset_closure (hx k))
    have a2 := hpl (rect_sub (hk k).1)
    simp only [Function.comp_apply] at a1
    unfold Partition.place at a2
    rw [← a1, hxe k]
    exact a2
  have h4 : Tendsto (fun k => Q.gate 0 (zk k)) U (𝓝 (Q.core x0)) :=
    ((hQco x0 hx0).tendsto.comp hxl).congr hQe
  rw [← h3]
  exact tendsto_nhds_unique ((hgl Q hQ).mono_left hUle) h4

/-- A front curve of the chart of `alt` and a rear curve of the reversed chart
cannot share a point when the true stage keeps its end reading on one side. -/
theorem departure_void (F : BoxData) (A : Comparison 1) (r : Side → ℝ) (N : ℕ) (B δ H : ℝ)
    (hA : F.departure A r N B δ H) (hfix : F.fixed.w = Word.bare) (s : Side) (hs : r s ≠ 0)
    (hb : ∀ x, 0 ≤ x → A.before.d.w.cum s x = r s)
    (c e : Curve) (hc : c.Simple) (hc0 : c.start = pt 0) (hch : c.trace ⊆ closure half)
    (hcF : F.front (c.map A.alt.d.f))
    (he : e.Simple) (he0 : e.start = pt 0) (heh : e.trace ⊆ closure half)
    (heF : F.rear (e.map A.alt.d.reverse.f))
    (q : Sph) (hqc : q ∈ c.trace) (hqe : exchange q ∈ e.trace) : False := by
  obtain ⟨hAv, _, hAs, _, ⟨_, β, hβ, _⟩, _, E, hEv, _, hEd, hEalt, hEs⟩ := hA
  obtain ⟨_, _, hcore, hpart, hplace, hrd⟩ := hAv
  obtain ⟨_, _, hEcore, hEpart, _, hErd⟩ := hEv
  have halt : A.alt.d.w.atSide s = [(0, r s), (s.sign * β s, -r s)] := (hβ s).2
  have hsign : |s.sign| = 1 := by cases s <;> simp [Side.sign]
  have hcum : ∀ y, 0 ≤ y → A.alt.d.w.cum s y = r s → y < |β s| := by
    intro y hy h
    by_contra hn
    rw [cum_eq, halt] at h
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, abs_zero, if_pos hy,
      abs_mul, hsign, one_mul, if_pos (not_lt.1 hn), add_zero, add_neg_cancel] at h
    exact hs h.symm
  have hcs := hAs true c hc hc0 hch hcF
  have hrun : c.run 0 = pt 0 := hc0
  have hAlt : ∀ B0 : ℝ, 0 < B0 → (β s ≠ 0 → |β s| ≤ B0) →
      (∃ t ∈ unitInterval, c.run t = pole ∨ B0 ≤ ‖value (c.run t)‖) → False := by
    intro B0 hB0 hle hfar
    have hbd : ∀ y ∈ s.ray, A.alt.d.w.cum s |y| = r s → |y| ≤ B0 := by
      intro y _ h
      have h1 := hcum |y| (abs_nonneg _) h
      have h2 : β s ≠ 0 := fun e => by
        rw [e, abs_zero] at h1
        exact absurd h1 (not_lt.2 (abs_nonneg _))
      exact le_trans h1.le (hle h2)
    have hrail : ∀ z ∈ withRails \ rect, ∀ y ∈ s.ray,
        A.alt.gate 0 z = realPt y → |y| ≤ B0 := by
      intro z hz y hy h
      have h1 := hrd 0 z hz
      change A.before.d.sameReading A.alt.d (A.before.gate 0 z) (A.alt.gate 0 z) at h1
      rw [h] at h1
      obtain ⟨x, _, _, h2⟩ := read_right hy h1
      exact hbd y hy (h2.symm.trans (hb _ (abs_nonneg _)))
    refine gate_void (hpart true) s hB0 ?_ hrail c hc hc0 hch hcs.1 hcs.2 hfar
    intro y hy hcl
    obtain ⟨z, hz, ez⟩ := core_point (hpart true) hcl
    by_cases hw : A.alt.core z ∈ A.alt.wall
    · change A.alt.core z = realPt y at ez
      rw [ez] at hw
      obtain ⟨z', hz', e'⟩ := rail_of_wall (hpart true) hw
      exact hrail z' hz' y hy e'
    · have hwb : A.before.core z ∉ A.before.wall := fun h =>
        hw (wall_transfer (hpart false) (hpart true) hcore.1 (hplace 0) hz.1 h)
      have h1 := hcore.2.1 z hz hwb
      change A.alt.core z = realPt y at ez
      rw [ez] at h1
      obtain ⟨x, _, _, h2⟩ := read_right hy h1
      exact hbd y hy (h2.symm.trans (hb _ (abs_nonneg _)))
  by_cases hβ0 : β s = 0
  · have h1 : c.run 1 ≠ pt 0 := fun h => by
      have := hc (show (1 : ℝ) ∈ unitInterval by simp) (show (0 : ℝ) ∈ unitInterval by simp)
        (h.trans hrun.symm)
      exact one_ne_zero this
    by_cases h2 : c.run 1 = pole
    · exact hAlt 1 one_pos (fun h => absurd hβ0 h) ⟨1, by simp, Or.inl h2⟩
    · obtain ⟨x, hx⟩ := OnePoint.ne_infty_iff_exists.1 h2
      have hx0 : x ≠ 0 := fun h => h1 (by rw [← hx, h]; rfl)
      refine hAlt ‖x‖ (norm_pos_iff.2 hx0) (fun h => absurd hβ0 h) ⟨1, by simp, Or.inr ?_⟩
      rw [← hx]
      exact le_rfl
  have hβpos : 0 < |β s| := abs_pos.2 hβ0
  by_cases hq : q = pole ∨ |β s| ≤ ‖value q‖
  · obtain ⟨t, ht, et⟩ := hqc
    refine hAlt |β s| hβpos (fun _ => le_rfl) ⟨t, ht, ?_⟩
    rw [et]
    exact hq
  rw [not_or, not_le] at hq
  obtain ⟨x, hx⟩ := OnePoint.ne_infty_iff_exists.1 hq.1
  have hxn : ‖x‖ < |β s| := by
    have := hq.2
    rw [← hx] at this
    exact this
  have hefar : ∃ t ∈ unitInterval, e.run t = pole ∨ |β s|⁻¹ ≤ ‖value (e.run t)‖ := by
    obtain ⟨t, ht, et⟩ := hqe
    refine ⟨t, ht, ?_⟩
    rw [et, ← hx]
    by_cases h0 : x = 0
    · left
      simp [exchange, invert, dilation, atInfinity, h0, pt, pole]
    · right
      have ex : exchange (OnePoint.some x) = pt (-1 * x⁻¹) := by
        simp [exchange, invert, dilation, atInfinity, h0, pt]
      rw [ex]
      show |β s|⁻¹ ≤ ‖-1 * x⁻¹‖
      rw [neg_one_mul, norm_neg, norm_inv]
      exact inv_anti₀ (norm_pos_iff.2 h0) hxn.le
  have hes := hEs false e he he0 heh (show F.rear (e.map E.before.d.f) by rw [hEd]; exact heF)
  have hchk : E.before.d.w = A.alt.d.w.check := by rw [hEd]; rfl
  have hcheck : ∀ y, 0 ≤ y → E.before.d.w.cum s.opp y = 0 → y < |β s|⁻¹ := by
    intro y hy h
    by_contra hn
    have hat : E.before.d.w.atSide s.opp = A.alt.d.w.checkSide s := by
      rw [hchk]
      cases s <;> rfl
    have htot : A.alt.d.w.total s = 0 := by
      unfold Word.total
      simp only [List.get_eq_getElem]
      rw [halt]
      simp [Fin.sum_univ_two]
    have hne : s.sign * β s ≠ 0 :=
      mul_ne_zero (by cases s <;> norm_num [Side.sign]) hβ0
    have hlist : A.alt.d.w.checkSide s = [(0, 0), (-(s.sign * β s)⁻¹, - -r s)] := by
      unfold Word.checkSide
      rw [htot, halt]
      simp [hne]
    rw [cum_eq, hat, hlist] at h
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, abs_zero, if_pos hy,
      abs_neg, abs_inv, abs_mul, hsign, one_mul, if_pos (not_lt.1 hn), neg_neg, add_zero,
      zero_add] at h
    exact hs h
  have hbare : ∀ x : ℝ, E.alt.d.w.cum s.opp x = 0 := by
    intro x
    rw [hEalt, hfix, cum_bare]
  have hrailE : ∀ z ∈ withRails \ rect, ∀ y ∈ s.opp.ray,
      E.before.gate 0 z = realPt y → |y| ≤ |β s|⁻¹ := by
    intro z hz y hy h
    have h1 := hErd 0 z hz
    change E.before.d.sameReading E.alt.d (E.before.gate 0 z) (E.alt.gate 0 z) at h1
    rw [h] at h1
    obtain ⟨x, _, _, h2⟩ := read_left hy h1
    exact (hcheck |y| (abs_nonneg _) (h2.trans (hbare _))).le
  refine gate_void (hEpart false) s.opp (inv_pos.2 hβpos) ?_ hrailE e he he0 heh hes.1 hes.2 hefar
  intro y hy hcl
  obtain ⟨z, hz, ez⟩ := core_point (hEpart false) hcl
  change E.before.core z = realPt y at ez
  by_cases hw : E.before.core z ∈ E.before.wall
  · rw [ez] at hw
    obtain ⟨z', hz', e'⟩ := rail_of_wall (hEpart false) hw
    exact hrailE z' hz' y hy e'
  · have h1 := hEcore.2.1 z hz hw
    rw [ez] at h1
    obtain ⟨x, _, _, h2⟩ := read_left hy h1
    exact (hcheck |y| (abs_nonneg _) (h2.trans (hbare _))).le

end IGBlueprint.Lib.N11_3.Gate
