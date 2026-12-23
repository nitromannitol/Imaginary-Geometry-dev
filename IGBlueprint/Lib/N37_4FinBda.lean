import InteractingSLE.Spec.Analysis.SchwarzHarmonic
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.Harmonic.Analytic
import Mathlib.Analysis.Complex.OpenMapping
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Node 37.4: a map into the disc near a real point where its modulus tends to one

`exists_circle_ext`: the map extends holomorphically across the real points (odd reflection of the logarithm of the modulus).
`mob`, `bom`: the disc and the half plane. `edge`: near the real point the map is a homeomorphism up to the boundary, and the
boundary values turn in the positive direction.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric Complex InnerProductSpace
open QuantumZipper (H)
open scoped ComplexConjugate

namespace IGBlueprint.Lib.N37_4Fin.Bd

open InteractingSLE.Analysis.SchwarzHarmonic

variable {ψ : ℂ → ℂ} {x r : ℝ}

theorem exists_circle_ext (hr : 0 < r) (hd : DifferentiableOn ℂ ψ (H ∩ ball (x : ℂ) r)) (hlt : ∀ z ∈ H ∩ ball (x : ℂ) r, ‖ψ z‖ < 1)
    (hlim : ∀ t : ℝ, (t : ℂ) ∈ ball (x : ℂ) r → Tendsto (fun z => ‖ψ z‖) (𝓝[H] (t : ℂ)) (𝓝 1)) :
    ∃ ρ, 0 < ρ ∧ ρ ≤ r ∧ ∃ Ψ : ℂ → ℂ, DifferentiableOn ℂ Ψ (ball (x : ℂ) ρ) ∧ EqOn Ψ ψ (H ∩ ball (x : ℂ) ρ) ∧
      ∀ z ∈ ball (x : ℂ) ρ, (‖Ψ z‖ < 1 ↔ 0 < z.im) ∧ (‖Ψ z‖ = 1 ↔ z.im = 0) := by
  have h1 : ∀ᶠ z in 𝓝[H] (x : ℂ), 0 < ‖ψ z‖ := (hlim x (mem_ball_self hr)).eventually (lt_mem_nhds one_pos)
  obtain ⟨δ, hδ, h2⟩ := Metric.mem_nhdsWithin_iff.1 h1
  set ρ := min δ r with hρ
  have hρ0 : 0 < ρ := lt_min hδ hr
  have hρr : ball (x : ℂ) ρ ⊆ ball (x : ℂ) r := ball_subset_ball (min_le_right _ _)
  set V := H ∩ ball (x : ℂ) ρ with hV
  have hVr : V ⊆ H ∩ ball (x : ℂ) r := inter_subset_inter_right _ hρr
  have hVo : IsOpen V := QuantumZipper.isOpen_H.inter isOpen_ball
  have hne : ∀ z ∈ V, ψ z ≠ 0 := fun z hz => norm_pos_iff.1 (h2 ⟨ball_subset_ball (min_le_left _ _) hz.2, hz.1⟩)
  have hdV := hd.mono hVr
  set u : ℂ → ℝ := fun z => Real.log ‖ψ z‖ with hu
  have huh : HarmonicOnNhd u (ball (x : ℂ) ρ ∩ H) := fun z hz =>
    (hdV.analyticAt (hVo.mem_nhds hz.symm)).harmonicAt_log_norm (hne z hz.symm)
  have hul : ∀ t : ℝ, (t : ℂ) ∈ ball (x : ℂ) ρ → Tendsto u (𝓝[ball (x : ℂ) ρ ∩ H] (t : ℂ)) (𝓝 0) := by
    intro t ht
    have h3 := ((Real.continuousAt_log one_ne_zero).tendsto.comp (hlim t (hρr ht))).mono_left
      (nhdsWithin_mono (t : ℂ) (inter_subset_right (s := ball (x : ℂ) ρ)))
    rwa [Real.log_one] at h3
  have hE := harmonicOnNhd_oddExtension isOpen_ball (fun z hz => by
    rw [mem_ball, dist_eq_norm] at hz ⊢
    rw [← Complex.conj_ofReal x, ← map_sub, Complex.norm_conj]; exact hz) huh hul
  obtain ⟨F, hF, hFre⟩ := hE.exists_analyticOnNhd_ball_re_eq
  have hFre' : ∀ z ∈ ball (x : ℂ) ρ, (F z).re = oddExtension u z := fun z hz => hFre hz
  have hFd : DifferentiableOn ℂ (fun z => cexp (F z)) (ball (x : ℂ) ρ) := hF.differentiableOn.cexp
  have hnorm : ∀ z ∈ V, ‖cexp (F z)‖ = ‖ψ z‖ := fun z hz => by
    rw [Complex.norm_exp, hFre' z hz.2, oddExtension_of_pos hz.1, hu]
    exact Real.exp_log (norm_pos_iff.2 (hne z hz))
  -- the quotient has modulus one
  have hz₀ : (x : ℂ) + I * (ρ / 2 : ℝ) ∈ V := by
    refine ⟨?_, ?_⟩
    · show 0 < ((x : ℂ) + I * (ρ / 2 : ℝ)).im
      simp [hρ0]
    · rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (by linarith)]
      linarith
  set z₀ := (x : ℂ) + I * (ρ / 2 : ℝ)
  have hpc : IsPreconnected V := ((convex_halfSpace_im_gt 0).inter (convex_ball _ _)).isPreconnected
  have hq : ∀ z ∈ V, ‖ψ z / cexp (F z)‖ = 1 := fun z hz => by
    rw [norm_div, hnorm z hz, div_self (norm_pos_iff.2 (hne z hz)).ne']
  have hc := Complex.eqOn_of_isPreconnected_of_isMaxOn_norm hpc hVo
    (f := fun z => ψ z / cexp (F z)) (hdV.div (hFd.mono inter_subset_right) fun z _ => Complex.exp_ne_zero _) hz₀
    (fun z hz => ((hq z hz).trans (hq z₀ hz₀).symm).le)
  set c := ψ z₀ / cexp (F z₀)
  have hc1 : ‖c‖ = 1 := hq z₀ hz₀
  have hn : ∀ z, ‖c * cexp (F z)‖ = Real.exp (F z).re := fun z => by rw [norm_mul, hc1, one_mul, Complex.norm_exp]
  have hulo : ∀ z ∈ V, u z < 0 := fun z hz => Real.log_neg (norm_pos_iff.2 (hne z hz)) (hlt z (hVr hz))
  have key : ∀ z ∈ ball (x : ℂ) ρ, (0 < z.im → (F z).re < 0) ∧ (z.im = 0 → (F z).re = 0) ∧ (z.im < 0 → 0 < (F z).re) := by
    intro z hz
    rw [hFre' z hz]
    refine ⟨fun h => ?_, fun h => oddExtension_of_im_eq_zero h, fun h => ?_⟩
    · rw [oddExtension_of_pos h]; exact hulo z ⟨h, hz⟩
    · rw [oddExtension_of_neg h, neg_pos]
      refine hulo _ ⟨show 0 < (conj z).im by rw [conj_im]; linarith, ?_⟩
      rw [mem_ball, dist_eq_norm] at hz ⊢
      rw [← Complex.conj_ofReal x, ← map_sub, Complex.norm_conj]; exact hz
  refine ⟨ρ, hρ0, min_le_right _ _, fun z => c * cexp (F z), hFd.const_mul c, fun z hz => ?_, fun z hz => ?_⟩
  · have := hc hz
    simp only [Function.const_apply] at this
    show c * cexp (F z) = ψ z
    rw [← this, div_mul_cancel₀ _ (Complex.exp_ne_zero _)]
  · obtain ⟨k1, k2, k3⟩ := key z hz
    rw [hn, Real.exp_lt_one_iff, Real.exp_eq_one_iff]
    rcases lt_trichotomy z.im 0 with h | h | h
    · have := k3 h
      exact ⟨⟨fun h' => by linarith, fun h' => by linarith⟩, ⟨fun h' => by linarith, fun h' => by linarith⟩⟩
    · have := k2 h
      exact ⟨⟨fun h' => by linarith, fun h' => by linarith⟩, ⟨fun _ => h, fun _ => this⟩⟩
    · have := k1 h
      exact ⟨⟨fun _ => h, fun _ => this⟩, ⟨fun h' => by linarith, fun h' => by linarith⟩⟩

/-! ### The disc and the half plane -/

/-- The map of the disc onto the half plane with pole `q`. -/
def mob (q z : ℂ) : ℂ := I * (q + z) / (q - z)

/-- Its inverse. -/
def bom (q z : ℂ) : ℂ := q * (z - I) / (z + I)

variable {q z : ℂ}

theorem mob_im (hq : ‖q‖ = 1) (h : z ≠ q) : (mob q z).im = (1 - ‖z‖ ^ 2) / ‖q - z‖ ^ 2 := by
  have h0 : q - z ≠ 0 := sub_ne_zero.2 h.symm
  have h1 : normSq (q - z) ≠ 0 := normSq_eq_zero.not.2 h0
  have h2 : q.re * q.re + q.im * q.im = 1 := by rw [← normSq_apply, normSq_eq_norm_sq, hq]; norm_num
  rw [← normSq_eq_norm_sq, ← normSq_eq_norm_sq, mob, Complex.div_im, ← sub_div]
  congr 1
  simp only [normSq_apply, mul_im, mul_re, I_re, I_im, add_re, add_im, sub_re, sub_im]
  linarith

theorem bom_mob (hq : q ≠ 0) (h : z ≠ q) : bom q (mob q z) = z := by
  have h0 : q - z ≠ 0 := sub_ne_zero.2 h.symm
  have h1 : mob q z + I = 2 * I * q / (q - z) := by unfold mob; field_simp; ring
  have h2 : mob q z - I = 2 * I * z / (q - z) := by unfold mob; field_simp; ring
  unfold bom
  rw [h1, h2]
  field_simp

theorem im_ne (hz : 0 ≤ z.im) : z + I ≠ 0 := fun h => by
  have := congrArg Complex.im h; simp at this; linarith

theorem mob_bom (hq : q ≠ 0) (hz : z + I ≠ 0) : mob q (bom q z) = z := by
  have h1 : q - bom q z = 2 * I * q / (z + I) := by unfold bom; field_simp; ring
  have h2 : q + bom q z = 2 * z * q / (z + I) := by unfold bom; field_simp; ring
  unfold mob
  rw [h1, h2]
  field_simp

theorem bom_mem (hq : ‖q‖ = 1) (hz : 0 < z.im) : bom q z ∈ ball (0 : ℂ) 1 := by
  have h0 := im_ne hz.le
  rw [mem_ball_zero_iff, bom, norm_div, norm_mul, hq, one_mul, div_lt_one (norm_pos_iff.2 h0), ← sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _),
    ← normSq_eq_norm_sq, ← normSq_eq_norm_sq, normSq_apply, normSq_apply]
  simp only [add_re, add_im, sub_re, sub_im, I_re, I_im]
  nlinarith

theorem bom_diff (q : ℂ) : DifferentiableOn ℂ (bom q) {z | z + I ≠ 0} := by
  unfold bom
  exact ((differentiableOn_const q).mul (differentiableOn_id.sub_const I)).div (differentiableOn_id.add_const I) fun _ h => h

theorem mob_diff {z : ℂ} (h : z ≠ q) : DifferentiableAt ℂ (mob q) z := by
  unfold mob
  exact (((differentiableAt_const _).add differentiableAt_id).const_mul I).div ((differentiableAt_const _).sub differentiableAt_id)
    (sub_ne_zero.2 h.symm)

/-! ### The boundary behaviour near a real point -/

/-- **Boundary behaviour.** -/
theorem edge (hr : 0 < r) (hd : DifferentiableOn ℂ ψ (H ∩ ball (x : ℂ) r)) (hlt : ∀ z ∈ H ∩ ball (x : ℂ) r, ‖ψ z‖ < 1)
    (hlim : ∀ t : ℝ, (t : ℂ) ∈ ball (x : ℂ) r → Tendsto (fun z => ‖ψ z‖) (𝓝[H] (t : ℂ)) (𝓝 1)) :
    ∃ Ψ : ℝ → ℂ, ∃ ρ > 0, ρ ≤ r ∧ ContinuousOn Ψ (Ioo (x - ρ) (x + ρ)) ∧
      (∀ t ∈ Ioo (x - ρ) (x + ρ), ‖Ψ t‖ = 1 ∧ map ψ (𝓝[H] (t : ℂ)) = 𝓝[ball 0 1] (Ψ t) ∧ 𝓝[sphere 0 1] (Ψ t) ≤ map Ψ (𝓝 t)) ∧
      ∀ q : ℂ, ‖q‖ = 1 → (∀ t ∈ Ioo (x - ρ) (x + ρ), Ψ t ≠ q) → MonotoneOn (fun t => (mob q (Ψ t)).re) (Ioo (x - ρ) (x + ρ)) := by
  obtain ⟨ρ, hρ, hρr, Ψ, hΨd, hΨe, hΨn⟩ := exists_circle_ext hr hd hlt hlim
  have hb : ∀ t : ℝ, t ∈ Ioo (x - ρ) (x + ρ) ↔ (t : ℂ) ∈ ball (x : ℂ) ρ := fun t => by
    rw [mem_ball, dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_lt, mem_Ioo]
    constructor <;> intro h <;> constructor <;> linarith [h.1, h.2]
  have hre : ∀ t : ℝ, Tendsto (fun s : ℝ => (s : ℂ)) (𝓝 t) (𝓝 (t : ℂ)) := fun t => Complex.continuous_ofReal.tendsto t
  have hon : ∀ t ∈ Ioo (x - ρ) (x + ρ), ‖Ψ (t : ℂ)‖ = 1 := fun t ht => ((hΨn t ((hb t).1 ht)).2).2 (Complex.ofReal_im t)
  have hopen : ∀ t ∈ Ioo (x - ρ) (x + ρ), 𝓝 (Ψ (t : ℂ)) ≤ map Ψ (𝓝 (t : ℂ)) := by
    intro t ht
    have hB : ball (x : ℂ) ρ ∈ 𝓝 (t : ℂ) := isOpen_ball.mem_nhds ((hb t).1 ht)
    refine (hΨd.analyticAt hB).eventually_constant_or_nhds_le_map_nhds.resolve_left fun h => ?_
    have h1 : ∃ᶠ z in 𝓝 (t : ℂ), z ∈ H := by
      refine mem_closure_iff_frequently.1 ?_
      show (t : ℂ) ∈ closure {z : ℂ | 0 < z.im}
      rw [Complex.closure_setOfPred_lt_im]; simp
    obtain ⟨z, hz, h2, h3⟩ := (h1.and_eventually (h.and hB)).exists
    have h4 := (hΨn z h3).1.2 hz
    rw [h2, hon t ht] at h4
    exact lt_irrefl _ h4
  refine ⟨fun t => Ψ t, ρ, hρ, hρr, hΨd.continuousOn.comp Complex.continuous_ofReal.continuousOn fun t ht => (hb t).1 ht,
    fun t ht => ⟨hon t ht, ?_, ?_⟩, fun q hq hne => ?_⟩
  · have hB : ball (x : ℂ) ρ ∈ 𝓝 (t : ℂ) := isOpen_ball.mem_nhds ((hb t).1 ht)
    have he : ψ =ᶠ[𝓝[H] (t : ℂ)] Ψ := by
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds hB] with z h1 h2 using (hΨe ⟨h1, h2⟩).symm
    rw [Filter.map_congr he]
    refine le_antisymm ?_ fun S hS => ?_
    · refine tendsto_nhdsWithin_iff.2 ⟨((hΨd.differentiableAt hB).continuousAt.tendsto).mono_left nhdsWithin_le_nhds, ?_⟩
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds hB] with z h1 h2
      exact mem_ball_zero_iff.2 ((hΨn z h2).1.2 h1)
    · obtain ⟨O, hO, hOS⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.1 (mem_map.1 hS)
      have h1 : Ψ '' (O ∩ ball (x : ℂ) ρ) ∈ 𝓝 (Ψ (t : ℂ)) := hopen t ht (image_mem_map (inter_mem hO hB))
      refine mem_nhdsWithin_iff_exists_mem_nhds_inter.2 ⟨_, h1, ?_⟩
      rintro _ ⟨⟨z, hz, rfl⟩, hzD⟩
      exact hOS ⟨hz.1, (hΨn z hz.2).1.1 (mem_ball_zero_iff.1 hzD)⟩
  · intro S hS
    have hB : ball (x : ℂ) ρ ∈ 𝓝 (t : ℂ) := isOpen_ball.mem_nhds ((hb t).1 ht)
    obtain ⟨ε, hε, hεS⟩ := Metric.mem_nhds_iff.1 (mem_map.1 hS)
    have h1 : Ψ '' (ball (t : ℂ) ε ∩ ball (x : ℂ) ρ) ∈ 𝓝 (Ψ (t : ℂ)) := hopen t ht (image_mem_map (inter_mem (ball_mem_nhds _ hε) hB))
    refine mem_nhdsWithin_iff_exists_mem_nhds_inter.2 ⟨_, h1, ?_⟩
    rintro _ ⟨⟨z, hz, rfl⟩, hzD⟩
    have h2 : z.im = 0 := (hΨn z hz.2).2.1 (mem_sphere_zero_iff_norm.1 hzD)
    have h3 : z = ((z.re : ℝ) : ℂ) := Complex.ext (by simp) (by simpa using h2)
    rw [h3]
    refine hεS ?_
    have h4 := hz.1
    rw [h3, mem_ball, dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real] at h4
    exact h4
  · have hder : ∀ t ∈ Ioo (x - ρ) (x + ρ), ∃ d : ℂ, 0 ≤ d.re ∧ HasDerivAt (fun s : ℝ => (mob q (Ψ s)).re) d.re t := by
      intro t ht
      have hB : ball (x : ℂ) ρ ∈ 𝓝 (t : ℂ) := isOpen_ball.mem_nhds ((hb t).1 ht)
      have h1 : HasDerivAt (fun z => mob q (Ψ z)) (deriv (fun z => mob q (Ψ z)) (t : ℂ)) (t : ℂ) :=
        ((mob_diff (hne t ht)).comp (t : ℂ) (hΨd.differentiableAt hB)).hasDerivAt
      set d := deriv (fun z => mob q (Ψ z)) (t : ℂ)
      refine ⟨d, ?_, h1.real_of_complex⟩
      -- the vertical derivative of the imaginary part
      have h2 : HasDerivAt (fun y : ℝ => (t : ℂ) + (y : ℂ) * I) I 0 := by
        have h3 : HasDerivAt (fun y : ℝ => (y : ℂ)) 1 0 := Complex.ofRealCLM.hasDerivAt
        simpa using (h3.mul_const I).const_add (t : ℂ)
      have h4 : HasDerivAt (fun y : ℝ => mob q (Ψ ((t : ℂ) + (y : ℂ) * I))) (d * I) 0 := by
        have h5 : HasDerivAt (fun z => mob q (Ψ z)) d ((t : ℂ) + ((0 : ℝ) : ℂ) * I) := by simpa using h1
        exact h5.comp_of_eq (0 : ℝ) h2 rfl
      have h6 : HasDerivAt (fun y : ℝ => (mob q (Ψ ((t : ℂ) + (y : ℂ) * I))).im) (d * I).im 0 := by
        exact (Complex.imCLM.hasFDerivAt (x := mob q (Ψ ((t : ℂ) + ((0 : ℝ) : ℂ) * I)))).comp_hasDerivAt (0 : ℝ) h4
      have h7 : (d * I).im = d.re := by simp
      rw [h7] at h6
      have h8 : Tendsto (fun y : ℝ => (t : ℂ) + (y : ℂ) * I) (𝓝[>] 0) (𝓝 (t : ℂ)) := by
        have := (h2.continuousAt.tendsto).mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
        simpa using this
      have h11 : Ioi (0 : ℝ) ⊆ {0}ᶜ := fun y hy => ne_of_gt hy
      refine ge_of_tendsto ((hasDerivAt_iff_tendsto_slope.1 h6).mono_left (nhdsWithin_mono (0 : ℝ) h11)) ?_
      filter_upwards [self_mem_nhdsWithin, h8 hB] with y hy hyB
      have hy : 0 < y := hy
      have him : ((t : ℂ) + (y : ℂ) * I).im = y := by simp
      rw [slope_def_field]
      have e0 : (mob q (Ψ ((t : ℂ) + ((0 : ℝ) : ℂ) * I))).im = 0 := by
        have : (t : ℂ) + ((0 : ℝ) : ℂ) * I = t := by simp
        rw [this, mob_im hq (hne t ht), hon t ht]; simp
      rw [e0, sub_zero, sub_zero]
      refine div_nonneg ?_ hy.le
      have h9 : ‖Ψ ((t : ℂ) + (y : ℂ) * I)‖ < 1 := (hΨn _ hyB).1.2 (by rw [him]; exact hy)
      have h10 : Ψ ((t : ℂ) + (y : ℂ) * I) ≠ q := fun h => by rw [h, hq] at h9; exact lt_irrefl _ h9
      rw [mob_im hq h10]
      refine div_nonneg (sub_nonneg.2 ?_) (sq_nonneg _)
      exact pow_le_one₀ (norm_nonneg _) h9.le
    refine monotoneOn_of_deriv_nonneg (convex_Ioo _ _) (fun t ht => ?_) (fun t ht => ?_) fun t ht => ?_
    · obtain ⟨d, -, h⟩ := hder t ht; exact h.continuousAt.continuousWithinAt
    · rw [interior_Ioo] at ht; obtain ⟨d, -, h⟩ := hder t ht; exact h.differentiableAt.differentiableWithinAt
    · rw [interior_Ioo] at ht; obtain ⟨d, h0, h⟩ := hder t ht; rw [h.deriv]; exact h0

end IGBlueprint.Lib.N37_4Fin.Bd
