import IGBlueprint.Lib.N6_4LensMap
import IGBlueprint.Lib.N14_1LiftAgreement

/-! Node 6.4, the argument lift of the auxiliary chart. The lift
`2·arg(1 - ρ·conj(G^γ)) + (γ-1)·arg G - 2·arg(t+1)` is continuous on the
half-plane, bounded by `5π`, and tends to `0` at every point of the matched real
set: on the far part the jumps of `2π` of the outer Möbius factor and of the
normalizing factor cancel. The chart is continuous at matched real points and
escapes compact sets at infinity. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Complex QuantumZipper.CA
open scoped Real ComplexConjugate

namespace IGBlueprint.Lib.N6_4

open IGBlueprint IGBlueprint.Lib

variable {ρ γ : ℝ}

theorem add_one_mem_H {t : ℂ} (ht : t ∈ QuantumZipper.H) : t + 1 ∈ QuantumZipper.H := by
  show 0 < (t + 1).im
  simpa using (show (0 : ℝ) < t.im from ht)

theorem arg_ne_pi_of_mem_H {w : ℂ} (hw : w ∈ QuantumZipper.H) : arg w ≠ π := by
  intro he
  have := (Complex.arg_eq_pi_iff.1 he).2
  have h : (0 : ℝ) < w.im := hw
  linarith

theorem argOf_inv_of_mem_H {w : ℂ} (hw : w ∈ QuantumZipper.H) : ArgOf (-arg w) w⁻¹ := by
  have h := argOf_arg (inv_ne_zero (ne_zero_of_mem_H hw))
  rwa [Complex.arg_inv, if_neg (arg_ne_pi_of_mem_H hw)] at h

theorem slit_of_mem_H {w : ℂ} (hw : w ∈ QuantumZipper.H) : w ∈ slitPlane :=
  Or.inr (ne_of_gt (show (0 : ℝ) < w.im from hw))

/-- The lift of the normalizing map. -/
theorem lift_Gm (hL : LensOK ρ γ) :
    Lift QuantumZipper.H (Gm ρ γ) (fun t => -2 * arg (t + 1)) := by
  refine ⟨continuousOn_const.mul fun t ht => ?_, fun t ht => ?_⟩
  · have h1 : ContinuousAt (fun t : ℂ => t + 1) t :=
      (continuous_id.add continuous_const : Continuous fun t : ℂ => t + 1).continuousAt
    exact (ContinuousAt.comp (f := fun t : ℂ => t + 1)
      (Complex.continuousAt_arg (slit_of_mem_H (add_one_mem_H ht))) h1).continuousWithinAt
  have hden := realMobius_denom_ne_zero (detG hL) ht
  change ArgOf (-2 * arg (t + 1)) (deriv (realMobius (lB ρ γ) (lA ρ γ) 1 1) t)
  rw [(N28_3.hasDerivAt_realMobius hden).deriv]
  have h1 := add_one_mem_H ht
  have hinv := argOf_inv_of_mem_H h1
  have hc : ArgOf 0 (((lB ρ γ - lA ρ γ : ℝ)) : ℂ) := N4_5X.argOf_pos (by linarith [lA_lt_lB hL])
  have hprod := N4_5X.argOf_mul hc (N4_5X.argOf_mul hinv hinv)
  have e : ((lB ρ γ : ℂ) * ((1 : ℝ) : ℂ) - (lA ρ γ : ℂ) * ((1 : ℝ) : ℂ)) /
      (((1 : ℝ) : ℂ) * t + ((1 : ℝ) : ℂ)) ^ 2 =
      (((lB ρ γ - lA ρ γ : ℝ)) : ℂ) * ((t + 1)⁻¹ * (t + 1)⁻¹) := by
    have h0 : t + 1 ≠ 0 := ne_zero_of_mem_H h1
    push_cast
    field_simp
  rw [e]
  have e2 : 0 + (-arg (t + 1) + -arg (t + 1)) = -2 * arg (t + 1) := by ring
  rwa [e2] at hprod

/-- The lift of the outer Möbius map. -/
theorem lift_M2 (hL : LensOK ρ γ) :
    Lift QuantumZipper.H (M2 ρ) (fun u => 2 * arg (1 - ρ * conj u)) := by
  have hmem : ∀ u ∈ QuantumZipper.H, (1 : ℂ) - ρ * conj u ∈ QuantumZipper.H := fun u hu => by
    show 0 < ((1 : ℂ) - ρ * conj u).im
    have : (0 : ℝ) < u.im := hu
    simp
    nlinarith [hL.ρpos]
  refine ⟨continuousOn_const.mul fun u hu => ?_, fun u hu => ?_⟩
  · have h1 : ContinuousAt (fun u : ℂ => (1 : ℂ) - (ρ : ℂ) * conj u) u :=
      (continuous_const.sub (continuous_const.mul Complex.continuous_conj)).continuousAt
    exact (ContinuousAt.comp (f := fun u : ℂ => (1 : ℂ) - (ρ : ℂ) * conj u)
      (Complex.continuousAt_arg (slit_of_mem_H (hmem u hu))) h1).continuousWithinAt
  have hden := realMobius_denom_ne_zero (detM hL) hu
  change ArgOf (2 * arg (1 - ρ * conj u)) (deriv (realMobius 1 (-ρ) (-ρ) 1) u)
  rw [(N28_3.hasDerivAt_realMobius hden).deriv]
  set w : ℂ := (1 : ℂ) - ρ * conj u with hw
  have hwH := hmem u hu
  have hinv := argOf_inv_of_mem_H hwH
  -- the derivative is a positive multiple of the inverse square of `conj w`
  have hc : ArgOf 0 (((1 - ρ ^ 2 : ℝ)) : ℂ) := N4_5X.argOf_pos (by nlinarith [hL.ρpos, hL.ρlt])
  have hcw : conj w = ((-ρ : ℝ) : ℂ) * u + ((1 : ℝ) : ℂ) := by
    rw [hw]
    simp
    ring
  have hcw0 : conj w ≠ 0 := by rw [hcw]; exact hden
  have hargc : arg (conj w) = -arg w := by
    rw [Complex.arg_conj, if_neg (arg_ne_pi_of_mem_H hwH)]
  have hinvc : ArgOf (arg w) (conj w)⁻¹ := by
    have h := argOf_arg (inv_ne_zero hcw0)
    rw [Complex.arg_inv] at h
    have hne : arg (conj w) ≠ π := by
      rw [hargc]
      intro h'
      have := Complex.neg_pi_lt_arg w
      linarith [Complex.arg_le_pi w, Real.pi_pos]
    rwa [if_neg hne, hargc, neg_neg] at h
  have hprod := N4_5X.argOf_mul hc (N4_5X.argOf_mul hinvc hinvc)
  have e : (((1 : ℝ) : ℂ) * ((1 : ℝ) : ℂ) - ((-ρ : ℝ) : ℂ) * ((-ρ : ℝ) : ℂ)) /
      (((-ρ : ℝ) : ℂ) * u + ((1 : ℝ) : ℂ)) ^ 2 =
      (((1 - ρ ^ 2 : ℝ)) : ℂ) * ((conj w)⁻¹ * (conj w)⁻¹) := by
    rw [hcw]
    push_cast
    field_simp
  rw [e]
  have e2 : 0 + (arg w + arg w) = 2 * arg (1 - ρ * conj u) := by rw [hw]; ring
  rwa [e2] at hprod

/-- **The lift of the auxiliary chart.** -/
def lensA (ρ γ : ℝ) (t : ℂ) : ℝ :=
  2 * arg (1 - ρ * conj (pw γ (Gm ρ γ t))) + ((γ - 1) * arg (Gm ρ γ t) + -2 * arg (t + 1))

theorem lift_lensF (hL : LensOK ρ γ) : Lift QuantumZipper.H (lensF ρ γ) (lensA ρ γ) := by
  have hH : IsOpen QuantumZipper.H := N4_5.isOpen_QH
  have hGd : DifferentiableOn ℂ (Gm ρ γ) QuantumZipper.H := fun t ht =>
    (N28_3.hasDerivAt_realMobius (realMobius_denom_ne_zero (detG hL) ht)).differentiableAt.differentiableWithinAt
  have hMd : DifferentiableOn ℂ (M2 ρ) QuantumZipper.H := fun u hu =>
    (N28_3.hasDerivAt_realMobius (realMobius_denom_ne_zero (detM hL) hu)).differentiableAt.differentiableWithinAt
  have h1 := N14_1.lift_comp_on hH hH differentiableOn_pw hGd (fun t ht => Gm_mem_H hL ht)
    (lift_pw hL.γpos) (lift_Gm hL)
  have h2 := N14_1.lift_comp_on hH hH hMd (differentiableOn_pw.comp hGd fun t ht => Gm_mem_H hL ht)
    (fun t ht => pwG_mem_H hL ht) (lift_M2 hL) h1
  exact h2

theorem abs_lensA_le (t : ℂ) (hγ0 : 0 < γ) (hγ1 : γ < 1) : |lensA ρ γ t| ≤ 5 * π := by
  unfold lensA
  have a1 := Complex.abs_arg_le_pi (1 - ρ * conj (pw γ (Gm ρ γ t)))
  have a2 := Complex.abs_arg_le_pi (Gm ρ γ t)
  have a3 := Complex.abs_arg_le_pi (t + 1)
  have hg : |γ - 1| ≤ 1 := abs_le.2 ⟨by linarith, by linarith⟩
  have b1 : |2 * arg (1 - ρ * conj (pw γ (Gm ρ γ t)))| ≤ 2 * π := by
    rw [abs_mul, abs_two]
    linarith
  have b2 : |(γ - 1) * arg (Gm ρ γ t)| ≤ π := by
    rw [abs_mul]
    have := mul_le_mul hg a2 (abs_nonneg _) zero_le_one
    linarith
  have b3 : |-2 * arg (t + 1)| ≤ 2 * π := by
    rw [abs_mul, show |(-2 : ℝ)| = 2 by norm_num]
    linarith
  have c1 := abs_add_le (2 * arg (1 - ρ * conj (pw γ (Gm ρ γ t))))
    ((γ - 1) * arg (Gm ρ γ t) + -2 * arg (t + 1))
  have c2 := abs_add_le ((γ - 1) * arg (Gm ρ γ t)) (-2 * arg (t + 1))
  linarith

/-! ### Limits on the matched real set -/

theorem continuousAt_Gm_real {t : ℝ} (ht : t + 1 ≠ 0) : ContinuousAt (Gm ρ γ) (t : ℂ) := by
  have hden : ((1 : ℝ) : ℂ) * (t : ℂ) + ((1 : ℝ) : ℂ) ≠ 0 := by
    rw [show ((1 : ℝ) : ℂ) * (t : ℂ) + ((1 : ℝ) : ℂ) = ((t + 1 : ℝ) : ℂ) by push_cast; ring]
    exact_mod_cast ht
  exact (N28_3.hasDerivAt_realMobius hden).continuousAt

theorem continuousAt_pw_pos {x : ℝ} (hx : 0 < x) : ContinuousAt (pw γ) (x : ℂ) :=
  continuousAt_cpow_const (Or.inl (by simpa using hx))

theorem add_one_ne_zero_of_lensI (hL : LensOK ρ γ) {t : ℝ} (ht : t ∈ lensI ρ γ) : t + 1 ≠ 0 := by
  rcases mem_lensI_iff.1 ht with h | h
  · linarith
  · linarith [lA_sq_lt_one hL]

theorem M2_den_ne_zero (hL : LensOK ρ γ) {t : ℝ} (ht : t ∈ lensI ρ γ) :
    ((-ρ : ℝ) : ℂ) * pw γ (Gm ρ γ t) + ((1 : ℝ) : ℂ) ≠ 0 := by
  rw [Gm_ofReal, pw_ofReal (Gr_pos hL ht).le]
  rw [show ((-ρ : ℝ) : ℂ) * ((Gr ρ γ t ^ γ : ℝ) : ℂ) + ((1 : ℝ) : ℂ) =
    ((1 - ρ * Gr ρ γ t ^ γ : ℝ) : ℂ) by push_cast; ring]
  rcases mem_lensI_iff.1 ht with h | h
  · exact_mod_cast (rpow_Gr_gt hL h).ne
  · exact_mod_cast (rpow_Gr_lt hL ht (by linarith [lA_sq_lt_one hL])).ne'

theorem lensSph_pt_real (hL : LensOK ρ γ) {t : ℝ} (ht : t ∈ lensI ρ γ) :
    lensSph ρ γ (pt t) = pt (lensF ρ γ t) := by
  refine lensSph_pt hL ?_ (M2_den_ne_zero hL ht)
  rw [show ((1 : ℝ) : ℂ) * (t : ℂ) + ((1 : ℝ) : ℂ) = ((t + 1 : ℝ) : ℂ) by push_cast; ring]
  exact_mod_cast add_one_ne_zero_of_lensI hL ht

theorem continuousAt_lensF_real (hL : LensOK ρ γ) {t : ℝ} (ht : t ∈ lensI ρ γ) :
    ContinuousAt (lensF ρ γ) (t : ℂ) := by
  have hG := continuousAt_Gm_real (ρ := ρ) (γ := γ) (add_one_ne_zero_of_lensI hL ht)
  have hP : ContinuousAt (pw γ) (Gm ρ γ t) := by
    rw [Gm_ofReal]
    exact continuousAt_pw_pos (Gr_pos hL ht)
  have hM : ContinuousAt (M2 ρ) (pw γ (Gm ρ γ t)) :=
    (N28_3.hasDerivAt_realMobius (M2_den_ne_zero hL ht)).continuousAt
  exact ContinuousAt.comp (x := (t : ℂ)) hM (hP.comp hG)

theorem continuousOn_lensF (hL : LensOK ρ γ) :
    ContinuousOn (lensF ρ γ) (QuantumZipper.H ∪ Complex.ofReal '' lensI ρ γ) := by
  rintro z (hz | ⟨t, ht, rfl⟩)
  · exact ((differentiableOn_lensF hL).differentiableAt (N4_5.isOpen_QH.mem_nhds hz)).continuousAt.continuousWithinAt
  · exact (continuousAt_lensF_real hL ht).continuousWithinAt

/-- **The lift tends to zero on the matched real set.** -/
theorem tendsto_lensA (hL : LensOK ρ γ) {t : ℝ} (ht : t ∈ lensI ρ γ) :
    Tendsto (lensA ρ γ) (𝓝[QuantumZipper.H] (t : ℂ)) (𝓝 0) := by
  have hGt : Tendsto (Gm ρ γ) (𝓝[QuantumZipper.H] (t : ℂ)) (𝓝 ((Gr ρ γ t : ℝ) : ℂ)) := by
    rw [← Gm_ofReal]
    exact (continuousAt_Gm_real (add_one_ne_zero_of_lensI hL ht)).tendsto.mono_left nhdsWithin_le_nhds
  have hGpos := Gr_pos hL ht
  have hargG : Tendsto (fun z => arg (Gm ρ γ z)) (𝓝[QuantumZipper.H] (t : ℂ)) (𝓝 0) := by
    have h := (Complex.continuousAt_arg (x := ((Gr ρ γ t : ℝ) : ℂ))
      (Or.inl (by simpa using hGpos))).tendsto.comp hGt
    rwa [Complex.arg_ofReal_of_nonneg hGpos.le] at h
  have hPw : Tendsto (fun z => pw γ (Gm ρ γ z)) (𝓝[QuantumZipper.H] (t : ℂ))
      (𝓝 ((Gr ρ γ t ^ γ : ℝ) : ℂ)) := by
    rw [← pw_ofReal hGpos.le]
    exact (continuousAt_pw_pos hGpos).tendsto.comp hGt
  have hW : Tendsto (fun z => (1 : ℂ) - ρ * conj (pw γ (Gm ρ γ z))) (𝓝[QuantumZipper.H] (t : ℂ))
      (𝓝 ((1 - ρ * Gr ρ γ t ^ γ : ℝ) : ℂ)) := by
    have h := (tendsto_const_nhds (x := (1 : ℂ))).sub
      ((tendsto_const_nhds (x := (ρ : ℂ))).mul (Complex.continuous_conj.continuousAt.tendsto.comp hPw))
    have hlim : (1 : ℂ) - ρ * conj ((Gr ρ γ t ^ γ : ℝ) : ℂ) = ((1 - ρ * Gr ρ γ t ^ γ : ℝ) : ℂ) := by
      rw [Complex.conj_ofReal]
      push_cast
      ring
    rw [← hlim]
    exact h
  have hWmem : ∀ᶠ z in 𝓝[QuantumZipper.H] (t : ℂ), (1 : ℂ) - ρ * conj (pw γ (Gm ρ γ z)) ∈
      {w : ℂ | 0 ≤ w.im} := by
    filter_upwards [self_mem_nhdsWithin] with z hz
    show 0 ≤ ((1 : ℂ) - ρ * conj (pw γ (Gm ρ γ z))).im
    have : (0 : ℝ) < (pw γ (Gm ρ γ z)).im := pwG_mem_H hL hz
    simp
    nlinarith [hL.ρpos]
  have hT : Tendsto (fun z : ℂ => z + 1) (𝓝[QuantumZipper.H] (t : ℂ)) (𝓝 ((t + 1 : ℝ) : ℂ)) := by
    have h := ((continuous_id.add continuous_const : Continuous fun z : ℂ => z + 1).tendsto
      (t : ℂ)).mono_left (nhdsWithin_le_nhds (s := QuantumZipper.H) (a := (t : ℂ)))
    have e : (t : ℂ) + 1 = ((t + 1 : ℝ) : ℂ) := by push_cast; ring
    rw [← e]
    exact h
  have hTmem : ∀ᶠ z in 𝓝[QuantumZipper.H] (t : ℂ), z + 1 ∈ {w : ℂ | 0 ≤ w.im} := by
    filter_upwards [self_mem_nhdsWithin] with z hz
    exact (add_one_mem_H hz).le
  rcases mem_lensI_iff.1 ht with h | h
  · -- the far part: both jumps of `2π` occur and cancel
    have hneg := rpow_Gr_gt hL h
    have hA : Tendsto (fun z => arg ((1 : ℂ) - ρ * conj (pw γ (Gm ρ γ z)))) (𝓝[QuantumZipper.H] (t : ℂ))
        (𝓝 π) :=
      (Complex.tendsto_arg_nhdsWithin_im_nonneg_of_re_neg_of_im_zero (by simpa using hneg)
        (by simp)).comp (tendsto_nhdsWithin_iff.2 ⟨hW, hWmem⟩)
    have hB : Tendsto (fun z : ℂ => arg (z + 1)) (𝓝[QuantumZipper.H] (t : ℂ)) (𝓝 π) :=
      (Complex.tendsto_arg_nhdsWithin_im_nonneg_of_re_neg_of_im_zero
        (by simp; linarith) (by simp)).comp (tendsto_nhdsWithin_iff.2 ⟨hT, hTmem⟩)
    have hsum := ((hA.const_mul 2).add ((hargG.const_mul (γ - 1)).add (hB.const_mul (-2))))
    have e : 2 * π + ((γ - 1) * 0 + -2 * π) = 0 := by ring
    rw [e] at hsum
    exact hsum
  · -- the near part: all arguments tend to zero
    have b : -1 < t := by linarith [lA_sq_lt_one hL]
    have hpos := rpow_Gr_lt hL ht b
    have hA : Tendsto (fun z => arg ((1 : ℂ) - ρ * conj (pw γ (Gm ρ γ z)))) (𝓝[QuantumZipper.H] (t : ℂ))
        (𝓝 0) := by
      have h' := (Complex.continuousAt_arg (x := ((1 - ρ * Gr ρ γ t ^ γ : ℝ) : ℂ))
        (Or.inl (by simpa using hpos))).tendsto.comp hW
      rwa [Complex.arg_ofReal_of_nonneg hpos.le] at h'
    have hB : Tendsto (fun z : ℂ => arg (z + 1)) (𝓝[QuantumZipper.H] (t : ℂ)) (𝓝 0) := by
      have h' := (Complex.continuousAt_arg (x := ((t + 1 : ℝ) : ℂ))
        (Or.inl (by simp; linarith))).tendsto.comp hT
      rwa [Complex.arg_ofReal_of_nonneg (by linarith)] at h'
    have hsum := ((hA.const_mul 2).add ((hargG.const_mul (γ - 1)).add (hB.const_mul (-2))))
    have e : 2 * (0 : ℝ) + ((γ - 1) * 0 + -2 * 0) = 0 := by ring
    rw [e] at hsum
    exact hsum

/-! ### Escape at infinity -/

/-- A sphere map continuous at the pole within the closed half-plane and fixing it
carries far points of the half-plane off any compact set. -/
theorem far_escape {F : SphereMap} {f : ℂ → ℂ} (hF : ContinuousWithinAt F (closure half) pole)
    (hp : F pole = pole) (hf : ∀ ζ ∈ QuantumZipper.H, F (pt ζ) = pt (f ζ)) {K : Set ℂ}
    (hK : IsCompact K) : ∃ R1, ∀ ζ ∈ QuantumZipper.H, R1 < ‖ζ‖ → f ζ ∉ K := by
  have hO : IsOpen ((fun z : ℂ => pt z) '' K)ᶜ :=
    (hK.image OnePoint.continuous_coe).isClosed.isOpen_compl
  have hpo : pole ∉ (fun z : ℂ => pt z) '' K := fun ⟨z, _, h⟩ => OnePoint.coe_ne_infty z h
  have h1 : F ⁻¹' ((fun z : ℂ => pt z) '' K)ᶜ ∈ 𝓝[closure half] pole :=
    hF (hO.mem_nhds (by rw [hp]; exact hpo))
  obtain ⟨U, hUo, hpU, hUs⟩ := mem_nhdsWithin.1 h1
  have hU' : U ∈ 𝓝 (OnePoint.infty : Sph) := hUo.mem_nhds hpU
  rw [OnePoint.nhds_infty_eq] at hU'
  have hc : ((↑) : ℂ → Sph) ⁻¹' U ∈ cocompact ℂ := by
    rw [← coclosedCompact_eq_cocompact]
    exact (Filter.mem_sup.1 hU').1
  obtain ⟨C, hC, hCU⟩ := mem_cocompact.1 hc
  obtain ⟨R1, hR1⟩ := hC.isBounded.subset_closedBall 0
  refine ⟨R1, fun ζ hζ hn => ?_⟩
  have hζC : ζ ∉ C := fun h => by
    have := hR1 h
    rw [Metric.mem_closedBall, dist_zero_right] at this
    linarith
  have hpU' : pt ζ ∈ U := hCU hζC
  have hcl : pt ζ ∈ closure half := subset_closure ⟨ζ, hζ, rfl⟩
  have h2 := hUs ⟨hpU', hcl⟩
  have h3 : F (pt ζ) ∉ (fun z : ℂ => pt z) '' K := h2
  rw [hf ζ hζ] at h3
  exact fun hk => h3 ⟨f ζ, hk, rfl⟩

theorem lensF_far (hL : LensOK ρ γ) {K : Set ℂ} (hK : IsCompact K) :
    ∃ R1, ∀ ζ ∈ QuantumZipper.H, R1 < ‖ζ‖ → lensF ρ γ ζ ∉ K :=
  far_escape ((continuousOn_lensSph hL) pole N17_2Chart.pole_mem) (lensSph_pole hL)
    (fun ζ hζ => lensSph_pt_H hL hζ) hK

end IGBlueprint.Lib.N6_4
