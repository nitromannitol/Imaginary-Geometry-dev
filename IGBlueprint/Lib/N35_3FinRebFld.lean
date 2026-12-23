import IGBlueprint.Lib.N35_3FinRebGeo
import IGBlueprint.Lib.N35_3TurnField

/-!
# Node 35.3: the field in the two moving charts

`field_rebase`: at a common cut the local field of the branch to `u` is the local field of the branch to `v`, moved by the
moving automorphism.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric MeasureTheory
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N35_3

open IGBlueprint.Lib IGBlueprint.Lib.N21_1Pair

namespace Reb

/-- The logarithm of the derivative of the inverse map at the second target. -/
theorem ld_pos {W : Angle} {a : ℂ} {p : ℝ≥0} (hW : Continuous W) (ha : a ∈ radialDomain W p) :
    logDeriv D (radialInv W p) (-(p:ℝ)) (pos W a p) = -ldr W a p := by
  have hw := wc hW p
  obtain ⟨hd, h0, he⟩ := radialInv_logDeriv_spec hw
  obtain ⟨hd', h0', he'⟩ := radialMap_logDeriv_spec hw
  have hF := RadGen.bijOn_radialInv hw
  have hc := (radialInv_differentiableOn hw).continuousOn
  have hpos : pos W a p = radialMap W p a := by unfold pos; rw [Real.toNNReal_coe]
  have h1 : EqOn (logDeriv D (radialInv W p) (-(p:ℝ)))
      (fun z => -logDeriv (radialDomain W p) (radialMap W p) p (radialInv W p z)) D := by
    refine eq_of_exp_eq_on_D hd.continuousOn (hd'.continuousOn.comp hc hF.mapsTo).neg (fun z hz => ?_) ?_
    · have h2 := hF.mapsTo hz
      show _ = Complex.exp (-logDeriv (radialDomain W p) (radialMap W p) p (radialInv W p z))
      rw [he z hz, Complex.exp_neg, he' _ h2, (radialMap_deriv_inverse hw h2).deriv, inv_inv,
        (RadGen.invOn_radial hw).1 hz]
    · show _ = -logDeriv (radialDomain W p) (radialMap W p) p (radialInv W p 0)
      rw [radialInv_zero hw, h0, h0', Complex.ofReal_neg]
  have h3 := h1 (pos_mem ha le_rfl)
  rw [h3]
  show -logDeriv (radialDomain W p) (radialMap W p) p (radialInv W p (pos W a p)) = _
  rw [hpos, (RadGen.invOn_radial hw).2 ha, radialMap_logDeriv_integral hw ha]
  rfl

theorem cis_exp (z : ℂ) : cis z.im = Complex.exp z/(‖Complex.exp z‖:ℂ) := by
  rw [Complex.norm_exp, eq_div_iff (Complex.ofReal_ne_zero.2 (Real.exp_pos _).ne')]
  unfold cis
  rw [Complex.ofReal_exp, ← Complex.exp_add, add_comm, Complex.re_add_im]

theorem cis_two_arg_sq {z : ℂ} (hz : z ≠ 0) : cis (2*z.arg) = z^2/((‖z‖^2 : ℝ) : ℂ) := by
  rw [show 2*z.arg = z.arg + z.arg by ring, cadd, cis_arg_eq hz, div_mul_div_comm]
  push_cast
  ring

variable {v u : ℂ}

/-- The argument term of the two charts. -/
theorem arg_rebase (hv : v ∈ H) (hu : u ∈ H) {W W' : Angle} (hW : Continuous W) (hW' : Continuous W')
    {p σ : ℝ≥0} (ha : tgt v u ∈ radialDomain W p)
    (hdom : mob35 (ang0 v u) (cen0 v u) '' radialDomain W' σ = radialDomain W p) :
    ∀ d ∈ D, -(2*(1 - radialInv W' σ d).arg) + (logDeriv D (radialInv W' σ) (-(σ:ℝ)) d).im =
      -(2*(1 - radialInv W p (mob35 (ang W (tgt v u) (ang0 v u) p) (cen W (tgt v u) (ang0 v u) p) d)).arg) +
        (logDeriv D (radialInv W p) (-(p:ℝ))
          (mob35 (ang W (tgt v u) (ang0 v u) p) (cen W (tgt v u) (ang0 v u) p) d)).im +
        marg35 (ang W (tgt v u) (ang0 v u) p) (cen W (tgt v u) (ang0 v u) p) d := by
  obtain ⟨-, hconj⟩ := conj_at hW hW' ha (ang0 v u) hdom
  set θ := ang W (tgt v u) (ang0 v u) p with hθ
  set c := cen W (tgt v u) (ang0 v u) p with hc
  have hcD : c ∈ D := cen_mem ha _ le_rfl
  have hw := wc hW p
  have hw' := wc hW' σ
  obtain ⟨hd, h0, he⟩ := radialInv_logDeriv_spec hw
  obtain ⟨hd', h0', he'⟩ := radialInv_logDeriv_spec hw'
  have h02 : (0:ℂ) ∈ D := mem_ball_self one_pos
  have hI : ∀ d ∈ D, radialInv W p d ∈ D := fun d hd => dom_D ((RadGen.bijOn_radialInv hw).mapsTo hd)
  have hI' : ∀ d ∈ D, radialInv W' σ d ∈ D := fun d hd => dom_D ((RadGen.bijOn_radialInv hw').mapsTo hd)
  have hT : ∀ d ∈ D, mob35 θ c d ∈ D := fun d hd => mob_lt hcD hd
  have hTc : ContinuousOn (mob35 θ c) D := fun d hd =>
    (hasDerivAt_mob hcD (mem_D.1 hd).le).continuousAt.continuousWithinAt
  have hcI := (radialInv_differentiableOn hw).continuousOn
  have hcI' := (radialInv_differentiableOn hw').continuousOn
  have harg : ∀ {f : ℂ → ℂ}, ContinuousOn f D → (∀ d ∈ D, f d ∈ D) → ContinuousOn (fun d => (1 - f d).arg) D := by
    intro f hf hm d hd
    have h1 := sub_slit (d := 1) (c := star (f d)) (by rw [mem_D, norm_star]; exact mem_D.1 (hm d hd)) norm_one.le
    rw [star_star, mul_one] at h1
    exact ContinuousAt.comp_continuousWithinAt (f := fun d => 1 - f d) (g := Complex.arg) (Complex.continuousAt_arg h1)
      (continuousWithinAt_const.sub (hf d hd))
  have hargc : ContinuousOn (fun d => (1 + star c * d).arg) D := by
    have h1 := harg (f := fun d => -(star c * d)) (continuousOn_const.mul continuousOn_id).neg fun d hd => by
      rw [mem_D, norm_neg, norm_mul, norm_star]
      have h2 := mem_D.1 hcD
      have h3 := mem_D.1 hd
      nlinarith [norm_nonneg c, norm_nonneg d]
    simpa only [sub_neg_eq_add] using h1
  -- the two sides
  set E : ℂ → ℝ := fun d => (-(2*(1 - radialInv W' σ d).arg) + (logDeriv D (radialInv W' σ) (-(σ:ℝ)) d).im) -
    (-(2*(1 - radialInv W p (mob35 θ c d)).arg) + (logDeriv D (radialInv W p) (-(p:ℝ)) (mob35 θ c d)).im +
      marg35 θ c d) with hE
  have hEc : ContinuousOn E D := by
    refine ((continuousOn_const.mul (harg hcI' hI')).neg.add
      (Complex.continuous_im.comp_continuousOn hd'.continuousOn)).sub
      (((continuousOn_const.mul (harg (hcI.comp hTc hT) fun d hd => hI _ (hT d hd))).neg.add
        (Complex.continuous_im.comp_continuousOn (hd.continuousOn.comp hTc hT))).add
        (continuousOn_const.sub (continuousOn_const.mul hargc)))
  have hcis : ∀ d ∈ D, cis (E d) = 1 := by
    intro d hdD
    -- the derivative of the common chart
    have h1 : (fun z => diskChart u (radialInv W' σ z)) =ᶠ[𝓝 d]
        fun z => diskChart v (radialInv W p (mob35 θ c z)) := by
      refine Filter.eventuallyEq_of_mem (N35_3.isOpen_D.mem_nhds hdD) fun z hz => ?_
      have h2 := base_map hv hu (mem_D.1 (hI' z hz)).le
      have h3 : mob35 (ang0 v u) (cen0 v u) (radialInv W' σ z) = radialInv W p (mob35 θ c z) := hconj z hz
      rw [h3] at h2
      have h4 := congrArg value h2
      have h5 := localCoord_disk (u := u) (hI' z hz)
      have h6 := localCoord_disk (u := v) (hI _ (hT z hz))
      show diskChart u (radialInv W' σ z) = diskChart v (radialInv W p (mob35 θ c z))
      rw [← h5, ← h6]
      exact h4
    have hinv : ∀ {W : Angle} {t : ℝ≥0}, ContinuousOn (fun r : ℝ => W r.toNNReal) (Icc 0 (t:ℝ)) → ∀ z ∈ D,
        HasDerivAt (radialInv W t) (deriv (radialInv W t) z) z := fun hw z hz =>
      ((radialInv_differentiableOn hw z hz).differentiableAt (N35_3.isOpen_D.mem_nhds hz)).hasDerivAt
    have g1 := (hasDerivAt_disk (u := u) (hI' d hdD)).comp d (hinv hw' d hdD)
    have g2 := (hasDerivAt_disk (u := v) (hI _ (hT d hdD))).comp d
      ((hinv hw _ (hT d hdD)).comp d (hasDerivAt_mob hcD (mem_D.1 hdD).le))
    have g3 := g1.unique (g2.congr_of_eventuallyEq h1)
    rw [← he' d hdD, ← he _ (hT d hdD)] at g3
    set A := 1 - radialInv W' σ d with hA
    set B := 1 - radialInv W p (mob35 θ c d) with hB
    set F := logDeriv D (radialInv W' σ) (-(σ:ℝ)) d with hF
    set G := logDeriv D (radialInv W p) (-(p:ℝ)) (mob35 θ c d) with hG
    set M := 1 + star c * d with hM
    have hA0 : A ≠ 0 := one_sub_ne (hI' d hdD)
    have hB0 : B ≠ 0 := one_sub_ne (hI _ (hT d hdD))
    have hM0 : M ≠ 0 := add_ne hcD (mem_D.1 hdD).le
    have hF0 := Complex.exp_ne_zero F
    have hG0 := Complex.exp_ne_zero G
    have hn : ∀ {z : ℂ}, z ≠ 0 → (‖z‖:ℂ) ≠ 0 := fun hz => Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 hz)
    have him : ∀ z : ℂ, z - star z = ((2*z.im : ℝ) : ℂ)*Complex.I := fun z => by
      rw [Complex.star_def, Complex.sub_conj]
    have hv0 : 0 < v.im := hv
    have hu0 : 0 < u.im := hu
    have hcn : 0 < 1 - ‖c‖^2 := by
      have := mem_D.1 hcD
      nlinarith [norm_nonneg c]
    have hcc : 1 - star c * c = ((1 - ‖c‖^2 : ℝ) : ℂ) := by rw [star_mul_self]; push_cast; ring
    rw [him, him, hcc] at g3
    -- the ratio is positive
    have hs : cis (E d) = (cis (2*A.arg))⁻¹ * cis F.im * (cis (2*B.arg) * (cis G.im)⁻¹ *
        ((cis θ)⁻¹ * cis (2*M.arg))) := by
      have : E d = -(2*A.arg) + F.im + (2*B.arg + -G.im + (-θ + 2*M.arg)) := by
        simp only [hE, marg35]
        ring
      rw [this, cadd, cadd, cadd, cadd, cadd, cneg, cneg, cneg]
    have key : cis (E d) = ((‖A‖^2*‖Complex.exp G‖*(2*v.im)*(1-‖c‖^2)/
        (‖Complex.exp F‖*‖B‖^2*‖M‖^2*(2*u.im)) : ℝ) : ℂ) := by
      rw [hs, cis_two_arg_sq hA0, cis_two_arg_sq hB0, cis_two_arg_sq hM0, cis_exp, cis_exp]
      have hθ0 := cne θ
      have hnA := hn hA0
      have hnB := hn hB0
      have hnM := hn hM0
      have hnF := hn hF0
      have hnG := hn hG0
      have hu1 : (u.im:ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hu0.ne'
      have hv1 : (v.im:ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hv0.ne'
      have hI0 := Complex.I_ne_zero
      push_cast at g3 ⊢
      have g4 : (u.im:ℂ)*Complex.exp F*(B^2*M^2) = v.im*Complex.exp G*cis θ*(1-(‖c‖:ℂ)^2)*A^2 := by
        field_simp at g3
        linear_combination g3
      field_simp
      linear_combination g4
    have hpos : 0 < ‖A‖^2*‖Complex.exp G‖*(2*v.im)*(1-‖c‖^2)/(‖Complex.exp F‖*‖B‖^2*‖M‖^2*(2*u.im)) := by
      have := norm_pos_iff.2 hA0
      have := norm_pos_iff.2 hB0
      have := norm_pos_iff.2 hM0
      have := norm_pos_iff.2 hF0
      have := norm_pos_iff.2 hG0
      positivity
    have h1 := congrArg norm key
    rw [IGBlueprint.Lib.norm_cis, Complex.norm_real, Real.norm_of_nonneg hpos.le] at h1
    rw [key, ← h1, Complex.ofReal_one]
  have hE0 : E 0 = 0 := by
    have hT0 : mob35 θ c 0 = pos W (tgt v u) p := by
      rw [mob_zero]
      exact mob_cen _ _
    simp only [hE, marg35]
    rw [hT0, radialInv_zero hw', h0', ld_pos hW ha, inv_pos_eq ha, mul_zero, add_zero, Complex.arg_one,
      sub_zero, Complex.arg_one, hθ, ang, Complex.ofReal_im, Complex.neg_im, ang0]
    ring
  intro d hdD
  have hseg : ∀ t ∈ Icc (0:ℝ) 1, (t:ℂ)*d ∈ D := fun t ht => by
    rw [mem_D, norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.1]
    have := mem_D.1 hdD
    nlinarith [ht.2, norm_nonneg d, ht.1]
  have h1 := const_of_cis (S := Icc (0:ℝ) 1) isPreconnected_Icc (d := fun t => E ((t:ℂ)*d))
    (hEc.comp (Complex.continuous_ofReal.mul continuous_const).continuousOn hseg) (fun t ht => hcis _ (hseg t ht))
    (right_mem_Icc.2 zero_le_one) (left_mem_Icc.2 zero_le_one)
  have h2 : E d = 0 := by
    simp only [Complex.ofReal_one, one_mul, Complex.ofReal_zero, zero_mul] at h1
    exact h1.trans hE0
  exact sub_eq_zero.1 h2

end Reb

end IGBlueprint.Lib.N35_3
