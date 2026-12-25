import MoT.S03F1B

/-!
# F1, part F: pinning in `L²`, for an abstract kernel

`exists_mean`: if `∬ ρ_n K ρ_m` converges, then `(h, ρ_n)` converges in `L²` modulo one variable.
`pin_char`: the characters of `h - X`. `pair_pin`: the algebra of `K_σ`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S03F1

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {U : Window} {K : ℂ → ℂ → ℝ}

theorem eLpNorm_two {f : Ω → ℝ} (hf : MemLp f 2 P) :
    eLpNorm f 2 P = ENNReal.ofReal (√(∫ ω, f ω ^ 2 ∂P)) := by
  rw [hf.eLpNorm_eq_integral_rpow_norm two_ne_zero ENNReal.ofNat_ne_top]
  congr 1
  simp only [ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs, sq_abs]
  rw [Real.sqrt_eq_rpow]; norm_num

theorem sub_neutral {ρ ρ' : Test U} (h : ∫ z, ρ z = 1) (h' : ∫ z, ρ' z = 1) : ρ - ρ' ∈ neutral U := by
  rw [mem_neutral]
  show ∫ z, (ρ z - ρ' z) = 0
  rw [integral_sub (integrable_test _) (integrable_test _), h, h', sub_self]

/-- Distance of two averages. -/
theorem eLpNorm_avg (hK : Ker U K) {h : Ω → Fld U} (hh : IsFree U K P h) {ρ ρ' : Test U}
    (h1 : ∫ z, ρ z = 1) (h1' : ∫ z, ρ' z = 1) :
    eLpNorm (fun ω => h ω ρ - h ω ρ') 2 P =
      ENNReal.ofReal (√(pair K ρ ρ - 2 * pair K ρ ρ' + pair K ρ' ρ')) := by
  have H := isFree_iff_gau.1 hh
  have hn := sub_neutral h1 h1'
  have e : (fun ω => h ω ρ - h ω ρ') = fun ω => h ω (ρ - ρ') := by funext ω; rw [map_sub]
  rw [e, eLpNorm_two (H.memLp hK hn), H.sq hK hn, pair_sub_sub hK]

theorem exists_mean (hK : Ker U K) {h : Ω → Fld U} (hh : IsFree U K P h) {ρ : ℕ → Test U}
    (h1 : ∀ n, ∫ z, ρ n z = 1) {E : ℝ}
    (hE : Tendsto (fun p : ℕ × ℕ => pair K (ρ p.1) (ρ p.2)) atTop (𝓝 E)) :
    ∃ X : Ω → ℝ, AEMeasurable X P ∧
      Tendsto (fun n => eLpNorm (fun ω => h ω (ρ n) - X ω) 2 P) atTop (𝓝 0) := by
  have H := isFree_iff_gau.1 hh
  have hm : ∀ n, MemLp (fun ω => h ω (ρ n) - h ω (ρ 0)) 2 P := fun n => by
    have := H.memLp hK (sub_neutral (h1 n) (h1 0))
    simpa only [map_sub] using this
  have hE1 : Tendsto (fun p : ℕ × ℕ => pair K (ρ p.1) (ρ p.1)) atTop (𝓝 E) := by
    have h2 : Tendsto (fun p : ℕ × ℕ => (p.1, p.1)) atTop atTop := by
      rw [← prod_atTop_atTop_eq]
      exact tendsto_fst.prodMk tendsto_fst
    exact hE.comp h2
  have hE2 : Tendsto (fun p : ℕ × ℕ => pair K (ρ p.2) (ρ p.2)) atTop (𝓝 E) := by
    have h2 : Tendsto (fun p : ℕ × ℕ => (p.2, p.2)) atTop atTop := by
      rw [← prod_atTop_atTop_eq]
      exact tendsto_snd.prodMk tendsto_snd
    exact hE.comp h2
  have hC : CauchySeq fun n => (hm n).toLp _ := by
    rw [Lp.cauchySeq_Lp_iff_cauchySeq_eLpNorm]
    have e : ∀ p : ℕ × ℕ, eLpNorm (⇑((hm p.1).toLp _) - ⇑((hm p.2).toLp _)) 2 P =
        ENNReal.ofReal (√(pair K (ρ p.1) (ρ p.1) - 2 * pair K (ρ p.1) (ρ p.2) +
          pair K (ρ p.2) (ρ p.2))) := by
      intro p
      rw [← eLpNorm_avg hK hh (h1 _) (h1 _)]
      refine eLpNorm_congr_ae ?_
      filter_upwards [(hm p.1).coeFn_toLp, (hm p.2).coeFn_toLp] with ω a b
      rw [Pi.sub_apply, a, b]; ring
    simp only [e]
    have h3 := ((hE1.sub (hE.const_mul 2)).add hE2).sqrt
    rw [show E - 2 * E + E = 0 by ring, Real.sqrt_zero] at h3
    simpa using ENNReal.tendsto_ofReal h3
  obtain ⟨Y, hY⟩ := cauchySeq_tendsto_of_complete hC
  rw [Lp.tendsto_Lp_iff_tendsto_eLpNorm'] at hY
  refine ⟨fun ω => Y ω + h ω (ρ 0), (Lp.aestronglyMeasurable Y).aemeasurable.add (H.aem _), ?_⟩
  refine hY.congr fun n => eLpNorm_congr_ae ?_
  filter_upwards [(hm n).coeFn_toLp] with ω a
  rw [Pi.sub_apply, a]; ring

theorem norm_cis_sub_le (a b : ℝ) : ‖cis a - cis b‖ ≤ |a - b| := by
  have e : cis a - cis b = cis b * (Complex.exp (Complex.I * ((a - b : ℝ) : ℂ)) - 1) := by
    rw [cis_eq, cis_eq, mul_sub, ← Complex.exp_add, mul_one]
    congr 2; push_cast; ring
  rw [e, norm_mul, norm_cis, one_mul]
  simpa using Real.norm_exp_I_mul_ofReal_sub_one_le (x := a - b)

/-- **The characters of the pinned field.** -/
theorem pin_char (hK : Ker U K) {h : Ω → Fld U} (hh : IsFree U K P h) {ρ : ℕ → Test U}
    (h1 : ∀ n, ∫ z, ρ n z = 1) {E A : ℝ} {X : Ω → ℝ} (hX : AEMeasurable X P)
    (hlim : Tendsto (fun n => eLpNorm (fun ω => h ω (ρ n) - X ω) 2 P) atTop (𝓝 0))
    (hE : Tendsto (fun n => pair K (ρ n) (ρ n)) atTop (𝓝 E)) (φ : Test U)
    (hA : Tendsto (fun n => pair K φ (ρ n)) atTop (𝓝 A)) :
    ∫ ω, cis (h ω φ - (∫ z, φ z) * X ω) ∂P =
      charGaussian 0 (pair K φ φ - 2 * (∫ z, φ z) * A + (∫ z, φ z) ^ 2 * E) := by
  have := hh.prob
  have H := isFree_iff_gau.1 hh
  set m := ∫ z, φ z with hm
  have hn : ∀ n, φ - m • ρ n ∈ neutral U := fun n => by
    rw [mem_neutral]
    show ∫ z, (φ z - m * ρ n z) = 0
    rw [integral_sub (integrable_test _) ((integrable_test _).const_mul _), integral_const_mul, h1,
      ← hm, mul_one, sub_self]
  have hchar : ∀ n, ∫ ω, cis (h ω φ - m * h ω (ρ n)) ∂P =
      charGaussian 0 (pair K φ φ - 2 * m * pair K φ (ρ n) + m ^ 2 * pair K (ρ n) (ρ n)) := by
    intro n
    have h2 := H.char _ (hn n)
    rw [pair_sub_sub hK, pair_smul_smul hK, pair_symm hK φ (m • ρ n), pair_smul_left hK,
      pair_symm hK (ρ n) φ]
      at h2
    simp only [map_sub, map_smul, smul_eq_mul] at h2
    rw [h2]; congr 1; ring
  have hc : Continuous (charGaussian 0) := by unfold charGaussian; fun_prop
  have hR := (hc.tendsto _).comp ((tendsto_const_nhds (x := pair K φ φ)).sub (hA.const_mul (2 * m))
    |>.add (hE.const_mul (m ^ 2)))
  refine tendsto_nhds_unique ?_ hR
  have hae : ∀ n, AEMeasurable (fun ω => h ω φ - m * h ω (ρ n)) P := fun n =>
    (H.aem φ).sub ((H.aem _).const_mul m)
  have hae' : AEMeasurable (fun ω => h ω φ - m * X ω) P := (H.aem φ).sub (hX.const_mul m)
  have hi : ∀ {f : Ω → ℝ}, AEMeasurable f P → Integrable (fun ω => cis (f ω)) P := fun hf =>
    Integrable.of_bound (continuous_cis.measurable.comp_aemeasurable hf).aestronglyMeasurable 1
      (Eventually.of_forall fun ω => (norm_cis _).le)
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hb : Tendsto (fun n => |m| * (eLpNorm (fun ω => h ω (ρ n) - X ω) 2 P).toReal) atTop (𝓝 0) := by
    simpa using ((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hlim).const_mul |m|
  refine squeeze_zero' (Eventually.of_forall fun n => norm_nonneg _) ?_ hb
  filter_upwards [hlim.eventually (gt_mem_nhds ENNReal.zero_lt_top)] with n hfin
  have hmn : MemLp (fun ω => h ω (ρ n) - X ω) 2 P :=
    ⟨((H.aem _).sub hX).aestronglyMeasurable, hfin⟩
  have hi1 : Integrable (fun ω => h ω (ρ n) - X ω) P := hmn.integrable one_le_two
  simp only [Function.comp_apply]
  rw [← hchar n, ← integral_sub (hi (hae n)) (hi hae')]
  calc ‖∫ ω, (cis (h ω φ - m * h ω (ρ n)) - cis (h ω φ - m * X ω)) ∂P‖
      ≤ ∫ ω, |m| * ‖h ω (ρ n) - X ω‖ ∂P := by
        refine norm_integral_le_of_norm_le (hi1.norm.const_mul _) (Eventually.of_forall fun ω => ?_)
        refine (norm_cis_sub_le _ _).trans (le_of_eq ?_)
        rw [Real.norm_eq_abs, ← abs_mul, ← abs_neg]; congr 1; ring
    _ = |m| * (eLpNorm (fun ω => h ω (ρ n) - X ω) 1 P).toReal := by
        rw [integral_const_mul, integral_norm_eq_lintegral_enorm hi1.1, eLpNorm_one_eq_lintegral_enorm]
    _ ≤ _ := by
        refine mul_le_mul_of_nonneg_left (ENNReal.toReal_mono hfin.ne ?_) (abs_nonneg _)
        exact eLpNorm_le_eLpNorm_of_exponent_le one_le_two hi1.1

/-- `∬ φ (K - p(z) - p(w) + c) φ`. -/
theorem pair_pin (hK : Ker U K) (φ : Test U) {p : ℂ → ℝ} (c : ℝ)
    (hp : Integrable fun z => φ z * p z) :
    pair (fun z w => K z w - p z - p w + c) φ φ =
      pair K φ φ - 2 * (∫ z, φ z) * (∫ z, φ z * p z) + (∫ z, φ z) ^ 2 * c := by
  have hφ := integrable_test φ
  set m := ∫ z, φ z with hm
  set A := ∫ z, φ z * p z with hA
  have hI := hK.int φ φ
  have h2 : ∀ᵐ z ∂(volume : Measure ℂ), ∫ w, (K z w - p z - p w + c) * φ z * φ w =
      (∫ w, K z w * φ z * φ w) + ((c * m - A) * φ z - m * (φ z * p z)) := by
    filter_upwards [hI.prod_right_ae] with z hz
    have e : (fun w => (K z w - p z - p w + c) * φ z * φ w) = fun w =>
        K z w * φ z * φ w + ((c * φ z - φ z * p z) * φ w - φ z * (φ w * p w)) := by
      funext w; ring
    have hg : Integrable fun w => (c * φ z - φ z * p z) * φ w - φ z * (φ w * p w) :=
      (hφ.const_mul _).sub (hp.const_mul _)
    rw [e, integral_add hz hg,
      integral_sub (hφ.const_mul _) (hp.const_mul _), integral_const_mul, integral_const_mul]
    ring
  show ∫ z, ∫ w, (K z w - p z - p w + c) * φ z * φ w = _
  have hg : Integrable fun z => (c * m - A) * φ z - m * (φ z * p z) :=
    (hφ.const_mul _).sub (hp.const_mul _)
  rw [integral_congr_ae h2, integral_add hI.integral_prod_left hg,
    integral_sub (hφ.const_mul _) (hp.const_mul _), integral_const_mul, integral_const_mul]
  show pair K φ φ + ((c * m - A) * m - m * A) = _
  ring

/-- `(φ, potential of ρ) = ∬ φ K ρ`. -/
theorem integral_potT (φ ρ : Test U) : ∫ z, φ z * potT K ρ z = pair K φ ρ := by
  unfold potT pair
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  simp only
  rw [← integral_const_mul]
  exact integral_congr_ae (Eventually.of_forall fun w => by simp only; ring)

theorem integrable_potT (hK : Ker U K) (φ ρ : Test U) : Integrable fun z => φ z * potT K ρ z := by
  refine (hK.int φ ρ).integral_prod_left.congr (Eventually.of_forall fun z => ?_)
  simp only [potT]
  rw [← integral_const_mul]
  exact integral_congr_ae (Eventually.of_forall fun w => by simp only; ring)

/-- F1 (c) for smooth pins. -/
theorem free_pin_smooth_aux (hK : Ker U K) (ρ : Test U) (hρ : ∫ z, ρ z = 1) {h : Ω → Fld U}
    (hh : IsFree U K P h) : IsGauss U (pinT K ρ) P fun ω => shift (h ω) (-(h ω ρ)) := by
  have H := isFree_iff_gau.1 hh
  refine ⟨hh.prob, aemeasurable_shift hh.meas (H.aem ρ).neg, fun φ => ?_⟩
  have h1 := pin_char hK hh (ρ := fun _ => ρ) (fun _ => hρ) (X := fun ω => h ω ρ) (H.aem ρ)
    (by simp) (tendsto_const_nhds (x := pair K ρ ρ)) φ (tendsto_const_nhds (x := pair K φ ρ))
  have e : pair (pinT K ρ) φ φ =
      pair K φ φ - 2 * (∫ z, φ z) * pair K φ ρ + (∫ z, φ z) ^ 2 * pair K ρ ρ := by
    rw [← integral_potT φ ρ]
    exact pair_pin hK φ (pair K ρ ρ) (integrable_potT hK φ ρ)
  rw [e, ← h1]
  refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
  simp only [shift_eval]
  congr 1; ring

end MoT.S03F1
