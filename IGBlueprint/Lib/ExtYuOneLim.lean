import IGBlueprint.Lib.ExtYuOneBase
import IGBlueprint.Lib.ExtYuOneBack
import IGBlueprint.Lib.ExtYuFlowClose
import IGBlueprint.Lib.ExtYuFlowEarly

/-!
# The limit identity

`moment`: for `0 ≤ a ≤ b` the weighted means of the side ratios under the word `(a, b)`, seen from the other end,
are the means of the side ratios under the word `(b, a)`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open QuantumZipper.RS (CPath canonBM)
open IGBlueprint.Lib.N3_2 (starPath measurable_starPath Free)
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.ExtYuOne

open IGBlueprint IGBlueprint.Lib

variable {c : Curve} {k a b x : ℝ}

/-- The exponent. -/
def ex (k a b : ℝ) : ℝ := (4 - k) / (2 * k) * (b - a)

theorem ex_nn (hk : flowing k) (hab : a ≤ b) : 0 ≤ ex k a b := by
  have h1 := hk.1
  have h2 := hk.2
  unfold ex
  exact mul_nonneg (div_nonneg (by linarith) (by linarith)) (by linarith)

theorem sideD_free (hc : Free c) (hx : 0 < x) : 0 < sideD c x :=
  N6_5Fin.sideD_pos (good_of_free hc) (star_free_miss hc hx)

theorem wr_nil (x θ : ℝ) (c : Curve) : wr x θ [] c = (sideD c x)⁻¹ ^ θ := by simp [wr, rat]

theorem wr_star (hc : Free c) {l : List (ℝ × ℝ)} (hl : Prs l) (θ : ℝ) :
    wr 1 θ l (starPath c) = wr 1 θ (fl l) c := by
  unfold wr
  rw [sideD_star hc one_pos, rat_star hc hl, inv_one]

theorem prob_r (hk : flowing k) {n : ℕ} {p : Fin n → ℝ} (hp : Pos p) {σ : Fin (n + 1) → ℝ}
    (hσ : ∀ j, 0 ≤ σ j) : IsProbabilityMeasure (chordal k (rW p σ)) :=
  StageLaw.isProbabilityMeasure_chordal hk.1 (legal_nn hp hσ).1

/-- The bump, read on the weighted products. -/
theorem bump_mean (hk : flowing k) (ha : 0 ≤ a) (hb : 0 ≤ b) (m : ℕ) : ∃ C : ℝ,
    ∀ l : List (ℝ × ℝ), Prs l → ∫ c, wr 1 (ex k a b) (fl l) c ∂chordal k (rW (farP m) ![a, b, a]) =
      C * ∫ c, wr ((m : ℝ) + 2)⁻¹ (ex k a b) l c ∂chordal k (rW (nearP m) ![a, b, a]) := by
  obtain ⟨C, -, -, h⟩ := bump hk ha hb m
  refine ⟨C.toReal, fun l hl => ?_⟩
  have h3 := three_nn ha hb
  have ff := ae_free_r hk (farP_pos m) h3
  have fn := ae_free_r hk (nearP_pos m) h3
  have d0 := aem_der hk (nearP_pos m) h3 (0 : Fin 2)
  have d1 := aem_der hk (nearP_pos m) h3 (1 : Fin 2)
  change AEMeasurable (fun c => sideD c ((m : ℝ) + 2)⁻¹) _ at d0
  change AEMeasurable (fun c => sideD c 1) _ at d1
  set θ := ex k a b with hθ
  set f : Curve → ℝ := fun c => sideD c 1 ^ θ * sideD c ((m : ℝ) + 2)⁻¹ ^ (-θ) with hf
  have mf : AEMeasurable f (chordal k (rW (nearP m) ![a, b, a])) :=
    (d1.pow_const θ).mul (d0.pow_const (-θ))
  have mw : AEMeasurable (wr 1 θ l) (chordal k (rW (nearP m) ![a, b, a])) := aem_wr fn hl d1 θ
  change _ = C • (chordal k (rW (nearP m) ![a, b, a])).withDensity (fun c => ENNReal.ofReal (f c)) at h
  have e1 : ∫ c, wr 1 θ (fl l) c ∂chordal k (rW (farP m) ![a, b, a]) =
      ∫ c, wr 1 θ l c ∂(chordal k (rW (farP m) ![a, b, a])).map starPath := by
    rw [integral_map measurable_starPath.aemeasurable]
    · refine integral_congr_ae ?_
      filter_upwards [ff] with c hc using (wr_star hc hl θ).symm
    · rw [h]
      exact ((mw.mono_ac (withDensity_absolutelyContinuous _ _)).smul_measure C).aestronglyMeasurable
  rw [e1, h, integral_smul_measure, smul_eq_mul]
  congr 1
  rw [integral_withDensity_eq_integral_toReal_smul₀ mf.ennreal_ofReal
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  refine integral_congr_ae ?_
  filter_upwards [fn] with c hc
  have p1 := sideD_free hc one_pos
  have p2 := sideD_free hc (show 0 < ((m : ℝ) + 2)⁻¹ by positivity)
  have hfp : 0 ≤ f c := (mul_pos (Real.rpow_pos_of_pos p1 _) (Real.rpow_pos_of_pos p2 _)).le
  show (ENNReal.ofReal (f c)).toReal • wr 1 θ l c = _
  rw [ENNReal.toReal_ofReal hfp, smul_eq_mul]
  unfold wr
  rw [Real.inv_rpow p1.le, Real.inv_rpow p2.le, hf]
  simp only
  rw [Real.rpow_neg p2.le]
  have := (Real.rpow_pos_of_pos p1 θ).ne'
  field_simp

theorem mass_scale (hk : flowing k) (ha : 0 ≤ a) (hb : 0 ≤ b) (m : ℕ) (θ : ℝ) :
    ∫ c, wr 1 θ [] c ∂chordal k (rW (farP m) ![a, b, a]) =
      ∫ c, wr ((m : ℝ) + 2)⁻¹ θ [] c ∂chordal k (rW (nearP m) ![a, b, a]) := by
  have h3 := three_nn ha hb
  have hm : (0 : ℝ) < (m : ℝ) + 2 := by positivity
  have hn : Prs [] := fun q hq => absurd hq List.not_mem_nil
  have d1 : AEMeasurable (wr 1 θ []) (chordal k (rW (farP m) ![a, b, a])) :=
    aem_wr (ae_free_r hk (farP_pos m) h3) hn (aem_der hk (farP_pos m) h3 (0 : Fin 2)) θ
  rw [far_scale hk ha hb m] at d1 ⊢
  have md : Measurable fun c : Curve => c.map (dilation ((m : ℝ) + 2)) := 
    N61_1.measurable_cmap (N17_2Rev.continuous_dilation hm)
  rw [integral_map md.aemeasurable d1.aestronglyMeasurable]
  refine integral_congr_ae ?_
  filter_upwards [ae_free_r hk (nearP_pos m) h3] with c hc
  have := sideD_dil hc (inv_pos.2 hm)
  rw [inv_inv] at this
  rw [wr_nil, wr_nil, this]

/-- The mass is positive. -/
theorem mass_pos {ν : Measure Curve} [IsProbabilityMeasure ν] (hf : ∀ᵐ c ∂ν, Free c) (hx : 0 < x)
    (hm : AEMeasurable (fun c => sideD c x) ν) {θ : ℝ} (hθ : 0 ≤ θ) :
    Integrable (wr x θ []) ν ∧ 0 < ∫ c, wr x θ [] c ∂ν := by
  have hn : Prs [] := fun q hq => absurd hq List.not_mem_nil
  have hp : ∀ᵐ c ∂ν, 0 < wr x θ [] c := by
    filter_upwards [hf] with c hc
    rw [wr_nil]; exact Real.rpow_pos_of_pos (inv_pos.2 (sideD_free hc hx)) _
  have hi : Integrable (wr x θ []) ν := by
    refine Integrable.of_bound (aem_wr hf hn hm θ).aestronglyMeasurable (48 ^ θ) ?_
    filter_upwards [hp, hf] with c h2 h3
    have h4 : 1 / 48 ≤ sideD c x := N10_6Fin.sideD_ge h3.1 h3.2.1 (star_free_miss h3 hx)
    rw [Real.norm_eq_abs, abs_of_pos h2, wr_nil]
    refine Real.rpow_le_rpow (inv_nonneg.2 (le_trans (by norm_num) h4)) ?_ hθ
    have := inv_anti₀ (by norm_num) h4
    simpa using this
  refine ⟨hi, ?_⟩
  rw [integral_pos_iff_support_of_nonneg_ae (hp.mono fun _ h => h.le) hi]
  have : ν (Function.support (wr x θ [])) = 1 := by
    rw [← measure_univ (μ := ν)]
    refine measure_congr (Filter.eventuallyEqSet_univ.2 ?_)
    filter_upwards [hp] with c hc using hc.ne'
  rw [this]; exact one_pos

open QuantumZipper QuantumZipper.RS InteractingSLE in
/-- The Wiener measure on the path space. -/
theorem exists_bm : ∃ μ : Measure CPath, IsBrownianReal canonBM μ := by
  have hw : (rW (n := 0) Fin.elim0 fun _ => (0 : ℝ)).ordered :=
    (legal_nn ⟨fun i => i.elim0, fun i => i.elim0⟩ fun _ => le_rfl).1
  obtain ⟨Ω, mΩ, P, hP, 𝓕, W, VL, VR, B, ζ, hE⟩ :=
    exists_isIntegratedSLEEvolution (a := 1) one_pos _ _ (rW (n := 0) Fin.elim0 fun _ => (0 : ℝ)).ρL
      (rW (n := 0) Fin.elim0 fun _ => (0 : ℝ)).ρR hw
  obtain ⟨B', hm, hc, -, hB', -⟩ := exists_good_version0 hE.1.1
  exact ⟨_, isBrownianReal_canonBM hB'.toIsPreBrownianReal hm hc⟩

/-- **The limit identity.** -/
theorem moment (hk : flowing k) (ha : 0 ≤ a) (hab : a ≤ b) {l : List (ℝ × ℝ)} (hl : Prs l) :
    ∫ c, wr 1 (ex k a b) (fl l) c ∂chordal k (rW ![1] ![a, b]) =
      (∫ c, wr 1 (ex k a b) [] c ∂chordal k (rW ![1] ![a, b])) *
        ∫ c, rat l c ∂chordal k (rW ![1] ![b, a]) := by
  obtain ⟨μ, hμ⟩ := exists_bm
  have hb := ha.trans hab
  have hθ := ex_nn hk hab
  have hn : Prs [] := fun q hq => absurd hq List.not_mem_nil
  have hcl : CloseS k μ := fun r₀ r₁ h0 u v hu huv η hη => ExtYuFlow.close hk.1 hk.2 hμ h0 hu huv hη
  have hea : EarlyS k μ := fun C hC η hη => ExtYuFlow.early hk.1 hk.2 hμ C hC hη
  have hla : LateS k μ := fun t ht η hη => ExtYuFlow.late hk.1 hk.2 hμ ht hη
  have h3 := three_nn ha hb
  have key : ∀ m : ℕ, ∀ l : List (ℝ × ℝ), Prs l →
      ∫ c, wr 1 (ex k a b) (fl l) c ∂chordal k (rW (farP m) ![a, b, a]) =
        ∫ c, wr ((m : ℝ) + 2)⁻¹ (ex k a b) l c ∂chordal k (rW (nearP m) ![a, b, a]) := by
    intro m
    obtain ⟨C, hC⟩ := bump_mean hk ha hb m
    have h4 := hC [] hn
    change ∫ c, wr 1 (ex k a b) [] c ∂_ = _ at h4
    have := prob_r hk (nearP_pos m) h3
    have h5 := (mass_pos (ae_free_r hk (nearP_pos m) h3) (show 0 < ((m : ℝ) + 2)⁻¹ by positivity)
      (aem_der hk (nearP_pos m) h3 (0 : Fin 2)) hθ).2
    rw [mass_scale hk ha hb m] at h4
    have h6 : C = 1 := by
      have := mul_right_cancel₀ h5.ne' ((one_mul _).trans h4)
      exact this.symm
    intro l hl
    rw [hC l hl, h6, one_mul]
  have t1 := near_mean hk hcl hea hla hμ ha hab hθ hl
  have t2 := far_mean hk hcl hμ ha hb hθ hl.fl
  have t3 := far_mean hk hcl hμ ha hb hθ hn
  have t4 := t2.sub (t3.mul_const (∫ c, rat l c ∂chordal k (rW ![1] ![b, a])))
  have t5 := tendsto_nhds_unique t4 (t1.congr fun m => ?_)
  · linarith
  · rw [← key m l hl, ← key m [] hn]; rfl

end IGBlueprint.Lib.ExtYuOne
