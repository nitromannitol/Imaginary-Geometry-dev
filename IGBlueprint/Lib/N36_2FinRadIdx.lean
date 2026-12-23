import IGBlueprint.Lib.N36_2FinRadRd
import IGBlueprint.Lib.N40_2RepTurnB
import IGBlueprint.Lib.N8_1FinGiv
import IGBlueprint.Lib.N8_1FinMart
import IGBlueprint.Lib.N21_2FinWP
import IGBlueprint.Lib.N25_2Pin

/-!
# Node 36.2, `RadStep`: the turn of the word is determined

`turn_zero`: if the field `D` of a disk has the law of the word `rcw θ α K` given one observation, and the law of the word
`rcw (θ + 2πn) α K` given another one, and both observations determine `θ` and `α`, then `n = 0` almost surely. The mean of the second
word differs from the mean of the first one by a multiple of `n`, so the characteristic functions give `cos (x n) = 1` for each `x`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N36_2Fin.Rad

open IGBlueprint IGBlueprint.Lib

variable {α K θ : ℝ}

/-- The mean of the word tested against `φ`. -/
def mw (K : ℝ) (φ : DiskTest) (p : ℝ × ℝ) : ℝ := against ((rcw p.1 p.2 K).harmonic K (cc K)) φ

theorem meas_mw (K : ℝ) (φ : DiskTest) : Measurable (mw K φ) := by
  have h1 : Measurable fun p : ℝ × ℝ => rcw p.1 p.2 K :=
    (N20_0.measurable_reciprocalWord (K - 6)).comp ((by fun_prop : Measurable fun p : ℝ × ℝ => p.1 + 2 * p.2).prodMk measurable_fst)
  exact (RepDisk.measurable_againstPar φ).comp (h1.prodMk (measurable_const (a := (K, (0 : ℝ), cc K))))

theorem mw_turn (hK : 0 < K) (n : ℤ) (φ : DiskTest) : mw K φ (θ + 2 * π * n, α) = mw K φ (θ, α) - n * ((K - 4) * π / Real.sqrt K) * mass φ := by
  have h1 := N40_2Rep.against_tw (a := rcw θ α K) (C := cc K) hK n φ
  have h2 : N40_2Rep.tw (2 * π * n) (rcw θ α K) = rcw (θ + 2 * π * n) α K := by
    show (⟨θ + 2 * α + 2 * π * n, [(θ + 2 * π * n, K - 6, 1)]⟩ : CircleWord) = ⟨θ + 2 * π * n + 2 * α, [(θ + 2 * π * n, K - 6, 1)]⟩
    congr 1; ring
  have h3 : N40_2Rep.per K (rcw θ α K) = (K - 4) * π / Real.sqrt K := by
    unfold N40_2Rep.per CircleWord.total
    rw [sum_rcw]
    show (K - 6 + 2) * π / _ = _
    congr 2; ring
  rw [h2, h3] at h1
  exact h1

theorem loc_harm (a : CircleWord) (C : ℝ) : LocallyIntegrableOn (a.harmonic K C) (points dWin) :=
  (N40_2Rep.contOn_harmonic a K C).locallyIntegrableOn dWin.isOpen.measurableSet

/-- The cosine of a value of the field. -/
theorem cos_law (a : CircleWord) (C s : ℝ) (φ : DiskTest) : ∫⁻ y, ENNReal.ofReal (1 + Real.cos (y φ - s)) ∂gffLaw dWin (a.harmonic K C) =
    ENNReal.ofReal (1 + Real.exp (-(greenCov D φ φ) / 2) * Real.cos (against (a.harmonic K C) φ - s)) := by
  obtain ⟨hP, -, -⟩ := N25_2.gff_gffLaw N31_1Fin.dwin_adm (loc_harm (K := K) a C)
  have hm : Measurable fun y : DiskField => y φ := LQGMetric.measurable_distOn_apply φ
  have hc : Integrable (fun y : DiskField => cis (y φ)) (gffLaw dWin (a.harmonic K C)) :=
    Integrable.of_bound (N21_2Fin.measurable_cis_pair φ).aestronglyMeasurable 1 (ae_of_all _ fun y => (norm_cis _).le)
  have h1 := N21_2Fin.gffLaw_char (loc_harm (K := K) a C) φ
  have e : ∀ y : DiskField, Real.cos (y φ - s) = (cis (y φ) * cis (-s)).re := fun y => by
    rw [← cis_add]; unfold cis; rw [Complex.exp_ofReal_mul_I_re]; congr 1
  have hi : Integrable (fun y : DiskField => Real.cos (y φ - s)) (gffLaw dWin (a.harmonic K C)) := by
    simp only [e]; exact (hc.mul_const _).re
  have hs : Integrable (fun y : DiskField => 1 + Real.cos (y φ - s)) (gffLaw dWin (a.harmonic K C)) := (integrable_const 1).add hi
  rw [← ofReal_integral_eq_lintegral_ofReal hs (ae_of_all _ fun y => by
    show 0 ≤ 1 + Real.cos (y φ - s); linarith [Real.neg_one_le_cos (y φ - s)])]
  congr 1
  rw [integral_add (integrable_const 1) hi, integral_const, probReal_univ, one_smul]
  congr 1
  have h2 : ∫ y : DiskField, Real.cos (y φ - s) ∂gffLaw dWin (a.harmonic K C) =
      (∫ y : DiskField, cis (y φ) * cis (-s) ∂gffLaw dWin (a.harmonic K C)).re := by
    simp only [e]; exact integral_re (hc.mul_const _)
  rw [h2, integral_mul_const, h1, points_dWin]
  show (charGaussian (against (a.harmonic K C) φ) (greenCov D φ φ) * cis (-s)).re = _
  generalize against (a.harmonic K C) φ = m
  generalize greenCov D φ φ = v
  unfold charGaussian cis
  rw [← Complex.exp_add, show Complex.I * (m : ℂ) - (v : ℂ) / 2 + ((-s : ℝ) : ℂ) * Complex.I = ((-v / 2 : ℝ) : ℂ) + ((m - s : ℝ) : ℂ) * Complex.I by
    push_cast; ring, Complex.exp_add, ← Complex.ofReal_exp, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]

section Idx

variable {Ω X Z : Type} [MeasurableSpace Ω] [StandardBorelSpace Ω] [MeasurableSpace X] [StandardBorelSpace X] [MeasurableSpace Z]
  [StandardBorelSpace Z] {P : Measure Ω} [IsFiniteMeasure P] {Y : Ω → DiskField} {t : Ω → ℝ × ℝ} {n : Ω → ℤ}

/-- The test function of the comparison. -/
def Lm (φ : DiskTest) (m : X → ℝ) (z : X × DiskField) : ℝ≥0∞ := ENNReal.ofReal (1 + Real.cos (z.2 φ - m z.1))

omit [StandardBorelSpace X] in
theorem meas_Lm (φ : DiskTest) {m : X → ℝ} (hm : Measurable m) : Measurable (Lm φ m) := by
  have h1 : Measurable fun z : X × DiskField => z.2 φ := (LQGMetric.measurable_distOn_apply φ).comp measurable_snd
  exact ENNReal.measurable_ofReal.comp ((Real.continuous_cos.measurable.comp (h1.sub (hm.comp measurable_fst))).const_add 1)

theorem cos_mean0 {F : Ω → X} {κ : X → Measure DiskField} (h : Given P F Y κ) (φ : DiskTest) {m : X → ℝ} (hm : Measurable m)
    {a : Ω → CircleWord} (hk : ∀ᵐ ω ∂P, κ (F ω) = gffLaw dWin ((a ω).harmonic K (cc K))) :
    ∫⁻ ω, Lm φ m (F ω, Y ω) ∂P =
      ∫⁻ ω, ENNReal.ofReal (1 + Real.exp (-(greenCov D φ φ) / 2) * Real.cos (against ((a ω).harmonic K (cc K)) φ - m (F ω))) ∂P := by
  have : StandardBorelSpace DiskField := LQGMetric.standardBorelSpace_distOn dWin
  have h0 : AEMeasurable (fun ω => Lm φ m (F ω, Y ω)) P := (meas_Lm φ hm).comp_aemeasurable (h.1.prodMk h.2.1)
  have h1 := (N8_1Fin.given_lint (Λ := Lm φ m) h h0).2.2
  refine h1.symm.trans (lintegral_congr_ae ?_)
  filter_upwards [hk] with ω h3
  have h4 := cos_law (K := K) (a ω) (cc K) (m (F ω)) φ
  rw [← h3] at h4
  exact h4

theorem cos_mean {F : Ω → X} {κ : X → Measure DiskField} (h : Given P F Y κ) {g : X → ℝ × ℝ} (hg : Measurable g)
    (hge : ∀ᵐ ω ∂P, g (F ω) = t ω) {a : Ω → CircleWord} (hk : ∀ᵐ ω ∂P, κ (F ω) = gffLaw dWin ((a ω).harmonic K (cc K))) (φ : DiskTest) :
    ∫⁻ ω, ENNReal.ofReal (1 + Real.cos (Y ω φ - mw K φ (t ω))) ∂P =
      ∫⁻ ω, ENNReal.ofReal (1 + Real.exp (-(greenCov D φ φ) / 2) * Real.cos (against ((a ω).harmonic K (cc K)) φ - mw K φ (t ω))) ∂P := by
  have h1 := cos_mean0 h φ (m := fun x => mw K φ (g x)) ((meas_mw K φ).comp hg) hk
  have e1 : ∫⁻ ω, ENNReal.ofReal (1 + Real.cos (Y ω φ - mw K φ (t ω))) ∂P = ∫⁻ ω, Lm φ (fun x => mw K φ (g x)) (F ω, Y ω) ∂P :=
    lintegral_congr_ae (hge.mono fun ω hω => by simp only [Lm, hω])
  rw [e1, h1]
  exact lintegral_congr_ae (hge.mono fun ω hω => by simp only [hω])

/-- **The turn is zero.** -/
theorem turn_zero (hK : 4 < K) {F : Ω → X} {G : Ω → Z} {κ : X → Measure DiskField} {κ' : Z → Measure DiskField}
    (h : Given P F Y κ) (h' : Given P G Y κ') {g : X → ℝ × ℝ} {g' : Z → ℝ × ℝ} (hg : Measurable g) (hg' : Measurable g')
    (hge : ∀ᵐ ω ∂P, g (F ω) = t ω) (hge' : ∀ᵐ ω ∂P, g' (G ω) = t ω)
    (hk : ∀ᵐ ω ∂P, κ (F ω) = gffLaw dWin ((rcw (t ω).1 (t ω).2 K).harmonic K (cc K)))
    (hk' : ∀ᵐ ω ∂P, κ' (G ω) = gffLaw dWin ((rcw ((t ω).1 + 2 * π * n ω) (t ω).2 K).harmonic K (cc K))) : ∀ᵐ ω ∂P, n ω = 0 := by
  have hK0 : 0 < K := by linarith
  have hs := Real.sqrt_pos.2 hK0
  have hc : 0 < (K - 4) * π / Real.sqrt K := by have := Real.pi_pos; have : 0 < K - 4 := by linarith
                                                positivity
  obtain ⟨φ₀, h0⟩ := N25_2Pin.exists_mass_one (V := dWin) ⟨0, by rw [points_dWin]; exact Metric.mem_ball_self one_pos⟩
  set φ : DiskTest := ((K - 4) * π / Real.sqrt K)⁻¹ • φ₀ with hφ
  have hm : (K - 4) * π / Real.sqrt K * mass φ = 1 := by
    rw [hφ, N25_1Fin.mass_smul', h0, mul_one, mul_inv_cancel₀ hc.ne']
  have e1 := cos_mean (K := K) (t := t) h hg hge (a := fun ω => rcw (t ω).1 (t ω).2 K) hk φ
  have e2 := cos_mean (K := K) (t := t) h' hg' hge' (a := fun ω => rcw ((t ω).1 + 2 * π * n ω) (t ω).2 K) hk' φ
  rw [e1] at e2
  set v := Real.exp (-(greenCov D φ φ) / 2) with hv
  have hv0 : 0 < v := Real.exp_pos _
  have a1 : ∀ ω, against ((rcw (t ω).1 (t ω).2 K).harmonic K (cc K)) φ - mw K φ (t ω) = 0 := fun ω => sub_self _
  have a2 : ∀ ω, against ((rcw ((t ω).1 + 2 * π * n ω) (t ω).2 K).harmonic K (cc K)) φ - mw K φ (t ω) = -n ω := fun ω => by
    have h1 : against ((rcw ((t ω).1 + 2 * π * n ω) (t ω).2 K).harmonic K (cc K)) φ = _ := mw_turn (θ := (t ω).1) (α := (t ω).2) hK0 (n ω) φ
    rw [h1, mul_assoc, hm]; ring
  simp only [a1, a2, Real.cos_zero, Real.cos_neg, mul_one] at e2
  have h3 : (fun ω => ENNReal.ofReal (1 + v * Real.cos (n ω))) =ᵐ[P] fun _ => ENNReal.ofReal (1 + v) := by
    refine ae_eq_of_ae_le_of_lintegral_le (ae_of_all _ fun ω => ENNReal.ofReal_le_ofReal ?_) ?_ aemeasurable_const e2.le
    · nlinarith [Real.cos_le_one (n ω)]
    · rw [← e2, lintegral_const]; exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)
  filter_upwards [h3] with ω hω
  have h4 : 0 ≤ 1 + v * Real.cos (n ω) := by
    have : v ≤ 1 := by
      rw [hv, Real.exp_le_one_iff]
      have := N21_1Pair.disk_greenCov_self_nonneg RadGen.isOpen_D subset_rfl φ
      linarith
    nlinarith [Real.neg_one_le_cos (n ω), Real.cos_le_one (n ω)]
  have h5 := (ENNReal.ofReal_eq_ofReal_iff h4 (by positivity)).1 hω
  have h6 : Real.cos (n ω) = 1 := by
    have : v * (Real.cos (n ω) - 1) = 0 := by linarith
    rcases mul_eq_zero.1 this with h | h
    · exact absurd h hv0.ne'
    · linarith
  obtain ⟨j, hj⟩ := (Real.cos_eq_one_iff _).1 h6
  by_contra hn
  have hj0 : j ≠ 0 := by rintro rfl; apply hn; have : (n ω : ℝ) = 0 := by rw [← hj]; simp
                         exact_mod_cast this
  refine irrational_pi.ne_rat ((n ω : ℚ) / (2 * j)) ?_
  have : (j : ℝ) ≠ 0 := by exact_mod_cast hj0
  push_cast
  field_simp
  linarith

end Idx

end IGBlueprint.Lib.N36_2Fin.Rad
