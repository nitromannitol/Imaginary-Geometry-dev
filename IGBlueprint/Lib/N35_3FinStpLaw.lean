import IGBlueprint.Lib.N35_3FinStpWord
import IGBlueprint.Lib.N35_2ClusterConvergence
import IGBlueprint.Lib.N35_3InteriorGraph
import IGBlueprint.Lib.N24_2_CutLegal
import IGBlueprint.Lib.N40_2RepWord
import IGBlueprint.Lib.N24_2_OneWindow

/-!
# Node 35.3: the branch of the moved word, read from the pulled field

* `partner_pull35`: the moved word is a partner of the word in the sense of `Partner35Z`.
* `pull_law35`: the pulled field has the law of the field of the moved word.
* `ae_pull35`: what holds for almost every branch of the moved word holds for the branch read from the pulled field.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N35_3

open IGBlueprint IGBlueprint.Lib

variable {θ : ℝ} {c : ℂ} {a : CircleWord}

theorem strength_zero35 {K : ℝ} (hK : 0 < K) (hat : a.total = K-6) : a.strength K = 0 := by
  have hs : 0 < Real.sqrt K := Real.sqrt_pos.2 hK
  have hsq : Real.sqrt K^2 = K := Real.sq_sqrt hK.le
  unfold CircleWord.strength
  rw [hat, show chi K = 2/Real.sqrt K - Real.sqrt K/2 from rfl]
  field_simp
  rw [hsq]
  ring

theorem continuousOn_marg35 (θ : ℝ) (hc : c ∈ D) : ContinuousOn (marg35 θ c) D := by
  have hc' : ‖c‖ < 1 := mem_ball_zero_iff.1 hc
  intro d hd
  have hd' : ‖d‖ < 1 := mem_ball_zero_iff.1 hd
  have h1 : ContinuousAt (fun d : ℂ => (1 + star c * d).arg) d := by
    refine ContinuousAt.comp (g := Complex.arg) (Complex.continuousAt_arg ?_)
      (continuous_const.add (continuous_const.mul continuous_id)).continuousAt
    refine Complex.mem_slitPlane_iff.2 (Or.inl ?_)
    have h := (abs_le.1 (Complex.abs_re_le_norm (star c * d))).1
    have h3 := norm_star_mul35 hc' hd'.le
    rw [Complex.add_re, Complex.one_re]
    linarith
  exact (continuousAt_const.sub (continuousAt_const.mul h1)).continuousWithinAt

theorem deriv_mob35 (θ : ℝ) (hc : c ∈ D) {d : ℂ} (hd : d ∈ D) :
    ∃ r : ℝ, 0 < r ∧ deriv (mob35 θ c) d = r * cis (marg35 θ c d) := by
  have hc' : ‖c‖ < 1 := mem_ball_zero_iff.1 hc
  have hd' : ‖d‖ < 1 := mem_ball_zero_iff.1 hd
  set b : ℂ := 1 + star c * d with hb
  have h0 : b ≠ 0 := one_add_ne35 (norm_star_mul35 hc' hd'.le)
  have hb2 : b = (‖b‖ : ℂ) * cis b.arg := by
    unfold cis; rw [Complex.norm_mul_exp_arg_mul_I]
  have hbn : (‖b‖ : ℂ) ≠ 0 := by exact_mod_cast (norm_ne_zero_iff.2 h0)
  refine ⟨(1-‖c‖^2)/‖b‖^2, div_pos (by nlinarith [norm_nonneg c]) (pow_pos (norm_pos_iff.2 h0) 2), ?_⟩
  rw [(hasDerivAt_mob35 θ hc hd).deriv, ← hb]
  have h1 : marg35 θ c d = θ + -(b.arg + b.arg) := by unfold marg35; rw [← hb]; ring
  have h2 : star c * c = ((‖c‖^2 : ℝ) : ℂ) := by
    rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have h3 : cis b.arg * cis b.arg * cis (-(b.arg + b.arg)) = 1 := by
    rw [← cis_add35, cis_mul_neg35]
  have h4 : b^2 = (‖b‖ : ℂ)^2 * (cis b.arg * cis b.arg) := by
    conv_lhs => rw [hb2]
    ring
  have h5 : cis b.arg * cis b.arg ≠ 0 := left_ne_zero_of_mul_eq_one h3
  rw [h1, cis_add35, h2, h4]
  push_cast
  rw [div_mul_eq_mul_div, mul_div_assoc', div_eq_div_iff (mul_ne_zero (pow_ne_zero 2 hbn) h5) (pow_ne_zero 2 hbn)]
  linear_combination (-(cis θ) * (1 - (‖c‖:ℂ)^2) * (‖b‖:ℂ)^2) * h3

/-- The moved word is a partner of the word. -/
theorem partner_pull35 {K : ℝ} (hK : 0 < K) (hc : c ∈ D) (ha : a.legal) (hat : a.total = K-6) (C : ℝ) :
    Partner35Z K a C (pull35 θ c a) C (mob35 θ c) (marg35 θ c) := by
  refine ⟨⟨⟨θ, c, hc, rfl⟩, pull_legal35 hc ha, pull_total35.trans hat, ?_, (cis_lift35 θ hc a.w).symm,
    continuousOn_marg35 θ hc, fun d hd => ?_, fun d hd => harmonic_pull35 hK hc hat C hd⟩, pull_atGap_zero35 hc⟩
  · rw [pull_strength35]; exact strength_zero35 hK hat
  · obtain ⟨r, hr, h⟩ := deriv_mob35 θ hc hd
    rw [h, norm_mul, Lib.norm_cis, mul_one, Complex.norm_real, Real.norm_of_nonneg hr.le, mul_comm]

/-- The pulled field has the law of the field of the moved word. -/
theorem pull_law35 {K : ℝ} (hK : 0 < K) (hc : c ∈ D) (hat : a.total = K-6) (C : ℝ) :
    HasLawOn (gffLaw dWin (a.harmonic K C)) (coordField dWin (mob35 θ c) (marg35 θ c) (chi K))
      (gffLaw dWin ((pull35 θ c a).harmonic K C)) := by
  have hD : points dWin = D := N21_1Pair.points_diskWin
  have hin : ∀ z ∈ points dWin, z ∈ D := fun z hz => hD ▸ hz
  have hout : ∀ z ∈ D, z ∈ points dWin := fun z hz => hD.symm ▸ hz
  have hn : ∀ z ∈ D, ‖z‖ ≤ 1 := fun z hz => (mem_ball_zero_iff.1 hz).le
  have hnc : -c ∈ D := by simpa [D] using hc
  have hleft : ∀ z ∈ points dWin, mobInv35 θ c (mob35 θ c z) = z := fun z hz =>
    mobInv_mob35 θ hc (hn z (hin z hz))
  have hright : ∀ z ∈ points dWin, mob35 θ c (mobInv35 θ c z) = z := fun z hz =>
    mob_mobInv35 θ hc (hn z (hin z hz))
  have hlaw := hasLawOn_pullAdd (U := dWin) (V := dWin) N21_1Pair.diskWin_admissible
    N21_1Pair.diskWin_admissible (f := mob35 θ c) (fInv := mobInv35 θ c)
    (m := a.harmonic K C) (g := fun z => -chi K * marg35 θ c z)
    ⟨fun z hz => (hasDerivAt_mob35 θ hc (hin z hz)).differentiableAt.differentiableWithinAt,
      fun z hz => hout _ (mob_mem35 θ hc (hin z hz)),
      fun x hx y hy h => by rw [← hleft x hx, ← hleft y hy, h],
      fun z hz => ⟨mobInv35 θ c z, hout _ (mobInv_mem35 θ hc (hin z hz)), hright z hz⟩⟩
    (fun z hz => by
      obtain ⟨r, hr, h⟩ := deriv_mob35 θ hc (hin z hz)
      rw [h]
      exact mul_ne_zero (by exact_mod_cast hr.ne') (Complex.exp_ne_zero _))
    (fun z hz => hout _ (mobInv_mem35 θ hc (hin z hz))) hleft hright
    (fun z hz => (hasDerivAt_mob35 θ hc (hin z hz)).differentiableAt)
    (fun z hz => by
      have hz' := hin z hz
      have e : mobInv35 θ c = fun y => mob35 0 (-c) (cis (-θ) * y) := funext fun y => mobInv_eq35 θ c y
      rw [e]
      have h1 : cis (-θ) * z ∈ D := mem_ball_zero_iff.2 (by
        rw [norm_mul, Lib.norm_cis, one_mul]; exact mem_ball_zero_iff.1 hz')
      exact (hasDerivAt_mob35 0 hnc h1).differentiableAt.comp z
        ((differentiableAt_id (𝕜 := ℂ) (x := z)).const_mul (cis (-θ))))
    (N40_2Rep.contOn_harmonic a K C)
    (by rw [hD]; exact continuousOn_const.mul (continuousOn_marg35 θ hc))
  have hmean : ∀ z ∈ points dWin, a.harmonic K C (mob35 θ c z) + -chi K * marg35 θ c z =
      (pull35 θ c a).harmonic K C z := fun z hz => by
    rw [harmonic_pull35 hK hc hat C (hin z hz)]; ring
  rw [N7_3Pocket.gffLaw_congr hmean] at hlaw
  exact hlaw

/-- The pair read from the pulled field has the law of the moved word. -/
theorem pull_pair35 {K : ℝ} (hK : 0 < K) (hc : c ∈ D) (ha : a.legal) (hat : a.total = K-6) (C : ℝ)
    {F : DiskField → Radial} (hF : DiskVersion K 0 C (pull35 θ c a) F) :
    HasLawOn (diskK K 0 C a) (fun x => (F (coordField dWin (mob35 θ c) (marg35 θ c) (chi K) x.2),
      coordField dWin (mob35 θ c) (marg35 θ c) (chi K) x.2)) (diskK K 0 C (pull35 θ c a)) := by
  have h1 := pull_law35 (θ := θ) hK hc hat C
  have hleg := pull_legal35 (θ := θ) hc ha
  have hm : Measurable (fun y : DiskField => (F y, y)) := hF.1.prodMk measurable_id
  have h2 : HasLawOn (diskK K 0 C a)
      (fun x => coordField dWin (mob35 θ c) (marg35 θ c) (chi K) x.2)
      (gffLaw dWin ((pull35 θ c a).harmonic K C)) := by
    have h3 := h1.1
    rw [← diskK_snd hK 0 C ha.1] at h3
    refine ⟨h3.comp_aemeasurable measurable_snd.aemeasurable, ?_⟩
    rw [← h1.2, ← diskK_snd hK 0 C ha.1]
    exact (AEMeasurable.map_map_of_aemeasurable h3 measurable_snd.aemeasurable).symm
  refine ⟨hm.comp_aemeasurable h2.1, ?_⟩
  change (diskK K 0 C a).map ((fun y : DiskField => (F y, y)) ∘ _) = _
  rw [← AEMeasurable.map_map_of_aemeasurable hm.aemeasurable h2.1, h2.2,
    ← diskK_snd hK 0 C hleg.1, Measure.map_map hm measurable_snd]
  refine (Measure.map_congr (g := id) ?_).trans Measure.map_id
  filter_upwards [hF.2] with x hx
  exact Prod.ext hx rfl

/-- What the assembly uses of a radial path. -/
def Fine35 (r : Radial) : Prop :=
  Continuous r.W ∧ r.life = ⊤ ∧ r.valid ∧ Tendsto r.tip atTop (𝓝 0)

theorem ae_fine35 {K : ℝ} (hK : 0 < K) (ha : a.legal) (ht : -2 < a.total) (C : ℝ) :
    ∀ᵐ x ∂diskK K 0 C a, Fine35 x.1 ∧ x.1.W 0 = a.w ∧ ∃ B, x.1.solves K (0/Real.sqrt K) a B := by
  have h1 : (diskK K 0 C a).map Prod.fst = radial K (0/Real.sqrt K) a :=
    ((Classical.epsilon_spec (p := DiskKernels K 0 C)
      (N21_1Pair.exists_diskKernels_all K 0 _ hK)).2 _ ha.1).1.1
  have h : ∀ᵐ r ∂radial K (0/Real.sqrt K) a, Fine35 r ∧ r.W 0 = a.w ∧ ∃ B, r.solves K (0/Real.sqrt K) a B := by
    filter_upwards [N35_2.ae_allword_tip_convergence (μ := 0/Real.sqrt K) hK ha ht,
      N24_2.ae_clean hK ha] with r h2 h3
    obtain ⟨h4, h5, h6, B, h7⟩ := h3
    exact ⟨⟨h7.1.1, h5, h4, h2⟩, h6, B, h7⟩
  rw [← h1] at h
  exact ae_of_ae_map measurable_fst.aemeasurable h

end IGBlueprint.Lib.N35_3
