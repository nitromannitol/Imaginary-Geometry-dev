import MoT.S06O4E

/-!
# 6.O4, part F: potentials of tests for a rough kernel
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S06O4

open S06O2 (Rough MeanOK Sq uu dep wv dep_pos dep_le_one pt2 uu_nonneg uu_pos)
open Anc6 (rightStrip)
open S03F1 (potT Ker)

theorem dep18 {y : ℝ} (hy : y ∈ Ioo 0 π) : dep y ^ (-(1 / 8) : ℝ) ≤ dep y ^ (-(1 / 4) : ℝ) :=
  Real.rpow_le_rpow_of_exponent_ge (dep_pos hy) (dep_le_one y) (by norm_num)

theorem cont_dep : Continuous dep := by unfold S06O2.dep; fun_prop

theorem box (ψ : Test quantumStrip) : ∃ a M R : ℝ, 0 < a ∧ a ≤ 1 ∧ 0 ≤ M ∧ 1 ≤ R ∧ (∀ z, |ψ z| ≤ M) ∧
    ∀ z, ψ z ≠ 0 → |z.re| ≤ R ∧ z.im ∈ Ioo 0 π ∧ a ≤ dep z.im := by
  obtain ⟨M, hM0, hM⟩ := S03F1.exists_bdd ψ
  obtain ⟨R, hR0, hR⟩ := S03F1.exists_ball ψ
  have hs : ∀ z, z ∈ tsupport (ψ : ℂ → ℝ) → z.im ∈ Ioo 0 π := fun z hz => S06O2.mem_strip.1 (ψ.tsupport_subset hz)
  have h1 : ∀ z, ψ z ≠ 0 → |z.re| ≤ R + 1 := fun z hz => by
    by_contra h
    exact hz (hR z (by linarith [Complex.abs_re_le_norm z, not_le.1 h]))
  by_cases he : (tsupport (ψ : ℂ → ℝ)).Nonempty
  · obtain ⟨z₀, hz₀, hm⟩ := ψ.hasCompactSupport.isCompact.exists_isMinOn he
      (cont_dep.comp Complex.continuous_im).continuousOn
    exact ⟨dep z₀.im, M, R + 1, dep_pos (hs _ hz₀), dep_le_one _, hM0, by linarith, hM, fun z hz =>
      ⟨h1 z hz, hs _ (subset_tsupport _ hz), hm (subset_tsupport _ hz)⟩⟩
  · exact ⟨1, M, R + 1, one_pos, le_rfl, hM0, by linarith, hM, fun z hz => absurd ⟨z, subset_tsupport _ hz⟩ he⟩

/-- The dominating function. -/
def dm (R y : ℝ) (p : ℝ × ℝ) : ℝ := (Icc (-R) R).indicator (fun _ => (1 : ℝ)) p.1 * wv (y - p.2)

theorem dm_nonneg (R y : ℝ) (p : ℝ × ℝ) : 0 ≤ dm R y p :=
  mul_nonneg (indicator_nonneg (fun _ _ => zero_le_one) _) (S06O2.wv_nonneg _)

theorem int_dm (R y : ℝ) : Integrable (dm R y) := by
  have h1 : Integrable ((Icc (-R) R).indicator fun _ : ℝ => (1 : ℝ)) :=
    (integrable_indicator_iff measurableSet_Icc).2 (integrableOn_const (by simp))
  exact h1.mul_prod (S06O2.integrable_wv.comp_sub_left y)

theorem val_dm (R y : ℝ) : ∫ p, dm R y p = (∫ t, (Icc (-R) R).indicator (fun _ : ℝ => (1 : ℝ)) t) * ∫ u, wv u := by
  unfold dm
  rw [show (volume : Measure (ℝ × ℝ)) = volume.prod volume from rfl,
    integral_prod_mul (fun t => (Icc (-R) R).indicator (fun _ : ℝ => (1 : ℝ)) t) (fun s => wv (y - s)),
    integral_sub_left_eq_self (fun u => wv u) volume y]

variable {L : ℂ → ℂ → ℝ} {C θ : ℝ}

/-- The kernel against a test, dominated uniformly in the horizontal variable. -/
theorem dom (hK : Rough L C θ) (ψ : Test quantumStrip) (T : ℝ) : ∃ A R : ℝ, 0 ≤ A ∧ ∀ s, |s| ≤ T → ∀ y ∈ Ioo 0 π,
    ∀ p : ℝ × ℝ, p.2 ≠ y → |L (pt2 s y) (pt2 p.1 p.2) * ψ (pt2 p.1 p.2)| ≤ A * dep y ^ (-(1 / 8) : ℝ) * dm R y p := by
  obtain ⟨a, M, R, ha, ha1, hM0, hR, hM, hb⟩ := box ψ
  have hC := hK.one_le
  set R' := max R T
  have hR' : 1 ≤ R' := hR.trans (le_max_left _ _)
  refine ⟨C * R' * a ^ (-(1 / 8) : ℝ) * M, R, by positivity, fun s hs y hy p hp => ?_⟩
  have hdy : 0 < dep y ^ (-(1 / 8) : ℝ) := Real.rpow_pos_of_pos (dep_pos hy) _
  by_cases h0 : ψ (pt2 p.1 p.2) = 0
  · rw [h0, mul_zero, abs_zero]
    have := dm_nonneg R y p
    positivity
  obtain ⟨h1, hy', hdd⟩ := hb _ h0
  change |p.1| ≤ R at h1
  change p.2 ∈ Ioo 0 π at hy'
  change a ≤ dep p.2 at hdd
  have hs' := hK.size R' hR' s p.1 (hs.trans (le_max_right _ _)) (h1.trans (le_max_left _ _)) (y, p.2) ⟨hy, hy'⟩ (Ne.symm hp)
  have hd : 0 < |y - p.2| := abs_pos.2 (sub_ne_zero.2 (Ne.symm hp))
  have hmem : y - p.2 ∈ Ioo (-π) π := ⟨by linarith [hy.1, hy'.2], by linarith [hy.2, hy'.1]⟩
  have hu : uu y p.2 ^ (-(1 / 8) : ℝ) ≤ dep y ^ (-(1 / 8) : ℝ) * a ^ (-(1 / 8) : ℝ) * wv (y - p.2) := by
    have h3 : 0 < min 1 |y - p.2| := lt_min one_pos hd
    unfold S06O2.uu
    rw [Real.mul_rpow (mul_pos (dep_pos hy) (dep_pos hy')).le h3.le, Real.mul_rpow (dep_pos hy).le (dep_pos hy').le,
      wv, indicator_of_mem hmem]
    have h4 : (min 1 |y - p.2|) ^ (-(1 / 8) : ℝ) ≤ 1 + |y - p.2| ^ (-(1 / 8) : ℝ) := by
      have := S06O2.min_rpow_le (p := 1 / 8) one_pos hd
      rwa [Real.one_rpow] at this
    have h5 : dep p.2 ^ (-(1 / 8) : ℝ) ≤ a ^ (-(1 / 8) : ℝ) := Real.rpow_le_rpow_of_nonpos ha hdd (by norm_num)
    gcongr
  have hwv := S06O2.wv_nonneg (y - p.2)
  have e : dm R y p = wv (y - p.2) := by
    unfold dm; rw [indicator_of_mem (show p.1 ∈ Icc (-R) R from abs_le.1 h1), one_mul]
  rw [abs_mul, e]
  calc |L (pt2 s y) (pt2 p.1 p.2)| * |ψ (pt2 p.1 p.2)|
      ≤ C * R' * (dep y ^ (-(1 / 8) : ℝ) * a ^ (-(1 / 8) : ℝ) * wv (y - p.2)) * M :=
        mul_le_mul (hs'.trans (mul_le_mul_of_nonneg_left hu (by positivity))) (hM _) (abs_nonneg _) (by positivity)
    _ = _ := by ring

theorem int_iff (f : ℂ → ℝ) : Integrable f ↔ Integrable fun p : ℝ × ℝ => f (pt2 p.1 p.2) :=
  ((Complex.volume_preserving_equiv_real_prod.symm).integrable_comp_emb
    Complex.measurableEquivRealProd.symm.measurableEmbedding).symm

theorem ae_ne (y : ℝ) : ∀ᵐ p : ℝ × ℝ, p.2 ≠ y := by
  have h1 : ∀ᵐ s : ℝ, s ≠ y := by rw [ae_iff]; simp
  exact Measure.quasiMeasurePreserving_snd.ae h1

theorem meas_ker (hK : Rough L C θ) (w : ℂ) : Measurable fun z => L w z :=
  hK.meas.comp (measurable_const.prodMk measurable_id)

/-- The norms of the kernel against a test are integrable, with a bound at the edges. -/
theorem dom_int (hK : Rough L C θ) (ψ : Test quantumStrip) (T : ℝ) : ∃ A : ℝ, 0 ≤ A ∧ ∀ s, |s| ≤ T → ∀ y ∈ Ioo 0 π,
    (Integrable fun z => L (pt2 s y) z * ψ z) ∧ ∫ z, ‖L (pt2 s y) z * ψ z‖ ≤ A * dep y ^ (-(1 / 8) : ℝ) := by
  obtain ⟨A, R, hA, h⟩ := dom hK ψ T
  have hI : 0 ≤ (∫ t, (Icc (-R) R).indicator (fun _ : ℝ => (1 : ℝ)) t) * ∫ u, wv u :=
    mul_nonneg (integral_nonneg fun t => indicator_nonneg (fun _ _ => zero_le_one) _) (integral_nonneg S06O2.wv_nonneg)
  refine ⟨A * ((∫ t, (Icc (-R) R).indicator (fun _ : ℝ => (1 : ℝ)) t) * ∫ u, wv u), mul_nonneg hA hI, fun s hs y hy => ?_⟩
  have h1 : Integrable fun p : ℝ × ℝ => A * dep y ^ (-(1 / 8) : ℝ) * dm R y p := (int_dm R y).const_mul _
  have hm : Measurable fun z => L (pt2 s y) z * ψ z := (meas_ker hK _).mul ψ.contDiff.continuous.measurable
  have h2 : ∀ᵐ p : ℝ × ℝ, ‖L (pt2 s y) (pt2 p.1 p.2) * ψ (pt2 p.1 p.2)‖ ≤ A * dep y ^ (-(1 / 8) : ℝ) * dm R y p :=
    (ae_ne y).mono fun p hp => h s hs y hy p hp
  have h3 : Integrable fun z => L (pt2 s y) z * ψ z :=
    (int_iff _).2 (h1.mono' (hm.comp S06O2.continuous_pt2.measurable).aestronglyMeasurable h2)
  refine ⟨h3, ?_⟩
  rw [S06O2.integral_complex]
  refine (integral_mono_ae ((int_iff _).1 h3).norm h1 h2).trans (le_of_eq ?_)
  rw [integral_const_mul, val_dm]; ring

theorem pt2_eta (z : ℂ) : pt2 z.re z.im = z := rfl

theorem int_ker (hK : Rough L C θ) (ψ : Test quantumStrip) {w : ℂ} (hw : w ∈ points quantumStrip) :
    Integrable fun z => L w z * ψ z := by
  obtain ⟨A, -, h⟩ := dom_int hK ψ |w.re|
  exact (h w.re le_rfl w.im (S06O2.mem_strip.1 hw)).1

/-- A symmetric rough kernel can be paired with tests. -/
theorem rough_ker (hK : Rough L C θ) (hs : ∀ z w, L z w = L w z) : Ker quantumStrip L := by
  refine ⟨hs, fun φ ψ => ?_⟩
  obtain ⟨a, M, R, ha, ha1, hM0, hR, hM, hb⟩ := box φ
  obtain ⟨A, hA, h⟩ := dom_int hK ψ R
  have hm : AEStronglyMeasurable (fun p : ℂ × ℂ => L p.1 p.2 * φ p.1 * ψ p.2) (volume.prod volume) :=
    ((hK.meas.mul (φ.contDiff.continuous.measurable.comp measurable_fst)).mul
      (ψ.contDiff.continuous.measurable.comp measurable_snd)).aestronglyMeasurable
  have e : ∀ z w, L z w * φ z * ψ w = φ z * (L z w * ψ w) := fun z w => by ring
  refine (integrable_prod_iff hm).2 ⟨Eventually.of_forall fun z => ?_, ?_⟩
  · simp only [e]
    by_cases hz : φ z = 0
    · simp [hz]
    · exact (int_ker hK ψ (S06O2.mem_strip.2 (hb z hz).2.1)).const_mul _
  · refine ((test_int φ).abs.const_mul (A * a ^ (-(1 / 8) : ℝ))).mono' hm.norm.integral_prod_right' (Eventually.of_forall fun z => ?_)
    simp only [e, norm_mul (φ z)]
    rw [integral_const_mul, norm_mul, norm_norm, Real.norm_eq_abs (φ z), mul_comm]
    by_cases hz : φ z = 0
    · simp [hz]
    obtain ⟨h1, h2, h3⟩ := hb z hz
    refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
    rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
    exact (h z.re h1 z.im h2).2.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos ha h3 (by norm_num)) hA)

/-! ## The potential of a test right of the cut, seen from the left -/

/-- The value at the point moved to `-1 ≤ x ≤ 0`. -/
def clamp (U : ℂ → ℝ) (z : ℂ) : ℝ := U (pt2 (max (-1) (min z.re 0)) z.im)

theorem clamp_eq (U : ℂ → ℝ) {t y : ℝ} (h1 : -1 ≤ t) (h2 : t ≤ 0) : clamp U (pt2 t y) = U (pt2 t y) := by
  unfold clamp; simp only [S06O2.pt2, min_eq_left h2, max_eq_right h1]

/-- Off the diagonal of the strip the kernel is continuous. -/
def OffCont (L : ℂ → ℂ → ℝ) : Prop := ∀ z ∈ points quantumStrip, ∀ w ∈ points quantumStrip, z ≠ w →
  ContinuousAt (fun r : ℂ × ℂ => L r.1 r.2) (z, w)

theorem pot_cont (hc : OffCont L) (φ : Test rightStrip) :
    ContinuousOn (potT L φ) {w | w ∈ points quantumStrip ∧ w.re ≤ 0} := by
  refine continuousOn_integral_of_compact_support (k := tsupport (φ : ℂ → ℝ)) (f := fun w z => L w z * φ z)
    φ.hasCompactSupport.isCompact ?_ fun p x _ hx => by simp only [image_eq_zero_of_notMem_tsupport hx, mul_zero]
  rintro ⟨w, z⟩ ⟨hw, -⟩
  refine ContinuousAt.continuousWithinAt ?_
  by_cases hz : z ∈ tsupport (φ : ℂ → ℝ)
  · have h1 : z ∈ points rightStrip := φ.tsupport_subset hz
    rw [S03F5.points_right] at h1
    have h2 : 0 < z.re := h1.2
    have h3 : w.re ≤ 0 := hw.2
    exact (hc w hw.1 z (S06O2.mem_strip.2 h1.1) fun h => by rw [h] at h3; linarith).mul
      (φ.contDiff.continuous.comp continuous_snd).continuousAt
  · have h1 : ∀ᶠ r : ℂ × ℂ in 𝓝 (w, z), (0 : ℝ) = L r.1 r.2 * φ r.2 := by
      have h2 : ∀ᶠ x in 𝓝 z, x ∉ tsupport (φ : ℂ → ℝ) := (isClosed_tsupport _).isOpen_compl.mem_nhds hz
      filter_upwards [(continuous_snd.tendsto (w, z)).eventually h2] with r hr
      rw [image_eq_zero_of_notMem_tsupport hr, mul_zero]
    exact continuousAt_const.congr h1

theorem pot_ok (hK : Rough L C θ) (hc : OffCont L) (φ : Test rightStrip) : ∃ C', MeanOK (clamp (potT L φ)) C' := by
  obtain ⟨A, hA, h⟩ := dom_int hK (asTest quantumStrip φ) 1
  refine ⟨A, ?_, hA, fun t y hy => ?_⟩
  · refine (pot_cont hc φ).comp (S06O2.continuous_pt2.comp
      ((continuous_const.max (Complex.continuous_re.min continuous_const)).prodMk Complex.continuous_im)).continuousOn fun z hz => ?_
    exact ⟨S06O2.mem_strip.2 (show z.im ∈ Ioo 0 π from S06O2.mem_strip.1 hz), max_le (by norm_num) (min_le_right _ _)⟩
  · have h1 : |max (-1) (min t 0)| ≤ 1 := by
      rw [abs_le]; exact ⟨le_max_left _ _, max_le (by norm_num) ((min_le_right _ _).trans zero_le_one)⟩
    have h2 := (h _ h1 y hy).2
    simp only [ext_apply] at h2
    have h3 : 1 ≤ (1 + |t|) ^ 3 := one_le_pow₀ (by linarith [abs_nonneg t])
    have h4 : 0 < dep y ^ (-(1 / 4) : ℝ) := Real.rpow_pos_of_pos (dep_pos hy) _
    calc |clamp (potT L φ) (pt2 t y)| ≤ A * dep y ^ (-(1 / 8) : ℝ) :=
          (norm_integral_le_integral_norm (f := fun z => L (pt2 (max (-1) (min t 0)) y) z * φ z)).trans h2
      _ ≤ A * dep y ^ (-(1 / 4) : ℝ) := mul_le_mul_of_nonneg_left (dep18 hy) hA
      _ ≤ A * (1 + |t|) ^ 3 * dep y ^ (-(1 / 4) : ℝ) := by
          rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (le_mul_of_one_le_left h4.le h3) hA

/-- Fubini for the potential on the cut. -/
theorem fub_cut (hK : Rough L C θ) (φ : Test rightStrip) :
    (Integrable fun w => φ w * ∫ y in Ioo 0 π, L (pt2 0 y) w * swept φ y) ∧
    ∫ w, φ w * ∫ y in Ioo 0 π, L (pt2 0 y) w * swept φ y = ∫ y in Ioo 0 π, potT L φ (pt2 0 y) * swept φ y := by
  obtain ⟨B, hB, hb, -⟩ := swept_bdd φ
  obtain ⟨A, hA, h⟩ := dom_int hK (asTest quantumStrip φ) 0
  simp only [ext_apply] at h
  set g : ℂ × ℝ → ℝ := fun r => φ r.1 * (L (pt2 0 r.2) r.1 * swept φ r.2) with hg
  have hm : AEStronglyMeasurable g (volume.prod (volume.restrict (Ioo 0 π))) := by
    refine Measurable.aestronglyMeasurable ?_
    have h1 : Measurable fun r : ℂ × ℝ => L (pt2 0 r.2) r.1 :=
      hK.meas.comp ((S06O2.continuous_pt2.measurable.comp (measurable_const.prodMk measurable_snd)).prodMk measurable_fst)
    exact (φ.contDiff.continuous.measurable.comp measurable_fst).mul
      (h1.mul ((swept_cont φ).measurable.comp measurable_snd))
  have e : ∀ w y, g (w, y) = swept φ y * (L (pt2 0 y) w * φ w) := fun w y => by simp only [hg]; ring
  have hi : Integrable g (volume.prod (volume.restrict (Ioo 0 π))) := by
    refine (integrable_prod_iff' hm).2 ⟨?_, ?_⟩
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with y hy
      simp only [e]
      exact (h 0 (by simp) y hy).1.const_mul _
    · refine Integrable.mono' (S06O2.int_dep.const_mul (B * A)) hm.norm.prod_swap.integral_prod_right' ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with y hy
      rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
      simp only [e, norm_mul (swept φ y)]
      rw [integral_const_mul, mul_assoc]
      exact mul_le_mul (hb y) ((h 0 (by simp) y hy).2.trans (mul_le_mul_of_nonneg_left (dep18 hy) hA))
        (integral_nonneg fun _ => norm_nonneg _) hB
  have h2 := hi.integral_prod_left
  have h3 := integral_integral_swap (f := fun w y => g (w, y)) hi
  simp only [hg, integral_const_mul] at h2 h3
  refine ⟨h2, h3.trans (integral_congr_ae (Eventually.of_forall fun y => ?_))⟩
  simp only [potT]
  rw [← integral_mul_const]
  exact integral_congr_ae (Eventually.of_forall fun w => by simp only; ring)

end MoT.S06O4
