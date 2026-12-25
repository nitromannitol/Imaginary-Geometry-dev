import MoTWeld.BeadShift
import MoT.S24N9ADef
import MoT.S06P8AD

/-!
# The ratio of the two boundary lengths of a bead has full support

If the ratio `L/R` avoids `(a, b)`, then so it does for `h + M · prof`, for all rational `M`. The length `R` does not move, `L` is continuous in `M` and
tends to `∞`, so `L ≥ b R` almost everywhere. The reflected statement gives `L ≤ a R`. Both cannot hold, as `R ∈ (0, ∞)` and the bead measure is not
zero.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical ContDiff

namespace MoT.Weld.JumpLaw

open MoT.Anc

/-! ## One field -/

theorem ray_right : Side.right.ray = Ioi 0 := by ext x; simp [Side.ray, Side.sign]
theorem ray_left : Side.left.ray = Iio 0 := by ext x; simp [Side.ray, Side.sign]

variable {γ : ℝ} {h : HField}

theorem bank_add (H : LengthReadings γ h) (M : ℝ) (s : Side) : bankTotal γ (h + regular hWin fun z => M * prof z) s =
    ∫⁻ x in s.ray, ENNReal.ofReal (Real.exp (γ / 2 * (M * prof x))) ∂qLen γ h := by
  rw [bankTotal_eq, H.add _ (cont_prof M).continuousOn, withDensity_apply _ (S04C1.ray_open s).measurableSet]

theorem bank_add_right (H : LengthReadings γ h) (M : ℝ) :
    bankTotal γ (h + regular hWin fun z => M * prof z) .right = bankTotal γ h .right := by
  rw [bank_add H, bankTotal_eq, ray_right, ← setLIntegral_one]
  refine setLIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
  simp only [prof_right (show 0 < x from hx), mul_zero, Real.exp_zero, ENNReal.ofReal_one]

/-- The left length after the shift, as a real number. -/
def lft (γ : ℝ) (h : HField) (M : ℝ) : ℝ := ∫ x in Iio (0 : ℝ), Real.exp (γ / 2 * (M * prof x)) ∂qLen γ h

theorem prof_bdd : ∃ C, 0 ≤ C ∧ ∀ z, |prof z| ≤ C := by
  obtain ⟨C, hC⟩ := smooth_prof.continuous.bounded_above_of_compact_support compact_prof
  exact ⟨C, (norm_nonneg _).trans (hC 0), hC⟩

theorem exp_le {C : ℝ} (hC : ∀ z, |prof z| ≤ C) (hγ : 0 < γ) {M B : ℝ} (hM : |M| ≤ B) (z : ℂ) :
    Real.exp (γ / 2 * (M * prof z)) ≤ Real.exp (γ / 2 * (B * C)) := by
  have h1 : M * prof z ≤ B * C := (le_abs_self _).trans (by
    rw [abs_mul]; exact mul_le_mul hM (hC z) (abs_nonneg _) ((abs_nonneg _).trans hM))
  exact Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left h1 (by linarith))

theorem cont_exp (γ M : ℝ) : Continuous fun x : ℝ => Real.exp (γ / 2 * (M * prof x)) :=
  Real.continuous_exp.comp (continuous_const.mul ((cont_prof M).comp Complex.continuous_ofReal))

section
variable (hγ : 0 < γ) (hf : qLen γ h (Iio 0) < ⊤)
include hγ hf

theorem int_exp (M : ℝ) : IntegrableOn (fun x : ℝ => Real.exp (γ / 2 * (M * prof x))) (Iio 0) (qLen γ h) := by
  obtain ⟨C, -, hC⟩ := prof_bdd
  have : IsFiniteMeasure ((qLen γ h).restrict (Iio 0)) := ⟨by rwa [Measure.restrict_apply_univ]⟩
  refine Integrable.of_bound (cont_exp γ M).aestronglyMeasurable (Real.exp (γ / 2 * (|M| * C))) (Eventually.of_forall fun x => ?_)
  rw [Real.norm_of_nonneg (Real.exp_pos _).le]
  exact exp_le hC hγ le_rfl _

theorem lft_eq (H : LengthReadings γ h) (M : ℝ) :
    bankTotal γ (h + regular hWin fun z => M * prof z) .left = ENNReal.ofReal (lft γ h M) := by
  rw [bank_add H, ray_left, lft, ofReal_integral_eq_lintegral_ofReal (int_exp hγ hf M) (Eventually.of_forall fun x => (Real.exp_pos _).le)]

theorem lft_cont : Continuous (lft γ h) := by
  obtain ⟨C, -, hC⟩ := prof_bdd
  have : IsFiniteMeasure ((qLen γ h).restrict (Iio 0)) := ⟨by rwa [Measure.restrict_apply_univ]⟩
  rw [continuous_iff_continuousAt]
  intro M₀
  refine continuousAt_of_dominated (bound := fun _ => Real.exp (γ / 2 * ((|M₀| + 1) * C)))
    (Eventually.of_forall fun M => (cont_exp γ M).aestronglyMeasurable) ?_ (integrable_const _) (Eventually.of_forall fun x => by fun_prop)
  filter_upwards [Metric.ball_mem_nhds M₀ one_pos] with M hM
  refine Eventually.of_forall fun x => ?_
  rw [Real.norm_of_nonneg (Real.exp_pos _).le]
  refine exp_le hC hγ ?_ _
  rw [Metric.mem_ball, Real.dist_eq] at hM
  linarith [abs_sub_abs_le_abs_sub M M₀]

theorem lft_large (H : LengthReadings γ h) (B : ℝ) : ∃ M, 0 ≤ M ∧ B ≤ lft γ h M := by
  set S : Set ℝ := Ioo (-(5 / 4)) (-(3 / 4)) with hS
  have hSn : S ⊆ Iio 0 := fun x hx => by have := hx.2; show x < 0; linarith
  have h0 : 0 < qLen γ h S := H.diffuse.2 S (fun x hx => (hSn hx).ne) isOpen_Ioo ⟨-1, by constructor <;> norm_num⟩
  have h1 : qLen γ h S < ⊤ := (measure_mono hSn).trans_lt hf
  set c := (qLen γ h S).toReal with hc
  have hc0 : 0 < c := ENNReal.toReal_pos h0.ne' h1.ne
  have key : ∀ M, 0 ≤ M → γ / 2 * M * c ≤ lft γ h M := fun M hM => by
    have e1 : γ / 2 * M * c = ∫ _ in S, γ / 2 * M ∂qLen γ h := by
      rw [setIntegral_const, smul_eq_mul, mul_comm]; rfl
    rw [e1]
    refine le_trans ?_ (setIntegral_mono_set (int_exp hγ hf M) (Eventually.of_forall fun x => (Real.exp_pos _).le) hSn.eventuallyLE)
    refine setIntegral_mono_on (integrableOn_const h1.ne) ((int_exp hγ hf M).mono_set hSn) measurableSet_Ioo fun x hx => ?_
    have hb : bmp (-x) = 1 := bmp.one_of_mem_closedBall (by
      rw [mem_closedBall_iff_norm, Real.norm_eq_abs, abs_le]
      show -(1 / 4 : ℝ) ≤ _ ∧ _ ≤ (1 / 4 : ℝ)
      constructor <;> linarith [hx.1, hx.2])
    have hp : 1 ≤ prof x := by
      rw [prof_left (hSn hx), hb]; nlinarith [hx.2]
    have h2 : γ / 2 * M ≤ γ / 2 * (M * prof x) := by
      refine mul_le_mul_of_nonneg_left ?_ (by linarith)
      nlinarith
    linarith [Real.add_one_le_exp (γ / 2 * (M * prof x))]
  refine ⟨|B| / (γ / 2 * c), by positivity, le_trans (le_abs_self B) (le_trans (le_of_eq ?_) (key _ (by positivity)))⟩
  field_simp

/-- The crossing. -/
theorem crossing (H : LengthReadings γ h) {a b r : ℝ} (hab : a < b) (hr : 0 < r) (h0 : lft γ h 0 < b * r)
    (hq : ∀ q : ℚ, ¬(a * r < lft γ h q ∧ lft γ h q < b * r)) : False := by
  have hc := lft_cont hγ hf
  have ha : lft γ h 0 ≤ a * r := by
    by_contra hn
    exact hq 0 ⟨by simpa using hn, by simpa using h0⟩
  have hm : a * r < (a + b) / 2 * r ∧ (a + b) / 2 * r < b * r := by constructor <;> nlinarith
  obtain ⟨M, hM, hB⟩ := lft_large hγ hf H ((a + b) / 2 * r)
  obtain ⟨x, -, hx⟩ := intermediate_value_Icc hM hc.continuousOn ⟨ha.trans hm.1.le, hB⟩
  have ho : IsOpen (lft γ h ⁻¹' Ioo (a * r) (b * r)) := isOpen_Ioo.preimage hc
  obtain ⟨q, hq'⟩ := Rat.denseRange_cast.exists_mem_open ho ⟨x, by rw [mem_preimage, hx]; exact hm⟩
  exact hq q hq'

end

/-! ## The bead -/

/-- The event of the ratio. -/
def rat (γ a b : ℝ) (h : HField) : Prop := ENNReal.ofReal a * bankTotal γ h .right < bankTotal γ h .left ∧
  bankTotal γ h .left < ENNReal.ofReal b * bankTotal γ h .right

theorem ofReal_iff {a r l : ℝ} (ha : 0 < a) (hr : 0 < r) (hl : 0 < l) :
    (ENNReal.ofReal a * ENNReal.ofReal r < ENNReal.ofReal l ↔ a * r < l) ∧
      (ENNReal.ofReal l < ENNReal.ofReal a * ENNReal.ofReal r ↔ l < a * r) := by
  rw [← ENNReal.ofReal_mul ha.le]
  exact ⟨ENNReal.ofReal_lt_ofReal_iff hl, ENNReal.ofReal_lt_ofReal_iff (mul_pos ha hr)⟩

theorem ae_good (hγ : γ ∈ Ioo 0 2) {c : ℝ} (hc : 0 < c) : ∀ᵐ h ∂beadMeasure γ c, LengthReadings γ h ∧
    ∀ s, 0 < bankTotal γ h s ∧ bankTotal γ h s < ⊤ := by
  filter_upwards [S24N12.ae_reads hγ hc, ((anc_4_text_tails hγ).2.2.2.2 c hc).1] with h h1 h2
  exact ⟨h1, h2.2.2⟩

/-- If the ratio avoids `(a,b)` it is at least `b`. -/
theorem one_side (hγ : γ ∈ Ioo 0 2) {c a b : ℝ} (hc : 0 < c) (ha : 0 < a) (hab : a < b)
    (h0 : ∀ᵐ h ∂beadMeasure γ c, ¬rat γ a b h) :
    ∀ᵐ h ∂beadMeasure γ c, ENNReal.ofReal b * bankTotal γ h .right ≤ bankTotal γ h .left := by
  have hb := ha.trans hab
  filter_upwards [ae_good hγ hc, bead_ae_shift h0] with h ⟨H, hp⟩ hq
  by_contra hn
  rw [not_le] at hn
  have hf : qLen γ h (Iio 0) < ⊤ := by rw [← ray_left, ← bankTotal_eq]; exact (hp .left).2
  set r := (bankTotal γ h .right).toReal with hr
  have hr0 : 0 < r := ENNReal.toReal_pos (hp .right).1.ne' (hp .right).2.ne
  have er : bankTotal γ h .right = ENNReal.ofReal r := (ENNReal.ofReal_toReal (hp .right).2.ne).symm
  have hl : ∀ M, 0 < lft γ h M := fun M => by
    have : IsFiniteMeasure ((qLen γ h).restrict (Iio 0)) := ⟨by rwa [Measure.restrict_apply_univ]⟩
    have hne : NeZero ((qLen γ h).restrict (Iio 0)) := ⟨fun e => (hp .left).1.ne' (by
      rw [bankTotal_eq, ray_left, ← Measure.restrict_apply_univ, e]; rfl)⟩
    exact integral_exp_pos (int_exp hγ.1 hf M)
  refine crossing hγ.1 hf H hab hr0 ?_ fun q hq' => hq q ?_
  · have e0 : h + regular hWin (fun z => (0 : ℝ) * prof z) = h := by
      simp only [zero_mul]; rw [Lib.N25_2.regular_zero, add_zero]
    have h1 := lft_eq hγ.1 hf H 0
    rw [e0] at h1
    rw [h1, er] at hn
    exact (ofReal_iff hb hr0 (hl 0)).2.1 hn
  · unfold rat
    rw [bank_add_right H, lft_eq hγ.1 hf H, er]
    exact ⟨(ofReal_iff ha hr0 (hl _)).1.2 hq'.1, (ofReal_iff hb hr0 (hl _)).2.2 hq'.2⟩

theorem bank_flip_left (γ : ℝ) (h : HField) : bankTotal γ (flipFld h) .left = bankTotal γ h .right := by
  conv_rhs => rw [← S24N9A.flip_flip h, S04C1.bank_flip]

/-- **The ratio of the two lengths of a bead has full support.** -/
theorem lengthRatio :
    ∀ γ ∈ Ioo (0 : ℝ) 2, ∀ c > 0, ∀ a b : ℝ, 0 < a → a < b →
    0 < beadMeasure γ c {h | ENNReal.ofReal a * bankTotal γ h .right < bankTotal γ h .left ∧
      bankTotal γ h .left < ENNReal.ofReal b * bankTotal γ h .right} := by
  intro γ hγ c hc a b ha hab
  have hb := ha.trans hab
  rw [pos_iff_ne_zero]
  intro h0
  have h1 : ∀ᵐ h ∂beadMeasure γ c, ¬rat γ a b h := measure_eq_zero_iff_ae_notMem.1 h0
  have hF := (anc_4_text_beadSymm hγ hc).2.1
  have flip_ae : ∀ p : HField → Prop, (∀ᵐ h ∂beadMeasure γ c, p h) → ∀ᵐ h ∂beadMeasure γ c, p (flipFld h) := fun p hp =>
    ae_of_ae_map hF.1 (by rw [hF.2]; exact hp)
  have h2 : ∀ᵐ h ∂beadMeasure γ c, ¬rat γ b⁻¹ a⁻¹ h := by
    filter_upwards [flip_ae _ h1] with h hh hr
    refine hh ?_
    unfold rat at hr ⊢
    rw [bank_flip_left, S04C1.bank_flip]
    have e : ∀ {t : ℝ}, 0 < t → ∀ x : ℝ≥0∞, ENNReal.ofReal t * (ENNReal.ofReal t⁻¹ * x) = x := fun {t} ht x => by
      rw [← mul_assoc, ← ENNReal.ofReal_mul ht.le, mul_inv_cancel₀ ht.ne', ENNReal.ofReal_one, one_mul]
    have lt : ∀ {t : ℝ}, 0 < t → ∀ {x y : ℝ≥0∞}, x < y → ENNReal.ofReal t * x < ENNReal.ofReal t * y := fun ht _ _ hxy =>
      (ENNReal.mul_lt_mul_iff_right (ENNReal.ofReal_pos.2 ht).ne' ENNReal.ofReal_ne_top).2 hxy
    constructor
    · have := lt ha hr.2; rwa [e ha] at this
    · have := lt hb hr.1; rwa [e hb] at this
  have h3 := one_side hγ hc ha hab h1
  have h4 := flip_ae _ (one_side hγ hc (inv_pos.2 hb) (inv_strictAnti₀ ha hab) h2)
  have hne : beadMeasure γ c ≠ 0 := by
    intro e
    have := S06P8A.bead_level γ hc 0
    rw [e] at this
    simp at this
  have : NeBot (ae (beadMeasure γ c)) := ae_neBot.2 hne
  obtain ⟨h, hg, h3, h4⟩ := (((ae_good hγ hc).and (h3.and h4))).exists
  rw [S04C1.bank_flip, bank_flip_left] at h4
  obtain ⟨-, hp⟩ := hg
  have er := (ENNReal.ofReal_toReal (hp .right).2.ne).symm
  have el := (ENNReal.ofReal_toReal (hp .left).2.ne).symm
  have hr := ENNReal.toReal_pos (hp .right).1.ne' (hp .right).2.ne
  have hl := ENNReal.toReal_pos (hp .left).1.ne' (hp .left).2.ne
  rw [er, el, ← not_lt, (ofReal_iff hb hr hl).2, not_lt] at h3
  rw [er, el, ← not_lt, (ofReal_iff (inv_pos.2 ha) hl hr).2, not_lt] at h4
  rw [inv_mul_le_iff₀ ha] at h4
  nlinarith

end MoT.Weld.JumpLaw
