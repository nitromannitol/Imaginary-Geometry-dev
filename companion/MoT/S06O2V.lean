import IGBlueprint.Lib.N21_2FinPush
import IGBlueprint.Lib.N76_1FinRefl
import MoT.S06O2P

/-!
# O2, part V: the thick wedge and the bead on the strip
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S06O2

/-! ## Growth of Brownian motion -/

theorem ae_wiener_growth : ∀ᵐ b ∂wiener, ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ≥0, |b t| ≤ C * (1 + t) ^ 3 := by
  have hB := isWiener_wiener
  let V : HalfPath → ℝ → ℝ := fun b x => b x.toNNReal
  have hV : ∀ b, Continuous (V b) := fun b => b.continuous.comp continuous_real_toNNReal
  have h1 : ∀ s : ℝ, 0 ≤ s → ∀ t : ℝ, √s ≤ t → SubG wiener (fun b => V b s) t := fun s hs t ht => by
    have h := hB.toIsPreBrownianReal.hasLaw_eval s.toNNReal
    refine SubG.mono ⟨h.aemeasurable, _, ?_, h.map_eq⟩ (Real.sqrt_nonneg s) ht
    rw [Real.sq_sqrt hs, Real.coe_toNNReal _ hs]
  have h2 : ∀ x : ℝ, 0 ≤ x → ∀ y : ℝ, x < y → SubG wiener (fun b => V b y - V b x) (1 * (y - x) ^ (1 / 2 : ℝ)) :=
    fun x hx y hxy => by
      have h := hB.toIsPreBrownianReal.hasLaw_sub y.toNNReal x.toNNReal
      refine ⟨h.aemeasurable, _, ?_, h.map_eq⟩
      rw [one_mul, ← Real.sqrt_eq_rpow, Real.sq_sqrt (by linarith)]
      have : ((nndist (y.toNNReal).1 (x.toNNReal).1 : ℝ≥0) : ℝ) = |y - x| := by
        rw [coe_nndist, Real.dist_eq]
        show |((y.toNNReal : ℝ≥0) : ℝ) - ((x.toNNReal : ℝ≥0) : ℝ)| = _
        rw [Real.coe_toNNReal _ hx, Real.coe_toNNReal _ (hx.trans hxy.le)]
      rw [this, abs_of_pos (by linarith)]
  set Z := ∑' m : ℕ, ENNReal.ofReal (1 * ((1 / 2 : ℝ) ^ (0 + m + 1)) ^ (1 / 2 : ℝ) * ((0 + m : ℕ) + 8))
  have hZ : Z ≠ ∞ := by
    have h := sum_geo (r := two (1 / 2)) (c := 1) (two_pos _).le (two_lt_one (by norm_num))
    simp only [two_pow] at h
    simpa only [Z, zero_add] using h
  let M : ℕ → HalfPath → ℝ≥0∞ := fun n b => bandSup (V b) (n : ℤ)
  have hMm : ∀ n, Measurable (M n) := fun n => by
    simp only [M]
    simp_rw [fun b => bandSup_eq_rat (hV b) (n : ℤ)]
    refine Measurable.iSup fun q => ?_
    by_cases hq : (q : ℝ) ∈ Icc (((n : ℤ) : ℝ)) (((n : ℤ) : ℝ) + 1)
    · simp only [ite_eq_left hq]; exact (ContinuousMap.measurable_eval _).enorm
    · simp only [ite_eq_right hq]; exact measurable_const
  have hE : ∀ n, ∫⁻ b, M n b ∂wiener ≤ (ENNReal.ofReal 8 + Z) * ENNReal.ofReal (n + 2) := fun n => by
    have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have h := lintegral_sup_le (P := wiener) hV ((n : ℤ) : ℝ) 0 (s := n + 2) (σ := 1) (η := 1 / 2) (by positivity) one_pos
      (fun x hx => by
        rw [Int.cast_natCast] at hx
        refine h1 x (hn.trans hx.1) _ ?_
        rw [Real.sqrt_le_left (by positivity)]
        nlinarith [hx.2])
      (fun x hx y hy hxy => h2 x (by rw [Int.cast_natCast] at hx; exact hn.trans hx.1) y hxy)
    refine h.trans ?_
    rw [add_mul (ENNReal.ofReal 8), ← ENNReal.ofReal_mul (by norm_num)]
    refine add_le_add (ENNReal.ofReal_le_ofReal (le_of_eq (by push_cast; ring))) ?_
    refine le_mul_of_one_le_right zero_le ?_
    rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (by linarith)
  have hS : ∫⁻ b, ∑' n : ℕ, ENNReal.ofReal (((n : ℝ) + 1) ^ 3)⁻¹ * M n b ∂wiener ≠ ∞ := by
    rw [lintegral_tsum fun n => ((hMm n).const_mul _).aemeasurable]
    have h3 : Summable fun n : ℕ => 2 * (((n : ℝ) + 1) ^ 2)⁻¹ := by
      refine Summable.mul_left _ ?_
      have := (summable_nat_add_iff 1).2 (Real.summable_nat_pow_inv (p := 2) |>.2 one_lt_two)
      simpa using this
    refine ne_top_of_le_ne_top (ENNReal.mul_ne_top (ENNReal.add_ne_top.2 ⟨ENNReal.ofReal_ne_top (r := 8), hZ⟩) h3.tsum_ofReal_ne_top) ?_
    rw [← ENNReal.tsum_mul_left]
    refine ENNReal.tsum_le_tsum fun n => ?_
    rw [lintegral_const_mul _ (hMm n)]
    refine (mul_le_mul_right (hE n) _).trans ?_
    rw [mul_left_comm, ← ENNReal.ofReal_mul (by positivity)]
    refine mul_le_mul_right (ENNReal.ofReal_le_ofReal ?_) _
    have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    rw [inv_mul_le_iff₀ (by positivity)]
    have : ((n : ℝ) + 1) ^ 3 * (2 * (((n : ℝ) + 1) ^ 2)⁻¹) = 2 * (n + 1) := by field_simp
    rw [this]; linarith
  filter_upwards [ae_lt_top (Measurable.tsum fun n => (hMm n).const_mul _) hS] with b hb
  obtain ⟨C, hC⟩ := ENNReal.exists_nat_gt hb.ne
  refine ⟨C, Nat.cast_nonneg C, fun t => ?_⟩
  set n := ⌊(t : ℝ)⌋₊
  have ht : (0 : ℝ) ≤ t := t.2
  have hn1 : (n : ℝ) ≤ t := Nat.floor_le ht
  have hn2 : (t : ℝ) < n + 1 := Nat.lt_floor_add_one _
  have h3 : ‖b t‖ₑ ≤ M n b := by
    have h4 : (t : ℝ) ∈ Icc (((n : ℤ) : ℝ)) (((n : ℤ) : ℝ) + 1) := by rw [Int.cast_natCast]; exact ⟨hn1, hn2.le⟩
    have h5 := le_iSup₂ (f := fun x (_ : x ∈ Icc (((n : ℤ) : ℝ)) (((n : ℤ) : ℝ) + 1)) => ‖V b x‖ₑ) (t : ℝ) h4
    simp only [V, Real.toNNReal_coe] at h5
    exact h5
  have h4 : ENNReal.ofReal (((n : ℝ) + 1) ^ 3)⁻¹ * ‖b t‖ₑ ≤ ENNReal.ofReal C := by
    rw [ENNReal.ofReal_natCast]
    refine le_trans ?_ hC.le
    exact (mul_le_mul_right h3 _).trans (ENNReal.le_tsum (f := fun n : ℕ => ENNReal.ofReal (((n : ℝ) + 1) ^ 3)⁻¹ * M n b) n)
  rw [Real.enorm_eq_ofReal_abs, ← ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_le_ofReal_iff (Nat.cast_nonneg C),
    inv_mul_le_iff₀ (by positivity), mul_comm] at h4
  refine h4.trans ?_
  have hC0 : (0 : ℝ) ≤ C := Nat.cast_nonneg C
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (by linarith) 3) hC0

/-! ## The radial part -/

/-- A path which gives a good radial part. -/
def GoodPath (X : ℝ → ℝ) : Prop := Continuous X ∧ ∃ C : ℝ, 0 ≤ C ∧ ∀ x, |X x| ≤ C * (1 + |x|) ^ 3

/-- Zero at zero with cubic growth. -/
def GoodHalf (b : HalfPath) : Prop := b 0 = 0 ∧ ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ≥0, |b t| ≤ C * (1 + t) ^ 3

theorem ae_goodHalf : ∀ᵐ b ∂wiener, GoodHalf b := by
  filter_upwards [ae_wiener_growth, isWiener_wiener.toIsPreBrownianReal.eval_zero_ae_eq_zero] with b h1 h2 using ⟨h2, h1⟩

/-- All seven motions are good. -/
def GoodTwo (b : TwoSided) : Prop := GoodHalf b.1 ∧ (∀ i, GoodHalf (b.2.1 i)) ∧ ∀ i, GoodHalf (b.2.2 i)

theorem ae_goodTwo : ∀ᵐ b ∂twoSided, GoodTwo b := by
  have h3 : ∀ᵐ b ∂(Measure.pi fun _ : Fin 3 => wiener), ∀ i, GoodHalf (b i) :=
    ae_all_iff.2 fun i => (Measure.quasiMeasurePreserving_eval (μ := fun _ : Fin 3 => wiener) i).ae ae_goodHalf
  unfold twoSided
  have a1 := (Measure.quasiMeasurePreserving_fst (μ := wiener) (ν := (Measure.pi fun _ : Fin 3 => wiener).prod
    (Measure.pi fun _ : Fin 3 => wiener))).ae ae_goodHalf
  have a2 := (Measure.quasiMeasurePreserving_snd (μ := wiener) (ν := (Measure.pi fun _ : Fin 3 => wiener).prod
    (Measure.pi fun _ : Fin 3 => wiener))).ae (Measure.quasiMeasurePreserving_fst.ae h3)
  have a3 := (Measure.quasiMeasurePreserving_snd (μ := wiener) (ν := (Measure.pi fun _ : Fin 3 => wiener).prod
    (Measure.pi fun _ : Fin 3 => wiener))).ae (Measure.quasiMeasurePreserving_snd.ae h3)
  filter_upwards [a1, a2, a3] with b h1 h2 h3 using ⟨h1, h2, h3⟩

theorem sqrt_three_le (a b c : ℝ) : √(a ^ 2 + b ^ 2 + c ^ 2) ≤ |a| + |b| + |c| := by
  rw [Real.sqrt_le_left (by positivity), ← sq_abs a, ← sq_abs b, ← sq_abs c]
  nlinarith [mul_nonneg (abs_nonneg a) (abs_nonneg b), mul_nonneg (abs_nonneg a) (abs_nonneg c),
    mul_nonneg (abs_nonneg b) (abs_nonneg c)]

theorem condPos_good {v d : ℝ} (hv : 0 ≤ v) {b : Fin 3 → HalfPath} (hb : ∀ i, GoodHalf (b i)) :
    condPos v d b 0 = 0 ∧ ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ≥0, |condPos v d b t| ≤ C * (1 + t) ^ 3 := by
  constructor
  · simp [condPos, (hb 0).1, (hb 1).1, (hb 2).1]
  · choose C hC h using fun i => (hb i).2
    have h0 := Real.sqrt_nonneg v
    have := hC 0
    have := hC 1
    have := hC 2
    refine ⟨√v * (C 0 + C 1 + C 2) + |d|, by positivity, fun t => ?_⟩
    have ht : (0 : ℝ) ≤ t := t.2
    have e : condPos v d b t = √((√v * b 0 t + d * t) ^ 2 + (√v * b 1 t) ^ 2 + (√v * b 2 t) ^ 2) := by
      unfold condPos; rw [mul_pow (√v) (b 1 t), mul_pow (√v) (b 2 t), Real.sq_sqrt hv]
    rw [abs_of_nonneg (condPos_nonneg _ _ _ _), e]
    refine (sqrt_three_le _ _ _).trans ?_
    have h1 : |√v * b 0 t + d * t| ≤ √v * (C 0 * (1 + t) ^ 3) + |d| * (1 + t) ^ 3 := by
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul, abs_of_nonneg h0, abs_of_nonneg ht]
      have : (t : ℝ) ≤ (1 + t) ^ 3 := by nlinarith [pow_nonneg ht 3, pow_nonneg ht 2]
      gcongr
      exact h 0 t
    have h2 : ∀ i, |√v * b i t| ≤ √v * (C i * (1 + t) ^ 3) := fun i => by
      rw [abs_mul, abs_of_nonneg h0]; exact mul_le_mul_of_nonneg_left (h i t) h0
    linarith [h2 1, h2 2]

theorem glue_good {r l : ℝ≥0 → ℝ} (hr : Continuous r) (hl : Continuous l) (hr0 : r 0 = 0) (hl0 : l 0 = 0)
    (hrb : ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ≥0, |r t| ≤ C * (1 + t) ^ 3) (hlb : ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ≥0, |l t| ≤ C * (1 + t) ^ 3) :
    GoodPath fun x => if 0 ≤ x then r x.toNNReal else l (-x).toNNReal := by
  obtain ⟨C, hC, h1⟩ := hrb
  obtain ⟨C', hC', h2⟩ := hlb
  refine ⟨Continuous.if_le (hr.comp continuous_real_toNNReal) (hl.comp (continuous_real_toNNReal.comp continuous_neg))
    continuous_const continuous_id fun x hx => ?_, C + C', by positivity, fun x => ?_⟩
  · have hx' : (0 : ℝ) = x := hx
    subst hx'; simp [hr0, hl0]
  · have h0 : 0 ≤ (1 + |x|) ^ 3 := by positivity
    show |if 0 ≤ x then r x.toNNReal else l (-x).toNNReal| ≤ _
    split_ifs with hx
    · have := h1 x.toNNReal
      rw [Real.coe_toNNReal _ hx] at this
      rw [abs_of_nonneg hx] at h0 ⊢
      nlinarith
    · have hx' : 0 ≤ -x := by linarith
      have := h2 (-x).toNNReal
      rw [Real.coe_toNNReal _ hx'] at this
      rw [abs_of_neg (by linarith : x < 0)] at h0 ⊢
      nlinarith

theorem firstHit_good (d : ℝ) {b : TwoSided} (hb : GoodTwo b) : GoodPath (firstHit 2 d b) := by
  obtain ⟨hc0, C', hC', hc⟩ := condPos_good (v := 2) (d := d) (by norm_num) hb.2.1
  obtain ⟨h0, C, hC, h⟩ := hb.1
  have hs := Real.sqrt_nonneg 2
  have e : firstHit 2 d b = fun x => if 0 ≤ x then (fun t : ℝ≥0 => √2 * b.1 t + d * t) x.toNNReal else
      (fun t => -condPos 2 d b.2.1 t) (-x).toNNReal := by
    funext x; unfold firstHit
    split_ifs with hx
    · simp only [Real.coe_toNNReal _ hx]
    · rfl
  rw [e]
  refine glue_good (r := fun t : ℝ≥0 => √2 * b.1 t + d * t) (l := fun t => -condPos 2 d b.2.1 t)
    (by fun_prop) (continuous_condPos _ _ _).neg (by simp [h0]) (by simp [hc0])
    ⟨√2 * C + |d|, by positivity, fun t => ?_⟩ ⟨C', hC', fun t => by rw [abs_neg]; exact hc t⟩
  have ht : (0 : ℝ) ≤ t := t.2
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul, abs_of_nonneg hs, abs_of_nonneg ht, add_mul, mul_assoc]
  have : (t : ℝ) ≤ (1 + t) ^ 3 := by nlinarith [pow_nonneg ht 3, pow_nonneg ht 2]
  gcongr
  exact h t

theorem hat_good (c : ℝ) {b : TwoSided} (hb : GoodTwo b) : GoodPath (hat 2 c b) := by
  obtain ⟨h0, C, hC, h⟩ := condPos_good (v := 2) (d := c) (by norm_num) hb.2.1
  obtain ⟨h0', C', hC', h'⟩ := condPos_good (v := 2) (d := c) (by norm_num) hb.2.2
  exact glue_good (r := fun t => -condPos 2 c b.2.2 t) (l := fun t => -condPos 2 c b.2.1 t)
    (continuous_condPos _ _ _).neg (continuous_condPos _ _ _).neg (by simp [h0']) (by simp [h0])
    ⟨C', hC', fun t => by rw [abs_neg]; exact h' t⟩ ⟨C, hC, fun t => by rw [abs_neg]; exact h t⟩

end MoT.S06O2
