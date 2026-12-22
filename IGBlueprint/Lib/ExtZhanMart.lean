import IGBlueprint.Lib.ExtZhanHfun
import IGBlueprint.Lib.ExtZhanFun

/-! # Moments of order above one, and passage to infinite time -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open QuantumZipper (IsForwardSol fwdMap drive)
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.ExtZhan

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
  {𝓕 : Filtration ℝ≥0 mΩ} {B : ℝ≥0 → Ω → ℝ} {κ l : ℝ} {W : ℝ → ℝ}
  {ι : Type} [Fintype ι] [DecidableEq ι]

theorem acc_sg (a b : ι) (p : ℝ) (x : ι → ℝ) (t : ℝ) :
    acc W x (lamR (sg a b p)) t = p * L2 W (x a) (x b) t := by
  rw [acc, L2, ← intervalIntegral.integral_const_mul]
  exact intervalIntegral.integral_congr fun s _ => lamR_sg a b p _

omit [DecidableEq ι] in
theorem Alive.acc_add (h : Alive W) (m m' : ι → ι → ℝ) {x : ι → ℝ} (hx : ∀ i, 0 < x i) {t : ℝ}
    (ht : 0 ≤ t) : acc W x (lamR fun i j => m i j + m' i j) t =
      acc W x (lamR m) t + acc W x (lamR m') t := by
  rw [acc, acc, acc, ← intervalIntegral.integral_add
    (intervalIntegrable_of_Ici (h.contOn_comp hx (contOn_lamR m)) le_rfl ht)
    (intervalIntegrable_of_Ici (h.contOn_comp hx (contOn_lamR m')) le_rfl ht)]
  exact intervalIntegral.integral_congr fun s _ => lamR_add m m' _

omit [DecidableEq ι] in
theorem Alive.acc_nonneg (_h : Alive W) {m : ι → ι → ℝ} (hm : ∀ i j, 0 ≤ m i j) (x : ι → ℝ) {t : ℝ}
    (ht : 0 ≤ t) : 0 ≤ acc W x (lamR m) t :=
  intervalIntegral.integral_nonneg ht fun _ _ => lamR_nonneg hm _

theorem Alive.L2_nonneg (_h : Alive W) (u v : ℝ) {t : ℝ} (ht : 0 ≤ t) : 0 ≤ L2 W u v t :=
  intervalIntegral.integral_nonneg ht fun _ _ => by positivity

theorem pl_mono {κ l l' : ℝ} (hκ : 0 < κ) (h0 : lc κ < l') (h : l' ≤ l) : pl κ l' ≤ pl κ l := by
  have h1 : κ - 4 = κ * (2 * lc κ) := by rw [lc]; field_simp; ring
  have h2 : κ * (2 * lc κ) ≤ κ * (l + l') := mul_le_mul_of_nonneg_left (by linarith) hκ.le
  have e : pl κ l - pl κ l' = (l - l') * (κ * (l + l') + 4 - κ) / 4 := by rw [pl, pl]; ring
  have : 0 ≤ (l - l') * (κ * (l + l') + 4 - κ) / 4 :=
    div_nonneg (mul_nonneg (by linarith) (by linarith)) (by norm_num)
  linarith

theorem pl_neg (hκ : 0 < κ) (hκ4 : κ < 4) (h0 : lc κ ≤ l) (h : l < 0) : pl κ l < 0 := by
  have h1 : κ / 2 - 2 = κ * lc κ := by rw [lc]; field_simp
  have h2 : κ * lc κ ≤ κ * l := mul_le_mul_of_nonneg_left h0 hκ.le
  rw [pl]
  have : l * (κ * l + 4 - κ) < 0 := mul_neg_of_neg_of_pos h (by linarith)
  linarith

theorem pl_nonneg (hκ : 0 < κ) (hκ4 : κ < 4) (h : 0 ≤ l) : 0 ≤ pl κ l := by
  rw [pl]
  have : 0 ≤ κ * l := by positivity
  have : 0 ≤ l * (κ * l + 4 - κ) := mul_nonneg h (by linarith)
  linarith

/-- Choice of a better exponent. -/
theorem exists_better (hκ : 0 < κ) (hκ4 : κ < 4) (h0 : lc κ < l) (h : l < 0) :
    ∃ l' δ : ℝ, l' ≤ 0 ∧ 0 < δ ∧ l' ≤ (1 + δ) * l ∧ pl κ l' ≤ (1 + δ) * pl κ l := by
  obtain ⟨l', h1, h2⟩ := exists_between h0
  have hp := pl_neg hκ hκ4 h0.le h
  have hp' : pl κ l' < pl κ l := by
    have h3 : κ - 4 = κ * (2 * lc κ) := by rw [lc]; field_simp; ring
    have h4 : κ * (2 * lc κ) < κ * (l + l') := mul_lt_mul_of_pos_left (by linarith) hκ
    have e : pl κ l - pl κ l' = (l - l') * (κ * (l + l') + 4 - κ) / 4 := by rw [pl, pl]; ring
    have : 0 < (l - l') * (κ * (l + l') + 4 - κ) / 4 :=
      div_pos (mul_pos (by linarith) (by linarith)) (by norm_num)
    linarith
  refine ⟨l', min ((l - l') / (-l)) ((pl κ l - pl κ l') / (-pl κ l)), by linarith,
    lt_min (div_pos (by linarith) (by linarith)) (div_pos (by linarith) (by linarith)), ?_, ?_⟩
  · have := (le_div_iff₀ (by linarith : 0 < -l)).1 (min_le_left ((l - l') / (-l))
      ((pl κ l - pl κ l') / (-pl κ l)))
    linarith
  · have := (le_div_iff₀ (by linarith : 0 < -pl κ l)).1 (min_le_right ((l - l') / (-l))
      ((pl κ l - pl κ l') / (-pl κ l)))
    linarith

omit [Fintype ι] [DecidableEq ι] in
theorem Ord_ratio {a b : ι} {x : ι → ℝ} (hx : x ∈ Cfg a b) {y : ι → ℝ} (hy : y ∈ Ord x) :
    y a / y b ∈ Ioo (0 : ℝ) 1 := ratio_mem (Ord_subset_Cfg' hx hy)
where
  Ord_subset_Cfg' {a b : ι} {x : ι → ℝ} (hx : x ∈ Cfg a b) : Ord x ⊆ Cfg a b := fun _ hy =>
    ⟨hy.1 a, hy.2 _ _ hx.2.1,
      fun i h1 h2 => ⟨hy.2 _ _ (hx.2.2 i h1 h2).1, hy.2 _ _ (hx.2.2 i h1 h2).2⟩⟩

/-- **A moment of order above one.** -/
theorem moment_pow (hκ : 0 < κ) (hκ4 : κ < 4) (hl : lc κ < l) : ∃ δ l' : ℝ, 0 < δ ∧
    ∀ {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ}
      {B : ℝ≥0 → Ω → ℝ}, Frame κ P 𝓕 B → ∀ {a b : ι} {x : ι → ℝ}, x ∈ Cfg a b → ∀ {T : ℝ≥0}
      (σ : Ω → ℝ≥0), IsStoppingTime 𝓕 (fun ω => (σ ω : WithTop ℝ≥0)) → (∀ ω, σ ω ≤ T) →
      ∫⁻ ω, ENNReal.ofReal (disc (drive κ B ω) x (lamR (sg a b (pl κ l)))
        (fun z => (z a / z b) ^ l) (σ ω) ^ (1 + δ)) ∂P ≤ ENNReal.ofReal ((x a / x b) ^ l') := by
  rcases le_or_gt 0 l with h0 | h0
  · refine ⟨1, 0, one_pos, fun {Ω mΩ P 𝓕 B} fr {a b x} hx {T} σ hσ hσT => ?_⟩
    have hP := fr.bm.isProbabilityMeasure'
    calc _ ≤ ∫⁻ _, 1 ∂P := by
          refine lintegral_mono fun ω => ?_
          rw [← ENNReal.ofReal_one]
          refine ENNReal.ofReal_le_ofReal (Real.rpow_le_one ?_ ?_ (by norm_num))
          · have := Ord_ratio hx ((fr.alive ω).Xv_mem_Ord (Cfg.pos hx) (σ ω).coe_nonneg)
            exact mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg this.1.le _)
          · have h1 := Ord_ratio hx ((fr.alive ω).Xv_mem_Ord (Cfg.pos hx) (σ ω).coe_nonneg)
            refine (mul_le_mul (Real.exp_le_one_iff.2 (neg_nonpos.2 ?_))
              (Real.rpow_le_one h1.1.le h1.2.le h0) (Real.rpow_nonneg h1.1.le _) zero_le_one).trans_eq
              (one_mul 1)
            rw [acc_sg]
            exact mul_nonneg (pl_nonneg hκ hκ4 h0) ((fr.alive ω).L2_nonneg _ _ (σ ω).coe_nonneg)
      _ = _ := by simp
  · obtain ⟨l', δ, h1, h2, h3, h4⟩ := exists_better hκ hκ4 hl h0
    refine ⟨δ, l', h2, fun {Ω mΩ P 𝓕 B} fr {a b x} hx {T} σ hσ hσT => ?_⟩
    have : Nonempty ι := ⟨a⟩
    have hOC := Ord_ratio.Ord_subset_Cfg' hx
    have hsup := fr.super hκ (Cfg.pos hx) (F := fun z => (z a / z b) ^ l')
      (R := lamR (sg a b (pl κ l'))) (G := fun _ => 0)
      (contDiffOn_ratio hOC (contDiffOn_rpow l')) (contOn_lamR _)
      (fun y hy => Real.rpow_nonneg (Ord_ratio hx hy).1.le _) continuousOn_const (fun _ _ => le_rfl)
      (fun y hy => by
        rw [gen_pow (isOpen_Ord x) hOC hy, neg_zero]
        have h5 := Ord_ratio hx hy
        have h6 : 0 ≤ 1 / y b ^ 2 * ((1 - y a / y b) / (y a / y b)) * (y a / y b) ^ l' := by
          have := h5.1; have := h5.2
          refine mul_nonneg (mul_nonneg (by positivity) (div_nonneg (by linarith) h5.1.le))
            (Real.rpow_nonneg h5.1.le _)
        have h7 : (4 - κ) * l' ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by linarith) h1
        nlinarith [mul_nonneg h6 (neg_nonneg.2 h7)]) hσ hσT
    refine le_trans (lintegral_mono fun ω => ENNReal.ofReal_le_ofReal ?_) (le_self_add.trans hsup)
    have h5 := Ord_ratio hx ((fr.alive ω).Xv_mem_Ord (Cfg.pos hx) (σ ω).coe_nonneg)
    simp only [disc, acc_sg]
    rw [Real.mul_rpow (Real.exp_pos _).le (Real.rpow_nonneg h5.1.le _), ← Real.exp_mul,
      ← Real.rpow_mul h5.1.le]
    refine mul_le_mul (Real.exp_le_exp.2 ?_)
      (Real.rpow_le_rpow_of_exponent_ge h5.1 h5.2.le (by linarith)) (Real.rpow_nonneg h5.1.le _)
      (Real.exp_pos _).le
    have := mul_le_mul_of_nonneg_right h4 ((fr.alive ω).L2_nonneg (x a) (x b) (σ ω).coe_nonneg)
    linarith

/-- The moment bound for any function dominated by the power of the ratio, with extra discount. -/
theorem moment_dom {δ l' : ℝ} (hδ : 0 < δ) (fr : Frame κ P 𝓕 B) {a b : ι} {x : ι → ℝ}
    (hx : x ∈ Cfg a b) {T : ℝ≥0}
    (hmom : ∀ σ : Ω → ℝ≥0, IsStoppingTime 𝓕 (fun ω => (σ ω : WithTop ℝ≥0)) → (∀ ω, σ ω ≤ T) →
      ∫⁻ ω, ENNReal.ofReal (disc (drive κ B ω) x (lamR (sg a b (pl κ l)))
        (fun z => (z a / z b) ^ l) (σ ω) ^ (1 + δ)) ∂P ≤ ENNReal.ofReal ((x a / x b) ^ l'))
    {m : ι → ι → ℝ}
    (hm : ∀ i j, 0 ≤ m i j) {F : (ι → ℝ) → ℝ} {K : ℝ} (hK : 0 ≤ K)
    (hF : ∀ y ∈ Ord x, |F y| ≤ K * (y a / y b) ^ l)
    (σ : Ω → ℝ≥0) (hσ : IsStoppingTime 𝓕 (fun ω => (σ ω : WithTop ℝ≥0))) (hσT : ∀ ω, σ ω ≤ T) :
    ∫⁻ ω, ENNReal.ofReal (|disc (drive κ B ω) x (lamR fun i j => m i j + sg a b (pl κ l) i j) F
      (σ ω)| ^ (1 + δ)) ∂P ≤ ENNReal.ofReal (K ^ (1 + δ) * (x a / x b) ^ l') := by
  have hK' : 0 ≤ K ^ (1 + δ) := Real.rpow_nonneg hK _
  rw [ENNReal.ofReal_mul hK']
  refine le_trans ?_ (mul_le_mul_right (hmom σ hσ hσT) _)
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun ω => ?_
  rw [← ENNReal.ofReal_mul hK']
  refine ENNReal.ofReal_le_ofReal ?_
  have hO := (fr.alive ω).Xv_mem_Ord (Cfg.pos hx) (σ ω).coe_nonneg
  have h5 := Ord_ratio hx hO
  have hd : 0 ≤ disc (drive κ B ω) x (lamR (sg a b (pl κ l))) (fun z => (z a / z b) ^ l) (σ ω) :=
    mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg h5.1.le _)
  rw [← Real.mul_rpow hK hd]
  refine Real.rpow_le_rpow (abs_nonneg _) ?_ (by linarith)
  rw [disc, abs_mul, abs_of_pos (Real.exp_pos _), (fr.alive ω).acc_add _ _ (Cfg.pos hx) (σ ω).coe_nonneg]
  have h6 := (fr.alive ω).acc_nonneg hm x (σ ω).coe_nonneg
  calc _ ≤ Real.exp (-acc (drive κ B ω) x (lamR (sg a b (pl κ l))) (σ ω)) *
        (K * (Xv (drive κ B ω) x (σ ω) a / Xv (drive κ B ω) x (σ ω) b) ^ l) :=
        mul_le_mul (Real.exp_le_exp.2 (by linarith)) (hF _ hO) (abs_nonneg _) (Real.exp_pos _).le
    _ = _ := by rw [disc]; ring

end IGBlueprint.Lib.ExtZhan
