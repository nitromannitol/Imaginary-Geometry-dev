import IGBlueprint.Lib.ExtZhanGirA

/-! # Exponential martingales under the tilt -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open QuantumZipper (IsForwardSol fwdMap drive)
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.ExtZhan

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {κ l : ℝ} {P : Measure Ω}
  {𝓕 : Filtration ℝ≥0 mΩ} {B : ℝ≥0 → Ω → ℝ} {ι : Type} [Fintype ι] [DecidableEq ι] {W : ℝ → ℝ}

/-- The drift density of the tilt. -/
def Dr (κ l : ℝ) (a b : ι) (y : ι → ℝ) : ℝ :=
  (1 - y a / y b) * hh1 κ l (y a / y b) / hh κ l (y a / y b) / y b

/-- The driver of the tilt. -/
def Wh (κ l : ℝ) (a b : ι) (x : ι → ℝ) (W : ℝ → ℝ) (t : ℝ) : ℝ := W t + κ * acc W x (Dr κ l a b) t

def Fa (κ l θ : ℝ) (b a : ι) (y : ι → ℝ) : ℝ := hh κ l (y a / y b) * Real.exp (-(θ * y b))

def Ra (κ l θ : ℝ) (a b : ι) (y : ι → ℝ) : ℝ :=
  lamR (sg a b (pl κ l)) y + (-(θ * (2 / y b)) + (-(κ * θ * Dr κ l a b y) + κ * θ ^ 2 / 2))

section Alg
variable {a b : ι} {x : ι → ℝ}

omit [DecidableEq ι] in
theorem hh_pos' (hκ : 0 < κ) (hκ4 : κ < 4) (hl : lc κ < l) (hx : x ∈ Cfg a b) {y : ι → ℝ} (hy : y ∈ Ord x) :
    0 < hh κ l (y a / y b) := by
  have := Ord_ratio hx hy
  exact mul_pos (Real.rpow_pos_of_pos this.1 _) (Fl_pos hκ hκ4 hl _ ⟨this.1.le, this.2.le⟩)

omit [DecidableEq ι] in
theorem contOn_Dr (hκ : 0 < κ) (hκ4 : κ < 4) (hl : lc κ < l) (hx : x ∈ Cfg a b) :
    ContinuousOn (Dr κ l a b) (Ord x) := by
  have hOC := Ord_ratio.Ord_subset_Cfg' hx
  have hc := conv_cf hκ hκ4 hl.le
  have h0 : ContinuousOn (hh κ l) (Ioo 0 1) := (contDiffOn_hh hc 0).continuousOn
  have h1 : ContinuousOn (hh1 κ l) (Ioo 0 1) := fun z hz =>
    (hasDerivAt_hh hc hz).2.continuousAt.continuousWithinAt
  have hr : ContinuousOn (fun y : ι → ℝ => y a / y b) (Ord x) :=
    (continuous_apply a).continuousOn.div (continuous_apply b).continuousOn fun y hy => (hy.1 b).ne'
  have hm : MapsTo (fun y : ι → ℝ => y a / y b) (Ord x) (Ioo 0 1) := fun y hy => Ord_ratio hx hy
  exact (((continuousOn_const.sub hr).mul (h1.comp hr hm)).div (h0.comp hr hm)
    fun y hy => (hh_pos' hκ hκ4 hl hx hy).ne').div (continuous_apply b).continuousOn fun y hy => (hy.1 b).ne'

theorem contOn_Ra (hκ : 0 < κ) (hκ4 : κ < 4) (hl : lc κ < l) (θ : ℝ) (hx : x ∈ Cfg a b) :
    ContinuousOn (Ra κ l θ a b) (Ord x) :=
  ((contOn_lamR _).mono fun y hy => hy.1).add (((continuousOn_const.mul (continuousOn_const.div
    (continuous_apply b).continuousOn fun y hy => (hy.1 b).ne')).neg).add
    (((continuousOn_const.mul (contOn_Dr hκ hκ4 hl hx)).neg).add continuousOn_const))

omit [DecidableEq ι] in
theorem smooth_exp_neg (θ : ℝ) (b : ι) {n : WithTop ℕ∞} :
    ContDiff ℝ n fun y : ι → ℝ => Real.exp (-(θ * y b)) :=
  Real.contDiff_exp.comp (contDiff_const.mul (contDiff_apply ℝ ℝ b)).neg

omit [DecidableEq ι] in
theorem vf_exp_neg (θ : ℝ) (b : ι) (k : ℤ) (y : ι → ℝ) :
    vf k (fun y : ι → ℝ => Real.exp (-(θ * y b))) y = -(θ * y b ^ k) * Real.exp (-(θ * y b)) := by
  have h := (((hasFDerivAt_apply (𝕜 := ℝ) b y).const_mul θ).neg).exp
  have h' : HasFDerivAt (fun y : ι → ℝ => Real.exp (-(θ * y b))) _ y := h
  rw [vf, h'.fderiv]; simp [pw]; ring

omit [DecidableEq ι] in
theorem gen_exp_neg (θ : ℝ) (b : ι) (y : ι → ℝ) :
    gen κ (fun y : ι → ℝ => Real.exp (-(θ * y b))) y =
      (-(θ * (2 / y b)) + κ * θ ^ 2 / 2) * Real.exp (-(θ * y b)) := by
  have e0 : vf 0 (fun y : ι → ℝ => Real.exp (-(θ * y b))) =
      fun y => (-θ) * Real.exp (-(θ * y b)) + 0 * Real.exp (-(θ * y b)) := by
    funext z; rw [vf_exp_neg]; simp
  have hd := ((smooth_exp_neg θ b (n := 1)).differentiable (by norm_num)) y
  rw [gen_eq_vf (smooth_exp_neg θ b).contDiffAt, e0, vf_comb hd hd, vf_exp_neg, vf_exp_neg]
  rw [zpow_zero, zpow_neg, zpow_one]; ring

theorem gen_Fa (hκ : 0 < κ) (hκ4 : κ < 4) (hl : lc κ < l) (θ : ℝ) (hx : x ∈ Cfg a b) :
    ∀ y ∈ Ord x, gen κ (Fa κ l θ b a) y = Ra κ l θ a b y * Fa κ l θ b a y := by
  intro y hy
  have hOC := Ord_ratio.Ord_subset_Cfg' hx
  have hO := isOpen_Ord x
  have hz := Ord_ratio hx hy
  have hc := conv_cf hκ hκ4 hl.le
  have hh0 := (hh_pos' hκ hκ4 hl hx hy).ne'
  have hb := (hy.1 b).ne'
  have h := gen_mul (κ := κ) hO (fun y hy => hy.1) (F := fun y : ι → ℝ => hh κ l (y a / y b))
    (G := fun y : ι → ℝ => Real.exp (-(θ * y b)))
    (contDiffOn_ratio hOC (contDiffOn_hh hc 2)) (smooth_exp_neg θ b).contDiffOn hy
  change gen κ (fun y => hh κ l (y a / y b) * Real.exp (-(θ * y b))) y = _
  rw [h, gen_hh hκ hκ4 hl.le hO hOC hy, gen_exp_neg, vf_exp_neg,
    vf_ratio (hy.1 b) (hasDerivAt_hh hc hz).1, Ra, Fa, Dr]
  simp only [zpow_zero, mul_one]
  field_simp
  ring

theorem reorg {H A A' q r s : ℝ} (h : A + A' = q + r + s) :
    Real.exp A * (H * Real.exp A') = Real.exp q * (Real.exp r * H * Real.exp s) := by
  have h1 : Real.exp A * Real.exp A' = Real.exp q * Real.exp r * Real.exp s := by
    rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add, h]
  linear_combination H * h1

theorem Alive.disc_Fa (h : Alive W) (hκ : 0 < κ) (hκ4 : κ < 4) (hl : lc κ < l) (θ : ℝ) (hx : x ∈ Cfg a b)
    {t : ℝ} (ht : 0 ≤ t) : disc W x (Ra κ l θ a b) (Fa κ l θ b a) t = Real.exp (-(θ * x b)) *
      (disc W x (lamR (sg a b (pl κ l))) (fun y => hh κ l (y a / y b)) t *
        Real.exp (θ * Wh κ l a b x W t - κ * θ ^ 2 * t / 2)) := by
  have hx0 := Cfg.pos hx
  have i1 := intervalIntegrable_of_Ici (h.contOn_comp hx0 (contOn_lamR (sg a b (pl κ l)))) le_rfl ht
  have i2 : IntervalIntegrable (fun s => 2 / Xv W x s b) volume 0 t := by
    simpa [Xv] using intervalIntegrable_of_Ici (h.contOn_div (hx0 b) 2 1) le_rfl ht
  have i3 := intervalIntegrable_of_Ici (h.contOn_comp' hx0 (contOn_Dr hκ hκ4 hl hx)) le_rfl ht
  have e : acc W x (Ra κ l θ a b) t = acc W x (lamR (sg a b (pl κ l))) t +
      (-(θ * ∫ s in (0 : ℝ)..t, 2 / Xv W x s b) + (-(κ * θ * acc W x (Dr κ l a b) t) +
        t * (κ * θ ^ 2 / 2))) := by
    rw [acc, acc, acc]
    have e0 : (fun s => Ra κ l θ a b (Xv W x s)) = fun s => lamR (sg a b (pl κ l)) (Xv W x s) +
        ((-θ) * (2 / Xv W x s b) + ((-(κ * θ)) * Dr κ l a b (Xv W x s) + κ * θ ^ 2 / 2)) := by
      funext s; rw [Ra]; ring
    rw [e0, intervalIntegral.integral_add i1 ((i2.const_mul _).add
      ((i3.const_mul _).add intervalIntegrable_const)),
      intervalIntegral.integral_add (i2.const_mul _) ((i3.const_mul _).add intervalIntegrable_const),
      intervalIntegral.integral_add (i3.const_mul _) intervalIntegrable_const,
      intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul, sub_zero]
    ring
  have hX : Xv W x t b = x b - W t + ∫ s in (0 : ℝ)..t, 2 / Xv W x s b := h.X_eq (hx0 b) ht
  rw [disc, disc, e, Fa, Wh]
  refine reorg ?_
  rw [hX]; ring

end Alg

/-- Young's inequality in the form used for the moment of the product. -/
theorem young_exp {M w δ θ q t T : ℝ} (hM : 0 ≤ M) (hδ : 0 < δ) (ht : t ≤ T) (hq : 0 ≤ q) :
    (M * Real.exp (θ * w - q * θ ^ 2 * t / 2)) ^ (1 + δ / 2) ≤
      Real.exp ((1 + δ) * (1 + δ / 2) * (q * θ ^ 2) * T / 2) *
        (M * Real.exp ((2 + δ) * θ * w - q * ((2 + δ) * θ) ^ 2 * t / 2) + M ^ (1 + δ)) := by
  rcases hM.eq_or_lt with h0 | hM
  · rw [← h0, zero_mul, Real.zero_rpow (by linarith), zero_mul, zero_add]; positivity
  set u := M * Real.exp ((2 + δ) * θ * w - q * ((2 + δ) * θ) ^ 2 * t / 2) with hu
  have hu0 : 0 < u := by positivity
  have hv0 : 0 < M ^ (1 + δ) := Real.rpow_pos_of_pos hM _
  have hy := Real.geom_mean_le_arith_mean2_weighted (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) hu0.le hv0.le (by norm_num)
  have e : (M * Real.exp (θ * w - q * θ ^ 2 * t / 2)) ^ (1 + δ / 2) =
      Real.exp ((1 + δ) * (1 + δ / 2) * (q * θ ^ 2) * t / 2) *
        (u ^ (1 / 2 : ℝ) * (M ^ (1 + δ)) ^ (1 / 2 : ℝ)) := by
    have l1 : M = Real.exp (Real.log M) := (Real.exp_log hM).symm
    have l2 : M ^ (1 + δ) = Real.exp (Real.log M * (1 + δ)) := Real.rpow_def_of_pos hM _
    rw [hu, l2]
    generalize Real.log M = m at l1
    rw [l1]
    simp only [← Real.exp_add, ← Real.exp_mul]
    congr 1; ring
  rw [e]
  have h1 : Real.exp ((1 + δ) * (1 + δ / 2) * (q * θ ^ 2) * t / 2) ≤
      Real.exp ((1 + δ) * (1 + δ / 2) * (q * θ ^ 2) * T / 2) := by
    refine Real.exp_le_exp.2 ?_
    have : 0 ≤ (1 + δ) * (1 + δ / 2) * (q * θ ^ 2) := by positivity
    have := mul_le_mul_of_nonneg_left ht this
    linarith
  exact mul_le_mul h1 (by linarith) (by positivity) (Real.exp_pos _).le

/-- **Exponential martingales under the tilt.** -/
theorem TFrame.exp_mart (tf : TFrame κ P 𝓕 B) (hκ : 0 < κ) (hκ4 : κ < 4) (hl : lc κ < l) {a b : ι}
    {x : ι → ℝ} (hx : x ∈ Cfg a b) (θ : ℝ) {s t : ℝ≥0} (hst : s ≤ t) {A : Set Ω}
    (hA : MeasurableSet[𝓕 s] A) :
    ∫ ω in A, disc (drive κ B ω) x (lamR (sg a b (pl κ l))) (fun y => hh κ l (y a / y b)) t *
      Real.exp (θ * Wh κ l a b x (drive κ B ω) t - κ * θ ^ 2 * t / 2) ∂P =
    ∫ ω in A, disc (drive κ B ω) x (lamR (sg a b (pl κ l))) (fun y => hh κ l (y a / y b)) s *
      Real.exp (θ * Wh κ l a b x (drive κ B ω) s - κ * θ ^ 2 * s / 2) ∂P := by
  have hP := tf.bm.isProbabilityMeasure'
  have hne : Nonempty ι := ⟨a⟩
  have hx0 := Cfg.pos hx
  have hOC := Ord_ratio.Ord_subset_Cfg' hx
  obtain ⟨δ, l', hδ, hmom⟩ := moment_pow (ι := ι) hκ hκ4 hl
  obtain ⟨K, hK, hKb⟩ := exists_hh_bound hκ hκ4 hl.le
  have hFs : ∀ θ, ContDiffOn ℝ (3 : ℕ) (Fa κ l θ b a) (Ord x) := fun θ =>
    (contDiffOn_ratio hOC (contDiffOn_hh (conv_cf hκ hκ4 hl.le) 3)).mul (smooth_exp_neg θ b).contDiffOn
  have hF0 : ∀ θ, ∀ y ∈ Ord x, 0 ≤ Fa κ l θ b a y := fun θ y hy =>
    mul_nonneg (hh_pos' hκ hκ4 hl hx hy).le (Real.exp_pos _).le
  have hRa := fun θ (hx : x ∈ Cfg a b) => contOn_Ra (ι := ι) hκ hκ4 hl θ hx
  have hhK : ∀ y ∈ Ord x, |hh κ l (y a / y b)| ≤ K * (y a / y b) ^ l := fun y hy => by
    have := Ord_ratio hx hy
    rw [hh, abs_mul, abs_of_nonneg (Real.rpow_nonneg this.1.le _), mul_comm]
    exact mul_le_mul_of_nonneg_right (hKb _ ⟨this.1.le, this.2.le⟩) (Real.rpow_nonneg this.1.le _)
  set c1 := Real.exp ((1 + δ) * (1 + δ / 2) * (κ * θ ^ 2) * t / 2) with hc1
  set θ' := (2 + δ) * θ with hθ'
  set C1 := Real.exp (θ' * x b) * Fa κ l θ' b a x with hC1
  set C2 := K ^ (1 + δ) * (x a / x b) ^ l' with hC2
  set c0 := Real.exp (-(θ * x b)) with hc0
  have hdom : ∀ σ : Ω → ℝ≥0, IsStoppingTime 𝓕 (fun ω => (σ ω : WithTop ℝ≥0)) → (∀ ω, σ ω ≤ t) →
      ∫⁻ ω, ENNReal.ofReal (|disc (drive κ B ω) x (Ra κ l θ a b) (Fa κ l θ b a) (σ ω)| ^ (1 + δ / 2)) ∂P ≤
        ENNReal.ofReal (c0 ^ (1 + δ / 2) * (c1 * (C1 + C2))) := by
    intro σ h1 h2
    have b1 := tf.toFrame.super' hκ hx0 (hFs θ') (hRa θ' hx) (hF0 θ') (gen_Fa hκ hκ4 hl θ' hx) h1 h2
    have b2 := moment_dom hδ tf.toFrame hx (fun σ h1 h2 => hmom tf.toFrame hx σ h1 h2)
      (m := fun _ _ => 0) (fun _ _ => le_rfl) hK hhK σ h1 h2
    have hm1 := (tf.toFrame.measurable_stop' hx0 (hFs θ').continuousOn (hRa θ' hx) h1 h2).ennreal_ofReal
    have hC10 : 0 ≤ C1 := mul_nonneg (Real.exp_pos _).le (hF0 _ _ (self_mem_Ord hx0))
    have hC20 : 0 ≤ C2 := mul_nonneg (Real.rpow_nonneg hK _) (Real.rpow_nonneg (ratio_mem hx).1.le _)
    have hc00 : 0 ≤ c0 ^ (1 + δ / 2) := Real.rpow_nonneg (Real.exp_pos _).le _
    calc _ ≤ ∫⁻ ω, ENNReal.ofReal (c0 ^ (1 + δ / 2) * c1) * (ENNReal.ofReal (Real.exp (θ' * x b)) *
          ENNReal.ofReal (disc (drive κ B ω) x (Ra κ l θ' a b) (Fa κ l θ' b a) (σ ω)) +
          ENNReal.ofReal (|disc (drive κ B ω) x (lamR (fun i j => (fun _ _ => (0 : ℝ)) i j +
            sg a b (pl κ l) i j)) (fun y => hh κ l (y a / y b)) (σ ω)| ^ (1 + δ))) ∂P := by
          refine lintegral_mono fun ω => ?_
          have h := tf.alive ω
          have ht := (σ ω).coe_nonneg
          have hM : 0 ≤ disc (drive κ B ω) x (lamR (sg a b (pl κ l))) (fun y => hh κ l (y a / y b)) (σ ω) :=
            mul_nonneg (Real.exp_pos _).le (hh_pos' hκ hκ4 hl hx (h.Xv_mem_Ord hx0 ht)).le
          simp only [zero_add]
          rw [h.disc_Fa hκ hκ4 hl θ hx ht, h.disc_Fa hκ hκ4 hl θ' hx ht]
          have hy := young_exp (w := Wh κ l a b x (drive κ B ω) (σ ω)) (θ := θ) hM hδ
            (NNReal.coe_le_coe.2 (h2 ω)) hκ.le
          generalize disc (drive κ B ω) x (lamR (sg a b (pl κ l))) (fun y => hh κ l (y a / y b)) (σ ω) = M at *
          generalize Wh κ l a b x (drive κ B ω) (σ ω) = w at *
          rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← ENNReal.ofReal_add (by positivity) (by positivity),
            ← ENNReal.ofReal_mul (mul_nonneg hc00 (Real.exp_pos _).le)]
          refine ENNReal.ofReal_le_ofReal ?_
          rw [abs_of_nonneg (by positivity), Real.mul_rpow (Real.exp_pos _).le (by positivity)]
          refine (mul_le_mul_of_nonneg_left hy hc00).trans (le_of_eq ?_)
          have e : Real.exp (θ' * x b) * Real.exp (-(θ' * x b)) = 1 := by rw [← Real.exp_add]; simp
          rw [abs_of_nonneg hM]
          linear_combination (-(c0 ^ (1 + δ / 2) * c1 *
            (M * Real.exp (θ' * w - κ * θ' ^ 2 * (σ ω) / 2)))) * e
      _ = ENNReal.ofReal (c0 ^ (1 + δ / 2) * c1) * (ENNReal.ofReal (Real.exp (θ' * x b)) *
          ∫⁻ ω, ENNReal.ofReal (disc (drive κ B ω) x (Ra κ l θ' a b) (Fa κ l θ' b a) (σ ω)) ∂P +
          ∫⁻ ω, ENNReal.ofReal (|disc (drive κ B ω) x (lamR (fun i j => (fun _ _ => (0 : ℝ)) i j +
            sg a b (pl κ l) i j)) (fun y => hh κ l (y a / y b)) (σ ω)| ^ (1 + δ)) ∂P) := by
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_add_left (hm1.const_mul _),
            lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      _ ≤ ENNReal.ofReal (c0 ^ (1 + δ / 2) * c1) * (ENNReal.ofReal (Real.exp (θ' * x b)) *
          ENNReal.ofReal (Fa κ l θ' b a x) + ENNReal.ofReal C2) := by gcongr
      _ = _ := by
          rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← ENNReal.ofReal_add hC10 hC20,
            ← ENNReal.ofReal_mul (mul_nonneg hc00 (Real.exp_pos _).le), mul_assoc]
  have hmart := tf.toFrame.mart' hκ hx0 (hFs θ) (hRa θ hx) (gen_Fa hκ hκ4 hl θ hx) (by linarith : 0 < δ / 2)
    hst hdom hA
  simp only [(tf.alive _).disc_Fa hκ hκ4 hl θ hx (NNReal.coe_nonneg _)] at hmart
  rw [integral_const_mul, integral_const_mul] at hmart
  exact mul_left_cancel₀ (Real.exp_pos _).ne' hmart

end IGBlueprint.Lib.ExtZhan
