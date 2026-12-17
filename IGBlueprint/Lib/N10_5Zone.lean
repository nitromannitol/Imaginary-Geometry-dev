import IGBlueprint.Lib.N10_5Surv

/-!
# Node 10.5, case (d): optional stopping for the group test on the zone

The localization of node 2.6 (`locStop` of the frozen coordinates) is redone on the region of the
group test `sRegion` with the gauge `sQ = D/Y` at level `q₀`. Up to the localizing time the
generator of the group test is nonpositive (`itoGen_sobs_le`), hence `E[F(σ)] ≤ F(0)`.

* `integral_norm_lamG_le_of`: the variation bound of node 2.6 at any time before the announcing
  time with the coordinates of norm at most `n`;
* `ssig`, `isStoppingTime_ssig`, `mem_keepSet_of_le_ssig`: the localizing time;
* `ae_itoGen_sobs_le`, `integral_sobs_le`: the drift and optional stopping;
* `tail_zone`: **the first exit from the zone `{D < q₀ Y}` with `G ≥ L`** has probability at most
  `F(0)/(q₀^p L^ε)`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N10_5

open N2_6

variable {nL nR : ℕ}

/-- The ratio `D/Y`, the gauge of the zone. -/
def sQ (A : SData nL nR) (z : Co nL nR × ℝ) : ℝ := sD A z / sY A z

theorem continuousOn_sQ (A : SData nL nR) : ContinuousOn (sQ A) (sRegion A) :=
  (contDiff_sD A (n := 0)).continuous.continuousOn.div
    (contDiff_sY A (n := 0)).continuous.continuousOn fun _ hz => hz.2.1.ne'

theorem compl_sRegion_nonempty (A : SData nL nR) : (sRegion A)ᶜ.Nonempty :=
  ⟨0, fun h => by
    have h1 := h.1
    simp [sD, sP, s0] at h1⟩

/-- **The group test is at least `(D/Y)^p G^ε`.** -/
theorem sobs_ge (A : SData nL nR) (hp : 0 ≤ A.p) (ha : 0 < A.a) (hx : 0 < A.x)
    {z : Co nL nR × ℝ} (hz : z ∈ sRegion A) : sQ A z ^ A.p * sG A z ^ A.ε ≤ sobs A z := by
  have hD := hz.1
  have hY := hz.2.1
  have hG := hz.2.2
  have hlog : -A.a * Real.log (sY A z) ≤ Real.log (sS A z) := by
    rw [← Real.log_rpow hY]
    refine Real.log_le_log (Real.rpow_pos_of_pos hY _) ?_
    unfold sS
    linarith [Real.rpow_pos_of_pos (mul_pos hx hG) (-A.a)]
  have e : sQ A z ^ A.p * sG A z ^ A.ε = Real.exp (A.p * Real.log (sD A z) +
      A.p / A.a * (-A.a * Real.log (sY A z)) + A.ε * Real.log (sG A z)) := by
    rw [sQ, Real.rpow_def_of_pos (div_pos hD hY), Real.rpow_def_of_pos hG, ← Real.exp_add,
      Real.log_div hD.ne' hY.ne']
    congr 1
    field_simp
    ring
  rw [e]
  unfold sobs
  refine Real.exp_le_exp.2 ?_
  have := mul_le_mul_of_nonneg_left hlog (div_nonneg hp ha.le)
  linarith

/-- **The group test is at most `(1 + x^{-a})^{p/a} (D/Y)^p G^ε`** where `Y ≤ G`. -/
theorem sobs_le (A : SData nL nR) (hp : 0 ≤ A.p) (ha : 0 < A.a) (hx : 0 < A.x)
    {z : Co nL nR × ℝ} (hz : z ∈ sRegion A) (hYG : sY A z ≤ sG A z) :
    sobs A z ≤ (1 + A.x ^ (-A.a)) ^ (A.p / A.a) * (sQ A z ^ A.p * sG A z ^ A.ε) := by
  have hD := hz.1
  have hY := hz.2.1
  have hG := hz.2.2
  have hx1 : 0 < 1 + A.x ^ (-A.a) := by linarith [Real.rpow_pos_of_pos hx (-A.a)]
  have hSle : sS A z ≤ sY A z ^ (-A.a) * (1 + A.x ^ (-A.a)) := by
    have h1 : (A.x * sG A z) ^ (-A.a) ≤ (A.x * sY A z) ^ (-A.a) :=
      Real.rpow_le_rpow_of_nonpos (mul_pos hx hY) (mul_le_mul_of_nonneg_left hYG hx.le)
        (by linarith)
    rw [Real.mul_rpow hx.le hY.le] at h1
    unfold sS
    nlinarith
  have hlog : Real.log (sS A z) ≤ -A.a * Real.log (sY A z) + Real.log (1 + A.x ^ (-A.a)) := by
    rw [← Real.log_rpow hY, ← Real.log_mul (Real.rpow_pos_of_pos hY _).ne' hx1.ne']
    exact Real.log_le_log (sS_pos A hx hz) hSle
  have e : (1 + A.x ^ (-A.a)) ^ (A.p / A.a) * (sQ A z ^ A.p * sG A z ^ A.ε) =
      Real.exp (A.p * Real.log (sD A z) + A.p / A.a * (-A.a * Real.log (sY A z) +
        Real.log (1 + A.x ^ (-A.a))) + A.ε * Real.log (sG A z)) := by
    rw [sQ, Real.rpow_def_of_pos hx1, Real.rpow_def_of_pos (div_pos hD hY),
      Real.rpow_def_of_pos hG, ← Real.exp_add, ← Real.exp_add, Real.log_div hD.ne' hY.ne']
    congr 1
    field_simp
    ring
  rw [e]
  unfold sobs
  refine Real.exp_le_exp.2 ?_
  have := mul_le_mul_of_nonneg_left hlog (div_nonneg hp ha.le)
  linarith

theorem measurable_sobs (A : SData nL nR) : Measurable (sobs A) := by
  have hD : Measurable (sD A) := (contDiff_sD A (n := 0)).continuous.measurable
  have hY : Measurable (sY A) := (contDiff_sY A (n := 0)).continuous.measurable
  have hG : Measurable (sG A) := (contDiff_sG A (n := 0)).continuous.measurable
  have hS : Measurable (sS A) :=
    (hY.pow_const _).add ((measurable_const.mul hG).pow_const _)
  unfold sobs
  exact Real.measurable_exp.comp
    (((measurable_const.mul (Real.measurable_log.comp hD)).add
      (measurable_const.mul (Real.measurable_log.comp hS))).add
      (measurable_const.mul (Real.measurable_log.comp hG)))

/-- The parameters of the group test are small enough (the hypotheses of `itoGen_sobs_le`). -/
structure SOk (A : SData nL nR) (ρL : Fin nL → ℝ) (ρR : Fin nR → ℝ) (q0 m : ℝ) : Prop where
  q_pos : 0 < A.q
  q_le : A.q ≤ 4
  p_pos : 0 < A.p
  a_pos : 0 < A.a
  a_le : A.a ≤ 1
  x_pos : 0 < A.x
  ε_nn : 0 ≤ A.ε
  m_pos : 0 < m
  m_le : m ≤ 2
  m_le_r : m ≤ 2 + ∑ i, ρR i
  q0_nn : 0 ≤ q0
  q0_le : q0 ≤ 1 / 2
  hA : 16 * ((∑ i, |ρR i|) * q0) ≤ m
  hp : 16 * A.p ≤ m
  ha : 16 * A.a ≤ m
  hη : 16 * (((∑ j, |ρL j|) + 2) * A.x ^ A.a) ≤ m
  hε : 16 * A.ε ≤ A.p * m

variable {Ω : Type*} {S : Proc Ω nL nR} {G : Set Ω} {T : ℕ → Ω → ℝ≥0}

/-- **The variation bound** of node 2.6 at a time before the announcing time at which the
coordinates have norm at most `n`. -/
theorem integral_norm_lamG_le_of (hG : ∀ ω ∈ G, S.Good T ω) {m n : ℕ} {σ : ℝ≥0} {ω : Ω}
    (hσT : σ ≤ T m ω) (hn : ‖((S.Lam G (T m) σ ω, S.Bg G σ ω) : Co nL nR × ℝ)‖ ≤ n) :
    ∫ s in (0 : ℝ)..σ, ‖S.lamG G s ω‖ ≤
      ∑ j, (1 + |S.ρL j| / 2) * (|S.xL j| + n) + ∑ i, (1 + |S.ρR i| / 2) * (|S.xR i| + n) := by
  have hRHS : 0 ≤ ∑ j, (1 + |S.ρL j| / 2) * (|S.xL j| + n) +
      ∑ i, (1 + |S.ρR i| / 2) * (|S.xR i| + n) :=
    add_nonneg (Finset.sum_nonneg fun j _ => by positivity)
      (Finset.sum_nonneg fun i _ => by positivity)
  by_cases hω : ω ∈ G
  swap
  · simp only [Proc.lamG, hω, ↓reduceIte, norm_zero, intervalIntegral.integral_zero]
    exact hRHS
  obtain ⟨hp, hBc, hTm⟩ := hG ω hω
  have hpc := hp
  have hσζ : (σ : ℝ≥0∞) < S.ζ ω := lt_of_le_of_lt (ENNReal.coe_le_coe.2 hσT) (hTm m)
  have hsζ : ∀ s ∈ Icc (0 : ℝ) σ, (s.toNNReal : ℝ≥0∞) < S.ζ ω := fun s hs =>
    lt_of_le_of_lt (ENNReal.coe_le_coe.2 (Real.toNNReal_le_iff_le_coe.2 hs.2)) hσζ
  obtain ⟨-, -, -, -, -, -, -, hLw, hwR, -, hintL, hintR, -, hvLeq, hvReq, -⟩ := hp
  have hLσ : S.Lam G (T m) σ ω = S.cof σ ω := Proc.Lam_of_le hω hσT
  have hnorm := hn
  rw [hLσ] at hnorm
  have hVLσ : ∀ j, |S.VL j σ ω| ≤ n := fun j => by
    have h1 : |S.VL j σ ω| ≤ ‖((S.cof σ ω, S.Bg G σ ω) : Co nL nR × ℝ)‖ :=
      calc |S.VL j σ ω| = ‖(S.cof σ ω).2.1 j‖ := (Real.norm_eq_abs _).symm
        _ ≤ ‖(S.cof σ ω).2.1‖ := norm_le_pi_norm _ j
        _ ≤ ‖(S.cof σ ω).2‖ := norm_fst_le _
        _ ≤ ‖S.cof σ ω‖ := norm_snd_le _
        _ ≤ ‖((S.cof σ ω, S.Bg G σ ω) : Co nL nR × ℝ)‖ :=
          norm_fst_le ((S.cof σ ω, S.Bg G σ ω) : Co nL nR × ℝ)
    linarith
  have hVRσ : ∀ i, |S.VR i σ ω| ≤ n := fun i => by
    have h1 : |S.VR i σ ω| ≤ ‖((S.cof σ ω, S.Bg G σ ω) : Co nL nR × ℝ)‖ :=
      calc |S.VR i σ ω| = ‖(S.cof σ ω).2.2 i‖ := (Real.norm_eq_abs _).symm
        _ ≤ ‖(S.cof σ ω).2.2‖ := norm_le_pi_norm _ i
        _ ≤ ‖(S.cof σ ω).2‖ := norm_snd_le _
        _ ≤ ‖S.cof σ ω‖ := norm_snd_le _
        _ ≤ ‖((S.cof σ ω, S.Bg G σ ω) : Co nL nR × ℝ)‖ :=
          norm_fst_le ((S.cof σ ω, S.Bg G σ ω) : Co nL nR × ℝ)
    linarith
  have iL : ∀ j, IntervalIntegrable
      (fun s : ℝ => 2 / (S.VL j s.toNNReal ω - S.W s.toNNReal ω)) volume 0 σ := fun j => by
    simpa only [Proc.two_div_eq] using (hintL σ hσζ j).const_mul (-2)
  have iR : ∀ i, IntervalIntegrable
      (fun s : ℝ => 2 / (S.VR i s.toNNReal ω - S.W s.toNNReal ω)) volume 0 σ := fun i => by
    simpa only [Proc.two_div_eq] using (hintR σ hσζ i).const_mul (-2)
  have IL : ∀ j, ∫ s in (0 : ℝ)..σ, |2 / (S.VL j s.toNNReal ω - S.W s.toNNReal ω)| ≤
      |S.xL j| + n := fun j => by
    have hcong : ∫ s in (0 : ℝ)..σ, |2 / (S.VL j s.toNNReal ω - S.W s.toNNReal ω)| =
        ∫ s in (0 : ℝ)..σ, -(2 / (S.VL j s.toNNReal ω - S.W s.toNNReal ω)) := by
      refine intervalIntegral.integral_congr fun s hs => ?_
      rw [uIcc_of_le σ.coe_nonneg] at hs
      have h : S.VL j s.toNNReal ω ≤ S.W s.toNNReal ω := hLw _ (hsζ s hs) j
      have hneg : 2 / (S.VL j s.toNNReal ω - S.W s.toNNReal ω) ≤ 0 := by
        rw [← neg_sub, div_neg]
        exact neg_nonpos.2 (div_nonneg zero_le_two (sub_nonneg.2 h))
      exact abs_of_nonpos hneg
    rw [hcong, intervalIntegral.integral_neg]
    have he : S.VL j σ ω = S.xL j +
        ∫ s in (0 : ℝ)..σ, 2 / (S.VL j s.toNNReal ω - S.W s.toNNReal ω) := hvLeq σ hσζ j
    linarith [abs_le.1 (hVLσ j), le_abs_self (S.xL j)]
  have IR : ∀ i, ∫ s in (0 : ℝ)..σ, |2 / (S.VR i s.toNNReal ω - S.W s.toNNReal ω)| ≤
      |S.xR i| + n := fun i => by
    have hcong : ∫ s in (0 : ℝ)..σ, |2 / (S.VR i s.toNNReal ω - S.W s.toNNReal ω)| =
        ∫ s in (0 : ℝ)..σ, 2 / (S.VR i s.toNNReal ω - S.W s.toNNReal ω) := by
      refine intervalIntegral.integral_congr fun s hs => ?_
      rw [uIcc_of_le σ.coe_nonneg] at hs
      have h : S.W s.toNNReal ω ≤ S.VR i s.toNNReal ω := hwR _ (hsζ s hs) i
      exact abs_of_nonneg (div_nonneg zero_le_two (sub_nonneg.2 h))
    rw [hcong]
    have he : S.VR i σ ω = S.xR i +
        ∫ s in (0 : ℝ)..σ, 2 / (S.VR i s.toNNReal ω - S.W s.toNNReal ω) := hvReq σ hσζ i
    linarith [abs_le.1 (hVRσ i), neg_abs_le (S.xR i)]
  have hgL : IntervalIntegrable (fun s : ℝ => ∑ j, (1 + |S.ρL j| / 2) *
      |2 / (S.VL j s.toNNReal ω - S.W s.toNNReal ω)|) volume 0 σ := by
    have h := IntervalIntegrable.sum Finset.univ
      (fun j _ => ((iL j).abs).const_mul (1 + |S.ρL j| / 2))
    rw [Finset.sum_fn] at h
    exact h
  have hgR : IntervalIntegrable (fun s : ℝ => ∑ i, (1 + |S.ρR i| / 2) *
      |2 / (S.VR i s.toNNReal ω - S.W s.toNNReal ω)|) volume 0 σ := by
    have h := IntervalIntegrable.sum Finset.univ
      (fun i _ => ((iR i).abs).const_mul (1 + |S.ρR i| / 2))
    rw [Finset.sum_fn] at h
    exact h
  have hpt : ∀ s ∈ Icc (0 : ℝ) σ, ‖S.lamc s ω‖ ≤
      (∑ j, (1 + |S.ρL j| / 2) * |2 / (S.VL j s.toNNReal ω - S.W s.toNNReal ω)|) +
      ∑ i, (1 + |S.ρR i| / 2) * |2 / (S.VR i s.toNNReal ω - S.W s.toNNReal ω)| := by
    intro s _
    have h1 := norm_co_le (S.lamc s ω)
    have h2 : |(S.lamc s ω).1| ≤
        ∑ j, |S.ρL j / (S.W s.toNNReal ω - S.VL j s.toNNReal ω)| +
        ∑ i, |S.ρR i / (S.W s.toNNReal ω - S.VR i s.toNNReal ω)| :=
      (abs_add_le _ _).trans (add_le_add (Finset.abs_sum_le_sum_abs _ _)
        (Finset.abs_sum_le_sum_abs _ _))
    have eL : ∑ j, (1 + |S.ρL j| / 2) * |2 / (S.VL j s.toNNReal ω - S.W s.toNNReal ω)| =
        ∑ j, |S.ρL j / (S.W s.toNNReal ω - S.VL j s.toNNReal ω)| +
        ∑ j, |(S.lamc s ω).2.1 j| := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hv : (S.lamc s ω).2.1 j = 2 / (S.VL j s.toNNReal ω - S.W s.toNNReal ω) := rfl
      rw [hv, abs_ratio (S.ρL j) (S.W s.toNNReal ω) (S.VL j s.toNNReal ω)]
      ring
    have eR : ∑ i, (1 + |S.ρR i| / 2) * |2 / (S.VR i s.toNNReal ω - S.W s.toNNReal ω)| =
        ∑ i, |S.ρR i / (S.W s.toNNReal ω - S.VR i s.toNNReal ω)| +
        ∑ i, |(S.lamc s ω).2.2 i| := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hv : (S.lamc s ω).2.2 i = 2 / (S.VR i s.toNNReal ω - S.W s.toNNReal ω) := rfl
      rw [hv, abs_ratio (S.ρR i) (S.W s.toNNReal ω) (S.VR i s.toNNReal ω)]
      ring
    rw [eL, eR]
    linarith
  simp only [Proc.lamG, hω, ↓reduceIte]
  calc ∫ s in (0 : ℝ)..σ, ‖S.lamc s ω‖
      ≤ ∫ s in (0 : ℝ)..σ,
          ((∑ j, (1 + |S.ρL j| / 2) * |2 / (S.VL j s.toNNReal ω - S.W s.toNNReal ω)|) +
          ∑ i, (1 + |S.ρR i| / 2) * |2 / (S.VR i s.toNNReal ω - S.W s.toNNReal ω)|) :=
        intervalIntegral.integral_mono_on σ.coe_nonneg (Proc.intervalIntegrable_lamc hpc hσζ).norm
          (hgL.add hgR) hpt
    _ = (∑ j, (1 + |S.ρL j| / 2) *
          (∫ s in (0 : ℝ)..σ, |2 / (S.VL j s.toNNReal ω - S.W s.toNNReal ω)|)) +
        ∑ i, (1 + |S.ρR i| / 2) *
          (∫ s in (0 : ℝ)..σ, |2 / (S.VR i s.toNNReal ω - S.W s.toNNReal ω)|) := by
        rw [intervalIntegral.integral_add hgL hgR,
          intervalIntegral.integral_finsetSum fun j _ => ((iL j).abs).const_mul _,
          intervalIntegral.integral_finsetSum fun i _ => ((iR i).abs).const_mul _]
        simp only [intervalIntegral.integral_const_mul]
    _ ≤ ∑ j, (1 + |S.ρL j| / 2) * (|S.xL j| + n) + ∑ i, (1 + |S.ρR i| / 2) * (|S.xR i| + n) :=
        add_le_add
          (Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (IL j)
            (by positivity : (0 : ℝ) ≤ 1 + |S.ρL j| / 2))
          (Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (IR i)
            (by positivity : (0 : ℝ) ≤ 1 + |S.ρR i| / 2))

/-! ### The localizing time -/

/-- The localizing time of the zone at level `n` (keep set and announcing time). -/
def ssig (A : SData nL nR) (S : Proc Ω nL nR) (G : Set Ω) (T : ℕ → Ω → ℝ≥0) (q0 : ℝ) (n : ℕ)
    (ω : Ω) : ℝ≥0 :=
  min (InteractingSLE.Zhan.locStop G (S.Lam G (T n)) (S.Bg G) (sRegion A) (sQ A) q0 n ω) (T n ω)

/-- The coordinates at the localizing time. -/
def sZ (A : SData nL nR) (S : Proc Ω nL nR) (G : Set Ω) (T : ℕ → Ω → ℝ≥0) (q0 : ℝ) (n : ℕ)
    (ω : Ω) : Co nL nR × ℝ :=
  (S.Lam G (T n) (ssig A S G T q0 n ω) ω, S.Bg G (ssig A S G T q0 n ω) ω)

variable {A : SData nL nR} {q0 : ℝ} {n : ℕ}

theorem ssig_le_T (ω : Ω) : ssig A S G T q0 n ω ≤ T n ω := min_le_right _ _

theorem ssig_le_n (ω : Ω) : ssig A S G T q0 n ω ≤ n :=
  (min_le_left _ _).trans (InteractingSLE.Zhan.locStop_le ω)

theorem isStoppingTime_ssig {mΩ : MeasurableSpace Ω} {P : Measure Ω} {𝓖 : Filtration ℝ≥0 mΩ}
    (hB : InteractingSLE.IsFilteredBrownianReal 𝓖 (S.Bg G) P)
    (hG : ∀ ω ∈ G, S.Good T ω) (hGm : MeasurableSet[𝓖 0] G)
    (hΛm : ∀ t, Measurable[𝓖 t] (S.Lam G (T n) t))
    (hT : IsStoppingTime 𝓖 fun ω => (T n ω : WithTop ℝ≥0)) :
    IsStoppingTime 𝓖 fun ω => (ssig A S G T q0 n ω : WithTop ℝ≥0) := by
  have hloc := InteractingSLE.Zhan.isStoppingTime_locStop (L := q0) (n := n) hB
    (Proc.continuous_Bg hG) (continuousOn_sQ A) hΛm (Proc.continuous_Lam hG n) hGm
  simp only [ssig, WithTop.coe_min]
  exact hloc.min hT

theorem mem_keepSet_of_le_ssig (hq : 0 < S.q) (hG : ∀ ω ∈ G, S.Good T ω)
    (hX0 : S.z0 ∉ InteractingSLE.Zhan.exitSet (sRegion A) (sQ A) q0 n)
    {ω : Ω} {t : ℝ≥0} (ht : t ≤ ssig A S G T q0 n ω) :
    (S.Lam G (T n) t ω, S.Bg G t ω) ∈ InteractingSLE.Zhan.keepSet (sRegion A) (sQ A) q0 n :=
  InteractingSLE.Zhan.pathX_mem_keepSet (Proc.continuous_Bg hG) (continuousOn_sQ A)
    (Proc.continuous_Lam hG n) (Proc.Lam_zero hq hG n) (Proc.Bg_zero hq hG) hX0
    (ht.trans (min_le_left _ _))

/-! ### The drift and optional stopping -/

/-- **The generator of the group test is nonpositive** for almost every time up to `ssig`. -/
theorem ae_itoGen_sobs_le {m : ℝ} (hok : SOk A S.ρL S.ρR q0 m) (hq : 0 < S.q)
    (hG : ∀ ω ∈ G, S.Good T ω)
    (hX0 : S.z0 ∉ InteractingSLE.Zhan.exitSet (sRegion A) (sQ A) q0 n) (hAq : A.q = S.q)
    (hiP : ∀ i, i ≤ A.iP) (hi0 : ∀ i, A.i0 ≤ i) (hjM : ∀ j, A.jM ≤ j) (ω : Ω) :
    ∀ᵐ s ∂(volume.restrict (Icc (0 : ℝ) (ssig A S G T q0 n ω))),
      InteractingSLE.Ito.itoGen (sobs A) (S.Lam G (T n) s.toNNReal ω, S.Bg G s.toNNReal ω)
        (S.lamG G s ω) ≤ 0 := by
  by_cases hω : ω ∈ G
  swap
  · have h0 : ssig A S G T q0 n ω = 0 := by
      simp only [ssig, InteractingSLE.Zhan.locStop, hω, ↓reduceIte]
      exact min_eq_left zero_le
    rw [h0]
    have h0' : volume (Icc (0 : ℝ) ((0 : ℝ≥0) : ℝ)) = 0 := by simp
    refine (ae_restrict_iff' measurableSet_Icc).2 ?_
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 h0'] with s hs h
    exact absurd h hs
  obtain ⟨hpath, -, hTm⟩ := hG ω hω
  obtain ⟨-, -, -, -, -, -, hanti, hLw, hwR, hmono, -, -, -, -, -, hcolL, hcolR, -⟩ := hpath
  have hnull : ∀ᵐ s : ℝ ∂volume, 0 ≤ s → (s.toNNReal : ℝ≥0∞) < S.ζ ω →
      (∀ j, S.W s.toNNReal ω ≠ S.VL j s.toNNReal ω) ∧
        ∀ i, S.W s.toNNReal ω ≠ S.VR i s.toNNReal ω := by
    have hL : ∀ j, ∀ᵐ s : ℝ ∂volume, 0 ≤ s → (s.toNNReal : ℝ≥0∞) < S.ζ ω →
        S.W s.toNNReal ω ≠ S.VL j s.toNNReal ω := fun j => by
      rw [ae_iff]
      refine measure_mono_null (fun s hs => ?_) (hcolL j)
      simp only [mem_ofPred_eq, not_forall, not_not] at hs
      obtain ⟨h0, hζ, he⟩ := hs
      exact ⟨h0, hζ, he⟩
    have hR : ∀ i, ∀ᵐ s : ℝ ∂volume, 0 ≤ s → (s.toNNReal : ℝ≥0∞) < S.ζ ω →
        S.W s.toNNReal ω ≠ S.VR i s.toNNReal ω := fun i => by
      rw [ae_iff]
      refine measure_mono_null (fun s hs => ?_) (hcolR i)
      simp only [mem_ofPred_eq, not_forall, not_not] at hs
      obtain ⟨h0, hζ, he⟩ := hs
      exact ⟨h0, hζ, he⟩
    filter_upwards [ae_all_iff.2 hL, ae_all_iff.2 hR] with s h1 h2 h0 hζ
    exact ⟨fun j => h1 j h0 hζ, fun i => h2 i h0 hζ⟩
  refine (ae_restrict_iff' measurableSet_Icc).2 ?_
  filter_upwards [hnull] with s hs hsI
  set t := s.toNNReal with htdef
  have hts : t ≤ ssig A S G T q0 n ω := Real.toNNReal_le_iff_le_coe.2 hsI.2
  have htT : t ≤ T n ω := hts.trans (ssig_le_T ω)
  have htζ : (t : ℝ≥0∞) < S.ζ ω := lt_of_le_of_lt (ENNReal.coe_le_coe.2 htT) (hTm n)
  have hs' := hs hsI.1 htζ
  have hkeep := mem_keepSet_of_le_ssig hq hG hX0 hts
  set z : Co nL nR × ℝ := (S.Lam G (T n) t ω, S.Bg G t ω) with hzdef
  have hU : z ∈ sRegion A := InteractingSLE.Zhan.mem_of_one_div_le_infDist hkeep.1
  have hWz : sW A z = S.W t ω := by
    rw [hzdef, Proc.Lam_of_le hω htT]
    simp only [sW, Proc.cof, Proc.Bg, hω, ↓reduceIte, hAq, sub_add_cancel]
  have eR : ∀ i, z.1.2.2 i = S.VR i t ω := fun i => by
    rw [hzdef, Proc.Lam_of_le hω htT]; rfl
  have eL : ∀ j, z.1.2.1 j = S.VL j t ω := fun j => by
    rw [hzdef, Proc.Lam_of_le hω htT]; rfl
  have hlam : S.lamG G s ω = sdens A S.ρL S.ρR z := by
    simp only [Proc.lamG, hω, ↓reduceIte, sdens, Proc.lamc]
    simp only [← htdef, hWz, eR, eL]
  rw [hlam]
  refine itoGen_sobs_le A S.ρL S.ρR (hAq ▸ hq) hok.q_le hok.p_pos hok.a_pos hok.a_le hok.x_pos
    hok.ε_nn hok.m_pos hok.m_le hok.m_le_r hok.q0_nn hok.q0_le hok.hA hok.hp hok.ha hok.hη hok.hε
    hU (fun i => ?_) ?_ (fun j => ?_) ?_ ?_
  · simp only [s0, sP, eR]
    exact ⟨hmono t htζ (hi0 i), hmono t htζ (hiP i)⟩
  · simp only [s0, hWz, eR]
    exact lt_of_le_of_ne (hwR t htζ A.i0) (hs'.2 A.i0)
  · simp only [sM, eL]
    exact hanti t htζ (hjM j)
  · simp only [sM, hWz, eL]
    exact lt_of_le_of_ne (hLw t htζ A.jM) (Ne.symm (hs'.1 A.jM))
  · have h := hkeep.2.2
    simp only [sQ] at h
    exact (div_le_iff₀ hU.2.1).1 h

theorem measurable_sZ (hG : ∀ ω ∈ G, S.Good T ω) {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {𝓖 : Filtration ℝ≥0 mΩ} (hGm : MeasurableSet[𝓖 0] G)
    (hW : InteractingSLE.AdaptedBefore 𝓖 S.ζ S.W)
    (hVL : ∀ j, InteractingSLE.AdaptedBefore 𝓖 S.ζ (S.VL j))
    (hVR : ∀ i, InteractingSLE.AdaptedBefore 𝓖 S.ζ (S.VR i))
    (hBm : ∀ t, Measurable[𝓖 t] (S.B t))
    (hBg : InteractingSLE.IsFilteredBrownianReal 𝓖 (S.Bg G) P)
    (hT : ∀ m, IsStoppingTime 𝓖 fun ω => (T m ω : WithTop ℝ≥0)) :
    Measurable (sZ A S G T q0 n) := by
  have hΛm : ∀ t, Measurable[𝓖 t] (S.Lam G (T n) t) :=
    Proc.measurable_Lam hW hVL hVR hBm hGm hG (hT n)
  have hBgm : ∀ t, Measurable[𝓖 t] (S.Bg G t) := fun t => hBg.2.1 t
  have hσ : IsStoppingTime 𝓖 fun ω => (ssig A S G T q0 n ω : WithTop ℝ≥0) :=
    isStoppingTime_ssig hBg hG hGm hΛm (hT n)
  have hK : ∀ s, Measurable[𝓖 s] fun ω => ((S.Lam G (T n) s ω, S.Bg G s ω) : Co nL nR × ℝ) :=
    fun s => (hΛm s).prodMk (hBgm s)
  have h := InteractingSLE.Ito.measurable_stopped_of_agree
    (X := fun s ω => ((S.Lam G (T n) s ω, S.Bg G s ω) : Co nL nR × ℝ)) hσ hK MeasurableSet.univ 0
    (fun _ _ _ _ => rfl)
    (fun ω _ => ((Proc.continuous_Lam hG n ω).prodMk (Proc.continuous_Bg hG ω)).continuousOn) n
  convert h.mono (𝓖.le n) le_rfl using 1
  funext ω
  simp only [sZ, mem_univ, ↓reduceIte, min_eq_right (ssig_le_n ω)]

/-- **Optional stopping for the group test.** -/
theorem integral_sobs_le {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {𝓖 : Filtration ℝ≥0 mΩ} {m : ℝ} (hok : SOk A S.ρL S.ρR q0 m)
    (hq : 0 < S.q) (hG : ∀ ω ∈ G, S.Good T ω) (hGm : MeasurableSet[𝓖 0] G)
    (hW : InteractingSLE.AdaptedBefore 𝓖 S.ζ S.W)
    (hVL : ∀ j, InteractingSLE.AdaptedBefore 𝓖 S.ζ (S.VL j))
    (hVR : ∀ i, InteractingSLE.AdaptedBefore 𝓖 S.ζ (S.VR i))
    (hBm : ∀ t, Measurable[𝓖 t] (S.B t))
    (hBg : InteractingSLE.IsFilteredBrownianReal 𝓖 (S.Bg G) P)
    (hT : ∀ m, IsStoppingTime 𝓖 fun ω => (T m ω : WithTop ℝ≥0))
    (hX0 : S.z0 ∉ InteractingSLE.Zhan.exitSet (sRegion A) (sQ A) q0 n) (hAq : A.q = S.q)
    (hiP : ∀ i, i ≤ A.iP) (hi0 : ∀ i, A.i0 ≤ i) (hjM : ∀ j, A.jM ≤ j) :
    Integrable (fun ω => sobs A (sZ A S G T q0 n ω)) P ∧
      ∫ ω, sobs A (sZ A S G T q0 n ω) ∂P ≤ sobs A S.z0 := by
  have hΛm : ∀ t, Measurable[𝓖 t] (S.Lam G (T n) t) :=
    Proc.measurable_Lam hW hVL hVR hBm hGm hG (hT n)
  have hσ : IsStoppingTime 𝓖 fun ω => (ssig A S G T q0 n ω : WithTop ℝ≥0) :=
    isStoppingTime_ssig hBg hG hGm hΛm (hT n)
  have hZm : Measurable (sZ A S G T q0 n) :=
    measurable_sZ hG hGm hW hVL hVR hBm hBg hT
  have hwm : Measurable fun ω => sobs A (sZ A S G T q0 n ω) := (measurable_sobs A).comp hZm
  have hcd : ContDiffOn ℝ 3 (sobs A) (sRegion A) := fun z hz =>
    (contDiffAt_sobs A hok.x_pos hz).contDiffWithinAt
  have hnorm : ∀ ω, ‖((S.Lam G (T n) (ssig A S G T q0 n ω) ω,
      S.Bg G (ssig A S G T q0 n ω) ω) : Co nL nR × ℝ)‖ ≤ n := fun ω =>
    (mem_keepSet_of_le_ssig hq hG hX0 (ω := ω) le_rfl).2.1
  have hOS := integral_stopped_le_of_drift (P := P) (𝓖 := 𝓖) (B := S.Bg G) (U := sRegion A)
    (Φ := sobs A) (Kc := InteractingSLE.Zhan.keepSet (sRegion A) (sQ A) q0 n)
    (σ := fun ω => ssig A S G T q0 n ω) (N := (n : ℝ≥0)) (Λ := S.Lam G (T n)) (lam := S.lamG G)
    (z₀ := S.z0)
    hBg (Proc.continuous_Bg hG) (isOpen_sRegion A) hcd
    (InteractingSLE.Zhan.isCompact_keepSet (continuousOn_sQ A))
    InteractingSLE.Zhan.keepSet_subset hσ (fun ω => ssig_le_n ω)
    (Proc.measurable_Lam_stopped hG hσ n hΛm)
    (fun ω => Proc.intervalIntegrable_lamG hG n ω (ssig_le_T ω))
    (fun ω t ht => Proc.Lam_eq hq hG n ω t (ht.trans (ssig_le_T ω)))
    (fun ω => integral_norm_lamG_le_of hG (ssig_le_T ω) (hnorm ω))
    (fun ω t ht => mem_keepSet_of_le_ssig hq hG hX0 ht)
    (fun ω => Prod.ext (Proc.Lam_zero hq hG n ω) (Proc.Bg_zero hq hG ω))
    (ae_itoGen_sobs_le hok hq hG hX0 hAq hiP hi0 hjM)
    hwm
  obtain ⟨Cb, hCb⟩ := (InteractingSLE.Zhan.isCompact_keepSet (L := q0) (n := n)
    (continuousOn_sQ A)).exists_bound_of_continuousOn
    (hcd.continuousOn.mono InteractingSLE.Zhan.keepSet_subset)
  exact ⟨Integrable.of_bound hwm.aestronglyMeasurable Cb (Eventually.of_forall fun ω =>
    hCb _ (mem_keepSet_of_le_ssig hq hG hX0 (ω := ω) le_rfl)), hOS⟩

/-! ### The tail at the first exit from the zone -/

/-- The coordinates of a process at a time. -/
def sat (S : Proc Ω nL nR) (t : ℝ≥0) (ω : Ω) : Co nL nR × ℝ := (S.cof t ω, S.B t ω)

/-- **The first exit from the zone `{D < q₀ Y}` with `G ≥ L`.** For an evolution starting inside
the zone, the probability that the coordinates stay in the region of the test, with `D/Y < q₀`
before some time `t` before the lifetime, reach `D/Y ≥ q₀` at `t`, and have `G ≥ L` there, is at
most `F(0)/(q₀^p L^ε)`. -/
theorem tail_zone {Ω : Type} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 mΩ} (S : Proc Ω nL nR)
    (hE : InteractingSLE.IsIntegratedSLEEvolution S.q S.xL S.xR S.ρL S.ρR P F S.W S.VL S.VR
      S.B S.ζ)
    (hthr : ¬ InteractingSLE.ForceWord.ThresholdCondition S.ρL S.ρR 0 S.xL S.xR)
    (A : SData nL nR) {q0 m L : ℝ} (hok : SOk A S.ρL S.ρR q0 m) (hAq : A.q = S.q)
    (hiP : ∀ i, i ≤ A.iP) (hi0 : ∀ i, A.i0 ≤ i) (hjM : ∀ j, A.jM ≤ j)
    (hz0 : S.z0 ∈ sRegion A) (hQ0 : sQ A S.z0 < q0) (hL : 0 < L) :
    P {ω | ∃ t : ℝ≥0, (t : ℝ≥0∞) < S.ζ ω ∧ (∀ s ≤ t, sat S s ω ∈ sRegion A) ∧
        (∀ s < t, sQ A (sat S s ω) < q0) ∧ q0 ≤ sQ A (sat S t ω) ∧ L ≤ sG A (sat S t ω)} ≤
      ENNReal.ofReal (sobs A S.z0 / (q0 ^ A.p * L ^ A.ε)) := by
  have hq : 0 < S.q := hAq ▸ hok.q_pos
  have hX := InteractingSLE.Coupling.isMeasurableKilledDriving_of_adaptedBefore hE.2.1 hE.2.2.1
    hE.2.2.2.1
  obtain ⟨T, ⟨hTs, hTm, hTlt, hTex⟩, -⟩ :=
    hE.exists_isAnnouncingSeq_drivingFiltration hq hthr hX
  have hTG : ∀ m, IsStoppingTime (InteractingSLE.usualAugmentation F P)
      fun ω => (T m ω : WithTop ℝ≥0) := fun m =>
    InteractingSLE.Ito.isStoppingTime_usualAugmentation_of_drivingFiltration hE hX (hTs m)
  have hgood : ∀ᵐ ω ∂P, S.Good T ω ∧
      ∀ t : ℝ≥0, (t : ℝ≥0∞) < S.ζ ω → ∃ k, t ≤ T k ω := by
    filter_upwards [hE.2.2.2.2, hE.1.1.cont, ae_all_iff.2 hTlt, hTex] with ω h1 h2 h3 h4
    exact ⟨⟨h1, h2, h3⟩, h4⟩
  obtain ⟨G, hGmeas, hGae, hGgood⟩ := OnGood.exists_good hgood
  have hG : ∀ ω ∈ G, S.Good T ω := fun ω hω => (hGgood ω hω).1
  have hGc : P Gᶜ = 0 := ae_iff.1 hGae
  have hGm0 : MeasurableSet[InteractingSLE.usualAugmentation F P 0] G := by
    have h := InteractingSLE.Ito.measurableSet_usualAugmentation_of_null (𝓕 := F) hGmeas.compl
      hGc 0
    simpa only [compl_compl] using h.compl
  have hBA := InteractingSLE.Ito.isFilteredBrownianReal_usualAugmentation hE.1
  have hBg : InteractingSLE.IsFilteredBrownianReal (InteractingSLE.usualAugmentation F P)
      (S.Bg G) P := by
    have h := (InteractingSLE.Ito.isFilteredBrownianReal_modify hBA hGmeas hGc
      (fun ω hω => (hG ω hω).2.1)).1
    rw [InteractingSLE.Ito.nullAugmented_usualAugmentation] at h
    exact h
  have hle := InteractingSLE.Ito.le_usualAugmentation F P
  have hWA : InteractingSLE.AdaptedBefore (InteractingSLE.usualAugmentation F P) S.ζ S.W :=
    InteractingSLE.Ito.adaptedBefore_mono hle hE.2.1
  have hVLA : ∀ j, InteractingSLE.AdaptedBefore (InteractingSLE.usualAugmentation F P) S.ζ
      (S.VL j) := fun j => InteractingSLE.Ito.adaptedBefore_mono hle (hE.2.2.1 j)
  have hVRA : ∀ i, InteractingSLE.AdaptedBefore (InteractingSLE.usualAugmentation F P) S.ζ
      (S.VR i) := fun i => InteractingSLE.Ito.adaptedBefore_mono hle (hE.2.2.2.1 i)
  have hBm : ∀ t, Measurable[InteractingSLE.usualAugmentation F P t] (S.B t) :=
    fun t => hBA.2.1 t
  -- the levels at which the start is kept
  obtain ⟨k0, hk0⟩ := eventually_atTop.1
    (eventually_notMem_exitSet (isOpen_sRegion A) (compl_sRegion_nonempty A) hz0 hQ0)
  set f : ℕ → Ω → ℝ := fun k ω => sobs A (sZ A S G T q0 k ω) with hf
  have hfm : ∀ k, Measurable (f k) := fun k => (measurable_sobs A).comp
    (measurable_sZ hG hGm0 hWA hVLA hVRA hBm hBg hTG)
  have hmom : ∀ k, k0 ≤ k → ∫⁻ ω, ENNReal.ofReal (f k ω) ∂P ≤ ENNReal.ofReal (sobs A S.z0) := by
    intro k hk
    obtain ⟨hint, hle'⟩ := integral_sobs_le (n := k) hok hq hG hGm0 hWA hVLA hVRA hBm hBg hTG
      (hk0 k hk) hAq hiP hi0 hjM
    rw [← ofReal_integral_eq_lintegral_ofReal hint
      (Eventually.of_forall fun ω => (Real.exp_pos _).le)]
    exact ENNReal.ofReal_le_ofReal hle'
  have hq0 : 0 < q0 := lt_of_le_of_lt (div_pos hz0.1 hz0.2.1).le hQ0
  have hc : 0 < q0 ^ A.p * L ^ A.ε := mul_pos (Real.rpow_pos_of_pos hq0 _) (Real.rpow_pos_of_pos hL _)
  set Ev : ℕ → Set Ω := fun N => {ω | ∀ k, max N k0 ≤ k → q0 ^ A.p * L ^ A.ε ≤ f k ω} with hEv
  have hmono : Monotone Ev := fun N N' hNN' ω hω k hk =>
    hω k ((max_le_max hNN' le_rfl).trans hk)
  have hsub : P {ω | ∃ t : ℝ≥0, (t : ℝ≥0∞) < S.ζ ω ∧ (∀ s ≤ t, sat S s ω ∈ sRegion A) ∧
      (∀ s < t, sQ A (sat S s ω) < q0) ∧ q0 ≤ sQ A (sat S t ω) ∧ L ≤ sG A (sat S t ω)} ≤
      P (⋃ N, Ev N) := by
    refine measure_mono_ae ?_
    filter_upwards [hGae] with ω hω
    rintro ⟨t, htζ, hreg, hlt, hQt, hLt⟩
    obtain ⟨hgω, hex⟩ := hGgood ω hω
    obtain ⟨hpc, hBc, -⟩ := hgω
    have hlt' : ∀ s, s ≤ t → (s : ℝ≥0∞) < S.ζ ω := fun s hs =>
      lt_of_le_of_lt (ENNReal.coe_le_coe.2 hs) htζ
    have hYc : ContinuousOn (fun s => sat S s ω) (Icc 0 t) :=
      ((Proc.continuousOn_cof hpc hBc).mono fun s hs => hlt' s hs.2).prodMk
        hBc.continuousOn
    set K := (fun s => sat S s ω) '' Icc 0 t with hKdef
    have hK : IsCompact K := isCompact_Icc.image_of_continuousOn hYc
    have hKne : K.Nonempty := ⟨_, 0, ⟨le_rfl, zero_le⟩, rfl⟩
    have hpos : ∀ p ∈ K, 0 < infDist p (sRegion A)ᶜ := by
      rintro _ ⟨s, hs, rfl⟩
      exact ((isOpen_sRegion A).isClosed_compl.notMem_iff_infDist_pos
        (compl_sRegion_nonempty A)).1 (fun h => h (hreg s hs.2))
    obtain ⟨p0, hp0K, hmin⟩ := hK.exists_isMinOn hKne (continuous_infDist_pt _).continuousOn
    have hδ := hpos p0 hp0K
    obtain ⟨R, hR⟩ := hK.exists_bound_of_continuousOn continuousOn_id
    obtain ⟨N1, hN1⟩ := exists_nat_one_div_lt hδ
    obtain ⟨N2, hN2⟩ := exists_nat_gt R
    obtain ⟨N3, hN3⟩ := exists_nat_ge (t : ℝ)
    obtain ⟨k1, hk1⟩ := hex t htζ
    refine mem_iUnion.2 ⟨max (max N1 N2) (max N3 k1), fun k hk => ?_⟩
    have hk' : max (max N1 N2) (max N3 k1) ≤ k := (le_max_left _ _).trans hk
    have hkN1 : N1 ≤ k := (le_max_left _ _).trans ((le_max_left _ _).trans hk')
    have hkN2 : N2 ≤ k := (le_max_right _ _).trans ((le_max_left _ _).trans hk')
    have hkN3 : N3 ≤ k := (le_max_left _ _).trans ((le_max_right _ _).trans hk')
    have hkk1 : k1 ≤ k := (le_max_right _ _).trans ((le_max_right _ _).trans hk')
    have htk : t ≤ T k ω := hk1.trans (hTm ω hkk1)
    have htk' : (t : ℝ) ≤ k := hN3.trans (by exact_mod_cast hkN3)
    have htk'' : t ≤ (k : ℝ≥0) := by exact_mod_cast htk'
    have hX : ∀ s, s ≤ T k ω →
        InteractingSLE.Zhan.pathX (S.Lam G (T k)) (S.Bg G) s ω = sat S s ω := fun s hs => by
      simp only [InteractingSLE.Zhan.pathX, Proc.Lam_of_le hω hs, Proc.Bg, hω, ↓reduceIte, sat]
    -- the localizing time is `t`
    have hloc : InteractingSLE.Zhan.locStop G (S.Lam G (T k)) (S.Bg G) (sRegion A) (sQ A) q0 k ω
        = t := by
      unfold InteractingSLE.Zhan.locStop
      simp only [hω, ↓reduceIte]
      refine le_antisymm (hittingBtwn_le_of_mem zero_le htk'' ?_) ?_
      · rw [hX t htk]
        exact Or.inr (Or.inr ⟨hreg t le_rfl, hQt⟩)
      · refine le_hittingBtwn_of_not htk'' fun s hst => ?_
        rw [hX s (hst.le.trans htk)]
        have hsK : sat S s ω ∈ K := ⟨s, ⟨zero_le, hst.le⟩, rfl⟩
        rintro (h | h | ⟨-, h⟩)
        · have h5 : infDist p0 (sRegion A)ᶜ ≤ infDist (sat S s ω) (sRegion A)ᶜ := hmin hsK
          have h6 : (1 : ℝ) / ((k : ℝ) + 1) ≤ 1 / ((N1 : ℝ) + 1) :=
            one_div_le_one_div_of_le (by positivity) (by
              have : (N1 : ℝ) ≤ k := by exact_mod_cast hkN1
              linarith)
          linarith
        · have h5 : ‖sat S s ω‖ ≤ R := hR _ hsK
          have h6 : (N2 : ℝ) ≤ k := by exact_mod_cast hkN2
          linarith
        · linarith [hlt s hst]
    have hσ : ssig A S G T q0 k ω = t := by
      rw [ssig, hloc]
      exact min_eq_left htk
    have hZ : sZ A S G T q0 k ω = sat S t ω := by
      simp only [sZ, hσ]
      exact hX t htk
    show q0 ^ A.p * L ^ A.ε ≤ sobs A (sZ A S G T q0 k ω)
    rw [hZ]
    refine le_trans ?_ (sobs_ge A hok.p_pos.le hok.a_pos hok.x_pos (hreg t le_rfl))
    exact mul_le_mul (Real.rpow_le_rpow hq0.le hQt hok.p_pos.le)
      (Real.rpow_le_rpow hL.le hLt hok.ε_nn) (Real.rpow_nonneg hL.le _)
      (Real.rpow_nonneg (le_trans hq0.le hQt) _)
  refine hsub.trans ?_
  rw [hmono.measure_iUnion]
  refine iSup_le fun N => ?_
  have hAN : Ev N ⊆ {ω | q0 ^ A.p * L ^ A.ε ≤ f (max N k0) ω} := fun ω hω => hω _ le_rfl
  exact (measure_mono hAN).trans (tail_of_moment (hfm _).aemeasurable hc
    (hmom _ (le_max_right _ _)))

end IGBlueprint.Lib.N10_5
