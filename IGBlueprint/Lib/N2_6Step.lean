import IGBlueprint.Lib.N2_6Sigma
import IGBlueprint.Lib.N2_6Exit

/-!
# Node 2.6: the remaining inputs of optional stopping at the localizing time

* (L1) `integral_norm_lamG_le`: the total variation of the coordinates up to `sig` is bounded
  uniformly: each force integral `∫ |2/(V - W)|` telescopes to `|V_sig - x| ≤ |x| + n`.
* (L2) `ae_itoGen_le`: the generator of the observable is nonpositive for almost every time up to
  `sig` (off the null collision sets the hypotheses of `itoGen_obs_le` hold).
* (L3) `measurable_obs_sig`: the observable at `sig` is measurable.
* (L4) `eventually_exitTime_le_sig`: on an infinite lifetime the localizing times eventually pass
  the exit time of the ratio.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N2_6

variable {nL nR : ℕ}

theorem norm_co_le (v : Co nL nR) : ‖v‖ ≤ |v.1| + ∑ j, |v.2.1 j| + ∑ i, |v.2.2 i| := by
  have h2 : ‖v.2.1‖ ≤ ∑ j, |v.2.1 j| :=
    (pi_norm_le_iff_of_nonneg (Finset.sum_nonneg fun j _ => abs_nonneg _)).2 fun j => by
      rw [Real.norm_eq_abs]
      exact Finset.single_le_sum (f := fun j => |v.2.1 j|) (fun j _ => abs_nonneg _)
        (Finset.mem_univ j)
  have h3 : ‖v.2.2‖ ≤ ∑ i, |v.2.2 i| :=
    (pi_norm_le_iff_of_nonneg (Finset.sum_nonneg fun i _ => abs_nonneg _)).2 fun i => by
      rw [Real.norm_eq_abs]
      exact Finset.single_le_sum (f := fun i => |v.2.2 i|) (fun i _ => abs_nonneg _)
        (Finset.mem_univ i)
  have h0 : 0 ≤ ∑ j, |v.2.1 j| := Finset.sum_nonneg fun j _ => abs_nonneg _
  have h0' : 0 ≤ ∑ i, |v.2.2 i| := Finset.sum_nonneg fun i _ => abs_nonneg _
  rw [Prod.norm_def, Prod.norm_def, Real.norm_eq_abs]
  have ha := abs_nonneg v.1
  refine max_le (by linarith) (max_le (by linarith) (by linarith))

theorem abs_ratio (ρ a b : ℝ) : |ρ / (a - b)| = |ρ| / 2 * |2 / (b - a)| := by
  rw [abs_div, abs_div, abs_sub_comm a b, abs_two]
  ring

theorem measurable_obs (D : ObsData nL nR) : Measurable (obs D) := by
  have hP := (contDiff_oP D (n := 0)).continuous.measurable
  have hM := (contDiff_oM D (n := 0)).continuous.measurable
  have hG := (contDiff_oG D (n := 0)).continuous.measurable
  have hN := (contDiff_oN D (n := 0)).continuous.measurable
  have hR : ∀ i, Measurable fun z : Co nL nR × ℝ => z.1.2.2 i :=
    fun i => (contDiff_VR (n := 0) i).continuous.measurable
  have hL : ∀ j, Measurable fun z : Co nL nR × ℝ => z.1.2.1 j :=
    fun j => (contDiff_VL (n := 0) j).continuous.measurable
  unfold obs
  refine ((((hN.div hG).pow_const _).add (Finset.measurable_sum _ fun i _ => ?_)).sub
    (Finset.measurable_sum _ fun j _ => ?_)).add (measurable_const.mul (Real.measurable_log.comp hG))
  · exact measurable_const.mul (measurable_const.mul
      (((((hP.sub (hR i)).div hG).add measurable_const).div_const _).pow_const _))
  · exact measurable_const.mul
      (((measurable_const.sub (((hL j).sub hM).div hG)).div_const _).pow_const _)

/-- A lower bound for a hitting time: no visit before `e`. -/
theorem le_hittingBtwn_of_not {Ω β : Type*} {u : ℝ≥0 → Ω → β} {s : Set β} {k e : ℝ≥0} {ω : Ω}
    (hek : e ≤ k) (h : ∀ t, t < e → u t ω ∉ s) : e ≤ hittingBtwn u s 0 k ω := by
  unfold hittingBtwn
  split_ifs with hex
  · obtain ⟨j, hj, hjs⟩ := hex
    refine le_csInf ⟨j, hj, hjs⟩ fun i hi => ?_
    by_contra hlt
    push_neg at hlt
    exact h i hlt hi.2
  · exact hek

namespace Proc

variable {Ω : Type*} {S : Proc Ω nL nR} {G : Set Ω} {T : ℕ → Ω → ℝ≥0} {D : ObsData nL nR}
  {ε : ℝ} {n m : ℕ}

theorem Lam_of_le {ω : Ω} (hω : ω ∈ G) {τ : Ω → ℝ≥0} {t : ℝ≥0} (h : t ≤ τ ω) :
    S.Lam G τ t ω = S.cof t ω := by
  simp only [Lam, hω, ↓reduceIte]
  rw [min_eq_left h]

theorem sig_of_not {ω : Ω} (hω : ω ∉ G) : S.sig D G T ε n m ω = 0 := by
  simp only [sig, InteractingSLE.Zhan.locStop, hω, ↓reduceIte]
  exact min_eq_left zero_le

/-- The variation bound needs only a bound on the terminal coordinates
and a time dominated by the announcing sequence. -/
theorem integral_norm_lamG_of_bound (hG : ∀ ω ∈ G, S.Good T ω)
    (ω : Ω) (σ : ℝ≥0) (hσT : σ ≤ T m ω) (hoff : ω ∉ G → σ = 0)
    (hnorm : ‖(S.Lam G (T m) σ ω, S.Bg G σ ω)‖ ≤ (n : ℝ)) :
    ∫ s in (0 : ℝ)..σ, ‖S.lamG G s ω‖ ≤
      ∑ j, (1 + |S.ρL j| / 2) * (|S.xL j| + n) + ∑ i, (1 + |S.ρR i| / 2) * (|S.xR i| + n) := by
  have hRHS : 0 ≤ ∑ j, (1 + |S.ρL j| / 2) * (|S.xL j| + n) +
      ∑ i, (1 + |S.ρR i| / 2) * (|S.xR i| + n) :=
    add_nonneg (Finset.sum_nonneg fun j _ => by positivity)
      (Finset.sum_nonneg fun i _ => by positivity)
  by_cases hω : ω ∈ G
  swap
  · rw [hoff hω]
    simp only [NNReal.coe_zero, intervalIntegral.integral_same]
    exact hRHS
  obtain ⟨hp, hBc, hTm⟩ := hG ω hω
  have hpc := hp
  have hσζ : (σ : ℝ≥0∞) < S.ζ ω := lt_of_le_of_lt (ENNReal.coe_le_coe.2 hσT) (hTm m)
  have hsζ : ∀ s ∈ Icc (0 : ℝ) σ, (s.toNNReal : ℝ≥0∞) < S.ζ ω := fun s hs =>
    lt_of_le_of_lt (ENNReal.coe_le_coe.2 (Real.toNNReal_le_iff_le_coe.2 hs.2)) hσζ
  obtain ⟨-, -, -, -, -, -, -, hLw, hwR, -, hintL, hintR, -, hvLeq, hvReq, -⟩ := hp
  have hLσ : S.Lam G (T m) σ ω = S.cof σ ω := Lam_of_le hω hσT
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
    simpa only [two_div_eq] using (hintL σ hσζ j).const_mul (-2)
  have iR : ∀ i, IntervalIntegrable
      (fun s : ℝ => 2 / (S.VR i s.toNNReal ω - S.W s.toNNReal ω)) volume 0 σ := fun i => by
    simpa only [two_div_eq] using (hintR σ hσζ i).const_mul (-2)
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
  simp only [lamG, hω, ↓reduceIte]
  calc ∫ s in (0 : ℝ)..σ, ‖S.lamc s ω‖
      ≤ ∫ s in (0 : ℝ)..σ,
          ((∑ j, (1 + |S.ρL j| / 2) * |2 / (S.VL j s.toNNReal ω - S.W s.toNNReal ω)|) +
          ∑ i, (1 + |S.ρR i| / 2) * |2 / (S.VR i s.toNNReal ω - S.W s.toNNReal ω)|) :=
        intervalIntegral.integral_mono_on σ.coe_nonneg (intervalIntegrable_lamc hpc hσζ).norm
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

/-- **(L1) The variation bound.** -/
theorem integral_norm_lamG_le (hq : 0 < S.q) (hG : ∀ ω ∈ G, S.Good T ω)
    (hX0 : ((((0 : ℝ), S.xL, S.xR), 0) : Co nL nR × ℝ) ∉
      InteractingSLE.Zhan.exitSet (obsRegion D) (gauge D) (-ε) n) (ω : Ω) :
    ∫ s in (0 : ℝ)..(S.sig D G T ε n m ω), ‖S.lamG G s ω‖ ≤
      ∑ j, (1 + |S.ρL j| / 2) * (|S.xL j| + n) + ∑ i, (1 + |S.ρR i| / 2) * (|S.xR i| + n) := by
  exact integral_norm_lamG_of_bound hG ω _ (sig_le_T D ε n m ω)
    (fun h => sig_of_not h) (mem_keepSet_of_le_sig D ε n m hq hG hX0 (ω := ω) le_rfl).2.1

/-- **(L2) The drift is nonpositive** for almost every time up to `sig`. -/
theorem ae_itoGen_le (hq : 0 < S.q) (hG : ∀ ω ∈ G, S.Good T ω)
    (hX0 : ((((0 : ℝ), S.xL, S.xR), 0) : Co nL nR × ℝ) ∉
      InteractingSLE.Zhan.exitSet (obsRegion D) (gauge D) (-ε) n)
    (hDq : D.q = S.q) (hDl : D.l = S.ρL) (hDρ : D.ρ = S.ρR) (hDη : D.η = ε)
    (hiP : ∀ i, i ≤ D.iP) (hjM : ∀ j, j ≤ D.jM)
    (hp : 0 < D.p) (hp1 : D.p ≤ 1) (hη : 0 < D.η) (hθ : 0 < D.θ)
    (hpA : D.p < 1 - 2 * (2 + ∑ i, D.ρ i) / D.q) (hB : 0 < 2 * (2 + ∑ j, D.l j) / D.q)
    (hJ : 0 < nL)
    (hθl : ∀ j, 4 * |D.l j| * (nL : ℝ) ≤
      D.θ * (D.q * min (1 - 2 * (2 + ∑ i, D.ρ i) / D.q - D.p) (2 * (2 + ∑ j, D.l j) / D.q)))
    (hk : D.k = D.q * D.p *
      min (1 - 2 * (2 + ∑ i, D.ρ i) / D.q - D.p) (2 * (2 + ∑ j, D.l j) / D.q) / 8)
    (ω : Ω) :
    ∀ᵐ s ∂(volume.restrict (Icc (0 : ℝ) (S.sig D G T ε n m ω))),
      InteractingSLE.Ito.itoGen (obs D) (S.Lam G (T m) s.toNNReal ω, S.Bg G s.toNNReal ω)
        (S.lamG G s ω) ≤ 0 := by
  by_cases hω : ω ∈ G
  swap
  · rw [sig_of_not hω]
    have h0 : volume (Icc (0 : ℝ) ((0 : ℝ≥0) : ℝ)) = 0 := by simp
    refine (ae_restrict_iff' measurableSet_Icc).2 ?_
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 h0] with s hs h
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
      simp only [mem_setOf_eq, not_forall, not_not] at hs
      obtain ⟨h0, hζ, he⟩ := hs
      exact ⟨h0, hζ, he⟩
    have hR : ∀ i, ∀ᵐ s : ℝ ∂volume, 0 ≤ s → (s.toNNReal : ℝ≥0∞) < S.ζ ω →
        S.W s.toNNReal ω ≠ S.VR i s.toNNReal ω := fun i => by
      rw [ae_iff]
      refine measure_mono_null (fun s hs => ?_) (hcolR i)
      simp only [mem_setOf_eq, not_forall, not_not] at hs
      obtain ⟨h0, hζ, he⟩ := hs
      exact ⟨h0, hζ, he⟩
    filter_upwards [ae_all_iff.2 hL, ae_all_iff.2 hR] with s h1 h2 h0 hζ
    exact ⟨fun j => h1 j h0 hζ, fun i => h2 i h0 hζ⟩
  refine (ae_restrict_iff' measurableSet_Icc).2 ?_
  filter_upwards [hnull] with s hs hsI
  set t := s.toNNReal with htdef
  have hts : t ≤ S.sig D G T ε n m ω := Real.toNNReal_le_iff_le_coe.2 hsI.2
  have htT : t ≤ T m ω := hts.trans (sig_le_T D ε n m ω)
  have htζ : (t : ℝ≥0∞) < S.ζ ω := lt_of_le_of_lt (ENNReal.coe_le_coe.2 htT) (hTm m)
  have hs' := hs hsI.1 htζ
  have hkeep := mem_keepSet_of_le_sig D ε n m hq hG hX0 hts
  have hU : (S.Lam G (T m) t ω, S.Bg G t ω) ∈ obsRegion D :=
    InteractingSLE.Zhan.mem_of_one_div_le_infDist hkeep.1
  have hWz : oW D (S.Lam G (T m) t ω, S.Bg G t ω) = S.W t ω := by
    rw [Lam_of_le hω htT]
    simp only [oW, cof, Bg, hω, ↓reduceIte, hDq, sub_add_cancel]
  have eR : ∀ i, (S.Lam G (T m) t ω).2.2 i = S.VR i t ω := fun i => by
    rw [Lam_of_le hω htT]; rfl
  have eL : ∀ j, (S.Lam G (T m) t ω).2.1 j = S.VL j t ω := fun j => by
    rw [Lam_of_le hω htT]; rfl
  have hlam : S.lamG G s ω = lam D (S.Lam G (T m) t ω, S.Bg G t ω) := by
    simp only [lamG, hω, ↓reduceIte, lam, lamc]
    simp only [← htdef, hWz, eR, eL, hDl, hDρ]
  have hMW : oM D (S.Lam G (T m) t ω, S.Bg G t ω) < oW D (S.Lam G (T m) t ω, S.Bg G t ω) := by
    simp only [oM, hWz, eL]
    have h : S.VL D.jM t ω ≤ S.W t ω := hLw t htζ D.jM
    exact lt_of_le_of_ne h (Ne.symm (hs'.1 D.jM))
  have hηx : D.η ≤ oN D (S.Lam G (T m) t ω, S.Bg G t ω) / oG D (S.Lam G (T m) t ω, S.Bg G t ω) := by
    rw [hDη]
    exact le_ratio_of_mem_keepSet D ε n hkeep
  have hR : ∀ i, oW D (S.Lam G (T m) t ω, S.Bg G t ω) < (S.Lam G (T m) t ω, S.Bg G t ω).1.2.2 i ∧
      (S.Lam G (T m) t ω, S.Bg G t ω).1.2.2 i ≤ oP D (S.Lam G (T m) t ω, S.Bg G t ω) := by
    intro i
    simp only [oP, hWz, eR]
    have h1 : S.W t ω ≤ S.VR i t ω := hwR t htζ i
    have h2 : S.VR i t ω ≤ S.VR D.iP t ω := hmono t htζ (hiP i)
    exact ⟨lt_of_le_of_ne h1 (hs'.2 i), h2⟩
  have hL : ∀ j, (S.Lam G (T m) t ω, S.Bg G t ω).1.2.1 j < oW D (S.Lam G (T m) t ω, S.Bg G t ω) ∧
      oM D (S.Lam G (T m) t ω, S.Bg G t ω) ≤ (S.Lam G (T m) t ω, S.Bg G t ω).1.2.1 j := by
    intro j
    simp only [oM, hWz, eL]
    have h1 : S.VL j t ω ≤ S.W t ω := hLw t htζ j
    have h2 : S.VL D.jM t ω ≤ S.VL j t ω := hanti t htζ (hjM j)
    exact ⟨lt_of_le_of_ne h1 (Ne.symm (hs'.1 j)), h2⟩
  rw [hlam]
  exact itoGen_obs_le D (by rw [hDq]; exact hq) hp hp1 hη hθ hpA hB hJ hθl hk hU hMW hηx hR hL

/-- **(L3) The observable at the localizing time is measurable.** -/
theorem measurable_obs_sig (hG : ∀ ω ∈ G, S.Good T ω) {mΩ : MeasurableSpace Ω}
    {𝓖 : Filtration ℝ≥0 mΩ}
    (hσ : IsStoppingTime 𝓖 fun ω => (S.sig D G T ε n m ω : WithTop ℝ≥0))
    (hΛm : ∀ t, Measurable[𝓖 t] (S.Lam G (T m) t)) (hBm : ∀ t, Measurable[𝓖 t] (S.Bg G t)) :
    Measurable fun ω =>
      obs D (S.Lam G (T m) (S.sig D G T ε n m ω) ω, S.Bg G (S.sig D G T ε n m ω) ω) := by
  have hK : ∀ s, Measurable[𝓖 s] fun ω => ((S.Lam G (T m) s ω, S.Bg G s ω) : Co nL nR × ℝ) :=
    fun s => (hΛm s).prodMk (hBm s)
  have h := InteractingSLE.Ito.measurable_stopped_of_agree
    (X := fun s ω => ((S.Lam G (T m) s ω, S.Bg G s ω) : Co nL nR × ℝ)) hσ hK MeasurableSet.univ 0
    (fun _ _ _ _ => rfl)
    (fun ω _ => ((continuous_Lam hG m ω).prodMk (continuous_Bg hG ω)).continuousOn) n
  refine (measurable_obs D).comp ?_
  convert h.mono (𝓖.le n) le_rfl using 1
  funext ω
  simp only [mem_univ, ↓reduceIte, min_eq_right (sig_le_n D ε n m ω)]

/-- **(L4) The localizing times eventually pass the exit time** on an infinite lifetime. -/
theorem eventually_exitTime_le_sig (hG : ∀ ω ∈ G, S.Good T ω) (hDq : D.q = S.q)
    (hDη : D.η = ε) (hε : 0 < ε) (hiP : ∀ i, i ≤ D.iP) {ω : Ω} (hω : ω ∈ G)
    (hζ : S.ζ ω = ⊤) (hTev : ∀ t : ℝ≥0, ∃ k, t ≤ T k ω) (hTm : Monotone fun k => T k ω)
    (hP : Monotone (S.VR D.iP · ω)) (hM : Antitone (S.VL D.jM · ω))
    (h0 : S.VL D.jM 0 ω < S.VR D.iP 0 ω) (Tf : ℝ≥0) :
    ∀ᶠ k in atTop, exitTime (S.W · ω) (S.VR D.iP · ω) (S.VL D.jM · ω) ε Tf ≤
      S.sig D G T ε k k ω := by
  obtain ⟨hp, hBc, -⟩ := hG ω hω
  have hpc := hp
  have hlt : ∀ t : ℝ≥0, (t : ℝ≥0∞) < S.ζ ω := fun t => by rw [hζ]; exact ENNReal.coe_lt_top
  have hu : {t : ℝ≥0 | (t : ℝ≥0∞) < S.ζ ω} = univ := eq_univ_of_forall hlt
  obtain ⟨-, -, -, hcW, hcL, hcR, -, hLw, hwR, hmono, -⟩ := hp
  have hcW' : Continuous (S.W · ω) := by
    have h := hcW; rw [hu, continuousOn_univ] at h; exact h
  have hcP : Continuous (S.VR D.iP · ω) := by
    have h := hcR D.iP; rw [hu, continuousOn_univ] at h; exact h
  have hcM : Continuous (S.VL D.jM · ω) := by
    have h := hcL D.jM; rw [hu, continuousOn_univ] at h; exact h
  have hYc : Continuous fun t => ((S.cof t ω, S.B t ω) : Co nL nR × ℝ) := by
    have h := continuousOn_cof hpc hBc
    rw [hu, continuousOn_univ] at h
    exact h.prodMk hBc
  have hgap : ∀ t, 0 < S.VR D.iP t ω - S.VL D.jM t ω := fun t => by
    have h1 : S.VR D.iP 0 ω ≤ S.VR D.iP t ω := hP zero_le
    have h2 : S.VL D.jM t ω ≤ S.VL D.jM 0 ω := hM zero_le
    linarith
  have hrc : Continuous (ratio (S.W · ω) (S.VR D.iP · ω) (S.VL D.jM · ω)) := by
    unfold ratio
    exact (hcP.sub hcW').div (hcP.sub hcM) fun t => (hgap t).ne'
  set e := exitTime (S.W · ω) (S.VR D.iP · ω) (S.VL D.jM · ω) ε Tf with he
  have heT : e ≤ Tf := exitTime_le _ _ _ _ _
  rcases eq_or_ne e 0 with he0 | he0
  · exact Eventually.of_forall fun k => by rw [he0]; exact zero_le
  have hrat : ∀ t, t < e → ε < ratio (S.W · ω) (S.VR D.iP · ω) (S.VL D.jM · ω) t := by
    intro t hte
    by_contra hc
    push_neg at hc
    have : e ≤ t := csInf_le (OrderBot.bddBelow _) (Set.mem_union_left _ ⟨hte.le.trans heT, hc⟩)
    exact absurd hte (not_lt.2 this)
  have hrat' : ∀ t, t ≤ e → ε ≤ ratio (S.W · ω) (S.VR D.iP · ω) (S.VL D.jM · ω) t := by
    have hcl : IsClosed {t | ε ≤ ratio (S.W · ω) (S.VR D.iP · ω) (S.VL D.jM · ω) t} :=
      isClosed_le continuous_const hrc
    have hsub : Iio e ⊆ {t | ε ≤ ratio (S.W · ω) (S.VR D.iP · ω) (S.VL D.jM · ω) t} :=
      fun t ht => (hrat t ht).le
    have h := hcl.closure_subset_iff.2 hsub
    rw [closure_Iio' ⟨0, pos_iff_ne_zero.2 he0⟩] at h
    exact fun t ht => h ht
  have hWY : ∀ t, oW D ((S.cof t ω, S.B t ω) : Co nL nR × ℝ) = S.W t ω := fun t => by
    simp only [oW, cof, hDq, sub_add_cancel]
  have hYU : ∀ t, t ≤ e → ((S.cof t ω, S.B t ω) : Co nL nR × ℝ) ∈ obsRegion D := by
    intro t ht
    have hr := hrat' t ht
    have hg := hgap t
    unfold ratio at hr
    have hN : 0 < S.VR D.iP t ω - S.W t ω := by
      have h := (le_div_iff₀ hg).1 hr
      nlinarith
    refine ⟨?_, ?_, fun i => ?_, fun j => ?_⟩
    · show 0 < S.VR D.iP t ω - S.VL D.jM t ω
      exact hg
    · show 0 < S.VR D.iP t ω - oW D ((S.cof t ω, S.B t ω) : Co nL nR × ℝ)
      rw [hWY]
      exact hN
    · show 0 < S.VR D.iP t ω - S.VR i t ω + D.η * (S.VR D.iP t ω - S.VL D.jM t ω)
      have h1 : S.VR i t ω ≤ S.VR D.iP t ω := hmono t (hlt t) (hiP i)
      rw [hDη]
      nlinarith [mul_pos hε hg]
    · show 0 < S.VR D.iP t ω - S.VL j t ω
      have h1 : S.VL j t ω ≤ S.W t ω := hLw t (hlt t) j
      linarith
  set K := (fun t => ((S.cof t ω, S.B t ω) : Co nL nR × ℝ)) '' Icc 0 e with hKdef
  have hK : IsCompact K := isCompact_Icc.image hYc
  have hKne : K.Nonempty := ⟨_, 0, ⟨le_rfl, zero_le⟩, rfl⟩
  have hUc : (obsRegion D)ᶜ.Nonempty := ⟨0, fun h => by
    have h1 := h.1
    simp [oG, oP, oM] at h1⟩
  have hpos : ∀ p ∈ K, 0 < infDist p (obsRegion D)ᶜ := by
    rintro _ ⟨t, ht, rfl⟩
    exact ((isOpen_obsRegion D).isClosed_compl.notMem_iff_infDist_pos hUc).1
      (fun h => h (hYU t ht.2))
  obtain ⟨p0, hp0K, hmin⟩ := hK.exists_isMinOn hKne (continuous_infDist_pt _).continuousOn
  have hδ := hpos p0 hp0K
  obtain ⟨R, hR⟩ := hK.exists_bound_of_continuousOn continuousOn_id
  obtain ⟨N1, hN1⟩ := exists_nat_one_div_lt hδ
  obtain ⟨N2, hN2⟩ := exists_nat_gt R
  obtain ⟨N3, hN3⟩ := exists_nat_ge (Tf : ℝ)
  obtain ⟨k0, hk0⟩ := hTev Tf
  filter_upwards [eventually_ge_atTop N1, eventually_ge_atTop N2, eventually_ge_atTop N3,
    eventually_ge_atTop k0] with k hk1 hk2 hk3 hk4
  have heTk : e ≤ T k ω := heT.trans (hk0.trans (hTm hk4))
  have hTfk : (Tf : ℝ) ≤ k := hN3.trans (by exact_mod_cast hk3)
  unfold sig
  refine le_min ?_ heTk
  unfold InteractingSLE.Zhan.locStop
  rw [if_pos hω]
  refine le_hittingBtwn_of_not (heT.trans (by exact_mod_cast hTfk)) fun t hte => ?_
  have htT : t ≤ T k ω := hte.le.trans heTk
  have hX : InteractingSLE.Zhan.pathX (S.Lam G (T k)) (S.Bg G) t ω =
      ((S.cof t ω, S.B t ω) : Co nL nR × ℝ) := by
    simp only [InteractingSLE.Zhan.pathX, Lam_of_le hω htT, Bg, hω, ↓reduceIte]
  rw [hX]
  have hYK : ((S.cof t ω, S.B t ω) : Co nL nR × ℝ) ∈ K := ⟨t, ⟨zero_le, hte.le⟩, rfl⟩
  rintro (h | h | ⟨-, h⟩)
  · have h5 : infDist p0 (obsRegion D)ᶜ ≤
        infDist ((S.cof t ω, S.B t ω) : Co nL nR × ℝ) (obsRegion D)ᶜ := hmin hYK
    have h6 : (1 : ℝ) / ((k : ℝ) + 1) ≤ 1 / ((N1 : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) (by
        have : (N1 : ℝ) ≤ k := by exact_mod_cast hk1
        linarith)
    linarith
  · have h5 : ‖((S.cof t ω, S.B t ω) : Co nL nR × ℝ)‖ ≤ R := hR _ hYK
    have h6 : (N2 : ℝ) ≤ k := by exact_mod_cast hk2
    linarith
  · have hg : gauge D ((S.cof t ω, S.B t ω) : Co nL nR × ℝ) =
        -ratio (S.W · ω) (S.VR D.iP · ω) (S.VL D.jM · ω) t := by
      simp only [gauge, oN, oG, oP, oM, oW, cof, hDq, sub_add_cancel, ratio]
    rw [hg] at h
    have := hrat t hte
    linarith

end Proc

end IGBlueprint.Lib.N2_6
