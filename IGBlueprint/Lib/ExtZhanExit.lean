import IGBlueprint.Lib.ExtZhanDyn

/-! # Exit times from compact sets and the supermartingale inequality -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open QuantumZipper (IsForwardSol fwdMap drive)
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.ExtZhan

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {κ : ℝ} {P : Measure Ω}
  {𝓕 : Filtration ℝ≥0 mΩ} {B : ℝ≥0 → Ω → ℝ} {ι : Type} [Fintype ι]

/-- Positive configurations with the strict order relations of `x`. -/
def Ord (x : ι → ℝ) : Set (ι → ℝ) := {y | (∀ i, 0 < y i) ∧ ∀ i j, x i < x j → y i < y j}

theorem isOpen_Ord (x : ι → ℝ) : IsOpen (Ord x) := by
  have h2 : IsOpen {y : ι → ℝ | ∀ i j, x i < x j → y i < y j} := ?_
  · exact isOpen_pos.inter h2
  simp only [ofPred_forall]
  refine isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j => ?_
  by_cases h : x i < x j
  · simp only [h, iInter_true]
    exact isOpen_lt (continuous_apply i) (continuous_apply j)
  · simp [h]

omit [Fintype ι] in
theorem self_mem_Ord {x : ι → ℝ} (hx : ∀ i, 0 < x i) : x ∈ Ord x := ⟨hx, fun _ _ h => h⟩

omit [Fintype ι] in
theorem Alive.Xv_mem_Ord {W : ℝ → ℝ} (h : Alive W) {x : ι → ℝ} (hx : ∀ i, 0 < x i) {t : ℝ}
    (ht : 0 ≤ t) : Xv W x t ∈ Ord x :=
  ⟨fun i => h.X_pos (hx i) ht, fun i _ hij => h.X_lt (hx i) hij ht⟩

/-- The exit gauge of the box `[ε, 1/ε]`. -/
def gauge (ε : ℝ) (y : ι → ℝ) : ℝ := ‖fun i => max 0 (max (1 + ε - y i) (y i * ε))‖

theorem continuous_gauge (ε : ℝ) : Continuous (gauge (ι := ι) ε) := by
  unfold gauge; fun_prop

theorem of_gauge_lt {ε : ℝ} {y : ι → ℝ} (h : |gauge ε y| < 1) (i : ι) : ε ≤ y i ∧ y i * ε ≤ 1 := by
  unfold gauge at h
  rw [abs_of_nonneg (norm_nonneg _), pi_norm_lt_iff one_pos] at h
  have h1 := (le_abs_self _).trans_lt (h i)
  have h2 := (le_max_right _ _).trans_lt h1
  exact ⟨by linarith [(le_max_left _ _).trans_lt h2], ((le_max_right _ _).trans_lt h2).le⟩

theorem gauge_lt {ε : ℝ} {y : ι → ℝ} (h : ∀ i, ε < y i ∧ y i * ε < 1) : |gauge ε y| < 1 := by
  unfold gauge
  rw [abs_of_nonneg (norm_nonneg _), pi_norm_lt_iff one_pos]
  intro i
  rw [Real.norm_of_nonneg (le_max_left _ _)]
  exact max_lt one_pos (max_lt (by linarith [(h i).1]) (h i).2)

/-- **Localization.** -/
theorem Frame.exists_exit (fr : Frame κ P 𝓕 B) {x : ι → ℝ} (hx : ∀ i, 0 < x i) (T : ℝ≥0) :
    ∃ σ : ℕ → Ω → ℝ≥0, (∀ n, IsStoppingTime 𝓕 fun ω => (σ n ω : WithTop ℝ≥0)) ∧
      (∀ n ω, σ n ω ≤ T) ∧
      (∀ n, ∃ K, IsCompact K ∧ K ⊆ Ord x ∧
        ∀ ω (t : ℝ≥0), t ≤ σ n ω → Xv (drive κ B ω) x t ∈ K) ∧
      ∀ ω, ∃ n₀, ∀ n ≥ n₀, σ n ω = T := by
  let ε : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
  have hε : ∀ n, 0 < ε n := fun n => by positivity
  let Y : ℕ → ℝ≥0 → Ω → ℝ := fun n t ω => gauge (ε n) (Xv (drive κ B ω) x t)
  have hYc : ∀ n ω, Continuous fun t => Y n t ω := fun n ω =>
    (continuous_gauge _).comp (continuous_pi fun i => continuous_nn ((fr.alive ω).contOn (hx i)))
  have hYm : ∀ n t, Measurable[𝓕 t] (Y n t) := fun n t =>
    (continuous_gauge _).measurable.comp (fr.measurable_Xv hx t)
  refine ⟨fun n => Semimart.hitTime (Y n) T, fun n => Semimart.isStoppingTime_hitTime (hYm n) (hYc n) T,
    fun n ω => Semimart.hitTime_le _ _ _, fun n => ?_, fun ω => ?_⟩
  · set c := Real.exp (-(2 / ε n ^ 2 * T)) with hc
    let K₀ : Set (ι → ℝ) := (Icc (fun _ => ε n) (fun _ => 1 / ε n)) ∩
      {y | ∀ i j, x i < x j → c * (x j - x i) ≤ y j - y i}
    have hK₀c : IsClosed {y : ι → ℝ | ∀ i j, x i < x j → c * (x j - x i) ≤ y j - y i} := by
      simp only [ofPred_forall]
      exact isClosed_iInter fun i => isClosed_iInter fun j => isClosed_iInter fun _ =>
        isClosed_le continuous_const ((continuous_apply j).sub (continuous_apply i))
    have hK₀ : IsCompact K₀ := isCompact_Icc.inter_right hK₀c
    refine ⟨insert x K₀, hK₀.insert x, ?_, fun ω t ht => ?_⟩
    · rintro y (rfl | hy)
      · exact self_mem_Ord hx
      · refine ⟨fun i => (hε n).trans_le (hy.1.1 i), fun i j hij => ?_⟩
        have := hy.2 i j hij
        have h2 : 0 < c * (x j - x i) := mul_pos (Real.exp_pos _) (by linarith)
        linarith
    · rcases eq_or_ne t 0 with rfl | ht0
      · left; exact funext fun i => (fr.alive ω).X_zero (hx i)
      right
      have hlt : ∀ s : ℝ≥0, s < t → ∀ i, ε n ≤ X (drive κ B ω) (x i) s ∧
          X (drive κ B ω) (x i) s * ε n ≤ 1 := fun s hs i =>
        of_gauge_lt (Semimart.abs_lt_of_lt_hitTime (hYc n) (hs.trans_le ht)) i
      have hle : ∀ s : ℝ≥0, s ≤ t → ∀ i, ε n ≤ X (drive κ B ω) (x i) s ∧
          X (drive κ B ω) (x i) s * ε n ≤ 1 := by
        intro s hs i
        rcases hs.eq_or_lt with rfl | hs
        · have hcl : IsClosed {r : ℝ≥0 | ε n ≤ X (drive κ B ω) (x i) r ∧
              X (drive κ B ω) (x i) r * ε n ≤ 1} :=
            (isClosed_le continuous_const (continuous_nn ((fr.alive ω).contOn (hx i)))).inter
              (isClosed_le ((continuous_nn ((fr.alive ω).contOn (hx i))).mul continuous_const)
                continuous_const)
          have h1 : closure (Iio s) ⊆ _ := closure_minimal (fun r hr => hlt r hr i) hcl
          rw [closure_Iio' ⟨0, pos_iff_ne_zero.2 ht0⟩] at h1
          exact h1 (mem_Iic.2 le_rfl)
        · exact hlt s hs i
      refine ⟨⟨fun i => (hle t le_rfl i).1, fun i => ?_⟩, fun i j hij => ?_⟩
      · exact (le_div_iff₀ (hε n)).2 (hle t le_rfl i).2
      · simp only [Xv]
        rw [(fr.alive ω).X_sub (hx i) (hx j) t.coe_nonneg, mul_comm]
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (neg_le_neg ?_)) (by linarith)
        have h2 : (∫ s in (0 : ℝ)..t, 2 / (X (drive κ B ω) (x j) s * X (drive κ B ω) (x i) s)) ≤
            ∫ _ in (0 : ℝ)..t, 2 / ε n ^ 2 := by
          refine intervalIntegral.integral_mono_on t.coe_nonneg
            (intervalIntegrable_of_Ici ((fr.alive ω).contOn_div_mul (hx j) (hx i) 2) le_rfl
              t.coe_nonneg) (by simp) fun s hs => ?_
          have h3 := (hle ⟨s, hs.1⟩ hs.2 i).1
          have h4 := (hle ⟨s, hs.1⟩ hs.2 j).1
          have hε' := hε n
          change ε n ≤ X (drive κ B ω) (x i) s at h3
          change ε n ≤ X (drive κ B ω) (x j) s at h4
          have h5 := hε'.le.trans h4
          rw [pow_two]
          gcongr
        refine h2.trans ?_
        rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_comm]
        have : (t : ℝ) ≤ T := by exact_mod_cast ht.trans (Semimart.hitTime_le _ _ _)
        gcongr
  · have hcp : IsCompact ((fun t : ℝ≥0 => Xv (drive κ B ω) x t) '' Icc 0 T) :=
      isCompact_Icc.image (continuous_pi fun i => continuous_nn ((fr.alive ω).contOn (hx i)))
    have hlo : ∃ δ > 0, ∀ t : ℝ≥0, t ≤ T → ∀ i, δ < X (drive κ B ω) (x i) t := by
      have h1 : ∀ i, ∃ δ > 0, ∀ t : ℝ≥0, t ≤ T → δ < X (drive κ B ω) (x i) t := fun i => by
        obtain ⟨δ, hδ, h⟩ := (fr.alive ω).exists_low (hx i) T.coe_nonneg
        exact ⟨δ, hδ, fun t ht => by linarith [h t ⟨t.coe_nonneg, ht⟩]⟩
      choose δ hδ h using h1
      rcases isEmpty_or_nonempty ι with he | hne
      · exact ⟨1, one_pos, fun _ _ i => (he.false i).elim⟩
      obtain ⟨i₀, hi₀⟩ := Finite.exists_min δ
      exact ⟨δ i₀, hδ i₀, fun t ht i => (hi₀ i).trans_lt (h i t ht)⟩
    obtain ⟨δ, hδ, hδl⟩ := hlo
    obtain ⟨M, hM⟩ := hcp.isBounded.exists_norm_le
    obtain ⟨n₀, hn₀⟩ := exists_nat_gt (max (1 / δ) M)
    refine ⟨n₀, fun n hn => ?_⟩
    by_contra hne
    have hlt : Semimart.hitTime (Y n) T ω < T := lt_of_le_of_ne (Semimart.hitTime_le _ _ _) hne
    set s := Semimart.hitTime (Y n) T ω with hs
    have hn1 : max (1 / δ) M < (n : ℝ) + 1 := by
      have : (n₀ : ℝ) ≤ n := by exact_mod_cast hn
      linarith
    have hnp : (0 : ℝ) < n + 1 := by positivity
    have h1 : |Y n s ω| < 1 := by
      refine gauge_lt fun i => ⟨?_, ?_⟩
      · refine lt_of_le_of_lt ?_ (hδl s hlt.le i)
        have := ((le_max_left _ _).trans_lt hn1)
        rw [div_lt_iff₀ hδ] at this
        simp only [ε]
        rw [div_le_iff₀ hnp]
        linarith
      · have h2 : Xv (drive κ B ω) x s i ≤ M :=
          (le_abs_self _).trans ((norm_le_pi_norm (Xv (drive κ B ω) x s) i).trans
            (hM _ ⟨s, ⟨zero_le, hlt.le⟩, rfl⟩))
        simp only [ε]
        rw [mul_one_div, div_lt_one hnp]
        exact h2.trans_lt ((le_max_right _ _).trans_lt hn1)
    have h2 := Semimart.coe_hitTime (Y n) T ω
    rw [← hs] at h2
    have h3 : MathFin.exitTime (Y n) 1 ω = (s : WithTop ℝ≥0) := by
      rcases min_choice (MathFin.exitTime (Y n) 1 ω) (T : WithTop ℝ≥0) with h | h
      · rw [h] at h2; exact h2.symm
      · rw [h] at h2; exact absurd (WithTop.coe_injective h2) hlt.ne
    obtain ⟨r, hr, hr1⟩ := (MathFin.exitTime_le_iff (hYc n) 1 s ω).1 h3.le
    rcases hr.2.eq_or_lt with rfl | hrs
    · have hr1' : (1 : ℝ) ≤ |Y n s ω| := by exact_mod_cast hr1
      linarith
    · have h4 := Semimart.abs_lt_of_lt_hitTime (hYc n) (hs ▸ hrs)
      have hr1' : (1 : ℝ) ≤ |Y n r ω| := by exact_mod_cast hr1
      linarith

end IGBlueprint.Lib.ExtZhan
