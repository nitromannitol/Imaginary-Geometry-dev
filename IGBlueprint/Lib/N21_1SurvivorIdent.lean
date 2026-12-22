import IGBlueprint.Lib.N21_1SurvivorProb

/-!
# Node 21.1, survivor mean: identification of a limit in probability along random subsequences

`ident`: let `L n → I` in probability and let finitely many of the variables `Q l n` at a time be
close to `σ l` in probability. If on `G` the difference `L n - S n` is dominated, up to a small
constant, by a variable which is small in probability, and along each path in `G` and each
subsequence with `Q l → σ l` the sums `S` converge to `R`, then `I = R` almost surely on `G`.
Nothing is assumed about the measurability of `G`, `S` or `R`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N21_1Survivor

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}

theorem ident {G : Set Ω} {R I : Ω → ℝ} {L S : ℕ → Ω → ℝ} {Q : ℕ → ℕ → Ω → ℝ} {σ : ℕ → ℝ}
    (hL : TendstoInMeasure P L atTop I)
    (hQ : ∀ l, TendstoInMeasure P (Q l) atTop fun _ => σ l)
    (hD : ∀ δ : ℝ, 0 < δ → ∀ η : ℝ≥0∞, 0 < η → ∃ E : ℕ → Ω → ℝ,
      (∀ n, P {ω | δ ≤ |E n ω|} ≤ η) ∧ ∀ ω ∈ G, ∀ᶠ n in atTop, |L n ω - S n ω| ≤ |E n ω| + δ)
    (hpath : ∀ ω ∈ G, ∀ f : ℕ → ℕ, Tendsto f atTop atTop →
      (∀ l, Tendsto (fun k => Q l (f k) ω) atTop (𝓝 (σ l))) →
        Tendsto (fun k => S (f k) ω) atTop (𝓝 (R ω))) :
    ∀ᵐ ω ∂P, ω ∈ G → I ω = R ω := by
  rw [tendstoInMeasure_iff_dist] at hL
  simp_rw [tendstoInMeasure_iff_dist] at hQ
  let d (m : ℕ) : ℝ := 1/((m:ℝ)+1)
  have hd (m : ℕ) : 0 < d m := by positivity
  let E (m n : ℕ) : Set Ω := {ω | |L n ω - I ω| < d m ∧ |L n ω - S n ω| ≤ 2 * d m ∧
    ∀ l ∈ Finset.range (m+1), |Q l n ω - σ l| < d m}
  have hE (m : ℕ) : ∀ᵐ ω ∂P, ω ∈ G → ∃ᶠ n in atTop, ω ∈ E m n := by
    refine ae_frequently fun η hη => ?_
    have hη2 : 0 < η/2 := ENNReal.half_pos hη.ne'
    obtain ⟨F, hF, hFG⟩ := hD (d m) (hd m) (η/2) hη2
    let a (n : ℕ) : ℝ≥0∞ := P {ω | d m ≤ dist (L n ω) (I ω)} +
      ∑ l ∈ Finset.range (m+1), P {ω | d m ≤ dist (Q l n ω) (σ l)}
    have ha : Tendsto a atTop (𝓝 0) := by
      have h1 := (hL (d m) (hd m)).add (tendsto_finsetSum (Finset.range (m+1))
        fun l _ => hQ l (d m) (hd m))
      simpa using h1
    refine ⟨fun n => ({ω | d m ≤ dist (L n ω) (I ω)} ∪
      ⋃ l ∈ Finset.range (m+1), {ω | d m ≤ dist (Q l n ω) (σ l)}) ∪ {ω | d m ≤ |F n ω|}, ?_, ?_⟩
    · filter_upwards [ha.eventually (gt_mem_nhds hη2)] with n hn
      refine (measure_union_le _ _).trans (((add_le_add (?_ : _ ≤ a n) (hF n)).trans
        (add_le_add_left hn.le _)).trans_eq (ENNReal.add_halves η))
      exact (measure_union_le _ _).trans (add_le_add le_rfl (measure_biUnion_finset_le _ _))
    · intro ω hω
      filter_upwards [hFG ω hω] with n hn hV
      simp only [mem_union, mem_iUnion, not_or, not_exists, mem_ofPred_eq, not_le, Real.dist_eq] at hV
      exact ⟨hV.1.1, hn.trans (by linarith [hV.2]), fun l hl => hV.1.2 l hl⟩
  filter_upwards [ae_all_iff.2 hE] with ω hω hG
  have hc (m : ℕ) : ∃ n, m ≤ n ∧ ω ∈ E m n := (frequently_atTop.1 (hω m hG)) m
  choose f hf hfE using hc
  have hfT : Tendsto f atTop atTop := tendsto_atTop_mono hf tendsto_id
  have hd0 : Tendsto d atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hLI : Tendsto (fun k => L (f k) ω) atTop (𝓝 (I ω)) :=
    tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg)
      (fun k => (hfE k).1.le) hd0)
  have hLS : Tendsto (fun k => L (f k) ω - S (f k) ω) atTop (𝓝 0) :=
    squeeze_zero_norm (fun k => (hfE k).2.1) (by simpa using hd0.const_mul 2)
  have hQf (l : ℕ) : Tendsto (fun k => Q l (f k) ω) atTop (𝓝 (σ l)) := by
    refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg)
      ?_ hd0)
    filter_upwards [eventually_ge_atTop l] with k hk
    exact ((hfE k).2.2 l (Finset.mem_range.2 (Nat.lt_succ_of_le hk))).le
  have hS := hpath ω hG f hfT hQf
  have := hLI.sub hLS
  simp only [sub_sub_cancel, sub_zero] at this
  exact tendsto_nhds_unique this hS

/-! ### Block averages against left-point values -/

open IGBlueprint.Lib.N2_2Ito IGBlueprint.Lib.N2_2Avg

/-- Truncation at level `ε`. -/
def clip (ε x : ℝ) : ℝ := max (-ε) (min ε x)

theorem abs_clip_le {ε : ℝ} (hε : 0 ≤ ε) (x : ℝ) : |clip ε x| ≤ ε :=
  abs_le.2 ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩

theorem clip_eq {ε x : ℝ} (h : |x| ≤ ε) : clip ε x = x := by
  obtain ⟨h1, h2⟩ := abs_le.1 h
  rw [clip, min_eq_right h2, max_eq_right h1]

theorem continuous_clip (ε : ℝ) : Continuous (clip ε) := by unfold clip; fun_prop

/-- The truncated difference of the block average and the left-point value. -/
def diffC (ε : ℝ) (n : ℕ) (g : ℝ → ℝ) (i : ℕ) : ℝ :=
  if i = 0 then 0 else clip ε (avgB n g i - g (grid n i))

theorem abs_diffC_le {ε : ℝ} (hε : 0 ≤ ε) (n : ℕ) (g : ℝ → ℝ) (i : ℕ) : |diffC ε n g i| ≤ ε := by
  unfold diffC
  split_ifs
  · simpa using hε
  · exact abs_clip_le hε _

theorem abs_avgB_sub_le {T ε δ : ℝ} {g : ℝ → ℝ} (hg : ContinuousOn g (Icc 0 T))
    (hδ : ∀ u ∈ Icc 0 T, ∀ v ∈ Icc 0 T, |u - v| ≤ δ → |g u - g v| ≤ ε) {n i : ℕ}
    (hn : mesh n ≤ δ) (hi : i ≠ 0) (hiT : grid n i ≤ T) :
    |avgB n g i - g (grid n i)| ≤ ε := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi
  have h1 : grid n (j+1) = grid n j + mesh n := grid_succ n j
  have hm := mesh_pos n
  have hle : grid n j ≤ grid n (j+1) := by linarith
  have hsub : Icc (grid n j) (grid n (j+1)) ⊆ Icc 0 T := Icc_subset_Icc (grid_nonneg n j) hiT
  have hint : IntervalIntegrable g volume (grid n j) (grid n (j+1)) :=
    (hg.mono hsub).intervalIntegrable_of_Icc hle
  have hb := intervalIntegral.norm_integral_le_of_norm_le_const (a := grid n j) (b := grid n (j+1))
    (f := fun u => g u - g (grid n (j+1))) (C := ε) fun u hu => by
      rw [uIoc_of_le hle] at hu
      refine hδ u (hsub (Ioc_subset_Icc_self hu)) _ (hsub (right_mem_Icc.2 hle)) ?_
      rw [abs_le]
      constructor <;> linarith [hu.1, hu.2]
  rw [intervalIntegral.integral_sub hint intervalIntegrable_const, intervalIntegral.integral_const,
    h1, add_sub_cancel_left, abs_of_pos hm, Real.norm_eq_abs, smul_eq_mul, ← h1] at hb
  have e : avgB n g (j+1) - g (grid n (j+1)) =
      ((∫ u in grid n j..grid n (j+1), g u) - mesh n * g (grid n (j+1))) / mesh n := by
    unfold avgB
    rw [Nat.add_sub_cancel]
    field_simp
  rw [Nat.succ_eq_add_one, e, abs_div, abs_of_pos hm, div_le_iff₀ hm]
  exact hb

/-- For a continuous integrand and motion, the block-average sum stopped at `T` is the left-point
sum plus the truncated error sum plus a small term. -/
theorem eventually_avg_sum {T ε δ : ℝ} (hT : 0 ≤ T) (hε : 0 < ε) (hδ : 0 < δ) {g β : ℝ → ℝ}
    (hg : ContinuousOn g (Icc 0 T)) (hβ : ContinuousOn β (Icc 0 T)) :
    ∀ᶠ n in atTop,
      |∑ i ∈ Finset.range ((n+1)^2), avgB n g i * (β (min (grid n (i+1)) T) - β (min (grid n i) T)) -
        ∑ i ∈ Finset.range ((n+1)^2), g (min (grid n i) T) *
          (β (min (grid n (i+1)) T) - β (min (grid n i) T))| ≤
      |∑ i ∈ Finset.range ((n+1)^2), diffC ε n g i *
        (β (min (grid n (i+1)) T) - β (min (grid n i) T))| + δ := by
  obtain ⟨δ', hδ', hu⟩ := Metric.uniformContinuousOn_iff_le.1
    (isCompact_Icc.uniformContinuousOn_of_continuous hg) ε hε
  have hm0 : Tendsto mesh atTop (𝓝 0) := by
    exact (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).congr fun n => one_div _
  have hz : Tendsto (fun n => g 0 * (β (min (mesh n) T) - β 0)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n => min (mesh n) T) atTop (𝓝[Icc 0 T] 0) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun n =>
        ⟨le_min (mesh_pos n).le hT, min_le_right _ _⟩⟩
      simpa [hT] using hm0.min (tendsto_const_nhds (x := T))
    have h2 := (hβ 0 (left_mem_Icc.2 hT)).tendsto.comp h1
    have h3 := (h2.sub_const (β 0)).const_mul (g 0)
    simpa using h3
  filter_upwards [hm0.eventually (ge_mem_nhds hδ'), (tendsto_iff_dist_tendsto_zero.1 hz).eventually
    (ge_mem_nhds hδ)] with n hn hn0
  have hpos : 0 < (n+1)^2 := by positivity
  have key : ∑ i ∈ Finset.range ((n+1)^2), avgB n g i *
      (β (min (grid n (i+1)) T) - β (min (grid n i) T)) -
        ∑ i ∈ Finset.range ((n+1)^2), g (min (grid n i) T) *
          (β (min (grid n (i+1)) T) - β (min (grid n i) T)) =
      ∑ i ∈ Finset.range ((n+1)^2), diffC ε n g i *
        (β (min (grid n (i+1)) T) - β (min (grid n i) T)) -
      g 0 * (β (min (mesh n) T) - β 0) := by
    have e0 : g 0 * (β (min (mesh n) T) - β 0) = ∑ i ∈ Finset.range ((n+1)^2),
        if i = 0 then g 0 * (β (min (mesh n) T) - β 0) else 0 := by
      rw [Finset.sum_ite_eq' , ite_eq_left (Finset.mem_range.2 hpos)]
    rw [e0, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hi : i = 0
    · subst hi
      rw [ite_eq_left rfl, avgB_zero, diffC, ite_eq_left rfl, grid_zero, grid_succ, grid_zero, zero_add,
        min_eq_left hT]
    · rw [ite_eq_right hi, sub_zero, ← sub_mul]
      rcases le_total T (grid n i) with h | h
      · rw [min_eq_right h, min_eq_right (h.trans (grid_mono n (Nat.le_succ i))), sub_self, mul_zero,
          mul_zero]
      · rw [min_eq_left h, diffC, ite_eq_right hi, clip_eq (abs_avgB_sub_le hg (fun u hu' v hv h =>
          hu u hu' v hv h) hn hi h)]
  rw [key]
  refine (abs_sub _ _).trans (add_le_add le_rfl ?_)
  simpa [Real.dist_eq] using hn0

end IGBlueprint.Lib.N21_1Survivor
