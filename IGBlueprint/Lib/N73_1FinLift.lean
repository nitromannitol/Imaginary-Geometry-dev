import IGBlueprint.Lib.N73_1FinJoin
import IGBlueprint.Lib.N20_0RecordMeas

/-! Reading the record of a joined ray from the first ray and the past of the
second one. The real lift of the driver is recovered from its circle values by
summing small arguments along dyadic partitions. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N73_1Fin

open IGBlueprint IGBlueprint.Lib.N20_0

theorem measurable_cis : Measurable cis := by
  have hc : Continuous cis := by unfold cis; fun_prop
  exact hc.measurable

def gridSum (c : ℝ → ℂ) (t : ℝ) (n : ℕ) : ℝ :=
  ∑ k ∈ Finset.range (2 ^ n), (c (t * ((k + 1 : ℕ) / 2 ^ n)) / c (t * ((k : ℕ) / 2 ^ n))).arg

/-- The continuous increment of the argument of a circle path, from time zero. -/
def liftM (c : ℝ → ℂ) (t : ℝ) : ℝ := limUnder atTop (gridSum c t)

theorem measurable_liftM (t : ℝ) : Measurable fun c : ℝ → ℂ => liftM c t := by
  refine (StronglyMeasurable.limUnder (l := atTop) (f := fun n (c : ℝ → ℂ) => gridSum c t n)
    fun n => ?_).measurable
  refine (Finset.measurable_sum _ fun k _ => ?_).stronglyMeasurable
  exact Complex.measurable_arg.comp ((measurable_pi_apply _).div (measurable_pi_apply _))

theorem arg_cis_div {x y : ℝ} (h : |x - y| < π) : (cis x / cis y).arg = x - y := by
  have he : cis x / cis y = Complex.exp ((x - y : ℝ) * Complex.I) := by
    unfold cis
    rw [← Complex.exp_sub]
    congr 1
    push_cast
    ring
  rw [he, Complex.arg_exp_mul_I]
  exact toIocMod_eq_self _ |>.2 ⟨by linarith [(abs_lt.1 h).1], by linarith [(abs_lt.1 h).2]⟩

theorem liftM_eq {U : ℝ → ℝ} (hU : Continuous U) (t : ℝ) :
    liftM (fun r => cis (U r)) t = U t - U 0 := by
  have hu := (isCompact_Icc (a := -|t|) (b := |t|)).uniformContinuousOn_of_continuous hU.continuousOn
  obtain ⟨δ, hδ, hδc⟩ := Metric.uniformContinuousOn_iff.1 hu π Real.pi_pos
  have hl : Tendsto (fun n : ℕ => |t| * (1 / 2 : ℝ) ^ n) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num)).const_mul |t|
  have hev : ∀ᶠ n in atTop, gridSum (fun r => cis (U r)) t n = U t - U 0 := by
    filter_upwards [hl.eventually (Iio_mem_nhds hδ)] with n hn
    have hp : (0 : ℝ) < 2 ^ n := by positivity
    have hmem (k : ℕ) (hk : k ≤ 2 ^ n) : t * ((k : ℕ) / 2 ^ n) ∈ Icc (-|t|) |t| := by
      rw [mem_Icc, ← abs_le, abs_mul]
      refine mul_le_of_le_one_right (abs_nonneg _) ?_
      rw [abs_of_nonneg (by positivity), div_le_one hp]
      exact_mod_cast hk
    have hterm : gridSum (fun r => cis (U r)) t n =
        ∑ k ∈ Finset.range (2 ^ n), (U (t * ((k + 1 : ℕ) / 2 ^ n)) - U (t * ((k : ℕ) / 2 ^ n))) := by
      refine Finset.sum_congr rfl fun k hk => arg_cis_div ?_
      have hk' : k + 1 ≤ 2 ^ n := Finset.mem_range.1 hk
      refine hδc _ (hmem _ hk') _ (hmem _ (Nat.le_of_succ_le hk')) ?_
      rw [Real.dist_eq, ← mul_sub, abs_mul]
      have : ((k + 1 : ℕ) : ℝ) / 2 ^ n - (k : ℕ) / 2 ^ n = (1 / 2 : ℝ) ^ n := by
        rw [← sub_div, one_div_pow]
        push_cast
        ring
      rw [this, abs_of_nonneg (show (0 : ℝ) ≤ (1 / 2) ^ n by positivity)]
      exact hn
    rw [hterm, Finset.sum_range_sub (fun k => U (t * ((k : ℕ) / 2 ^ n)))]
    congr 2
    · push_cast
      rw [div_self hp.ne', mul_one]
    · simp
  exact (tendsto_const_nhds.congr' (hev.mono fun _ h => h.symm)).limUnder_eq

/-! ### The record of a joined ray -/

abbrev PastP := ℝ → ℂ × ℝ × ℂ

def recU (s : ℝ) (x : PlaneRay × PastP) (t : ℝ) : ℝ :=
  if t ≤ s then x.1.U t else x.1.U s + liftM (fun r => (x.2 r).1) (t - s)

def recX (s : ℝ) (x : PlaneRay × PastP) (t : ℝ) : ℝ :=
  if t ≤ s then x.1.X t else (x.2 (t - s)).2.1

/-- The past at time `T` of the joined ray. -/
def joinPast (s T : ℝ) (x : PlaneRay × PastP) : PastP := fun r =>
  (cis (recU s x (min r T)), recX s x (min r T), exteriorTipM (recU s x) (min r T))

theorem measurable_recU (s : ℝ) : Measurable (recU s) := by
  refine Measurable.of_eval fun t => ?_
  have hU (r : ℝ) : Measurable fun x : PlaneRay × PastP => x.1.U r :=
    (measurable_pi_apply r).comp (measurable_planeU.comp measurable_fst)
  unfold recU
  by_cases ht : t ≤ s
  · simp only [ht, if_true]; exact hU t
  · simp only [ht, if_false]
    refine (hU s).add ((measurable_liftM (t - s)).comp (Measurable.of_eval fun r => ?_))
    exact measurable_fst.comp ((measurable_pi_apply r).comp measurable_snd)

theorem measurable_recX (s t : ℝ) : Measurable fun x => recX s x t := by
  unfold recX
  by_cases ht : t ≤ s
  · simp only [ht, if_true]
    exact (measurable_pi_apply t).comp (measurable_planeX.comp measurable_fst)
  · simp only [ht, if_false]
    exact measurable_fst.comp (measurable_snd.comp ((measurable_pi_apply (t - s)).comp measurable_snd))

theorem measurable_joinPast (s T : ℝ) : Measurable (joinPast s T) := by
  refine Measurable.of_eval fun r => ?_
  exact (measurable_cis.comp ((measurable_pi_apply _).comp (measurable_recU s))).prodMk
    ((measurable_recX s _).prodMk ((measurable_exteriorTipM _).comp (measurable_recU s)))

variable {e a : PlaneRay} {s : ℝ}

theorem recU_eq (ha : Continuous a.U) {v : ℝ} (hv : 0 ≤ v) :
    recU s (e, a.past v) = joinU e.U s (fun r => a.U (min r v)) := by
  funext t
  unfold recU joinU
  by_cases ht : t ≤ s
  · simp only [ht, if_true]
  · simp only [ht, if_false]
    have := liftM_eq (U := fun r => a.U (min r v)) (ha.comp (continuous_id.min continuous_const)) (t - s)
    simp only [PlaneRay.past]
    rw [this]

theorem joinPast_eq (he : e.generated) (ha : a.generated) (h : st s e = st 0 a) {v : ℝ} (hv : 0 ≤ v) :
    joinPast s (s + v) (e, a.past v) = (join e s a).past (s + v) := by
  have hUe := (continuous_of_generated he).1
  have hUa := (continuous_of_generated ha).1
  have hcut : ∀ t ≤ s + v, joinU e.U s (fun r => a.U (min r v)) t = joinU e.U s a.U t := by
    intro t ht
    unfold joinU
    split_ifs
    · rfl
    · simp only [min_eq_left hv, min_eq_left (show t - s ≤ v by linarith)]
  funext r
  have hr : min r (s + v) ≤ s + v := min_le_right _ _
  have h1 : recU s (e, a.past v) (min r (s + v)) = (join e s a).U (min r (s + v)) := by
    rw [recU_eq hUa hv]; exact hcut _ hr
  have h2 : recX s (e, a.past v) (min r (s + v)) = (join e s a).X (min r (s + v)) := by
    change recX s _ _ = joinX e.X s a.X _
    unfold recX joinX PlaneRay.past
    split_ifs
    · rfl
    · simp only [min_eq_left (show min r (s + v) - s ≤ v by linarith)]
  have h3 : exteriorTipM (recU s (e, a.past v)) (min r (s + v)) = (join e s a).η (min r (s + v)) := by
    refine exteriorTipM_of_prefix (join_generated he ha h) ?_ fun t ht => ?_
    · rw [recU_eq hUa hv]
      exact continuous_joinU hUe (hUa.comp (continuous_id.min continuous_const)) s
    · rw [recU_eq hUa hv, hcut t (ht.trans hr)]
      rfl
  change (cis _, _, _) = (cis _, _, _)
  rw [h1, h2, h3]

/-! ### Records read from pasts -/

/-- The state at the end of a past. -/
def stP (v : ℝ) (p : PastP) : ℂ × ℝ := ((p v).1, (p v).2.1)

theorem measurable_stP (v : ℝ) : Measurable (stP v) :=
  (measurable_fst.comp (measurable_pi_apply v)).prodMk
    (measurable_fst.comp (measurable_snd.comp (measurable_pi_apply v)))

theorem measurable_st (v : ℝ) : Measurable (st v) :=
  (measurable_cis.comp ((measurable_pi_apply v).comp measurable_planeU)).prodMk
    ((measurable_pi_apply v).comp measurable_planeX)

theorem stP_past (a : PlaneRay) {u v : ℝ} (h : u ≤ v) : stP u (a.past v) = st u a := by
  simp only [stP, PlaneRay.past, min_eq_left h, st]

/-- The initial word of the future as a function of the state. -/
def word (ρ : ℝ) (z : ℂ × ℝ) : CircleWord := CircleWord.reciprocal (-z.1.arg) (-z.1.arg - z.2) ρ

theorem measurable_word' (ρ : ℝ) : Measurable (word ρ) := by
  have h : Measurable fun z : ℂ × ℝ => -z.1.arg := (Complex.measurable_arg.comp measurable_fst).neg
  exact (measurable_reciprocalWord ρ).comp (h.prodMk (h.sub measurable_snd))

theorem initial_eq (a : PlaneRay) (ρ v : ℝ) : a.initial ρ v = word ρ (st v a) := rfl

def recOf (ρ v : ℝ) (p : PastP) : PlaneRecord := (v, p, word ρ (stP v p))

theorem measurable_recOf (ρ v : ℝ) : Measurable (recOf ρ v) :=
  measurable_const.prodMk (measurable_id.prodMk ((measurable_word' ρ).comp (measurable_stP v)))

theorem recOf_past (a : PlaneRay) (ρ v : ℝ) : recOf ρ v (a.past v) = a.record ρ v := by
  unfold recOf PlaneRay.record
  rw [stP_past a le_rfl, initial_eq]

end IGBlueprint.Lib.N73_1Fin
