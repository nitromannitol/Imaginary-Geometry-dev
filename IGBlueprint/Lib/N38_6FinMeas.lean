import IGBlueprint.Lib.N38_6FinDefs
import IGBlueprint.Lib.N20_1T

/-!
# Node 38.6: the disk statement is a measurable property of the driver

`exists_vis_set`: the drivers with `k + 1` visits of a point in a closed set (a zero set, which may depend on the driver) are
a measurable set, up to drivers which do not generate. The visits have times in a compact set of tuples with gaps bounded
below, so a countable dense set of tuples decides (`attain_iff`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N38_6Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N23_1Fin (AllGen)

/-- On a compact space a nonnegative continuous function has a zero when it is small at points of a dense set. -/
theorem attain_iff {T : Type*} [TopologicalSpace T] [CompactSpace T] {S : Set T} (hS : Dense S) {f : T → ℝ}
    (hf : Continuous f) : (∀ m : ℕ, ∃ t ∈ S, f t < 1 / ((m : ℝ) + 1)) ↔ ∃ t, f t ≤ 0 := by
  constructor
  · intro h
    obtain ⟨t₁, -, -⟩ := h 0
    obtain ⟨t₀, -, ht₀⟩ := isCompact_univ.exists_isMinOn ⟨t₁, mem_univ _⟩ hf.continuousOn
    refine ⟨t₀, ?_⟩
    by_contra! hp
    obtain ⟨m, hm⟩ := exists_nat_one_div_lt hp
    obtain ⟨t, -, ht⟩ := h m
    exact absurd (ht₀ (mem_univ t) : f t₀ ≤ f t) (not_le.2 (ht.trans hm))
  · rintro ⟨t, ht⟩ m
    have hm : (0 : ℝ) < 1 / ((m : ℝ) + 1) := by positivity
    obtain ⟨s, hs, h⟩ := hS.exists_mem_open (isOpen_Iio.preimage hf) ⟨t, ht.trans_lt hm⟩
    exact ⟨s, hs, h⟩

/-- Ordered times up to `n` with gaps at least `1 / (n + 1)`. -/
def Times (k n : ℕ) : Set (Fin (k + 1) → ℝ≥0) :=
  {t | (∀ i, t i ≤ n) ∧ ∀ i j, i < j → t i + 1 / ((n : ℝ≥0) + 1) ≤ t j}

theorem isCompact_Times (k n : ℕ) : IsCompact (Times k n) := by
  have h1 : IsCompact (Set.pi univ fun _ : Fin (k + 1) => Icc (0 : ℝ≥0) n) := isCompact_univ_pi fun _ => isCompact_Icc
  refine h1.of_isClosed_subset ?_ fun t ht i _ => ⟨bot_le, ht.1 i⟩
  have e : Times k n = (⋂ i, {t | t i ≤ (n : ℝ≥0)}) ∩
      ⋂ i, ⋂ j, ⋂ _ : i < j, {t : Fin (k + 1) → ℝ≥0 | t i + 1 / ((n : ℝ≥0) + 1) ≤ t j} := by
    ext t; simp [Times]
  rw [e]
  refine (isClosed_iInter fun i => isClosed_le (continuous_apply i) continuous_const).inter
    (isClosed_iInter fun i => isClosed_iInter fun j => isClosed_iInter fun _ => ?_)
  exact isClosed_le ((continuous_apply i).add continuous_const) (continuous_apply j)

theorem mem_Times {k : ℕ} {t : Fin (k + 1) → ℝ≥0} (ht : StrictMono t) : ∃ n, t ∈ Times k n := by
  have h1 : ∀ i, ∀ᶠ n : ℕ in atTop, t i ≤ n := fun i => by
    obtain ⟨N, hN⟩ := exists_nat_ge (t i)
    filter_upwards [eventually_ge_atTop N] with n hn
    exact hN.trans (by exact_mod_cast hn)
  have h2 : ∀ i j, i < j → ∀ᶠ n : ℕ in atTop, t i + 1 / ((n : ℝ≥0) + 1) ≤ t j := fun i j hij => by
    have hpos : (0 : ℝ) < (t j : ℝ) - t i := sub_pos.2 (NNReal.coe_lt_coe.2 (ht hij))
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt hpos
    filter_upwards [eventually_ge_atTop N] with n hn
    rw [← NNReal.coe_le_coe]
    push_cast
    have h3 : 1 / ((n : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.succ_le_succ hn)
    linarith
  have h3 : ∀ᶠ n : ℕ in atTop, ∀ i j, i < j → t i + 1 / ((n : ℝ≥0) + 1) ≤ t j := by
    refine eventually_all.2 fun i => eventually_all.2 fun j => ?_
    by_cases hij : i < j
    · exact (h2 i j hij).mono fun n hn _ => hn
    · exact .of_forall fun n h => absurd h hij
  exact ((eventually_all.2 h1).and h3).exists

/-- **Visits of a closed set.** -/
theorem exists_vis_set (k : ℕ) (c : Angle → ℂ → ℝ) (hm : Measurable (Function.uncurry c)) (h0 : ∀ W z, 0 ≤ c W z)
    (hc : ∀ W, Continuous (c W)) :
    ∃ S : Set Angle, MeasurableSet S ∧ ∀ W, AllGen W → (W ∈ S ↔ ∃ z, c W z ≤ 0 ∧ Vis W (k + 1) z) := by
  let F : Angle → (Fin (k + 1) → ℝ≥0) → ℝ := fun W t =>
    ∑ i, ‖N20_1T.tipM (t i) W - N20_1T.tipM (t 0) W‖ + c W (N20_1T.tipM (t 0) W)
  have hFm : ∀ t, Measurable fun W => F W t := fun t => by
    refine (Finset.measurable_sum _ fun i _ => ((N20_1T.measurable_tipM _).sub (N20_1T.measurable_tipM _)).norm).add ?_
    exact hm.comp (measurable_id.prodMk (N20_1T.measurable_tipM _))
  have hd : ∀ n, ∃ D : Set (Times k n), D.Countable ∧ Dense D := fun n =>
    TopologicalSpace.exists_countable_dense _
  choose D hDc hDd using hd
  refine ⟨⋃ n, ⋂ m : ℕ, ⋃ t ∈ D n, {W | F W t.1 < 1 / ((m : ℝ) + 1)}, ?_, fun W hA => ?_⟩
  · exact .iUnion fun n => .iInter fun m => .biUnion (hDc n) fun t _ => measurableSet_lt (hFm _) measurable_const
  have hF : ∀ t, F W t = ∑ i, ‖radialTip W (t i) - radialTip W (t 0)‖ + c W (radialTip W (t 0)) := fun t => by
    simp only [F, N20_1T.tipM_eq hA.cont (hA.gen0 _)]
  have hFc : Continuous fun t => F W t := by
    simp only [hF]
    have h1 : ∀ i : Fin (k + 1), Continuous fun t : Fin (k + 1) → ℝ≥0 => radialTip W (t i) := fun i =>
      hA.tip0.comp (continuous_apply i)
    exact (continuous_finsetSum _ fun i _ => ((h1 i).sub (h1 0)).norm).add ((hc W).comp (h1 0))
  have key : ∀ t, F W t ≤ 0 ↔ (∀ i, radialTip W (t i) = radialTip W (t 0)) ∧ c W (radialTip W (t 0)) ≤ 0 := fun t => by
    rw [hF]
    have h1 : ∀ i ∈ Finset.univ, 0 ≤ ‖radialTip W (t i) - radialTip W (t 0)‖ := fun i _ => norm_nonneg _
    have h2 := Finset.sum_nonneg h1
    have h3 := h0 W (radialTip W (t 0))
    constructor
    · intro h
      have h4 := (Finset.sum_eq_zero_iff_of_nonneg h1).1 (by linarith)
      exact ⟨fun i => sub_eq_zero.1 (norm_eq_zero.1 (h4 i (Finset.mem_univ i))), by linarith⟩
    · rintro ⟨h4, h5⟩
      have h6 : ∑ i, ‖radialTip W (t i) - radialTip W (t 0)‖ = 0 := Finset.sum_eq_zero fun i _ => by rw [h4 i]; simp
      rw [h6]; linarith
  have hat : ∀ n, (∀ m : ℕ, ∃ t ∈ D n, F W t.1 < 1 / ((m : ℝ) + 1)) ↔ ∃ t : Times k n, F W t.1 ≤ 0 := fun n => by
    have : CompactSpace (Times k n) := isCompact_iff_compactSpace.1 (isCompact_Times k n)
    exact attain_iff (hDd n) (hFc.comp continuous_subtype_val)
  simp only [mem_iUnion, mem_iInter, mem_ofPred_eq, exists_prop, hat, key]
  constructor
  · rintro ⟨n, t, h1, h2⟩
    refine ⟨_, h2, t.1, fun i j hij => ?_, h1⟩
    have h3 : (0 : ℝ≥0) < 1 / ((n : ℝ≥0) + 1) := by positivity
    exact (lt_add_of_pos_right _ h3).trans_le (t.2.2 i j hij)
  · rintro ⟨z, hz, t, htm, ht⟩
    obtain ⟨n, hn⟩ := mem_Times htm
    exact ⟨n, ⟨t, hn⟩, fun i => (ht i).trans (ht 0).symm, by rw [ht 0]; exact hz⟩

theorem continuous_cis' : Continuous cis := by unfold cis; fun_prop

/-- **The disk statement is measurable.** -/
theorem exists_mul_set (m : ℕ) : ∃ S : Set Angle, MeasurableSet S ∧ ∀ W, AllGen W → (W ∈ S ↔ Mul W m) := by
  let e : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
  have he : ∀ n, 0 < e n := fun n => by positivity
  let c₁ : ℕ → Angle → ℂ → ℝ := fun n _ z => max 0 (e n - ‖z‖) + max 0 (‖z‖ - (1 - e n))
  let c₂ : ℕ → Angle → ℂ → ℝ := fun n W z => |‖z‖ - 1| + max 0 (e n - ‖z - cis (W 0)‖)
  have hW0 : Measurable fun p : Angle × ℂ => cis (p.1 0) :=
    continuous_cis'.measurable.comp ((measurable_pi_apply 0).comp measurable_fst)
  have h1 : ∀ k n, ∃ S : Set Angle, MeasurableSet S ∧ ∀ W, AllGen W → (W ∈ S ↔ ∃ z, c₁ n W z ≤ 0 ∧ Vis W (k + 1) z) :=
    fun k n => exists_vis_set k (c₁ n) (by
      have h : Continuous fun z : ℂ => max 0 (e n - ‖z‖) + max 0 (‖z‖ - (1 - e n)) := by fun_prop
      exact h.measurable.comp measurable_snd) (fun W z => by positivity) (fun W => by
      show Continuous fun z : ℂ => max 0 (e n - ‖z‖) + max 0 (‖z‖ - (1 - e n))
      fun_prop)
  have h2 : ∀ k n, ∃ S : Set Angle, MeasurableSet S ∧ ∀ W, AllGen W → (W ∈ S ↔ ∃ z, c₂ n W z ≤ 0 ∧ Vis W (k + 1) z) :=
    fun k n => exists_vis_set k (c₂ n) (by
      show Measurable fun p : Angle × ℂ => |‖p.2‖ - 1| + max 0 (e n - ‖p.2 - cis (p.1 0)‖)
      exact ((measurable_snd.norm.sub_const 1).abs).add
        (measurable_const.max (measurable_const.sub (measurable_snd.sub hW0).norm))) (fun W z => by positivity) (fun W => by
      show Continuous fun z : ℂ => |‖z‖ - 1| + max 0 (e n - ‖z - cis (W 0)‖)
      fun_prop)
  choose S₁ hm₁ hS₁ using h1
  choose S₂ hm₂ hS₂ using h2
  have g1 : ∀ z : ℂ, (∃ n, max 0 (e n - ‖z‖) + max 0 (‖z‖ - (1 - e n)) ≤ 0) ↔ z ∈ D ∧ z ≠ 0 := fun z => by
    constructor
    · rintro ⟨n, hn⟩
      have a1 := le_max_left (0 : ℝ) (e n - ‖z‖)
      have a2 := le_max_right (0 : ℝ) (e n - ‖z‖)
      have a3 := le_max_left (0 : ℝ) (‖z‖ - (1 - e n))
      have a4 := le_max_right (0 : ℝ) (‖z‖ - (1 - e n))
      have := he n
      exact ⟨mem_ball_zero_iff.2 (by linarith), norm_pos_iff.1 (by linarith)⟩
    · rintro ⟨h3, h4⟩
      have h5 : 0 < min ‖z‖ (1 - ‖z‖) := lt_min (norm_pos_iff.2 h4) (sub_pos.2 (mem_ball_zero_iff.1 h3))
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt h5
      have h6 : e n < min ‖z‖ (1 - ‖z‖) := hn
      refine ⟨n, ?_⟩
      rw [max_eq_left (by linarith [min_le_left ‖z‖ (1 - ‖z‖)]), max_eq_left (by linarith [min_le_right ‖z‖ (1 - ‖z‖)]), add_zero]
  have g2 : ∀ (W : Angle) (z : ℂ), (∃ n, |‖z‖ - 1| + max 0 (e n - ‖z - cis (W 0)‖) ≤ 0) ↔ z ∈ circle ∧ z ≠ cis (W 0) :=
    fun W z => by
    constructor
    · rintro ⟨n, hn⟩
      have a1 := abs_nonneg (‖z‖ - 1)
      have a2 := le_max_left (0 : ℝ) (e n - ‖z - cis (W 0)‖)
      have a3 := le_max_right (0 : ℝ) (e n - ‖z - cis (W 0)‖)
      have := he n
      refine ⟨mem_sphere_zero_iff_norm.2 (sub_eq_zero.1 (abs_eq_zero.1 (by linarith))), fun h => ?_⟩
      have a4 : (0 : ℝ) < ‖z - cis (W 0)‖ := by linarith
      rw [h, sub_self, norm_zero] at a4
      exact lt_irrefl _ a4
    · rintro ⟨h3, h4⟩
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt (norm_pos_iff.2 (sub_ne_zero.2 h4))
      have h6 : e n < ‖z - cis (W 0)‖ := hn
      refine ⟨n, ?_⟩
      rw [mem_sphere_zero_iff_norm.1 h3, sub_self, abs_zero, max_eq_left (by linarith), add_zero]
  refine ⟨(⋃ n, S₁ (m + 1) n)ᶜ ∩ (⋃ n, S₁ m n) ∩ (⋃ n, S₂ m n)ᶜ,
    ((MeasurableSet.iUnion fun n => hm₁ _ n).compl.inter (.iUnion fun n => hm₁ _ n)).inter
      (MeasurableSet.iUnion fun n => hm₂ _ n).compl, fun W hA => ?_⟩
  have k1 : ∀ k, (W ∈ ⋃ n, S₁ k n) ↔ ∃ z ∈ D, z ≠ 0 ∧ Vis W (k + 1) z := fun k => by
    simp only [mem_iUnion, hS₁ k _ W hA]
    constructor
    · rintro ⟨n, z, h3, h4⟩
      have h5 := (g1 z).1 ⟨n, h3⟩
      exact ⟨z, h5.1, h5.2, h4⟩
    · rintro ⟨z, h3, h4, h5⟩
      obtain ⟨n, hn⟩ := (g1 z).2 ⟨h3, h4⟩
      exact ⟨n, z, hn, h5⟩
  have k2 : (W ∈ ⋃ n, S₂ m n) ↔ ∃ z ∈ circle, z ≠ cis (W 0) ∧ Vis W (m + 1) z := by
    simp only [mem_iUnion, hS₂ m _ W hA]
    constructor
    · rintro ⟨n, z, h3, h4⟩
      have h5 := (g2 W z).1 ⟨n, h3⟩
      exact ⟨z, h5.1, h5.2, h4⟩
    · rintro ⟨z, h3, h4, h5⟩
      obtain ⟨n, hn⟩ := (g2 W z).2 ⟨h3, h4⟩
      exact ⟨n, z, hn, h5⟩
  rw [mem_inter_iff, mem_inter_iff, mem_compl_iff, mem_compl_iff, k1, k1, k2]
  constructor
  · rintro ⟨⟨h3, h4⟩, h5⟩
    exact ⟨fun z hz hz0 hv => h3 ⟨z, hz, hz0, hv⟩, h4, fun z hz hz0 hv => h5 ⟨z, hz, hz0, hv⟩⟩
  · intro h
    exact ⟨⟨fun ⟨z, hz, hz0, hv⟩ => h.upper z hz hz0 hv, h.reach⟩, fun ⟨z, hz, hz0, hv⟩ => h.rim z hz hz0 hv⟩

end IGBlueprint.Lib.N38_6Fin
