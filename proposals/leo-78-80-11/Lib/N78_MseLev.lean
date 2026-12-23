import IGBlueprint.Lib.N78_MsePts
import InteractingSLE.Foundations.Brownian.HalfPlane

/-!
# Node 78.1, the Markov step: levels of the distance to a set, and exits from them

`lev U n`: the points of `U` whose distance to the complement, divided by `1 + |z|²`, is more than `2⁻ⁿ`. These sets are open and bounded, their closures
are in `U`, and they increase to `U`. `exit_type`: at the exit from `lev U₁ a ∩ lev U₂ b` one of the two levels is reached. `exit_tendsto`: the exits
converge to the exit from the union. `measurable_exitTime`: exit times from sets which are read from a record are measurable.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N78_Mse

open IGBlueprint IGBlueprint.E3 IGBlueprint.Lib
open InteractingSLE (IsPlanarBrownian exitTime exitPoint exitTime_mono exitTime_le_of_not_mem mem_of_lt_exitTime exitTime_le_coe_iff
  exitPoint_not_mem exitPoint_mem_closure exists_eq_exitTime)

theorem room_cont (U : Set ℂ) : Continuous (room U) := continuous_infDist_pt _

theorem compl_ne {U : Set ℂ} (hU : U ⊆ H) : (Uᶜ).Nonempty :=
  ⟨0, fun h => lt_irrefl _ (show (0 : ℝ) < (0 : ℂ).im from hU h)⟩

theorem room_pos {U : Set ℂ} (hU : IsOpen U) (hH : U ⊆ H) {z : ℂ} : 0 < room U z ↔ z ∈ U := by
  constructor
  · intro h
    by_contra hz
    exact h.ne' (infDist_zero_of_mem hz)
  · intro h
    refine lt_of_le_of_ne infDist_nonneg fun e => ?_
    have := (hU.isClosed_compl.mem_iff_infDist_zero (compl_ne hH)).2 e.symm
    exact this h

theorem room_nonneg (U : Set ℂ) (z : ℂ) : 0 ≤ room U z := infDist_nonneg

theorem ball_room {U : Set ℂ} {z : ℂ} {r : ℝ} (h : r < room U z) : closedBall z r ⊆ U := fun y hy => by
  by_contra hyU
  have h1 : room U z ≤ dist z y := infDist_le_dist_of_mem hyU
  rw [mem_closedBall, dist_comm] at hy
  linarith

theorem room_anti {U V : Set ℂ} (h : U ⊆ V) (hV : V ⊆ H) (z : ℂ) : room U z ≤ room V z :=
  infDist_le_infDist_of_subset (compl_subset_compl.2 h) (compl_ne hV)

/-- The distance to the complement in the scale of the sphere. -/
def gauge (U : Set ℂ) (z : ℂ) : ℝ := room U z / (1 + ‖z‖ ^ 2)

theorem den_pos (z : ℂ) : 0 < 1 + ‖z‖ ^ 2 := by positivity

theorem gauge_cont (U : Set ℂ) : Continuous (gauge U) :=
  (room_cont U).div (by fun_prop) fun z => (den_pos z).ne'

/-- The level sets. -/
def lev (U : Set ℂ) (n : ℕ) : Set ℂ := {z | (1 / 2 : ℝ) ^ n < gauge U z}

theorem lev_open (U : Set ℂ) (n : ℕ) : IsOpen (lev U n) := isOpen_lt continuous_const (gauge_cont U)

theorem lev_mono (U : Set ℂ) {m n : ℕ} (h : m ≤ n) : lev U m ⊆ lev U n := fun z hz =>
  lt_of_le_of_lt (pow_le_pow_of_le_one (by norm_num) (by norm_num) h) (show (1 / 2 : ℝ) ^ m < gauge U z from hz)

theorem gauge_mem {U : Set ℂ} (hU : IsOpen U) (hH : U ⊆ H) {z : ℂ} (h : 0 < gauge U z) : z ∈ U := by
  refine (room_pos hU hH).1 ?_
  unfold gauge at h
  exact (div_pos_iff_of_pos_right (den_pos z)).1 h

theorem lev_closure (U : Set ℂ) (n : ℕ) : closure (lev U n) ⊆ {z | (1 / 2 : ℝ) ^ n ≤ gauge U z} :=
  closure_minimal (fun z hz => (show (1 / 2 : ℝ) ^ n < gauge U z from hz).le) (isClosed_le continuous_const (gauge_cont U))

theorem closure_lev {U : Set ℂ} (hU : IsOpen U) (hH : U ⊆ H) (n : ℕ) : closure (lev U n) ⊆ U := fun z hz =>
  gauge_mem hU hH (lt_of_lt_of_le (by positivity) (lev_closure U n hz))

theorem lev_sub {U : Set ℂ} (hU : IsOpen U) (hH : U ⊆ H) (n : ℕ) : lev U n ⊆ U := subset_closure.trans (closure_lev hU hH n)

theorem lev_bounded {U : Set ℂ} (hU : IsOpen U) (hH : U ⊆ H) (n : ℕ) : Bornology.IsBounded (lev U n) := by
  refine (isBounded_closedBall (x := (0 : ℂ)) (r := 2 ^ n)).subset fun z hz => ?_
  have hzH : 0 < z.im := hH (lev_sub hU hH n hz)
  have h1 : room U z ≤ ‖z‖ := by
    have h0 : (0 : ℂ) ∈ Uᶜ := fun h => lt_irrefl _ (show (0 : ℝ) < (0 : ℂ).im from hH h)
    exact (infDist_le_dist_of_mem h0).trans (by rw [dist_zero_right])
  have h2 : (1 / 2 : ℝ) ^ n * (1 + ‖z‖ ^ 2) < room U z := (lt_div_iff₀ (den_pos z)).1 hz
  have hn : 0 < ‖z‖ := lt_of_lt_of_le hzH ((le_abs_self _).trans (Complex.abs_im_le_norm z))
  rw [mem_closedBall_zero_iff]
  have h3 : (1 / 2 : ℝ) ^ n * ‖z‖ ^ 2 < ‖z‖ := by
    have : 0 < (1 / 2 : ℝ) ^ n := by positivity
    nlinarith
  have h4 : (1 / 2 : ℝ) ^ n * ‖z‖ < 1 := by
    by_contra hc
    push Not at hc
    nlinarith
  rw [one_div, inv_pow, inv_mul_lt_iff₀ (by positivity), mul_one] at h4
  exact h4.le

/-- Each compact part of `U` is in the levels from some number on. -/
theorem lev_compact {U : Set ℂ} (hU : IsOpen U) (hH : U ⊆ H) {K : Set ℂ} (hK : IsCompact K) (hKU : K ⊆ U) : ∀ᶠ n in atTop, K ⊆ lev U n := by
  rcases K.eq_empty_or_nonempty with rfl | hne
  · exact .of_forall fun _ => empty_subset _
  obtain ⟨z₀, hz₀, hmin⟩ := hK.exists_isMinOn hne (gauge_cont U).continuousOn
  have hpos : 0 < gauge U z₀ := div_pos ((room_pos hU hH).2 (hKU hz₀)) (den_pos _)
  filter_upwards [(tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num)).eventually (gt_mem_nhds hpos)] with n hn z hz
  exact hn.trans_le (hmin hz)

/-! ### Exits -/

variable {γ : ℝ≥0 → ℂ}

/-- An exit from a smaller set which is also outside the larger set is the exit from the larger set. -/
theorem exit_eq {A B : Set ℂ} (hAB : A ⊆ B) (hf : exitTime A γ ≠ ⊤) (h : exitPoint A γ ∉ B) : exitTime B γ = exitTime A γ := by
  refine le_antisymm ?_ (exitTime_mono hAB)
  have h1 := exitTime_le_of_not_mem (D := B) (γ := γ) h
  rwa [ENNReal.coe_toNNReal hf] at h1

theorem exitPoint_eq {A B : Set ℂ} (hAB : A ⊆ B) (hf : exitTime A γ ≠ ⊤) (h : exitPoint A γ ∉ B) : exitPoint B γ = exitPoint A γ := by
  unfold exitPoint
  rw [exit_eq hAB hf h]

/-- **The place of the exit**: outside the first level, or inside it and outside the second one. In the first case the distances compare as the levels. -/
theorem exit_room {U₁ U₂ : Set ℂ} {a b : ℕ} (hγ : Continuous γ) (h0 : γ 0 ∈ lev U₁ a ∩ lev U₂ b)
    (hf : exitTime (lev U₁ a ∩ lev U₂ b) γ ≠ ⊤) (h : exitPoint (lev U₁ a ∩ lev U₂ b) γ ∉ lev U₁ a) :
    let y := exitPoint (lev U₁ a ∩ lev U₂ b) γ
    room U₁ y = (1 / 2 : ℝ) ^ a * (1 + ‖y‖ ^ 2) ∧ (1 / 2 : ℝ) ^ b * (1 + ‖y‖ ^ 2) ≤ room U₂ y := by
  intro y
  have hcl := exitPoint_mem_closure ((lev_open U₁ a).inter (lev_open U₂ b)) hγ h0 hf
  have h1 : (1 / 2 : ℝ) ^ a ≤ gauge U₁ y := lev_closure _ _ (closure_mono inter_subset_left hcl)
  have h2 : (1 / 2 : ℝ) ^ b ≤ gauge U₂ y := lev_closure _ _ (closure_mono inter_subset_right hcl)
  have h3 : gauge U₁ y ≤ (1 / 2 : ℝ) ^ a := not_lt.1 h
  exact ⟨(div_eq_iff (den_pos y).ne').1 (le_antisymm h3 h1), (le_div_iff₀ (den_pos y)).1 h2⟩

/-- **The exits from an exhaustion converge** to the exit from the whole set. -/
theorem exit_tendsto {U : Set ℂ} {A : ℕ → Set ℂ} (hAU : ∀ n, A n ⊆ U) (hA : ∀ K, IsCompact K → K ⊆ U → ∀ᶠ n in atTop, K ⊆ A n)
    (hγ : Continuous γ) (hf : exitTime U γ ≠ ⊤) :
    (∀ t : ℝ≥0, (t : ℝ≥0∞) < exitTime U γ → ∀ᶠ n in atTop, (t : ℝ≥0∞) < exitTime (A n) γ) ∧
      Tendsto (fun n => exitPoint (A n) γ) atTop (𝓝 (exitPoint U γ)) := by
  have h1 : ∀ t : ℝ≥0, (t : ℝ≥0∞) < exitTime U γ → ∀ᶠ n in atTop, (t : ℝ≥0∞) < exitTime (A n) γ := by
    intro t ht
    obtain ⟨s, hs1, hs2⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 ht
    filter_upwards [hA (γ '' Icc 0 s) (isCompact_Icc.image hγ) (by
      rintro _ ⟨u, hu, rfl⟩
      exact mem_of_lt_exitTime ((ENNReal.coe_le_coe.2 hu.2).trans_lt hs2))] with n hn
    refine hs1.trans_le (le_iInf₂ fun u hu => ?_)
    by_contra hc
    exact hu (hn ⟨u, ⟨zero_le, (ENNReal.coe_lt_coe.1 (not_le.1 hc)).le⟩, rfl⟩)
  refine ⟨h1, (hγ.tendsto _).comp ?_⟩
  have h2 : Tendsto (fun n => exitTime (A n) γ) atTop (𝓝 (exitTime U γ)) := by
    refine tendsto_order.2 ⟨fun a ha => ?_, fun a ha => .of_forall fun n => (exitTime_mono (hAU n)).trans_lt ha⟩
    obtain ⟨s, hs1, hs2⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 ha
    exact (h1 s hs2).mono fun n hn => hs1.trans hn
  exact (ENNReal.tendsto_toNNReal hf).comp h2

/-! ### Measurability -/

/-- **Exit times from a set read from a record.** -/
theorem measurable_exitTime {K Ω : Type} [MeasurableSpace K] [MeasurableSpace Ω] {Z : ℝ≥0 → Ω → ℂ} (hZ : ∀ t, Measurable (Z t))
    (hc : ∀ ω, Continuous (Z · ω)) {G : K × ℂ → ℝ} (hG : Measurable G) (hGc : ∀ k, Continuous fun z => G (k, z)) :
    Measurable fun x : K × Ω => exitTime {z | 0 < G (x.1, z)} (Z · x.2) := by
  refine measurable_of_Iic fun a => ?_
  induction a using ENNReal.recTopCoe with
  | top => simp
  | coe t =>
    let d := TopologicalSpace.denseSeq ℝ≥0
    have key : (fun x : K × Ω => exitTime {z | 0 < G (x.1, z)} (Z · x.2)) ⁻¹' Iic (t : ℝ≥0∞) =
        ⋂ m : ℕ, ⋃ i : ℕ, {x | G (x.1, Z (min (d i) t) x.2) < 1 / ((m : ℝ) + 1)} := by
      ext x
      have ho : IsOpen {z | 0 < G (x.1, z)} := isOpen_lt continuous_const (hGc x.1)
      have hf : Continuous fun s => G (x.1, Z s x.2) := (hGc x.1).comp (hc x.2)
      rw [mem_preimage, mem_Iic, exitTime_le_coe_iff ho (hc x.2) t]
      simp only [mem_iInter, mem_iUnion, mem_ofPred_eq, not_lt]
      constructor
      · rintro ⟨s, hst, hs⟩ m
        have hU : {u : ℝ≥0 | G (x.1, Z (min u t) x.2) < 1 / ((m : ℝ) + 1)} ∈ 𝓝 s := by
          refine (isOpen_lt (hf.comp (continuous_id.min continuous_const)) continuous_const).mem_nhds ?_
          show G (x.1, Z (min s t) x.2) < _
          rw [min_eq_left hst]
          exact hs.trans_lt (by positivity)
        obtain ⟨_, hu, i, rfl⟩ := mem_closure_iff_nhds.1 (TopologicalSpace.denseRange_denseSeq ℝ≥0 s) _ hU
        exact ⟨i, hu⟩
      · intro h
        obtain ⟨s, hs, hmin⟩ := (isCompact_Icc (a := (0 : ℝ≥0)) (b := t)).exists_isMinOn ⟨0, left_mem_Icc.2 zero_le⟩ hf.continuousOn
        refine ⟨s, hs.2, le_of_forall_pos_le_add fun ε hε => ?_⟩
        obtain ⟨m, hm⟩ := exists_nat_one_div_lt hε
        obtain ⟨i, hi⟩ := h m
        have h1 : G (x.1, Z s x.2) ≤ G (x.1, Z (min (d i) t) x.2) := hmin ⟨zero_le, min_le_right _ _⟩
        linarith
    rw [key]
    exact MeasurableSet.iInter fun m => MeasurableSet.iUnion fun i =>
      measurableSet_lt (hG.comp (measurable_fst.prodMk ((hZ _).comp measurable_snd))) measurable_const

theorem measurable_exitPoint {K Ω : Type} [MeasurableSpace K] [MeasurableSpace Ω] {Z : ℝ≥0 → Ω → ℂ} (hZ : ∀ t, Measurable (Z t))
    (hc : ∀ ω, Continuous (Z · ω)) {G : K × ℂ → ℝ} (hG : Measurable G) (hGc : ∀ k, Continuous fun z => G (k, z)) :
    Measurable fun x : K × Ω => exitPoint {z | 0 < G (x.1, z)} (Z · x.2) := by
  have hj : Measurable (Function.uncurry fun (t : ℝ≥0) (ω : Ω) => Z t ω) := measurable_uncurry_of_continuous_of_measurable hc hZ
  exact hj.comp ((ENNReal.measurable_toNNReal.comp (measurable_exitTime hZ hc hG hGc)).prodMk measurable_snd)

theorem joint_meas {K : Type} [MeasurableSpace K] {f : K → ℂ → ℝ} (hc : ∀ k, Continuous (f k)) (hm : ∀ z, Measurable fun k => f k z) :
    Measurable fun x : K × ℂ => f x.1 x.2 := by
  have h : Measurable (Function.uncurry fun (z : ℂ) (k : K) => f k z) := measurable_uncurry_of_continuous_of_measurable hc hm
  exact h.comp measurable_swap

theorem le_room {V : Set ℂ} (hV : V ⊆ H) {z : ℂ} {r : ℝ} : r ≤ room V z ↔ ball z r ⊆ V := by
  constructor
  · intro h y hy
    by_contra hc
    have h2 : room V z ≤ dist z y := infDist_le_dist_of_mem hc
    rw [mem_ball, dist_comm] at hy
    linarith
  · intro h
    refine (le_infDist (compl_ne hV)).2 fun y hy => ?_
    by_contra hc
    exact hy (h (by rw [mem_ball, dist_comm]; exact not_le.1 hc))

theorem room_meas {K : Type} [MeasurableSpace K] {S : K → Set ℂ} (hS : ∀ O : Set ℂ, IsOpen O → O ⊆ H → MeasurableSet {y | Disjoint (S y) O})
    (z : ℂ) : Measurable fun k => room (H \ S k) z := by
  refine measurable_of_Ici fun r => ?_
  by_cases hb : ball z r ⊆ H
  · have e : (fun k => room (H \ S k) z) ⁻¹' Ici r = {k | Disjoint (S k) (ball z r)} := by
      ext k
      refine (le_room sdiff_subset).trans ?_
      rw [subset_sdiff, disjoint_comm]
      exact and_iff_right hb
    rw [e]
    exact hS _ isOpen_ball hb
  · have e : (fun k => room (H \ S k) z) ⁻¹' Ici r = ∅ := by
      ext k
      refine (le_room sdiff_subset).trans ?_
      exact iff_of_false (fun h => hb (h.trans sdiff_subset)) (notMem_empty _)
    rw [e]
    exact MeasurableSet.empty

/-- The distance to the complement of a set read from a record is measurable. -/
theorem measurable_room {K : Type} [MeasurableSpace K] {S : K → Set ℂ} (hS : ∀ O : Set ℂ, IsOpen O → O ⊆ H → MeasurableSet {y | Disjoint (S y) O}) :
    Measurable fun x : K × ℂ => room (H \ S x.1) x.2 :=
  joint_meas (f := fun k z => room (H \ S k) z) (fun _ => room_cont _) (room_meas hS)

end IGBlueprint.Lib.N78_Mse
