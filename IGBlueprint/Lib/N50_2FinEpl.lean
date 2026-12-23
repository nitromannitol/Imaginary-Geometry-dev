import IGBlueprint.Lib.N36_2FinReaNear
import IGBlueprint.Lib.N36_2FinReaHlf
import IGBlueprint.Lib.N31_1FinT2
import IGBlueprint.Lib.N43_2FinCopy

/-!
# Node 50.2, `TailStep`: the rays of near seeds merge near the seed, with a rate

In the plane: `near_ae` (the rays of both colours from the seeds close to `a` merge with those from `a` close to `a`) and `rate_plane`: for a sequence of
seeds which is close enough to `a`, almost surely all late seeds merge in the ball of radius `r n`. The rate does not depend on the field.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped ENNReal Real

namespace IGBlueprint.Lib.N50_2Fin.TailE

open IGBlueprint IGBlueprint.Lib.N28_2Fin IGBlueprint.Lib.N28_4Fin IGBlueprint.Lib.N36_2Fin
open IGBlueprint.Lib.N31_1Fin (Joined)

variable {k : ℝ} {F : WPField (sd k).r → PlaneRay} {a : ℂ}

/-- The rays of both colours from `a` and `b` merge in `O`. -/
def Both (F : WPField (sd k).r → PlaneRay) (a b : ℂ) (O : Set ℂ) (g : PlaneField) : Prop :=
  ∀ e : Side, Joined (ln F (ang e) a g) (ln F (ang e) b g) O

theorem near_ae (hk : flowing k) (hF : PlaneVersion (sd k) F) {S : Set ℂ} (hS : S.Countable) :
    ∀ᵐ g ∂plaw (sd k), ∀ O ∈ 𝓝 a, ∀ᶠ b in 𝓝 a, b ∈ S → b ≠ a → Both F a b O g := by
  set S' : Set ℂ := insert a S ∪ dyadicSeeds ⊤ with hS'
  have hSc : S'.Countable := (hS.insert a).union N31_2Fin.dy_countable
  filter_upwards [N32_2Fin.good_ae N32_2Fin.gapStep N32_2Fin.lineStep N32_2Fin.fillStep N32_2Fin.clockStep N32_2Fin.nullStep
      N32_2Fin.areaStep hk hF (S := S') subset_union_right hSc,
    (ae_ball_iff hSc).2 fun u _ => N31_7Fin.forkStep hk hF (π / 2) u, (ae_ball_iff hSc).2 fun u _ => N31_7Fin.forkStep hk hF (-π / 2) u]
    with g ⟨W, c, T, Fu⟩ f1 f2 O hO
  filter_upwards [near_pair W Fu subset_union_right f1 f2 (Or.inl (mem_insert _ _)) hO] with b hb hbS hba e
  have h := hb (Or.inl (mem_insert_of_mem _ hbS)) hba
  cases e; exacts [h.1, h.2]

theorem null_both (hk : flowing k) (hF : PlaneVersion (sd k) F) (b : ℂ) {O : Set ℂ} (hO : IsClosed O) :
    NullMeasurableSet {g | Both F a b O g} (plaw (sd k)) := by
  have e : {g | Both F a b O g} = ⋂ e : Side, {g | Joined (ln F (ang e) a g) (ln F (ang e) b g) O} := by ext g; simp only [Both, mem_iInter]; rfl
  rw [e]
  exact NullMeasurableSet.iInter fun e => (N31_1Fin.joinedLaw hk hF (ang e)).1 a b O hO

/-- **Near seeds merge near with high probability.** -/
theorem both_rate (hk : flowing k) (hF : PlaneVersion (sd k) F) {S : Set ℂ} (hS : S.Countable) {r : ℝ} (hr : 0 < r) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ ρ > 0, ∀ b ∈ S, b ≠ a → ‖b - a‖ < ρ → plaw (sd k) {g | Both F a b (closedBall a r) g}ᶜ ≤ ε := by
  have hP := isProb_plaw (good hk)
  by_contra hn
  push Not at hn
  choose b hbS hba hb hbε using fun n : ℕ => hn (1 / ((n : ℝ) + 1)) (by positivity)
  have hlim : Tendsto b atTop (𝓝 a) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    exact squeeze_zero (fun _ => norm_nonneg _) (fun n => (hb n).le) tendsto_one_div_add_atTop_nhds_zero_nat
  let D : ℕ → Set PlaneField := fun m => ⋃ n ≥ m, {g | Both F a (b n) (closedBall a r) g}ᶜ
  have hD : ∀ m, NullMeasurableSet (D m) (plaw (sd k)) := fun m =>
    NullMeasurableSet.iUnion fun n => NullMeasurableSet.iUnion fun _ => (null_both hk hF (b n) isClosed_closedBall).compl
  have hanti : Antitone D := fun m n hmn => iUnion₂_subset fun i hi => subset_iUnion₂_of_subset i (hmn.trans hi) subset_rfl
  have h1 := tendsto_measure_iInter_atTop (μ := plaw (sd k)) hD hanti ⟨0, measure_ne_top _ _⟩
  have h2 : plaw (sd k) (⋂ m, D m) = 0 := by
    refine measure_mono_null (fun g hg => ?_) (ae_iff.1 (near_ae (a := a) hk hF hS))
    intro hg'
    obtain ⟨m, hm⟩ := eventually_atTop.1 (hlim.eventually (hg' _ (closedBall_mem_nhds a hr)))
    obtain ⟨n, hnm, hbad⟩ := mem_iUnion₂.1 (mem_iInter.1 hg m)
    exact hbad (hm n hnm (hbS n) (hba n))
  rw [h2] at h1
  obtain ⟨m, hm⟩ := (h1.eventually (gt_mem_nhds hε)).exists
  exact absurd (hm.trans (hbε m)) (not_lt.2 (measure_mono (subset_iUnion₂_of_subset m le_rfl subset_rfl)))

/-- **The rate in the plane.** -/
theorem rate_plane (hk : flowing k) (hF : PlaneVersion (sd k) F) {S : Set ℂ} (hS : S.Countable) (a : ℂ) {r : ℕ → ℝ} (hr : ∀ n, 0 < r n) :
    ∃ ρ : ℕ → ℝ, (∀ n, 0 < ρ n) ∧ ∀ b : ℕ → ℂ, (∀ n, b n ∈ S ∧ b n ≠ a ∧ ‖b n - a‖ < ρ n) →
      ∀ᵐ g ∂plaw (sd k), ∀ᶠ n in atTop, Both F a (b n) (closedBall a (r n)) g := by
  choose ρ hρ h1 using fun n : ℕ => both_rate (a := a) hk hF hS (hr n) (show (0 : ℝ≥0∞) < (1 / 2) ^ n from ENNReal.pow_pos (by norm_num) n)
  refine ⟨ρ, hρ, fun b hb => ?_⟩
  have hsum : ∑' n, plaw (sd k) {g | Both F a (b n) (closedBall a (r n)) g}ᶜ ≠ ∞ := by
    refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum fun n => h1 n (b n) (hb n).1 (hb n).2.1 (hb n).2.2)
    rw [one_div, ENNReal.tsum_geometric, ENNReal.one_sub_inv_two, inv_inv]; norm_num
  filter_upwards [ae_eventually_notMem hsum] with g hg
  exact hg.mono fun n h => not_not.1 h

end IGBlueprint.Lib.N50_2Fin.TailE
