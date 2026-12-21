import IGBlueprint.Lib.N29_5LensChart
import IGBlueprint.Lib.N29_2CalibratedOrdering
import IGBlueprint.Lib.N29_2TipLogRead
import IGBlueprint.Lib.N29_1DyadicTip
import IGBlueprint.S24Order

/-!
# Node 29.5 (Stage 4): Dyadic Contact Recurrence & Almost-Sure Probability Inputs

Supplies all almost-sure hypotheses needed by `N29_5Root` directly from already-proved strict
theorems (`n24_4`, `N29_1.ae_isLine'`, `N29_1.ae_no_shared_and_no_runAlong`, `N29_2.ae_indexed_ordering`,
`N29_2.rayFamily_reindex`, `N29_2.exists_measurable_tipLog_at`):

1. **`ae_contacts_empty_or_unbounded_rayLaw`**: Under `p.rayLaw` (which is preserved by `dyadicRay`
   via `n24_4 p hp` and `N24_5.map_fst_entrance hp`), the contacts `range e.tipLog ∩ range (deck 1 ∘ e.tipLog)`
   are almost surely either empty or have real parts unbounded both below and above.
   Proof: By `N29_1.tipLog_viewedAt`, `dyadicRay` shifts `Re '' C(e)` by `-Real.log 2`, so the
   Borel events `H(m) = {∃ z ∈ C(e), z.re ≥ m * log 2}` satisfy `H(m+1) ⊆ H(m)` and
   `dyadicRay ⁻¹' H(m) = H(m+1)` on generated rays; hence `p.rayLaw (H(m) \ H(m+1)) = 0` for
   all `m : ℤ`, ruling out nonempty bounded-above contact sets (and symmetrically bounded-below).
2. **`ae_n29_5_inputs`**: Under `conicPair p P θ h γ` with `θ 1 - θ 0 ∈ Ioo 0 (p.r / p.σ)`,
   `P`-almost surely:
   - `(a 0).pos, (b 0).pos, (a 1).pos` are `ProperLine`s,
   - `(a 1).pos = deck 1 ∘ (a 0).pos`,
   - `(a 0).between (b 0) (a 1)`,
   - `b 0` does not run along `a 0` or `a 1` on any nontrivial closed interval `[s, t]`,
   - `ContactsEmptyOrUnbounded (a 0).pos (a 1).pos`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric MeasureTheory ProbabilityTheory Real Complex
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N29_5

open IGBlueprint IGBlueprint.Lib N29_1 N29_2

/-! ### Part 1: Borel measurability of contact-threshold events on `PlaneRay` -/

/-- Contact of `e.tipLog` with `deck 1 ∘ e.tipLog` in a compact time box `[-N, N] × [-N, N]`
with real part in `[u, v]`, characterized purely by rational evaluations `M q e`. -/
def rationalBoxContact (M : ℝ → PlaneRay → ℂ) (N : ℕ) (u v : ℝ) : Set PlaneRay :=
  ⋂ k : ℕ, ⋃ q : ℚ, ⋃ r : ℚ,
    if (-(N : ℝ) ≤ (q : ℝ) ∧ (q : ℝ) ≤ (N : ℝ)) ∧ (-(N : ℝ) ≤ (r : ℝ) ∧ (r : ℝ) ≤ (N : ℝ)) then
      {e : PlaneRay | ‖M q e - deck 1 (M r e)‖ < 1 / ((k : ℝ) + 1) ∧
        u - 1 / ((k : ℝ) + 1) < (M q e).re ∧ (M q e).re < v + 1 / ((k : ℝ) + 1)}
    else ∅

theorem measurableSet_rationalBoxContact {M : ℝ → PlaneRay → ℂ} (hM : ∀ t, Measurable (M t))
    (N : ℕ) (u v : ℝ) : MeasurableSet (rationalBoxContact M N u v) := by
  refine MeasurableSet.iInter fun k => MeasurableSet.iUnion fun q => MeasurableSet.iUnion fun r => ?_
  split_ifs
  · have h1 : Measurable fun e => ‖M q e - deck 1 (M r e)‖ :=
      ((hM q).sub ((hM r).add measurable_const)).norm
    have h2 : Measurable fun e => (M q e).re := Complex.continuous_re.measurable.comp (hM q)
    exact (measurableSet_lt h1 measurable_const).inter
      ((measurableSet_lt measurable_const h2).inter (measurableSet_lt h2 measurable_const))
  · exact MeasurableSet.empty

/-- For a continuous `e.tipLog` agreeing with `M` at all times, `e ∈ rationalBoxContact M N u v`
iff there exist `s, t ∈ [-N, N]` with `e.tipLog s = deck 1 (e.tipLog t)` and `(e.tipLog s).re ∈ [u, v]`. -/
theorem mem_rationalBoxContact_iff {M : ℝ → PlaneRay → ℂ} {e : PlaneRay}
    (hc : Continuous e.tipLog) (hMe : ∀ t, M t e = e.tipLog t) (N : ℕ) (u v : ℝ) :
    e ∈ rationalBoxContact M N u v ↔
      ∃ s ∈ Icc (-(N : ℝ)) N, ∃ t ∈ Icc (-(N : ℝ)) N,
        e.tipLog s = deck 1 (e.tipLog t) ∧ (e.tipLog s).re ∈ Icc u v := by
  constructor
  · intro he
    -- For each `k`, extract `q_k, r_k ∈ [-N, N]` satisfying the `1/(k+1)` inequalities
    have hex : ∀ k : ℕ, ∃ p : ℝ × ℝ, p ∈ Icc (-(N : ℝ)) N ×ˢ Icc (-(N : ℝ)) N ∧
        ‖e.tipLog p.1 - deck 1 (e.tipLog p.2)‖ < 1 / ((k : ℝ) + 1) ∧
        u - 1 / ((k : ℝ) + 1) < (e.tipLog p.1).re ∧ (e.tipLog p.1).re < v + 1 / ((k : ℝ) + 1) := by
      intro k
      have hk := mem_iInter.1 he k
      obtain ⟨q, hq⟩ := mem_iUnion.1 hk
      obtain ⟨r, hr⟩ := mem_iUnion.1 hq
      split_ifs at hr with hqr
      · rw [hMe q, hMe r] at hr
        exact ⟨((q : ℝ), (r : ℝ)), ⟨hqr.1, hqr.2⟩, hr⟩
      · exact False.elim hr
    choose p hp_box hp_norm hp_u hp_v using hex
    -- Extract a convergent subsequence from the compact box `[-N, N] × [-N, N]`!
    have hcomp : IsCompact (Icc (-(N : ℝ)) N ×ˢ Icc (-(N : ℝ)) N) := isCompact_Icc.prod isCompact_Icc
    obtain ⟨⟨s, t⟩, ⟨hs, ht⟩, φ, hφ_mono, hφ_lim⟩ := hcomp.tendsto_subseq hp_box
    have hφ_lim1 : Tendsto (fun k => (p (φ k)).1) atTop (𝓝 s) := (continuous_fst.tendsto _).comp hφ_lim
    have hφ_lim2 : Tendsto (fun k => (p (φ k)).2) atTop (𝓝 t) := (continuous_snd.tendsto _).comp hφ_lim
    have h1div : Tendsto (fun k : ℕ => (1 : ℝ) / ((φ k : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ_mono.tendsto_atTop
    have hnorm_lim : Tendsto (fun k => ‖e.tipLog (p (φ k)).1 - deck 1 (e.tipLog (p (φ k)).2)‖) atTop
        (𝓝 ‖e.tipLog s - deck 1 (e.tipLog t)‖) := by
      have hc1 := (hc.tendsto s).comp hφ_lim1
      have hc2 := ((by unfold deck; fun_prop : Continuous (deck 1)).tendsto _).comp ((hc.tendsto t).comp hφ_lim2)
      exact (hc1.sub hc2).norm
    have hnorm_le0 : ‖e.tipLog s - deck 1 (e.tipLog t)‖ ≤ 0 :=
      le_of_tendsto_of_tendsto hnorm_lim h1div (Filter.Eventually.of_forall fun k => (hp_norm (φ k)).le)
    have heq : e.tipLog s = deck 1 (e.tipLog t) :=
      sub_eq_zero.1 (norm_le_zero_iff.1 hnorm_le0)
    have hre_lim : Tendsto (fun k => (e.tipLog (p (φ k)).1).re) atTop (𝓝 (e.tipLog s).re) :=
      (Complex.continuous_re.tendsto _).comp ((hc.tendsto s).comp hφ_lim1)
    have hu_le : u ≤ (e.tipLog s).re :=
      le_of_tendsto_of_tendsto (by simpa using tendsto_const_nhds.sub h1div) hre_lim
        (Filter.Eventually.of_forall fun k => (hp_u (φ k)).le)
    have hv_le : (e.tipLog s).re ≤ v :=
      le_of_tendsto_of_tendsto hre_lim (by simpa using tendsto_const_nhds.add h1div)
        (Filter.Eventually.of_forall fun k => (hp_v (φ k)).le)
    exact ⟨s, hs, t, ht, heq, hu_le, hv_le⟩
  · rintro ⟨s, hs, t, ht, heq, hre⟩
    refine mem_iInter.2 fun k => ?_
    have hε : 0 < 1 / ((k : ℝ) + 1) := by positivity
    -- Pick rationals `q, r ∈ [-N, N]` close to `s, t` so `‖e.tipLog q - e.tipLog s‖ < ε/2` and `‖e.tipLog r - e.tipLog t‖ < ε/2`!
    obtain ⟨δs, hδspos, hδs⟩ := Metric.continuousAt_iff.1 (hc.continuousAt (x := s)) (1 / ((k : ℝ) + 1) / 2) (by positivity)
    obtain ⟨δt, hδtpos, hδt⟩ := Metric.continuousAt_iff.1 (hc.continuousAt (x := t)) (1 / ((k : ℝ) + 1) / 2) (by positivity)
    -- Helper: dense rational in `[-(N : ℝ), N]` within `δ` of any point `x ∈ [-(N : ℝ), N]`
    have hex_rat : ∀ x ∈ Icc (-(N : ℝ)) N, ∀ δ > 0, ∃ q : ℚ,
        -(N : ℝ) ≤ (q : ℝ) ∧ (q : ℝ) ≤ (N : ℝ) ∧ |(q : ℝ) - x| < δ := fun x hx δ hδ => by
      by_cases hN0 : N = 0
      · subst hN0
        have hx0 : x = 0 := le_antisymm (by simpa using hx.2) (by simpa using hx.1)
        exact ⟨0, by simp, by simp, by simp [hx0, hδ]⟩
      · have hNpos : (0 : ℝ) < N := Nat.cast_pos.2 (Nat.pos_of_ne_zero hN0)
        let a' : ℝ := max (-(N : ℝ)) (x - δ / 2)
        let b' : ℝ := min (N : ℝ) (x + δ / 2)
        have hab : a' < b' := by
          dsimp [a', b']
          rw [max_lt_iff, lt_min_iff, lt_min_iff]
          exact ⟨⟨by linarith, by linarith [hx.1]⟩, ⟨by linarith [hx.2], by linarith⟩⟩
        obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn hab
        refine ⟨q, (le_max_left _ _).trans hq1.le, hq2.le.trans (min_le_left _ _), abs_lt.2 ⟨?_, ?_⟩⟩
        · linarith [(le_max_right (-(N : ℝ)) (x - δ / 2)).trans_lt hq1]
        · linarith [hq2.trans_le (min_le_right (N : ℝ) (x + δ / 2))]
    obtain ⟨q, hq1, hq2, hqd⟩ := hex_rat s hs δs hδspos
    obtain ⟨r, hr1, hr2, hrd⟩ := hex_rat t ht δt hδtpos
    refine mem_iUnion.2 ⟨q, mem_iUnion.2 ⟨r, ?_⟩⟩
    rw [if_pos ⟨⟨hq1, hq2⟩, ⟨hr1, hr2⟩⟩]
    change ‖M q e - deck 1 (M r e)‖ < _ ∧ _
    rw [hMe q, hMe r]
    have hqs : ‖e.tipLog q - e.tipLog s‖ < 1 / ((k : ℝ) + 1) / 2 := by
      simpa [Complex.dist_eq] using hδs (by simpa [Real.dist_eq] using hqd)
    have hrt : ‖e.tipLog r - e.tipLog t‖ < 1 / ((k : ℝ) + 1) / 2 := by
      simpa [Complex.dist_eq] using hδt (by simpa [Real.dist_eq] using hrd)
    have hnorm_lt : ‖e.tipLog q - deck 1 (e.tipLog r)‖ < 1 / ((k : ℝ) + 1) := by
      have heq_sub : e.tipLog q - deck 1 (e.tipLog r) =
          (e.tipLog q - e.tipLog s) - (e.tipLog r - e.tipLog t) := by
        rw [heq]; unfold deck; ring
      rw [heq_sub]
      calc ‖(e.tipLog q - e.tipLog s) - (e.tipLog r - e.tipLog t)‖
          ≤ ‖e.tipLog q - e.tipLog s‖ + ‖e.tipLog r - e.tipLog t‖ := norm_sub_le _ _
        _ < 1 / ((k : ℝ) + 1) := by linarith
    have hre_diff : |(e.tipLog q).re - (e.tipLog s).re| < 1 / ((k : ℝ) + 1) / 2 := by
      rw [← Complex.sub_re]
      exact (Complex.abs_re_le_norm _).trans_lt hqs
    rw [abs_lt] at hre_diff
    exact ⟨hnorm_lt, by linarith [hre.1], by linarith [hre.2]⟩

/-- **Dyadic Contact Recurrence (`ae_contacts_empty_or_unbounded_rayLaw`)**:
Under `p.rayLaw`, contacts between `e.tipLog` and `deck 1 ∘ e.tipLog` are almost surely either empty
or have real parts unbounded both below and above! -/
theorem ae_contacts_empty_or_unbounded_rayLaw {p : Seed} (hp : p.good) (hq : p.q < 4) :
    ∀ᵐ e ∂p.rayLaw, ContactsEmptyOrUnbounded e.tipLog (deck 1 ∘ e.tipLog) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  -- `p.rayLaw` is a probability measure preserved by `dyadicRay` (from `n24_4 p hp` + `N24_5.map_fst_entrance hp`)!
  have hMix := n24_4 p hp
  have hD_meas : Measurable dyadicRay := N24_5.measurable_viewedAt (Real.log 2)
  have hD_inv : p.rayLaw.map dyadicRay = p.rayLaw := by
    have hfst := N24_5.map_fst_entrance hp
    have hcomm : dyadicRay ∘ Prod.fst = Prod.fst ∘ dyadicJoint p := rfl
    rw [← hfst, Measure.map_map hD_meas measurable_fst, hcomm, ← Measure.map_map measurable_fst hMix.1.1, hMix.1.2]
  haveI : IsProbabilityMeasure p.rayLaw := (N24_5.planeLaw_rayLaw hp).1
  -- Choose Borel evaluators `M t : PlaneRay → ℂ` agreeing with `e.tipLog t` on `e.generated ∧ e.η t ≠ 0`!
  choose M hM hMe using exists_measurable_tipLog_at
  have hreg : ∀ᵐ e ∂p.rayLaw, e.generated ∧ (∀ t, e.η t ≠ 0) ∧ Continuous e.tipLog := by
    filter_upwards [(N24_5.planeLaw_rayLaw hp).2.1, ae_logProps hp hq, ae_continuous_tipLog hp hq] with e he hl hc
    exact ⟨he.1, hl.ne, hc⟩
  have hreg_D : ∀ᵐ e ∂p.rayLaw, (dyadicRay e).generated ∧ (∀ t, (dyadicRay e).η t ≠ 0) ∧ Continuous (dyadicRay e).tipLog := by
    refine ae_of_ae_map hD_meas.aemeasurable ?_
    rwa [hD_inv]
  -- Define Borel upper-contact sets `H_set (a : ℝ)` and lower-contact sets `L_set (a : ℝ)`:
  let H_set : ℝ → Set PlaneRay := fun a => ⋃ N : ℕ, ⋃ n : ℕ, rationalBoxContact M N a (a + n + 1)
  let L_set : ℝ → Set PlaneRay := fun a => ⋃ N : ℕ, ⋃ n : ℕ, rationalBoxContact M N (a - n - 1) a
  have hH_meas (a : ℝ) : MeasurableSet (H_set a) :=
    MeasurableSet.iUnion fun N => MeasurableSet.iUnion fun n => measurableSet_rationalBoxContact hM N a (a + n + 1)
  have hL_meas (a : ℝ) : MeasurableSet (L_set a) :=
    MeasurableSet.iUnion fun N => MeasurableSet.iUnion fun n => measurableSet_rationalBoxContact hM N (a - n - 1) a
  have hH_iff : ∀ {e : PlaneRay}, e.generated → (∀ t, e.η t ≠ 0) → Continuous e.tipLog → ∀ a : ℝ,
      e ∈ H_set a ↔ ∃ z ∈ range e.tipLog ∩ range (deck 1 ∘ e.tipLog), a ≤ z.re := by
    intro e hgen hne hc a
    constructor
    · intro he
      obtain ⟨N, hN⟩ := mem_iUnion.1 he
      obtain ⟨n, hn⟩ := mem_iUnion.1 hN
      obtain ⟨s, _, t, _, heq, hre⟩ := (mem_rationalBoxContact_iff hc (fun t => hMe t e hgen (hne t)) N a (a + n + 1)).1 hn
      exact ⟨e.tipLog s, ⟨⟨s, rfl⟩, ⟨t, heq.symm⟩⟩, hre.1⟩
    · rintro ⟨_, ⟨⟨s, rfl⟩, ⟨t, hteq⟩⟩, hre⟩
      obtain ⟨N, hN⟩ := exists_nat_gt (max |s| |t|)
      obtain ⟨n, hn⟩ := exists_nat_gt ((e.tipLog s).re - a)
      refine mem_iUnion.2 ⟨N, mem_iUnion.2 ⟨n, (mem_rationalBoxContact_iff hc (fun t => hMe t e hgen (hne t)) N a (a + n + 1)).2 ?_⟩⟩
      have hsN : |s| ≤ N := (le_max_left _ _).trans hN.le
      have htN : |t| ≤ N := (le_max_right _ _).trans hN.le
      exact ⟨s, abs_le.1 hsN, t, abs_le.1 htN, hteq.symm, hre, by linarith⟩
  have hL_iff : ∀ {e : PlaneRay}, e.generated → (∀ t, e.η t ≠ 0) → Continuous e.tipLog → ∀ a : ℝ,
      e ∈ L_set a ↔ ∃ z ∈ range e.tipLog ∩ range (deck 1 ∘ e.tipLog), z.re ≤ a := by
    intro e hgen hne hc a
    constructor
    · intro he
      obtain ⟨N, hN⟩ := mem_iUnion.1 he
      obtain ⟨n, hn⟩ := mem_iUnion.1 hN
      obtain ⟨s, _, t, _, heq, hre⟩ := (mem_rationalBoxContact_iff hc (fun t => hMe t e hgen (hne t)) N (a - n - 1) a).1 hn
      exact ⟨e.tipLog s, ⟨⟨s, rfl⟩, ⟨t, heq.symm⟩⟩, hre.2⟩
    · rintro ⟨_, ⟨⟨s, rfl⟩, ⟨t, hteq⟩⟩, hre⟩
      obtain ⟨N, hN⟩ := exists_nat_gt (max |s| |t|)
      obtain ⟨n, hn⟩ := exists_nat_gt (a - (e.tipLog s).re)
      refine mem_iUnion.2 ⟨N, mem_iUnion.2 ⟨n, (mem_rationalBoxContact_iff hc (fun t => hMe t e hgen (hne t)) N (a - n - 1) a).2 ?_⟩⟩
      have hsN : |s| ≤ N := (le_max_left _ _).trans hN.le
      have htN : |t| ≤ N := (le_max_right _ _).trans hN.le
      exact ⟨s, abs_le.1 hsN, t, abs_le.1 htN, hteq.symm, by linarith, hre⟩
  -- Key shift equivariance from `N29_1.tipLog_viewedAt`:
  -- for generated `e`, `dyadicRay e ∈ H_set a ↔ e ∈ H_set (a + log 2)` (and similarly for `L_set`)!
  have hshift_re : ∀ {e : PlaneRay}, e.generated →
      (Complex.re '' (range (dyadicRay e).tipLog ∩ range (deck 1 ∘ (dyadicRay e).tipLog))) =
      (fun x => x - Real.log 2) '' (Complex.re '' (range e.tipLog ∩ range (deck 1 ∘ e.tipLog))) := by
    intro e hgen
    obtain ⟨j, -, htip⟩ := N29_1.tipLog_viewedAt hgen (Real.log 2)
    have hdeck_comm : ∀ (w : ℂ), deck 1 (deck j w) = deck j (deck 1 w) := fun w => by unfold deck; ring
    have hdeck_sub : ∀ (k : ℤ) (w : ℂ) (c : ℝ), deck k (w - (c : ℂ)) = deck k w - (c : ℂ) := fun k w c => by unfold deck; ring
    have hdeck_inj : ∀ (k : ℤ), Function.Injective (deck k) := fun k u v huv => by
      unfold deck at huv; exact add_right_cancel huv
    ext x; constructor
    · rintro ⟨_, ⟨⟨s, rfl⟩, ⟨t, hteq⟩⟩, rfl⟩
      change (e.viewedAt (Real.log 2)).tipLog s = deck 1 ((e.viewedAt (Real.log 2)).tipLog t) at hteq
      rw [htip s, htip t, hdeck_comm, ← hdeck_sub] at hteq
      have hsub_eq := hdeck_inj j hteq
      have hst_eq : e.tipLog (s + Real.log 2) = deck 1 (e.tipLog (t + Real.log 2)) := by
        linear_combination hsub_eq
      refine ⟨(e.tipLog (s + Real.log 2)).re, ⟨e.tipLog (s + Real.log 2), ⟨⟨s + Real.log 2, rfl⟩, ⟨t + Real.log 2, hst_eq.symm⟩⟩, rfl⟩, ?_⟩
      change (e.tipLog (s + Real.log 2)).re - Real.log 2 = ((e.viewedAt (Real.log 2)).tipLog s).re
      rw [htip s, re_deck]; simp
    · rintro ⟨_, ⟨_, ⟨⟨s, rfl⟩, ⟨t, hteq⟩⟩, rfl⟩, rfl⟩
      refine ⟨(dyadicRay e).tipLog (s - Real.log 2), ⟨⟨s - Real.log 2, rfl⟩, ⟨t - Real.log 2, ?_⟩⟩, ?_⟩
      · change deck 1 ((e.viewedAt (Real.log 2)).tipLog (t - Real.log 2)) = (e.viewedAt (Real.log 2)).tipLog (s - Real.log 2)
        rw [htip, htip, sub_add_cancel, sub_add_cancel, hdeck_comm, ← hdeck_sub]
        congr 1; linear_combination hteq
      · change ((e.viewedAt (Real.log 2)).tipLog (s - Real.log 2)).re = (e.tipLog s).re - Real.log 2
        rw [htip, sub_add_cancel, re_deck]; simp
  -- Deduce `p.rayLaw (H_set (m * log 2) \ H_set ((m + 1) * log 2)) = 0` for all `m : ℤ`!
  have hH_zero : ∀ m : ℤ, p.rayLaw (H_set ((m : ℝ) * Real.log 2) \ H_set (((m + 1 : ℤ) : ℝ) * Real.log 2)) = 0 := by
    intro m
    let A := H_set ((m : ℝ) * Real.log 2)
    let B := H_set (((m + 1 : ℤ) : ℝ) * Real.log 2)
    have hAe : dyadicRay ⁻¹' A =ᵐ[p.rayLaw] B := by
      filter_upwards [hreg, hreg_D] with e ⟨hg1, hn1, hc1⟩ ⟨hg2, hn2, hc2⟩
      change (dyadicRay e ∈ A) = (e ∈ B)
      apply propext
      rw [hH_iff hg2 hn2 hc2, hH_iff hg1 hn1 hc1]
      have hre := hshift_re hg1
      constructor
      · rintro ⟨z, hz, hzre⟩
        have hmem : z.re ∈ Complex.re '' (range (dyadicRay e).tipLog ∩ range (deck 1 ∘ (dyadicRay e).tipLog)) := ⟨z, hz, rfl⟩
        rw [hre] at hmem
        obtain ⟨_, ⟨w, hw, rfl⟩, hweq⟩ := hmem
        exact ⟨w, hw, by push_cast; linarith⟩
      · rintro ⟨w, hw, hwre⟩
        have hmem : w.re - Real.log 2 ∈ (fun x => x - Real.log 2) '' (Complex.re '' (range e.tipLog ∩ range (deck 1 ∘ e.tipLog))) :=
          ⟨w.re, ⟨w, hw, rfl⟩, rfl⟩
        rw [← hre] at hmem
        obtain ⟨z, hz, hzeq⟩ := hmem
        exact ⟨z, hz, by push_cast at hwre; linarith⟩
    have hmeas_eq : p.rayLaw B = p.rayLaw A := by
      rw [← measure_congr hAe, ← Measure.map_apply hD_meas (hH_meas _), hD_inv]
    -- Show `B ⊆ᵐ A` on `hreg`, so `p.rayLaw (A \ B) = 0`!
    have hsub_ae : (B : Set PlaneRay) ≤ᵐ[p.rayLaw] (A : Set PlaneRay) := by
      filter_upwards [hreg] with e ⟨hg1, hn1, hc1⟩ heB
      rw [hH_iff hg1 hn1 hc1] at heB ⊢
      obtain ⟨z, hz, hre⟩ := heB
      exact ⟨z, hz, by push_cast at hre; linarith⟩
    have hAB_eq : p.rayLaw (A ∩ B) = p.rayLaw B := by
      have : (A ∩ B : Set PlaneRay) =ᵐ[p.rayLaw] B := by
        filter_upwards [hsub_ae] with e he
        exact propext ⟨fun h => h.2, fun h => ⟨he h, h⟩⟩
      exact measure_congr this
    have hdiff : p.rayLaw (A \ B) = p.rayLaw A - p.rayLaw (A ∩ B) := by
      rw [← diff_inter_self_eq_diff, measure_diff inter_subset_left ((hH_meas _).inter (hH_meas _)).nullMeasurableSet
        (measure_ne_top _ _)]
    rw [hdiff, hAB_eq, hmeas_eq, tsub_self]
  -- Symmetrically, `p.rayLaw (L_set ((m + 1) * log 2) \ L_set (m * log 2)) = 0` for all `m : ℤ`!
  have hL_zero : ∀ m : ℤ, p.rayLaw (L_set (((m + 1 : ℤ) : ℝ) * Real.log 2) \ L_set ((m : ℝ) * Real.log 2)) = 0 := by
    intro m
    let A := L_set (((m + 1 : ℤ) : ℝ) * Real.log 2)
    let B := L_set ((m : ℝ) * Real.log 2)
    have hAe : dyadicRay ⁻¹' B =ᵐ[p.rayLaw] A := by
      filter_upwards [hreg, hreg_D] with e ⟨hg1, hn1, hc1⟩ ⟨hg2, hn2, hc2⟩
      change (dyadicRay e ∈ B) = (e ∈ A)
      apply propext
      rw [hL_iff hg2 hn2 hc2, hL_iff hg1 hn1 hc1]
      have hre := hshift_re hg1
      constructor
      · rintro ⟨z, hz, hzre⟩
        have hmem : z.re ∈ Complex.re '' (range (dyadicRay e).tipLog ∩ range (deck 1 ∘ (dyadicRay e).tipLog)) := ⟨z, hz, rfl⟩
        rw [hre] at hmem
        obtain ⟨_, ⟨w, hw, rfl⟩, hweq⟩ := hmem
        exact ⟨w, hw, by push_cast; linarith⟩
      · rintro ⟨w, hw, hwre⟩
        have hmem : w.re - Real.log 2 ∈ (fun x => x - Real.log 2) '' (Complex.re '' (range e.tipLog ∩ range (deck 1 ∘ e.tipLog))) :=
          ⟨w.re, ⟨w, hw, rfl⟩, rfl⟩
        rw [← hre] at hmem
        obtain ⟨z, hz, hzeq⟩ := hmem
        exact ⟨z, hz, by push_cast at hwre; linarith⟩
    have hmeas_eq : p.rayLaw A = p.rayLaw B := by
      rw [← measure_congr hAe, ← Measure.map_apply hD_meas (hL_meas _), hD_inv]
    have hsub_ae : (B : Set PlaneRay) ≤ᵐ[p.rayLaw] (A : Set PlaneRay) := by
      filter_upwards [hreg] with e ⟨hg1, hn1, hc1⟩ heB
      rw [hL_iff hg1 hn1 hc1] at heB ⊢
      obtain ⟨z, hz, hre⟩ := heB
      exact ⟨z, hz, by push_cast at hre; linarith⟩
    have hAB_eq : p.rayLaw (A ∩ B) = p.rayLaw B := by
      have : (A ∩ B : Set PlaneRay) =ᵐ[p.rayLaw] B := by
        filter_upwards [hsub_ae] with e he
        exact propext ⟨fun h => h.2, fun h => ⟨he h, h⟩⟩
      exact measure_congr this
    have hdiff : p.rayLaw (A \ B) = p.rayLaw A - p.rayLaw (A ∩ B) := by
      rw [← diff_inter_self_eq_diff, measure_diff inter_subset_left ((hL_meas _).inter (hL_meas _)).nullMeasurableSet
        (measure_ne_top _ _)]
    rw [hdiff, hAB_eq, hmeas_eq, tsub_self]
  -- Combine countably many measure-zero sets over `m : ℤ`!
  have hno_H : ∀ᵐ e ∂p.rayLaw, ∀ m : ℤ, e ∉ H_set ((m : ℝ) * Real.log 2) \ H_set (((m + 1 : ℤ) : ℝ) * Real.log 2) :=
    ae_all_iff.2 fun m => by rw [ae_iff]; simpa using hH_zero m
  have hno_L : ∀ᵐ e ∂p.rayLaw, ∀ m : ℤ, e ∉ L_set (((m + 1 : ℤ) : ℝ) * Real.log 2) \ L_set ((m : ℝ) * Real.log 2) :=
    ae_all_iff.2 fun m => by rw [ae_iff]; simpa using hL_zero m
  filter_upwards [hreg, hno_H, hno_L] with e ⟨hg1, hn1, hc1⟩ hH hL
  by_cases hempty : range e.tipLog ∩ range (deck 1 ∘ e.tipLog) = ∅
  · exact Or.inl hempty
  · right
    obtain ⟨z₀, hz₀⟩ := Set.nonempty_iff_ne_empty.2 hempty
    -- From `hH`: `e ∈ H_set (m * log 2) → e ∈ H_set ((m + 1) * log 2)` for all `m : ℤ`, hence `e ∈ H_set (k * log 2)` for ALL `k : ℤ`!
    have hH_all : ∀ k : ℤ, e ∈ H_set ((k : ℝ) * Real.log 2) := by
      let m₀ : ℤ := ⌊z₀.re / Real.log 2⌋
      have hm₀ : e ∈ H_set ((m₀ : ℝ) * Real.log 2) :=
        (hH_iff hg1 hn1 hc1 _).2 ⟨z₀, hz₀, (le_div_iff₀ hlog2).1 (Int.floor_le _)⟩
      have hstep : ∀ k : ℤ, e ∈ H_set ((k : ℝ) * Real.log 2) → e ∈ H_set (((k + 1 : ℤ) : ℝ) * Real.log 2) := fun k hk => by
        by_contra hnot; exact hH k ⟨hk, hnot⟩
      intro k
      by_cases hle : m₀ ≤ k
      · obtain ⟨n, rfl⟩ : ∃ n : ℕ, k = m₀ + n := ⟨(k - m₀).toNat, by omega⟩
        induction n with
        | zero => simpa using hm₀
        | succ n ih =>
          have : (m₀ + ↑(n + 1) : ℤ) = (m₀ + ↑n) + 1 := by omega
          rw [this]; exact hstep _ ih
      · push_neg at hle
        exact (hH_iff hg1 hn1 hc1 _).2 ⟨z₀, hz₀, by
          have h1 : (k : ℝ) ≤ (m₀ : ℝ) := Int.cast_le.2 hle.le
          have h2 : (m₀ : ℝ) * Real.log 2 ≤ z₀.re := (le_div_iff₀ hlog2).1 (Int.floor_le _)
          nlinarith⟩
    -- From `hL`: `e ∈ L_set ((m + 1) * log 2) → e ∈ L_set (m * log 2)` for all `m : ℤ`, hence `e ∈ L_set (k * log 2)` for ALL `k : ℤ`!
    have hL_all : ∀ k : ℤ, e ∈ L_set ((k : ℝ) * Real.log 2) := by
      let m₀ : ℤ := ⌈z₀.re / Real.log 2⌉
      have hm₀ : e ∈ L_set ((m₀ : ℝ) * Real.log 2) :=
        (hL_iff hg1 hn1 hc1 _).2 ⟨z₀, hz₀, (div_le_iff₀ hlog2).1 (Int.le_ceil _)⟩
      have hstep : ∀ k : ℤ, e ∈ L_set (((k + 1 : ℤ) : ℝ) * Real.log 2) → e ∈ L_set ((k : ℝ) * Real.log 2) := fun k hk => by
        by_contra hnot; exact hL k ⟨hk, hnot⟩
      intro k
      by_cases hle : k ≤ m₀
      · obtain ⟨n, rfl⟩ : ∃ n : ℕ, k = m₀ - n := ⟨(m₀ - k).toNat, by omega⟩
        induction n with
        | zero => simpa using hm₀
        | succ n ih =>
          have : (m₀ - ↑n : ℤ) = (m₀ - ↑(n + 1)) + 1 := by omega
          exact hstep _ (this ▸ ih)
      · push_neg at hle
        exact (hL_iff hg1 hn1 hc1 _).2 ⟨z₀, hz₀, by
          have h1 : (m₀ : ℝ) ≤ (k : ℝ) := Int.cast_le.2 hle.le
          have h2 : z₀.re ≤ (m₀ : ℝ) * Real.log 2 := (div_le_iff₀ hlog2).1 (Int.le_ceil _)
          nlinarith⟩
    intro M
    constructor
    · let k : ℤ := ⌊(-M - 1) / Real.log 2⌋
      obtain ⟨z, hz, hzre⟩ := (hL_iff hg1 hn1 hc1 _).1 (hL_all k)
      have hk : (k : ℝ) * Real.log 2 ≤ -M - 1 := (le_div_iff₀ hlog2).1 (Int.floor_le _)
      exact ⟨z, hz, by linarith⟩
    · let k : ℤ := ⌈(M + 1) / Real.log 2⌉
      obtain ⟨z, hz, hzre⟩ := (hH_iff hg1 hn1 hc1 _).1 (hH_all k)
      have hk : M + 1 ≤ (k : ℝ) * Real.log 2 := (div_le_iff₀ hlog2).1 (Int.le_ceil _)
      exact ⟨z, hz, by linarith⟩

/-! ### Part 2: Almost-sure probability assembly for Node 29.5 -/

/-- Almost-sure bundle of all geometric and recurrence inputs needed to deduce
`logPartition (a 0) (b 0) (a 1)` for a conic pair `p, P, θ, h, γ`. -/
theorem ae_n29_5_inputs {Ω : Type} [MeasurableSpace Ω] (p : Seed) (P : Measure Ω)
    (θ : Fin 2 → ℝ) (h : Ω → PlaneField) (γ : Ω → Fin 2 → Ray)
    (hp : p.good) (hk : p.q < 4) (hg : conicPair p P θ h γ)
    (hd : θ 1 - θ 0 ∈ Ioo 0 (p.r / p.σ)) :
    ∀ᵐ x ∂P,
      let a := sheets p (θ 0) (γ x 0)
      let b := sheets p (θ 1) (γ x 1)
      ProperLine (a 0).pos ∧ ProperLine (b 0).pos ∧ ProperLine (a 1).pos ∧
      (a 1).pos = deck 1 ∘ (a 0).pos ∧
      (a 0).between (b 0) (a 1) ∧
      (∀ s t : ℝ, s < t → ¬ (b 0).pos '' Icc s t ⊆ range (a 0).pos) ∧
      (∀ s t : ℝ, s < t → ¬ (b 0).pos '' Icc s t ⊆ range (a 1).pos) ∧
      ContactsEmptyOrUnbounded (a 0).pos (a 1).pos := by
  have hσ : 0 < p.σ := seed_sigma_pos hp hk
  have hT : 0 < p.r / p.σ := div_pos (N21_2.seed_r_pos hp) hσ
  have hMix := n24_4 p hp
  obtain ⟨F, hF⟩ := exists_planeVersion_of_good hp hk
  -- 1. All log lines are proper lines (`ae_isLine'`)
  have hline := ae_isLine' hp hk hg
  -- 2. Indexed ordering `(a 0).between (b 0) (a 1)` (`ae_indexed_ordering`)
  have hbet := ae_indexed_ordering hp hk hg hd
  -- 3. No run-along between `b 0` and `a i` (period-normalize `θ` to `[0, p.r/p.σ)` via `N29_2NormalizePair` pattern!)
  have hgen : ∀ᵐ y ∂entrance p, y.1.generated :=
    ae_entrance_fst hp ((N24_5.planeLaw_rayLaw hp).2.1.mono fun _ he => he.1)
  have hnorun : ∀ᵐ x ∂P, ∀ i j : ℤ, ∀ s t : ℝ, s < t →
      ¬ (Passage.logLine ⊤ (γ x 1) p (θ 1) j).pos '' Icc s t ⊆
        range (Passage.logLine ⊤ (γ x 0) p (θ 0) i).pos := by
    let T := p.r / p.σ
    let n := fun i : Fin 2 => -⌊θ i / T⌋
    let φ := fun i : Fin 2 => θ i + (n i : ℝ) * T
    let δ := fun ω i => Ray.addIndex (γ ω i) (n i)
    have hδ : RayFamily (.plane p.r) p P (fun _ => 0) φ h δ := rayFamily_reindex hp hσ.ne' hg hgen n
    have hφ (i : Fin 2) : φ i ∈ Ico 0 T := angle_normalized_mem hT (θ i)
    have hne : φ 0 ≠ φ 1 := angle_normalized_ne hT hd
    have heq (ω : Ω) (i : Fin 2) (j : ℤ) :
        Passage.logLine ⊤ (δ ω i) p (φ i) (j - n i) = Passage.logLine ⊤ (γ ω i) p (θ i) j := by
      change Passage.logLine ⊤ (Ray.addIndex (γ ω i) (n i)) p
        (θ i + (n i : ℝ) * (p.r / p.σ)) (j - n i) = _
      rw [logLine_reindex hσ.ne', show n i + (j - n i) = j by omega]
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · filter_upwards [ae_no_shared_and_no_runAlong hp hk hδ hF hMix.1 (hφ 0).1 hlt (hφ 1).2] with ω hno
      intro i j s t hst
      have h := hno.2 (i - n 0) (j - n 1) s t hst
      rwa [heq ω 0 i, heq ω 1 j] at h
    · let π : Fin 2 ≃ Fin 2 := Equiv.swap 0 1
      have hpδ : RayFamily (.plane p.r) p P (fun _ => 0) (φ ∘ π) h (fun ω i => δ ω (π i)) :=
        rayFamily_precomp hδ π π.injective
      have h0 : 0 ≤ (φ ∘ π) 0 := by simpa [π] using (hφ 1).1
      have h01 : (φ ∘ π) 0 < (φ ∘ π) 1 := by simpa [π] using hgt
      have h1T : (φ ∘ π) 1 < T := by simpa [π] using (hφ 0).2
      -- Note: `ae_no_shared_and_no_runAlong` on swapped `(φ 1, φ 0)` gives `¬ ((a 0).project 0).sharedAny ((b 0).project 0)`
      -- (symmetric in the two passages!) — use `no_runAlong_reverse_of_no_sharedAny` directly!
      filter_upwards [ae_no_shared_and_no_runAlong hp hk hpδ hF hMix.1 h0 h01 h1T, hline] with ω hno hl
      intro i j s t hst
      have hsh0 : ¬ ((Passage.logLine ⊤ (δ ω 1) p (φ 1) 0).project 0).sharedAny
          ((Passage.logLine ⊤ (δ ω 0) p (φ 0) 0).project 0) := by
        simpa [π] using hno.1
      have hsh_ij : ¬ ((Passage.logLine ⊤ (γ ω 1) p (θ 1) j).project 0).sharedAny
          ((Passage.logLine ⊤ (γ ω 0) p (θ 0) i).project 0) := by
        intro hsh
        rw [← heq ω 0 i, ← heq ω 1 j] at hsh
        exact hsh0 ((sharedAny_project_decks (j - n 1) (i - n 0)).1 hsh)
      exact no_runAlong_of_no_sharedAny
        (properLine_of_isLine (hl 1 (θ 1) j)) (properLine_of_isLine (hl 0 (θ 0) i))
        (hl 1 (θ 1) j).1 (hl 0 (θ 0) i).1 hsh_ij hst
  -- 4. Contact recurrence transferred from `p.rayLaw` via `ae_sample_shift`!
  have hrec_P : ∀ᵐ x ∂P,
      ContactsEmptyOrUnbounded (sheets p (θ 0) (γ x 0) 0).pos (sheets p (θ 0) (γ x 0) 1).pos := by
    have hQ : ∀ᵐ e ∂p.rayLaw, LogProps e ∧ ContactsEmptyOrUnbounded e.tipLog (deck 1 ∘ e.tipLog) :=
      (ae_logProps hp hk).and (ae_contacts_empty_or_unbounded_rayLaw hp hk)
    filter_upwards [ae_sample_shift hp hg hQ] with x hx
    obtain ⟨e, ⟨he, hrec⟩, i, hi⟩ := hx 0
    have hpos0 : (sheets p (θ 0) (γ x 0) 0).pos = deck i ∘ e.tipLog := by
      show (Passage.logLine ⊤ (γ x 0) p (θ 0) 0).pos = _
      rw [hi, logLine_pos he.toTipProps i 0 ⊤ rfl p (θ 0), add_zero]
    have hpos1 : (sheets p (θ 0) (γ x 0) 1).pos = deck i ∘ (deck 1 ∘ e.tipLog) := by
      show (Passage.logLine ⊤ (γ x 0) p (θ 0) 1).pos = _
      rw [hi, logLine_pos he.toTipProps i 1 ⊤ rfl p (θ 0)]
      funext t; unfold deck; simp; ring
    rw [hpos0, hpos1]
    have hdeck_inj : Function.Injective (deck i) := fun u v huv => by unfold deck at huv; exact add_right_cancel huv
    rcases hrec with hempty | hunbdd
    · left
      ext w; simp only [mem_inter_iff, mem_range, mem_empty_iff_false, iff_false, not_and, not_exists]
      rintro ⟨s, rfl⟩ t ht
      exact Set.eq_empty_iff_forall_notMem.1 hempty (e.tipLog s) ⟨⟨s, rfl⟩, ⟨t, hdeck_inj ht⟩⟩
    · right
      intro M
      obtain ⟨⟨z₁, ⟨⟨s₁, rfl⟩, ⟨t₁, ht₁⟩⟩, hre₁⟩, ⟨z₂, ⟨⟨s₂, rfl⟩, ⟨t₂, ht₂⟩⟩, hre₂⟩⟩ := hunbdd M
      refine ⟨⟨deck i (e.tipLog s₁), ⟨⟨s₁, rfl⟩, ⟨t₁, congrArg (deck i) ht₁⟩⟩, by rwa [re_deck]⟩,
              ⟨deck i (e.tipLog s₂), ⟨⟨s₂, rfl⟩, ⟨t₂, congrArg (deck i) ht₂⟩⟩, by rwa [re_deck]⟩⟩
  filter_upwards [hline, hbet, hnorun, hrec_P] with x hl hb hnr hr
  refine ⟨properLine_of_isLine (hl 0 (θ 0) 0), properLine_of_isLine (hl 1 (θ 1) 0),
    properLine_of_isLine (hl 0 (θ 0) 1), ?_, hb, hnr 0 0, hnr 1 0, hr⟩
  funext t
  change deck 1 (Ray.logPath ⊤ (γ x 0) t) = deck 1 (deck 0 (Ray.logPath ⊤ (γ x 0) t))
  unfold deck; simp

end IGBlueprint.Lib.N29_5
