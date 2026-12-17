import IGBlueprint.Lib.N15_1RetC
import IGBlueprint.Lib.N6_2Runs
import IGBlueprint.Lib.N6_2Contact
import IGBlueprint.Lib.N15_3Ins

/-!
# Node 15.1 (A-ret), first part: early real visits of a chord at any `K > 0`

The input of the restart step of IG.tex 7097-7099 ("in its own chart the future is locally
equivalent to an unforced chord, hence hits the real line arbitrarily soon"):

* `early_contact_of_runs`: on every run of a ready word with a right mark at `0` of cumulative
  weight below `K/2 - 2` and a nonnegative left weight at `0`, the first right mark meets the driver
  arbitrarily early (Bessel of dimension `c = (2 + weight)/K < 1/2`, `BesselAe`, `N6_2Runs`). No
  bound `K ≤ 4` is used.
* `hitsEarly_of_match'`, `path_hitsEarly'`: early visits of the stage pass to the constant-clock
  curve; non-constancy at the start comes from strict growth instead of injectivity.
* `EarlyIn`, `EarlyQ`, `measurableSet_earlyQ`: the early-visit event and a countable form.
* `ae_early_real`: for `0 < K` and a ready word with right weight at `0` below `K/2 - 2` and left
  weight at `0` nonnegative, the chord visits the closed real line arbitrarily early, almost surely.
  A passive mark at `0` is inserted first (`N15_3.chordal_insR`). For `K > 4` this covers every
  word with no mark at `0`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N15_1

open IGBlueprint

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable
  PathMeasurable.sph_borel

local notation "I" => unitInterval

/-! ### Early contact on runs -/

/-- **Early contact of the first right mark** at any `K > 0`. -/
theorem early_contact_of_runs {k : ℝ} (hk : 0 < k) {w : Word} (hw : w.ready)
    (hlen : 0 < w.right.length) (hx0 : w.xR ⟨0, hlen⟩ = 0)
    (hs : w.cum .right 0 < avoid k) (hother : 0 ≤ w.cum .left 0) (e : Experiment)
    (X : e.space → Stage) (hR : Runs k w e.law X) :
    ∀ᵐ ω ∂e.law, ∀ δ : ℝ, 0 < δ → ∃ t : ℝ≥0, 0 < t ∧ (t : ℝ) < δ ∧
      (X ω).V .right 0 t = (X ω).W t := by
  obtain ⟨-, ⟨F, B, hP, hE⟩, -⟩ := hR
  haveI := hP
  have hBm : ∀ r, Measurable (B r) := fun r => (hE.1.2.1 r).mono (F.le r) le_rfl
  obtain ⟨-, hR2⟩ := not_or.1 hw.2
  have hav : avoid k = k / 2 - 2 := rfl
  have hcR := N6_2Runs.cum_eq_right w
  have hcL := N6_2Runs.cum_eq_left w
  set c := (2 + ∑ i ∈ Finset.univ.filter (fun i => w.xR i = 0), w.ρR i) / k with hcdef
  have hc : 0 < c := div_pos (by linarith [not_le.1 hR2]) hk
  have hc2 : c < 1 / 2 := by
    rw [hcdef, div_lt_iff₀ hk]
    have := hs
    rw [hcR, hav] at this
    linarith
  have hX := fun n : ℕ => BesselAe.ae_zero_early_girsanov_ae hE.1 hBm (n : ℝ) hc hc2
  filter_upwards [ae_all_iff.2 hX, hE.2.2.2.2] with ω hXω hp
  exact N6_2Runs.early_right hk hp (N6_2Runs.life_pos hp hw.2) hw.1.2.1 hw.1.2.2.2 ⟨0, hlen⟩ hx0
    (by rw [← hcL]; exact hother) hcdef hc.le hXω

theorem pt_mem_realClosure_of_cone {z : ℂ} {s : Side} (hz : z ∈ N6_2Contact.Cone s) :
    pt z ∈ realClosure := by
  have e : z = ((z.re : ℝ) : ℂ) := Complex.ext (by simp) (by simp [hz.1])
  rw [e]
  exact subset_closure ⟨z.re, rfl⟩

/-- **Early real tips on every run.** -/
theorem early_real_of_runs {k : ℝ} (hk : 0 < k) {w : Word} (hw : w.ready)
    (hlen : 0 < w.right.length) (hx0 : w.xR ⟨0, hlen⟩ = 0)
    (hs : w.cum .right 0 < avoid k) (hother : 0 ≤ w.cum .left 0) (e : Experiment)
    (X : e.space → Stage) (hR : Runs k w e.law X) :
    ∀ᵐ ω ∂e.law, 0 < (X ω).life ∧ ∀ δ : ℝ, 0 < δ → ∃ v : ℝ≥0, 0 < v ∧ (v : ℝ) < δ ∧
      pt ((X ω).η v) ∈ realClosure := by
  have hcone := N6_2Contact.ae_contact_cone (s := .right) hw.1 hlen hR
  have hearly := early_contact_of_runs hk hw hlen hx0 hs hother e X hR
  obtain ⟨-, ⟨F, B, -, hE⟩, -⟩ := hR
  filter_upwards [hcone, hearly, hE.2.2.2.2] with ω hc he hp
  have hl : 0 < (X ω).life := N6_2Runs.life_pos hp hw.2
  refine ⟨hl, fun δ hδ => ?_⟩
  obtain ⟨r, hr0, hrl⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 hl
  have hr0' : (0 : ℝ) < r := by exact_mod_cast hr0
  obtain ⟨t, ht0, htδ, hteq⟩ := he (min δ r) (lt_min hδ hr0')
  have htr : t < r := NNReal.coe_lt_coe.1 (htδ.trans_le (min_le_right _ _))
  have htl : (t : ℝ≥0∞) < (X ω).life := (ENNReal.coe_lt_coe.2 htr).trans hrl
  exact ⟨t, ht0, htδ.trans_le (min_le_left _ _),
    pt_mem_realClosure_of_cone (hc t ht0 htl hteq)⟩

/-! ### From the stage to the curve -/

/-- **Early visits pass to a constant-clock curve** when the stage path is not constant near its
start. -/
theorem hitsEarly_of_match' {p q : RawCurve} {A : Set Sph} (hm : matchCost q p = 0)
    (hq : ∀ t, Curve.clock q t = (t : ℝ) * Curve.clock q 1)
    (hp0 : ∀ s : ℝ, 0 < s → ∃ s' : I, 0 < (s' : ℝ) ∧ (s' : ℝ) < s ∧ p s' ≠ p 0)
    (hA : ∀ ε : ℝ, 0 < ε → ∃ s : I, 0 < (s : ℝ) ∧ (s : ℝ) < ε ∧ p s ∈ A) :
    ∀ ε : ℝ, 0 < ε → ∃ t : I, 0 < (t : ℝ) ∧ (t : ℝ) < ε ∧ q t ∈ A := by
  obtain ⟨e, he⟩ := N6_2.match_seq hm
  have hq0 : q 0 = p 0 := N1_2.eq_at_of_match hm 0 fun e => N1_2.orderIso_zero e
  have hnc : ∀ t₀ : I, 0 < (t₀ : ℝ) → ¬ ∀ u : I, u ≤ t₀ → q u = q 0 := by
    intro t₀ ht₀ hc
    have h1 := N6_2.clock_eq_zero_of_const hc
    rw [hq t₀] at h1
    have h2 : Curve.clock q 1 = 0 := by
      rcases mul_eq_zero.1 h1 with h | h
      · exact absurd h ht₀.ne'
      · exact h
    obtain ⟨s, -, -, hne⟩ := hp0 1 one_pos
    obtain ⟨u, hu⟩ := N6_2.limit_point e he s
    rw [N6_2.const_of_clock_one h2 u, hq0] at hu
    exact hne hu.symm
  intro ε hε
  set u : I := ⟨min (ε / 2) (1 / 2), le_min (by linarith) (by norm_num),
    (min_le_right _ _).trans (by norm_num)⟩ with hudef
  have hu0 : (0 : ℝ) < u := lt_min (by linarith) (by norm_num)
  have huε : (u : ℝ) < ε := (min_le_left _ _).trans_lt (by linarith)
  obtain ⟨σ, -, φ, hφ, hlim⟩ := isCompact_univ.tendsto_subseq
    (x := fun k => e k u) (fun _ => mem_univ _)
  have hσ : 0 < (σ : ℝ) := by
    rcases σ.2.1.lt_or_eq with h | h
    · exact h
    · exfalso
      have hσ0 : σ = 0 := Subtype.ext h.symm
      subst hσ0
      apply hnc u hu0
      intro x hx
      have hr : Tendsto (fun k => ((e (φ k) u : I) : ℝ)) atTop (𝓝 0) :=
        (continuous_subtype_val.tendsto _).comp hlim
      have hr' : Tendsto (fun k => ((e (φ k) x : I) : ℝ)) atTop (𝓝 0) :=
        squeeze_zero (fun k => (e (φ k) x).2.1)
          (fun k => show ((e (φ k) x : I) : ℝ) ≤ e (φ k) u from (e (φ k)).monotone hx) hr
      have hx0 : Tendsto (fun k => e (φ k) x) atTop (𝓝 0) := tendsto_subtype_rng.2 hr'
      rw [eq_of_subseq he hφ hx0, hq0]
  obtain ⟨s, hs0, hsσ, hsA⟩ := hA σ hσ
  obtain ⟨s', hs'0, hs's, hs'ne⟩ := hp0 s hs0
  obtain ⟨⟨t, t'⟩, -, ψ, hψ, hlim'⟩ := isCompact_univ.tendsto_subseq
    (x := fun k => ((e (φ k)).symm s, (e (φ k)).symm s')) (fun _ => mem_univ _)
  have hΦ : StrictMono (φ ∘ ψ) := hφ.comp hψ
  have h1 : Tendsto (fun k => (e ((φ ∘ ψ) k)).symm s) atTop (𝓝 t) :=
    (continuous_fst.tendsto _).comp hlim'
  have h2 : Tendsto (fun k => (e ((φ ∘ ψ) k)).symm s') atTop (𝓝 t') :=
    (continuous_snd.tendsto _).comp hlim'
  have hqt : q t = p s := symm_lim he hΦ h1
  have hqt' : q t' = p s' := symm_lim he hΦ h2
  have ht't : t' ≤ t := le_of_tendsto_of_tendsto' h2 h1 fun k =>
    (e _).symm.monotone (show s' ≤ s from hs's.le)
  have hlimΦ : Tendsto (fun k => e ((φ ∘ ψ) k) u) atTop (𝓝 σ) := hlim.comp hψ.tendsto_atTop
  have htu : t ≤ u := by
    refine le_of_tendsto h1 ?_
    filter_upwards [hlimΦ.eventually (eventually_gt_nhds (show s < σ from hsσ))] with k hk
    exact ((OrderIso.symm_apply_lt _).2 hk).le
  refine ⟨t, ?_, lt_of_le_of_lt htu huε, by rw [hqt]; exact hsA⟩
  rcases t.2.1.lt_or_eq with h | h
  · exact h
  · exfalso
    have ht0 : t = 0 := Subtype.ext h.symm
    have ht'0 : t' = 0 :=
      le_antisymm (by rw [← ht0]; exact ht't) (show (0 : I) ≤ t' from t'.2.1)
    rw [ht'0, hq0] at hqt'
    exact hs'ne hqt'.symm

/-- **Early visits of a regular stage pass to its path.** -/
theorem path_hitsEarly' {a : Stage} (hg : a.generated) (hW : Continuous a.W) (hW0 : a.W 0 = 0)
    (hl : 0 < a.life) (hc : ContinuousOn a.fromTime I) {A : Set Sph}
    (hA : ∀ δ : ℝ, 0 < δ → ∃ v : ℝ≥0, 0 < v ∧ (v : ℝ) < δ ∧ pt (a.η v) ∈ A) :
    ∀ ε : ℝ, 0 < ε → ∃ t ∈ Ioo (0 : ℝ) ε, a.path.run t ∈ A := by
  obtain ⟨p, hp, hm, hqc⟩ := path_setup hc
  have hp0 : ∀ s : ℝ, 0 < s → ∃ s' : I, 0 < (s' : ℝ) ∧ (s' : ℝ) < s ∧ p s' ≠ p 0 := by
    intro s hs
    have hell := ell_pos hl
    have hγ0 : 0 < min (s / 2) (ell a / 2) := lt_min (by linarith) (by linarith)
    have hγs : min (s / 2) (ell a / 2) < s := (min_le_left _ _).trans_lt (by linarith)
    have hγl : min (s / 2) (ell a / 2) < ell a := (min_le_right _ _).trans_lt (by linarith)
    obtain ⟨hγ1, hγL⟩ := live_of_lt_ell hγ0.le hγl
    have hgr := fromTime_grows hg hW hW0 le_rfl hγ0 hγ1 hγL
    rw [not_subset] at hgr
    obtain ⟨_, ⟨σ, hσ, rfl⟩, hn⟩ := hgr
    have hσ1 : σ ≤ 1 := by linarith [hσ.2]
    have hfeq : ∀ σ' : ℝ, σ' = 0 → a.fromTime σ ∈ a.fromTime '' Icc 0 0 ∪ realClosure →
        False := fun _ _ h => hn h
    refine ⟨⟨σ, hσ.1, hσ1⟩, ?_, show σ < s by linarith [hσ.2], ?_⟩
    · show 0 < σ
      rcases hσ.1.lt_or_eq with h | h
      · exact h
      · exfalso
        exact hn (Or.inl ⟨0, ⟨le_rfl, le_rfl⟩, by rw [← h]⟩)
    · intro he
      apply hn
      refine Or.inl ⟨0, ⟨le_rfl, le_rfl⟩, ?_⟩
      have h0 := hp 0
      have h1 := hp ⟨σ, hσ.1, hσ1⟩
      exact h0.symm.trans (he.symm.trans h1)
  have hpA : ∀ ε : ℝ, 0 < ε → ∃ s : I, 0 < (s : ℝ) ∧ (s : ℝ) < ε ∧ p s ∈ A := by
    intro ε hε
    obtain ⟨v, hv0, hvε, hvA⟩ := hA ε hε
    have hv0' : (0 : ℝ) < v := hv0
    set x : ℝ := (v : ℝ) / (1 + v) with hxdef
    have hx0 : 0 < x := div_pos hv0' (by linarith)
    have hx1 : x < 1 := (div_lt_one (by linarith)).2 (by linarith)
    have hxv : x ≤ v := div_le_self hv0'.le (by linarith)
    refine ⟨⟨x, hx0.le, hx1.le⟩, hx0, lt_of_le_of_lt hxv hvε, ?_⟩
    rw [hp]
    show a.fromTime x ∈ A
    rw [N6_2.fromTime_of_lt hx1]
    have hratio : x / (1 - x) = v := by
      have h1 : (1 : ℝ) + v ≠ 0 := by linarith
      have h1x : 1 - x = 1 / (1 + v) := by
        rw [hxdef]
        field_simp
        try ring
      rw [h1x, hxdef]
      field_simp
    rw [hratio, Real.toNNReal_coe]
    exact hvA
  intro ε hε
  obtain ⟨t, ht0, htε, htA⟩ := hitsEarly_of_match' hm hqc hp0 hpA ε hε
  exact ⟨t, ⟨ht0, htε⟩, by rw [N1_2.run_eq_rep]; exact htA⟩

/-! ### The early-visit event -/

/-- Visits to `E` at arbitrarily early curve times. -/
def EarlyIn (E : Set Sph) (c : Curve) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ t ∈ Ioo (0 : ℝ) ε, c.run t ∈ E

/-- A countable form of `EarlyIn`. -/
def EarlyQ (E : Set Sph) (c : Curve) : Prop :=
  ∀ n : ℕ, ∃ m : ℕ, ∀ j : ℕ, ∃ r : ℚ, 1 / ((m : ℝ) + 1) ≤ r ∧ (r : ℝ) ≤ 1 / ((n : ℝ) + 2) ∧
    Metric.infDist (c.run r) E < 1 / ((j : ℝ) + 1)

theorem measurableSet_earlyQ (E : Set Sph) : MeasurableSet {c : Curve | EarlyQ E c} := by
  have hi : ∀ (j : ℕ) (s : ℝ), Measurable fun c : Curve =>
      Metric.infDist (c.run s) E < 1 / ((j : ℝ) + 1) := fun j s =>
    measurableSet_setOf.1 (measurableSet_lt
      ((Metric.continuous_infDist_pt E).measurable.comp (N1_1.measurable_run s)) measurable_const)
  refine measurableSet_setOf.2 ?_
  unfold EarlyQ
  exact Measurable.forall fun n : ℕ => Measurable.exists fun m : ℕ =>
    Measurable.forall fun j : ℕ => Measurable.exists fun r : ℚ =>
      measurable_const.and (measurable_const.and (hi j (r : ℝ)))

theorem earlyQ_of_earlyIn {E : Set Sph} {c : Curve} (h : EarlyIn E c) : EarlyQ E c := by
  intro n
  obtain ⟨t, ht, htE⟩ := h (1 / ((n : ℝ) + 2)) (by positivity)
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt ht.1
  refine ⟨m, fun j => ?_⟩
  have hn2 : 1 / ((n : ℝ) + 2) ≤ 1 / 2 :=
    one_div_le_one_div_of_le (by norm_num) (by linarith [(n.cast_nonneg : (0 : ℝ) ≤ n)])
  have ht1 : t < 1 := by linarith [ht.2]
  have hca : ContinuousAt c.run t :=
    (N1_2.continuousOn_run c).continuousAt (Icc_mem_nhds ht.1 ht1)
  have hj : (0 : ℝ) < 1 / ((j : ℝ) + 1) := by positivity
  obtain ⟨δ, hδ, hcont⟩ := Metric.continuousAt_iff.1 hca _ hj
  obtain ⟨r, hr1, hr2⟩ := exists_rat_btwn
    (show max (1 / ((m : ℝ) + 1)) (t - δ) < t from max_lt hm (by linarith))
  refine ⟨r, (le_max_left _ _).trans hr1.le, by linarith [ht.2], ?_⟩
  have hd : dist (c.run r) (c.run t) < 1 / ((j : ℝ) + 1) := hcont (show dist (r : ℝ) t < δ by
    rw [Real.dist_eq, abs_of_neg (by linarith)]
    linarith [(le_max_right (1 / ((m : ℝ) + 1)) (t - δ)).trans_lt hr1])
  exact (Metric.infDist_le_dist_of_mem htE).trans_lt hd

theorem earlyIn_of_earlyQ {E : Set Sph} (hE : IsClosed E) (hne : E.Nonempty) {c : Curve}
    (h : EarlyQ E c) : EarlyIn E c := by
  intro ε hε
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
  obtain ⟨m, hm⟩ := h n
  have hn12 : 1 / ((n : ℝ) + 2) < 1 / ((n : ℝ) + 1) :=
    one_div_lt_one_div_of_lt (by positivity) (by linarith)
  have hn2 : 1 / ((n : ℝ) + 2) ≤ 1 := by
    rw [div_le_one (by positivity)]
    linarith [(n.cast_nonneg : (0 : ℝ) ≤ n)]
  have hm0 : (0 : ℝ) < 1 / ((m : ℝ) + 1) := by positivity
  obtain ⟨r₀, hr₀1, hr₀2, -⟩ := hm 0
  have hKI : Icc (1 / ((m : ℝ) + 1)) (1 / ((n : ℝ) + 2)) ⊆ I :=
    fun x hx => ⟨hm0.le.trans hx.1, hx.2.trans hn2⟩
  have hfc : ContinuousOn (fun x => Metric.infDist (c.run x) E)
      (Icc (1 / ((m : ℝ) + 1)) (1 / ((n : ℝ) + 2))) :=
    (Metric.continuous_infDist_pt _).comp_continuousOn ((N1_2.continuousOn_run c).mono hKI)
  have hKne : (Icc (1 / ((m : ℝ) + 1)) (1 / ((n : ℝ) + 2))).Nonempty :=
    ⟨r₀, hr₀1, hr₀2⟩
  obtain ⟨x, hxK, hxmin⟩ := isCompact_Icc.exists_isMinOn hKne hfc
  have hf0 : Metric.infDist (c.run x) E ≤ 0 := by
    refine le_of_forall_pos_lt_add fun δ hδ => ?_
    obtain ⟨j, hj⟩ := exists_nat_one_div_lt hδ
    obtain ⟨r, hr1, hr2, hr⟩ := hm j
    have hle := isMinOn_iff.1 hxmin (r : ℝ) ⟨hr1, hr2⟩
    have := hle.trans_lt hr
    linarith
  have hx0 : Metric.infDist (c.run x) E = 0 := le_antisymm hf0 Metric.infDist_nonneg
  refine ⟨x, ⟨hm0.trans_le hxK.1, by linarith [hxK.2]⟩, ?_⟩
  exact (hE.mem_iff_infDist_zero hne).2 hx0

/-! ### Early real visits of a chord -/

theorem threshold_iff_cum (w : Word) :
    InteractingSLE.ForceWord.ThresholdCondition w.ρL w.ρR 0 w.xL w.xR ↔
      w.cum .left 0 ≤ -2 ∨ w.cum .right 0 ≤ -2 := by
  rw [N6_2Runs.cum_eq_left, N6_2Runs.cum_eq_right]
  simp only [InteractingSLE.ForceWord.ThresholdCondition, Finset.sum_filter]

theorem ready_insR {w : Word} (hw : w.ready) : (N15_3.insR w 0 0).ready := by
  refine ⟨N15_3.ordered_insR hw.1 (Nat.zero_le _) le_rfl
    (fun i hi => absurd hi (Nat.not_lt_zero _)) (fun i _ => hw.1.2.2.2 i), fun h => hw.2 ?_⟩
  rw [threshold_iff_cum] at h ⊢
  rwa [N15_3.cum_insR w (Nat.zero_le _) 0, N15_3.cum_insR w (Nat.zero_le _) 0] at h

/-- **Early real visits of a chord**, almost surely, for a ready word with right weight at `0`
below `K/2 - 2` and nonnegative left weight at `0`. -/
theorem ae_early_real {K : ℝ} (hK : 0 < K) {w : Word} (hw : w.ready)
    (hs : w.cum .right 0 < avoid K) (hother : 0 ≤ w.cum .left 0) :
    ∀ᵐ c ∂chordal K w, EarlyIn realClosure c := by
  have hne : realClosure.Nonempty := ⟨realPt 0, subset_closure ⟨0, rfl⟩⟩
  set w' := N15_3.insR w 0 0 with hw'def
  have hw' : w'.ready := ready_insR hw
  have hlen : 0 < w'.right.length := by
    have := N15_3.len_insR (w := w) (Nat.zero_le _) 0
    show 0 < (N15_3.insR w 0 0).right.length
    omega
  have hx0 : w'.xR ⟨0, hlen⟩ = 0 :=
    congrArg Prod.fst (N15_3.get_insR_self (w := w) (Nat.zero_le _) 0)
  have hs' : w'.cum .right 0 < avoid K := by
    rw [hw'def, N15_3.cum_insR w (Nat.zero_le _) 0]
    exact hs
  have hother' : 0 ≤ w'.cum .left 0 := by
    rw [hw'def, N15_3.cum_insR w (Nat.zero_le _) 0]
    exact hother
  have heq : chordal K w' = chordal K w :=
    N15_3.chordal_insR hK hw.1 (Nat.zero_le _) le_rfl
      (fun i hi => absurd hi (Nat.not_lt_zero _)) (fun i _ => hw.1.2.2.2 i)
  rw [← heq]
  have hQ : ∀ᵐ c ∂chordal K w', EarlyQ realClosure c := by
    refine ae_chordal_of_runs hK hw'.1 (measurableSet_earlyQ _) fun e X hR => ?_
    have hreal := early_real_of_runs hK hw' hlen hx0 hs' hother' e X hR
    obtain ⟨-, ⟨F, B, -, hE⟩, hfg⟩ := hR
    filter_upwards [hreal, hfg, hE.2.2.2.2] with ω hr hfg' hp
    exact earlyQ_of_earlyIn (path_hitsEarly' hfg'.2 hfg'.1.1 hp.1 hr.1
      (PathMeasurable.fromTime_continuousOn_good (PathMeasurable.good_of_generated hfg'.2))
      hr.2)
  exact hQ.mono fun c hc => earlyIn_of_earlyQ isClosed_closure hne hc

end IGBlueprint.Lib.N15_1
