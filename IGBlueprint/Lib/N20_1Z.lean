import IGBlueprint.Lib.N20_1T
import IGBlueprint.Lib.N20_1
import IGBlueprint.RadialMarkov
import Mathlib.Probability.Martingale.Convergence
import Mathlib.Data.NNRat.Encodable

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N20_1Z

open IGBlueprint IGBlueprint.Lib

/-! # The restart and 0-1 step of 20.1

* `ae_mem_of_lower`: Lévy's 0-1 law in the form used by the printed proof. If an event `E` of the
  limit σ-algebra has conditional probability at least `p > 0` given `ℱ n` for all large `n`
  (tested on the sets of `ℱ n`), then `E` holds almost surely.
* `filt`: the filtration of pasts at integer times; `Ev ε` (eventually on a countable grid the
  measurable tip has modulus at most `ε`) and `Cc` (some integer-time inverse map is bounded away
  from the circle on a countable dense set) are measurable for its limit.
* `lower_rest`: restart (`RadialMarkov`) at an integer time `n` bounds the conditional probability
  of `{rest n ∈ M}` below by `p` when every one-force law gives `M` at least `p`.
* `mem_Ev_of_rest`, `Cc_of_closure`: the deterministic restart steps (Schwarz–Harnack, and compact
  containment carried through a restart).
* `ae_tendsto_tip`, `ae_compact`: the two conclusions of the first conjunct of 20.1 from a uniform
  positive-probability input.
-/

section Levy

variable {Ω : Type*} {m0 : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]

theorem ae_mem_of_lower (ℱ : Filtration ℕ m0) {E : Set Ω} (hE : MeasurableSet[⨆ n, ℱ n] E)
    {p : ℝ≥0∞} (hp : 0 < p)
    (h : ∀ᶠ n in atTop, ∀ S, MeasurableSet[ℱ n] S → p * P S ≤ P (S ∩ E)) :
    ∀ᵐ ω ∂P, ω ∈ E := by
  have hle : (⨆ n, ℱ n) ≤ m0 := iSup_le ℱ.le
  have hE0 : MeasurableSet E := hle _ hE
  set f : Ω → ℝ := E.indicator fun _ => 1 with hf
  have hfi : Integrable f P := (integrable_const (1 : ℝ)).indicator hE0
  have hfm : StronglyMeasurable[⨆ n, ℱ n] f := stronglyMeasurable_const.indicator hE
  have hlim := hfi.tendsto_ae_condExp hfm
  obtain ⟨N, hN⟩ := eventually_atTop.1 h
  have hp1 : p ≤ 1 := by
    have := hN N le_rfl univ MeasurableSet.univ
    rw [measure_univ, mul_one, univ_inter] at this
    exact this.trans prob_le_one
  have hpt : p ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top hp1
  have hp0 : 0 < p.toReal := ENNReal.toReal_pos hp.ne' hpt
  have hlow : ∀ n, N ≤ n → ∀ᵐ ω ∂P, p.toReal ≤ (P[f | ℱ n]) ω := by
    intro n hn
    have hm := ℱ.le n
    have hgm : StronglyMeasurable[ℱ n] (P[f | ℱ n]) := stronglyMeasurable_condExp
    have hcm : StronglyMeasurable[ℱ n] (fun _ : Ω => p.toReal) := stronglyMeasurable_const
    refine ae_of_ae_trim hm ?_
    refine ae_le_of_forall_setIntegral_le ((integrable_const _).trim hm hcm)
      (integrable_condExp.trim hm hgm) fun S hS _ => ?_
    rw [← setIntegral_trim hm hcm hS, ← setIntegral_trim hm hgm hS,
      setIntegral_condExp hm hfi hS, hf, setIntegral_indicator hE0, setIntegral_const,
      setIntegral_const, smul_eq_mul, smul_eq_mul, mul_one]
    have := hN n hn S hS
    rw [Measure.real, Measure.real, mul_comm]
    have h2 := ENNReal.toReal_mono (measure_ne_top P _) this
    rwa [ENNReal.toReal_mul] at h2
  have hall : ∀ᵐ ω ∂P, ∀ n, N ≤ n → p.toReal ≤ (P[f | ℱ n]) ω := by
    rw [ae_all_iff]
    intro n
    by_cases hn : N ≤ n
    · filter_upwards [hlow n hn] with ω hω _ using hω
    · exact Eventually.of_forall fun ω h => absurd h hn
  filter_upwards [hlim, hall] with ω hω hω'
  have hge : p.toReal ≤ f ω :=
    ge_of_tendsto hω (eventually_atTop.2 ⟨N, hω'⟩)
  by_contra hω0
  rw [hf, indicator_of_notMem hω0] at hge
  linarith

end Levy

/-! ### The filtration of pasts at integer times -/

section Rad

/-- The type of a retained history. -/
abbrev Hist := (ℝ≥0 → ℝ) × (ℕ → ℝ≥0 → ℝ) × ℝ≥0∞

theorem measurable_V : Measurable fun r : Radial => r.V :=
  measurable_fst.comp (measurable_snd.comp N20_1T.measurable_tuple)

theorem measurable_life : Measurable fun r : Radial => r.life :=
  measurable_fst.comp (measurable_snd.comp (measurable_snd.comp N20_1T.measurable_tuple))

theorem measurable_past (t : ℝ≥0) : Measurable fun r : Radial => r.past t := by
  unfold Radial.past
  refine Measurable.prodMk ?_ (Measurable.prodMk ?_ ?_)
  · exact Measurable.of_eval fun s => (measurable_pi_apply _).comp N20_1T.measurable_W
  · exact Measurable.of_eval fun i => Measurable.of_eval fun s =>
      (measurable_pi_apply _).comp ((measurable_pi_apply i).comp measurable_V)
  · exact Measurable.ite (measurableSet_le measurable_life measurable_const) measurable_life
      measurable_const

/-- The history up to `n` read from a longer history. -/
def cut (n : ℝ≥0) (h : Hist) : Hist :=
  (fun s => h.1 (min n s), fun i s => h.2.1 i (min n s), if h.2.2 ≤ n then h.2.2 else ⊤)

theorem measurable_cut (n : ℝ≥0) : Measurable (cut n) := by
  unfold cut
  refine Measurable.prodMk ?_ (Measurable.prodMk ?_ ?_)
  · exact Measurable.of_eval fun s => (measurable_pi_apply _).comp measurable_fst
  · exact Measurable.of_eval fun i => Measurable.of_eval fun s =>
      (measurable_pi_apply _).comp ((measurable_pi_apply i).comp
        (measurable_fst.comp measurable_snd))
  · have h2 : Measurable fun h : Hist => h.2.2 := measurable_snd.comp measurable_snd
    exact Measurable.ite (measurableSet_le h2 measurable_const) h2 measurable_const

theorem cut_past {n m : ℝ≥0} (hnm : n ≤ m) (r : Radial) : cut n (r.past m) = r.past n := by
  unfold cut Radial.past
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · funext s
    show r.W (min m (min n s)) = r.W (min n s)
    rw [min_eq_right ((min_le_left n s).trans hnm)]
  · funext i s
    show r.V i (min m (min n s)) = r.V i (min n s)
    rw [min_eq_right ((min_le_left n s).trans hnm)]
  · show (if (if r.life ≤ m then r.life else ⊤) ≤ n then (if r.life ≤ m then r.life else ⊤)
      else ⊤) = if r.life ≤ n then r.life else ⊤
    by_cases h1 : r.life ≤ n
    · have h2 : r.life ≤ m := h1.trans (by exact_mod_cast hnm)
      simp [h1, h2]
    · by_cases h2 : r.life ≤ m
      · simp [h1, h2]
      · simp [h1, h2]

/-- The filtration of pasts at integer times. -/
def filt : Filtration ℕ (inferInstance : MeasurableSpace Radial) where
  seq n := MeasurableSpace.comap (fun r : Radial => r.past (n : ℝ≥0)) inferInstance
  mono' n m hnm := by
    intro s hs
    obtain ⟨t, ht, rfl⟩ := hs
    refine ⟨cut n ⁻¹' t, measurable_cut n ht, ?_⟩
    ext r
    simp only [mem_preimage]
    rw [cut_past (by exact_mod_cast hnm)]
  le' n := (measurable_past n).comap_le

theorem measurable_W_iSup : Measurable[⨆ n, filt n] fun r : Radial => r.W := by
  letI : MeasurableSpace Radial := ⨆ n, filt n
  refine Measurable.of_eval fun s => ?_
  have h : (fun r : Radial => r.W s) =
      (fun h : Hist => h.1 s) ∘ fun r : Radial => r.past ((⌈s⌉₊ : ℕ) : ℝ≥0) := by
    funext r
    simp only [Function.comp, Radial.past]
    rw [min_eq_right (Nat.le_ceil s)]
  rw [h]
  have hm : Measurable[filt ⌈s⌉₊] fun r : Radial => r.past ((⌈s⌉₊ : ℕ) : ℝ≥0) :=
    Measurable.of_comap_le le_rfl
  exact (((measurable_pi_apply s).comp measurable_fst).comp hm).mono
    (le_iSup (fun n => filt n) ⌈s⌉₊) le_rfl

/-! ### The event and the deterministic restart step -/

/-- The countable grid of times `j + a/(c+1)`. -/
def grid (j a c : ℕ) : ℝ≥0 := j + a / (c + 1)

/-- Eventually on the grid, the measurable tip has modulus at most `ε`. -/
def Ev (ε : ℝ) : Set Radial :=
  {r | ∃ N : ℕ, ∀ j, N ≤ j → ∀ a c : ℕ, ‖N20_1T.tipM (grid j a c) r.W‖ ≤ ε}

theorem measurableSet_Ev (ε : ℝ) : MeasurableSet[⨆ n, filt n] (Ev ε) := by
  have : Ev ε = ⋃ N : ℕ, ⋂ j : ℕ, ⋂ (_ : N ≤ j), ⋂ a : ℕ, ⋂ c : ℕ,
      {r : Radial | ‖N20_1T.tipM (grid j a c) r.W‖ ≤ ε} := by
    ext r
    simp [Ev]
  rw [this]
  letI : MeasurableSpace Radial := ⨆ n, filt n
  refine MeasurableSet.iUnion fun N => MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ =>
    MeasurableSet.iInter fun a => MeasurableSet.iInter fun c => ?_
  exact measurableSet_le (((N20_1T.measurable_tipM _).comp measurable_W_iSup).norm)
    measurable_const

theorem Ev_mono {ε₁ ε₂ : ℝ} (h : ε₁ ≤ ε₂) : Ev ε₁ ⊆ Ev ε₂ := by
  rintro r ⟨N, hN⟩
  exact ⟨N, fun j hj a c => (hN j hj a c).trans h⟩

/-- `L` is the radial limit at time `t` of the inverse radial map at the driver. -/
def TipLim (W : Angle) (t : ℝ≥0) (L : ℂ) : Prop :=
  Tendsto (fun m : ℕ => radialInv W t (((N20_1T.rho m : ℝ) : ℂ) * cis (W t))) atTop (𝓝 L)

/-- Eventually on the grid, the radial limits exist and have modulus at most `b`. -/
def TipSmall (b : ℝ) (x : Radial) : Prop :=
  ∃ N : ℕ, ∀ j, N ≤ j → ∀ a c : ℕ, ∃ L, ‖L‖ ≤ b ∧ TipLim x.W (grid j a c) L

/-- The deterministic restart step: small radial limits after `n` give a small tip, by the
Schwarz–Harnack bound for the inverse map at time `n`. -/
theorem mem_Ev_of_rest {r : Radial} (hc : Continuous r.W) (hv : r.valid) (hl : r.life = ⊤)
    {b : ℝ} (hb : b < 1) (n : ℕ) (hs : TipSmall b (r.rest n)) :
    r ∈ Ev (b * Real.exp (-((n : ℝ) * (1 - b) / (1 + b)))) := by
  obtain ⟨N, hN⟩ := hs
  refine ⟨n + N, fun j hj a c => ?_⟩
  obtain ⟨j', rfl⟩ := Nat.exists_eq_add_of_le (le_trans (Nat.le_add_right n N) hj)
  have hj' : N ≤ j' := by omega
  obtain ⟨L, hL, hlim⟩ := hN j' hj' a c
  have hT : grid (n + j') a c = (n : ℝ≥0) + grid j' a c := by
    unfold grid
    push_cast
    ring
  rw [hT]
  set T' : ℝ≥0 := grid j' a c
  have hgen : diskGenerated r.W ((n : ℝ≥0) + T') :=
    hv.2 _ (by rw [hl]; exact ENNReal.coe_lt_top)
  rw [N20_1T.tipM_eq hc hgen]
  have h1 := N20_1T.tendsto_radialInv_tip hgen
  have hLD : L ∈ D := by
    show L ∈ Metric.ball (0 : ℂ) 1
    exact mem_ball_zero_iff.2 (by linarith)
  have hcont : ContinuousAt (radialInv r.W n) L :=
    ((radialInv_differentiableOn (RadSew.contW hc n)).differentiableAt
      (Metric.isOpen_ball.mem_nhds hLD)).continuousAt
  have h2 : Tendsto (fun m : ℕ => radialInv r.W ((n : ℝ≥0) + T')
      (((N20_1T.rho m : ℝ) : ℂ) * cis (r.W ((n : ℝ≥0) + T')))) atTop
      (𝓝 (radialInv r.W n L)) := by
    refine (hcont.tendsto.comp hlim).congr fun m => ?_
    have hz : ((N20_1T.rho m : ℝ) : ℂ) * cis (r.W ((n : ℝ≥0) + T')) ∈ D := by
      show _ ∈ Metric.ball (0 : ℂ) 1
      rw [mem_ball_zero_iff, norm_mul, norm_cis, mul_one, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (N20_1T.rho_nonneg m)]
      exact N20_1T.rho_lt_one m
    rw [RadSew.radialInv_add hc hz]
    rfl
  rw [tendsto_nhds_unique h1 h2]
  exact N20_1.norm_radialInv_le (RadSew.contW hc n) hb hL

/-- Grid times approximate every time from above `j`. -/
theorem tendsto_grid (N : ℕ) (x : ℝ≥0) :
    Tendsto (fun c : ℕ => grid N ⌊x * (c + 1)⌋₊ c) atTop (𝓝 ((N : ℝ≥0) + x)) := by
  unfold grid
  refine Tendsto.const_add _ ?_
  have hlo : Tendsto (fun c : ℕ => x - 1 / ((c : ℝ≥0) + 1)) atTop (𝓝 (x - 0)) := by
    refine tendsto_const_nhds.sub ?_
    have h : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    rw [← NNReal.tendsto_coe]
    simpa using h
  rw [tsub_zero] at hlo
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hlo tendsto_const_nhds (fun c => ?_) fun c => ?_
  · have hc : (0 : ℝ≥0) < (c : ℝ≥0) + 1 := by positivity
    rw [tsub_le_iff_right, ← add_div, le_div_iff₀ hc]
    exact (Nat.lt_floor_add_one _).le
  · have hc : (0 : ℝ≥0) < (c : ℝ≥0) + 1 := by positivity
    rw [div_le_iff₀ hc]
    exact Nat.floor_le (by positivity)

/-- On a valid path with infinite lifetime and a continuous driver, membership in `Ev ε` bounds the
tip at all late times. -/
theorem norm_tip_le_of_mem_Ev {r : Radial} (hc : Continuous r.W) (hv : r.valid)
    (hl : r.life = ⊤) {ε : ℝ} (hr : r ∈ Ev ε) : ∃ N : ℕ, ∀ t : ℝ≥0, (N : ℝ≥0) ≤ t →
      ‖r.tip t‖ ≤ ε := by
  obtain ⟨N, hN⟩ := hr
  have htc : Continuous r.tip := by
    have h := hv.1
    rw [hl] at h
    have hu : {t : ℝ≥0 | (t : ℝ≥0∞) < ⊤} = univ := by
      ext t
      simp
    rw [hu] at h
    exact continuousOn_univ.1 h
  refine ⟨N, fun t ht => ?_⟩
  obtain ⟨x, rfl⟩ := exists_add_of_le ht
  have hlim := (htc.tendsto _).comp (tendsto_grid N x)
  refine le_of_tendsto' hlim.norm fun c => ?_
  have h := hN N le_rfl ⌊x * (c + 1)⌋₊ c
  rwa [N20_1T.tipM_eq hc (hv.2 _ (by rw [hl]; exact ENNReal.coe_lt_top))] at h

/-! ### Restart at integer times and the 0-1 argument -/

theorem atCut_one (w v ρ : ℝ) (r : Radial) (t : ℝ≥0) :
    r.atCut (CircleWord.one w v ρ) t = CircleWord.one (r.W t) (r.W t + r.oneGap t) ρ := by
  unfold Radial.atCut CircleWord.one Radial.oneGap
  simp [CircleWord.ρ, CircleWord.turns, List.ofFn_succ]

theorem tendsto_bound {b : ℝ} (hb0 : 0 ≤ b) (hb : b < 1) :
    Tendsto (fun n : ℕ => b * Real.exp (-((n : ℝ) * (1 - b) / (1 + b)))) atTop (𝓝 0) := by
  have h1 : Tendsto (fun n : ℕ => (n : ℝ) * (1 - b) / (1 + b)) atTop atTop :=
    (tendsto_natCast_atTop_atTop.atTop_mul_const (by linarith)).atTop_div_const (by linarith)
  have h2 := (Real.tendsto_exp_neg_atTop_nhds_zero.comp h1).const_mul b
  simpa using h2

/-- The conditional lower bound at an integer time, from the restart at that time. -/
theorem lower_rest (q ρ μ : ℝ)
    (hMk : ∀ w x, x ∈ Icc (0 : ℝ) (2 * π) → RadialMarkov q μ (CircleWord.one w (w + x) ρ))
    (hgood : ∀ w x, x ∈ Icc (0 : ℝ) (2 * π) → ∀ᵐ r ∂OneRadial q ρ μ w x,
      r.life = ⊤ ∧ r.valid ∧ Continuous r.W ∧ ∀ t, r.oneGap t ∈ Icc (0 : ℝ) (2 * π))
    {M : Set Radial} (hM : MeasurableSet M) {p : ℝ≥0∞}
    (hMp : ∀ w x, x ∈ Icc (0 : ℝ) (2 * π) → p ≤ OneRadial q ρ μ w x M)
    {w x : ℝ} (hx : x ∈ Icc (0 : ℝ) (2 * π)) (n : ℕ) (S : Set Radial)
    (hS : MeasurableSet[filt n] S) :
    p * OneRadial q ρ μ w x S ≤ OneRadial q ρ μ w x (S ∩ {r | r.rest n ∈ M}) := by
  obtain ⟨S', hS', rfl⟩ := hS
  have hRS : RecordStop (radial q μ (CircleWord.one w (w + x) ρ)) Radial.past
      (fun _ => (n : ℝ≥0)) :=
    ⟨aemeasurable_const, fun t => ⟨{_r | (n : ℝ≥0) ≤ t}, MeasurableSet.const _,
      ae_of_all _ fun _ => Iff.rfl⟩⟩
  obtain ⟨-, hG⟩ := hMk w x hx _ hRS
  have hA : MeasurableSet ((univ : Set ℝ≥0) ×ˢ (S' ×ˢ (univ : Set CircleWord))) :=
    MeasurableSet.univ.prod (hS'.prod MeasurableSet.univ)
  have key := hG.2.2.2.2 _ M hA hM
  rw [Measure.restrict_eq_self_of_ae_mem] at key
  swap
  · filter_upwards [hgood w x hx] with r hr
    show ((n : ℝ≥0) : ℝ≥0∞) < r.life
    rw [hr.1]
    exact ENNReal.coe_lt_top
  have hset : {r : Radial | r.record (CircleWord.one w (w + x) ρ) n ∈
      (univ : Set ℝ≥0) ×ˢ (S' ×ˢ (univ : Set CircleWord)) ∧ r.rest n ∈ M} =
      (fun r : Radial => r.past (n : ℝ≥0)) ⁻¹' S' ∩ {r | r.rest n ∈ M} := by
    ext r
    simp [Radial.record]
  have hpre : (fun r : Radial => r.record (CircleWord.one w (w + x) ρ) n) ⁻¹'
      ((univ : Set ℝ≥0) ×ˢ (S' ×ˢ (univ : Set CircleWord))) =
      (fun r : Radial => r.past (n : ℝ≥0)) ⁻¹' S' := by
    ext r
    simp [Radial.record]
  simp only [hset, hpre] at key
  show p * OneRadial q ρ μ w x _ ≤ _
  unfold OneRadial
  rw [key, ← setLIntegral_const]
  refine lintegral_mono_ae (ae_restrict_of_ae ?_)
  filter_upwards [hgood w x hx] with r hr
  simp only [Radial.record]
  rw [atCut_one]
  exact hMp _ _ (hr.2.2.2 n)

/-- The restart and 0-1 step of 20.1. If from every gap the restarted path has small radial limits
with probability at least `p > 0` (on a measurable event `M`), then the tip tends to the target
almost surely, from every gap. -/
theorem ae_tendsto_tip (q ρ μ : ℝ)
    (hP : ∀ w x, x ∈ Icc (0 : ℝ) (2 * π) → IsProbabilityMeasure (OneRadial q ρ μ w x))
    (hMk : ∀ w x, x ∈ Icc (0 : ℝ) (2 * π) → RadialMarkov q μ (CircleWord.one w (w + x) ρ))
    (hgood : ∀ w x, x ∈ Icc (0 : ℝ) (2 * π) → ∀ᵐ r ∂OneRadial q ρ μ w x,
      r.life = ⊤ ∧ r.valid ∧ Continuous r.W ∧ ∀ t, r.oneGap t ∈ Icc (0 : ℝ) (2 * π))
    (hpos : ∃ b : ℝ, 0 ≤ b ∧ b < 1 ∧ ∃ p : ℝ≥0∞, 0 < p ∧ ∃ M : Set Radial, MeasurableSet M ∧
      (∀ x ∈ M, Continuous x.W → TipSmall b x) ∧
      ∀ w x, x ∈ Icc (0 : ℝ) (2 * π) → p ≤ OneRadial q ρ μ w x M) :
    ∀ w x, x ∈ Icc (0 : ℝ) (2 * π) → ∀ᵐ r ∂OneRadial q ρ μ w x, Tendsto r.tip atTop (𝓝 0) := by
  obtain ⟨b, hb0, hb, p, hp, M, hM, hMs, hMp⟩ := hpos
  intro w x hx
  haveI := hP w x hx
  have hlow := lower_rest q ρ μ hMk hgood hM hMp (w := w) hx
  have hEv : ∀ ε > 0, ∀ᵐ r ∂OneRadial q ρ μ w x, r ∈ Ev ε := by
    intro ε hε
    refine ae_mem_of_lower filt (measurableSet_Ev ε) hp ?_
    filter_upwards [(tendsto_bound hb0 hb).eventually (Iic_mem_nhds hε)] with n hn S hS
    refine (hlow n S hS).trans (measure_mono_ae ?_)
    filter_upwards [hgood w x hx] with r hr
    rintro ⟨hrS, hrM⟩
    refine ⟨hrS, Ev_mono hn (mem_Ev_of_rest hr.2.2.1 hr.2.1 hr.1 hb n (hMs _ hrM ?_))⟩
    exact hr.2.2.1.comp (continuous_const.add continuous_id)
  have hall : ∀ᵐ r ∂OneRadial q ρ μ w x, ∀ k : ℕ, r ∈ Ev (1 / ((k : ℝ) + 1)) :=
    ae_all_iff.2 fun k => hEv _ (by positivity)
  filter_upwards [hall, hgood w x hx] with r hr hg
  obtain ⟨hl, hv, hc, -⟩ := hg
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
  obtain ⟨N, hN⟩ := norm_tip_le_of_mem_Ev hc hv hl (hr k)
  refine ⟨N, fun t ht => ?_⟩
  rw [dist_zero_right]
  exact lt_of_le_of_lt (hN t ht) hk

/-! ### Compact containment of a target closure -/

/-- A countable dense set of the plane. -/
def Sd : Set ℂ := (TopologicalSpace.exists_countable_dense ℂ).choose

/-- At some integer time the inverse map is bounded by `1 - 1/(k+2)` on the dense set. -/
def Cc : Set Radial :=
  {r | ∃ t k : ℕ, ∀ z ∈ Sd ∩ D, ‖radialInv (N20_1T.toC r.W) t z‖ ≤ 1 - 1 / ((k : ℝ) + 2)}

theorem measurableSet_Cc : MeasurableSet[⨆ n, filt n] Cc := by
  have hc : (Sd ∩ D).Countable :=
    (TopologicalSpace.exists_countable_dense ℂ).choose_spec.1.mono inter_subset_left
  have : Cc = ⋃ t : ℕ, ⋃ k : ℕ, ⋂ z ∈ Sd ∩ D,
      {r : Radial | ‖radialInv (N20_1T.toC r.W) t z‖ ≤ 1 - 1 / ((k : ℝ) + 2)} := by
    ext r
    simp [Cc]
  rw [this]
  letI : MeasurableSpace Radial := ⨆ n, filt n
  refine MeasurableSet.iUnion fun t => MeasurableSet.iUnion fun k =>
    MeasurableSet.biInter hc fun z hz => ?_
  have hz' : ‖z‖ < 1 := mem_ball_zero_iff.1 hz.2
  exact measurableSet_le ((((N20_1T.continuous_radialInv_point t hz').measurable).comp
    (N20_1T.measurable_toC.comp measurable_W_iSup)).norm) measurable_const

theorem norm_le_of_dense {f : ℂ → ℂ} (hf : ContinuousOn f D) {c : ℝ}
    (h : ∀ z ∈ Sd ∩ D, ‖f z‖ ≤ c) : ∀ z ∈ D, ‖f z‖ ≤ c := by
  intro z hz
  have hD : IsOpen D := Metric.isOpen_ball
  have hdense : Dense Sd := (TopologicalSpace.exists_countable_dense ℂ).choose_spec.2
  have hcl : z ∈ closure (D ∩ Sd) := hdense.open_subset_closure_inter hD hz
  haveI := mem_closure_iff_nhdsWithin_neBot.1 hcl
  have ht : Tendsto f (𝓝[D ∩ Sd] z) (𝓝 (f z)) :=
    ((hf z hz).continuousAt (hD.mem_nhds hz)).tendsto.mono_left nhdsWithin_le_nhds
  exact le_of_tendsto ht.norm (eventually_nhdsWithin_of_forall fun y hy => h y ⟨hy.2, hy.1⟩)

theorem closure_dom_of_Cc {r : Radial} (hc : Continuous r.W) (h : r ∈ Cc) :
    ∃ t : ℕ, closure (r.dom t) ⊆ D := by
  obtain ⟨t, k, hk⟩ := h
  rw [N20_1T.toC_of_continuous hc] at hk
  simp only [ContinuousMap.coe_mk] at hk
  refine ⟨t, ?_⟩
  have hb := norm_le_of_dense ((radialInv_differentiableOn (RadSew.contW hc t)).continuousOn) hk
  have hsub : r.dom t ⊆ closedBall 0 (1 - 1 / ((k : ℝ) + 2)) := by
    show radialDomain r.W t ⊆ _
    rw [← (RadGen.bijOn_radialInv (RadSew.contW hc t)).image_eq]
    rintro _ ⟨z, hz, rfl⟩
    exact mem_closedBall_zero_iff.2 (hb z hz)
  refine (closure_minimal hsub isClosed_closedBall).trans fun z hz => ?_
  show z ∈ Metric.ball (0 : ℂ) 1
  rw [mem_closedBall_zero_iff] at hz
  rw [mem_ball_zero_iff]
  have : 0 < 1 / ((k : ℝ) + 2) := by positivity
  linarith

theorem Cc_of_closure {r : Radial} (hc : Continuous r.W) {T : ℕ} (h : closure (r.dom T) ⊆ D) :
    r ∈ Cc := by
  have hbij := RadGen.bijOn_radialInv (RadSew.contW hc T)
  have h0 : (0 : ℂ) ∈ D := Metric.mem_ball_self one_pos
  obtain ⟨y, hy, hmax⟩ := (N20_1.isCompact_closure_radialDomain (W := r.W) (T := T)).exists_isMaxOn
    ⟨_, subset_closure (hbij.mapsTo h0)⟩ continuous_norm.continuousOn
  have hy1 : ‖y‖ < 1 := mem_ball_zero_iff.1 (h hy)
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt (sub_pos.2 hy1)
  refine ⟨T, k, fun z hz => ?_⟩
  rw [N20_1T.toC_of_continuous hc]
  simp only [ContinuousMap.coe_mk]
  have hmem : radialInv r.W T z ∈ closure (radialDomain r.W T) := subset_closure (hbij.mapsTo hz.2)
  have h1 : ‖radialInv r.W T z‖ ≤ ‖y‖ := isMaxOn_iff.1 hmax _ hmem
  have h2 : 1 / ((k : ℝ) + 2) ≤ 1 / ((k : ℝ) + 1) :=
    one_div_le_one_div_of_le (by positivity) (by linarith)
  linarith

/-- The restart and 0-1 step for compact containment of a finite-time target closure. -/
theorem ae_compact (q ρ μ : ℝ)
    (hP : ∀ w x, x ∈ Icc (0 : ℝ) (2 * π) → IsProbabilityMeasure (OneRadial q ρ μ w x))
    (hMk : ∀ w x, x ∈ Icc (0 : ℝ) (2 * π) → RadialMarkov q μ (CircleWord.one w (w + x) ρ))
    (hgood : ∀ w x, x ∈ Icc (0 : ℝ) (2 * π) → ∀ᵐ r ∂OneRadial q ρ μ w x,
      r.life = ⊤ ∧ r.valid ∧ Continuous r.W ∧ ∀ t, r.oneGap t ∈ Icc (0 : ℝ) (2 * π))
    (hpos : ∃ p : ℝ≥0∞, 0 < p ∧ ∃ M : Set Radial, MeasurableSet M ∧
      (∀ x ∈ M, Continuous x.W → ∃ t : ℕ, closure (x.dom t) ⊆ D) ∧
      ∀ w x, x ∈ Icc (0 : ℝ) (2 * π) → p ≤ OneRadial q ρ μ w x M) :
    ∀ w x, x ∈ Icc (0 : ℝ) (2 * π) → ∀ᵐ r ∂OneRadial q ρ μ w x,
      ∃ t, IsCompact (closure (r.dom t)) ∧ closure (r.dom t) ⊆ D := by
  obtain ⟨p, hp, M, hM, hMs, hMp⟩ := hpos
  intro w x hx
  haveI := hP w x hx
  have hC : ∀ᵐ r ∂OneRadial q ρ μ w x, r ∈ Cc := by
    refine ae_mem_of_lower filt measurableSet_Cc hp (Eventually.of_forall fun n S hS => ?_)
    refine (lower_rest q ρ μ hMk hgood hM hMp hx n S hS).trans (measure_mono_ae ?_)
    filter_upwards [hgood w x hx] with r hr
    rintro ⟨hrS, hrM⟩
    refine ⟨hrS, ?_⟩
    obtain ⟨t, ht⟩ := hMs _ hrM (hr.2.2.1.comp (continuous_const.add continuous_id))
    have h2 := N20_1.closure_radialDomain_add_subset hr.2.2.1 (s := n) (u := t) ht
    exact Cc_of_closure hr.2.2.1 (T := n + t) (by push_cast; exact h2)
  filter_upwards [hC, hgood w x hx] with r hr hg
  obtain ⟨t, ht⟩ := closure_dom_of_Cc hg.2.2.1 hr
  exact ⟨t, N20_1.isCompact_closure_radialDomain, ht⟩

end Rad

end IGBlueprint.Lib.N20_1Z
