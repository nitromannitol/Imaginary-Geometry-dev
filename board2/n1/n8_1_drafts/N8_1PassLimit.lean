import IGBlueprint.Lib.N8_1PassKer

/-!
# Node 8.1, Module 2: Weak continuity of the exposed walk under moving walls (Clause 2 core)

Proves:
1. `weakFor_of_coupling_metric`: Polish/metric `WeakFor` criterion from couplings whose distance goes
   to `0` in probability.
2. `weakFor_map_of_continuous`: pushing `WeakFor` forward through a continuous measurable map.
3. `tendsto_integral_of_weakFor_ae_continuousWithinAt` & `weakFor_bind_of_ae_continuousWithin`:
   within-`D` Portmanteau and weakly continuous Markov-kernel composition via Lipschitz envelopes.
4. `stepKerPS_weak_continuous_within`, `passKerPS_weakFor`, `upArcLaw_weakFor`, and
   `downShieldKer_weak_continuous_within`.
5. `directWalkLaw_shield_weakFor`: exact weak convergence of `(directWalkLaw k s (v n)).map shield`
   to `(directWalkLaw k s u).map shield` under `WallMoving u v`!
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Complex
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N8_1PassLimit

open IGBlueprint InteractingSLE IGBlueprint.Lib
open IGBlueprint.Lib.N8_1StageAlign IGBlueprint.Lib.N8_1PassScale IGBlueprint.Lib.N8_1PassKer

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable PathMeasurable.sph_borel
local instance : CompactSpace N42_1ChartRead.K := isCompact_iff_compactSpace.1 isClosed_closure.isCompact
local instance : Nonempty N42_1ChartRead.K := ⟨⟨pole, N1_1.pole_mem_closure_half⟩⟩

/-! ### 1. General `WeakFor` criteria from couplings and continuous maps -/

/-- **Clean Polish/metric `WeakFor` criterion**: if `(X, d)` is a metric space with `BorelSpace` and
`PolishSpace` (such as `Curve` with `Curve.fd`!), and `J n` couples `μ n` and `ν` with
`J n {p | δ ≤ d p.2 p.1} → 0` for every `δ > 0`, then `WeakFor d atTop μ ν`! -/
theorem weakFor_of_coupling_metric {X : Type} [MetricSpace X] [PolishSpace X]
    [MeasurableSpace X] [BorelSpace X]
    {μ : ℕ → Measure X} {ν : Measure X}
    [IsProbabilityMeasure ν] [∀ n, IsProbabilityMeasure (μ n)]
    {J : ℕ → Measure (X × X)} (hJ : ∀ n, Coupling (J n) (μ n) ν)
    (hclose : ∀ δ : ℝ, 0 < δ → Tendsto (fun n => J n {p : X × X | δ ≤ dist p.2 p.1}) atTop (𝓝 0)) :
    WeakFor dist atTop μ ν := by
  intro f hf ⟨C, hC⟩
  have hf_cont : Continuous f := Metric.continuous_iff.2 fun x ε hε => by
    obtain ⟨δ, hδ, hδf⟩ := hf x ε hε
    exact ⟨δ, hδ, fun y hy => by rw [Real.dist_eq, abs_sub_comm]; exact hδf y (by rwa [dist_comm])⟩
  have hfm : Measurable f := hf_cont.measurable
  haveI : ∀ n, IsProbabilityMeasure (J n) := fun n => ⟨by
    have := congrArg (fun m : Measure X => m univ) (hJ n).2
    rwa [Measure.map_apply measurable_snd MeasurableSet.univ, preimage_univ, measure_univ] at this⟩
  have hC0 : 0 ≤ C := by
    by_cases hne : Nonempty X
    · exact le_trans (abs_nonneg (f hne.some)) (hC hne.some)
    · exfalso; have := measure_univ (μ := ν); rw [eq_empty_of_isEmpty (univ : Set X), measure_empty] at this; exact zero_ne_one this
  rw [Metric.tendsto_atTop]
  intro ε hε
  -- By tightness of probability measure `ν` on Polish space `X`, choose compact `K ⊆ X` with `ν Kᶜ < ε / (8 * (C + 1))`!
  have hη : (0 : ℝ≥0∞) < ENNReal.ofReal (ε / (8 * (C + 1))) :=
    ENNReal.ofReal_pos.2 (div_pos hε (by linarith))
  obtain ⟨K, -, hKcomp, hKlt⟩ := MeasurableSet.univ.exists_isCompact_lt_add (measure_ne_top ν univ) hη.ne'
  have hKc : ν Kᶜ < ENNReal.ofReal (ε / (8 * (C + 1))) := by
    rw [measure_compl hKcomp.isClosed.measurableSet (measure_ne_top ν K)]
    exact ENNReal.sub_lt_of_lt_add (measure_mono (subset_univ K)) (by rw [add_comm]; exact hKlt)
  -- On compact `K`, there exists `δ > 0` such that `∀ x ∈ K, ∀ y : X, dist x y < δ → |f x - f y| < ε / 4`!
  -- (Cover compact `K` by finite balls `B(x_i, δ_i / 2)` where `B(x_i, δ_i)` has oscillation `< ε / 8`!)
  have huc : ∃ δ > 0, ∀ x ∈ K, ∀ y : X, dist x y < δ → |f x - f y| < ε / 4 := by
    have hcov : ∀ x ∈ K, ∃ r > 0, ∀ y : X, dist x y < r → |f x - f y| < ε / 8 := fun x _ =>
      hf x (ε / 8) (by linarith)
    choose r hrpos hrball using hcov
    have hopen : K ⊆ ⋃ x ∈ K, Metric.ball x (r x (by assumption) / 2) := fun x hx =>
      mem_biUnion hx (Metric.mem_ball_self (half_pos (hrpos x hx)))
    obtain ⟨t, htK, htcov⟩ := hKcomp.elim_finite_subcover_image (fun x hx => Metric.isOpen_ball) hopen
    by_cases hte : t.Nonempty
    · let δ := t.inf' hte (fun x => if h : x ∈ K then r x h / 2 else 1)
      have hδpos : 0 < δ := (Finset.lt_inf'_iff hte).2 fun x hx => by
        have hxK := htK hx; simp only [hxK, ↓reduceDIte]; exact half_pos (hrpos x hxK)
      refine ⟨δ, hδpos, fun x hxK y hxy => ?_⟩
      obtain ⟨z, hzt, hxz⟩ := mem_iUnion₂.1 (htcov hxK)
      have hzK := htK hzt
      have hδle : δ ≤ r z hzK / 2 := by
        have := Finset.inf'_le (f := fun x => if h : x ∈ K then r x h / 2 else 1) hzt
        simpa only [hzK, ↓reduceDIte] using this
      have hxz' : dist z x < r z hzK := by
        rw [dist_comm]; exact (Metric.mem_ball.1 hxz).trans (half_lt_self (hrpos z hzK))
      have hzy' : dist z y < r z hzK :=
        (dist_triangle z x y).trans_lt (by linarith [Metric.mem_ball.1 hxz, hxy, hδle])
      calc |f x - f y| ≤ |f x - f z| + |f z - f y| := abs_sub_le _ _ _
        _ = |f z - f x| + |f z - f y| := by rw [abs_sub_comm (f x) (f z)]
        _ < ε / 8 + ε / 8 := add_lt_add (hrball z hzK x hxz') (hrball z hzK y hzy')
        _ = ε / 4 := by ring
    · rw [Finset.not_nonempty_iff_eq_empty] at hte
      refine ⟨1, one_pos, fun x hxK => ?_⟩
      have := htcov hxK; simp [hte] at this
  obtain ⟨δ, hδpos, hδf⟩ := huc
  -- Choose `N` so that for all `n ≥ N`, `J n {p | δ ≤ dist p.2 p.1} < ENNReal.ofReal (ε / (8 * (C + 1)))`!
  have hlim_n := ENNReal.tendsto_nhds_zero.1 (hclose δ hδpos) (ENNReal.ofReal (ε / (8 * (C + 1)))) hη
  rw [eventually_atTop] at hlim_n
  obtain ⟨N, hN⟩ := hlim_n
  refine ⟨N, fun n hn => ?_⟩
  have h1 : ∫ x, f x ∂μ n = ∫ p, f p.1 ∂J n := by
    rw [← (hJ n).1, integral_map measurable_fst.aemeasurable hfm.aestronglyMeasurable]
  have h2 : ∫ x, f x ∂ν = ∫ p, f p.2 ∂J n := by
    rw [← (hJ n).2, integral_map measurable_snd.aemeasurable hfm.aestronglyMeasurable]
  have hdiff : dist (∫ x, f x ∂μ n) (∫ x, f x ∂ν) ≤ ∫ p, |f p.1 - f p.2| ∂J n := by
    rw [Real.dist_eq, h1, h2, ← integral_sub
      (Integrable.of_bound (hfm.comp measurable_fst).aestronglyMeasurable C (Eventually.of_forall fun p => hC p.1))
      (Integrable.of_bound (hfm.comp measurable_snd).aestronglyMeasurable C (Eventually.of_forall fun p => hC p.2))]
    exact abs_integral_le_integral_abs
  -- Pointwise bound: `|f p.1 - f p.2| ≤ ε/4 + 2C * 1_{p.2 ∉ K} + 2C * 1_{δ ≤ dist p.2 p.1}`!
  set B₁ : Set (X × X) := {p | p.2 ∉ K}
  set B₂ : Set (X × X) := {p | δ ≤ dist p.2 p.1}
  have hB₁m : MeasurableSet B₁ := hKcomp.isClosed.measurableSet.compl.preimage measurable_snd
  have hB₂m : MeasurableSet B₂ :=
    measurableSet_le measurable_const (continuous_dist.measurable.comp (measurable_snd.prodMk measurable_fst))
  have hpt : ∀ p : X × X, |f p.1 - f p.2| ≤ ε / 4 +
      B₁.indicator (fun _ => 2 * C) p + B₂.indicator (fun _ => 2 * C) p := fun p => by
    have h2C : |f p.1 - f p.2| ≤ 2 * C := by
      calc |f p.1 - f p.2| ≤ |f p.1| + |f p.2| := abs_sub _ _
        _ ≤ C + C := add_le_add (hC p.1) (hC p.2)
        _ = 2 * C := by ring
    by_cases h1p : p ∈ B₁
    · rw [Set.indicator_of_mem h1p]
      have h2nn : 0 ≤ B₂.indicator (fun _ => 2 * C) p := Set.indicator_nonneg (fun _ _ => by linarith) p
      linarith
    · by_cases h2p : p ∈ B₂
      · rw [Set.indicator_of_notMem h1p, Set.indicator_of_mem h2p]; linarith
      · rw [Set.indicator_of_notMem h1p, Set.indicator_of_notMem h2p, add_zero, add_zero]
        have hxK : p.2 ∈ K := not_not.1 h1p
        have hlt : dist p.2 p.1 < δ := not_le.1 h2p
        rw [abs_sub_comm]; exact (hδf p.2 hxK p.1 hlt).le
  have hint_lhs : Integrable (fun p : X × X => |f p.1 - f p.2|) (J n) :=
    ((Integrable.of_bound (hfm.comp measurable_fst).aestronglyMeasurable C (Eventually.of_forall fun p => hC p.1)).sub
     (Integrable.of_bound (hfm.comp measurable_snd).aestronglyMeasurable C (Eventually.of_forall fun p => hC p.2))).abs
  have hint_B1 : Integrable (B₁.indicator (fun _ : X × X => 2 * C)) (J n) :=
    (integrable_const (2 * C)).indicator hB₁m
  have hint_B2 : Integrable (B₂.indicator (fun _ : X × X => 2 * C)) (J n) :=
    (integrable_const (2 * C)).indicator hB₂m
  have hle_int := integral_mono hint_lhs (((integrable_const (ε / 4)).add hint_B1).add hint_B2) hpt
  rw [integral_add ((integrable_const (ε / 4)).add hint_B1) hint_B2,
      integral_add (integrable_const (ε / 4)) hint_B1,
      integral_const, integral_indicator_const _ hB₁m, integral_indicator_const _ hB₂m] at hle_int
  simp only [measure_univ, ENNReal.toReal_one, smul_eq_mul, one_mul, Measure.real_def] at hle_int
  have hB1_eq : J n B₁ = ν Kᶜ := by
    rw [← (hJ n).2, Measure.map_apply measurable_snd hKcomp.isClosed.measurableSet.compl]; rfl
  have hB1_lt : (J n B₁).toReal < ε / (8 * (C + 1)) := by
    rw [hB1_eq]
    have hlt := ENNReal.toReal_strict_mono (ENNReal.ofReal_ne_top) hKc
    rwa [ENNReal.toReal_ofReal (div_nonneg hε.le (by linarith))] at hlt
  have hB2_le : (J n B₂).toReal ≤ ε / (8 * (C + 1)) := by
    have hle := ENNReal.toReal_mono (ENNReal.ofReal_ne_top) (hN n hn)
    rwa [ENNReal.toReal_ofReal (div_nonneg hε.le (by linarith))] at hle
  have hmul1 : (J n B₁).toReal * (2 * C) ≤ ε / 4 := by
    have h1' : (J n B₁).toReal * (2 * C) ≤ (ε / (8 * (C + 1))) * (2 * (C + 1)) :=
      mul_le_mul hB1_lt.le (by linarith) (by linarith) (div_nonneg hε.le (by linarith))
    have h2' : (ε / (8 * (C + 1))) * (2 * (C + 1)) = ε / 4 := by field_simp [show C + 1 ≠ 0 by linarith]; ring
    linarith
  have hmul2 : (J n B₂).toReal * (2 * C) ≤ ε / 4 := by
    have h1' : (J n B₂).toReal * (2 * C) ≤ (ε / (8 * (C + 1))) * (2 * (C + 1)) :=
      mul_le_mul hB2_le (by linarith) (by linarith) (div_nonneg hε.le (by linarith))
    have h2' : (ε / (8 * (C + 1))) * (2 * (C + 1)) = ε / 4 := by field_simp [show C + 1 ≠ 0 by linarith]; ring
    linarith
  linarith

/-- Pushforward of `WeakFor` along a continuous measurable map `T : X → Y`. -/
theorem weakFor_map_of_continuous {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
    {dX : X → X → ℝ} {dY : Y → Y → ℝ} {μ : ℕ → Measure X} {ν : Measure X}
    {T : X → Y} (hTm : Measurable T)
    (hTcont : ∀ x : X, ∀ ε > 0, ∃ δ > 0, ∀ x' : X, dX x x' < δ → dY (T x) (T x') < ε)
    (hw : WeakFor dX atTop μ ν)
    (hmap_int : ∀ (f : Y → ℝ),
      (∀ y, ∀ ε > 0, ∃ δ > 0, ∀ y', dY y y' < δ → |f y - f y'| < ε) →
      (∃ C, ∀ y, |f y| ≤ C) →
      (∀ n, ∫ y, f y ∂(μ n).map T = ∫ x, f (T x) ∂μ n) ∧
      ∫ y, f y ∂ν.map T = ∫ x, f (T x) ∂ν) :
    WeakFor dY atTop (fun n => (μ n).map T) (ν.map T) := by
  intro f hf hfb
  obtain ⟨hmn, hν⟩ := hmap_int f hf hfb
  have hcomp_cont : ∀ x : X, ∀ ε > 0, ∃ δ > 0, ∀ x' : X, dX x x' < δ → |f (T x) - f (T x')| < ε := by
    intro x ε hε
    obtain ⟨δ₁, hδ₁, hf₁⟩ := hf (T x) ε hε
    obtain ⟨δ₂, hδ₂, hT₂⟩ := hTcont x δ₁ hδ₁
    exact ⟨δ₂, hδ₂, fun x' hx' => hf₁ (T x') (hT₂ x' hx')⟩
  have hcomp_bdd : ∃ C, ∀ x, |f (T x)| ≤ C := let ⟨C, hC⟩ := hfb; ⟨C, fun x => hC (T x)⟩
  simpa only [hmn, hν] using hw (f ∘ T) hcomp_cont hcomp_bdd

/-- **Within-`D` Portmanteau theorem via Lipschitz envelopes**:
If `WeakFor dist atTop μ ν` holds on a metric space `X`, `D ⊆ X` has full measure under `ν` and
every `μ n`, and `g : X → ℝ` is bounded on `D`, `AEMeasurable`, and continuous *within `D`* at
`ν`-a.e. point, then `∫ g dμ n → ∫ g dν`! -/
theorem tendsto_integral_of_weakFor_ae_continuousWithinAt {X : Type} [MetricSpace X]
    [MeasurableSpace X] [BorelSpace X]
    {μ : ℕ → Measure X} {ν : Measure X}
    [IsProbabilityMeasure ν] [∀ n, IsProbabilityMeasure (μ n)]
    (hw : WeakFor dist atTop μ ν)
    {D : Set X} (hDν : ∀ᵐ x ∂ν, x ∈ D) (hDμ : ∀ n, ∀ᵐ x ∂μ n, x ∈ D)
    {g : X → ℝ} {C : ℝ} (hC : ∀ x ∈ D, |g x| ≤ C)
    (hgm_ν : AEMeasurable g ν) (hgm_μ : ∀ n, AEMeasurable g (μ n))
    (hcont_ae : ∀ᵐ x ∂ν, ContinuousWithinAt g D x) :
    Tendsto (fun n => ∫ x, g x ∂μ n) atTop (𝓝 (∫ x, g x ∂ν)) := by
  have hDne : D.Nonempty := by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty] at h
    have h0 := measure_univ (μ := ν)
    have h1 : ∀ᵐ _ : X ∂ν, False := hDν.mono fun x hx => by rw [h] at hx; exact hx
    rw [ae_iff] at h1; simp at h1; exact zero_ne_one (h1.symm.trans h0)
  haveI : Nonempty D := ⟨⟨hDne.some, hDne.some_mem⟩⟩
  have hC0 : 0 ≤ C := le_trans (abs_nonneg (g hDne.some)) (hC hDne.some hDne.some_mem)
  -- Lower and upper `k`-Lipschitz envelopes taken OVER `y : D`!
  let gLo : ℕ → X → ℝ := fun k x => ⨅ y : D, (g y.1 + (k : ℝ) * dist x y.1)
  let gHi : ℕ → X → ℝ := fun k x => ⨆ y : D, (g y.1 - (k : ℝ) * dist x y.1)
  have hbLo : ∀ k x, BddBelow (range fun y : D => g y.1 + (k : ℝ) * dist x y.1) := fun k x =>
    ⟨-C, by rintro _ ⟨y, rfl⟩; linarith [(abs_le.1 (hC y.1 y.2)).1, mul_nonneg (Nat.cast_nonneg k) dist_nonneg]⟩
  have hbHi : ∀ k x, BddAbove (range fun y : D => g y.1 - (k : ℝ) * dist x y.1) := fun k x =>
    ⟨C, by rintro _ ⟨y, rfl⟩; linarith [(abs_le.1 (hC y.1 y.2)).2, mul_nonneg (Nat.cast_nonneg k) dist_nonneg]⟩
  have hLo_le : ∀ k, ∀ x ∈ D, gLo k x ≤ g x := fun k x hx => by
    have := ciInf_le (hbLo k x) ⟨x, hx⟩; simpa using this
  have hHi_ge : ∀ k, ∀ x ∈ D, g x ≤ gHi k x := fun k x hx => by
    have := le_ciSup (hbHi k x) ⟨x, hx⟩; simpa using this
  -- Use clamped envelopes `fLo k x = min C (gLo k x)` and `fHi k x = max (-C) (gHi k x)` so `|fLo|, |fHi| ≤ C` EVERYWHERE!
  let fLo : ℕ → X → ℝ := fun k x => min C (gLo k x)
  let fHi : ℕ → X → ℝ := fun k x => max (-C) (gHi k x)
  have hfLo_le : ∀ k, ∀ x ∈ D, fLo k x ≤ g x := fun k x hx => (min_le_right _ _).trans (hLo_le k x hx)
  have hfHi_ge : ∀ k, ∀ x ∈ D, g x ≤ fHi k x := fun k x hx => (hHi_ge k x hx).trans (le_max_right _ _)
  have hfLo_bdd : ∀ k x, |fLo k x| ≤ C := fun k x => abs_le.2
    ⟨le_min (by linarith) (le_ciInf fun y => by linarith [(abs_le.1 (hC y.1 y.2)).1, mul_nonneg (Nat.cast_nonneg k) dist_nonneg]),
     min_le_left _ _⟩
  have hfHi_bdd : ∀ k x, |fHi k x| ≤ C := fun k x => abs_le.2
    ⟨le_max_left _ _,
     max_le (by linarith) (ciSup_le fun y => by linarith [(abs_le.1 (hC y.1 y.2)).2, mul_nonneg (Nat.cast_nonneg k) dist_nonneg])⟩
  have hLo_lip : ∀ k x₁ x₂, |gLo k x₁ - gLo k x₂| ≤ (k : ℝ) * dist x₁ x₂ := fun k x₁ x₂ => by
    have hstep : ∀ a b : X, gLo k a ≤ gLo k b + (k : ℝ) * dist a b := fun a b => by
      have h1 : ∀ y : D, gLo k a - (k : ℝ) * dist a b ≤ g y.1 + (k : ℝ) * dist b y.1 := fun y => by
        have := ciInf_le (hbLo k a) y
        have htri : dist a y.1 ≤ dist a b + dist b y.1 := dist_triangle a b y.1
        nlinarith [Nat.cast_nonneg (α := ℝ) k]
      linarith [le_ciInf h1]
    exact abs_le.2 ⟨by linarith [hstep x₂ x₁, dist_comm x₁ x₂], by linarith [hstep x₁ x₂]⟩
  have hHi_lip : ∀ k x₁ x₂, |gHi k x₁ - gHi k x₂| ≤ (k : ℝ) * dist x₁ x₂ := fun k x₁ x₂ => by
    have hstep : ∀ a b : X, gHi k a ≤ gHi k b + (k : ℝ) * dist a b := fun a b => by
      have h1 : ∀ y : D, g y.1 - (k : ℝ) * dist a y.1 ≤ gHi k b + (k : ℝ) * dist a b := fun y => by
        have := le_ciSup (hbHi k b) y
        have htri : dist b y.1 ≤ dist a b + dist a y.1 := by rw [dist_comm a b]; exact dist_triangle b a y.1
        nlinarith [Nat.cast_nonneg (α := ℝ) k]
      exact ciSup_le h1
    exact abs_le.2 ⟨by linarith [hstep x₂ x₁, dist_comm x₁ x₂], by linarith [hstep x₁ x₂]⟩
  have hfLo_cont : ∀ k, Continuous (fLo k) := fun k =>
    continuous_const.min (Metric.continuous_iff.2 fun x ε hε =>
      ⟨ε / ((k : ℝ) + 1), by positivity, fun y hy => by
        rw [Real.dist_eq, abs_sub_comm]
        calc |gLo k x - gLo k y| ≤ (k : ℝ) * dist x y := hLo_lip k x y
          _ ≤ ((k : ℝ) + 1) * dist x y := by nlinarith [dist_nonneg (x := x) (y := y)]
          _ < ((k : ℝ) + 1) * (ε / ((k : ℝ) + 1)) := mul_lt_mul_of_pos_left (by rwa [dist_comm]) (by positivity)
          _ = ε := mul_div_cancel₀ _ (by positivity)⟩)
  have hfHi_cont : ∀ k, Continuous (fHi k) := fun k =>
    continuous_const.max (Metric.continuous_iff.2 fun x ε hε =>
      ⟨ε / ((k : ℝ) + 1), by positivity, fun y hy => by
        rw [Real.dist_eq, abs_sub_comm]
        calc |gHi k x - gHi k y| ≤ (k : ℝ) * dist x y := hHi_lip k x y
          _ ≤ ((k : ℝ) + 1) * dist x y := by nlinarith [dist_nonneg (x := x) (y := y)]
          _ < ((k : ℝ) + 1) * (ε / ((k : ℝ) + 1)) := mul_lt_mul_of_pos_left (by rwa [dist_comm]) (by positivity)
          _ = ε := mul_div_cancel₀ _ (by positivity)⟩)
  have hfLo_tend : ∀ x ∈ D, ContinuousWithinAt g D x → Tendsto (fun k => fLo k x) atTop (𝓝 (g x)) := fun x hx hcx => by
    rw [Metric.tendsto_atTop]; intro ε hε
    obtain ⟨δ, hδ, hball⟩ := Metric.continuousWithinAt_iff.1 hcx (ε / 2) (half_pos hε)
    obtain ⟨K₀, hK₀⟩ := exists_nat_gt (2 * C / δ)
    refine ⟨K₀, fun k hk => ?_⟩
    have hk_gt : 2 * C / δ < (k : ℝ) := hK₀.trans_le (Nat.cast_le.2 hk)
    have hge : g x - ε / 2 ≤ gLo k x := le_ciInf fun y => by
      by_cases hy : dist y.1 x < δ
      · have := hball y.2 hy; rw [Real.dist_eq] at this
        linarith [(abs_lt.1 this).1, mul_nonneg (Nat.cast_nonneg k) (dist_nonneg (x := x) (y := y.1))]
      · push_neg at hy
        have h1 : 2 * C < (k : ℝ) * δ := by rwa [div_lt_iff₀ hδ] at hk_gt
        have h2 : 2 * C ≤ (k : ℝ) * dist x y.1 := by
          rw [dist_comm]; exact h1.le.trans (mul_le_mul_of_nonneg_left hy (Nat.cast_nonneg k))
        linarith [(abs_le.1 (hC y.1 y.2)).1, (abs_le.1 (hC x hx)).2]
    have hf_eq : fLo k x = gLo k x := min_eq_right ((hLo_le k x hx).trans (abs_le.1 (hC x hx)).2)
    rw [hf_eq, Real.dist_eq, abs_lt]; constructor <;> linarith [hLo_le k x hx]
  have hfHi_tend : ∀ x ∈ D, ContinuousWithinAt g D x → Tendsto (fun k => fHi k x) atTop (𝓝 (g x)) := fun x hx hcx => by
    rw [Metric.tendsto_atTop]; intro ε hε
    obtain ⟨δ, hδ, hball⟩ := Metric.continuousWithinAt_iff.1 hcx (ε / 2) (half_pos hε)
    obtain ⟨K₀, hK₀⟩ := exists_nat_gt (2 * C / δ)
    refine ⟨K₀, fun k hk => ?_⟩
    have hk_gt : 2 * C / δ < (k : ℝ) := hK₀.trans_le (Nat.cast_le.2 hk)
    have hle : gHi k x ≤ g x + ε / 2 := ciSup_le fun y => by
      by_cases hy : dist y.1 x < δ
      · have := hball y.2 hy; rw [Real.dist_eq] at this
        linarith [(abs_lt.1 this).2, mul_nonneg (Nat.cast_nonneg k) (dist_nonneg (x := x) (y := y.1))]
      · push_neg at hy
        have h1 : 2 * C < (k : ℝ) * δ := by rwa [div_lt_iff₀ hδ] at hk_gt
        have h2 : 2 * C ≤ (k : ℝ) * dist x y.1 := by
          rw [dist_comm]; exact h1.le.trans (mul_le_mul_of_nonneg_left hy (Nat.cast_nonneg k))
        linarith [(abs_le.1 (hC y.1 y.2)).2, (abs_le.1 (hC x hx)).1]
    have hf_eq : fHi k x = gHi k x := max_eq_right ((abs_le.1 (hC x hx)).1.trans (hHi_ge k x hx))
    rw [hf_eq, Real.dist_eq, abs_lt]; constructor <;> linarith [hHi_ge k x hx]
  have hint_Lo_tend : Tendsto (fun k => ∫ x, fLo k x ∂ν) atTop (𝓝 (∫ x, g x ∂ν)) :=
    tendsto_integral_of_dominated_convergence (fun _ => C)
      (fun k => (hfLo_cont k).measurable.aestronglyMeasurable) (integrable_const C)
      (fun k => Eventually.of_forall fun x => by rw [Real.norm_eq_abs]; exact hfLo_bdd k x)
      ((hDν.and hcont_ae).mono fun x ⟨hxD, hcx⟩ => hfLo_tend x hxD hcx)
  have hint_Hi_tend : Tendsto (fun k => ∫ x, fHi k x ∂ν) atTop (𝓝 (∫ x, g x ∂ν)) :=
    tendsto_integral_of_dominated_convergence (fun _ => C)
      (fun k => (hfHi_cont k).measurable.aestronglyMeasurable) (integrable_const C)
      (fun k => Eventually.of_forall fun x => by rw [Real.norm_eq_abs]; exact hfHi_bdd k x)
      ((hDν.and hcont_ae).mono fun x ⟨hxD, hcx⟩ => hfHi_tend x hxD hcx)
  rw [Metric.tendsto_atTop]; intro ε hε
  obtain ⟨k₁, hk₁⟩ := Metric.tendsto_atTop.1 hint_Lo_tend (ε / 2) (half_pos hε)
  obtain ⟨k₂, hk₂⟩ := Metric.tendsto_atTop.1 hint_Hi_tend (ε / 2) (half_pos hε)
  let k := max k₁ k₂
  have hLo_ν : |∫ x, fLo k x ∂ν - ∫ x, g x ∂ν| < ε / 2 := by
    simpa [Real.dist_eq] using hk₁ k (le_max_left k₁ k₂)
  have hHi_ν : |∫ x, fHi k x ∂ν - ∫ x, g x ∂ν| < ε / 2 := by
    simpa [Real.dist_eq] using hk₂ k (le_max_right k₁ k₂)
  have hwLo := hw (fLo k) (fun x ε' hε' => by
    obtain ⟨δ, hδ, hball⟩ := Metric.continuous_iff.1 (hfLo_cont k) x ε' hε'
    exact ⟨δ, hδ, fun y hy => by rw [abs_sub_comm]; exact hball y (by rwa [dist_comm])⟩) ⟨C, hfLo_bdd k⟩
  have hwHi := hw (fHi k) (fun x ε' hε' => by
    obtain ⟨δ, hδ, hball⟩ := Metric.continuous_iff.1 (hfHi_cont k) x ε' hε'
    exact ⟨δ, hδ, fun y hy => by rw [abs_sub_comm]; exact hball y (by rwa [dist_comm])⟩) ⟨C, hfHi_bdd k⟩
  obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.1 hwLo (ε / 2) (half_pos hε)
  obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.1 hwHi (ε / 2) (half_pos hε)
  refine ⟨max N₁ N₂, fun n hn => ?_⟩
  have hLo_n : |∫ x, fLo k x ∂μ n - ∫ x, fLo k x ∂ν| < ε / 2 := by
    simpa [Real.dist_eq] using hN₁ n ((le_max_left N₁ N₂).trans hn)
  have hHi_n : |∫ x, fHi k x ∂μ n - ∫ x, fHi k x ∂ν| < ε / 2 := by
    simpa [Real.dist_eq] using hN₂ n ((le_max_right N₁ N₂).trans hn)
  have hint_g : Integrable g (μ n) := Integrable.of_bound (hgm_μ n).aestronglyMeasurable C
    ((hDμ n).mono fun x hx => by rw [Real.norm_eq_abs]; exact hC x hx)
  have hint_Lo : Integrable (fLo k) (μ n) := Integrable.of_bound (hfLo_cont k).measurable.aestronglyMeasurable C
    (Eventually.of_forall fun x => by rw [Real.norm_eq_abs]; exact hfLo_bdd k x)
  have hint_Hi : Integrable (fHi k) (μ n) := Integrable.of_bound (hfHi_cont k).measurable.aestronglyMeasurable C
    (Eventually.of_forall fun x => by rw [Real.norm_eq_abs]; exact hfHi_bdd k x)
  have hle1 : ∫ x, fLo k x ∂μ n ≤ ∫ x, g x ∂μ n :=
    integral_mono_ae hint_Lo hint_g ((hDμ n).mono fun x hx => hfLo_le k x hx)
  have hle2 : ∫ x, g x ∂μ n ≤ ∫ x, fHi k x ∂μ n :=
    integral_mono_ae hint_g hint_Hi ((hDμ n).mono fun x hx => hfHi_ge k x hx)
  rw [Real.dist_eq, abs_lt]
  constructor
  · linarith [(abs_lt.1 hLo_ν).1, (abs_lt.1 hLo_n).1]
  · linarith [(abs_lt.1 hHi_ν).2, (abs_lt.1 hHi_n).2]

/-- **Within-`D` weakly continuous Markov-kernel composition**:
If `WeakFor dist atTop μ ν` on metric space `X`, `D ⊆ X` has full measure under `ν` and every `μ n`,
and `K : X → Measure Y` is sequentially weakly continuous along `D` at `ν`-a.e. `x ∈ D`, then
`WeakFor dY atTop (fun n => (μ n).bind K) (ν.bind K)`! -/
theorem weakFor_bind_of_ae_continuousWithin {X Y : Type} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    [MeasurableSpace Y] {dY : Y → Y → ℝ}
    {μ : ℕ → Measure X} {ν : Measure X}
    [IsProbabilityMeasure ν] [∀ n, IsProbabilityMeasure (μ n)]
    (hw : WeakFor dist atTop μ ν)
    {D : Set X} (hDν : ∀ᵐ x ∂ν, x ∈ D) (hDμ : ∀ n, ∀ᵐ x ∂μ n, x ∈ D)
    {K : X → Measure Y} (hKprob : ∀ x ∈ D, IsProbabilityMeasure (K x))
    (hKseq : ∀ᵐ x ∂ν, x ∈ D → ∀ u : ℕ → X, (∀ n, u n ∈ D) → Tendsto u atTop (𝓝 x) →
      WeakFor dY atTop (fun n => K (u n)) (K x))
    (hbind_int : ∀ (f : Y → ℝ),
      (∀ y, ∀ ε > 0, ∃ δ > 0, ∀ y', dY y y' < δ → |f y - f y'| < ε) →
      (∃ C, ∀ y, |f y| ≤ C) →
      AEMeasurable (fun x => ∫ y, f y ∂K x) ν ∧
      (∀ n, AEMeasurable (fun x => ∫ y, f y ∂K x) (μ n)) ∧
      (∀ n, ∫ y, f y ∂(μ n).bind K = ∫ x, (∫ y, f y ∂K x) ∂μ n) ∧
      ∫ y, f y ∂ν.bind K = ∫ x, (∫ y, f y ∂K x) ∂ν) :
    WeakFor dY atTop (fun n => (μ n).bind K) (ν.bind K) := by
  intro f hf ⟨C, hC⟩
  obtain ⟨hmν, hmμ, hbn, hbν⟩ := hbind_int f hf ⟨C, hC⟩
  have hgbdd : ∀ x ∈ D, |∫ y, f y ∂K x| ≤ C := fun x hx => by
    haveI := hKprob x hx
    calc |∫ y, f y ∂K x| ≤ ∫ y, |f y| ∂K x := abs_integral_le_integral_abs
      _ ≤ ∫ _ : Y, C ∂K x := integral_mono_of_nonneg (Eventually.of_forall fun _ => abs_nonneg _)
            (integrable_const C) (Eventually.of_forall hC)
      _ = C := by simp
  have hgcont : ∀ᵐ x ∂ν, ContinuousWithinAt (fun x => ∫ y, f y ∂K x) D x := by
    filter_upwards [hDν, hKseq] with x hxD hseq
    rw [continuousWithinAt_iff_continuousAt_restrict _ hxD,
        (TopologicalSpace.FirstCountableTopology.isSeqContinuous_iff_continuousAt _).symm]
    intro u hu
    have hD_u : ∀ n, (u n : X) ∈ D := fun n => (u n).2
    have ht_u : Tendsto (fun n => (u n : X)) atTop (𝓝 x) :=
      (continuous_subtype_val.tendsto ⟨x, hxD⟩).comp hu
    exact hseq hxD (fun n => (u n : X)) hD_u ht_u f hf ⟨C, hC⟩
  simpa only [hbn, hbν] using
    tendsto_integral_of_weakFor_ae_continuousWithinAt hw hDν hDμ hgbdd hmν hmμ hgcont

/-! ### 2. One-step sequential weak continuity of `stepKerPS` within `GoodState` -/

/-- **One-step sequential weak continuity of `stepKerPS` within `GoodState`**!
For any `x ∈ GoodState` and any sequence `u_n ∈ GoodState` converging to `x` in `PS_u k u`,
`WeakFor dist atTop (fun n => stepKerPS k s u (u_n)) (stepKerPS k s u x)`! -/
theorem stepKerPS_weak_continuous_within {k : ℝ} (hk : ordinary k) (s : Side) (u : Wall)
    {x : PS_u k u} (hx : GoodState k s u x)
    {un : ℕ → PS_u k u} (hun : ∀ n, GoodState k s u (un n))
    (htend : Tendsto un atTop (𝓝 x)) :
    WeakFor dist atTop (fun n => stepKerPS k s u (un n)) (stepKerPS k s u x) := by
  obtain ⟨hev_idx, hdist_fib⟩ := SigmaState.tendsto_iff.1 htend
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 hev_idx
  have htail : ∀ (μ : ℕ → Measure (PS_u k u)) (ν : Measure (PS_u k u)),
      WeakFor dist atTop (fun n => μ (n + N₀)) ν → WeakFor dist atTop μ ν := fun μ ν hw f hf hb => by
    have h := hw f hf hb
    rw [Metric.tendsto_atTop] at h ⊢; intro ε hε
    obtain ⟨N, hN⟩ := h ε hε
    exact ⟨N + N₀, fun n hn => by have := hN (n - N₀) (by omega); rwa [Nat.sub_add_cancel (by omega)] at this⟩
  apply htail
  set vn : ℕ → PS_u k u := fun n => un (n + N₀)
  have hvn_good : ∀ n, GoodState k s u (vn n) := fun n => hun (n + N₀)
  have hvn_idx : ∀ n, (vn n).idx = x.idx := fun n => hN₀ (n + N₀) (Nat.le_add_left N₀ n)
  have hvn_tend : Tendsto vn atTop (𝓝 x) := htend.comp (tendsto_add_atTop_nat N₀)
  set cs₀ := decodePS x
  let csn : ℕ → CodedPassState := fun n => decodePS (vn n)
  have hdone_eq : ∀ n, (csn n).2.2.1 = cs₀.2.2.1 := fun n => by simp only [csn, cs₀, decodePS, hvn_idx n]
  have hbot_eq : ∀ n, (csn n).2.2.2.2.2.1.bottom = cs₀.2.2.2.2.2.1.bottom := fun n => by
    simp only [csn, cs₀, decodePS, hvn_idx n]
  have hwst_eq : ∀ n, (csn n).2.2.2.2.2.1.steps.map Prod.snd = cs₀.2.2.2.2.2.1.steps.map Prod.snd := fun n => by
    simp only [csn, cs₀, decodePS, List.map_ofFn, Function.comp_def, hvn_idx n]
  have hzY_eq : ∀ n, decide ((csn n).2.2.2.2.2.2 = 0) = decide (cs₀.2.2.2.2.2.2 = 0) := fun n => by
    have h1 : (vn n).idx.2.2.2.2.2.2.2.1 = decide ((csn n).2.2.2.2.2.2 = 0) := by
      conv_lhs => rw [(hvn_good n).2.1]
      simp [encodePS, (hvn_good n).1]
    have h2 : x.idx.2.2.2.2.2.2.2.1 = decide (cs₀.2.2.2.2.2.2 = 0) := by
      conv_lhs => rw [hx.2.1]
      simp [encodePS, hx.1]
    rw [← h1, ← h2, hvn_idx n]
  have heqYL_eq : ∀ n, (csn n).2.1.left.map (fun m => decide (m.1 = (csn n).2.2.2.2.2.2)) =
      cs₀.2.1.left.map (fun m => decide (m.1 = cs₀.2.2.2.2.2.2)) := fun n => by
    have h1 : (vn n).idx.2.2.2.2.2.2.2.2.1 = (csn n).2.1.left.map (fun m => decide (m.1 = (csn n).2.2.2.2.2.2)) := by
      conv_lhs => rw [(hvn_good n).2.1]
      simp [encodePS, (hvn_good n).1]
    have h2 : x.idx.2.2.2.2.2.2.2.2.1 = cs₀.2.1.left.map (fun m => decide (m.1 = cs₀.2.2.2.2.2.2)) := by
      conv_lhs => rw [hx.2.1]
      simp [encodePS, hx.1]
    rw [← h1, ← h2, hvn_idx n]
  have heqYR_eq : ∀ n, (csn n).2.1.right.map (fun m => decide (m.1 = (csn n).2.2.2.2.2.2)) =
      cs₀.2.1.right.map (fun m => decide (m.1 = cs₀.2.2.2.2.2.2)) := fun n => by
    have h1 : (vn n).idx.2.2.2.2.2.2.2.2.2 = (csn n).2.1.right.map (fun m => decide (m.1 = (csn n).2.2.2.2.2.2)) := by
      conv_lhs => rw [(hvn_good n).2.1]
      simp [encodePS, (hvn_good n).1]
    have h2 : x.idx.2.2.2.2.2.2.2.2.2 = cs₀.2.1.right.map (fun m => decide (m.1 = cs₀.2.2.2.2.2.2)) := by
      conv_lhs => rw [hx.2.1]
      simp [encodePS, hx.1]
    rw [← h1, ← h2, hvn_idx n]
  have hpat_eq : ∀ n, wordPat (csn n).2.1 = wordPat cs₀.2.1 := fun n => by
    have hi := hvn_idx n
    have hL : (csn n).2.1.left.map Prod.snd = cs₀.2.1.left.map Prod.snd := by
      simp only [csn, cs₀, decodePS, List.map_ofFn, Function.comp_def]
      refine List.ext_getElem (by simp [hi]) fun i hi1 hi2 => by simp [hi]
    have hR : (csn n).2.1.right.map Prod.snd = cs₀.2.1.right.map Prod.snd := by
      simp only [csn, cs₀, decodePS, List.map_ofFn, Function.comp_def]
      refine List.ext_getElem (by simp [hi]) fun i hi1 hi2 => by simp [hi]
    have hzL : (csn n).2.1.left.map (fun m => decide (m.1 = 0)) = cs₀.2.1.left.map (fun m => decide (m.1 = 0)) := by
      have h1 : (vn n).idx.2.2.1 = (csn n).2.1.left.map (fun m => decide (m.1 = 0)) := by
        conv_lhs => rw [(hvn_good n).2.1]
        simp [encodePS, (hvn_good n).1]
      have h2 : x.idx.2.2.1 = cs₀.2.1.left.map (fun m => decide (m.1 = 0)) := by
        conv_lhs => rw [hx.2.1]
        simp [encodePS, hx.1]
      rw [← h1, ← h2, hi]
    have hzR : (csn n).2.1.right.map (fun m => decide (m.1 = 0)) = cs₀.2.1.right.map (fun m => decide (m.1 = 0)) := by
      have h1 : (vn n).idx.2.2.2.1 = (csn n).2.1.right.map (fun m => decide (m.1 = 0)) := by
        conv_lhs => rw [(hvn_good n).2.1]
        simp [encodePS, (hvn_good n).1]
      have h2 : x.idx.2.2.2.1 = cs₀.2.1.right.map (fun m => decide (m.1 = 0)) := by
        conv_lhs => rw [hx.2.1]
        simp [encodePS, hx.1]
      rw [← h1, ← h2, hi]
    exact Prod.ext hL (Prod.ext hR (Prod.ext hzL hzR))
  have hfib_tend : Tendsto (fun n => (hvn_idx n) ▸ (vn n).val) atTop (𝓝 x.val) := by
    rw [Metric.tendsto_atTop]; intro ε hε
    obtain ⟨N, hN⟩ := eventually_atTop.1 (hdist_fib ε hε)
    refine ⟨N, fun n hn => (hN (n + N₀) (hn.trans (Nat.le_add_right n N₀))).2⟩
  have hF_tend : Tendsto (fun n => (csn n).1) atTop (𝓝 cs₀.1) :=
    ((continuous_fst.tendsto x.val).comp hfib_tend).congr fun n => by
      change ((hvn_idx n ▸ (vn n).val).1) = (vn n).val.1; cases hvn_idx n; rfl
  have hpast_tend : Tendsto (fun n => (csn n).2.2.2.1) atTop (𝓝 cs₀.2.2.2.1) :=
    (((continuous_fst.comp (continuous_snd.comp (continuous_snd.comp continuous_snd))).tendsto x.val).comp hfib_tend).congr fun n => by
      change ((hvn_idx n ▸ (vn n).val).2.2.2.1) = (vn n).val.2.2.2.1; cases hvn_idx n; rfl
  have hfret_tend : Tendsto (fun n => (csn n).2.2.2.2.1) atTop (𝓝 cs₀.2.2.2.2.1) :=
    (((continuous_fst.comp (continuous_snd.comp (continuous_snd.comp (continuous_snd.comp continuous_snd)))).tendsto x.val).comp hfib_tend).congr fun n => by
      change ((hvn_idx n ▸ (vn n).val).2.2.2.2.1) = (vn n).val.2.2.2.2.1; cases hvn_idx n; rfl
  have hWpos_tend : ∀ j, Tendsto (fun n => ((csn n).2.2.2.2.2.1.steps.getD j (0, 0)).1) atTop
      (𝓝 ((cs₀.2.2.2.2.2.1.steps.getD j (0, 0)).1)) := fun j => by
    by_cases hj : j < x.idx.2.2.2.2.2.2.1.length
    · have h1 := (((continuous_apply ⟨j, hj⟩).comp (continuous_fst.comp (continuous_snd.comp (continuous_snd.comp (continuous_snd.comp (continuous_snd.comp continuous_snd)))))).tendsto x.val).comp hfib_tend
      have heq0 : (cs₀.2.2.2.2.2.1.steps.getD j (0, 0)).1 = x.val.2.2.2.2.2.1 ⟨j, hj⟩ := by
        simp [cs₀, decodePS, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simpa using hj)]
      rw [heq0]; refine h1.congr fun n => ?_
      have heqn : ((csn n).2.2.2.2.2.1.steps.getD j (0, 0)).1 = (hvn_idx n ▸ (vn n).val).2.2.2.2.2.1 ⟨j, hj⟩ := by
        simp only [csn, decodePS, List.getD_eq_getElem?_getD,
          List.getElem?_eq_getElem (by simpa [hvn_idx n] using hj), Option.getD_some, List.getElem_ofFn]
        cases hvn_idx n; rfl
      exact heqn.symm
    · have heq0 : (cs₀.2.2.2.2.2.1.steps.getD j (0, 0)).1 = 0 := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none]; simpa [cs₀, decodePS] using not_lt.1 hj
      have heqn : ∀ n, ((csn n).2.2.2.2.2.1.steps.getD j (0, 0)).1 = 0 := fun n => by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none]; simpa [csn, decodePS, hvn_idx n] using not_lt.1 hj
      simp only [heq0, heqn]; exact tendsto_const_nhds
  have hyF_tend : Tendsto (fun n => (csn n).2.2.2.2.2.2) atTop (𝓝 cs₀.2.2.2.2.2.2) :=
    (((continuous_snd.comp (continuous_snd.comp (continuous_snd.comp (continuous_snd.comp (continuous_snd.comp continuous_snd))))).tendsto x.val).comp hfib_tend).congr fun n => by
      change ((hvn_idx n ▸ (vn n).val).2.2.2.2.2.2) = (vn n).val.2.2.2.2.2.2; cases hvn_idx n; rfl
  have hpos_tend : ∀ s' i, Tendsto (fun n => position (csn n).2.1 s' i) atTop (𝓝 (position cs₀.2.1 s' i)) := by
    intro s' i
    cases s' with
    | left =>
      by_cases hi : i < x.idx.1.length
      · have h1 := (((continuous_apply ⟨i, hi⟩).comp (continuous_fst.comp continuous_snd)).tendsto x.val).comp hfib_tend
        have heq0 : position cs₀.2.1 .left i = x.val.2.1 ⟨i, hi⟩ := by
          simp [cs₀, position, decodePS, Word.atSide, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simpa using hi)]
        rw [heq0]; refine h1.congr fun n => ?_
        have heq : position (csn n).2.1 .left i = (hvn_idx n ▸ (vn n).val).2.1 ⟨i, hi⟩ := by
          simp only [csn, position, decodePS, Word.atSide, Side.select, List.getD_eq_getElem?_getD,
            List.getElem?_eq_getElem (by simpa [hvn_idx n] using hi), Option.getD_some, List.getElem_ofFn]
          cases hvn_idx n; rfl
        exact heq.symm
      · have heq0 : position cs₀.2.1 .left i = 0 := by
          unfold position; rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none]; simpa [cs₀, decodePS, Word.atSide] using not_lt.1 hi
        have heqn : ∀ n, position (csn n).2.1 .left i = 0 := fun n => by
          unfold position; rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none]; simpa [csn, decodePS, Word.atSide, hvn_idx n] using not_lt.1 hi
        simp only [heq0, heqn]; exact tendsto_const_nhds
    | right =>
      by_cases hi : i < x.idx.2.1.length
      · have h1 := (((continuous_apply ⟨i, hi⟩).comp (continuous_fst.comp (continuous_snd.comp continuous_snd))).tendsto x.val).comp hfib_tend
        have heq0 : position cs₀.2.1 .right i = x.val.2.2.1 ⟨i, hi⟩ := by
          simp [cs₀, position, decodePS, Word.atSide, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simpa using hi)]
        rw [heq0]; refine h1.congr fun n => ?_
        have heq : position (csn n).2.1 .right i = (hvn_idx n ▸ (vn n).val).2.2.1 ⟨i, hi⟩ := by
          simp only [csn, position, decodePS, Word.atSide, Side.select, List.getD_eq_getElem?_getD,
            List.getElem?_eq_getElem (by simpa [hvn_idx n] using hi), Option.getD_some, List.getElem_ofFn]
          cases hvn_idx n; rfl
        exact heq.symm
      · have heq0 : position cs₀.2.1 .right i = 0 := by
          unfold position; rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none]; simpa [cs₀, decodePS, Word.atSide] using not_lt.1 hi
        have heqn : ∀ n, position (csn n).2.1 .right i = 0 := fun n => by
          unfold position; rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none]; simpa [csn, decodePS, Word.atSide, hvn_idx n] using not_lt.1 hi
        simp only [heq0, heqn]; exact tendsto_const_nhds
  by_cases hdone : cs₀.2.2.1 = true
  · have hdir0 : stepKerPS k s u x = Measure.dirac x := by
      unfold stepKerPS stepKer; rw [if_pos hdone, Measure.map_dirac (measurable_encodePS k u), ← hx.2.1]
    have hdirn : ∀ n, stepKerPS k s u (vn n) = Measure.dirac (vn n) := fun n => by
      unfold stepKerPS stepKer; rw [if_pos (hdone_eq n ▸ hdone), Measure.map_dirac (measurable_encodePS k u), ← (hvn_good n).2.1]
    simp only [hdir0, hdirn]
    intro f hf ⟨C, hC⟩
    have hf_cont : Continuous f := Metric.continuous_iff.2 fun y ε hε => by
      obtain ⟨δ, hδ, h⟩ := hf y ε hε
      exact ⟨δ, hδ, fun y' hy' => by rw [Real.dist_eq, abs_sub_comm]; exact h y' (by rwa [dist_comm])⟩
    simpa only [integral_dirac' _ _ hf_cont.stronglyMeasurable] using (hf_cont.tendsto x).comp hvn_tend
  · have hnd : cs₀.2.2.1 = false := Bool.eq_false_iff.2 hdone
    have hnd_n : ∀ n, (csn n).2.2.1 = false := fun n => (hdone_eq n).trans hnd
    have hgood0 := hx.2.2.2.1 hnd
    have hgoodn : ∀ n, _ := fun n => (hvn_good n).2.2.2.1 (hnd_n n)
    have hrdy_iff : ∀ n, (csn n).2.1.ready ↔ cs₀.2.1.ready := fun n => by
      have hcum0 : ∀ d : Side, (csn n).2.1.cum d 0 = cs₀.2.1.cum d 0 := fun d => by
        unfold Word.cum
        have hp := hpat_eq n
        have hwt : ((csn n).2.1.atSide d).map Prod.snd = (cs₀.2.1.atSide d).map Prod.snd := by
          cases d; exact congrArg Prod.fst hp; exact congrArg (fun p => p.2.1) hp
        have hz : ((csn n).2.1.atSide d).map (fun m => decide (m.1 = 0)) = (cs₀.2.1.atSide d).map (fun m => decide (m.1 = 0)) := by
          cases d; exact congrArg (fun p => p.2.2.1) hp; exact congrArg (fun p => p.2.2.2) hp
        have hl : ((csn n).2.1.atSide d).length = (cs₀.2.1.atSide d).length := by
          have := congrArg List.length hwt; simpa using this
        refine Fintype.sum_equiv (finCongr hl) _ _ fun i => ?_
        have h2 : (((csn n).2.1.atSide d).get i).2 = ((cs₀.2.1.atSide d).get (Fin.cast hl i)).2 := by
          have := congrArg (fun l => l[i.1]?) hwt
          simp only [List.getElem?_map, List.getElem?_eq_getElem i.2,
            List.getElem?_eq_getElem (show i.1 < (cs₀.2.1.atSide d).length from hl ▸ i.2)] at this
          exact Option.some.inj this
        have h1 : decide ((((csn n).2.1.atSide d).get i).1 = 0) = decide (((cs₀.2.1.atSide d).get (Fin.cast hl i)).1 = 0) := by
          have := congrArg (fun l => l[i.1]?) hz
          simp only [List.getElem?_map, List.getElem?_eq_getElem i.2,
            List.getElem?_eq_getElem (show i.1 < (cs₀.2.1.atSide d).length from hl ▸ i.2)] at this
          exact Option.some.inj this
        have hiff : |(((csn n).2.1.atSide d).get i).1| ≤ 0 ↔ |((cs₀.2.1.atSide d).get (Fin.cast hl i)).1| ≤ 0 := by
          simp only [abs_nonpos_iff]; exact decide_eq_decide.1 h1
        simp only [hiff, h2]
      have hthr_iff : ∀ w' : Word, InteractingSLE.ForceWord.ThresholdCondition w'.ρL w'.ρR 0 w'.xL w'.xR ↔
          w'.cum .left 0 ≤ -2 ∨ w'.cum .right 0 ≤ -2 := fun w' => by
        have hs : ∀ d : Side,
            (∑ i ∈ Finset.univ.filter (fun i => ((w'.atSide d).get i).1 = 0), ((w'.atSide d).get i).2) = w'.cum d 0 := fun d => by
          unfold Word.cum; rw [Finset.sum_filter]
          exact Finset.sum_congr rfl fun _ _ => by simp [abs_nonpos_iff]
        simp only [InteractingSLE.ForceWord.ThresholdCondition, ← hs .left, ← hs .right, Word.atSide, Side.select, Word.xL, Word.xR, Word.ρL, Word.ρR]
      simp only [Word.ready, hthr_iff, hcum0 .left, hcum0 .right, (hgoodn n).1.1, hgood0.1.1]
    by_cases hrdy : cs₀.2.1.ready
    · have hrdy_n : ∀ n, (csn n).2.1.ready := fun n => (hrdy_iff n).2 hrdy
      have hmov : Moving cs₀.2.1 (fun n => (csn n).2.1) := by
        refine ⟨hrdy, hrdy_n, fun n s' => ?_, fun n s' i => ?_, hpos_tend⟩
        · have hp := hpat_eq n; cases s'; exact congrArg Prod.fst hp; exact congrArg (fun p => p.2.1) hp
        · have hp := hpat_eq n
          have hz : ((csn n).2.1.atSide s').map (fun m => decide (m.1 = 0)) = (cs₀.2.1.atSide s').map (fun m => decide (m.1 = 0)) := by
            cases s'; exact congrArg (fun p => p.2.2.1) hp; exact congrArg (fun p => p.2.2.2) hp
          have hl : ((csn n).2.1.atSide s').length = (cs₀.2.1.atSide s').length := by
            have := congrArg List.length hz; simpa using this
          by_cases hi : i < (cs₀.2.1.atSide s').length
          · have hin : i < ((csn n).2.1.atSide s').length := hl.symm ▸ hi
            have := congrArg (fun l => l[i]?) hz
            simp only [List.getElem?_map, List.getElem?_eq_getElem hin, List.getElem?_eq_getElem hi] at this
            have hiff := decide_eq_decide.1 (Option.some.inj this)
            simpa [position, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hin] using hiff.symm
          · have hin : ¬ i < ((csn n).2.1.atSide s').length := hl.symm ▸ hi
            simp [position, List.getD_eq_getElem?_getD, List.getElem?_eq_none (not_lt.1 hi), List.getElem?_eq_none (not_lt.1 hin)]
      have hallow : AllowedSplits k cs₀.2.1 (fun n => (csn n).2.1) := fun x hx =>
        absurd hx (not_splitAt_of_distinctNonzero hgood0.2.1 _ x)
      obtain ⟨J, ε, hJc, hε_lim, hJhp⟩ := n8_1_clause1_aligned hk hmov hallow
      let Ψ : ℕ → Stage × Stage → PS_u k u × PS_u k u := fun n p =>
        (encodePS k u (activePS k s (csn n) p.2), encodePS k u (activePS k s cs₀ p.1))
      haveI : IsProbabilityMeasure (stepKerPS k s u x) := isProbabilityMeasure_stepKerPS hk s u hx
      haveI : ∀ n, IsProbabilityMeasure (stepKerPS k s u (vn n)) := fun n => isProbabilityMeasure_stepKerPS hk s u (hvn_good n)
      refine weakFor_of_coupling_metric (J := fun n => (J n).map (Ψ n)) ?_ ?_
      · intro n
        have hΨm : Measurable (Ψ n) :=
          ((measurable_encodePS_active k s u (csn n)).comp measurable_snd).prodMk
            ((measurable_encodePS_active k s u cs₀).comp measurable_fst)
        refine ⟨?_, ?_⟩
        · rw [Measure.map_map measurable_fst hΨm]
          show (J n).map ((encodePS k u ∘ activePS k s (csn n)) ∘ Prod.snd) = stepKerPS k s u (vn n)
          rw [← Measure.map_map (measurable_encodePS_active k s u (csn n)) measurable_snd, (hJc n).2]
          unfold stepKerPS stepKer; simp only [hnd_n n, Bool.false_eq_true, ↓reduceIte, hrdy_n n]
          rw [Measure.map_map (measurable_encodePS k u) (measurable_activePS k s (csn n))]
        · rw [Measure.map_map measurable_snd hΨm]
          show (J n).map ((encodePS k u ∘ activePS k s cs₀) ∘ Prod.fst) = stepKerPS k s u x
          rw [← Measure.map_map (measurable_encodePS_active k s u cs₀) measurable_fst, (hJc n).1]
          unfold stepKerPS stepKer; simp only [hnd, Bool.false_eq_true, ↓reduceIte, hrdy]
          rw [Measure.map_map (measurable_encodePS k u) (measurable_activePS k s cs₀)]
      · intro δ hδ
        exact tendsto_dist_activePS_align hk s u hx.1 (fun n => (hvn_good n).1) hx.2.2.1 (fun n => (hvn_good n).2.2.1)
          hgood0 hgoodn hpat_eq hzY_eq heqYL_eq heqYR_eq hF_tend hpast_tend hpos_tend hbot_eq hwst_eq hWpos_tend hfret_tend hyF_tend
          hmov hJc hε_lim hJhp hδ
    · have hnr_n : ∀ n, ¬ (csn n).2.1.ready := fun n h => hrdy ((hrdy_iff n).1 h)
      have hconv_conn : Tendsto (fun n => encodePS k u (connectPS k s (csn n))) atTop
          (𝓝 (encodePS k u (connectPS k s cs₀))) :=
        tendsto_encodePS_connectPS hk s u hx.1 (fun n => (hvn_good n).1) hx.2.2.1 (fun n => (hvn_good n).2.2.1)
          hgood0 hgoodn hpat_eq hzY_eq heqYL_eq heqYR_eq hF_tend hpast_tend hpos_tend hbot_eq hwst_eq hWpos_tend hfret_tend hyF_tend
      have hdir0 : stepKerPS k s u x = Measure.dirac (encodePS k u (connectPS k s cs₀)) := by
        unfold stepKerPS stepKer; simp only [hnd, Bool.false_eq_true, ↓reduceIte, hrdy]
        exact Measure.map_dirac (measurable_encodePS k u) _
      have hdirn : ∀ n, stepKerPS k s u (vn n) = Measure.dirac (encodePS k u (connectPS k s (csn n))) := fun n => by
        unfold stepKerPS stepKer; simp only [hnd_n n, Bool.false_eq_true, ↓reduceIte, hnr_n n]
        exact Measure.map_dirac (measurable_encodePS k u) _
      simp only [hdir0, hdirn]
      intro f hf ⟨C, hC⟩
      have hf_cont : Continuous f := Metric.continuous_iff.2 fun y ε hε => by
        obtain ⟨δ, hδ, h⟩ := hf y ε hε
        exact ⟨δ, hδ, fun y' hy' => by rw [Real.dist_eq, abs_sub_comm]; exact h y' (by rwa [dist_comm])⟩
      simpa only [integral_dirac' _ _ hf_cont.stronglyMeasurable] using (hf_cont.tendsto _).comp hconv_conn

/-! ### 3. Weak continuity of `passKerPS`, `upArcLaw`, `downShieldKer`, and `directWalkLaw.map shield` -/

theorem passKerPS_weakFor {k : ℝ} (hk : ordinary k) (h73 : N7_3Stmt k)
    (s : Side) {u : Wall} {v : ℕ → Wall} (hm : WallMoving u v) (m : ℕ) :
    WeakFor dist atTop
      (fun n => passKerPS k s u m (encodePS k u (initPS k s (v n))))
      (passKerPS k s u m (encodePS k u (initPS k s u))) := by
  induction m with
  | zero =>
    simp only [passKerPS]
    have hinit_tend := tendsto_encodePS_initPS hk s hm
    intro f hf ⟨C, hC⟩
    have hf_cont : Continuous f := Metric.continuous_iff.2 fun y ε hε => by
      obtain ⟨δ, hδ, h⟩ := hf y ε hε
      exact ⟨δ, hδ, fun y' hy' => by rw [Real.dist_eq, abs_sub_comm]; exact h y' (by rwa [dist_comm])⟩
    simpa only [integral_dirac' _ _ hf_cont.stronglyMeasurable] using (hf_cont.tendsto _).comp hinit_tend
  | succ m ih =>
    simp only [passKerPS]
    haveI : IsProbabilityMeasure (passKerPS k s u m (encodePS k u (initPS k s u))) :=
      isProbabilityMeasure_passKerPS hk h73 s hm.1 rfl rfl m
    haveI : ∀ n, IsProbabilityMeasure (passKerPS k s u m (encodePS k u (initPS k s (v n)))) := fun n =>
      isProbabilityMeasure_passKerPS hk h73 s (hm.2.1 n).1 (hm.2.1 n).2.1 (hm.2.1 n).2.2 m
    exact weakFor_bind_of_ae_continuousWithin ih
      (ae_goodState_passKerPS hk h73 s hm.1 rfl rfl m)
      (fun n => ae_goodState_passKerPS hk h73 s (hm.2.1 n).1 (hm.2.1 n).2.1 (hm.2.1 n).2.2 m)
      (fun x hx => isProbabilityMeasure_stepKerPS hk s u hx)
      (Eventually.of_forall fun x hx un hun ht => stepKerPS_weak_continuous_within hk s u hx hun ht)
      (fun f hf hb => bind_integral_stepKerPS hk h73 s u hm m f hf hb)

theorem upArcLaw_weakFor {k : ℝ} (hk : ordinary k) (h73 : N7_3Stmt k)
    (s : Side) {u : Wall} {v : ℕ → Wall} (hm : WallMoving u v) :
    WeakFor Curve.fd atTop (fun n => upArcLaw k s (v n)) (upArcLaw k s u) := by
  have hproj_m : Measurable fun x : PS_u k u => (decodePS x).2.2.2.1 :=
    (measurable_fst.comp (measurable_snd.comp (measurable_snd.comp measurable_snd))).comp (measurable_decodePS k u)
  have hproj_cont : ∀ x : PS_u k u, ∀ ε > 0, ∃ δ > 0, ∀ x' : PS_u k u,
      dist x x' < δ → Curve.fd (decodePS x).2.2.2.1 (decodePS x').2.2.2.1 < ε := by
    intro x ε hε
    refine ⟨min 1 ε, lt_min one_pos hε, fun x' hx' => ?_⟩
    have hidx : x.idx = x'.idx := by
      by_contra hne; rw [SigmaState.dist_eq_of_ne hne] at hx'; exact not_lt.2 (min_le_left 1 ε) hx'
    rcases x with ⟨p, v₁⟩; rcases x' with ⟨p', v₂⟩; dsimp only at hidx; subst hidx
    rw [SigmaState.dist_eq_of_eq rfl] at hx'
    have hlt : dist v₁ v₂ < ε := by
      by_cases h1 : 1 ≤ dist v₁ v₂
      · rw [min_eq_left h1] at hx'; exact (not_lt.2 (min_le_left 1 ε) hx').elim
      · rw [min_eq_right (le_of_not_ge h1)] at hx'; exact hx'.trans_le (min_le_right 1 ε)
    have hle : dist v₁.2.2.2.1 v₂.2.2.2.1 ≤ dist v₁ v₂ :=
      (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
    exact hle.trans_lt hlt
  rw [upArcLaw_eq_map_passKerPS hk h73 s hm.1 rfl rfl]
  have heqv : (fun n => upArcLaw k s (v n)) = fun n =>
      (passKerPS k s u (u.steps.length + 1) (encodePS k u (initPS k s (v n)))).map (fun x => (decodePS x).2.2.2.1) :=
    funext fun n => upArcLaw_eq_map_passKerPS hk h73 s (hm.2.1 n).1 (hm.2.1 n).2.1 (hm.2.1 n).2.2
  rw [heqv]
  refine weakFor_map_of_continuous hproj_m hproj_cont (passKerPS_weakFor hk h73 s hm (u.steps.length + 1)) ?_
  intro f hf ⟨C, hC⟩
  have hf_cont : Continuous f := Metric.continuous_iff.2 fun y ε hε => by
    obtain ⟨δ, hδ, h⟩ := hf y ε hε
    exact ⟨δ, hδ, fun y' hy' => by rw [Real.dist_eq, abs_sub_comm]; exact h y' (by rwa [dist_comm])⟩
  exact ⟨fun n => integral_map hproj_m.aemeasurable hf_cont.measurable.aestronglyMeasurable,
    integral_map hproj_m.aemeasurable hf_cont.measurable.aestronglyMeasurable⟩

/-- Moving walls are preserved by `Wall.flip`! -/
theorem wallMoving_flip {u : Wall} {v : ℕ → Wall} (hm : WallMoving u v) :
    WallMoving u.flip (fun n => (v n).flip) := by
  have hlen : ∀ n, (v n).steps.length = u.steps.length := fun n => by
    have := congrArg List.length (hm.2.1 n).2.2; simpa using this
  have hwt : ∀ n (i : Fin u.steps.length), ((v n).steps.get (Fin.cast (hlen n).symm i)).2 = (u.steps.get i).2 := fun n i => by
    have := congrArg (fun l => l[i.1]?) (hm.2.1 n).2.2
    simp only [List.getElem?_map, List.getElem?_eq_getElem (show i.1 < (v n).steps.length from (hlen n).symm ▸ i.2),
      List.getElem?_eq_getElem i.2] at this
    exact Option.some.inj this
  have htop : ∀ n, (v n).top = u.top := fun n => by
    unfold Wall.top; rw [(hm.2.1 n).2.1]; congr 1
    exact Fintype.sum_equiv (finCongr (hlen n)) _ _ fun i => by
      have := hwt n (Fin.cast (hlen n) i); simpa [Wall.diff] using this
  refine ⟨N7_2Algebra.Wall.valid_flip hm.1, fun n => ⟨N7_2Algebra.Wall.valid_flip (hm.2.1 n).1, ?_, ?_⟩, fun i => ?_⟩
  · simp [Wall.flip, Wall.change, Wall.reverse, htop n]
  · simp only [Wall.flip, Wall.change, Wall.reverse, List.map_map, Function.comp_def]
    refine List.ext_getElem (by simp [hlen n]) fun j hj1 hj2 => ?_
    have hj : j < u.steps.length := by simpa using hj2
    have hjv : j < (v n).steps.length := (hlen n).symm ▸ hj
    have hval_diff : ∀ w : Wall, w.valid → ∀ (k : Fin w.steps.length),
        -(w.reverse.val ((w.reverse.steps.get ⟨k.1, by simpa [Wall.reverse] using k.2⟩).1)) -
        -(w.reverse.prior ((w.reverse.steps.get ⟨k.1, by simpa [Wall.reverse] using k.2⟩).1)) =
        (w.steps.get ⟨w.steps.length - 1 - k.1, by omega⟩).2 := fun w hw k => by
      have hr : w.reverse.valid := N7_2Algebra.Wall.valid_reverse hw
      have hvp := Wall.val_sub_prior_pos hr ⟨k.1, by simpa [Wall.reverse] using k.2⟩
      have hdiff_rev : w.reverse.diff ⟨k.1, by simpa [Wall.reverse] using k.2⟩ =
          -(w.steps.get ⟨w.steps.length - 1 - k.1, by omega⟩).2 := by
        simp [Wall.diff, Wall.reverse, List.get_eq_getElem, List.getElem_reverse]
      linarith
    have h1 := hval_diff (v n) (hm.2.1 n).1 ⟨j, hjv⟩
    have h2 := hval_diff u hm.1 ⟨j, hj⟩
    have hidx_eq : (v n).steps.length - 1 - j = u.steps.length - 1 - j := by rw [hlen n]
    have hw_eq := hwt n ⟨u.steps.length - 1 - j, by omega⟩
    simp only [List.getElem_map, List.getElem_reverse] at h1 h2 ⊢
    rw [h1, h2, ← hw_eq]; congr 2; exact Fin.ext hidx_eq
  · by_cases hi : i < u.steps.length
    · have hiv : ∀ n, i < (v n).steps.length := fun n => (hlen n).symm ▸ hi
      have hpos0 : 0 < ((u.steps.getD (u.steps.length - 1 - i) (0, 0)).1) := by
        have hlt : u.steps.length - 1 - i < u.steps.length := by omega
        simpa [Wall.pos, List.get_eq_getElem, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt] using hm.1.2 ⟨_, hlt⟩
      have heq0 : (u.flip.steps.getD i (0, 0)).1 = ((u.steps.getD (u.steps.length - 1 - i) (0, 0)).1)⁻¹ := by
        simp [Wall.flip, Wall.change, Wall.reverse, List.getD_eq_getElem?_getD,
          List.getElem?_eq_getElem (show i < u.steps.length from hi),
          List.getElem?_eq_getElem (show u.steps.length - 1 - i < u.steps.length by omega)]
      have heqn : ∀ n, ((v n).flip.steps.getD i (0, 0)).1 = (((v n).steps.getD (u.steps.length - 1 - i) (0, 0)).1)⁻¹ := fun n => by
        simp [Wall.flip, Wall.change, Wall.reverse, List.getD_eq_getElem?_getD,
          List.getElem?_eq_getElem (show i < (v n).steps.length from hiv n),
          List.getElem?_eq_getElem (show u.steps.length - 1 - i < (v n).steps.length by rw [hlen n]; omega), hlen n]
      simp only [heq0, heqn]
      exact (hm.2.2 (u.steps.length - 1 - i)).inv₀ hpos0.ne'
    · have heq0 : (u.flip.steps.getD i (0, 0)).1 = 0 := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none]; simpa [Wall.flip, Wall.change, Wall.reverse] using not_lt.1 hi
      have heqn : ∀ n, ((v n).flip.steps.getD i (0, 0)).1 = 0 := fun n => by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none]; simpa [Wall.flip, Wall.change, Wall.reverse, hlen n] using not_lt.1 hi
      simp only [heq0, heqn]; exact tendsto_const_nhds

/-- **Sequential weak continuity of `downShieldKer` within `GoodState ∩ {done = true}`**!
Uses `upArcLaw_weakFor` on `s.opp` + uniform `dist (T_n γ) (T₀ γ) ≤ dist G_n G₀` + compact cutoff! -/
theorem downShieldKer_weak_continuous_within {k : ℝ} (hk : ordinary k) (h73 : N7_3Stmt k)
    (s : Side) (u : Wall)
    {x : PS_u k u} (hx : GoodState k s u x ∧ (decodePS x).2.2.1 = true)
    {un : ℕ → PS_u k u} (hun : ∀ n, GoodState k s u (un n) ∧ (decodePS (un n)).2.2.1 = true)
    (htend : Tendsto un atTop (𝓝 x)) :
    WeakFor Curve.fd atTop
      (fun n => downShieldKer k s ((decodePS (un n)).2.2.2.2.1, (decodePS (un n)).2.2.2.2.2.1))
      (downShieldKer k s ((decodePS x).2.2.2.2.1, (decodePS x).2.2.2.2.2.1)) := by
  obtain ⟨hev_idx, hdist_fib⟩ := SigmaState.tendsto_iff.1 htend
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 hev_idx
  have htail : ∀ (μ : ℕ → Measure Curve) (ν : Measure Curve),
      WeakFor Curve.fd atTop (fun n => μ (n + N₀)) ν → WeakFor Curve.fd atTop μ ν := fun μ ν hw f hf hb => by
    have h := hw f hf hb; rw [Metric.tendsto_atTop] at h ⊢; intro ε hε
    obtain ⟨N, hN⟩ := h ε hε
    exact ⟨N + N₀, fun n hn => by have := hN (n - N₀) (by omega); rwa [Nat.sub_add_cancel (by omega)] at this⟩
  apply htail
  set vn : ℕ → PS_u k u := fun n => un (n + N₀)
  have hvn_good : ∀ n, GoodState k s u (vn n) ∧ (decodePS (vn n)).2.2.1 = true := fun n => hun (n + N₀)
  have hvn_idx : ∀ n, (vn n).idx = x.idx := fun n => hN₀ (n + N₀) (Nat.le_add_left N₀ n)
  have hfib_tend : Tendsto (fun n => (hvn_idx n) ▸ (vn n).val) atTop (𝓝 x.val) := by
    rw [Metric.tendsto_atTop]; intro ε hε
    obtain ⟨N, hN⟩ := eventually_atTop.1 (hdist_fib ε hε)
    exact ⟨N, fun n hn => (hN (n + N₀) (hn.trans (Nat.le_add_right n N₀))).2⟩
  set f₀ := (decodePS x).2.2.2.2.1
  let fn : ℕ → C(N42_1ChartRead.K, Sph) := fun n => (decodePS (vn n)).2.2.2.2.1
  set w₀ := (decodePS x).2.2.2.2.2.1
  let wn : ℕ → Wall := fun n => (decodePS (vn n)).2.2.2.2.2.1
  have hf_tend : Tendsto fn atTop (𝓝 f₀) :=
    (((continuous_fst.comp (continuous_snd.comp (continuous_snd.comp (continuous_snd.comp continuous_snd)))).tendsto x.val).comp hfib_tend).congr fun n => by
      change ((hvn_idx n ▸ (vn n).val).2.2.2.2.1) = (vn n).val.2.2.2.2.1; cases hvn_idx n; rfl
  have hwm : WallMoving w₀ wn := by
    refine ⟨(hx.1.2.2.2.2 hx.2).1, fun n => ⟨((hvn_good n).1.2.2.2.2 (hvn_good n).2).1, ?_, ?_⟩, fun j => ?_⟩
    · simp only [wn, w₀, decodePS, hvn_idx n]
    · simp only [wn, w₀, decodePS, List.map_ofFn, Function.comp_def, hvn_idx n]
    · by_cases hj : j < x.idx.2.2.2.2.2.2.1.length
      · have h1 := (((continuous_apply ⟨j, hj⟩).comp (continuous_fst.comp (continuous_snd.comp (continuous_snd.comp (continuous_snd.comp (continuous_snd.comp continuous_snd)))))).tendsto x.val).comp hfib_tend
        have heq0 : (w₀.steps.getD j (0, 0)).1 = x.val.2.2.2.2.2.1 ⟨j, hj⟩ := by
          simp [w₀, decodePS, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simpa using hj)]
        rw [heq0]; refine h1.congr fun n => ?_
        have heqn : ((wn n).steps.getD j (0, 0)).1 = (hvn_idx n ▸ (vn n).val).2.2.2.2.2.1 ⟨j, hj⟩ := by
          simp only [wn, decodePS, List.getD_eq_getElem?_getD,
            List.getElem?_eq_getElem (by simpa [hvn_idx n] using hj), Option.getD_some, List.getElem_ofFn]
          cases hvn_idx n; rfl
        exact heqn.symm
      · have heq0 : (w₀.steps.getD j (0, 0)).1 = 0 := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none]; simpa [w₀, decodePS] using not_lt.1 hj
        have heqn : ∀ n, ((wn n).steps.getD j (0, 0)).1 = 0 := fun n => by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none]; simpa [wn, decodePS, hvn_idx n] using not_lt.1 hj
        simp only [heq0, heqn]; exact tendsto_const_nhds
  -- Upward arc laws on `s.opp` converge weakly by `upArcLaw_weakFor`!
  have hwf_up := upArcLaw_weakFor hk h73 s.opp (wallMoving_flip hwm)
  set ν := upArcLaw k s.opp w₀.flip
  let μ : ℕ → Measure Curve := fun n => upArcLaw k s.opp (wn n).flip
  haveI : IsProbabilityMeasure ν := isProbabilityMeasure_upArcLaw hk h73 s.opp (N7_2Algebra.Wall.valid_flip hwm.1)
  haveI : ∀ n, IsProbabilityMeasure (μ n) := fun n => isProbabilityMeasure_upArcLaw hk h73 s.opp (N7_2Algebra.Wall.valid_flip (hwm.2.1 n).1)
  -- Uniform convergence `G_n := compCode (fn n, exCodePS) → G₀ := compCode (f₀, exCodePS)` in `C(K, Sph)`!
  set G₀ := N42_1RecordOperations.compCode (f₀, exCodePS)
  let Gn : ℕ → C(N42_1ChartRead.K, Sph) := fun n => N42_1RecordOperations.compCode (fn n, exCodePS)
  have hG_tend : Tendsto Gn atTop (𝓝 G₀) :=
    tendsto_compCode hf_tend tendsto_const_nhds (fun z => N17_2Raw.mapsTo_exchange z.2) (fun _ z => N17_2Raw.mapsTo_exchange z.2)
  let T₀ : Curve → Curve := fun γ => (N42_1RecordOperations.mapCurve G₀ γ).rev
  let Tn : ℕ → Curve → Curve := fun n γ => (N42_1RecordOperations.mapCurve (Gn n) γ).rev
  have hT₀_m : Measurable T₀ := N17_2Rev.continuous_rev.measurable.comp
    (N42_1RecordOperations.measurable_mapCurve.comp (measurable_const.prodMk measurable_id))
  have hTn_m : ∀ n, Measurable (Tn n) := fun n => N17_2Rev.continuous_rev.measurable.comp
    (N42_1RecordOperations.measurable_mapCurve.comp (measurable_const.prodMk measurable_id))
  -- UNIFORM bound: for EVERY `γ` with `γ.trace ⊆ closure half`, `Curve.fd (Tn n γ) (T₀ γ) ≤ dist (Gn n) G₀`!
  have hT_unif : ∀ n γ, γ.trace ⊆ closure half → Curve.fd (Tn n γ) (T₀ γ) ≤ dist (Gn n) G₀ := fun n γ hγ => by
    have h1 := N17_2Rev.dist_rev_le (N42_1RecordOperations.mapCurve (Gn n) γ) (N42_1RecordOperations.mapCurve G₀ γ)
    refine h1.trans ?_
    rw [mapCurve_eq_map hγ, mapCurve_eq_map hγ]
    rw [N17_2Chart.map_eq isClosed_closure.isCompact hγ (eval_cont (Gn n)),
        N17_2Chart.map_eq isClosed_closure.isCompact hγ (eval_cont G₀), CurveBorel.fd_ofRaw]
    refine (CurveBorel.matchCost_le_mc _ _ (OrderIso.refl _)).trans ?_
    refine CurveBorel.mc_le _ _ _ fun t => ?_
    have hmem : γ.rep t ∈ closure half := hγ (N17_2Chart.rep_mem_trace γ t)
    show sdist (N42_1ChartRead.eval (Gn n) (γ.rep t)) (N42_1ChartRead.eval G₀ (γ.rep t)) ≤ dist (Gn n) G₀
    rw [eval_at (Gn n) ⟨γ.rep t, hmem⟩, eval_at G₀ ⟨γ.rep t, hmem⟩]
    exact ContinuousMap.dist_apply_le_dist ⟨γ.rep t, hmem⟩
  -- Continuity of `T₀` within `D := {γ | γ.trace ⊆ closure half}`!
  let D : Set Curve := {γ | γ.trace ⊆ closure half}
  have hT₀_cont : ∀ γ ∈ D, ContinuousWithinAt T₀ D γ := fun γ hγ => by
    rw [continuousWithinAt_iff_continuousAt_restrict _ hγ,
        (TopologicalSpace.FirstCountableTopology.isSeqContinuous_iff_continuousAt _).symm]
    intro γn hγn
    have ht_map := tendsto_mapCurve_of_cl hγ (fun n => (γn n).2) tendsto_const_nhds
      ((continuous_subtype_val.tendsto ⟨γ, hγ⟩).comp hγn)
    exact (N17_2Rev.continuous_rev.tendsto _).comp ht_map
  -- Now prove `WeakFor Curve.fd` for any bounded `Curve.fd`-continuous `φ : Curve → ℝ`!
  intro φ hφ ⟨C, hC⟩
  have hφ_cont : Continuous φ := Metric.continuous_iff.2 fun y ε hε => by
    obtain ⟨δ, hδ, h⟩ := hφ y ε hε
    exact ⟨δ, hδ, fun y' hy' => by rw [Real.dist_eq, abs_sub_comm]; exact h y' (by rwa [dist_comm])⟩
  have hC0 : 0 ≤ C := le_trans (abs_nonneg (φ (.const (pt 0)))) (hC (.const (pt 0)))
  have heq_n : ∀ n, ∫ c, φ c ∂downShieldKer k s (fn n, wn n) = ∫ γ, φ (Tn n γ) ∂μ n := fun n => by
    rw [downShieldKer_eq_upArcLaw hk h73 s ((hvn_good n).1.2.2.2.2 (hvn_good n).2).1]
    exact integral_map (hTn_m n).aemeasurable hφ_cont.measurable.aestronglyMeasurable
  have heq_0 : ∫ c, φ c ∂downShieldKer k s (f₀, w₀) = ∫ γ, φ (T₀ γ) ∂ν := by
    rw [downShieldKer_eq_upArcLaw hk h73 s (hx.1.2.2.2.2 hx.2).1]
    exact integral_map hT₀_m.aemeasurable hφ_cont.measurable.aestronglyMeasurable
  simp only [heq_n, heq_0]
  -- Term 2: `∫ φ (T₀ γ) dμ n → ∫ φ (T₀ γ) dν` directly by `tendsto_integral_of_weakFor_ae_continuousWithinAt`!
  have hterm2 : Tendsto (fun n => ∫ γ, φ (T₀ γ) ∂μ n) atTop (𝓝 (∫ γ, φ (T₀ γ) ∂ν)) :=
    tendsto_integral_of_weakFor_ae_continuousWithinAt hwf_up
      (ae_trace_closure_upArcLaw hk h73 s.opp (N7_2Algebra.Wall.valid_flip hwm.1))
      (fun n => ae_trace_closure_upArcLaw hk h73 s.opp (N7_2Algebra.Wall.valid_flip (hwm.2.1 n).1))
      (fun γ _ => hC (T₀ γ))
      (hφ_cont.measurable.comp hT₀_m).aemeasurable
      (fun _ => (hφ_cont.measurable.comp hT₀_m).aemeasurable)
      ((ae_trace_closure_upArcLaw hk h73 s.opp (N7_2Algebra.Wall.valid_flip hwm.1)).mono fun γ hγ =>
        hφ_cont.continuousAt.comp_continuousWithinAt (hT₀_cont γ hγ))
  -- Term 1: `∫ |φ (Tn n γ) - φ (T₀ γ)| dμ n → 0` via tightness of `ν` on Polish `Curve` + `hT_unif` + continuous cutoff `ψ`!
  rw [Metric.tendsto_atTop]; intro ε hε
  obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.1 hterm2 (ε / 2) (half_pos hε)
  -- Pick compact `K ⊆ D` with `ν Kᶜ < ε / (16 * (C + 1))`!
  have hD_closed : IsClosed D := by
    rw [← isSeqClosed_iff_isClosed]; intro γn γ hγn ht z hz
    obtain ⟨t, rfl⟩ := hz
    have hpt : ∀ ε' > 0, ∃ y ∈ closure half, dist y (γ.run t) < ε' := fun ε' hε' => by
      obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 ht (ε' / 2) (half_pos hε')
      have hfd : Curve.fd (γn N) γ < ε' := (hN N le_rfl).trans (half_lt_self hε')
      rw [← N17_2Chart.ofRaw_rep (γn N), ← N17_2Chart.ofRaw_rep γ, CurveBorel.fd_ofRaw] at hfd
      obtain ⟨e, he⟩ := CurveBorel.exists_mc_lt hfd
      refine ⟨(γn N).rep (e.symm t), hγn N (N17_2Chart.rep_mem_trace _ _), ?_⟩
      have h1 := CurveBorel.le_mc (γn N).rep γ.rep e (e.symm t)
      rw [OrderIso.apply_symm_apply, ← N1_2.run_eq_rep] at h1
      exact h1.trans_lt he
    rw [← isClosed_closure.closure_eq, Metric.mem_closure_iff]
    intro ε' hε'; obtain ⟨y, hy, hlt⟩ := hpt ε' hε'
    exact ⟨y, hy, by rwa [dist_comm]⟩
  have hη : (0 : ℝ≥0∞) < ENNReal.ofReal (ε / (16 * (C + 1))) := ENNReal.ofReal_pos.2 (div_pos hε (by linarith))
  obtain ⟨K₀, -, hK₀comp, hK₀lt⟩ := MeasurableSet.univ.exists_isCompact_lt_add (measure_ne_top ν univ) hη.ne'
  let K : Set Curve := K₀ ∩ D
  have hKcomp : IsCompact K := hK₀comp.inter_right hD_closed
  have hKc : ν Kᶜ < ENNReal.ofReal (ε / (16 * (C + 1))) := by
    have hsub : ν Kᶜ = ν K₀ᶜ := by
      have hae : (Kᶜ : Set Curve) =ᵐ[ν] K₀ᶜ :=
        (ae_trace_closure_upArcLaw hk h73 s.opp (N7_2Algebra.Wall.valid_flip hwm.1)).mono fun γ hγ => by simp [K, hγ]
      exact measure_congr hae
    rw [hsub, measure_compl hK₀comp.isClosed.measurableSet (measure_ne_top ν K₀)]
    exact ENNReal.sub_lt_of_lt_add (measure_mono (subset_univ K₀)) (by rw [add_comm]; exact hK₀lt)
  -- `T₀ '' K` is compact in `Curve`, so pick `r > 0` such that `∀ c ∈ T₀ '' K, ∀ c', fd c c' < 2r → |φ c - φ c'| < ε / 8`!
  have hTK_comp : IsCompact (T₀ '' K) := hKcomp.image_of_continuousOn fun γ hγ =>
    (hT₀_cont γ hγ.2).mono (fun _ h => h.2)
  have huc_φ : ∃ r > 0, ∀ c ∈ T₀ '' K, ∀ c' : Curve, Curve.fd c c' < 2 * r → |φ c - φ c'| < ε / 8 := by
    choose r0 hr0pos hr0ball using fun c (_ : c ∈ T₀ '' K) => hφ c (ε / 16) (by linarith)
    have hopen : T₀ '' K ⊆ ⋃ c ∈ T₀ '' K, Metric.ball c (r0 c (by assumption) / 4) := fun c hc =>
      mem_biUnion hc (Metric.mem_ball_self (by linarith [hr0pos c hc]))
    obtain ⟨t, htK, htcov⟩ := hTK_comp.elim_finite_subcover_image (fun _ _ => Metric.isOpen_ball) hopen
    by_cases hte : t.Nonempty
    · let r := t.inf' hte (fun c => if h : c ∈ T₀ '' K then r0 c h / 4 else 1)
      have hrpos : 0 < r := (Finset.lt_inf'_iff hte).2 fun c hc => by
        have hcK := htK hc; simp only [hcK, ↓reduceDIte]; linarith [hr0pos c hcK]
      refine ⟨r, hrpos, fun c hcK c' hcc' => ?_⟩
      obtain ⟨z, hzt, hcz⟩ := mem_iUnion₂.1 (htcov hcK)
      have hzK := htK hzt
      have hrle : r ≤ r0 z hzK / 4 := by
        have := Finset.inf'_le (f := fun c => if h : c ∈ T₀ '' K then r0 c h / 4 else 1) hzt
        simpa only [hzK, ↓reduceDIte] using this
      have hzc : Curve.fd z c < r0 z hzK := by
        rw [dist_comm]; exact (Metric.mem_ball.1 hcz).trans (by linarith [hr0pos z hzK])
      have hzc' : Curve.fd z c' < r0 z hzK :=
        (dist_triangle z c c').trans_lt (by linarith [Metric.mem_ball.1 hcz, hcc', hrle])
      calc |φ c - φ c'| ≤ |φ c - φ z| + |φ z - φ c'| := abs_sub_le _ _ _
        _ = |φ z - φ c| + |φ z - φ c'| := by rw [abs_sub_comm (φ c) (φ z)]
        _ < ε / 16 + ε / 16 := add_lt_add (hr0ball z hzK c hzc) (hr0ball z hzK c' hzc')
        _ = ε / 8 := by ring
    · rw [Finset.not_nonempty_iff_eq_empty] at hte
      exact ⟨1, one_pos, fun c hcK => by have := htcov hcK; simp [hte] at this⟩
  obtain ⟨r, hrpos, hrφ⟩ := huc_φ
  -- By compactness of `K ⊆ D` and continuity of `T₀` within `D`, pick `δ_K > 0` so that
  -- `∀ γ ∈ D, Metric.infDist γ K < δ_K → ∃ γ₀ ∈ K, Curve.fd (T₀ γ) (T₀ γ₀) < r`!
  have huc_T₀ : ∃ δK > 0, ∀ γ ∈ D, ∀ γ₀ ∈ K, Curve.fd γ γ₀ < δK → Curve.fd (T₀ γ) (T₀ γ₀) < r := by
    have hloc : ∀ γ₀ ∈ K, ∃ d > 0, ∀ γ ∈ D, Curve.fd γ γ₀ < d → Curve.fd (T₀ γ) (T₀ γ₀) < r / 2 := fun γ₀ hγ₀ =>
      Metric.continuousWithinAt_iff.1 (hT₀_cont γ₀ hγ₀.2) (r / 2) (half_pos hrpos)
    choose d hdpos hdball using hloc
    have hopen : K ⊆ ⋃ γ₀ ∈ K, Metric.ball γ₀ (d γ₀ (by assumption) / 2) := fun γ₀ hγ₀ =>
      mem_biUnion hγ₀ (Metric.mem_ball_self (half_pos (hdpos γ₀ hγ₀)))
    obtain ⟨t, htK, htcov⟩ := hKcomp.elim_finite_subcover_image (fun _ _ => Metric.isOpen_ball) hopen
    by_cases hte : t.Nonempty
    · let δK := t.inf' hte (fun γ₀ => if h : γ₀ ∈ K then d γ₀ h / 2 else 1)
      have hδKpos : 0 < δK := (Finset.lt_inf'_iff hte).2 fun γ₀ hγ₀ => by
        have hK' := htK hγ₀; simp only [hK', ↓reduceDIte]; exact half_pos (hdpos γ₀ hK')
      refine ⟨δK, hδKpos, fun γ hγD γ₀ hγ₀K hlt => ?_⟩
      obtain ⟨z, hzt, hγ₀z⟩ := mem_iUnion₂.1 (htcov hγ₀K)
      have hzK := htK hzt
      have hδle : δK ≤ d z hzK / 2 := by
        have := Finset.inf'_le (f := fun γ₀ => if h : γ₀ ∈ K then d γ₀ h / 2 else 1) hzt
        simpa only [hzK, ↓reduceDIte] using this
      have hγz : Curve.fd γ z < d z hzK := (dist_triangle γ γ₀ z).trans_lt (by linarith [Metric.mem_ball.1 hγ₀z, hlt, hδle])
      have hγ₀z' : Curve.fd γ₀ z < d z hzK := (Metric.mem_ball.1 hγ₀z).trans (half_lt_self (hdpos z hzK))
      calc Curve.fd (T₀ γ) (T₀ γ₀) ≤ Curve.fd (T₀ γ) (T₀ z) + Curve.fd (T₀ z) (T₀ γ₀) := dist_triangle _ _ _
        _ = Curve.fd (T₀ γ) (T₀ z) + Curve.fd (T₀ γ₀) (T₀ z) := by rw [dist_comm (T₀ z)]
        _ < r / 2 + r / 2 := add_lt_add (hdball z hzK γ hγD hγz) (hdball z hzK γ₀ hγ₀K.2 hγ₀z')
        _ = r := add_halves r
    · rw [Finset.not_nonempty_iff_eq_empty] at hte
      exact ⟨1, one_pos, fun _ _ γ₀ hγ₀K => by have := htcov hγ₀K; simp [hte] at this⟩
  obtain ⟨δK, hδKpos, hδK⟩ := huc_T₀
  -- Continuous cutoff `ψ(γ) := min 1 (Metric.infDist γ K / δK)` (`0` on `K`, `1` when `infDist ≥ δK`, `0 ≤ ψ ≤ 1`)!
  let ψ : Curve → ℝ := fun γ => min 1 (Metric.infDist γ K / δK)
  have hψ_cont : Continuous ψ := continuous_const.min ((Metric.continuous_infDist_pt K).div_const δK)
  have hψ_bdd : ∀ γ, |ψ γ| ≤ 1 := fun γ => abs_le.2
    ⟨le_trans (by norm_num) (le_min zero_le_one (div_nonneg Metric.infDist_nonneg hδKpos.le)), min_le_left _ _⟩
  have hψ_tend := hwf_up ψ (fun γ ε' hε' => by
    obtain ⟨δ', hδ', hb⟩ := Metric.continuous_iff.1 hψ_cont γ ε' hε'
    exact ⟨δ', hδ', fun γ' hγ' => by rw [abs_sub_comm]; exact hb γ' (by rwa [dist_comm])⟩) ⟨1, hψ_bdd⟩
  obtain ⟨N₃, hN₃⟩ := Metric.tendsto_atTop.1 hψ_tend (ε / (16 * (C + 1))) (div_pos hε (by linarith))
  obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.1 hG_tend r hrpos
  refine ⟨max N₁ (max N₂ N₃), fun n hn => ?_⟩
  have hn1 : N₁ ≤ n := (le_max_left _ _).trans hn
  have hn2 : N₂ ≤ n := (le_max_left _ _).trans ((le_max_right _ _).trans hn)
  have hn3 : N₃ ≤ n := (le_max_right _ _).trans ((le_max_right _ _).trans hn)
  have hGn_lt : dist (Gn n) G₀ < r := hN₁ n hn1
  have hpt : ∀ γ ∈ D, |φ (Tn n γ) - φ (T₀ γ)| ≤ ε / 4 + 2 * C * ψ γ := fun γ hγD => by
    have h2C : |φ (Tn n γ) - φ (T₀ γ)| ≤ 2 * C := by linarith [abs_sub (φ (Tn n γ)) (φ (T₀ γ)), hC (Tn n γ), hC (T₀ γ)]
    by_cases hnear : Metric.infDist γ K < δK
    · by_cases hKne : K.Nonempty
      · obtain ⟨γ₀, hγ₀K, hγ₀_lt⟩ := (Metric.infDist_lt_iff hKne).1 hnear
        have hT0_lt : Curve.fd (T₀ γ₀) (T₀ γ) < r := by rw [dist_comm]; exact hδK γ hγD γ₀ hγ₀K hγ₀_lt
        have hTn_lt : Curve.fd (T₀ γ₀) (Tn n γ) < 2 * r :=
          (dist_triangle (T₀ γ₀) (T₀ γ) (Tn n γ)).trans_lt (by rw [dist_comm (T₀ γ)]; linarith [hT_unif n γ hγD])
        have h1 := hrφ (T₀ γ₀) (mem_image_of_mem T₀ hγ₀K) (T₀ γ) (by linarith)
        have h2 := hrφ (T₀ γ₀) (mem_image_of_mem T₀ hγ₀K) (Tn n γ) hTn_lt
        have hψnn : 0 ≤ ψ γ := le_min zero_le_one (div_nonneg Metric.infDist_nonneg hδKpos.le)
        calc |φ (Tn n γ) - φ (T₀ γ)| ≤ |φ (Tn n γ) - φ (T₀ γ₀)| + |φ (T₀ γ₀) - φ (T₀ γ)| := abs_sub_le _ _ _
          _ = |φ (T₀ γ₀) - φ (Tn n γ)| + |φ (T₀ γ₀) - φ (T₀ γ)| := by rw [abs_sub_comm (φ (Tn n γ))]
          _ ≤ ε / 8 + ε / 8 := add_le_add h2.le h1.le
          _ ≤ ε / 4 + 2 * C * ψ γ := by nlinarith
      · rw [Set.not_nonempty_iff_eq_empty] at hKne
        have hK0 : ν Kᶜ = 1 := by rw [hKne, Set.compl_empty, measure_univ]
        have h1 : (1 : ℝ) < ε / (16 * (C + 1)) := by
          have := ENNReal.toReal_strict_mono ENNReal.ofReal_ne_top (hK0 ▸ hKc)
          rwa [ENNReal.toReal_one, ENNReal.toReal_ofReal (div_nonneg hε.le (by linarith))] at this
        have : 2 * C ≤ ε / 4 := by
          have hmul : 16 * (C + 1) < ε := (lt_div_iff₀ (by linarith : (0 : ℝ) < 16 * (C + 1))).1 h1 |>.trans_eq (by ring) |> fun h => by linarith
          linarith
        have hψnn : 0 ≤ ψ γ := le_min zero_le_one (div_nonneg Metric.infDist_nonneg hδKpos.le)
        nlinarith
    · push_neg at hnear
      have hψ1 : ψ γ = 1 := min_eq_left ((one_le_div hδKpos).2 hnear)
      rw [hψ1, mul_one]; linarith
  have hint_diff : Integrable (fun γ => |φ (Tn n γ) - φ (T₀ γ)|) (μ n) :=
    ((Integrable.of_bound (hφ_cont.measurable.comp (hTn_m n)).aestronglyMeasurable C (Eventually.of_forall fun γ => by rw [Real.norm_eq_abs]; exact hC _)).sub
     (Integrable.of_bound (hφ_cont.measurable.comp hT₀_m).aestronglyMeasurable C (Eventually.of_forall fun γ => by rw [Real.norm_eq_abs]; exact hC _))).abs
  have hint_rhs : Integrable (fun γ => ε / 4 + 2 * C * ψ γ) (μ n) :=
    (integrable_const _).add ((Integrable.of_bound hψ_cont.measurable.aestronglyMeasurable 1 (Eventually.of_forall fun γ => by rw [Real.norm_eq_abs]; exact hψ_bdd γ)).const_mul (2 * C))
  have hle_int := integral_mono_ae hint_diff hint_rhs
    ((ae_trace_closure_upArcLaw hk h73 s.opp (N7_2Algebra.Wall.valid_flip (hwm.2.1 n).1)).mono hpt)
  rw [integral_add (integrable_const _) ((Integrable.of_bound hψ_cont.measurable.aestronglyMeasurable 1 (Eventually.of_forall fun γ => by rw [Real.norm_eq_abs]; exact hψ_bdd γ)).const_mul (2 * C)),
      integral_const, integral_const_mul] at hle_int
  simp only [measure_univ, ENNReal.toReal_one, smul_eq_mul, one_mul] at hle_int
  -- `∫ ψ dν ≤ ν Kᶜ < ε / (16 * (C + 1))`!
  have hψ_ν : ∫ γ, ψ γ ∂ν < ε / (16 * (C + 1)) := by
    have hpt_ψ : ∀ γ, ψ γ ≤ Kᶜ.indicator (fun _ => (1 : ℝ)) γ := fun γ => by
      by_cases hγK : γ ∈ K
      · have h0 : ψ γ = 0 := by
          simp [ψ, Metric.infDist_zero_of_mem hγK]
        simp [h0, hγK]
      · simp [hγK, ψ, min_le_left]
    have h1 := integral_mono (Integrable.of_bound hψ_cont.measurable.aestronglyMeasurable 1 (Eventually.of_forall fun γ => by rw [Real.norm_eq_abs]; exact hψ_bdd γ))
      ((integrable_const (1 : ℝ)).indicator hKcomp.isClosed.measurableSet.compl) hpt_ψ
    rw [integral_indicator_const _ hKcomp.isClosed.measurableSet.compl, smul_eq_mul, mul_one, Measure.real_def] at h1
    have h2 := ENNReal.toReal_strict_mono ENNReal.ofReal_ne_top hKc
    rw [ENNReal.toReal_ofReal (div_nonneg hε.le (by linarith))] at h2
    exact h1.trans_lt h2
  have hψ_n : ∫ γ, ψ γ ∂μ n < ε / (8 * (C + 1)) := by
    have h3 := hN₃ n hn3; rw [Real.dist_eq, abs_lt] at h3
    linarith [h3.2]
  have hterm1 : |∫ γ, φ (Tn n γ) ∂μ n - ∫ γ, φ (T₀ γ) ∂μ n| < ε / 2 := by
    rw [← integral_sub
      (Integrable.of_bound (hφ_cont.measurable.comp (hTn_m n)).aestronglyMeasurable C (Eventually.of_forall fun γ => by rw [Real.norm_eq_abs]; exact hC _))
      (Integrable.of_bound (hφ_cont.measurable.comp hT₀_m).aestronglyMeasurable C (Eventually.of_forall fun γ => by rw [Real.norm_eq_abs]; exact hC _))]
    have h2C_mul : 2 * C * (∫ γ, ψ γ ∂μ n) < ε / 4 := by
      have hψnn : 0 ≤ ∫ γ, ψ γ ∂μ n := integral_nonneg fun γ => le_min zero_le_one (div_nonneg Metric.infDist_nonneg hδKpos.le)
      have h1 : 2 * C * (∫ γ, ψ γ ∂μ n) ≤ 2 * (C + 1) * (∫ γ, ψ γ ∂μ n) := by nlinarith
      have h2 : 2 * (C + 1) * (∫ γ, ψ γ ∂μ n) < 2 * (C + 1) * (ε / (8 * (C + 1))) :=
        mul_lt_mul_of_pos_left hψ_n (by linarith)
      have h3 : 2 * (C + 1) * (ε / (8 * (C + 1))) = ε / 4 := by field_simp [show C + 1 ≠ 0 by linarith]; ring
      linarith
    exact (abs_integral_le_integral_abs.trans hle_int).trans_lt (by linarith)
  have h2_lt : |∫ γ, φ (T₀ γ) ∂μ n - ∫ γ, φ (T₀ γ) ∂ν| < ε / 2 := by simpa [Real.dist_eq] using hN₂ n hn2
  rw [Real.dist_eq]
  exact (abs_sub_le _ _ _).trans_lt (add_lt_add hterm1 h2_lt) |> fun h => by linarith

/-- **Main Clause 2 weak-convergence theorem (direct walks in normalized strip)**:
Given `n7_3` and `u.moving v`,
`WeakFor Curve.fd atTop (fun n => (directWalkLaw k s (v n)).map shield) ((directWalkLaw k s u).map shield)`! -/
theorem directWalkLaw_shield_weakFor {k : ℝ} (hk : ordinary k) (h73 : N7_3Stmt k)
    (s : Side) {u : Wall} {v : ℕ → Wall} (hm : WallMoving u v) :
    WeakFor Curve.fd atTop (fun n => (directWalkLaw k s (v n)).map shield)
      ((directWalkLaw k s u).map shield) := by
  haveI : IsProbabilityMeasure (passKerPS k s u (u.steps.length + 1) (encodePS k u (initPS k s u))) :=
    isProbabilityMeasure_passKerPS hk h73 s hm.1 rfl rfl (u.steps.length + 1)
  haveI : ∀ n, IsProbabilityMeasure (passKerPS k s u (u.steps.length + 1) (encodePS k u (initPS k s (v n)))) := fun n =>
    isProbabilityMeasure_passKerPS hk h73 s (hm.2.1 n).1 (hm.2.1 n).2.1 (hm.2.1 n).2.2 (u.steps.length + 1)
  have hbind_u := directWalkLaw_shield_eq_bind_passKerPS hk h73 s hm.1 rfl rfl
  have hbind_v : ∀ n, (directWalkLaw k s (v n)).map shield =
      (passKerPS k s u (u.steps.length + 1) (encodePS k u (initPS k s (v n)))).bind
        (fun x => downShieldKer k s ((decodePS x).2.2.2.2.1, (decodePS x).2.2.2.2.2.1)) := fun n =>
    directWalkLaw_shield_eq_bind_passKerPS hk h73 s (hm.2.1 n).1 (hm.2.1 n).2.1 (hm.2.1 n).2.2
  rw [hbind_u]; simp only [hbind_v]
  exact weakFor_bind_of_ae_continuousWithin (passKerPS_weakFor hk h73 s hm (u.steps.length + 1))
    (ae_goodDone_passKerPS hk h73 s hm.1 rfl rfl)
    (fun n => ae_goodDone_passKerPS hk h73 s (hm.2.1 n).1 (hm.2.1 n).2.1 (hm.2.1 n).2.2)
    (fun x hx => isProbabilityMeasure_downShieldKer hk h73 s hx)
    (Eventually.of_forall fun x hx un hun ht => downShieldKer_weak_continuous_within hk h73 s u hx hun ht)
    (fun f hf hb => bind_integral_downShieldKer hk h73 s u hm f hf hb)

end IGBlueprint.Lib.N8_1PassLimit
