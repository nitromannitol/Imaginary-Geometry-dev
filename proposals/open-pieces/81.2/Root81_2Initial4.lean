import IGBlueprint.S77OrderedData
import IGBlueprint.S77SupportData
import IGBlueprint.S78AnnulusData
import IGBlueprint.S79GaussianData
import IGBlueprint.S80ClockData
import IGBlueprint.S80EntranceData
import IGBlueprint.S81EndsData
import IGBlueprint.S79Gaussian
import IGBlueprint.S80Clock
import IGBlueprint.S80Entrance
import IGBlueprint.Lib.CurveBorel
import IGBlueprint.Lib.N11_1FinGeo
import IGBlueprint.Lib.N15_6R
import IGBlueprint.Lib.N17_2
import IGBlueprint.Lib.N1_1RestartJoin
import IGBlueprint.Lib.N20_0EntranceLaw
import IGBlueprint.Lib.N23_1PrefixCharts
import IGBlueprint.Lib.N24_3CapacityRead
import IGBlueprint.Lib.N26_1GeometricRead
import IGBlueprint.Lib.N27_1HullRead
import IGBlueprint.Lib.N27_4LocalRecMeas
import IGBlueprint.Lib.N4_7Dim
import IGBlueprint.S29BanksData
import IGBlueprint.S29ConesData
import IGBlueprint.S30AccessData
import IGBlueprint.S60ShoreData
import IGBlueprint.S76LimitData
import IGBlueprint.Lib.N1_1Lift
import IGBlueprint.Lib.N5_2W
import IGBlueprint.Lib.N17_2Chart
import IGBlueprint.Lib.CurveMeasCore
import IGBlueprint.Lib.N17_2Window
import IGBlueprint.Lib.N31_6
import IGBlueprint.Lib.N36_3NullAnalytic
import IGBlueprint.Lib.N27_1PrefixState
import IGBlueprint.Lib.N1_1LiftMeas
import IGBlueprint.Lib.N27_5BankOpen
import IGBlueprint.Lib.N14_1RecordRead
import IGBlueprint.Lib.N17_2Rev
import IGBlueprint.Lib.SphereTopology
import IGBlueprint.Lib.N79_2CutMaps
import IGBlueprint.Lib.N79_2Edge
import IGBlueprint.Lib.N79_2DiskCM
import IGBlueprint.Lib.N79_2DiskTurn
import IGBlueprint.Lib.N21_3ExtLog
import IGBlueprint.Lib.N25_2
import IGBlueprint.Lib.N22_1MarkovCore
import IGBlueprint.Lib.N1_1Prefix
import IGBlueprint.Lib.N4_1Transfer
import IGBlueprint.Lib.N21_1Final
import IGBlueprint.Lib.N27_1CapChart
import IGBlueprint.Lib.AeFactor
import IGBlueprint.Lib.RadTransfer
import Mathlib.Analysis.InnerProductSpace.Harmonic.Constructions
import IGBlueprint.Lib.N4_1Pull
import IGBlueprint.Lib.N79_2Cover
import IGBlueprint.Lib.N79_2EdgeArg
import IGBlueprint.Lib.N79_2Glue
import IGBlueprint.Lib.N79_2EdgeLimit
import IGBlueprint.Lib.N79_2Collar
import IGBlueprint.Lib.N38_6FinAsm
import IGBlueprint.Lib.N73_1FinSym
import IGBlueprint.Lib.N76_9FinSign
import IGBlueprint.Lib.N30_1RawClock
import IGBlueprint.Lib.CurveRepMeasurable
import IGBlueprint.Lib.N1_1Mirror
import IGBlueprint.Lib.N14_1RecordLimit
import IGBlueprint.Lib.N26_1FinRead
import IGBlueprint.Lib.N22_1FinPathMeas
import IGBlueprint.Lib.N74_1Access
import IGBlueprint.Lib.N15_3Return

section TruncModule

/-!
# Node 81.2: a shorter initial piece of a generated ray is a Borel function of a longer one

For `s ≤ t` one Borel function on curves sends `e.prefixTo t` to `e.prefixTo s` for every generated plane ray `e`. The ray up to
the level `t` is pinned down by the curve `e.prefixTo t`: its initial piece of level `q` has capacity `q`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open TopologicalSpace (NonemptyCompacts)
open scoped Classical

namespace IGBlueprint.Lib.N81_2Fin

open IGBlueprint IGBlueprint.Lib
attribute [-instance] IGBlueprint.curveTopology

local instance : BorelSpace Sph := ⟨rfl⟩

attribute [local instance] N21_3.ncSigma N21_3.ncBorel CurveBorel.sphMetric
  CurveBorel.sph_secondCountable

/-- The initial piece of a ray, with its starting point. -/
def initial (η : ℝ → ℂ) (q : ℝ) : Set ℂ := insert 0 (η '' Iic q)

/-- The paths which start at `0`. -/
def From0 : Set C(ℝ, ℂ) := {η | Tendsto η atBot (𝓝 0)}

theorem measurableSet_from0 : MeasurableSet From0 := by
  have h1 : From0 = ⋂ m : ℕ, ⋃ N : ℕ, ⋂ t : ℝ, ⋂ _ : t ≤ -(N : ℝ), {η : C(ℝ, ℂ) | ‖η t‖ ≤ 1 / ((m : ℝ) + 1)} := by
    ext η
    simp only [From0, mem_setOf_eq, mem_iInter, mem_iUnion]
    constructor
    · intro h m
      have h0 := (tendsto_zero_iff_norm_tendsto_zero.1 h).eventually_le_const
        (show (0 : ℝ) < 1 / ((m : ℝ) + 1) by positivity)
      obtain ⟨a, ha⟩ := eventually_atBot.1 h0
      obtain ⟨N, hN⟩ := exists_nat_ge (-a)
      exact ⟨N, fun t ht => ha t (by linarith)⟩
    · intro h
      rw [Metric.tendsto_nhds]
      intro ε hε
      obtain ⟨m, hm⟩ := exists_nat_one_div_lt hε
      obtain ⟨N, hN⟩ := h m
      filter_upwards [eventually_le_atBot (-(N : ℝ))] with t ht
      rw [dist_zero_right]
      exact lt_of_le_of_lt (hN t ht) hm
  rw [h1]
  refine MeasurableSet.iInter fun m => MeasurableSet.iUnion fun N => ?_
  refine (isClosed_iInter fun t => isClosed_iInter fun _ => ?_).measurableSet
  exact isClosed_le (continuous_eval_const t).norm continuous_const

/-! ## The initial pieces -/

/-- The initial piece run through on the unit interval. -/
def run (η : ℝ → ℂ) (q : ℝ) (u : unitInterval) : ℂ :=
  if (u : ℝ) = 0 then 0 else η (q + Real.log u)

theorem continuous_run {η : ℝ → ℂ} (hη : Continuous η) (h0 : Tendsto η atBot (𝓝 0)) (q : ℝ) :
    Continuous (run η q) := by
  have h : Continuous fun x : ℝ => if x ≤ 0 then (0 : ℂ) else η (q + Real.log x) := by
    refine continuous_iff_continuousAt.2 fun x => ?_
    rcases lt_trichotomy x 0 with hx | hx | hx
    · refine (continuousAt_const (y := (0 : ℂ))).congr ?_
      filter_upwards [Iio_mem_nhds hx] with y hy
      rw [if_pos (le_of_lt hy)]
    · subst hx
      rw [continuousAt_iff_continuous_left_right]
      constructor
      · refine (continuousWithinAt_const (b := (0 : ℂ))).congr (fun y hy => ?_) (by simp)
        rw [if_pos (mem_Iic.1 hy)]
      · rw [← continuousWithinAt_Ioi_iff_Ici]
        have hl : Tendsto (fun y : ℝ => q + Real.log y) (𝓝[>] 0) atBot :=
          tendsto_atBot_add_const_left _ q Real.tendsto_log_nhdsGT_zero
        show Tendsto _ (𝓝[>] (0 : ℝ)) (𝓝 (if (0 : ℝ) ≤ 0 then (0 : ℂ) else η (q + Real.log 0)))
        rw [if_pos le_rfl]
        refine (h0.comp hl).congr' ?_
        filter_upwards [self_mem_nhdsWithin] with y hy
        rw [if_neg (not_le.2 hy)]
        rfl
    · have : ContinuousAt (fun y => η (q + Real.log y)) x :=
        hη.continuousAt.comp (continuousAt_const.add (Real.continuousAt_log hx.ne'))
      refine this.congr ?_
      filter_upwards [Ioi_mem_nhds hx] with y hy
      rw [if_neg (not_le.2 hy)]
  refine (h.comp continuous_subtype_val).congr fun u => ?_
  unfold run
  by_cases hu : (u : ℝ) = 0
  · simp [hu]
  · have : ¬ (u : ℝ) ≤ 0 := fun hle => hu (le_antisymm hle u.2.1)
    simp [hu, this]

theorem range_run (η : ℝ → ℂ) (q : ℝ) : range (run η q) = initial η q := by
  apply Subset.antisymm
  · rintro _ ⟨u, rfl⟩
    unfold run
    split_ifs with hu
    · exact mem_insert _ _
    · have hpos : 0 < (u : ℝ) := lt_of_le_of_ne u.2.1 (Ne.symm hu)
      refine mem_insert_of_mem _ ⟨_, ?_, rfl⟩
      have := Real.log_nonpos hpos.le u.2.2
      exact mem_Iic.2 (by linarith)
  · rintro z (rfl | ⟨t, ht, rfl⟩)
    · exact ⟨0, by simp [run]⟩
    · have hle : Real.exp (t - q) ≤ 1 := by
        rw [Real.exp_le_one_iff]
        have := mem_Iic.1 ht
        linarith
      refine ⟨⟨Real.exp (t - q), (Real.exp_pos _).le, hle⟩, ?_⟩
      unfold run
      rw [if_neg (Real.exp_pos _).ne', Real.log_exp]
      congr 1
      ring

theorem isCompact_initial {η : ℝ → ℂ} (hη : Continuous η) (h0 : Tendsto η atBot (𝓝 0)) (q : ℝ) :
    IsCompact (initial η q) := by
  rw [← range_run]
  exact isCompact_range (continuous_run hη h0 q)

/-- The initial piece as a compact set. -/
def piece (q : ℝ) (η : From0) : NonemptyCompacts ℂ :=
  ⟨⟨initial η.1 q, isCompact_initial η.1.continuous η.2 q⟩, ⟨0, mem_insert _ _⟩⟩

/-- A finite stretch of the initial piece. -/
def stretch (q : ℝ) (n : ℕ) (η : C(ℝ, ℂ)) : NonemptyCompacts ℂ :=
  ⟨⟨insert 0 (η '' Icc (q - n) q), (isCompact_Icc.image η.continuous).insert 0⟩,
    ⟨0, mem_insert _ _⟩⟩

theorem continuous_stretch (q : ℝ) (n : ℕ) : Continuous (stretch q n) := by
  refine continuous_iff_continuousAt.2 fun η => ?_
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  have hu := (ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn.1
    (tendsto_id : Tendsto id (𝓝 η) (𝓝 η))) (Icc (q - n) q) isCompact_Icc
  have h := (Metric.tendstoUniformlyOn_iff.1 hu) (ε / 2) (by positivity)
  filter_upwards [h] with ζ hζ
  have hd : dist (stretch q n ζ) (stretch q n η) ≤ ε / 2 := by
    rw [Metric.NonemptyCompacts.dist_eq]
    refine hausdorffDist_le_of_mem_dist (by positivity) ?_ ?_
    · rintro x (rfl | ⟨t, ht, rfl⟩)
      · exact ⟨0, mem_insert _ _, by rw [dist_self]; positivity⟩
      · refine ⟨η t, mem_insert_of_mem _ ⟨t, ht, rfl⟩, ?_⟩
        rw [dist_comm]
        exact (hζ t ht).le
    · rintro x (rfl | ⟨t, ht, rfl⟩)
      · exact ⟨0, mem_insert _ _, by rw [dist_self]; positivity⟩
      · exact ⟨ζ t, mem_insert_of_mem _ ⟨t, ht, rfl⟩, (hζ t ht).le⟩
  exact lt_of_le_of_lt hd (by linarith)

theorem tendsto_stretch (q : ℝ) (η : From0) :
    Tendsto (fun n => stretch q n η.1) atTop (𝓝 (piece q η)) := by
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  have h0 := Metric.tendsto_nhds.1 η.2 (ε / 2) (by positivity)
  obtain ⟨a, ha⟩ := eventually_atBot.1 h0
  obtain ⟨N, hN⟩ := exists_nat_ge (q - a)
  filter_upwards [eventually_ge_atTop N] with n hn
  have hn' : (N : ℝ) ≤ n := by exact_mod_cast hn
  have hd : dist (stretch q n η.1) (piece q η) ≤ ε / 2 := by
    rw [Metric.NonemptyCompacts.dist_eq]
    refine hausdorffDist_le_of_mem_dist (by positivity) ?_ ?_
    · intro x hx
      refine ⟨x, ?_, by rw [dist_self]; positivity⟩
      exact insert_subset_insert (image_mono (fun t ht => mem_Iic.2 ht.2)) hx
    · rintro x (rfl | ⟨t, ht, rfl⟩)
      · exact ⟨0, mem_insert _ _, by rw [dist_self]; positivity⟩
      · by_cases hq : q - n ≤ t
        · exact ⟨η.1 t, mem_insert_of_mem _ ⟨t, ⟨hq, ht⟩, rfl⟩, by rw [dist_self]; positivity⟩
        · refine ⟨0, mem_insert _ _, (ha t ?_).le⟩
          linarith [not_le.1 hq]
  exact lt_of_le_of_lt hd (by linarith)

theorem measurable_piece (q : ℝ) : Measurable (piece q) := by
  refine measurable_of_tendsto_metrizable (f := fun n (η : From0) => stretch q n η.1)
    (fun n => ((continuous_stretch q n).comp continuous_subtype_val).measurable) ?_
  exact tendsto_pi_nhds.2 fun η => tendsto_stretch q η

/-! ## The initial piece as a curve -/

/-- The initial piece of a ray as a parametrised curve. -/
def raw (q : ℝ) (η : From0) : RawCurve :=
  ⟨fun u => pt (run η.1 q u), OnePoint.continuous_coe.comp (continuous_run η.1.continuous η.2 q)⟩

theorem measurable_raw (q : ℝ) : Measurable (raw q) := by
  refine ContinuousMap.measurable_iff_eval.2 fun u => ?_
  change Measurable fun η : From0 => (pt (run η.1 q u) : Sph)
  unfold run
  split_ifs
  · exact measurable_const
  · exact (OnePoint.continuous_coe.comp
      ((continuous_eval_const _).comp continuous_subtype_val)).measurable

/-- The curve of the initial piece, for all continuous maps. -/
def cut (q : ℝ) (η : C(ℝ, ℂ)) : Curve :=
  if h : η ∈ From0 then Curve.ofRaw (raw q ⟨η, h⟩) else default

theorem measurable_cut (q : ℝ) : Measurable (cut q) := by
  refine Measurable.dite (s := From0) (f := fun η : From0 => Curve.ofRaw (raw q η)) (g := fun _ => default) ?_
    measurable_const measurableSet_from0
  exact CurveBorel.continuous_ofRaw.measurable.comp (measurable_raw q)

/-- The curve `prefixTo` is the curve of the initial piece of any continuous map which agrees with the ray up to that level. -/
theorem cut_eq (q : ℝ) (e : PlaneRay) (η : C(ℝ, ℂ)) (hη : η ∈ From0) (he : ∀ u ≤ q, η u = e.η u) :
    cut q η = e.prefixTo q := by
  unfold cut
  rw [dif_pos hη]
  unfold PlaneRay.prefixTo Curve.ofFun
  congr 1
  have hraw : ∀ u : unitInterval, raw q ⟨η, hη⟩ u = (fun t : ℝ => if t ≤ 0 then pt 0 else
      pt (e.η (q + Real.log t))) u := by
    intro u
    change pt (run η q u) = _
    unfold run
    by_cases hu : (u : ℝ) = 0
    · simp [hu]
    · have h0 : ¬ (u : ℝ) ≤ 0 := fun hle => hu (le_antisymm hle u.2.1)
      have hpos : 0 < (u : ℝ) := lt_of_le_of_ne u.2.1 (Ne.symm hu)
      have hle : q + Real.log u ≤ q := by
        have := Real.log_nonpos hpos.le u.2.2
        linarith
      simp only [hu, h0, if_false]
      rw [he _ hle]
  have hs := Classical.epsilon_spec (p := fun p : RawCurve => ∀ u : unitInterval, p u =
    (fun t : ℝ => if t ≤ 0 then pt 0 else pt (e.η (q + Real.log t))) u) ⟨_, hraw⟩
  exact ContinuousMap.ext fun u => (hraw u).trans (hs u).symm

/-! ## Curves at matching cost zero -/

theorem initial_images {f g : RawCurve} (h : matchCost f g = 0) (s : unitInterval) :
    ∃ σ : unitInterval, f '' Iic s = g '' Iic σ := by
  have hex : ∀ n : ℕ, ∃ e : unitInterval ≃o unitInterval,
      ∀ u, sdist (f u) (g (e u)) < 1 / ((n : ℝ) + 1) := by
    intro n
    have hlt : matchCost f g < 1 / ((n : ℝ) + 1) := by rw [h]; positivity
    unfold matchCost at hlt
    obtain ⟨r, ⟨e, rfl⟩, hr⟩ := exists_lt_of_csInf_lt
      (show {r | ∃ e : unitInterval ≃o unitInterval,
        r = sSup (range fun u => sdist (f u) (g (e u)))}.Nonempty from
        ⟨_, OrderIso.refl _, rfl⟩) hlt
    refine ⟨e, fun u => lt_of_le_of_lt (le_csSup ?_ (mem_range_self u)) hr⟩
    exact ⟨Real.pi, by rintro _ ⟨v, rfl⟩; exact CurveBorel.sdist_le_pi _ _⟩
  choose e he using hex
  obtain ⟨σ, -, φ, hφ, hσ⟩ := isCompact_univ.tendsto_subseq (x := fun n => e n s)
    fun _ => mem_univ _
  have hlim : ∀ (u : ℕ → unitInterval) (a b : unitInterval) (ψ : ℕ → ℕ), StrictMono ψ →
      Tendsto u atTop (𝓝 a) → Tendsto (fun n => e (ψ n) (u n)) atTop (𝓝 b) → f a = g b := by
    intro u a b ψ hψ hu hv
    have h1 : Tendsto (fun n => dist (f (u n)) (g (e (ψ n) (u n)))) atTop
        (𝓝 (dist (f a) (g b))) :=
      ((f.continuous.tendsto a).comp hu).dist ((g.continuous.tendsto b).comp hv)
    have h2 : Tendsto (fun n => dist (f (u n)) (g (e (ψ n) (u n)))) atTop (𝓝 0) := by
      refine squeeze_zero (fun _ => dist_nonneg) (fun n => ?_)
        tendsto_one_div_add_atTop_nhds_zero_nat
      refine le_trans (CurveBorel.dist_le_sdist _ _) (le_trans (he (ψ n) (u n)).le ?_)
      have : (n : ℝ) ≤ ψ n := by exact_mod_cast hψ.id_le n
      exact one_div_le_one_div_of_le (by positivity) (by linarith)
    exact dist_eq_zero.1 (tendsto_nhds_unique h1 h2)
  refine ⟨σ, Subset.antisymm ?_ ?_⟩
  · rintro _ ⟨u, hu, rfl⟩
    obtain ⟨b, -, ψ, hψ, hb⟩ := isCompact_univ.tendsto_subseq (x := fun n => e (φ n) u)
      fun _ => mem_univ _
    have hbσ : b ≤ σ := le_of_tendsto_of_tendsto' hb (hσ.comp hψ.tendsto_atTop)
      fun n => (e (φ (ψ n))).monotone hu
    refine ⟨b, hbσ, ?_⟩
    exact (hlim (fun _ => u) u b (φ ∘ ψ) (hφ.comp hψ) tendsto_const_nhds hb).symm
  · rintro _ ⟨v, hv, rfl⟩
    rcases lt_or_eq_of_le (mem_Iic.1 hv) with hlt | heq
    · have hev : ∀ᶠ n in atTop, v ≤ e (φ n) s :=
        (hσ.eventually (Ioi_mem_nhds hlt)).mono fun _ hn => le_of_lt hn
      obtain ⟨N, hN⟩ := eventually_atTop.1 hev
      set u : ℕ → unitInterval := fun n => (e (φ (n + N))).symm v with hu
      have hus : ∀ n, u n ≤ s := by
        intro n
        have := (e (φ (n + N))).symm.monotone (hN (n + N) (by omega))
        simpa [hu] using this
      obtain ⟨a, -, ψ, hψ, ha⟩ := isCompact_univ.tendsto_subseq (x := u) fun _ => mem_univ _
      have has : a ≤ s := le_of_tendsto' ha fun n => hus _
      refine ⟨a, has, ?_⟩
      refine hlim (u ∘ ψ) a v (fun n => φ (ψ n + N)) (fun i j hij => hφ ?_) ha ?_
      · have := hψ hij; omega
      · refine tendsto_const_nhds.congr fun n => ?_
        simp [hu]
    · subst heq
      exact ⟨s, mem_Iic.2 le_rfl, hlim (fun _ => s) s v φ hφ tendsto_const_nhds hσ⟩

/-! ## The ray up to the level `t` is pinned down by the capacities -/

/-- A Borel version of the capacity. -/
def cap : NonemptyCompacts ℂ → ℝ := Classical.choose N24_3.exists_measurable_hullCapacity

theorem measurable_cap : Measurable cap :=
  (Classical.choose_spec N24_3.exists_measurable_hullCapacity).1

theorem cap_eq {K : NonemptyCompacts ℂ} (hK : K ∈ N23_1.ExteriorHull) :
    cap K = N23_1.hullCapacity K :=
  (Classical.choose_spec N24_3.exists_measurable_hullCapacity).2 hK

/-- Paths from `0`, constant after `t`, which leave `0` at once, with each rational initial piece below `t` of the right
capacity. -/
def Clocked (t d : ℝ) : Set From0 :=
  {η | (∀ u : ℝ, η.1 u = η.1 (min u t)) ∧
    ∀ q : ℚ, (q : ℝ) < t → (∃ r : ℚ, (r : ℝ) ≤ q ∧ η.1 r ≠ 0) ∧ cap (piece q η) = q + d}

theorem measurableSet_clocked (t : ℝ) : MeasurableSet {x : From0 × ℝ | x.1 ∈ Clocked t x.2} := by
  have h : {x : From0 × ℝ | x.1 ∈ Clocked t x.2} =
      (⋂ u : ℝ, {x : From0 × ℝ | x.1.1 u = x.1.1 (min u t)}) ∩ ⋂ q : ℚ, ⋂ _ : (q : ℝ) < t,
        (⋃ r : ℚ, ⋃ _ : (r : ℝ) ≤ q, {x : From0 × ℝ | x.1.1 r ≠ 0}) ∩
          {x : From0 × ℝ | cap (piece q x.1) = q + x.2} := by
    ext x
    simp [Clocked]
  rw [h]
  have hev : ∀ u : ℝ, Continuous fun x : From0 × ℝ => x.1.1 u := fun u =>
    (continuous_eval_const u).comp (continuous_subtype_val.comp continuous_fst)
  refine MeasurableSet.inter (isClosed_iInter fun u => isClosed_eq (hev _) (hev _)).measurableSet
    (MeasurableSet.iInter fun q => MeasurableSet.iInter fun _ => MeasurableSet.inter ?_ ?_)
  · refine MeasurableSet.iUnion fun r => MeasurableSet.iUnion fun _ => ?_
    exact (isOpen_ne_fun (hev _) continuous_const).measurableSet
  · exact measurableSet_eq_fun (measurable_cap.comp ((measurable_piece q).comp measurable_fst))
      (measurable_const.add measurable_snd)

theorem piece_mem {η : From0} {q : ℝ} (hn : ∃ t : ℝ, t ≤ q ∧ η.1 t ≠ 0) :
    piece q η ∈ N23_1.ExteriorHull := by
  have hc := continuous_run η.1.continuous η.2 q
  have hcp : Continuous fun u => (pt (run η.1 q u) : Sph) := OnePoint.continuous_coe.comp hc
  have himg : pt '' (piece q η : Set ℂ) = range fun u => pt (run η.1 q u) := by
    change pt '' initial η.1 q = _
    rw [← range_run, ← range_comp]
    rfl
  refine N23_1.mem_exteriorHull_of_continuum (mem_insert _ _) ?_ ?_ ?_
  · rw [himg]
    exact isConnected_range hcp
  · obtain ⟨t, ht, h0⟩ := hn
    refine ⟨pt 0, ⟨0, mem_insert _ _, rfl⟩, pt (η.1 t), ⟨_, mem_insert_of_mem _ ⟨t, ht, rfl⟩, rfl⟩,
      fun h => h0 (OnePoint.coe_injective h).symm⟩
  · rw [himg]
    have hq : IsQuotientMap (rangeFactorization fun u => pt (run η.1 q u)) :=
      IsQuotientMap.of_surjective_continuous rangeFactorization_surjective
        (hcp.subtype_mk _)
    haveI : LocallyPathConnectedSpace unitInterval :=
      (convex_Icc (0 : ℝ) 1).locallyPathConnectedSpace
    exact hq.locallyConnectedSpace

theorem capacity_mono {K L : NonemptyCompacts ℂ} (hK : K ∈ N23_1.ExteriorHull)
    (hL : L ∈ N23_1.ExteriorHull) (h : (K : Set ℂ) ⊆ L) :
    N23_1.hullCapacity K ≤ N23_1.hullCapacity L := by
  have hsub : unboundedComp (L : Set ℂ) ⊆ unboundedComp (K : Set ℂ) :=
    connectedComponentIn_mono _ (compl_subset_compl.2 (image_mono h))
  rcases hsub.eq_or_ssubset with he | hs
  · have h1 := N23_1.reciprocal_hullChart hK
    have h2 := N23_1.reciprocal_hullChart hL
    have h1' : reciprocalDisk (L : Set ℂ) (N23_1.hullCapacity K) (N23_1.hullChart K) := by
      unfold reciprocalDisk at h1 ⊢
      rwa [he]
    exact (N26_1.reciprocalDisk_time_unique hL.1 h1' h2).le
  · exact (N24_3.hullCapacity_lt hK hL hs).le

/-- **The curve of the initial piece determines the ray.** -/
theorem eq_of_curve_eq {t d : ℝ} {η ζ : From0} (hη : η ∈ Clocked t d) (hζ : ζ ∈ Clocked t d)
    (h : Curve.ofRaw (raw t η) = Curve.ofRaw (raw t ζ)) : η = ζ := by
  have hm : ∀ (ξ : From0), ξ ∈ Clocked t d → ∀ q : ℚ, (q : ℝ) < t → piece q ξ ∈ N23_1.ExteriorHull ∧
      N23_1.hullCapacity (piece q ξ) = q + d := by
    intro ξ hξ q hq
    obtain ⟨⟨r, hr, h0⟩, hc⟩ := hξ.2 q hq
    have hmem := piece_mem (η := ξ) (q := q) ⟨r, hr, h0⟩
    exact ⟨hmem, (cap_eq hmem).symm.trans hc⟩
  have himg : ∀ (ξ : From0) (q : ℝ) (u : unitInterval),
      (u : ℝ) = Real.exp (q - t) → raw t ξ '' Iic u = pt '' initial ξ.1 q := by
    intro ξ q u hu
    apply Subset.antisymm
    · rintro _ ⟨v, hv, rfl⟩
      change pt (run ξ.1 t v) ∈ _
      refine ⟨_, ?_, rfl⟩
      unfold run
      split_ifs with h0
      · exact mem_insert _ _
      · have hpos : 0 < (v : ℝ) := lt_of_le_of_ne v.2.1 (Ne.symm h0)
        have hvu : (v : ℝ) ≤ u := hv
        have := Real.log_le_log hpos hvu
        rw [hu, Real.log_exp] at this
        exact mem_insert_of_mem _ ⟨_, mem_Iic.2 (by linarith), rfl⟩
    · rintro _ ⟨z, (rfl | ⟨r, hr, rfl⟩), rfl⟩
      · refine ⟨0, u.2.1, ?_⟩
        change pt (run ξ.1 t 0) = pt 0
        simp [run]
      · have hle : Real.exp (r - t) ≤ u := by
          rw [hu]
          exact Real.exp_le_exp.2 (by linarith [mem_Iic.1 hr])
        have hv : Real.exp (r - t) ∈ unitInterval := ⟨(Real.exp_pos _).le, hle.trans u.2.2⟩
        refine ⟨⟨_, hv⟩, hle, ?_⟩
        change pt (run ξ.1 t ⟨_, hv⟩) = pt (ξ.1 r)
        unfold run
        rw [if_neg (Real.exp_pos _).ne']
        change pt (ξ.1 (t + Real.log (Real.exp (r - t)))) = _
        rw [Real.log_exp]
        congr 2
        ring
  have hmc := matchCost_eq_zero_of_ofRaw_eq h
  have hsame : ∀ q : ℚ, (q : ℝ) < t → initial η.1 q = initial ζ.1 q := by
    intro q hq
    have hu1 : Real.exp ((q : ℝ) - t) ≤ 1 := by
      rw [Real.exp_le_one_iff]; linarith
    set u : unitInterval := ⟨Real.exp ((q : ℝ) - t), (Real.exp_pos _).le, hu1⟩ with hu
    obtain ⟨v, hv⟩ := initial_images hmc u
    rw [himg η q u rfl] at hv
    have hv0 : 0 < (v : ℝ) := by
      refine lt_of_le_of_ne v.2.1 fun h0 => ?_
      obtain ⟨⟨r, hr, hne⟩, -⟩ := hη.2 q hq
      have : pt (η.1 r) ∈ raw t ζ '' Iic v := by
        rw [← hv]
        exact ⟨_, mem_insert_of_mem _ ⟨r, hr, rfl⟩, rfl⟩
      obtain ⟨w, hw, hwz⟩ := this
      have hw0 : (w : ℝ) = 0 := by
        have h1 : (w : ℝ) ≤ v := hw
        exact le_antisymm (by linarith) w.2.1
      change pt (run ζ.1 t w) = _ at hwz
      unfold run at hwz
      rw [if_pos hw0] at hwz
      exact hne (OnePoint.coe_injective hwz).symm
    set σ := t + Real.log v with hσ
    have hσt : σ ≤ t := by
      have := Real.log_nonpos hv0.le v.2.2
      linarith
    have hvσ : (v : ℝ) = Real.exp (σ - t) := by
      rw [hσ, add_sub_cancel_left, Real.exp_log hv0]
    rw [himg ζ σ v hvσ] at hv
    have hK : initial η.1 q = initial ζ.1 σ := OnePoint.coe_injective.image_injective hv
    have hσq : σ = q := by
      obtain ⟨hmem, hc⟩ := hm η hη q hq
      refine le_antisymm ?_ ?_
      · by_contra hlt
        obtain ⟨r, hr1, hr2⟩ := exists_rat_btwn (not_le.1 hlt)
        obtain ⟨hmr, hcr⟩ := hm ζ hζ r (lt_of_lt_of_le hr2 hσt)
        have hsub : (piece r ζ : Set ℂ) ⊆ piece q η := by
          change initial ζ.1 r ⊆ initial η.1 q
          rw [hK]
          exact insert_subset_insert (image_mono (Iic_subset_Iic.2 hr2.le))
        have := capacity_mono hmr hmem hsub
        rw [hc, hcr] at this
        exact absurd hr1 (not_lt.2 (by linarith))
      · by_contra hlt
        obtain ⟨r, hr1, hr2⟩ := exists_rat_btwn (not_le.1 hlt)
        obtain ⟨hmr, hcr⟩ := hm ζ hζ r (hr2.trans hq)
        have hsub : (piece q η : Set ℂ) ⊆ piece r ζ := by
          change initial η.1 q ⊆ initial ζ.1 r
          rw [hK]
          exact insert_subset_insert (image_mono (Iic_subset_Iic.2 hr1.le))
        have := capacity_mono hmem hmr hsub
        rw [hc, hcr] at this
        exact absurd hr2 (not_lt.2 (by linarith))
    rw [hK, hσq]
  have below : EqOn η.1 ζ.1 (Iio t) := by
    intro s hs
    have hs' : s < t := hs
    refine eq_of_forall_dist_le fun ε hε => ?_
    obtain ⟨d1, hd1, h1⟩ := Metric.continuousAt_iff.1 (η.1.continuous.continuousAt (x := s)) (ε / 2) (by positivity)
    obtain ⟨d2, hd2, h2⟩ := Metric.continuousAt_iff.1 (ζ.1.continuous.continuousAt (x := s)) (ε / 2) (by positivity)
    have hd : 0 < min d1 d2 := lt_min hd1 hd2
    obtain ⟨a, ha1, ha2⟩ := exists_rat_btwn (show s - min d1 d2 < s by linarith)
    obtain ⟨b, hb1, hb2⟩ := exists_rat_btwn (show s < min t (s + min d1 d2) from lt_min hs' (by linarith))
    have hbt : (b : ℝ) < t := lt_of_lt_of_le hb2 (min_le_left _ _)
    have hbs : (b : ℝ) < s + min d1 d2 := lt_of_lt_of_le hb2 (min_le_right _ _)
    have hat : (a : ℝ) < t := ha2.trans hs'
    have hne : ¬ initial η.1 b ⊆ initial η.1 a := by
      intro hsub
      have h3 := capacity_mono (hm η hη b hbt).1 (hm η hη a hat).1 hsub
      rw [(hm η hη b hbt).2, (hm η hη a hat).2] at h3
      have : (b : ℝ) ≤ a := by linarith
      linarith
    obtain ⟨z, hzb, hza⟩ := not_subset.1 hne
    have hfind : ∀ ξ : From0, z ∈ initial ξ.1 b → z ∉ initial ξ.1 a →
        ∃ r : ℝ, (a : ℝ) < r ∧ r ≤ b ∧ ξ.1 r = z := by
      intro ξ hb ha
      rcases hb with rfl | ⟨r, hr, rfl⟩
      · exact absurd (mem_insert _ _) ha
      · exact ⟨r, not_le.1 fun hle => ha (mem_insert_of_mem _ ⟨r, hle, rfl⟩), hr, rfl⟩
    obtain ⟨r, hra, hrb, hrz⟩ := hfind η hzb hza
    obtain ⟨r', hra', hrb', hrz'⟩ := hfind ζ (hsame b hbt ▸ hzb) (hsame a hat ▸ hza)
    have hclose : ∀ x : ℝ, (a : ℝ) < x → x ≤ b → dist x s < min d1 d2 := by
      intro x hx1 hx2
      rw [Real.dist_eq, abs_sub_lt_iff]
      constructor <;> linarith
    have e1 := h1 (lt_of_lt_of_le (hclose r hra hrb) (min_le_left _ _))
    have e2 := h2 (lt_of_lt_of_le (hclose r' hra' hrb') (min_le_right _ _))
    rw [hrz, dist_comm] at e1
    rw [hrz'] at e2
    calc dist (η.1 s) (ζ.1 s) ≤ dist (η.1 s) z + dist z (ζ.1 s) := dist_triangle _ _ _
      _ ≤ ε := by linarith
  have upto : EqOn η.1 ζ.1 (Iic t) := by
    have := below.closure η.1.continuous ζ.1.continuous
    rwa [closure_Iio] at this
  refine Subtype.ext (ContinuousMap.ext fun s => ?_)
  rw [hη.1 s, hζ.1 s]
  exact upto (mem_Iic.2 (min_le_right _ _))

/-! ## Geometric rays -/

/-- The ray moved down by `d` levels and stopped at the level `t`. -/
def shifted (e : PlaneRay) (T : ℝ) (he : e.geometricTo T) (t d : ℝ) (htd : t + d ≤ T) : From0 :=
  ⟨⟨fun u => e.η (min u t + d), he.2.2.1.comp_continuous
    ((continuous_id.min continuous_const).add continuous_const) fun u => by
      have := min_le_right u t
      exact mem_Iic.2 (show min u t + d ≤ T by linarith)⟩, by
    refine (he.1.comp (tendsto_atBot_add_const_right _ d tendsto_id)).congr' ?_
    filter_upwards [eventually_le_atBot t] with u hu
    change e.η (u + d) = e.η (min u t + d)
    rw [min_eq_left hu]⟩

theorem shifted_apply (e : PlaneRay) {T : ℝ} (he : e.geometricTo T) {t d u : ℝ} (htd : t + d ≤ T) (hu : u ≤ t) :
    (shifted e T he t d htd).1 u = e.η (u + d) := by
  change e.η (min u t + d) = e.η (u + d)
  rw [min_eq_left hu]

theorem clocked_shifted (e : PlaneRay) {T : ℝ} (he : e.geometricTo T) (t d : ℝ) (htd : t + d ≤ T) :
    shifted e T he t d htd ∈ Clocked t d := by
  have hrec : ∀ s : ℝ, s ≤ T → reciprocalDisk (initial e.η s) s (exteriorInverse (initial e.η s) s) :=
    fun s hs => (he.2.2.2 s hs).2.1.1
  have hpiece : ∀ q : ℝ, q ≤ t → initial (shifted e T he t d htd).1 q = initial e.η (q + d) := by
    intro q hq
    unfold initial
    rw [show ((shifted e T he t d htd).1 : ℝ → ℂ) '' Iic q = (fun u => e.η (u + d)) '' Iic q from
      image_congr fun u hu => shifted_apply e he htd ((mem_Iic.1 hu).trans hq),
      ← image_image e.η (fun u => u + d), image_add_const_Iic]
  refine ⟨fun u => ?_, fun q hq => ?_⟩
  · change e.η (min u t + d) = e.η (min (min u t) t + d)
    rw [min_assoc, min_self]
  have hr : reciprocalDisk (piece q (shifted e T he t d htd) : Set ℂ) (q + d)
      (exteriorInverse (piece q (shifted e T he t d htd) : Set ℂ) (q + d)) := by
    change reciprocalDisk (initial (shifted e T he t d htd).1 q) (q + d)
      (exteriorInverse (initial (shifted e T he t d htd).1 q) (q + d))
    rw [hpiece q hq.le]
    exact hrec (q + d) (by linarith)
  have hmem : piece q (shifted e T he t d htd) ∈ N23_1.ExteriorHull := ⟨mem_insert _ _, q + d, hr⟩
  refine ⟨?_, (cap_eq hmem).trans (N27_1.hullCapacity_eq hr (mem_insert _ _))⟩
  by_contra hno
  push Not at hno
  have hζ : ∀ x : ℝ, x ≤ q → (shifted e T he t d htd).1 x = 0 := by
    have hcl : IsClosed {x : ℝ | (shifted e T he t d htd).1 x = 0} :=
      isClosed_eq (shifted e T he t d htd).1.continuous continuous_const
    intro x hx
    have hsub : Iio (q : ℝ) ⊆ closure (Iio (q : ℝ) ∩ range ((↑) : ℚ → ℝ)) :=
      Rat.denseRange_cast.open_subset_closure_inter isOpen_Iio
    have h2 : closure (Iio (q : ℝ) ∩ range ((↑) : ℚ → ℝ)) ⊆ {x : ℝ | (shifted e T he t d htd).1 x = 0} := by
      refine hcl.closure_subset_iff.2 ?_
      rintro _ ⟨hy, r, rfl⟩
      exact hno r (le_of_lt hy)
    have h3 := closure_mono (hsub.trans h2)
    rw [closure_Iio, hcl.closure_eq] at h3
    exact h3 hx
  have hzero : ∀ s : ℝ, s ≤ q + d → initial e.η s = {0} := by
    intro s hs
    have hz : ∀ x : ℝ, x ≤ q + d → e.η x = 0 := by
      intro x hx
      have h := hζ (x - d) (by linarith)
      rwa [shifted_apply e he htd (show x - d ≤ t by linarith), sub_add_cancel] at h
    apply Subset.antisymm
    · rintro z (rfl | ⟨x, hx, rfl⟩)
      · rfl
      · exact hz x (le_trans hx hs)
    · rintro z rfl
      exact mem_insert _ _
  have h1 : reciprocalDisk ({0} : Set ℂ) (q + d) (exteriorInverse (initial e.η (q + d)) (q + d)) := by
    have := hrec (q + d) (by linarith)
    rwa [hzero _ le_rfl] at this ⊢
  have h2 : reciprocalDisk ({0} : Set ℂ) (q + d - 1) (exteriorInverse (initial e.η (q + d - 1)) (q + d - 1)) := by
    have := hrec (q + d - 1) (by linarith)
    rwa [hzero _ (by linarith)] at this ⊢
  have := N26_1.reciprocalDisk_time_unique (mem_singleton 0) h1 h2
  linarith

/-- **A shorter initial piece is a Borel function of a longer one and its level**, the same function for every
ray which is geometric up to the higher level. -/
theorem prefix_of_level (s : ℝ) :
    ∃ f : Curve × ℝ → Curve, Measurable f ∧ ∀ (e : PlaneRay) (T : ℝ), s ≤ T → e.geometricTo T →
      e.prefixTo s = f (e.prefixTo T, T) := by
  haveI : StandardBorelSpace From0 := measurableSet_from0.standardBorel
  haveI : StandardBorelSpace {x : From0 × ℝ | x.1 ∈ Clocked s x.2} := (measurableSet_clocked s).standardBorel
  let F := fun x : {x : From0 × ℝ | x.1 ∈ Clocked s x.2} => (Curve.ofRaw (raw s x.1.1), x.1.2)
  have hf : Measurable F :=
    (CurveBorel.continuous_ofRaw.measurable.comp ((measurable_raw s).comp
      (measurable_fst.comp measurable_subtype_coe))).prodMk (measurable_snd.comp measurable_subtype_coe)
  have hinj : Function.Injective F := by
    rintro ⟨⟨η, d⟩, hη⟩ ⟨⟨ζ, d'⟩, hζ⟩ h
    have h1 : Curve.ofRaw (raw s η) = Curve.ofRaw (raw s ζ) := congrArg Prod.fst h
    have h2 : d = d' := congrArg Prod.snd h
    subst h2
    obtain rfl := eq_of_curve_eq hη hζ h1
    rfl
  have hemb := hf.measurableEmbedding hinj
  obtain ⟨G, hG, hcomp⟩ := hemb.exists_measurable_extend
    (g := fun x : {x : From0 × ℝ | x.1 ∈ Clocked s x.2} => (x.1.1.1 : C(ℝ, ℂ)))
    (measurable_subtype_coe.comp (measurable_fst.comp measurable_subtype_coe)) (fun _ => ⟨0⟩)
  let S : C(ℝ, ℂ) × ℝ → C(ℝ, ℂ) := fun x => x.1.comp ⟨fun u => u - x.2, by fun_prop⟩
  have hS : Continuous S := by
    refine ContinuousMap.continuous_of_continuous_uncurry _ ?_
    change Continuous fun y : (C(ℝ, ℂ) × ℝ) × ℝ => y.1.1 (y.2 - y.1.2)
    exact continuous_eval.comp ((continuous_fst.comp continuous_fst).prodMk
      (continuous_snd.sub (continuous_snd.comp continuous_fst)))
  refine ⟨fun z => cut s (S (G (z.1, z.2 - s), z.2 - s)), (measurable_cut s).comp (hS.measurable.comp
    ((hG.comp (measurable_fst.prodMk (measurable_snd.sub measurable_const))).prodMk
      (measurable_snd.sub measurable_const))), fun e T hsT he => ?_⟩
  set d := T - s with hd
  have htd : s + d ≤ T := by rw [hd]; linarith
  set η := shifted e T he s d htd with hη
  let e' : PlaneRay := ⟨e.U, e.X, fun u => e.η (u + d)⟩
  have hcur : Curve.ofRaw (raw s η) = e.prefixTo T := by
    have h := cut_eq s e' η.1 η.2 (fun u hu => shifted_apply e he htd hu)
    unfold cut at h
    rw [dif_pos η.2] at h
    refine h.trans (congrArg Curve.ofFun (funext fun τ => ?_))
    change (if τ ≤ 0 then pt 0 else pt (e.η (s + Real.log τ + d))) =
      if τ ≤ 0 then pt 0 else pt (e.η (T + Real.log τ))
    rw [show s + Real.log τ + d = T + Real.log τ by rw [hd]; ring]
  have hGe : G (e.prefixTo T, d) = η.1 := by
    have h := congrFun hcomp ⟨(η, d), clocked_shifted e he s d htd⟩
    rw [← hcur]
    exact h
  have hSη : ∀ u ≤ s, S (η.1, d) u = e.η u := by
    intro u hu
    change η.1 (u - d) = e.η u
    rw [shifted_apply e he htd (show u - d ≤ s by linarith), sub_add_cancel]
  have h0 : Tendsto (S (η.1, d)) atBot (𝓝 0) := by
    refine he.1.congr' ?_
    filter_upwards [eventually_le_atBot s] with u hu
    exact (hSη u hu).symm
  change e.prefixTo s = cut s (S (G (e.prefixTo T, d), d))
  rw [hGe]
  exact (cut_eq s e _ h0 hSη).symm

/-- **A shorter initial piece is a Borel function of a longer one**, the same function for every generated ray. -/
theorem prefix_of_prefix {s t : ℝ} (hst : s ≤ t) :
    ∃ f : Curve → Curve, Measurable f ∧ ∀ e : PlaneRay, e.generated → e.prefixTo s = f (e.prefixTo t) := by
  obtain ⟨f, hf, h⟩ := prefix_of_level s
  exact ⟨fun B => f (B, t), hf.comp (measurable_id.prodMk measurable_const), fun e he => h e t hst (he t)⟩

end IGBlueprint.Lib.N81_2Fin

end
end TruncModule















/-! ### CrossingBorel: the crossing event of a marked cut is a Borel set of pairs of curves -/

noncomputable section CrossingEvent

namespace IGBlueprint.CrossBorel

open MeasureTheory Set Filter Topology Metric Function IGBlueprint IGBlueprint.Lib
open scoped Real

-- curves are compared in the metric of `CurveBorel`
attribute [-instance] IGBlueprint.curveTopology

/-! #### 1. Closed sets given by countably many measurable points -/

section Points

variable {X : Type*} [MeasurableSpace X] {ι : Type*} [Countable ι] [Nonempty ι]

def F (e : ι → X → ℂ) (x : X) : Set ℂ := closure (range fun i => e i x)

lemma F_closed (e : ι → X → ℂ) (x : X) : IsClosed (F e x) := isClosed_closure

lemma F_nonempty (e : ι → X → ℂ) (x : X) : (F e x).Nonempty :=
  (range_nonempty _).closure

lemma infDist_F (e : ι → X → ℂ) (x : X) (z : ℂ) : infDist z (F e x) = ⨅ i, dist z (e i x) := by
  have hb : BddBelow (range fun i => dist z (e i x)) :=
    ⟨0, by rintro _ ⟨i, rfl⟩; exact dist_nonneg⟩
  refine le_antisymm (le_ciInf fun i => infDist_le_dist_of_mem (subset_closure ⟨i, rfl⟩)) ?_
  refine (le_infDist (F_nonempty e x)).2 fun y hy => ?_
  have h : F e x ⊆ {y | (⨅ i, dist z (e i x)) ≤ dist z y} :=
    closure_minimal (by rintro _ ⟨i, rfl⟩; exact ciInf_le hb i)
      (isClosed_le continuous_const (continuous_const.dist continuous_id))
  exact h hy

variable {e : ι → X → ℂ} (he : ∀ i, Measurable (e i))
include he

lemma meas_infDist : Measurable fun p : X × ℂ => infDist p.2 (F e p.1) := by
  simp only [infDist_F]
  exact Measurable.iInf fun i => measurable_snd.dist ((he i).comp measurable_fst)

lemma meas_seg {p q : X → ℂ} (hp : Measurable p) (hq : Measurable q) :
    MeasurableSet {x | Disjoint (segment ℝ (p x) (q x)) (F e x)} := by
  have key : ∀ x, Disjoint (segment ℝ (p x) (q x)) (F e x) ↔
      ∃ n : ℕ, ∀ τ : ℚ, (τ : ℝ) ∈ Icc (0:ℝ) 1 →
        1/((n:ℝ)+1) ≤ infDist (p x + ((τ:ℝ):ℂ)*(q x - p x)) (F e x) := by
    intro x
    set g : ℝ → ℝ := fun t => infDist (p x + (t:ℂ)*(q x - p x)) (F e x) with hg
    have hgc : Continuous g := (continuous_infDist_pt _).comp
      (continuous_const.add (Complex.continuous_ofReal.mul continuous_const))
    have hseg : segment ℝ (p x) (q x) = (fun t : ℝ => p x + (t:ℂ)*(q x - p x)) '' Icc 0 1 := by
      rw [segment_eq_image']
      simp only [Complex.real_smul]
    constructor
    · intro h
      have hpos : ∀ t ∈ Icc (0:ℝ) 1, 0 < g t := fun t ht => by
        refine ((F_closed e x).notMem_iff_infDist_pos (F_nonempty e x)).1 ?_
        exact disjoint_left.1 h (hseg ▸ ⟨t, ht, rfl⟩)
      obtain ⟨t, ht, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.2 zero_le_one)
        hgc.continuousOn
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt (hpos t ht)
      exact ⟨n, fun τ hτ => hn.le.trans (hmin hτ)⟩
    · rintro ⟨n, hn⟩
      have hc : IsClosed {t | 1/((n:ℝ)+1) ≤ g t} := isClosed_le continuous_const hgc
      have h1 : Ioo (0:ℝ) 1 ∩ range (Rat.cast : ℚ → ℝ) ⊆ {t | 1/((n:ℝ)+1) ≤ g t} := by
        rintro _ ⟨h, τ, rfl⟩
        exact hn τ (Ioo_subset_Icc_self h)
      have h2 : Icc (0:ℝ) 1 ⊆ {t | 1/((n:ℝ)+1) ≤ g t} := by
        rw [← closure_Ioo (zero_ne_one' ℝ)]
        refine closure_minimal ?_ hc
        exact (Rat.denseRange_cast.open_subset_closure_inter isOpen_Ioo).trans
          (closure_minimal h1 hc)
      rw [hseg, disjoint_left]
      rintro _ ⟨t, ht, rfl⟩ hmem
      have h3 : 1/((n:ℝ)+1) ≤ g t := h2 ht
      rw [hg] at h3
      simp only [infDist_zero_of_mem hmem] at h3
      exact absurd h3 (not_le.2 (by positivity))
  have e1 : {x | Disjoint (segment ℝ (p x) (q x)) (F e x)} =
      ⋃ n : ℕ, ⋂ τ : ℚ, ⋂ _ : (τ : ℝ) ∈ Icc (0:ℝ) 1,
        {x | 1/((n:ℝ)+1) ≤ infDist (p x + ((τ:ℝ):ℂ)*(q x - p x)) (F e x)} := by
    ext x
    simp only [mem_setOf_eq, mem_iUnion, mem_iInter]
    exact key x
  rw [e1]
  refine MeasurableSet.iUnion fun n => MeasurableSet.iInter fun τ => MeasurableSet.iInter fun _ => ?_
  have hm : Measurable fun x => p x + ((τ:ℝ):ℂ)*(q x - p x) :=
    hp.add (measurable_const.mul (hq.sub hp))
  have h2 : Measurable fun x => infDist (p x + ((τ:ℝ):ℂ)*(q x - p x)) (F e x) := by
    simp only [infDist_F]
    exact Measurable.iInf fun i => hm.dist (he i)
  exact measurableSet_le measurable_const h2

end Points

/-! #### 2. Components of the complement through rational polygons -/

def Q (r : ℚ × ℚ) : ℂ := ((r.1 : ℝ) : ℂ) + ((r.2 : ℝ) : ℂ) * Complex.I

lemma denseRange_Q : DenseRange Q := by
  have h1 : DenseRange (Prod.map (Rat.cast : ℚ → ℝ) (Rat.cast : ℚ → ℝ)) :=
    Rat.denseRange_cast.prodMap Rat.denseRange_cast
  have h2 := Complex.equivRealProdCLM.symm.surjective.denseRange.comp h1
    Complex.equivRealProdCLM.symm.continuous
  have e : Complex.equivRealProdCLM.symm ∘ Prod.map (Rat.cast : ℚ → ℝ) (Rat.cast : ℚ → ℝ) = Q := by
    funext r
    apply Complex.ext <;> simp [Q]
  rwa [e] at h2

def Path (G : Set ℂ) : ℂ → List (ℚ × ℚ) → ℂ → Prop
  | a, [], b => Disjoint (segment ℝ a b) G
  | a, c :: l, b => Disjoint (segment ℝ a (Q c)) G ∧ Path G (Q c) l b

lemma path_snoc (G : Set ℂ) (c : ℚ × ℚ) (b : ℂ) (h2 : Disjoint (segment ℝ (Q c) b) G) :
    ∀ (l : List (ℚ × ℚ)) (a : ℂ), Path G a l (Q c) → Path G a (l ++ [c]) b
  | [], _, h => ⟨h, h2⟩
  | d :: l, _, h => ⟨h.1, path_snoc G c b h2 l (Q d) h.2⟩

lemma seg_nbhd {G : Set ℂ} (hG : IsClosed G) {a b : ℂ} (h : Disjoint (segment ℝ a b) G) :
    ∃ ε > 0, ∀ b' ∈ ball b ε, Disjoint (segment ℝ a b') G := by
  have hc : IsCompact (segment ℝ a b) := by
    rw [segment_eq_image']
    exact isCompact_Icc.image (by fun_prop)
  obtain ⟨δ, hδ, hsub⟩ := hc.exists_thickening_subset_open hG.isOpen_compl h.subset_compl_right
  refine ⟨δ, hδ, fun b' hb' => disjoint_left.2 fun z hz => hsub ?_⟩
  exact ((convex_segment a b).thickening δ).segment_subset
    (self_subset_thickening hδ _ (left_mem_segment _ _ _))
    (mem_thickening_iff.2 ⟨b, right_mem_segment _ _ _, hb'⟩) hz

lemma path_nbhd {G : Set ℂ} (hG : IsClosed G) (b : ℂ) :
    ∀ (l : List (ℚ × ℚ)) (a : ℂ), Path G a l b → ∃ ε > 0, ∀ b' ∈ ball b ε, Path G a l b'
  | [], _, h => seg_nbhd hG h
  | c :: l, _, h => by
    obtain ⟨ε, hε, h'⟩ := path_nbhd hG b l (Q c) h.2
    exact ⟨ε, hε, fun b' hb' => ⟨h.1, h' b' hb'⟩⟩

lemma path_comp {G : Set ℂ} (b : ℂ) :
    ∀ (l : List (ℚ × ℚ)) (a : ℂ), Path G a l b → b ∈ connectedComponentIn Gᶜ a := by
  have step : ∀ a b : ℂ, Disjoint (segment ℝ a b) G → b ∈ connectedComponentIn Gᶜ a :=
    fun a b h => (convex_segment a b).isPreconnected.subset_connectedComponentIn
      (left_mem_segment _ _ _) h.subset_compl_right (right_mem_segment _ _ _)
  intro l
  induction l with
  | nil => exact fun a h => step a b h
  | cons c l ih =>
    intro a h
    have h1 := step a (Q c) h.1
    have h2 := ih (Q c) h.2
    rwa [← connectedComponentIn_eq h1] at h2

lemma comp_iff {G : Set ℂ} (hG : IsClosed G) (z w : ℂ) :
    w ∈ connectedComponentIn Gᶜ z ↔ ∃ l, Path G z l w := by
  refine ⟨fun h => ?_, fun ⟨l, hl⟩ => path_comp w l z hl⟩
  have hz : z ∈ Gᶜ := connectedComponentIn_nonempty_iff.1 ⟨w, h⟩
  set U := connectedComponentIn Gᶜ z with hU
  have hUo : IsOpen U := hG.isOpen_compl.connectedComponentIn
  set S : Set ℂ := {v | ∃ l, Path G z l v} with hS
  have hSo : IsOpen S := isOpen_iff.2 fun v ⟨l, hl⟩ => by
    obtain ⟨ε, hε, h'⟩ := path_nbhd hG v l z hl
    exact ⟨ε, hε, fun v' hv' => ⟨l, h' v' hv'⟩⟩
  have hzS : z ∈ S := ⟨[], by
    show Disjoint (segment ℝ z z) G
    rw [segment_same]
    exact disjoint_singleton_left.2 hz⟩
  have hsub : U ⊆ S := by
    refine isPreconnected_connectedComponentIn.subset_of_closure_inter_subset hSo
      ⟨z, mem_connectedComponentIn hz, hzS⟩ ?_
    rintro v ⟨hv, hvU⟩
    obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.1 hUo v hvU
    obtain ⟨y, hy, hyS⟩ := Metric.mem_closure_iff.1 hv ε hε
    obtain ⟨c, hc⟩ := denseRange_Q.exists_mem_open (hSo.inter isOpen_ball)
      ⟨y, hy, mem_ball'.2 hyS⟩
    obtain ⟨l, hl⟩ := hc.1
    refine ⟨l ++ [c], path_snoc G c v ?_ l z hl⟩
    refine disjoint_left.2 fun t ht => ?_
    have h1 : t ∈ U := hb ((convex_ball v ε).segment_subset hc.2 (mem_ball_self hε) ht)
    exact connectedComponentIn_subset _ _ h1
  exact hsub h

section Tails

variable {X : Type*} [MeasurableSpace X] {ι : Type*} [Countable ι] [Nonempty ι]

/-- The component of the complement that holds the far end of the ray `t ↦ σ t i`. -/
def tail (G : Set ℂ) (σ : ℝ) : Set ℂ :=
  {z | ∀ᶠ t : ℝ in atTop, z ∈ connectedComponentIn Gᶜ (((σ*t : ℝ) : ℂ)*Complex.I)}

lemma ray_seg (σ a b : ℝ) (hab : a ≤ b) :
    segment ℝ (((σ*a : ℝ) : ℂ)*Complex.I) (((σ*b : ℝ) : ℂ)*Complex.I) =
      (fun t : ℝ => ((σ*t : ℝ) : ℂ)*Complex.I) '' Icc a b := by
  set L : ℝ →ₗ[ℝ] ℂ := LinearMap.toSpanSingleton ℝ ℂ ((σ:ℂ)*Complex.I) with hL
  have hLt : ∀ t : ℝ, L t = ((σ*t : ℝ) : ℂ)*Complex.I := fun t => by
    rw [hL, LinearMap.toSpanSingleton_apply, Complex.real_smul]
    push_cast; ring
  have h := image_segment ℝ L.toAffineMap a b
  rw [LinearMap.coe_toAffineMap, segment_eq_Icc hab] at h
  rw [← hLt, ← hLt, ← h]
  exact image_congr fun t _ => hLt t

lemma tail_iff (G : Set ℂ) (σ : ℝ) (z : ℂ) : z ∈ tail G σ ↔
    ∃ N : ℕ, (∀ m : ℕ, Disjoint (segment ℝ (((σ*(N:ℝ) : ℝ) : ℂ)*Complex.I)
        (((σ*((N:ℝ)+m) : ℝ) : ℂ)*Complex.I)) G) ∧
      z ∈ connectedComponentIn Gᶜ (((σ*(N:ℝ) : ℝ) : ℂ)*Complex.I) := by
  constructor
  · intro h
    obtain ⟨a, ha⟩ := eventually_atTop.1 h
    obtain ⟨N, hN⟩ := exists_nat_ge a
    refine ⟨N, fun m => ?_, ha N hN⟩
    rw [ray_seg σ _ _ (le_add_of_nonneg_right (Nat.cast_nonneg m)), disjoint_left]
    rintro _ ⟨t, ht, rfl⟩
    exact connectedComponentIn_nonempty_iff.1 ⟨z, ha t (hN.trans ht.1)⟩
  · rintro ⟨N, hd, hz⟩
    refine eventually_atTop.2 ⟨N, fun t ht => ?_⟩
    obtain ⟨m, hm⟩ := exists_nat_ge (t - N)
    have hNm : (N:ℝ) ≤ N+m := le_add_of_nonneg_right (Nat.cast_nonneg m)
    have h1 : (((σ*t : ℝ) : ℂ)*Complex.I) ∈
        connectedComponentIn Gᶜ (((σ*(N:ℝ) : ℝ) : ℂ)*Complex.I) := by
      refine (convex_segment _ _).isPreconnected.subset_connectedComponentIn
        (left_mem_segment _ _ _) (hd m).subset_compl_right ?_
      rw [ray_seg σ _ _ hNm]
      exact ⟨t, ⟨ht, by linarith⟩, rfl⟩
    rwa [← connectedComponentIn_eq h1]

lemma tail_eq {G : Set ℂ} {σ : ℝ} {z : ℂ} (hz : z ∈ tail G σ) :
    tail G σ = connectedComponentIn Gᶜ z := by
  ext w
  constructor
  · intro hw
    obtain ⟨t, h1, h2⟩ := (hz.and hw).exists
    rwa [connectedComponentIn_eq h1] at h2
  · intro hw
    filter_upwards [hz] with t ht
    rwa [connectedComponentIn_eq ht]

lemma tail_open {G : Set ℂ} (hG : IsClosed G) (σ : ℝ) : IsOpen (tail G σ) :=
  isOpen_iff_forall_mem_open.2 fun z hz => ⟨tail G σ, subset_rfl, by
    rw [tail_eq hz]; exact hG.isOpen_compl.connectedComponentIn, hz⟩

lemma tail_compl {G : Set ℂ} {σ : ℝ} : tail G σ ⊆ Gᶜ := fun z hz => by
  obtain ⟨t, ht⟩ := Eventually.exists hz
  exact connectedComponentIn_subset _ _ ht

lemma incl_iff {G H s : Set ℂ} (hG : IsClosed G) (hsH : s ⊆ H) (hHs : H ⊆ closure s) (σ : ℝ) :
    tail G σ ⊆ tail H σ ↔
      (∀ g ∈ s, g ∉ tail G σ) ∧ (∀ d, Q d ∈ tail G σ → Q d ∈ tail H σ) := by
  constructor
  · exact fun h => ⟨fun g hg hgt => tail_compl (h hgt) (hsH hg), fun d hd => h hd⟩
  · rintro ⟨h1, h2⟩ v hv
    have hUo : IsOpen (tail G σ) := tail_open hG σ
    have hUc : IsPreconnected (tail G σ) := by
      rw [tail_eq hv]; exact isPreconnected_connectedComponentIn
    have hUH : tail G σ ⊆ Hᶜ := fun w hw hwH => by
      obtain ⟨g, hg1, hg2⟩ := mem_closure_iff.1 (hHs hwH) _ hUo hw
      exact h1 g hg2 hg1
    obtain ⟨d, hd⟩ := denseRange_Q.exists_mem_open hUo ⟨v, hv⟩
    have h3 := h2 d hd
    rw [tail_eq h3]
    exact hUc.subset_connectedComponentIn hd hUH hv

variable {e : ι → X → ℂ} (he : ∀ i, Measurable (e i))
include he

lemma meas_path : ∀ (l : List (ℚ × ℚ)) (a b : X → ℂ), Measurable a → Measurable b →
    MeasurableSet {x | Path (F e x) (a x) l (b x)}
  | [], _, _, ha, hb => meas_seg he ha hb
  | c :: l, _, b, ha, hb =>
    (meas_seg he ha measurable_const).inter (meas_path l (fun _ => Q c) b measurable_const hb)

lemma meas_comp {z w : X → ℂ} (hz : Measurable z) (hw : Measurable w) :
    MeasurableSet {x | w x ∈ connectedComponentIn (F e x)ᶜ (z x)} := by
  have e1 : {x | w x ∈ connectedComponentIn (F e x)ᶜ (z x)} =
      ⋃ l : List (ℚ × ℚ), {x | Path (F e x) (z x) l (w x)} := by
    ext x
    simp only [mem_setOf_eq, mem_iUnion]
    exact comp_iff (F_closed e x) _ _
  rw [e1]
  exact MeasurableSet.iUnion fun l => meas_path he l z w hz hw

lemma meas_tail (σ : ℝ) {z : X → ℂ} (hz : Measurable z) :
    MeasurableSet {x | z x ∈ tail (F e x) σ} := by
  have e1 : {x | z x ∈ tail (F e x) σ} = ⋃ N : ℕ,
      (⋂ m : ℕ, {x | Disjoint (segment ℝ (((σ*(N:ℝ) : ℝ) : ℂ)*Complex.I)
        (((σ*((N:ℝ)+m) : ℝ) : ℂ)*Complex.I)) (F e x)}) ∩
      {x | z x ∈ connectedComponentIn (F e x)ᶜ (((σ*(N:ℝ) : ℝ) : ℂ)*Complex.I)} := by
    ext x
    simp only [mem_iUnion, mem_inter_iff, mem_iInter, mem_setOf_eq]
    exact tail_iff _ _ _
  rw [e1]
  exact MeasurableSet.iUnion fun N =>
    (MeasurableSet.iInter fun m => meas_seg he measurable_const measurable_const).inter
      (meas_comp he measurable_const hz)

lemma meas_closure_tail (σ : ℝ) {z : X → ℂ} (hz : Measurable z) :
    MeasurableSet {x | z x ∈ closure (tail (F e x) σ)} := by
  have e1 : {x | z x ∈ closure (tail (F e x) σ)} = ⋂ n : ℕ, ⋃ d : ℚ × ℚ,
      {x | Q d ∈ tail (F e x) σ} ∩ {x | dist (z x) (Q d) < 1/((n:ℝ)+1)} := by
    ext x
    simp only [mem_iInter, mem_iUnion, mem_inter_iff, mem_setOf_eq]
    constructor
    · intro h n
      obtain ⟨y, hy, hyd⟩ := Metric.mem_closure_iff.1 h (1/((n:ℝ)+1)) (by positivity)
      obtain ⟨d, hd⟩ := denseRange_Q.exists_mem_open
        ((tail_open (F_closed e x) σ).inter (isOpen_ball (x := z x) (ε := 1/((n:ℝ)+1))))
        ⟨y, hy, mem_ball'.2 hyd⟩
      exact ⟨d, hd.1, mem_ball'.1 hd.2⟩
    · intro h
      refine Metric.mem_closure_iff.2 fun ε hε => ?_
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
      obtain ⟨d, hd1, hd2⟩ := h n
      exact ⟨Q d, hd1, hd2.trans hn⟩
  rw [e1]
  exact MeasurableSet.iInter fun n => MeasurableSet.iUnion fun d =>
    (meas_tail he σ measurable_const).inter
      (measurableSet_lt (hz.dist measurable_const) measurable_const)

lemma meas_incl {e' : ι → X → ℂ} (he' : ∀ i, Measurable (e' i)) (σ : ℝ) :
    MeasurableSet {x | tail (F e x) σ ⊆ tail (F e' x) σ} := by
  have e1 : {x | tail (F e x) σ ⊆ tail (F e' x) σ} =
      (⋂ i, {x | e' i x ∈ tail (F e x) σ}ᶜ) ∩
      ⋂ d : ℚ × ℚ, ({x | Q d ∈ tail (F e x) σ}ᶜ ∪ {x | Q d ∈ tail (F e' x) σ}) := by
    ext x
    simp only [mem_setOf_eq, mem_inter_iff, mem_iInter, mem_union, mem_compl_iff]
    have h := incl_iff (G := F e x) (H := F e' x) (F_closed e x) (s := range fun i => e' i x)
      subset_closure subset_rfl σ
    rw [forall_mem_range] at h
    exact h.trans (and_congr Iff.rfl (forall_congr' fun d => imp_iff_not_or))
  rw [e1]
  exact (MeasurableSet.iInter fun i => (meas_tail he σ (he' i)).compl).inter
    (MeasurableSet.iInter fun d => (meas_tail he σ measurable_const).compl.union
      (meas_tail he' σ measurable_const))

lemma meas_range_closure {e' : ι → X → ℂ} (he' : ∀ i, Measurable (e' i)) (σ : ℝ) :
    MeasurableSet {x | F e' x ⊆ closure (tail (F e x) σ)} := by
  have e1 : {x | F e' x ⊆ closure (tail (F e x) σ)} =
      ⋂ i, {x | e' i x ∈ closure (tail (F e x) σ)} := by
    ext x
    simp only [mem_setOf_eq, mem_iInter]
    exact ⟨fun h i => h (subset_closure ⟨i, rfl⟩),
      fun h => closure_minimal (by rintro _ ⟨i, rfl⟩; exact h i) isClosed_closure⟩
  rw [e1]
  exact MeasurableSet.iInter fun i => meas_closure_tail he σ (he' i)

end Tails

/-! #### 3. The extended line of a curve with finite ends -/

def pos (c : Curve) (t : ℝ) : ℂ :=
  if t < 0 then value c.start+t else if t ≤ 1 then value (c.run t)
    else value c.finish+(t-1 : ℝ)

lemma run_low (c : Curve) {t : ℝ} (ht : t < 0) : c.run t = c.start := by
  unfold Curve.start Curve.run
  rw [dif_neg (fun h : t ∈ unitInterval => absurd h.1 (not_le.2 ht)), if_pos ht,
    dif_pos (show (0:ℝ) ∈ unitInterval from ⟨le_rfl, zero_le_one⟩)]
  rfl

lemma run_high (c : Curve) {t : ℝ} (ht : 1 < t) : c.run t = c.finish := by
  unfold Curve.finish Curve.run
  rw [dif_neg (fun h : t ∈ unitInterval => absurd h.2 (not_le.2 ht)),
    if_neg (not_lt.2 (zero_le_one.trans ht.le)),
    dif_pos (show (1:ℝ) ∈ unitInterval from ⟨zero_le_one, le_rfl⟩)]
  rfl

lemma pos_eq (c : Curve) (t : ℝ) :
    pos c t = value (c.run t) + ((min t 0 + max (t-1) 0 : ℝ) : ℂ) := by
  unfold pos
  split_ifs with h0 h1
  · rw [run_low c h0, min_eq_left h0.le, max_eq_right (by linarith), add_zero]
  · rw [min_eq_right (not_lt.1 h0), max_eq_right (by linarith), add_zero, Complex.ofReal_zero,
      add_zero]
  · rw [run_high c (not_le.1 h1), min_eq_right (not_lt.1 h0),
      max_eq_left (by linarith [not_le.1 h1]), zero_add]

/-- Both ends of the curve are points of the plane. -/
def Fin2 (c : Curve) : Prop := c.start ≠ pole ∧ c.finish ≠ pole

lemma pole_time {c : Curve} (hc : Fin2 c) {t : ℝ} (ht : c.run t = pole) : t ∈ Ioo (0:ℝ) 1 := by
  refine ⟨lt_of_not_ge fun h => ?_, lt_of_not_ge fun h => ?_⟩
  · rcases h.lt_or_eq with h | rfl
    · exact hc.1 (run_low c h ▸ ht)
    · exact hc.1 ht
  · rcases h.lt_or_eq with h | rfl
    · exact hc.2 (run_high c h ▸ ht)
    · exact hc.2 ht

lemma pole_trace {c : Curve} (hc : Fin2 c) {t : ℝ} (ht : c.run t = pole) : pole ∈ c.trace :=
  ⟨t, Ioo_subset_Icc_self (pole_time hc ht), ht⟩

lemma pt_value {x : Sph} (hx : x ≠ pole) : pt (value x) = x := by
  cases x using OnePoint.rec with
  | infty => exact (hx rfl).elim
  | coe w => rfl

lemma value_contAt {x : Sph} (hx : x ≠ pole) : ContinuousAt value x := by
  cases x using OnePoint.rec with
  | infty => exact (hx rfl).elim
  | coe w =>
    rw [OnePoint.continuousAt_coe]
    exact continuousAt_id

lemma run_cont (c : Curve) : Continuous c.run := N17_2Window.continuous_run c

lemma pos_contAt {c : Curve} {t : ℝ} (ht : c.run t ≠ pole) : ContinuousAt (pos c) t := by
  have e : pos c = fun t => value (c.run t) + ((min t 0 + max (t-1) 0 : ℝ) : ℂ) :=
    funext (pos_eq c)
  rw [e]
  refine ((value_contAt ht).comp (run_cont c).continuousAt).add (Continuous.continuousAt ?_)
  fun_prop

lemma ray_closed (a : ℂ) {S : Set ℝ} (hS : IsClosed S) : IsClosed ((fun t : ℝ => a + t) '' S) := by
  have h := (Homeomorph.addLeft a).isClosedMap _
    (Complex.isometry_ofReal.isClosedEmbedding.isClosedMap _ hS)
  rwa [image_image] at h

lemma pos_range_closed {c : Curve} (hc : Fin2 c) : IsClosed (range (pos c)) := by
  have h1 : range (pos c) = pt ⁻¹' c.trace ∪ (fun t : ℝ => value c.start + t) '' Iic 0 ∪
      (fun t : ℝ => value c.finish + t) '' Ici 0 ∪ {z | pole ∈ c.trace ∧ z = 0} := by
    apply Subset.antisymm
    · rintro _ ⟨t, rfl⟩
      unfold pos
      split_ifs with h0 h1
      · exact Or.inl (Or.inl (Or.inr ⟨t, h0.le, rfl⟩))
      · have ht : t ∈ unitInterval := ⟨not_lt.1 h0, h1⟩
        by_cases hp : c.run t = pole
        · exact Or.inr ⟨⟨t, ht, hp⟩, by rw [hp]; rfl⟩
        · refine Or.inl (Or.inl (Or.inl ?_))
          show pt (value (c.run t)) ∈ c.trace
          rw [pt_value hp]
          exact ⟨t, ht, rfl⟩
      · exact Or.inl (Or.inr ⟨t-1, (sub_pos.2 (not_le.1 h1)).le, rfl⟩)
    · rintro z (((hz | ⟨t, ht, rfl⟩) | ⟨t, ht, rfl⟩) | ⟨hp, rfl⟩)
      · obtain ⟨t, ht, e⟩ := hz
        refine ⟨t, ?_⟩
        unfold pos
        rw [if_neg (not_lt.2 ht.1), if_pos ht.2, e]
        rfl
      · rcases (mem_Iic.1 ht).lt_or_eq with h | rfl
        · exact ⟨t, if_pos h⟩
        · refine ⟨0, ?_⟩
          unfold pos
          rw [if_neg (lt_irrefl _), if_pos zero_le_one]
          simp only [Complex.ofReal_zero, add_zero]
          rfl
      · rcases (mem_Ici.1 ht).lt_or_eq with h | rfl
        · refine ⟨1+t, ?_⟩
          unfold pos
          rw [if_neg (by linarith), if_neg (by linarith), add_sub_cancel_left]
        · refine ⟨1, ?_⟩
          unfold pos
          rw [if_neg (by norm_num), if_pos le_rfl]
          simp only [Complex.ofReal_zero, add_zero]
          rfl
      · obtain ⟨t, ht, e⟩ := hp
        refine ⟨t, ?_⟩
        unfold pos
        rw [if_neg (not_lt.2 ht.1), if_pos ht.2, e]
        rfl
  rw [h1]
  have h2 : IsClosed c.trace := (isCompact_Icc.image (run_cont c)).isClosed
  refine ((((h2.preimage OnePoint.continuous_coe).union (ray_closed _ isClosed_Iic)).union
    (ray_closed _ isClosed_Ici)).union ?_)
  by_cases hp : pole ∈ c.trace
  · have e : {z : ℂ | pole ∈ c.trace ∧ z = 0} = {0} := by ext z; simp [hp]
    rw [e]; exact isClosed_singleton
  · have e : {z : ℂ | pole ∈ c.trace ∧ z = 0} = ∅ := by ext z; simp [hp]
    rw [e]; exact isClosed_empty

/-- Countably many points that are dense in the line. -/
def pts (c : Curve) : Option ℚ → ℂ
  | none => open Classical in if pole ∈ c.trace then 0 else pos c 0
  | some r => pos c r

lemma closure_pts {c : Curve} (hc : Fin2 c) : closure (range (pts c)) = range (pos c) := by
  apply Subset.antisymm
  · refine closure_minimal ?_ (pos_range_closed hc)
    rintro _ ⟨_ | r, rfl⟩
    · simp only [pts]
      split_ifs with h
      · obtain ⟨t, ht, e⟩ := h
        refine ⟨t, ?_⟩
        unfold pos
        rw [if_neg (not_lt.2 ht.1), if_pos ht.2, e]
        rfl
      · exact mem_range_self _
    · exact mem_range_self _
  · rintro _ ⟨t, rfl⟩
    by_cases hp : c.run t = pole
    · refine subset_closure ⟨none, ?_⟩
      have h0 : pos c t = 0 := by
        have h1 := pole_time hc hp
        unfold pos
        rw [if_neg (not_lt.2 h1.1.le), if_pos h1.2.le, hp]
        rfl
      simp only [pts, if_pos (pole_trace hc hp), h0]
    · refine closure_mono (s := pos c '' range (Rat.cast : ℚ → ℝ)) ?_ ?_
      · rintro _ ⟨_, ⟨r, rfl⟩, rfl⟩
        exact ⟨some r, rfl⟩
      · exact mem_closure_image (pos_contAt hp) (Rat.denseRange_cast t)

section Meas

variable {X : Type*} [MeasurableSpace X] {c : X → Curve} (hc : Measurable c)
include hc

lemma meas_run (t : ℝ) : Measurable fun x => (c x).run t := (N1_1.measurable_run t).comp hc

lemma meas_pos (t : ℝ) : Measurable fun x => pos (c x) t := by
  simp only [pos_eq]
  exact (N1_1.measurable_value.comp (meas_run hc t)).add measurable_const

lemma meas_poleTrace : MeasurableSet {x | pole ∈ (c x).trace} := by
  have h := N27_4.measurableSet_curve_Icc_inter_isClosed hc (T := fun _ => (1:ℝ)) measurable_const
    (fun _ => zero_le_one) (S := {pole}) isClosed_singleton
  have e : {x | pole ∈ (c x).trace} = {x | ((c x).run '' Icc 0 1 ∩ {pole}).Nonempty} := by
    ext x
    exact ⟨fun hx => ⟨pole, hx, rfl⟩, fun ⟨y, hy, e⟩ => (mem_singleton_iff.1 e) ▸ hy⟩
  rw [e]; exact h

lemma meas_pts (i : Option ℚ) : Measurable fun x => pts (c x) i := by
  classical
  cases i with
  | none => exact Measurable.ite (meas_poleTrace hc) measurable_const (meas_pos hc 0)
  | some r => exact meas_pos hc r

end Meas

/-- Points of the translated line. -/
def tpts {X : Type*} (c : X → Curve) (j : ℤ) (i : Option ℚ) (x : X) : ℂ := deck j (pts (c x) i)

lemma F_tpts {X : Type*} (c : X → Curve) (j : ℤ) (x : X) (hx : Fin2 (c x)) :
    F (tpts c j) x = range (deck j ∘ pos (c x)) := by
  have h : range (fun i => tpts c j i x) = deck j '' range (pts (c x)) := by
    rw [← range_comp]; rfl
  have h2 : closure (deck j '' range (pts (c x))) = deck j '' closure (range (pts (c x))) :=
    ((Homeomorph.addRight ((fullTurn : ℂ)*j*Complex.I)).image_closure _).symm
  unfold F
  rw [h, h2, closure_pts hx, ← range_comp]

lemma meas_tpts {X : Type*} [MeasurableSpace X] {c : X → Curve} (hc : Measurable c) (j : ℤ)
    (i : Option ℚ) : Measurable (tpts c j i) :=
  (meas_pts hc i).add measurable_const

/-! #### 4. Shared arcs -/

def lpiece (c : Curve) (j : ℤ) (s u : ℝ) : Curve :=
  Curve.ofFun fun w => pt (deck j (pos c (s+(u-s)*w)))

def Shared (c : Curve) (j : ℤ) (d : Curve) (k : ℤ) : Prop :=
  ∃ s u t v : ℝ, s < u ∧ t ≠ v ∧ lpiece c j s u = lpiece d k t v

def Bad (c : Curve) (s u : ℝ) : Prop := ∃ τ ∈ uIcc s u, c.run τ = pole

def J0 : Curve := Curve.ofRaw (Classical.epsilon fun _ : RawCurve => False)

lemma mem_uIcc_of {s u w : ℝ} (hw : w ∈ Icc (0:ℝ) 1) : s+(u-s)*w ∈ uIcc s u := by
  rcases le_total s u with h | h
  · rw [uIcc_of_le h]
    constructor <;> nlinarith [hw.1, hw.2]
  · rw [uIcc_of_ge h]
    constructor <;> nlinarith [hw.1, hw.2]

lemma piece_bad {c : Curve} (hc : Fin2 c) (hs : c.Simple) (j : ℤ) {s u : ℝ} (hsu : s ≠ u)
    (hb : Bad c s u) : lpiece c j s u = J0 := by
  obtain ⟨τ0, hτ0, hp⟩ := hb
  have h01 := pole_time hc hp
  set f : ℝ → Sph := fun w => pt (deck j (pos c (s+(u-s)*w))) with hf
  have hno : ¬ ∃ p : RawCurve, ∀ w : unitInterval, p w = f w := by
    rintro ⟨p, hpf⟩
    have hus : u - s ≠ 0 := sub_ne_zero.2 (Ne.symm hsu)
    set w0 : ℝ := (τ0 - s)/(u - s) with hw0
    have hτ : s+(u-s)*w0 = τ0 := by rw [hw0]; field_simp; ring
    have hw0m : w0 ∈ Icc (0:ℝ) 1 := by
      rcases lt_or_gt_of_ne hsu with h | h
      · rw [uIcc_of_le h.le] at hτ0
        have h' : 0 < u - s := sub_pos.2 h
        exact ⟨div_nonneg (by linarith [hτ0.1]) h'.le, (div_le_one h').2 (by linarith [hτ0.2])⟩
      · rw [uIcc_of_ge h.le] at hτ0
        have h' : u - s < 0 := sub_neg.2 h
        exact ⟨div_nonneg_of_nonpos (by linarith [hτ0.2]) h'.le,
          (div_le_one_of_neg h').2 (by linarith [hτ0.1])⟩
    obtain ⟨d, hd0, hdm, hdl⟩ : ∃ d : ℕ → ℝ, (∀ n, d n ≠ 0) ∧ (∀ n, w0 + d n ∈ Icc (0:ℝ) 1) ∧
        Tendsto d atTop (𝓝 0) := by
      have hl : Tendsto (fun n : ℕ => 1/((n:ℝ)+2)) atTop (𝓝 0) := by
        have := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1)
        refine this.congr fun n => ?_
        simp only [Function.comp_apply, Nat.cast_add, Nat.cast_one]
        ring
      have h0 : ∀ n : ℕ, 0 < 1/((n:ℝ)+2) := fun n => by positivity
      have h2 : ∀ n : ℕ, 1/((n:ℝ)+2) ≤ 1/2 := fun n =>
        one_div_le_one_div_of_le two_pos (le_add_of_nonneg_left (Nat.cast_nonneg n))
      rcases le_total w0 (1/2) with h | h
      · exact ⟨fun n => 1/((n:ℝ)+2), fun n => (h0 n).ne',
          fun n => ⟨by linarith [hw0m.1, h0 n], by linarith [h2 n]⟩, hl⟩
      · exact ⟨fun n => -(1/((n:ℝ)+2)), fun n => (neg_lt_zero.2 (h0 n)).ne,
          fun n => ⟨by linarith [h2 n], by linarith [hw0m.2, h0 n]⟩, by simpa using hl.neg⟩
    set w : ℕ → unitInterval := fun n => ⟨w0 + d n, hdm n⟩ with hw
    have hwl : Tendsto w atTop (𝓝 ⟨w0, hw0m⟩) := by
      rw [tendsto_subtype_rng]
      simpa [hw] using hdl.const_add w0
    set τ : ℕ → ℝ := fun n => s+(u-s)*(w0 + d n) with hτn
    have hτl : Tendsto τ atTop (𝓝 τ0) := by
      have h := ((hdl.const_add w0).const_mul (u-s)).const_add s
      rwa [add_zero, hτ] at h
    have hτne : ∀ n, τ n ≠ τ0 := fun n e => by
      have h1 : (u-s) * d n = 0 := by
        have : s+(u-s)*(w0 + d n) = s+(u-s)*w0 := e.trans hτ.symm
        linear_combination this
      exact (mul_ne_zero hus (hd0 n)) h1
    have hτm : ∀ᶠ n in atTop, τ n ∈ Ioo (0:ℝ) 1 := hτl (isOpen_Ioo.mem_nhds h01)
    have hrun : Tendsto (fun n => c.run (τ n)) atTop (𝓝 pole) :=
      hp ▸ ((run_cont c).tendsto τ0).comp hτl
    set H : Sph ≃ₜ Sph := (Homeomorph.addRight ((fullTurn : ℂ)*j*Complex.I)).onePointCongr with hH
    have hfw : ∀ᶠ n in atTop, H (c.run (τ n)) = p (w n) := by
      filter_upwards [hτm] with n hn
      have hrn : c.run (τ n) ≠ pole := fun e => hτne n
        (hs (Ioo_subset_Icc_self hn) (Ioo_subset_Icc_self h01) (e.trans hp.symm))
      have hpos : pos c (τ n) = value (c.run (τ n)) := by
        unfold pos
        rw [if_neg (not_lt.2 hn.1.le), if_pos hn.2.le]
      rw [hpf]
      show H (c.run (τ n)) = pt (deck j (pos c (τ n)))
      rw [hpos]
      conv_lhs => rw [← pt_value hrn]
      rfl
    have h1 : Tendsto (fun n => p (w n)) atTop (𝓝 (H pole)) :=
      ((H.continuous.tendsto pole).comp hrun).congr' hfw
    have h2 : Tendsto (fun n => p (w n)) atTop (𝓝 (p ⟨w0, hw0m⟩)) :=
      (p.continuous.tendsto _).comp hwl
    have h3 := tendsto_nhds_unique h1 h2
    rw [hpf] at h3
    exact OnePoint.infty_ne_coe _ h3
  unfold lpiece Curve.ofFun J0
  refine congrArg Curve.ofRaw (congrArg Classical.epsilon (funext fun p => propext ?_))
  exact ⟨fun h => hno ⟨p, h⟩, False.elim⟩

lemma good_cont {c : Curve} (j : ℤ) {p q : ℝ} (h : ∀ τ ∈ Icc p q, c.run τ ≠ pole) :
    ContinuousOn (fun τ => pt (deck j (pos c τ))) (Icc p q) := fun τ hτ => by
  have h1 : Continuous (deck j) := by
    show Continuous fun w : ℂ => w + (fullTurn : ℂ)*j*Complex.I
    fun_prop
  exact ((OnePoint.continuous_coe.comp h1).continuousAt.comp
    (pos_contAt (h τ hτ))).continuousWithinAt

lemma arg_mem {p q s u w : ℝ} (hs : s ∈ Icc p q) (hu : u ∈ Icc p q) (hw : w ∈ Icc (0:ℝ) 1) :
    s+(u-s)*w ∈ Icc p q :=
  (convex_Icc p q).ordConnected.uIcc_subset hs hu (mem_uIcc_of hw)

/-- The piece as a continuous path, when `[p,q]` holds no time at infinity. -/
def raw (c : Curve) (j : ℤ) {p q s u : ℝ} (h : ∀ τ ∈ Icc p q, c.run τ ≠ pole)
    (hs : s ∈ Icc p q) (hu : u ∈ Icc p q) : RawCurve :=
  ⟨fun w => pt (deck j (pos c (s+(u-s)*(w:ℝ)))),
    (good_cont j h).comp_continuous (by fun_prop) fun w => arg_mem hs hu w.2⟩

lemma piece_good {c : Curve} (j : ℤ) {p q s u : ℝ} (h : ∀ τ ∈ Icc p q, c.run τ ≠ pole)
    (hs : s ∈ Icc p q) (hu : u ∈ Icc p q) : lpiece c j s u = Curve.ofRaw (raw c j h hs hu) := by
  have hex : ∃ r : RawCurve, ∀ w : unitInterval, r w = pt (deck j (pos c (s+(u-s)*(w:ℝ)))) :=
    ⟨raw c j h hs hu, fun _ => rfl⟩
  unfold lpiece Curve.ofFun
  exact congrArg Curve.ofRaw (ContinuousMap.ext fun w => Classical.epsilon_spec hex w)

lemma good_interval {c : Curve} {s u : ℝ} (h : ¬ Bad c s u) :
    ∃ p q : ℚ, (∀ τ ∈ Icc (p:ℝ) q, c.run τ ≠ pole) ∧ s ∈ Icc (p:ℝ) q ∧ u ∈ Icc (p:ℝ) q := by
  have ho : IsOpen {τ | c.run τ ≠ pole} := isOpen_ne.preimage (run_cont c)
  obtain ⟨δ, hδ, hsub⟩ := (isCompact_uIcc (a := s) (b := u)).exists_thickening_subset_open ho
    fun τ hτ e => h ⟨τ, hτ, e⟩
  obtain ⟨p, hp1, hp2⟩ := exists_rat_btwn (show min s u - δ < min s u by linarith)
  obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show max s u < max s u + δ by linarith)
  refine ⟨p, q, fun τ hτ => ?_, ⟨hp2.le.trans (min_le_left _ _), (le_max_left _ _).trans hq1.le⟩,
    ⟨hp2.le.trans (min_le_right _ _), (le_max_right _ _).trans hq1.le⟩⟩
  have hmin : min s u ∈ uIcc s u := ⟨le_rfl, min_le_max⟩
  have hmax : max s u ∈ uIcc s u := ⟨min_le_max, le_rfl⟩
  have key : ∃ y ∈ uIcc s u, dist τ y < δ := by
    rcases lt_or_ge τ (min s u) with h1 | h1
    · refine ⟨min s u, hmin, ?_⟩
      rw [Real.dist_eq, abs_sub_lt_iff]
      constructor <;> linarith [hτ.1]
    rcases lt_or_ge (max s u) τ with h2 | h2
    · refine ⟨max s u, hmax, ?_⟩
      rw [Real.dist_eq, abs_sub_lt_iff]
      constructor <;> linarith [hτ.2]
    exact ⟨τ, ⟨h1, h2⟩, by simpa using hδ⟩
  exact hsub (mem_thickening_iff.2 key)

lemma meas_exists_zero {Y K : Type*} [MeasurableSpace Y] [TopologicalSpace K] [CompactSpace K]
    [TopologicalSpace.SeparableSpace K] (f : Y → K → ℝ) (hc : ∀ y, Continuous (f y))
    (h0 : ∀ y k, 0 ≤ f y k) (hm : ∀ k, Measurable fun y => f y k) :
    MeasurableSet {y | ∃ k, f y k = 0} := by
  obtain ⟨D, hDc, hDd⟩ := TopologicalSpace.exists_countable_dense K
  have e : {y | ∃ k, f y k = 0} = ⋂ n : ℕ, ⋃ k ∈ D, {y | f y k < 1/((n:ℝ)+1)} := by
    ext y
    simp only [mem_setOf_eq, mem_iInter, mem_iUnion, exists_prop]
    constructor
    · rintro ⟨k, hk⟩ n
      have ho : IsOpen {k | f y k < 1/((n:ℝ)+1)} := isOpen_lt (hc y) continuous_const
      obtain ⟨d, hd1, hd2⟩ := hDd.inter_open_nonempty _ ho ⟨k, by
        show f y k < 1/((n:ℝ)+1)
        rw [hk]; positivity⟩
      exact ⟨d, hd2, hd1⟩
    · intro h
      obtain ⟨d, -, -⟩ := h 0
      obtain ⟨k, -, hk⟩ := isCompact_univ.exists_isMinOn ⟨d, mem_univ _⟩ (hc y).continuousOn
      refine ⟨k, le_antisymm (le_of_not_gt fun hpos => ?_) (h0 y k)⟩
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt hpos
      obtain ⟨d, -, hd⟩ := h n
      exact lt_irrefl _ (((hk (mem_univ d)).trans_lt hd).trans hn)
  rw [e]
  exact MeasurableSet.iInter fun n => MeasurableSet.biUnion hDc fun k _ =>
    measurableSet_lt (hm k) measurable_const

/-- The curve of a family of pieces depends measurably on the base point. -/
lemma meas_raw {Y : Type*} [MeasurableSpace Y] {c : Y → Curve} (hc : Measurable c) (j : ℤ)
    {p q s u : ℝ} (h : ∀ y, ∀ τ ∈ Icc p q, (c y).run τ ≠ pole) (hs : s ∈ Icc p q)
    (hu : u ∈ Icc p q) : Measurable fun y => Curve.ofRaw (raw (c y) j (h y) hs hu) := by
  letI : MetricSpace Sph := CurveBorel.sphMetric
  haveI : SecondCountableTopology Sph := CurveBorel.sph_secondCountable
  haveI : BorelSpace Sph := PathMeasurable.sph_borel
  letI : MeasurableSpace RawCurve := borel _
  haveI : BorelSpace RawCurve := ⟨rfl⟩
  refine CurveBorel.continuous_ofRaw.measurable.comp
    (ContinuousMap.measurable_iff_eval.2 fun w => ?_)
  exact OnePoint.continuous_coe.measurable.comp
    ((meas_pos hc (s+(u-s)*(w:ℝ))).add measurable_const)

lemma cont_raw {K : Type*} [TopologicalSpace K] {c : Curve} (j : ℤ) {p q : ℝ}
    (h : ∀ τ ∈ Icc p q, c.run τ ≠ pole) (s u : K → ℝ) (hsc : Continuous s) (huc : Continuous u)
    (hs : ∀ k, s k ∈ Icc p q) (hu : ∀ k, u k ∈ Icc p q) :
    Continuous fun k => Curve.ofRaw (raw c j h (hs k) (hu k)) := by
  refine CurveBorel.continuous_ofRaw.comp (ContinuousMap.continuous_of_continuous_uncurry _ ?_)
  show Continuous fun z : K × unitInterval =>
    pt (deck j (pos c (s z.1+(u z.1-s z.1)*(z.2:ℝ))))
  refine (good_cont j h).comp_continuous ?_ fun z => arg_mem (hs _) (hu _) z.2.2
  exact (hsc.comp continuous_fst).add (((huc.comp continuous_fst).sub (hsc.comp continuous_fst)).mul
    (continuous_subtype_val.comp continuous_snd))

section SharedMeas

variable {X : Type*} [MeasurableSpace X] {c d : X → Curve} (hc : Measurable c) (hd : Measurable d)
  (G : Set X) (hG : MeasurableSet G)
  (hGc : ∀ x ∈ G, Fin2 (c x) ∧ (c x).Simple) (hGd : ∀ x ∈ G, Fin2 (d x) ∧ (d x).Simple)

lemma meas_good {c : X → Curve} (hc : Measurable c) (p q : ℝ) :
    MeasurableSet {x | ∀ τ ∈ Icc p q, (c x).run τ ≠ pole} := by
  letI : MetricSpace Sph := CurveBorel.sphMetric
  haveI : SecondCountableTopology Sph := CurveBorel.sph_secondCountable
  haveI : BorelSpace Sph := PathMeasurable.sph_borel
  have h := meas_exists_zero (Y := X) (K := Icc p q) (fun x k => dist ((c x).run k) pole)
    (fun x => ((run_cont (c x)).comp continuous_subtype_val).dist continuous_const)
    (fun _ _ => dist_nonneg) (fun k => (meas_run hc _).dist measurable_const)
  have e : {x | ∀ τ ∈ Icc p q, (c x).run τ ≠ pole} =
      {x | ∃ k : Icc p q, dist ((c x).run k) pole = 0}ᶜ := by
    ext x
    simp [dist_eq_zero]
  rw [e]; exact h.compl

include hG

/-- Pieces of `c` away from infinity against the one junk curve. -/
lemma meas_junk {c : X → Curve} (hc : Measurable c) (j : ℤ) (strict : Bool) :
    MeasurableSet (G ∩ {x | ∃ s u : ℝ, (if strict then s < u else s ≠ u) ∧ ¬ Bad (c x) s u ∧
      lpiece (c x) j s u = J0}) := by
  set good : ℚ → ℚ → Set X := fun p q => G ∩ {x | ∀ τ ∈ Icc (p:ℝ) q, (c x).run τ ≠ pole}
    with hgood
  have hgm : ∀ p q, MeasurableSet (good p q) := fun p q => hG.inter (meas_good hc _ _)
  set K : ℚ → ℚ → ℕ → Set (ℝ × ℝ) := fun p q n => (Icc (p:ℝ) q ×ˢ Icc (p:ℝ) q) ∩
    {k | 1/((n:ℝ)+1) ≤ (if strict then k.2 - k.1 else |k.2 - k.1|)} with hK
  have hKc : ∀ p q n, IsCompact (K p q n) := fun p q n => by
    refine (isCompact_Icc.prod isCompact_Icc).inter_right (isClosed_le continuous_const ?_)
    cases strict <;> simp <;> fun_prop
  let E : ℚ → ℚ → ℕ → Set (good 0 0) := fun _ _ _ => ∅
  have e : G ∩ {x | ∃ s u : ℝ, (if strict then s < u else s ≠ u) ∧ ¬ Bad (c x) s u ∧
      lpiece (c x) j s u = J0} = ⋃ (p : ℚ) (q : ℚ) (n : ℕ),
      {x | x ∈ good p q ∧ ∃ k ∈ K p q n, lpiece (c x) j k.1 k.2 = J0} := by
    ext x
    simp only [mem_inter_iff, mem_setOf_eq, mem_iUnion]
    constructor
    · rintro ⟨hx, s, u, hsu, hb, he⟩
      obtain ⟨p, q, hpq, hs, hu⟩ := good_interval hb
      have hpos : 0 < (if strict then u - s else |u - s|) := by
        cases strict
        · simp at hsu ⊢
          exact sub_ne_zero.2 (Ne.symm hsu)
        · simpa using hsu
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt hpos
      exact ⟨p, q, n, ⟨hx, hpq⟩, (s, u), ⟨⟨hs, hu⟩, hn.le⟩, he⟩
    · rintro ⟨p, q, n, ⟨hx, hpq⟩, k, ⟨⟨hs, hu⟩, hn⟩, he⟩
      refine ⟨hx, k.1, k.2, ?_, fun ⟨τ, hτ, hp⟩ => hpq τ
        ((convex_Icc (p:ℝ) q).ordConnected.uIcc_subset hs hu hτ) hp, he⟩
      have hpos : (0:ℝ) < 1/((n:ℝ)+1) := by positivity
      have h := hpos.trans_le hn
      cases strict
      · simp at h ⊢
        exact fun e => h (by rw [e, sub_self])
      · simpa using h
  rw [e]
  refine MeasurableSet.iUnion fun p => MeasurableSet.iUnion fun q => MeasurableSet.iUnion fun n => ?_
  have : CompactSpace (K p q n) := isCompact_iff_compactSpace.1 (hKc p q n)
  have hg : ∀ y : good p q, ∀ τ ∈ Icc (p:ℝ) q, (c y).run τ ≠ pole := fun y => y.2.2
  have h := meas_exists_zero (Y := good p q) (K := K p q n)
    (fun y k => dist (Curve.ofRaw (raw (c y) j (hg y) k.2.1.1 k.2.1.2)) J0)
    (fun y => (cont_raw j (hg y) (fun k : K p q n => k.1.1) (fun k => k.1.2)
      (continuous_fst.comp continuous_subtype_val) (continuous_snd.comp continuous_subtype_val)
      (fun k => k.2.1.1) (fun k => k.2.1.2)).dist continuous_const)
    (fun _ _ => dist_nonneg)
    (fun k => (meas_raw (hc.comp measurable_subtype_coe) j hg k.2.1.1 k.2.1.2).dist
      measurable_const)
  have e2 : {x | x ∈ good p q ∧ ∃ k ∈ K p q n, lpiece (c x) j k.1 k.2 = J0} =
      Subtype.val '' {y : good p q | ∃ k : K p q n,
        dist (Curve.ofRaw (raw (c y) j (hg y) k.2.1.1 k.2.1.2)) J0 = 0} := by
    ext x
    constructor
    · rintro ⟨hx, k, hk, he⟩
      refine ⟨⟨x, hx⟩, ⟨⟨k, hk⟩, ?_⟩, rfl⟩
      rw [dist_eq_zero]
      exact (piece_good j hx.2 hk.1.1 hk.1.2).symm.trans he
    · rintro ⟨y, ⟨k, he⟩, rfl⟩
      refine ⟨y.2, k.1, k.2, ?_⟩
      rw [dist_eq_zero] at he
      exact (piece_good j (hg y) k.2.1.1 k.2.1.2).trans he
  rw [e2]
  exact (hgm p q).subtype_image h

include hc hd

/-- Pieces of `c` and of `d`, both away from infinity. -/
lemma meas_both (j k : ℤ) :
    MeasurableSet (G ∩ {x | ∃ s u t v : ℝ, s < u ∧ t ≠ v ∧ ¬ Bad (c x) s u ∧ ¬ Bad (d x) t v ∧
      lpiece (c x) j s u = lpiece (d x) k t v}) := by
  set good : ℚ → ℚ → ℚ → ℚ → Set X := fun p q p' q' =>
    G ∩ {x | ∀ τ ∈ Icc (p:ℝ) q, (c x).run τ ≠ pole} ∩
      {x | ∀ τ ∈ Icc (p':ℝ) q', (d x).run τ ≠ pole} with hgood
  have hgm : ∀ p q p' q', MeasurableSet (good p q p' q') := fun p q p' q' =>
    (hG.inter (meas_good hc _ _)).inter (meas_good hd _ _)
  set K : ℚ → ℚ → ℚ → ℚ → ℕ → Set ((ℝ × ℝ) × (ℝ × ℝ)) := fun p q p' q' n =>
    ((Icc (p:ℝ) q ×ˢ Icc (p:ℝ) q) ×ˢ (Icc (p':ℝ) q' ×ˢ Icc (p':ℝ) q')) ∩
      ({z | 1/((n:ℝ)+1) ≤ z.1.2 - z.1.1} ∩ {z | 1/((n:ℝ)+1) ≤ |z.2.2 - z.2.1|}) with hK
  have hKc : ∀ p q p' q' n, IsCompact (K p q p' q' n) := fun p q p' q' n => by
    refine ((isCompact_Icc.prod isCompact_Icc).prod (isCompact_Icc.prod isCompact_Icc)).inter_right
      ((isClosed_le continuous_const ?_).inter (isClosed_le continuous_const ?_))
    · fun_prop
    · fun_prop
  have e : G ∩ {x | ∃ s u t v : ℝ, s < u ∧ t ≠ v ∧ ¬ Bad (c x) s u ∧ ¬ Bad (d x) t v ∧
      lpiece (c x) j s u = lpiece (d x) k t v} =
      ⋃ (p : ℚ) (q : ℚ) (p' : ℚ) (q' : ℚ) (n : ℕ),
      {x | x ∈ good p q p' q' ∧ ∃ z ∈ K p q p' q' n,
        lpiece (c x) j z.1.1 z.1.2 = lpiece (d x) k z.2.1 z.2.2} := by
    ext x
    simp only [mem_inter_iff, mem_setOf_eq, mem_iUnion]
    constructor
    · rintro ⟨hx, s, u, t, v, hsu, htv, hb, hb', he⟩
      obtain ⟨p, q, hpq, hs, hu⟩ := good_interval hb
      obtain ⟨p', q', hpq', ht, hv⟩ := good_interval hb'
      have h1 : 0 < min (u - s) |v - t| :=
        lt_min (sub_pos.2 hsu) (abs_pos.2 (sub_ne_zero.2 (Ne.symm htv)))
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt h1
      exact ⟨p, q, p', q', n, ⟨⟨hx, hpq⟩, hpq'⟩, ((s, u), (t, v)),
        ⟨⟨⟨hs, hu⟩, ⟨ht, hv⟩⟩, hn.le.trans (min_le_left _ _), hn.le.trans (min_le_right _ _)⟩, he⟩
    · rintro ⟨p, q, p', q', n, ⟨⟨hx, hpq⟩, hpq'⟩, z, ⟨⟨⟨hs, hu⟩, ⟨ht, hv⟩⟩, hn1, hn2⟩, he⟩
      have hpos : (0:ℝ) < 1/((n:ℝ)+1) := by positivity
      refine ⟨hx, z.1.1, z.1.2, z.2.1, z.2.2, sub_pos.1 (hpos.trans_le hn1),
        fun e => ?_, fun ⟨τ, hτ, hp⟩ => hpq τ
          ((convex_Icc (p:ℝ) q).ordConnected.uIcc_subset hs hu hτ) hp,
        fun ⟨τ, hτ, hp⟩ => hpq' τ
          ((convex_Icc (p':ℝ) q').ordConnected.uIcc_subset ht hv hτ) hp, he⟩
      have h := hpos.trans_le hn2
      rw [e, sub_self, abs_zero] at h
      exact lt_irrefl _ h
  rw [e]
  refine MeasurableSet.iUnion fun p => MeasurableSet.iUnion fun q => MeasurableSet.iUnion fun p' =>
    MeasurableSet.iUnion fun q' => MeasurableSet.iUnion fun n => ?_
  have : CompactSpace (K p q p' q' n) := isCompact_iff_compactSpace.1 (hKc p q p' q' n)
  have hg : ∀ y : good p q p' q', ∀ τ ∈ Icc (p:ℝ) q, (c y).run τ ≠ pole := fun y => y.2.1.2
  have hg' : ∀ y : good p q p' q', ∀ τ ∈ Icc (p':ℝ) q', (d y).run τ ≠ pole := fun y => y.2.2
  have h := meas_exists_zero (Y := good p q p' q') (K := K p q p' q' n)
    (fun y z => dist (Curve.ofRaw (raw (c y) j (hg y) z.2.1.1.1 z.2.1.1.2))
      (Curve.ofRaw (raw (d y) k (hg' y) z.2.1.2.1 z.2.1.2.2)))
    (fun y => (cont_raw j (hg y) (fun z : K p q p' q' n => z.1.1.1) (fun z => z.1.1.2)
        (by fun_prop) (by fun_prop) (fun z => z.2.1.1.1) (fun z => z.2.1.1.2)).dist
      (cont_raw k (hg' y) (fun z : K p q p' q' n => z.1.2.1) (fun z => z.1.2.2)
        (by fun_prop) (by fun_prop) (fun z => z.2.1.2.1) (fun z => z.2.1.2.2)))
    (fun _ _ => dist_nonneg)
    (fun z => (meas_raw (hc.comp measurable_subtype_coe) j hg z.2.1.1.1 z.2.1.1.2).dist
      (meas_raw (hd.comp measurable_subtype_coe) k hg' z.2.1.2.1 z.2.1.2.2))
  have e2 : {x | x ∈ good p q p' q' ∧ ∃ z ∈ K p q p' q' n,
        lpiece (c x) j z.1.1 z.1.2 = lpiece (d x) k z.2.1 z.2.2} =
      Subtype.val '' {y : good p q p' q' | ∃ z : K p q p' q' n,
        dist (Curve.ofRaw (raw (c y) j (hg y) z.2.1.1.1 z.2.1.1.2))
          (Curve.ofRaw (raw (d y) k (hg' y) z.2.1.2.1 z.2.1.2.2)) = 0} := by
    ext x
    constructor
    · rintro ⟨hx, z, hz, he⟩
      refine ⟨⟨x, hx⟩, ⟨⟨z, hz⟩, ?_⟩, rfl⟩
      rw [dist_eq_zero]
      exact (piece_good j hx.1.2 hz.1.1.1 hz.1.1.2).symm.trans
        (he.trans (piece_good k hx.2 hz.1.2.1 hz.1.2.2))
    · rintro ⟨y, ⟨z, he⟩, rfl⟩
      refine ⟨y.2, z.1, z.2, ?_⟩
      rw [dist_eq_zero] at he
      exact (piece_good j (hg y) z.2.1.1.1 z.2.1.1.2).trans
        (he.trans (piece_good k (hg' y) z.2.1.2.1 z.2.1.2.2).symm)
  rw [e2]
  exact (hgm p q p' q').subtype_image h

include hGc hGd

lemma meas_shared (j k : ℤ) : MeasurableSet (G ∩ {x | Shared (c x) j (d x) k}) := by
  have e : G ∩ {x | Shared (c x) j (d x) k} =
      (G ∩ {x | ∃ s u t v : ℝ, s < u ∧ t ≠ v ∧ ¬ Bad (c x) s u ∧ ¬ Bad (d x) t v ∧
        lpiece (c x) j s u = lpiece (d x) k t v}) ∪
      ({x | pole ∈ (c x).trace} ∩ (G ∩ {x | ∃ t v : ℝ, (if false then t < v else t ≠ v) ∧
        ¬ Bad (d x) t v ∧ lpiece (d x) k t v = J0})) ∪
      ({x | pole ∈ (d x).trace} ∩ (G ∩ {x | ∃ s u : ℝ, (if true then s < u else s ≠ u) ∧
        ¬ Bad (c x) s u ∧ lpiece (c x) j s u = J0})) ∪
      (G ∩ {x | pole ∈ (c x).trace} ∩ {x | pole ∈ (d x).trace}) := by
    ext x
    simp only [mem_union, mem_inter_iff, mem_setOf_eq, Bool.false_eq_true, ite_false, ite_true]
    by_cases hx : x ∈ G
    swap
    · simp [hx]
    obtain ⟨hcf, hcs⟩ := hGc x hx
    obtain ⟨hdf, hds⟩ := hGd x hx
    simp only [hx, true_and]
    have tr : ∀ {a : Curve}, Fin2 a → ∀ {s u}, Bad a s u → pole ∈ a.trace :=
      fun ha _ _ ⟨_, _, h⟩ => pole_trace ha h
    have wit : ∀ {a : Curve}, Fin2 a → pole ∈ a.trace → ∃ s u : ℝ, s < u ∧ Bad a s u := by
      rintro a - ⟨τ, -, h⟩
      exact ⟨τ, τ+1, lt_add_one τ, τ, left_mem_uIcc, h⟩
    constructor
    · rintro ⟨s, u, t, v, hsu, htv, he⟩
      by_cases h1 : Bad (c x) s u <;> by_cases h2 : Bad (d x) t v
      · exact Or.inr ⟨tr hcf h1, tr hdf h2⟩
      · exact Or.inl (Or.inl (Or.inr ⟨tr hcf h1, t, v, htv, h2,
          he.symm.trans (piece_bad hcf hcs j hsu.ne h1)⟩))
      · exact Or.inl (Or.inr ⟨tr hdf h2, s, u, hsu, h1,
          he.trans (piece_bad hdf hds k htv h2)⟩)
      · exact Or.inl (Or.inl (Or.inl ⟨s, u, t, v, hsu, htv, h1, h2, he⟩))
    · rintro (((⟨s, u, t, v, hsu, htv, -, -, he⟩ | ⟨hp, t, v, htv, -, he⟩) |
        ⟨hp, s, u, hsu, -, he⟩) | ⟨hp, hq⟩)
      · exact ⟨s, u, t, v, hsu, htv, he⟩
      · obtain ⟨s, u, hsu, hb⟩ := wit hcf hp
        exact ⟨s, u, t, v, hsu, htv, (piece_bad hcf hcs j hsu.ne hb).trans he.symm⟩
      · obtain ⟨t, v, htv, hb⟩ := wit hdf hp
        exact ⟨s, u, t, v, hsu, htv.ne, he.trans (piece_bad hdf hds k htv.ne hb).symm⟩
      · obtain ⟨s, u, hsu, hb⟩ := wit hcf hp
        obtain ⟨t, v, htv, hb'⟩ := wit hdf hq
        exact ⟨s, u, t, v, hsu, htv.ne,
          (piece_bad hcf hcs j hsu.ne hb).trans (piece_bad hdf hds k htv.ne hb').symm⟩
  rw [e]
  exact (((meas_both hc hd G hG j k).union
    ((meas_poleTrace hc).inter (meas_junk G hG hd k false))).union
    ((meas_poleTrace hd).inter (meas_junk G hG hc j true))).union
    ((hG.inter (meas_poleTrace hc)).inter (meas_poleTrace hd))

end SharedMeas

/-! #### 5. Conditions on one curve -/

lemma meas_hit {X : Type*} [MeasurableSpace X] {c : X → Curve} (hc : Measurable c) (a b : ℝ)
    {S : Set Sph} (hS : IsClosed S) : MeasurableSet {x | ∃ t ∈ Icc a b, (c x).run t ∈ S} := by
  letI : MetricSpace Sph := CurveBorel.sphMetric
  haveI : SecondCountableTopology Sph := CurveBorel.sph_secondCountable
  haveI : BorelSpace Sph := PathMeasurable.sph_borel
  rcases S.eq_empty_or_nonempty with rfl | hne
  · simp
  have h := meas_exists_zero (Y := X) (K := Icc a b) (fun x k => infDist ((c x).run k) S)
    (fun x => (continuous_infDist_pt S).comp ((run_cont (c x)).comp continuous_subtype_val))
    (fun _ _ => infDist_nonneg)
    (fun k => (continuous_infDist_pt S).measurable.comp (meas_run hc _))
  have e : {x | ∃ t ∈ Icc a b, (c x).run t ∈ S} =
      {x | ∃ k : Icc a b, infDist ((c x).run k) S = 0} := by
    ext x
    constructor
    · rintro ⟨t, ht, h⟩
      exact ⟨⟨t, ht⟩, infDist_zero_of_mem h⟩
    · rintro ⟨k, hk⟩
      exact ⟨k, k.2, (hS.mem_iff_infDist_zero hne).2 hk⟩
  rw [e]; exact h

lemma meas_within {X : Type*} [MeasurableSpace X] {c : X → Curve} (hc : Measurable c)
    {S : Set Sph} (hS : IsClosed S) : MeasurableSet {x | (c x).trace ⊆ S} := by
  have e : {x | (c x).trace ⊆ S} = {x | ∃ t ∈ Icc (0:ℝ) 1, (c x).run t ∈ interior Sᶜ}ᶜ := by
    ext x
    simp only [mem_compl_iff, mem_setOf_eq, hS.isOpen_compl.interior_eq, not_exists, not_and,
      not_not]
    exact ⟨fun h t ht => h ⟨t, ht, rfl⟩, fun h _ ⟨t, ht, e⟩ => e ▸ h t ht⟩
  rw [e]
  refine MeasurableSet.compl ?_
  have e2 : {x | ∃ t ∈ Icc (0:ℝ) 1, (c x).run t ∈ interior Sᶜ} =
      ⋃ r : ℚ, ⋃ _ : (r:ℝ) ∈ Icc (0:ℝ) 1, {x | (c x).run r ∈ Sᶜ} := by
    rw [hS.isOpen_compl.interior_eq]
    ext x
    simp only [mem_setOf_eq, mem_iUnion, exists_prop]
    constructor
    · rintro ⟨t, ht, h⟩
      have ho : IsOpen ((c x).run ⁻¹' Sᶜ) := hS.isOpen_compl.preimage (run_cont _)
      have h1 : t ∈ closure (Ioo (0:ℝ) 1) := by rwa [closure_Ioo (zero_ne_one' ℝ)]
      obtain ⟨y, hy1, hy2⟩ := mem_closure_iff.1 h1 _ ho h
      obtain ⟨r, hr⟩ := (Rat.denseRange_cast (𝕜 := ℝ)).exists_mem_open (ho.inter isOpen_Ioo)
        ⟨y, hy1, hy2⟩
      exact ⟨r, Ioo_subset_Icc_self hr.2, hr.1⟩
    · rintro ⟨r, hr, h⟩
      exact ⟨r, hr, h⟩
  rw [e2]
  letI : MetricSpace Sph := CurveBorel.sphMetric
  haveI : BorelSpace Sph := PathMeasurable.sph_borel
  exact MeasurableSet.iUnion fun r => MeasurableSet.iUnion fun _ =>
    meas_run hc r hS.isOpen_compl.measurableSet

/-! #### 6. The disk lift of a marked cut (proof of igx-s1, team/s1 `Lib/N78_DiskLift`) -/

section Lift

variable (I : AnnularCut)

lemma isOpen_openStrip : IsOpen I.openStrip := isOpen_Ioo.preimage Complex.continuous_re

lemma convex_openStrip : Convex ℝ I.openStrip :=
  (convex_Ioo 0 I.modulus).linear_preimage Complex.reLm

lemma exp_sub_mem_ring {w : ℂ} (hw : w ∈ I.openStrip) :
    Complex.exp (w - (I.modulus : ℂ)) ∈ AnnularCut.ring I.modulus := by
  show Real.exp (-I.modulus) < ‖_‖ ∧ ‖_‖ < 1
  rw [Complex.norm_exp, Complex.sub_re, Complex.ofReal_re]
  constructor
  · rw [Real.exp_lt_exp]
    linarith [hw.1]
  · rw [← Real.exp_zero, Real.exp_lt_exp]
    linarith [hw.2]

lemma pole_notMem_region (h : I.marked) : pole ∉ I.outer.region := by
  intro hp
  have h1 : pole ∈ I.outer.paths.1.trace := ⟨1, right_mem_Icc.2 zero_le_one, h.1.1⟩
  exact connectedComponentIn_subset _ _ hp (Or.inl h1)

lemma zero_mem_fill (h : I.marked) : pt 0 ∈ I.fill := by
  obtain ⟨e, he, hs, -⟩ := h.2.2.2.2.2.2.2.1
  have h0 : pt 0 ∈ I.stub.trace := by
    obtain ⟨f, h1, h2⟩ := N23_1.prefix_trace_raw he I.time
    rw [hs, h1, N4_7Dim.trace_ofRaw, h2]
    exact mem_image_of_mem _ (mem_insert _ _)
  intro h1
  exact connectedComponentIn_subset _ _ h1 h0

lemma diskLog_diff (h : I.marked) :
    DifferentiableOn ℂ I.diskLog I.openStrip ∧ ∀ w ∈ I.openStrip, I.diskLog w ≠ 0 := by
  have hg := h.1
  have hfill := h.2.1
  have hmap := h.2.2.2.2.1
  obtain ⟨-, -, h0, hext, -⟩ := hg
  have hp := pole_notMem_region I h
  set c := I.outer.diskChart with hc
  set F := localCoord c with hF
  have hcb : BijOn c disc I.outer.region := hext.1.2.2.1
  have hcp : ∀ z ∈ ball (0:ℂ) 1, c (pt z) ≠ pole := fun z hz e =>
    hp (e ▸ hcb.mapsTo (mem_image_of_mem _ hz))
  have hFd : DifferentiableOn ℂ F (ball 0 1) := fun z hz =>
    (hext.1.2.2.2.2 z (mem_image_of_mem _ hz) (hcp z hz)).differentiableWithinAt
  have hFpt : ∀ z ∈ ball (0:ℂ) 1, pt (F z) = c (pt z) := fun z hz => pt_value (hcp z hz)
  have hFi : InjOn F (ball 0 1) := fun a ha b hb e => by
    have h1 : c (pt a) = c (pt b) := by rw [← hFpt a ha, ← hFpt b hb, e]
    exact OnePoint.coe_injective (hcb.injOn (mem_image_of_mem _ ha) (mem_image_of_mem _ hb) h1)
  have hn : (ball (0:ℂ) 1).Nontrivial :=
    (infinite_of_mem_nhds 0 (isOpen_ball.mem_nhds (mem_ball_self one_pos))).nontrivial
  have hopen : IsOpen (F '' ball 0 1) := by
    rcases (hFd.analyticOnNhd isOpen_ball).is_constant_or_isOpen (convex_ball (0:ℂ) 1).isPreconnected with
      ⟨w, hw⟩ | h
    · obtain ⟨a, ha, b, hb, hab⟩ := hn
      exact absurd (hFi ha hb ((hw a ha).trans (hw b hb).symm)) hab
    · exact h _ Subset.rfl isOpen_ball
  have hinv := And.intro hopen (N11_1FinGeo.inv_diff isOpen_ball hFd hFi)
  have hR : ∀ w ∈ I.openStrip, I.logPoint w ∈ I.region := fun w hw =>
    hmap.1.2.2.1.mapsTo (mem_image_of_mem _ (exp_sub_mem_ring I hw))
  have hRp : ∀ w ∈ I.openStrip, I.logPoint w ≠ pole := fun w hw e =>
    hp (e ▸ (hR w hw).1)
  have hpre : ∀ w ∈ I.openStrip, ∃ z ∈ ball (0:ℂ) 1, c (pt z) = I.logPoint w ∧
      F z = value (I.logPoint w) := fun w hw => by
    obtain ⟨x, ⟨z, hz, rfl⟩, e⟩ := hcb.surjOn (hR w hw).1
    exact ⟨z, hz, e, congrArg value e⟩
  have hlog : ∀ w ∈ I.openStrip, I.diskLog w ∈ ball (0:ℂ) 1 ∧
      c (pt (I.diskLog w)) = I.logPoint w ∧
      I.diskLog w = invFunOn F (ball 0 1) (value (I.logPoint w)) := by
    intro w hw
    obtain ⟨z, hz, e1, e2⟩ := hpre w hw
    have h1 : ∃ x, x ∈ disc ∧ c x = pt (value (I.logPoint w)) :=
      ⟨pt z, mem_image_of_mem _ hz, by rw [pt_value (hRp w hw), e1]⟩
    have h2 := Classical.epsilon_spec h1
    obtain ⟨u, hu, e3⟩ := h2.1
    have h4 : I.diskLog w = u := by
      show value (InverseOn c disc (pt (value (I.logPoint w)))) = u
      unfold InverseOn
      rw [← e3]
      rfl
    have h5 : c (pt u) = I.logPoint w := by
      rw [e3]
      exact h2.2.trans (pt_value (hRp w hw))
    rw [h4]
    refine ⟨hu, h5, ?_⟩
    have h6 : F u = value (I.logPoint w) := congrArg value h5
    rw [← h6, hFi.leftInvOn_invFunOn hu]
  constructor
  · intro w hw
    have h1 : DifferentiableAt ℂ (fun w => value (I.logPoint w)) w := by
      have h2 : DifferentiableAt ℂ (localCoord I.map) (Complex.exp (w - (I.modulus : ℂ))) :=
        hmap.1.2.2.2.2 _ (mem_image_of_mem _ (exp_sub_mem_ring I hw)) (hRp w hw)
      exact h2.comp w ((differentiableAt_id.sub_const _).cexp)
    have h3 : DifferentiableAt ℂ (invFunOn F (ball 0 1)) (value (I.logPoint w)) := by
      obtain ⟨z, hz, -, e2⟩ := hpre w hw
      rw [← e2]
      exact hinv.2.differentiableAt (hinv.1.mem_nhds (mem_image_of_mem _ hz))
    refine ((h3.comp w h1).congr_of_eventuallyEq ?_).differentiableWithinAt
    filter_upwards [(isOpen_openStrip I).mem_nhds hw] with v hv
    exact (hlog v hv).2.2
  · intro w hw e
    have h1 := (hlog w hw).2.1
    rw [e, h0] at h1
    refine (hR w hw).2 (h1 ▸ zero_mem_fill I h)

lemma const_of_exp_eq_one {V : Set ℂ} (hV : IsOpen V) (hVc : IsPreconnected V) {φ : ℂ → ℂ}
    (hc : ContinuousOn φ V) (h1 : ∀ z ∈ V, Complex.exp (φ z) = 1) {x y : ℂ} (hx : x ∈ V)
    (hy : y ∈ V) : φ x = φ y := by
  have : PreconnectedSpace V := isPreconnected_iff_preconnectedSpace.1 hVc
  have hl : IsLocallyConstant (V.restrict φ) := by
    refine (IsLocallyConstant.iff_eventually_eq _).2 fun a => ?_
    have h2 : ∀ᶠ b in 𝓝 a, ‖V.restrict φ b - V.restrict φ a‖ < 1 := by
      have h3 := (continuousOn_iff_continuous_restrict.1 hc).tendsto a
      exact (Metric.tendsto_nhds.1 h3 1 one_pos).mono fun b hb => by rwa [← dist_eq_norm]
    refine h2.mono fun b hb => ?_
    obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.1
      (show Complex.exp (φ b - φ a) = 1 by rw [Complex.exp_sub, h1 _ b.2, h1 _ a.2, div_one])
    have h4 : n = 0 := by
      have h5 : ‖(n:ℂ) * (2 * (Real.pi:ℂ) * Complex.I)‖ < 1 := by rwa [← hn]
      rw [norm_mul, norm_mul, norm_mul, Complex.norm_I, mul_one, Complex.norm_intCast,
        Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_ofNat] at h5
      have h6 : |(n:ℝ)| < 1 := by
        nlinarith [abs_nonneg (n:ℝ), Real.pi_gt_three]
      exact Int.abs_lt_one_iff.1 (by exact_mod_cast h6)
    rw [h4, Int.cast_zero, zero_mul, sub_eq_zero] at hn
    exact hn
  exact hl.apply_eq_of_preconnectedSpace ⟨x, hx⟩ ⟨y, hy⟩

lemma exists_holo_log {U : Set ℂ} (hU : IsOpen U) (hUc : Convex ℝ U) (hUn : U.Nonempty)
    {g : ℂ → ℂ} (hg : DifferentiableOn ℂ g U) (hn : ∀ z ∈ U, g z ≠ 0) :
    ∃ L : ℂ → ℂ, DifferentiableOn ℂ L U ∧ ∀ z ∈ U, Complex.exp (L z) = g z := by
  have : ContractibleSpace U := hUc.contractibleSpace hUn
  have : LocallyPathConnectedSpace U := hU.locallyPathConnectedSpace
  obtain ⟨a0, ha0⟩ := hUn
  let F : C(U, {z : ℂ // z ≠ 0}) := ⟨fun t => ⟨g t, hn t t.2⟩,
    (continuousOn_iff_continuous_restrict.1 hg.continuousOn).subtype_mk _⟩
  have h₀ : (⟨Complex.exp (Complex.log (g a0)), Complex.exp_ne_zero _⟩ : {z : ℂ // z ≠ 0})
      = F ⟨a0, ha0⟩ := Subtype.ext (Complex.exp_log (hn a0 ha0))
  obtain ⟨G, ⟨-, hG⟩, -⟩ := Complex.isCoveringMap_exp.existsUnique_continuousMap_lifts F
    ⟨a0, ha0⟩ (Complex.log (g a0)) h₀
  classical
  set L : ℂ → ℂ := fun z => if hz : z ∈ U then G ⟨z, hz⟩ else 0 with hL
  have hLe : ∀ z ∈ U, Complex.exp (L z) = g z := fun z hz => by
    have h1 := congrArg Subtype.val (congrFun hG ⟨z, hz⟩)
    change Complex.exp (G ⟨z, hz⟩) = g z at h1
    simpa only [hL, dif_pos hz] using h1
  have hLc : ContinuousOn L U := by
    rw [continuousOn_iff_continuous_restrict]
    change Continuous fun z : U => L z
    have : (fun z : U => L z) = G := by
      funext z
      simp only [hL, dif_pos z.2, Subtype.coe_eta]
    rw [this]
    exact G.continuous
  refine ⟨L, fun w hw => ?_, hLe⟩
  have hLw : ContinuousAt L w := hLc.continuousAt (hU.mem_nhds hw)
  have hgw : DifferentiableAt ℂ g w := hg.differentiableAt (hU.mem_nhds hw)
  have h1 : DifferentiableAt ℂ (fun z => L w + Complex.log (g z / g w)) w := by
    refine (DifferentiableAt.clog (hgw.div_const _) ?_).const_add _
    rw [div_self (hn w hw)]
    exact Complex.one_mem_slitPlane
  refine (h1.congr_of_eventuallyEq ?_).differentiableWithinAt
  have h2 : ∀ᶠ z in 𝓝 w, ‖L z - L w‖ < 1 :=
    (Metric.tendsto_nhds.1 hLw 1 one_pos).mono fun z hz => by rwa [← dist_eq_norm]
  filter_upwards [h2, hU.mem_nhds hw] with z hz hzU
  have h3 := abs_lt.1 ((Complex.abs_im_le_norm (L z - L w)).trans_lt hz)
  have h4 : Complex.log (Complex.exp (L z - L w)) = L z - L w :=
    Complex.log_exp (by linarith [h3.1, Real.pi_gt_three]) (by linarith [h3.2, Real.pi_gt_three])
  rw [Complex.exp_sub, hLe z hzU, hLe w hw] at h4
  rw [h4]; ring

lemma nonempty_openStrip (h : I.marked) : I.openStrip.Nonempty := by
  have hm : 0 < I.modulus := h.2.2.2.1
  refine ⟨((I.modulus/2 : ℝ) : ℂ), ?_⟩
  show (((I.modulus/2 : ℝ) : ℂ)).re ∈ Ioo 0 I.modulus
  rw [Complex.ofReal_re]
  exact ⟨by linarith, by linarith⟩

theorem exists_diskLift (h : I.marked) : ∃ ζ : ℂ → ℂ, DifferentiableOn ℂ ζ I.openStrip ∧
    (∀ w ∈ I.openStrip, Complex.exp (ζ w) = I.diskLog w) ∧
    Tendsto ζ (𝓝[I.openStrip] (I.modulus : ℂ)) (𝓝 0) := by
  obtain ⟨hd, hn⟩ := diskLog_diff I h
  obtain ⟨L, hLd, hLe⟩ := exists_holo_log (isOpen_openStrip I) (convex_openStrip I)
    (nonempty_openStrip I h) hd hn
  have h1 : Tendsto I.diskLog (𝓝[I.openStrip] (I.modulus : ℂ)) (𝓝 1) := h.2.2.2.2.2.2.2.2.1
  have h2 : ∀ᶠ w in 𝓝[I.openStrip] (I.modulus : ℂ), I.diskLog w ∈ Complex.slitPlane :=
    h1 (Complex.isOpen_slitPlane.mem_nhds Complex.one_mem_slitPlane)
  obtain ⟨δ, hδ, hsub⟩ := Metric.mem_nhdsWithin_iff.1 h2
  set V := ball (I.modulus : ℂ) δ ∩ I.openStrip with hV
  have hVo : IsOpen V := isOpen_ball.inter (isOpen_openStrip I)
  have hVc : IsPreconnected V :=
    ((convex_ball _ _).inter (convex_openStrip I)).isPreconnected
  have hVn : V.Nonempty := by
    have hm : 0 < I.modulus := h.2.2.2.1
    set t := min (δ/2) (I.modulus/2) with ht
    have ht0 : 0 < t := lt_min (by linarith) (by linarith)
    have htδ : t < δ := (min_le_left _ _).trans_lt (by linarith)
    have htm : t < I.modulus := (min_le_right _ _).trans_lt (by linarith)
    refine ⟨((I.modulus - t : ℝ) : ℂ), ?_, ?_⟩
    · rw [mem_ball, dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real,
        sub_sub_cancel_left, norm_neg, Real.norm_of_nonneg ht0.le]
      exact htδ
    · show (((I.modulus - t : ℝ) : ℂ)).re ∈ Ioo 0 I.modulus
      rw [Complex.ofReal_re]
      exact ⟨by linarith, by linarith⟩
  obtain ⟨v, hv⟩ := hVn
  set φ := fun w => L w - Complex.log (I.diskLog w) with hφ
  have hφc : ContinuousOn φ V := by
    refine (hLd.continuousOn.mono inter_subset_right).sub ?_
    refine ContinuousOn.clog (hd.continuousOn.mono inter_subset_right) fun w hw => hsub hw
  have hφ1 : ∀ w ∈ V, Complex.exp (φ w) = 1 := fun w hw => by
    rw [hφ]
    simp only
    rw [Complex.exp_sub, hLe w hw.2, Complex.exp_log (hn w hw.2), div_self (hn w hw.2)]
  set k := φ v with hk
  have hek : Complex.exp k = 1 := hφ1 v hv
  refine ⟨fun w => L w - k, hLd.sub_const _, fun w hw => ?_, ?_⟩
  · rw [Complex.exp_sub, hek, div_one, hLe w hw]
  · have h3 : Tendsto (fun w => Complex.log (I.diskLog w)) (𝓝[I.openStrip] (I.modulus : ℂ))
        (𝓝 0) := by
      have h4 := h1.clog Complex.one_mem_slitPlane
      rwa [Complex.log_one] at h4
    refine h3.congr' ?_
    have h5 : V ∈ 𝓝[I.openStrip] (I.modulus : ℂ) :=
      inter_mem (mem_nhdsWithin_of_mem_nhds (ball_mem_nhds _ hδ)) self_mem_nhdsWithin
    filter_upwards [h5] with w hw
    have h6 := const_of_exp_eq_one hVo hVc hφc hφ1 hw hv
    rw [← hk] at h6
    rw [← h6, hφ]
    ring

lemma diskLift_diff (h : I.marked) : DifferentiableOn ℂ I.diskLift I.openStrip :=
  (Classical.epsilon_spec (p := fun ζ : ℂ → ℂ => DifferentiableOn ℂ ζ I.openStrip ∧
    (∀ w ∈ I.openStrip, Complex.exp (ζ w) = I.diskLog w) ∧
    Tendsto ζ (𝓝[I.openStrip] (I.modulus : ℂ)) (𝓝 0)) (exists_diskLift I h)).1

/-- The edge angle of a marked cut is a Borel function of the height. -/
theorem meas_edgeAngle (h : I.marked) : Measurable I.edgeAngle := by
  have hm : 0 < I.modulus := h.2.2.2.1
  obtain ⟨D, hDc, hDd⟩ := TopologicalSpace.exists_countable_dense I.openStrip
  have : Countable D := hDc.to_subtype
  have hc := (diskLift_diff I h).continuousOn
  set ι : D → ℂ := fun w => ((w : I.openStrip) : ℂ) with hι
  set l : Filter D := comap ι (𝓝 (I.modulus : ℂ)) with hl
  set f : D → ℝ → ℂ := fun w y => I.diskLift (ι w + y*Complex.I) with hf
  have shift : ∀ (w : ℂ) (y : ℝ), w ∈ I.openStrip → w + y*Complex.I ∈ I.openStrip :=
    fun w y hw => by
      show (w + y*Complex.I).re ∈ Ioo 0 I.modulus
      have e : (w + y*Complex.I).re = w.re := by simp
      rw [e]; exact hw
  have hfm : ∀ w, StronglyMeasurable (f w) := fun w => by
    have h1 : Continuous fun y : ℝ => ι w + y*Complex.I := by fun_prop
    exact (hc.comp_continuous h1 fun y => shift _ y (w : I.openStrip).2).stronglyMeasurable
  have hmcl : (I.modulus : ℂ) ∈ closure I.openStrip := by
    have h1 : I.openStrip = Complex.re ⁻¹' Ioo 0 I.modulus := rfl
    rw [h1, Complex.closure_preimage_re, closure_Ioo hm.ne]
    exact ⟨by simpa using hm.le, by simp⟩
  have hne : l.NeBot := by
    refine comap_neBot fun t ht => ?_
    obtain ⟨V, hV, hVo, hmV⟩ := _root_.mem_nhds_iff.1 ht
    obtain ⟨w, hwV, hwS⟩ := mem_closure_iff.1 hmcl V hVo hmV
    obtain ⟨d, hdV, hdD⟩ := hDd.inter_open_nonempty (Subtype.val ⁻¹' V)
      (hVo.preimage continuous_subtype_val) ⟨⟨w, hwS⟩, hwV⟩
    exact ⟨⟨d, hdD⟩, hV hdV⟩
  have key : ∀ y : ℝ, limUnder (𝓝[I.openStrip] ((I.modulus : ℂ)+y*Complex.I)) I.diskLift =
      limUnder l (fun w => f w y) := by
    intro y
    set z : ℂ := (I.modulus : ℂ)+y*Complex.I with hz
    have hzcl : z ∈ closure I.openStrip := by
      have h1 : I.openStrip = Complex.re ⁻¹' Ioo 0 I.modulus := rfl
      rw [h1, Complex.closure_preimage_re, closure_Ioo hm.ne]
      have e : z.re = I.modulus := by simp [hz]
      show z.re ∈ Icc 0 I.modulus
      rw [e]; exact ⟨hm.le, le_rfl⟩
    have : (𝓝[I.openStrip] z).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hzcl
    have htr : Tendsto (fun w => ι w + y*Complex.I) l (𝓝[I.openStrip] z) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun w => shift _ y (w : I.openStrip).2⟩
      exact (tendsto_comap).add_const _
    have iff : ∀ L, Tendsto I.diskLift (𝓝[I.openStrip] z) (𝓝 L) ↔
        Tendsto (fun w => f w y) l (𝓝 L) := by
      intro L
      refine ⟨fun h => h.comp htr, fun h => ?_⟩
      refine (closed_nhds_basis L).tendsto_right_iff.2 fun V hV => ?_
      have h1 := h hV.1
      rw [mem_map, hl, mem_comap] at h1
      obtain ⟨t, ht, hsub⟩ := h1
      obtain ⟨U, hU, hUo, hmU⟩ := _root_.mem_nhds_iff.1 ht
      have hW : (fun w : ℂ => w - y*Complex.I) ⁻¹' U ∈ 𝓝 z := by
        refine (hUo.preimage (by fun_prop)).mem_nhds ?_
        show z - y*Complex.I ∈ U
        rw [hz, add_sub_cancel_right]; exact hmU
      filter_upwards [mem_nhdsWithin_of_mem_nhds (interior_mem_nhds.2 hW), self_mem_nhdsWithin]
        with w hw hwS
      have hw' : w ∈ (fun w : ℂ => w - y*Complex.I) ⁻¹' U := interior_subset hw
      have hws : w - y*Complex.I ∈ I.openStrip := by
        have h2 := shift w (-y) hwS
        rwa [Complex.ofReal_neg, neg_mul, ← sub_eq_add_neg] at h2
      -- `w` is a limit of points of the dense set, shifted back by `y`
      have hcl : w - y*Complex.I ∈ closure (ι '' {d : D | ι d ∈ U}) := by
        refine mem_closure_iff.2 fun O hO hwO => ?_
        obtain ⟨d, hd1, hd2⟩ := hDd.inter_open_nonempty (Subtype.val ⁻¹' (O ∩ U))
          ((hO.inter hUo).preimage continuous_subtype_val) ⟨⟨_, hws⟩, hwO, hw'⟩
        exact ⟨ι ⟨d, hd2⟩, hd1.1, ⟨d, hd2⟩, hd1.2, rfl⟩
      have hcont : ContinuousAt (fun v => I.diskLift (v + y*Complex.I)) (w - y*Complex.I) := by
        have h3 : ContinuousAt I.diskLift (w - y*Complex.I + y*Complex.I) := by
          rw [sub_add_cancel]
          exact hc.continuousAt ((isOpen_openStrip I).mem_nhds hwS)
        exact h3.comp (f := fun v : ℂ => v + y*Complex.I) (by fun_prop)
      have h4 := mem_closure_image hcont hcl
      rw [sub_add_cancel] at h4
      refine closure_minimal ?_ hV.2 h4
      rintro _ ⟨_, ⟨d, hd, rfl⟩, rfl⟩
      exact hsub (hU hd)
    by_cases hex : ∃ L, Tendsto I.diskLift (𝓝[I.openStrip] z) (𝓝 L)
    · obtain ⟨L, hL⟩ := hex
      rw [hL.limUnder_eq, ((iff L).1 hL).limUnder_eq]
    · have hex' : ¬ ∃ L, Tendsto (fun w => f w y) l (𝓝 L) := fun ⟨L, hL⟩ => hex ⟨L, (iff L).2 hL⟩
      have e1 : ∀ {β γ : Type} (F : Filter β) (g : β → ℂ) (F' : Filter γ) (g' : γ → ℂ),
          ¬ (∃ L, Tendsto g F (𝓝 L)) → ¬ (∃ L, Tendsto g' F' (𝓝 L)) →
            limUnder F g = limUnder F' g' := by
        intro β γ F g F' g' hg hg'
        have h0 : (fun x => map g F ≤ 𝓝 x) = fun x => map g' F' ≤ 𝓝 x :=
          funext fun x => propext ⟨fun h => (hg ⟨x, h⟩).elim, fun h => (hg' ⟨x, h⟩).elim⟩
        show Classical.epsilon (fun x => map g F ≤ 𝓝 x) =
          Classical.epsilon (fun x => map g' F' ≤ 𝓝 x)
        rw [h0]
      exact e1 _ _ _ _ hex hex'
  have e2 : I.edgeAngle = fun y => (limUnder l (fun w => f w y)).im :=
    funext fun y => congrArg Complex.im (key y)
  rw [e2]
  have : l.IsCountablyGenerated := by rw [hl]; infer_instance
  exact Complex.measurable_im.comp (StronglyMeasurable.limUnder hfm).measurable

end Lift

/-! #### 7. The crossing event -/

lemma crossingBorel (I : AnnularCut) (hI : I.marked) :
    MeasurableSet {x : DirectedPair | I.crossing x} := by
  have c1 : Measurable (Prod.fst : DirectedPair → Curve) := measurable_fst
  have c2 : Measurable (Prod.snd : DirectedPair → Curve) := measurable_snd
  letI : MetricSpace Sph := CurveBorel.sphMetric
  haveI : BorelSpace (OnePoint ℂ) := PathMeasurable.sph_borel
  have emb : MeasurableEmbedding pt := OnePoint.isOpenEmbedding_coe.measurableEmbedding
  have hEc : ∀ n : ℕ, IsClosed (pt '' ({z : ℂ | z.re = I.modulus} ∩ {z | |z.im| ≤ n})) := by
    intro n
    have h1 : IsCompact ({z : ℂ | z.re = I.modulus} ∩ {z | |z.im| ≤ (n:ℝ)}) := by
      refine (isCompact_closedBall (0:ℂ) (|I.modulus| + n)).of_isClosed_subset
        ((isClosed_eq Complex.continuous_re continuous_const).inter
          (isClosed_le (Complex.continuous_im.abs) continuous_const)) ?_
      rintro z ⟨h1, h2⟩
      rw [mem_closedBall_zero_iff]
      refine (Complex.norm_le_abs_re_add_abs_im z).trans ?_
      rw [h1]
      exact add_le_add le_rfl h2
    exact (h1.image OnePoint.continuous_coe).isClosed
  have hEu : I.oneEdge = ⋃ n : ℕ, pt '' ({z : ℂ | z.re = I.modulus} ∩ {z | |z.im| ≤ n}) := by
    rw [← image_iUnion, ← inter_iUnion]
    have h1 : (⋃ n : ℕ, {z : ℂ | |z.im| ≤ (n:ℝ)}) = univ :=
      eq_univ_of_forall fun z => mem_iUnion.2 (exists_nat_ge |z.im|)
    rw [h1, inter_univ]
    rfl
  have hEm : MeasurableSet I.oneEdge :=
    emb.measurableSet_image.2 (isClosed_eq Complex.continuous_re continuous_const).measurableSet
  -- conditions on one of the two curves
  have one : ∀ (c : DirectedPair → Curve), Measurable c → ∀ p : Sph,
      MeasurableSet {x | (c x).Simple ∧ (c x).start = p ∧ (c x).finish ∈ I.oneEdge ∧
        (c x).trace ⊆ closure I.strip ∧ (c x).firstTime I.oneEdge = 1 ∧
        ∀ j : ℤ, ∀ e : Bool, pt (deck j (value (I.start e))) ∉ (c x).openTrace} := by
    intro c hc p
    refine (hc N15_6P.measurableSet_simple).inter
      (((N1_1.measurable_start.comp hc) (measurableSet_singleton p)).inter
        (((N1_1.measurable_finish.comp hc) hEm).inter
          ((meas_within hc isClosed_closure).inter (MeasurableSet.inter ?_ ?_))))
    · have e : {x | (c x).firstTime I.oneEdge = 1} =
          ⋂ (n : ℕ) (m : ℕ), {x | ∃ t ∈ Icc (0:ℝ) (1 - 1/((m:ℝ)+1)),
            (c x).run t ∈ pt '' ({z : ℂ | z.re = I.modulus} ∩ {z | |z.im| ≤ n})}ᶜ := by
        ext x
        simp only [mem_setOf_eq, mem_iInter, mem_compl_iff, not_exists, not_and]
        unfold Curve.firstTime
        have hb : BddBelow (insert 1 {t | t ∈ unitInterval ∧ (c x).run t ∈ I.oneEdge}) :=
          ⟨0, by
            rintro t (rfl | ⟨ht, -⟩)
            exacts [zero_le_one, ht.1]⟩
        constructor
        · intro h n m t ht hm
          have h1 : (0:ℝ) < 1/((m:ℝ)+1) := by positivity
          have h2 : t ∈ insert 1 {t | t ∈ unitInterval ∧ (c x).run t ∈ I.oneEdge} :=
            Or.inr ⟨⟨ht.1, by linarith [ht.2]⟩, hEu ▸ mem_iUnion.2 ⟨n, hm⟩⟩
          have h3 := csInf_le hb h2
          rw [h] at h3
          linarith [ht.2]
        · intro h
          refine le_antisymm (csInf_le hb (mem_insert _ _)) (le_csInf ⟨1, mem_insert _ _⟩ ?_)
          rintro t (rfl | ⟨ht, hm⟩)
          · exact le_rfl
          refine le_of_not_gt fun h1 => ?_
          rw [hEu, mem_iUnion] at hm
          obtain ⟨n, hn⟩ := hm
          obtain ⟨m, hm'⟩ := exists_nat_one_div_lt (sub_pos.2 h1)
          exact h n m t ⟨ht.1, by linarith⟩ hn
      exact (congrArg MeasurableSet e).mpr (MeasurableSet.iInter fun n => MeasurableSet.iInter fun m =>
        (meas_hit hc _ _ (hEc n)).compl)
    · have e : {x | ∀ j : ℤ, ∀ e : Bool, pt (deck j (value (I.start e))) ∉ (c x).openTrace} =
          ⋂ (j : ℤ) (e : Bool) (m : ℕ), {x | ∃ t ∈ Icc (1/((m:ℝ)+1)) (1 - 1/((m:ℝ)+1)),
            (c x).run t ∈ ({pt (deck j (value (I.start e)))} : Set Sph)}ᶜ := by
        ext x
        simp only [mem_setOf_eq, mem_iInter, mem_compl_iff, mem_singleton_iff, not_exists, not_and]
        refine forall_congr' fun j => forall_congr' fun e => ?_
        constructor
        · intro h m t ht he
          have h1 : (0:ℝ) < 1/((m:ℝ)+1) := by positivity
          exact h ⟨t, ⟨h1.trans_le ht.1, by linarith [ht.2]⟩, he⟩
        · rintro h ⟨t, ht, he⟩
          obtain ⟨m, hm⟩ := exists_nat_one_div_lt (lt_min ht.1 (sub_pos.2 ht.2))
          exact h m t ⟨(hm.trans_le (min_le_left _ _)).le,
            by linarith [min_le_right t (1-t)]⟩ he
      exact (congrArg MeasurableSet e).mpr (MeasurableSet.iInter fun j => MeasurableSet.iInter fun e =>
        MeasurableSet.iInter fun m => (meas_hit hc _ _ isClosed_singleton).compl)
  set G : Set DirectedPair := {x | ∀ s : Bool, let B := if s then x.2 else x.1
    B.Simple ∧ B.start = I.start s ∧ B.finish ∈ I.oneEdge ∧
      B.trace ⊆ closure I.strip ∧ B.firstTime I.oneEdge = 1 ∧
      ∀ j : ℤ, ∀ e : Bool, pt (deck j (value (I.start e))) ∉ B.openTrace} with hGdef
  have hG : MeasurableSet G := by
    have e : G = {x | x.1.Simple ∧ x.1.start = I.start false ∧ x.1.finish ∈ I.oneEdge ∧
          x.1.trace ⊆ closure I.strip ∧ x.1.firstTime I.oneEdge = 1 ∧
          ∀ j : ℤ, ∀ e : Bool, pt (deck j (value (I.start e))) ∉ x.1.openTrace} ∩
        {x | x.2.Simple ∧ x.2.start = I.start true ∧ x.2.finish ∈ I.oneEdge ∧
          x.2.trace ⊆ closure I.strip ∧ x.2.firstTime I.oneEdge = 1 ∧
          ∀ j : ℤ, ∀ e : Bool, pt (deck j (value (I.start e))) ∉ x.2.openTrace} := by
      ext x
      exact ⟨fun h => ⟨h false, h true⟩, fun h s => by cases s; exacts [h.1, h.2]⟩
    rw [e]
    exact (one _ c1 _).inter (one _ c2 _)
  have hfin : ∀ b : Curve, b.finish ∈ I.oneEdge → ∀ p : ℂ, b.start = pt p → Fin2 b := by
    intro b hb p hp
    refine ⟨hp ▸ OnePoint.coe_ne_infty _, ?_⟩
    obtain ⟨z, -, e⟩ := hb
    exact e ▸ OnePoint.coe_ne_infty _
  have hG1 : ∀ x ∈ G, Fin2 x.1 ∧ x.1.Simple := fun x hx =>
    ⟨hfin _ (hx false).2.2.1 _ (hx false).2.1, (hx false).1⟩
  have hG2 : ∀ x ∈ G, Fin2 x.2 ∧ x.2.Simple := fun x hx =>
    ⟨hfin _ (hx true).2.2.1 _ (hx true).2.1, (hx true).1⟩
  -- the forbidden segment of the left edge
  set T : Set Sph := pt '' (fun y : ℝ => y*Complex.I) '' Icc (I.force-fullTurn) I.force with hT
  have hdisj : MeasurableSet (G ∩ {x | Disjoint (x.1.trace \ {x.1.start}) T}) := by
    letI : MetricSpace Sph := CurveBorel.sphMetric
    have hTc : IsClosed T := by
      have h1 : IsCompact T := by
        rw [hT]
        first
          | exact (isCompact_Icc.image (by fun_prop)).image OnePoint.continuous_coe
          | exact isCompact_Icc.image (OnePoint.continuous_coe.comp (by fun_prop))
      exact h1.isClosed
    set p0 := I.start false with hp0
    have e : G ∩ {x | Disjoint (x.1.trace \ {x.1.start}) T} =
        G ∩ ⋂ n : ℕ, {x | ∃ t ∈ Icc (0:ℝ) 1, x.1.run t ∈ T ∩ {y | 1/((n:ℝ)+1) ≤ dist y p0}}ᶜ := by
      ext x
      refine and_congr_right fun hx => ?_
      have hs : x.1.start = p0 := (hx false).2.1
      simp only [mem_setOf_eq, mem_iInter, mem_compl_iff, not_exists, not_and, hs]
      constructor
      · intro h n t ht hm
        refine disjoint_left.1 h ⟨⟨t, ht, rfl⟩, fun he => ?_⟩ hm.1
        have h1 : 1/((n:ℝ)+1) ≤ dist (x.1.run t) p0 := hm.2
        rw [mem_singleton_iff.1 he, dist_self] at h1
        exact absurd h1 (not_le.2 (by positivity))
      · intro h
        refine disjoint_left.2 ?_
        rintro y ⟨⟨t, ht, rfl⟩, hne⟩ hm
        obtain ⟨n, hn⟩ := exists_nat_one_div_lt (dist_pos.2 (show x.1.run t ≠ p0 from hne))
        exact h n t ht ⟨hm, hn.le⟩
    rw [e]
    exact hG.inter (MeasurableSet.iInter fun n => (meas_hit c1 _ _
      (hTc.inter (isClosed_le continuous_const (continuous_id.dist continuous_const)))).compl)
  -- the ordering of the lifts
  set ea : ℤ → Option ℚ → DirectedPair → ℂ := fun j => tpts Prod.fst j with hea
  set eb : ℤ → Option ℚ → DirectedPair → ℂ := fun j => tpts Prod.snd j with heb
  have ma : ∀ j i, Measurable (ea j i) := fun j i => meas_tpts c1 j i
  have mb : ∀ j i, Measurable (eb j i) := fun j i => meas_tpts c2 j i
  have low : ∀ (e e' : Option ℚ → DirectedPair → ℂ), (∀ i, Measurable (e i)) →
      (∀ i, Measurable (e' i)) → MeasurableSet {x |
        tail (F e x) (-1) ⊆ tail (F e' x) (-1) ∧ tail (F e' x) 1 ⊆ tail (F e x) 1 ∧
        F e x ⊆ closure (tail (F e' x) (-1)) ∧ F e' x ⊆ closure (tail (F e x) 1)} := by
    intro e e' he he'
    exact (meas_incl he he' (-1)).inter ((meas_incl he' he 1).inter
      ((meas_range_closure he' he (-1)).inter (meas_range_closure he he' 1)))
  have lower_eq : ∀ (a b : Passage),
      a.lower b ↔ (tail (range a.pos) (-1) ⊆ tail (range b.pos) (-1) ∧
        tail (range b.pos) 1 ⊆ tail (range a.pos) 1 ∧
        range a.pos ⊆ closure (tail (range b.pos) (-1)) ∧
        range b.pos ⊆ closure (tail (range a.pos) 1)) := by
    intro a b
    have up : ∀ a : Passage, a.above = tail (range a.pos) 1 := fun a => by
      ext z
      show (∀ᶠ y : ℝ in atTop, z ∈ connectedComponentIn (range a.pos)ᶜ (y*Complex.I)) ↔
        ∀ᶠ t : ℝ in atTop, z ∈ connectedComponentIn (range a.pos)ᶜ (((1*t : ℝ) : ℂ)*Complex.I)
      simp only [one_mul]
    have dn : ∀ a : Passage, a.below = tail (range a.pos) (-1) := fun a => by
      ext z
      show (∀ᶠ y : ℝ in atBot, z ∈ connectedComponentIn (range a.pos)ᶜ (y*Complex.I)) ↔
        ∀ᶠ t : ℝ in atTop, z ∈ connectedComponentIn (range a.pos)ᶜ (((-1*t : ℝ) : ℂ)*Complex.I)
      rw [← map_neg_atTop, eventually_map]
      simp only [neg_one_mul]
    unfold Passage.lower
    rw [up, up, dn, dn]
  set a : DirectedPair → Passage := fun x => I.extendedLine x.1 with ha
  set b : DirectedPair → Passage := fun x => I.extendedLine x.2 with hb
  have hFa : ∀ x ∈ G, ∀ j, F (ea j) x = range ((a x).translate j).pos := fun x hx j =>
    F_tpts Prod.fst j x (hG1 x hx).1
  have hFb : ∀ x ∈ G, ∀ j, F (eb j) x = range ((b x).translate j).pos := fun x hx j =>
    F_tpts Prod.snd j x (hG2 x hx).1
  have shab : ∀ x j k, ((a x).translate j).sharedAny ((b x).translate k) ↔ Shared x.1 j x.2 k := by
    intro x j k
    constructor
    · rintro ⟨s, -, u, -, t, -, v, -, h1, h2, h3⟩
      exact ⟨s, u, t, v, h1, h2, h3⟩
    · rintro ⟨s, u, t, v, h1, h2, h3⟩
      exact ⟨s, mem_univ _, u, mem_univ _, t, mem_univ _, v, mem_univ _, h1, h2, h3⟩
  have shba : ∀ x j k, ((b x).translate j).sharedAny ((a x).translate k) ↔ Shared x.2 j x.1 k := by
    intro x j k
    constructor
    · rintro ⟨s, -, u, -, t, -, v, -, h1, h2, h3⟩
      exact ⟨s, u, t, v, h1, h2, h3⟩
    · rintro ⟨s, u, t, v, h1, h2, h3⟩
      exact ⟨s, mem_univ _, u, mem_univ _, t, mem_univ _, v, mem_univ _, h1, h2, h3⟩
  have hord : MeasurableSet (G ∩ {x | ∀ j : ℤ,
      ((a x).translate j).lower ((b x).translate j) ∧
      ((b x).translate j).lower ((a x).translate (j+1)) ∧
      ¬ ((a x).translate j).sharedAny ((b x).translate j) ∧
      ¬ ((b x).translate j).sharedAny ((a x).translate (j+1))}) := by
    have e : G ∩ {x | ∀ j : ℤ,
          ((a x).translate j).lower ((b x).translate j) ∧
          ((b x).translate j).lower ((a x).translate (j+1)) ∧
          ¬ ((a x).translate j).sharedAny ((b x).translate j) ∧
          ¬ ((b x).translate j).sharedAny ((a x).translate (j+1))} =
        G ∩ ⋂ j : ℤ,
          ({x | tail (F (ea j) x) (-1) ⊆ tail (F (eb j) x) (-1) ∧
              tail (F (eb j) x) 1 ⊆ tail (F (ea j) x) 1 ∧
              F (ea j) x ⊆ closure (tail (F (eb j) x) (-1)) ∧
              F (eb j) x ⊆ closure (tail (F (ea j) x) 1)} ∩
            {x | tail (F (eb j) x) (-1) ⊆ tail (F (ea (j+1)) x) (-1) ∧
              tail (F (ea (j+1)) x) 1 ⊆ tail (F (eb j) x) 1 ∧
              F (eb j) x ⊆ closure (tail (F (ea (j+1)) x) (-1)) ∧
              F (ea (j+1)) x ⊆ closure (tail (F (eb j) x) 1)} ∩
            (G ∩ {x | Shared x.1 j x.2 j})ᶜ ∩ (G ∩ {x | Shared x.2 j x.1 (j+1)})ᶜ) := by
      ext x
      refine and_congr_right fun hx => ?_
      simp only [mem_setOf_eq, mem_iInter, mem_inter_iff, mem_compl_iff]
      refine forall_congr' fun j => ?_
      rw [lower_eq, lower_eq, shab, shba, hFa x hx, hFb x hx, hFa x hx]
      simp only [hx, true_and, and_assoc]
    rw [e]
    exact hG.inter (MeasurableSet.iInter fun j =>
      (((low _ _ (ma j) (mb j)).inter (low _ _ (mb j) (ma (j+1)))).inter
        (meas_shared c1 c2 G hG hG1 hG2 j j).compl).inter
        (meas_shared c2 c1 G hG hG2 hG1 j (j+1)).compl)
  -- the places of landing
  have hrec : ∀ s : Bool, MeasurableSet (I.receive s) := by
    intro s
    have h1 : Measurable fun z : Sph => I.edgeAngle (value z).im - fullTurn*I.outer.offsets s :=
      ((meas_edgeAngle I hI).comp (Complex.measurable_im.comp N1_1.measurable_value)).sub
        measurable_const
    exact hEm.inter (h1 (show MeasurableSet (I.outer.receivers s) from measurableSet_Ioo))
  have final : {x : DirectedPair | I.crossing x} =
      (G ∩ {x | Disjoint (x.1.trace \ {x.1.start}) T}) ∩
      (G ∩ {x | ∀ j : ℤ,
        ((a x).translate j).lower ((b x).translate j) ∧
        ((b x).translate j).lower ((a x).translate (j+1)) ∧
        ¬ ((a x).translate j).sharedAny ((b x).translate j) ∧
        ¬ ((b x).translate j).sharedAny ((a x).translate (j+1))}) ∩
      (Prod.fst ⁻¹' (Curve.finish ⁻¹' I.receive false)) ∩
      (Prod.snd ⁻¹' (Curve.finish ⁻¹' I.receive true)) := by
    ext x
    constructor
    · rintro ⟨⟨h1, h2, h3⟩, h4, h5⟩
      exact ⟨⟨⟨⟨h1, h2⟩, h1, h3⟩, h4⟩, h5⟩
    · rintro ⟨⟨⟨⟨h1, h2⟩, -, h3⟩, h4⟩, h5⟩
      exact ⟨⟨h1, h2, h3⟩, h4, h5⟩
  rw [final]
  exact ((hdisj.inter hord).inter (c1 (N1_1.measurable_finish (hrec false)))).inter
    (c2 (N1_1.measurable_finish (hrec true)))

end IGBlueprint.CrossBorel

end CrossingEvent


section SelSupplier3
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.SelSupplier3
open IGBlueprint IGBlueprint.AnnularCut

/- x2: `selectedTransitions` from the texts of BlockQ2. The texts of BlockQ2 are hypotheses (the `example`s check that each is the
text). Four facts are lemmas not proved here
(`GoodBorel`, `CrossingBorel`, `GaussianProb`, `GrowthBorel`). -/


def T791 : Prop := ∀ (p : PairParameters) (I : AnnularCut), p.good → I.marked → I.separated → I.outer.matched p →
    I.twoGraphs p (I.experiment p) ∧
      (∀ A, I.twoGraphs p A → A =ᵐ[I.gaussian p] I.experiment p) ∧
      0 < I.successProbability p ∧
      I.twoRules p (I.selected p) ∧
      (∀ R, I.twoRules p R → R = I.selected p) ∧
      (∀ R : Measure OuterTrial, OuterTrial.observationKernel p R →
        Given (normalize (R.restrict {x | x.test = true})) OuterTrial.data OuterTrial.crossing
          (fun J => J.selected p)) ∧
      AnnularCut.growthMeasurable p ∧
      ∀ s ∈ Ioo 0 I.modulus, I.grows p s (I.unselectedGrowth p s) ∧ I.restarts p s ∧ I.growsAlong p s

example : T791 := fun p I hp hI hs hm => n79_1 p I hp hI hs hm

def T801 : Prop := ∀ (p : PairParameters), p.good → ∀ (M : OuterObservation), M.good → M.matched p →
    (∃ c s₀, 0 < c ∧ ∀ I : AnnularCut, I.marked → I.outer = M → s₀ ≤ I.modulus →
      let K := pt ⁻¹' I.fill
      let U := win (pt ⁻¹' M.region)
      |I.modulus+I.time-Real.log I.radius| ≤ c*Real.exp I.time ∧
      Metric.diam ((localCoord (InverseOn M.diskChart disc)) '' K) ≤ 8*Real.exp (-I.modulus) ∧
      ENNReal.ofReal I.modulus =
        sInf {v | ∃ ν : Measure ℂ, IsProbabilityMeasure ν ∧ ν Kᶜ = 0 ∧ v = greenEnergy U ν}) ∧
    (∀ (C : ℝ → AnnularCut) (a b : ℝ),
      (∀ t ∈ Icc a b, (C t).marked ∧ (C t).time = t ∧ (C t).outer = M) →
      (∀ t u, t ∈ Icc a b → u ∈ Icc a b → t < u → (C t).stub.StrictPrefix (C u).stub) →
      annClockLaw M C a b ∧
        ∀ E ⊆ Icc a b, volume E = 0 → volume ((fun t => (C t).modulus) '' E) = 0) ∧
    ∀ I : AnnularCut, I.marked → I.separated → I.outer = M →
      ∀ᵐ s ∂(volume.restrict (Ioo 0 I.modulus)),
        ∀ᵐ h ∂I.gaussian p,
          let J := I.unselectedGrowth p s h
          J.separated ∧ J.stub.finish ∉ I.fill ∧
            ∀ A, I.lineBefore p h false A → ((A.map (I.logPoint ∘ value)).times J.stub.finish).encard ≤ 1

example : T801 := fun p hp M hM hm => n80_1 p hp M hM hm

/-! ## Four lemmas not proved here -/

/-- The marked cuts with matched outer data form a Borel set. -/
def GoodBorel (p : PairParameters) : Prop := MeasurableSet {J : AnnularCut | J.marked ∧ J.outer.matched p}

/-- The weak form: for countably many finite measures, one Borel set of marked matched cuts that holds almost all
of them. -/
def GoodBorelAE (p : PairParameters) : Prop :=
  ∀ μ : ℕ → Measure AnnularCut, (∀ n, IsFiniteMeasure (μ n)) → ∃ G : Set AnnularCut, MeasurableSet G ∧
    G ⊆ {J | J.marked ∧ J.outer.matched p} ∧ ∀ n, ∀ᵐ J ∂(μ n), J.marked → J.outer.matched p → J ∈ G

/-- The crossing pairs of one cut form a Borel set. -/
def CrossingBorel : Prop := ∀ I : AnnularCut, I.marked → MeasurableSet {x : DirectedPair | I.crossing x}

/-- The Gaussian law of a marked cut is a probability (the free field of its window exists). -/
def GaussianProb (p : PairParameters) : Prop := ∀ I : AnnularCut, I.marked → IsProbabilityMeasure (I.gaussian p)

/-- The cut of modulus `s` is a Borel function of (data cut, crossing), and on successful trials of (observation,
paths). On paper: two lines before the outer edge are nested, and a growth cut is determined by (cut, path, level). -/
def GrowthBorel (p : PairParameters) : Prop :=
  ∃ (Ψ : ℝ → AnnularCut × DirectedPair → AnnularCut)
    (cutAt : ℝ → OuterObservation × DirectedPair → AnnularCut),
    (∀ s, Measurable (Ψ s)) ∧ (∀ s, Measurable (cutAt s)) ∧
    (∀ I : AnnularCut, I.marked → I.stubMark → I.separated → I.outer.matched p → ∀ s ∈ Ioo 0 I.modulus,
      ∀ (A : DirectedPair) (J : AnnularCut), I.crossing A → I.growthCut A.1 s J → J = Ψ s (I, A)) ∧
    ∀ x : OuterTrial, x.success → ∀ s ∈ Ioo 0 x.data.modulus,
      Ψ s (x.data, x.crossing) = cutAt s (x.observation, x.full)

/-! ## Measurability of the retained data and the trials -/

def RetainedMeas : Prop := ∀ (p : PairParameters), p.good → ∀ (P : Measure DirectedPair), OrderedResampling p P →
    ∀ s t : ℝ, AEMeasurable (fun x : DirectedPair => retainedPair x.1 s t) P

def DeepTrials (p : PairParameters) (ν : Measure (OuterObservation × DirectedPair)) : Prop :=
  IsProbabilityMeasure ν ∧ ∀ L : ℝ, ∃ R : Measure OuterTrial, IsFiniteMeasure R ∧
    OuterTrial.observationKernel p R ∧ (∀ᵐ x ∂ R, x.test = true → L < x.data.modulus) ∧
    (normalize (R.restrict {x | x.test = true})).map (fun x => (x.observation, x.full)) = ν

theorem trial_tuple : Measurable (fun T : OuterTrial =>
    (T.observation,T.data,T.auxiliary,T.crossing,T.full,T.field,T.test)) :=
  comap_measurable _

theorem test_set : MeasurableSet {x : OuterTrial | x.test = true} :=
  trial_tuple.snd.snd.snd.snd.snd.snd (measurableSet_singleton true)

def Disint (ν : Measure (OuterObservation × DirectedPair))
    (κ : OuterObservation → Measure DirectedPair) : Prop :=
  (∀ M, IsProbabilityMeasure (κ M)) ∧ Measurable κ ∧
    ν = Measure.bind (ν.map Prod.fst) (fun M => (κ M).map (Prod.mk M))

theorem disint (ν : Measure (OuterObservation × DirectedPair)) [IsProbabilityMeasure ν] :
    ∃ κ, Disint ν κ := by
  refine ⟨fun M => ν.condKernel M, fun M => inferInstance, ν.condKernel.measurable, ?_⟩
  have hm : Measurable fun M : OuterObservation => (ν.condKernel M).map (Prod.mk M) := by
    refine Measure.measurable_of_measurable_coe _ fun A hA => ?_
    simp only [Measure.map_apply measurable_prodMk_left hA]
    exact Kernel.measurable_kernel_prodMk_left hA
  ext A hA
  rw [Measure.bind_apply hA hm.aemeasurable]
  simp only [Measure.map_apply measurable_prodMk_left hA]
  conv_lhs => rw [← ν.disintegrate ν.condKernel]
  rw [Measure.compProd_apply hA]
  rfl

theorem outer_tuple : Measurable (fun M : OuterObservation =>
    (M.paths,M.receiverEnds,M.jumps,M.offsets,M.seeds,M.spots)) := comap_measurable _

theorem cut_tuple : Measurable (fun I : AnnularCut =>
    (I.outer,I.stub,I.time,I.modulus,I.driver,I.force)) := comap_measurable _

theorem marks_eq {γ : Type} [MeasurableSpace γ] {a b : γ → Marks} (ha : Measurable a) (hb : Measurable b) :
    MeasurableSet {z | a z = b z} := by
  set g := fun o : Option (ℝ × ℝ) => (o.isSome, o.getD 0) with hg
  have hgm : Measurable g := fun t ht => by
    set A := (fun x : ℝ × ℝ => (true, x)) ⁻¹' t with hA
    have hAm : MeasurableSet A := (measurable_const.prodMk measurable_id : Measurable fun x : ℝ × ℝ => (true, x)) ht
    have h1 : MeasurableSet (some '' A : Set (Option (ℝ × ℝ))) :=
      MeasurableSpace.measurableSet_generateFrom (mem_insert_of_mem _ ⟨A, hAm, rfl⟩)
    have h0 : MeasurableSet ({none} : Set (Option (ℝ × ℝ))) :=
      MeasurableSpace.measurableSet_generateFrom (mem_insert _ _)
    have h2 : MeasurableSet {o : Option (ℝ × ℝ) | o = none ∧ ((false, 0) : Bool × ℝ × ℝ) ∈ t} := by
      by_cases h : ((false, 0) : Bool × ℝ × ℝ) ∈ t
      · have : {o : Option (ℝ × ℝ) | o = none ∧ ((false, 0) : Bool × ℝ × ℝ) ∈ t} = {none} := by
          ext o; simp [h]
        rw [this]; exact h0
      · have : {o : Option (ℝ × ℝ) | o = none ∧ ((false, 0) : Bool × ℝ × ℝ) ∈ t} = ∅ := by
          ext o; simp [h]
        rw [this]; exact MeasurableSet.empty
    have e : g ⁻¹' t = some '' A ∪ {o | o = none ∧ ((false, 0) : Bool × ℝ × ℝ) ∈ t} := by
      ext (_ | x) <;> simp [hg, hA]
    rw [e]
    exact h1.union h2
  have hn : ∀ i : ℕ, Measurable fun l : Marks => l[i]? := fun i =>
    (measurable_pi_apply i).comp (comap_measurable fun l : Marks => fun i : ℕ => l[i]?)
  have hinj : Function.Injective g := by
    rintro (_ | x) (_ | y) h <;> simp_all [hg]
  have e : {z | a z = b z} = ⋂ i : ℕ, {z | g ((a z)[i]?) = g ((b z)[i]?)} := by
    ext z
    simp only [mem_setOf_eq, mem_iInter, hinj.eq_iff]
    exact ⟨fun h i => by rw [h], List.ext_getElem?⟩
  rw [e]
  exact MeasurableSet.iInter fun i =>
    measurableSet_eq_fun (hgm.comp ((hn i).comp ha)) (hgm.comp ((hn i).comp hb))

theorem outer_diag : MeasurableSet {z : OuterObservation × OuterObservation | z.1 = z.2} := by
  have e : {z : OuterObservation × OuterObservation | z.1 = z.2} =
      {z | z.1.paths = z.2.paths} ∩ {z | z.1.receiverEnds = z.2.receiverEnds} ∩ {z | z.1.jumps = z.2.jumps} ∩
      {z | z.1.offsets = z.2.offsets} ∩ {z | z.1.seeds = z.2.seeds} ∩ {z | z.1.spots = z.2.spots} := by
    ext ⟨⟨a,b,c,d,e,f⟩, ⟨a',b',c',d',e',f'⟩⟩
    simp only [mem_setOf_eq, mem_inter_iff, OuterObservation.mk.injEq]
    tauto
  rw [e]
  have h1 : Measurable fun z : OuterObservation × OuterObservation =>
      (z.1.paths,z.1.receiverEnds,z.1.jumps,z.1.offsets,z.1.seeds,z.1.spots) :=
    outer_tuple.comp measurable_fst
  have h2 : Measurable fun z : OuterObservation × OuterObservation =>
      (z.2.paths,z.2.receiverEnds,z.2.jumps,z.2.offsets,z.2.seeds,z.2.spots) :=
    outer_tuple.comp measurable_snd
  refine ((((((?_ : MeasurableSet _).inter ?_).inter ?_).inter ?_).inter ?_).inter ?_)
  · exact measurableSet_eq_fun h1.fst h2.fst
  · exact measurableSet_eq_fun h1.snd.fst h2.snd.fst
  · exact marks_eq h1.snd.snd.fst h2.snd.snd.fst
  · exact measurableSet_eq_fun h1.snd.snd.snd.fst h2.snd.snd.snd.fst
  · exact measurableSet_eq_fun h1.snd.snd.snd.snd.fst h2.snd.snd.snd.snd.fst
  · exact measurableSet_eq_fun h1.snd.snd.snd.snd.snd h2.snd.snd.snd.snd.snd

instance {α : Type} [MeasurableSpace α] [MeasurableSpace.CountablyGenerated α] :
    MeasurableSpace.CountablyGenerated (Option α) := by
  obtain ⟨b, hb, hgen⟩ := MeasurableSpace.CountablyGenerated.isCountablyGenerated (α := α)
  refine ⟨⟨insert {none} ((fun A : Set α => some '' A) '' b), (hb.image _).insert _, le_antisymm ?_ ?_⟩⟩
  · set m' : MeasurableSpace (Option α) :=
      MeasurableSpace.generateFrom (insert {none} ((fun A : Set α => some '' A) '' b)) with hm'
    have hn : MeasurableSet[m'] {none} := MeasurableSpace.measurableSet_generateFrom (mem_insert _ _)
    refine MeasurableSpace.generateFrom_le ?_
    rintro B (rfl | ⟨A, hA, rfl⟩)
    · exact hn
    let n : MeasurableSpace α :=
      { MeasurableSet' := fun A => MeasurableSet[m'] (some '' A)
        measurableSet_empty := by
          rw [image_empty]; exact @MeasurableSet.empty _ m'
        measurableSet_compl := fun A hA => by
          have e : (some '' Aᶜ : Set (Option α)) = ({none} ∪ some '' A)ᶜ := by ext (_ | x) <;> simp
          rw [e]; exact (hn.union hA).compl
        measurableSet_iUnion := fun f hf => by
          rw [image_iUnion]; exact MeasurableSet.iUnion hf }
    have h1 : MeasurableSpace.generateFrom b ≤ n := MeasurableSpace.generateFrom_le fun A hA =>
      MeasurableSpace.measurableSet_generateFrom (mem_insert_of_mem _ ⟨A, hA, rfl⟩)
    have h2 := hgen.le.trans h1
    exact h2 A hA
  · refine MeasurableSpace.generateFrom_mono (insert_subset_insert ?_)
    rintro B ⟨A, hA, rfl⟩
    exact ⟨A, hgen.ge _ (MeasurableSpace.measurableSet_generateFrom hA), rfl⟩

instance {ι α : Type} [Countable ι] [MeasurableSpace α] [MeasurableSpace.CountablyGenerated α] :
    MeasurableSpace.CountablyGenerated (ι → α) := by
  refine ⟨⟨⋃ i : ι, (fun A => (fun f : ι → α => f i) ⁻¹' A) '' MeasurableSpace.countableGeneratingSet α,
    countable_iUnion fun i => MeasurableSpace.countable_countableGeneratingSet.image _, ?_⟩⟩
  rw [← MeasurableSpace.iSup_generateFrom]
  refine iSup_congr fun i => ?_
  change MeasurableSpace.comap (fun f : ι → α => f i) ‹MeasurableSpace α› = _
  conv_lhs => rw [← MeasurableSpace.generateFrom_countableGeneratingSet (α := α)]
  rw [MeasurableSpace.comap_generateFrom]

instance {α : Type} [MeasurableSpace α] [MeasurableSpace.CountablyGenerated α] :
    MeasurableSpace.CountablyGenerated (List α) :=
  MeasurableSpace.CountablyGenerated.comap _

instance : MeasurableSpace.CountablyGenerated (Curve) := inferInstance
instance : MeasurableSpace.CountablyGenerated (DirectedPair) := inferInstance
instance : MeasurableSpace.CountablyGenerated (Bool → ℝ × ℝ) := inferInstance
instance : MeasurableSpace.CountablyGenerated (Marks) := inferInstance
instance : MeasurableSpace.CountablyGenerated (Bool → ℤ) := inferInstance
instance : MeasurableSpace.CountablyGenerated (Bool → ℂ) := inferInstance
instance : MeasurableSpace.CountablyGenerated (Bool → ℂ × ℝ) := inferInstance

instance : MeasurableSpace.CountablyGenerated OuterObservation :=
  MeasurableSpace.CountablyGenerated.comap _

instance : MeasurableSpace.CountablyGenerated AnnularCut :=
  MeasurableSpace.CountablyGenerated.comap _

theorem meas_outer : Measurable (fun I : AnnularCut => I.outer) := cut_tuple.fst

theorem meas_modulus : Measurable (fun I : AnnularCut => I.modulus) := cut_tuple.snd.snd.snd.fst

theorem meas_separated : MeasurableSet {J : AnnularCut | J.separated} :=
  (cut_tuple.snd.snd.snd.snd.snd.sub cut_tuple.snd.snd.snd.snd.fst) measurableSet_Ioo

theorem meas_outer_eq (M : OuterObservation) : MeasurableSet {O : OuterObservation | O = M} :=
  (measurable_id.prodMk (measurable_const : Measurable fun _ : OuterObservation => M)) outer_diag

/-! ## A conditional kernel as a kernel -/

theorem given_kernel {Ω X Y : Type} [MeasurableSpace Ω] [MeasurableSpace X] [MeasurableSpace Y] [Nonempty Y]
    {P : Measure Ω} [IsFiniteMeasure P] {F : Ω → X} {G : Ω → Y} {K : X → Measure Y} (h : Given P F G K) :
    ∃ κ : Kernel X Y, IsMarkovKernel κ ∧ (∀ᵐ x ∂P.map F, κ x = K x) ∧
      (P.map F) ⊗ₘ κ = P.map (fun ω => (F ω, G ω)) := by
  obtain ⟨hF, hG, hK, hp, heq⟩ := h
  have y0 : Y := Classical.arbitrary Y
  set L := hK.mk K with hLd
  have hL : Measurable L := hK.measurable_mk
  set E := {x : X | L x univ = 1} with hEd
  have hE : MeasurableSet E :=
    ((Measure.measurable_coe MeasurableSet.univ).comp hL) (measurableSet_singleton 1)
  let κ : Kernel X Y := ⟨E.piecewise L (fun _ => Measure.dirac y0), Measurable.piecewise hE hL measurable_const⟩
  have hM : IsMarkovKernel κ := by
    refine ⟨fun x => ⟨?_⟩⟩
    change (E.piecewise L (fun _ => Measure.dirac y0) x) univ = 1
    by_cases hx : x ∈ E
    · rw [piecewise_eq_of_mem _ _ _ hx]; exact hx
    · rw [piecewise_eq_of_notMem _ _ _ hx]; exact measure_univ
  have hae : ∀ᵐ x ∂P.map F, κ x = K x := by
    filter_upwards [hK.ae_eq_mk, hp] with x h1 h2
    have hx : x ∈ E := by
      change L x univ = 1
      rw [hLd, ← h1]
      exact h2.measure_univ
    change E.piecewise L (fun _ => Measure.dirac y0) x = K x
    rw [piecewise_eq_of_mem _ _ _ hx, hLd, ← h1]
  refine ⟨κ, hM, hae, ?_⟩
  refine Measure.ext_prod fun {A B} hA hB => ?_
  rw [Measure.compProd_apply_prod hA hB, Measure.map_apply_of_aemeasurable (hF.prodMk hG) (hA.prod hB)]
  have h1 := heq A B hA hB
  have e : (fun ω => (F ω, G ω)) ⁻¹' (A ×ˢ B) = {ω | F ω ∈ A ∧ G ω ∈ B} := rfl
  rw [e, h1]
  have hKB : AEMeasurable (fun x => K x B) (P.map F) := (Measure.measurable_coe hB).comp_aemeasurable hK
  have h2 : ∫⁻ x in A, K x B ∂P.map F = ∫⁻ ω in F ⁻¹' A, K (F ω) B ∂P := by
    rw [Measure.restrict_map_of_aemeasurable hF hA]
    refine lintegral_map' (hKB.mono_measure ?_) hF.restrict
    rw [← Measure.restrict_map_of_aemeasurable hF hA]
    exact Measure.restrict_le_self
  rw [← h2]
  refine lintegral_congr_ae (ae_restrict_of_ae ?_)
  filter_upwards [hae] with x hx
  rw [hx]

/-- A disintegration of `P` over `F` evaluated on a null measurable set. -/
theorem given_null {Ω X : Type} [MeasurableSpace Ω] [MeasurableSpace X] [Nonempty Ω]
    {P : Measure Ω} [IsFiniteMeasure P] {F : Ω → X} {K : X → Measure Ω} (h : Given P F id K)
    {S : Set Ω} (hS : NullMeasurableSet S P) :
    AEMeasurable (fun J => K J S) (P.map F) ∧
      ∀ A, MeasurableSet A → P (F ⁻¹' A ∩ S) = ∫⁻ J in A, K J S ∂(P.map F) := by
  obtain ⟨κ, hM, hae, hc⟩ := given_kernel h
  have hF : AEMeasurable F P := h.1
  have hform : ∀ A B, MeasurableSet A → MeasurableSet B → P (F ⁻¹' A ∩ B) = ∫⁻ J in A, κ J B ∂(P.map F) := by
    intro A B hA hB
    rw [← Measure.compProd_apply_prod hA hB, hc,
      Measure.map_apply_of_aemeasurable (hF.prodMk aemeasurable_id) (hA.prod hB)]
    rfl
  set S' := toMeasurable P S with hS'
  have hS'm : MeasurableSet S' := measurableSet_toMeasurable _ _
  have hSS : S ⊆ S' := subset_toMeasurable _ _
  have heq : S' =ᵐ[P] S := hS.toMeasurable_ae_eq
  set N := toMeasurable P (S' \ S) with hN
  have hNm : MeasurableSet N := measurableSet_toMeasurable _ _
  have hN0 : P N = 0 := by
    rw [hN, measure_toMeasurable]
    exact (ae_eq_set.1 heq).1
  have hκN : ∀ᵐ J ∂P.map F, κ J N = 0 := by
    have h1 := hform univ N MeasurableSet.univ hNm
    rw [preimage_univ, univ_inter, hN0, Measure.restrict_univ] at h1
    exact (lintegral_eq_zero_iff (κ.measurable_coe hNm)).1 h1.symm
  have hsame : ∀ᵐ J ∂P.map F, κ J S' = K J S := by
    filter_upwards [hκN, hae] with J h0 hJ
    rw [← hJ]
    refine le_antisymm ?_ (measure_mono hSS)
    have hsub : S' ⊆ S ∪ N := fun ω hω => by
      by_cases hωS : ω ∈ S
      · exact Or.inl hωS
      · exact Or.inr (subset_toMeasurable _ _ ⟨hω, hωS⟩)
    calc κ J S' ≤ κ J (S ∪ N) := measure_mono hsub
      _ ≤ κ J S + κ J N := measure_union_le _ _
      _ = κ J S := by rw [h0, add_zero]
  refine ⟨(κ.measurable_coe hS'm).aemeasurable.congr hsame, fun A hA => ?_⟩
  have h1 := hform A S' hA hS'm
  have e : P (F ⁻¹' A ∩ S) = P (F ⁻¹' A ∩ S') :=
    measure_congr (ae_eq_set_inter (ae_eq_refl _) heq.symm)
  rw [e, h1]
  exact lintegral_congr_ae (ae_restrict_of_ae hsame)

/-! ## One cut: growth, success, composition -/

def Sep (p : PairParameters) (I : AnnularCut) (s : ℝ) : Prop := ∀ᵐ J ∂I.growthLaw p s, J.separated

def Good (p : PairParameters) (J : AnnularCut) : Prop := J.marked ∧ J.separated ∧ J.outer.matched p

def selectedGrowth (p : PairParameters) (I : AnnularCut) (s : ℝ) : Measure AnnularCut :=
  (I.growthLaw p s).withDensity (fun J => J.successProbability p / I.successProbability p)

theorem marked_null {p : PairParameters} (hG : GoodBorelAE p) (μ : Measure AnnularCut) [IsFiniteMeasure μ] :
    NullMeasurableSet {J : AnnularCut | J.marked ∧ J.outer.matched p} μ := by
  obtain ⟨G, hGm, hGS, hae⟩ := hG (fun _ => μ) (fun _ => inferInstance)
  have h : G =ᵐ[μ] {J : AnnularCut | J.marked ∧ J.outer.matched p} := by
    filter_upwards [hae 0] with J hJ
    exact propext ⟨fun h => hGS h, fun h => hJ h.1 h.2⟩
  exact hGm.nullMeasurableSet.congr h

theorem good_null {p : PairParameters} (hG : GoodBorelAE p) (μ : Measure AnnularCut) [IsFiniteMeasure μ] :
    NullMeasurableSet {J : AnnularCut | Good p J} μ := by
  have e : {J : AnnularCut | Good p J} = {J | J.marked ∧ J.outer.matched p} ∩ {J | J.separated} := by
    ext J; simp only [Good, mem_setOf_eq, mem_inter_iff]; tauto
  rw [e]
  exact (marked_null hG μ).inter meas_separated.nullMeasurableSet

theorem good_null_fst {p : PairParameters} (hG : GoodBorelAE p) {β : Type*} [MeasurableSpace β]
    (ρ : Measure (AnnularCut × β)) [IsFiniteMeasure ρ] :
    NullMeasurableSet {z : AnnularCut × β | Good p z.1} ρ :=
  (good_null hG (ρ.map Prod.fst)).preimage ⟨measurable_fst, Measure.AbsolutelyContinuous.rfl⟩

theorem ae_map_null {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] {μ : Measure α} {f : α → β}
    {q : β → Prop} (hf : AEMeasurable f μ) (hq : NullMeasurableSet {y | q y} (μ.map f)) (h : ∀ᵐ x ∂μ, q (f x)) :
    ∀ᵐ y ∂μ.map f, q y := by
  rw [ae_iff]
  change (μ.map f) {y | q y}ᶜ = 0
  rw [Measure.map_apply₀ hf hq.compl]
  exact ae_iff.1 h

section Cut
variable {p : PairParameters} (hp : p.good) (h791 : T791) (hGB : GoodBorelAE p) (hCB : CrossingBorel)
  (hGP : GaussianProb p)
include hp h791

theorem growth_aemeas {I : AnnularCut} (hI : Good p I) {s : ℝ} (hs : s ∈ Ioo 0 I.modulus) :
    AEMeasurable (I.unselectedGrowth p s) (I.gaussian p) :=
  ((h791 p I hp hI.1 hI.2.1 hI.2.2).2.2.2.2.2.2.2 s hs).1.1

theorem sp_pos {I : AnnularCut} (hI : Good p I) : 0 < I.successProbability p :=
  (h791 p I hp hI.1 hI.2.1 hI.2.2).2.2.1

include hGP in
omit hp h791 in
theorem sp_ne_top {I : AnnularCut} (hI : Good p I) : I.successProbability p ≠ ⊤ := by
  have := hGP I hI.1
  exact measure_ne_top (I.gaussian p) _

include hCB in
theorem event_null {I : AnnularCut} (hI : Good p I) :
    NullMeasurableSet {h | I.crossing (I.experiment p h)} (I.gaussian p) :=
  ((h791 p I hp hI.1 hI.2.1 hI.2.2).1.1).nullMeasurable (hCB I hI.1)

include hGB

include hGP in
/-- Grown cuts are good, with the same outer data and the modulus of the level. -/
theorem grown_good {I : AnnularCut} (hI : Good p I) {s : ℝ} (hs : s ∈ Ioo 0 I.modulus) (hsep : Sep p I s) :
    ∀ᵐ J ∂I.growthLaw p s, Good p J ∧ J.outer = I.outer ∧ J.modulus = s := by
  have hgr := ((h791 p I hp hI.1 hI.2.1 hI.2.2).2.2.2.2.2.2.2 s hs).1
  have h1 : ∀ᵐ J ∂I.growthLaw p s, (J.marked ∧ J.outer.matched p) ∧ J.outer = I.outer ∧ J.modulus = s := by
    refine ae_map_null (μ := I.gaussian p) (f := I.unselectedGrowth p s) hgr.1 ?_ ?_
    · have := hGP I hI.1
      exact (marked_null hGB _).inter
        ((meas_outer (meas_outer_eq I.outer)).inter (meas_modulus (measurableSet_singleton s))).nullMeasurableSet
    · filter_upwards [hgr.2.1] with h hh
      obtain ⟨A, -, hout, hm, hmod, -⟩ := hh
      exact ⟨⟨hm, hout.symm ▸ hI.2.2⟩, hout, hmod⟩
  filter_upwards [h1, hsep] with J a b
  exact ⟨⟨a.1.1, b, a.1.2⟩, a.2.1, a.2.2⟩

include hCB hGP

/-- What `restarts` and `grows` give for one data cut and one level. -/
theorem restart_data {I : AnnularCut} (hI : Good p I) {s : ℝ} (hs : s ∈ Ioo 0 I.modulus) (hsep : Sep p I s) :
    ∃ K : AnnularCut → Measure (Fld I.window), Given (I.gaussian p) (I.unselectedGrowth p s) id K ∧
      (∀ᵐ J ∂I.growthLaw p s, Good p J ∧ J.modulus = s ∧
        K J {h | I.crossing (I.experiment p h)} = J.successProbability p) ∧
      ∀ u ∈ Ioo 0 s, ∀ᵐ J ∂I.growthLaw p s, ∀ B : Set AnnularCut, MeasurableSet B →
          K J (I.unselectedGrowth p u ⁻¹' B ∩ {h | I.crossing (I.experiment p h)}) =
            J.gaussian p (J.unselectedGrowth p u ⁻¹' B ∩ {h | J.crossing (J.experiment p h)}) ∧
          K J (I.unselectedGrowth p u ⁻¹' B) = J.growthLaw p u B := by
  have h9 := h791 p I hp hI.1 hI.2.1 hI.2.2
  have hgr := (h9.2.2.2.2.2.2.2 s hs).1
  have hre := (h9.2.2.2.2.2.2.2 s hs).2.1
  obtain ⟨K1, hK1, h1⟩ := hgr.2.2
  obtain ⟨⟨K2, hK2, h2⟩, hre2⟩ := hre
  have := hGP I hI.1
  have : StandardBorelSpace (Fld I.window) := LQGMetric.standardBorelSpace_distOn _
  obtain ⟨κ1, hM1, a1, c1⟩ := given_kernel hK1
  obtain ⟨κ2, hM2, a2, c2⟩ := given_kernel hK2
  have huniq : ∀ᵐ J ∂(I.gaussian p).map (I.unselectedGrowth p s), κ1 J = κ2 J :=
    Kernel.ae_eq_of_compProd_eq (c1.trans c2.symm)
  refine ⟨K2, hK2, ?_⟩
  have hg := grown_good hp h791 hGB hGP hI hs hsep
  have hbase : ∀ᵐ J ∂(I.gaussian p).map (I.unselectedGrowth p s), Good p J ∧ J.modulus = s ∧
      HasLawOn (K2 J) (restrictField J.window) (J.gaussian p) ∧
      (∀ᵐ h ∂K2 J, (I.crossing (I.experiment p h) ↔
        J.crossing (J.experiment p (restrictField J.window h)))) := by
    unfold AnnularCut.growthLaw at hg
    filter_upwards [hg, huniq, a1, a2, h1, h2] with J hJ hu e1 e2 r1 r2
    have e12 : K1 J = K2 J := by rw [← e1, hu, e2]
    exact ⟨hJ.1, hJ.2.2, e12 ▸ r1.1, r2 hJ.1.2.1⟩
  unfold AnnularCut.growthLaw
  refine ⟨?_, fun u hu => ?_⟩
  · filter_upwards [hbase] with J ⟨hJg, hmod, hlaw, hsame⟩
    have hE : NullMeasurableSet {h | J.crossing (J.experiment p h)} ((K2 J).map (restrictField J.window)) := by
      rw [hlaw.2]; exact event_null hp h791 hCB hJg
    refine ⟨hJg, hmod, ?_⟩
    have e : K2 J {h | I.crossing (I.experiment p h)} =
        K2 J (restrictField J.window ⁻¹' {h | J.crossing (J.experiment p h)}) :=
      measure_congr (by
        filter_upwards [hsame] with h hh
        exact propext hh)
    rw [e, ← Measure.map_apply₀ hlaw.1 hE, hlaw.2]
    rfl
  · obtain ⟨K3, hK3, h3⟩ := hre2 u hu
    obtain ⟨κ3, hM3, a3, c3⟩ := given_kernel hK3
    have huniq3 : ∀ᵐ J ∂(I.gaussian p).map (I.unselectedGrowth p s), κ3 J = κ2 J :=
      Kernel.ae_eq_of_compProd_eq (c3.trans c2.symm)
    filter_upwards [hbase, huniq3, a3, a2, h3] with J ⟨hJg, hmod, hlaw, hsame⟩ hu3 e3 e2 r3
    intro B hB
    have e32 : K3 J = K2 J := by rw [← e3, hu3, e2]
    have heq : ∀ᵐ h ∂K2 J,
        I.unselectedGrowth p u h = J.unselectedGrowth p u (restrictField J.window h) :=
      e32 ▸ r3 hJg.2.1
    have hE : NullMeasurableSet {h | J.crossing (J.experiment p h)} ((K2 J).map (restrictField J.window)) := by
      rw [hlaw.2]; exact event_null hp h791 hCB hJg
    have huJ : u ∈ Ioo 0 J.modulus := by rw [hmod]; exact hu
    have hG : NullMeasurableSet (J.unselectedGrowth p u ⁻¹' B) ((K2 J).map (restrictField J.window)) := by
      rw [hlaw.2]
      exact (growth_aemeas hp h791 hJg huJ).nullMeasurable hB
    constructor
    · have e : K2 J (I.unselectedGrowth p u ⁻¹' B ∩ {h | I.crossing (I.experiment p h)}) =
          K2 J (restrictField J.window ⁻¹'
            (J.unselectedGrowth p u ⁻¹' B ∩ {h | J.crossing (J.experiment p h)})) :=
        measure_congr (by
          filter_upwards [hsame, heq] with h hh hh'
          refine propext (and_congr ?_ hh)
          change I.unselectedGrowth p u h ∈ B ↔ J.unselectedGrowth p u (restrictField J.window h) ∈ B
          rw [hh'])
      rw [e, ← Measure.map_apply₀ hlaw.1 (hG.inter hE), hlaw.2]
    · have e : K2 J (I.unselectedGrowth p u ⁻¹' B) =
          K2 J (restrictField J.window ⁻¹' (J.unselectedGrowth p u ⁻¹' B)) :=
        measure_congr (by
          filter_upwards [heq] with h hh'
          change (I.unselectedGrowth p u h ∈ B) = (J.unselectedGrowth p u (restrictField J.window h) ∈ B)
          rw [hh'])
      rw [e, ← Measure.map_apply₀ hlaw.1 hG, hlaw.2]
      exact (Measure.map_apply_of_aemeasurable (growth_aemeas hp h791 hJg huJ) hB).symm

/-- Success of the data cut with the grown cut in `B` is the success probability of the grown cut. -/
theorem success_on {I : AnnularCut} (hI : Good p I) {s : ℝ} (hs : s ∈ Ioo 0 I.modulus) (hsep : Sep p I s) :
    AEMeasurable (fun J => J.successProbability p) (I.growthLaw p s) ∧
      ∀ B : Set AnnularCut, MeasurableSet B →
        I.gaussian p (I.unselectedGrowth p s ⁻¹' B ∩ {h | I.crossing (I.experiment p h)}) =
          ∫⁻ J in B, J.successProbability p ∂I.growthLaw p s := by
  obtain ⟨K, hK, h, -⟩ := restart_data hp h791 hGB hCB hGP hI hs hsep
  have := hGP I hI.1
  have h0 := given_null hK (event_null hp h791 hCB hI)
  have he : ∀ᵐ J ∂I.growthLaw p s,
      K J {h | I.crossing (I.experiment p h)} = J.successProbability p := by
    filter_upwards [h] with J hJ using hJ.2.2
  refine ⟨h0.1.congr he, fun B hB => ?_⟩
  rw [h0.2 B hB]
  exact lintegral_congr_ae (ae_restrict_of_ae he)

/-- Growth from a grown cut: still separated, and it composes. -/
theorem compose {I : AnnularCut} (hI : Good p I) {s u : ℝ} (hs : s ∈ Ioo 0 I.modulus) (hu : u ∈ Ioo 0 s)
    (hsep : Sep p I s) (hsepu : Sep p I u) :
    (∀ᵐ J ∂I.growthLaw p s, Sep p J u) ∧
    ∀ B : Set AnnularCut, MeasurableSet B →
      ∫⁻ J, selectedGrowth p J u B ∂selectedGrowth p I s = selectedGrowth p I u B := by
  have huI : u ∈ Ioo 0 I.modulus := ⟨hu.1, hu.2.trans hs.2⟩
  obtain ⟨K, hK, h, hlev⟩ := restart_data hp h791 hGB hCB hGP hI hs hsep
  have h := h.and (hlev u hu)
  have := hGP I hI.1
  have hGu := growth_aemeas hp h791 hI huI
  have hsepJ : ∀ᵐ J ∂I.growthLaw p s, Sep p J u := by
    have hN : NullMeasurableSet (I.unselectedGrowth p u ⁻¹' {J | J.separated}ᶜ) (I.gaussian p) :=
      hGu.nullMeasurable meas_separated.compl
    have h0 := given_null hK hN
    have hz : I.gaussian p (I.unselectedGrowth p u ⁻¹' {J | J.separated}ᶜ) = 0 := by
      rw [← Measure.map_apply_of_aemeasurable hGu meas_separated.compl]
      exact ae_iff.1 hsepu
    have h1 := h0.2 univ MeasurableSet.univ
    rw [preimage_univ, univ_inter, hz, Measure.restrict_univ] at h1
    have h2 := (lintegral_eq_zero_iff' h0.1).1 h1.symm
    unfold AnnularCut.growthLaw at h ⊢
    filter_upwards [h, h2] with J hJ hJ0
    have h3 := (hJ.2 _ meas_separated.compl).2
    refine ae_iff.2 ?_
    exact h3.symm.trans hJ0
  refine ⟨hsepJ, fun B hB => ?_⟩
  have hS : NullMeasurableSet (I.unselectedGrowth p u ⁻¹' B ∩ {h | I.crossing (I.experiment p h)})
      (I.gaussian p) := (hGu.nullMeasurable hB).inter (event_null hp h791 hCB hI)
  have h0 := given_null hK hS
  have hA := success_on hp h791 hGB hCB hGP hI hs hsep
  have hBu := success_on hp h791 hGB hCB hGP hI huI hsepu
  have hI0 : I.successProbability p ≠ 0 := (sp_pos hp h791 hI).ne'
  have hsmall : ∀ᵐ J ∂I.growthLaw p s,
      J.successProbability p / I.successProbability p * selectedGrowth p J u B =
        (I.successProbability p)⁻¹ *
          K J (I.unselectedGrowth p u ⁻¹' B ∩ {h | I.crossing (I.experiment p h)}) := by
    filter_upwards [h, hsepJ] with J hJ hJs
    have hJg : Good p J := hJ.1.1
    have huJ : u ∈ Ioo 0 J.modulus := by rw [hJ.1.2.1]; exact hu
    have hJ0 : J.successProbability p ≠ 0 := (sp_pos hp h791 hJg).ne'
    have hJt : J.successProbability p ≠ ⊤ := sp_ne_top hGP hJg
    have hsJ := success_on hp h791 hGB hCB hGP hJg huJ hJs
    have e1 : selectedGrowth p J u B = (∫⁻ J' in B, J'.successProbability p ∂J.growthLaw p u) *
        (J.successProbability p)⁻¹ := by
      rw [selectedGrowth, withDensity_apply _ hB]
      simp only [div_eq_mul_inv]
      exact lintegral_mul_const'' _ hsJ.1.restrict
    rw [e1, ← hsJ.2 B hB, ← (hJ.2 B hB).1]
    set X := K J (I.unselectedGrowth p u ⁻¹' B ∩ {h | I.crossing (I.experiment p h)})
    rw [div_eq_mul_inv]
    calc J.successProbability p * (I.successProbability p)⁻¹ * (X * (J.successProbability p)⁻¹)
        = (J.successProbability p * (J.successProbability p)⁻¹) * ((I.successProbability p)⁻¹ * X) := by ring
      _ = (I.successProbability p)⁻¹ * X := by rw [ENNReal.mul_inv_cancel hJ0 hJt, one_mul]
  have hdens : AEMeasurable (fun J => J.successProbability p / I.successProbability p) (I.growthLaw p s) := by
    simp only [div_eq_mul_inv]
    exact hA.1.mul_const _
  have hg : AEMeasurable (fun J => selectedGrowth p J u B) (I.growthLaw p s) := by
    have hquot : AEMeasurable (fun J => (J.successProbability p)⁻¹ *
        K J (I.unselectedGrowth p u ⁻¹' B ∩ {h | I.crossing (I.experiment p h)})) (I.growthLaw p s) :=
      hA.1.inv.mul h0.1
    refine hquot.congr ?_
    filter_upwards [h, hsmall] with J hJ hs'
    have hJg : Good p J := hJ.1.1
    have hJ0 : J.successProbability p ≠ 0 := (sp_pos hp h791 hJg).ne'
    have hJt : J.successProbability p ≠ ⊤ := sp_ne_top hGP hJg
    have hIt : I.successProbability p ≠ ⊤ := sp_ne_top hGP hI
    set X := K J (I.unselectedGrowth p u ⁻¹' B ∩ {h | I.crossing (I.experiment p h)})
    set a := J.successProbability p
    set b := I.successProbability p
    set g := selectedGrowth p J u B
    have key : a * g = X := by
      have h1 : b * (a / b * g) = b * (b⁻¹ * X) := by rw [hs']
      rw [← mul_assoc, ← mul_assoc, ENNReal.mul_div_cancel hI0 hIt, ENNReal.mul_inv_cancel hI0 hIt, one_mul] at h1
      exact h1
    rw [← key, ← mul_assoc, ENNReal.inv_mul_cancel hJ0 hJt, one_mul]
  have e2 : ∫⁻ J, selectedGrowth p J u B ∂selectedGrowth p I s =
      ∫⁻ J, J.successProbability p / I.successProbability p * selectedGrowth p J u B ∂I.growthLaw p s :=
    lintegral_withDensity_eq_lintegral_mul₀ hdens hg
  have e3 : ∫⁻ J, K J (I.unselectedGrowth p u ⁻¹' B ∩ {h | I.crossing (I.experiment p h)}) ∂I.growthLaw p s =
      I.gaussian p (I.unselectedGrowth p u ⁻¹' B ∩ {h | I.crossing (I.experiment p h)}) := by
    have h1 := h0.2 univ MeasurableSet.univ
    rw [preimage_univ, univ_inter, Measure.restrict_univ] at h1
    exact h1.symm
  have h4 : ∫⁻ J, K J (I.unselectedGrowth p u ⁻¹' B ∩ {h | I.crossing (I.experiment p h)}) *
        (I.successProbability p)⁻¹ ∂I.growthLaw p s =
      (∫⁻ J, K J (I.unselectedGrowth p u ⁻¹' B ∩ {h | I.crossing (I.experiment p h)}) ∂I.growthLaw p s) *
        (I.successProbability p)⁻¹ := lintegral_mul_const'' _ h0.1
  rw [e2, lintegral_congr_ae hsmall]
  simp_rw [mul_comm ((I.successProbability p)⁻¹)]
  rw [h4, e3, hBu.2 B hB, selectedGrowth, withDensity_apply _ hB]
  simp only [div_eq_mul_inv]
  exact (lintegral_mul_const'' _ hBu.1.restrict).symm

/-- The law of the cut of a selected crossing is the weighted growth law. -/
theorem selected_map {Ψ : AnnularCut × DirectedPair → AnnularCut} (hΨ : Measurable Ψ) {I : AnnularCut}
    (hI : Good p I) {s : ℝ} (hs : s ∈ Ioo 0 I.modulus) (hsep : Sep p I s)
    (hae : ∀ᵐ h ∂I.gaussian p, I.crossing (I.experiment p h) →
      I.unselectedGrowth p s h = Ψ (I, I.experiment p h)) :
    (I.selected p).map (fun y => Ψ (I, y)) = selectedGrowth p I s := by
  have hf : Measurable (fun y : DirectedPair => Ψ (I, y)) := hΨ.comp measurable_prodMk_left
  have hex : AEMeasurable (I.experiment p) (I.gaussian p) := (h791 p I hp hI.1 hI.2.1 hI.2.2).1.1
  have hA := success_on hp h791 hGB hCB hGP hI hs hsep
  have hcr := hCB I hI.1
  ext B hB
  have htot : (((I.gaussian p).map (I.experiment p)).restrict {x | I.crossing x}) univ =
      I.successProbability p := by
    rw [Measure.restrict_apply_univ, Measure.map_apply_of_aemeasurable hex hcr]
    rfl
  have hpart : (((I.gaussian p).map (I.experiment p)).restrict {x | I.crossing x}) ((fun y => Ψ (I, y)) ⁻¹' B) =
      I.gaussian p (I.unselectedGrowth p s ⁻¹' B ∩ {h | I.crossing (I.experiment p h)}) := by
    rw [Measure.restrict_apply (hf hB), Measure.map_apply_of_aemeasurable hex ((hf hB).inter hcr)]
    refine measure_congr ?_
    filter_upwards [hae] with h hh
    refine propext (and_congr_left fun hc => ?_)
    change Ψ (I, I.experiment p h) ∈ B ↔ I.unselectedGrowth p s h ∈ B
    rw [hh hc]
  rw [Measure.map_apply hf hB]
  unfold AnnularCut.selected normalize
  rw [Measure.smul_apply, htot, hpart, hA.2 B hB, selectedGrowth, withDensity_apply _ hB, smul_eq_mul, mul_comm]
  simp only [div_eq_mul_inv]
  exact (lintegral_mul_const'' _ hA.1.restrict).symm

end Cut

/-! ## One family of trials -/

/-- What one deep family gives: trial level facts and the joint law of (data cut, crossing). -/
structure Family (p : PairParameters) (ν : Measure (OuterObservation × DirectedPair))
    (Ψ : ℝ → AnnularCut × DirectedPair → AnnularCut) (cutAt : ℝ → OuterObservation × DirectedPair → AnnularCut)
    (L : ℝ) where
  P : Measure OuterTrial
  prob : IsProbabilityMeasure P
  law : P.map (fun x => (x.observation, x.full)) = ν
  facts : ∀ᵐ x ∂P, x.success ∧ Good p x.data ∧ x.data.stubMark ∧ x.data.outer = x.observation ∧
    L < x.data.modulus
  κ : Kernel AnnularCut DirectedPair
  markov : IsMarkovKernel κ
  joint : (P.map OuterTrial.data) ⊗ₘ κ = P.map (fun x => (x.data, x.crossing))
  data_aemeas : AEMeasurable OuterTrial.data P
  cross_aemeas : AEMeasurable OuterTrial.crossing P
  sel : ∀ᵐ x ∂P, κ x.data = x.data.selected p
  psiae : ∀ s : ℝ, ∀ᵐ x ∂P, s ∈ Ioo 0 x.data.modulus → ∀ᵐ h ∂x.data.gaussian p,
    x.data.crossing (x.data.experiment p h) → x.data.unselectedGrowth p s h = Ψ s (x.data, x.data.experiment p h)
  psisucc : ∀ s : ℝ, ∀ᵐ x ∂P, s ∈ Ioo 0 x.data.modulus →
    Ψ s (x.data, x.crossing) = cutAt s (x.observation, x.full)

theorem family (p : PairParameters) (hp : p.good) (h791 : T791) (ν : Measure (OuterObservation × DirectedPair))
    (hν : IsProbabilityMeasure ν) (Ψ : ℝ → AnnularCut × DirectedPair → AnnularCut)
    (cutAt : ℝ → OuterObservation × DirectedPair → AnnularCut) (L : ℝ) (R : Measure OuterTrial)
    (hRf : IsFiniteMeasure R) (hok : OuterTrial.observationKernel p R)
    (hdeep : ∀ᵐ x ∂ R, x.test = true → L < x.data.modulus)
    (hlaw : (normalize (R.restrict {x | x.test = true})).map (fun x => (x.observation, x.full)) = ν)
    (h1Ψ : ∀ s : ℝ, ∀ᵐ x ∂ R, x.success → s ∈ Ioo 0 x.data.modulus → ∀ᵐ h ∂x.data.gaussian p,
      x.data.crossing (x.data.experiment p h) → x.data.unselectedGrowth p s h = Ψ s (x.data, x.data.experiment p h))
    (h2Ψ : ∀ s : ℝ, ∀ᵐ x ∂ R, x.success → s ∈ Ioo 0 x.data.modulus →
      Ψ s (x.data, x.crossing) = cutAt s (x.observation, x.full)) :
    Nonempty (Family p ν Ψ cutAt L) := by
  obtain ⟨-, htR, hm, hcond, -⟩ := hok
  set S := R.restrict {x : OuterTrial | x.test = true} with hS
  have hne : normalize S ≠ 0 := by
    intro h0
    rw [h0, Measure.map_zero] at hlaw
    exact IsProbabilityMeasure.ne_zero ν hlaw.symm
  have hmeas : Measurable (fun x : OuterTrial => (x.observation, x.full)) :=
    trial_tuple.fst.prodMk trial_tuple.snd.snd.snd.snd.fst
  have hprob : IsProbabilityMeasure (normalize S) := by
    refine ⟨?_⟩
    have h1 : (normalize S) univ = ν univ := by
      rw [← hlaw, Measure.map_apply hmeas MeasurableSet.univ, preimage_univ]
    rw [h1, measure_univ]
  have hac : normalize S ≪ S := by
    unfold normalize
    exact Measure.smul_absolutelyContinuous
  have hfacts : ∀ᵐ x ∂normalize S, x.success ∧ Good p x.data ∧ x.data.stubMark ∧
      x.data.outer = x.observation ∧ L < x.data.modulus := by
    refine hac.ae_le ?_
    have h2 : ∀ᵐ x ∂S, x.test = true := ae_restrict_mem test_set
    filter_upwards [h2, ae_restrict_of_ae htR, hm, ae_restrict_of_ae hdeep] with x a b c d
    have hsu := b.1 a
    obtain ⟨hobs, hmk, hsep, hstub, -⟩ := id hsu
    exact ⟨hsu, ⟨hmk, hsep, hobs ▸ c⟩, hstub, hobs.symm, d a⟩
  obtain ⟨K, hK, htwo⟩ := hcond
  have : Nonempty DirectedPair := ⟨(Curve.const (pt 0), Curve.const (pt 0))⟩
  obtain ⟨κ, hM, hae, hjoint⟩ := given_kernel hK
  refine ⟨⟨normalize S, hprob, hlaw, hfacts, κ, hM, hjoint, hK.1, hK.2.1, ?_, fun s => ?_, fun s => ?_⟩⟩
  have h3 : ∀ᵐ d ∂(normalize S).map OuterTrial.data, d.twoRules p (κ d) := by
    filter_upwards [htwo, hae] with d a b
    rw [b]; exact a
  filter_upwards [ae_of_ae_map hK.1 h3, hfacts] with x a b
  exact (h791 p _ hp b.2.1.1 b.2.1.2.1 b.2.1.2.2).2.2.2.2.1 _ a
  · filter_upwards [hac.ae_le (ae_restrict_of_ae (h1Ψ s)), hfacts] with x a b
    exact a b.1
  · filter_upwards [hac.ae_le (ae_restrict_of_ae (h2Ψ s)), hfacts] with x a b
    exact a b.1

/-! ## cut_map (law form), levels, identity -/

section Main
variable {p : PairParameters} (hp : p.good) (h791 : T791) (h801 : T801) (hGB : GoodBorelAE p) (hCB : CrossingBorel)
  (hGP : GaussianProb p)
  {ν : Measure (OuterObservation × DirectedPair)} (hD : DeepTrials p ν)
  {κ : OuterObservation → Measure DirectedPair} (hκ : Disint ν κ)
  {Ψ : ℝ → AnnularCut × DirectedPair → AnnularCut} {cutAt : ℝ → OuterObservation × DirectedPair → AnnularCut}
  (hΨ : ∀ s, Measurable (Ψ s)) (hcut : ∀ s, Measurable (cutAt s))

/-- The law of the cut of modulus `s` given the observation. -/
def cutKernel (hκ : Disint ν κ) (hcut : ∀ s, Measurable (cutAt s)) (s : ℝ) :
    Kernel OuterObservation AnnularCut where
  toFun M := (κ M).map (fun y => cutAt s (M, y))
  measurable' := by
    refine Measure.measurable_of_measurable_coe _ fun A hA => ?_
    have hm : ∀ M : OuterObservation, Measurable fun y : DirectedPair => cutAt s (M, y) :=
      fun M => (hcut s).comp measurable_prodMk_left
    simp only [Measure.map_apply (hm _) hA]
    have : ∀ M, IsProbabilityMeasure (κ M) := hκ.1
    let k : Kernel OuterObservation DirectedPair := ⟨κ, hκ.2.1⟩
    have : IsMarkovKernel k := ⟨hκ.1⟩
    exact Kernel.measurable_kernel_prodMk_left (κ := k) ((hcut s) hA)

theorem cutKernel_markov (s : ℝ) : IsMarkovKernel (cutKernel hκ hcut s) := by
  refine ⟨fun M => ?_⟩
  have := hκ.1 M
  have hm : Measurable fun y : DirectedPair => cutAt s (M, y) := (hcut s).comp measurable_prodMk_left
  exact (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).2 this

theorem cut_disint (s : ℝ) {f : OuterObservation × AnnularCut → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ M, ∫⁻ J, f (M, J) ∂cutKernel hκ hcut s M ∂ν.map Prod.fst = ∫⁻ z, f (z.1, cutAt s z) ∂ν := by
  have hm : Measurable fun M : OuterObservation => (κ M).map (Prod.mk M) := by
    refine Measure.measurable_of_measurable_coe _ fun A hA => ?_
    simp only [Measure.map_apply measurable_prodMk_left hA]
    let k : Kernel OuterObservation DirectedPair := ⟨κ, hκ.2.1⟩
    have : IsMarkovKernel k := ⟨hκ.1⟩
    exact Kernel.measurable_kernel_prodMk_left (κ := k) hA
  have hF : Measurable fun z : OuterObservation × DirectedPair => f (z.1, cutAt s z) :=
    hf.comp (measurable_fst.prodMk (hcut s))
  conv_rhs => rw [hκ.2.2]
  rw [Measure.lintegral_bind hm.aemeasurable hF.aemeasurable]
  refine lintegral_congr fun M => ?_
  have hc : Measurable fun y : DirectedPair => cutAt s (M, y) := (hcut s).comp measurable_prodMk_left
  change ∫⁻ J, f (M, J) ∂(κ M).map (fun y => cutAt s (M, y)) = _
  rw [lintegral_map (show Measurable fun J => f (M, J) from hf.comp measurable_prodMk_left) hc,
    lintegral_map hF measurable_prodMk_left]

include hp h791 hGB hCB hGP hκ hcut hΨ

/-- cut_map in the form that is used: the law of the cut given the data cut is the weighted growth law. -/
theorem cut_law {L : ℝ} (F : Family p ν Ψ cutAt L) {s : ℝ} (hs : 0 < s) (hsL : s ≤ L)
    (hsep : ∀ᵐ x ∂F.P, Sep p x.data s) {f : OuterObservation × AnnularCut → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ M, ∫⁻ J, f (M, J) ∂cutKernel hκ hcut s M ∂ν.map Prod.fst =
      ∫⁻ x, ∫⁻ J, f (x.data.outer, J) ∂selectedGrowth p x.data s ∂F.P := by
  have := F.prob
  have := F.markov
  have hmeas : Measurable (fun x : OuterTrial => (x.observation, x.full)) :=
    trial_tuple.fst.prodMk trial_tuple.snd.snd.snd.snd.fst
  have hF : Measurable fun z : OuterObservation × DirectedPair => f (z.1, cutAt s z) :=
    hf.comp (measurable_fst.prodMk (hcut s))
  set Q : AnnularCut × DirectedPair → ℝ≥0∞ := fun w => f (w.1.outer, Ψ s w) with hQ
  have hQm : Measurable Q := hf.comp ((meas_outer.comp measurable_fst).prodMk (hΨ s))
  have h1 : ∫⁻ z, f (z.1, cutAt s z) ∂ν = ∫⁻ x, Q (x.data, x.crossing) ∂F.P := by
    refine ((congrArg (fun μ : Measure (OuterObservation × DirectedPair) => ∫⁻ z, f (z.1, cutAt s z) ∂μ)
      F.law.symm).trans (lintegral_map hF hmeas)).trans ?_
    refine lintegral_congr_ae ?_
    filter_upwards [F.facts, F.psisucc s] with x hx hsc
    have hsx : s ∈ Ioo 0 x.data.modulus := ⟨hs, lt_of_le_of_lt hsL hx.2.2.2.2⟩
    change f (x.observation, cutAt s (x.observation, x.full)) = f (x.data.outer, Ψ s (x.data, x.crossing))
    rw [hsc hsx, hx.2.2.2.1]
  have h2 : ∫⁻ x, Q (x.data, x.crossing) ∂F.P = ∫⁻ d, ∫⁻ y, Q (d, y) ∂F.κ d ∂F.P.map OuterTrial.data := by
    rw [← lintegral_map' hQm.aemeasurable (F.data_aemeas.prodMk F.cross_aemeas), ← F.joint,
      Measure.lintegral_compProd hQm]
  have h3 : ∫⁻ d, ∫⁻ y, Q (d, y) ∂F.κ d ∂F.P.map OuterTrial.data =
      ∫⁻ x, ∫⁻ y, Q (x.data, y) ∂F.κ x.data ∂F.P :=
    lintegral_map' (Measurable.lintegral_kernel_prod_right (κ := F.κ) (f := fun d y => Q (d, y)) hQm).aemeasurable F.data_aemeas
  rw [cut_disint hκ hcut s hf, h1, h2, h3]
  refine lintegral_congr_ae ?_
  filter_upwards [F.facts, F.sel, hsep, F.psiae s] with x hx hk hsx hae
  have hmod : s ∈ Ioo 0 x.data.modulus := ⟨hs, lt_of_le_of_lt hsL hx.2.2.2.2⟩
  have hsm := selected_map hp h791 hGB hCB hGP (hΨ s) hx.2.1 hmod hsx
    (hae hmod)
  have hg : Measurable fun y : DirectedPair => Ψ s (x.data, y) := (hΨ s).comp measurable_prodMk_left
  rw [hk, ← hsm, lintegral_map (show Measurable fun J => f (x.data.outer, J) from
    hf.comp measurable_prodMk_left) hg]

/-- A null set for the law of the cut is null for the weighted growth law of almost every data cut, and conversely
for measurable sets. -/
theorem transfer {L : ℝ} (F : Family p ν Ψ cutAt L) {s : ℝ} (hs : 0 < s) (hsL : s ≤ L)
    (hsep : ∀ᵐ x ∂F.P, Sep p x.data s) (hmsel : AEMeasurable (fun x : OuterTrial => selectedGrowth p x.data s) F.P)
    {H : Set AnnularCut} (hH : MeasurableSet H) :
    ((cutKernel hκ hcut s) ∘ₘ (ν.map Prod.fst)) H = 0 ↔ ∀ᵐ x ∂F.P, selectedGrowth p x.data s H = 0 := by
  have h := cut_law hp h791 hGB hCB hGP hκ hΨ hcut F hs hsL hsep
    (f := fun w => H.indicator 1 w.2) ((measurable_one.indicator hH).comp measurable_snd)
  simp only [lintegral_indicator_one hH] at h
  rw [Measure.bind_apply hH (cutKernel hκ hcut s).aemeasurable, h]
  exact lintegral_eq_zero_iff' ((Measure.measurable_coe hH).comp_aemeasurable hmsel)

omit hp h791 hGB hCB hGP hΨ in
theorem to_fibres (s : ℝ) {Q : AnnularCut → Prop}
    (h : ∀ᵐ J ∂(cutKernel hκ hcut s) ∘ₘ (ν.map Prod.fst), Q J) :
    ∀ᵐ M ∂ν.map Prod.fst, ∀ᵐ J ∂cutKernel hκ hcut s M, Q J := by
  obtain ⟨H, hsub, hH, h0⟩ := exists_measurable_superset_of_null (ae_iff.1 h)
  rw [Measure.bind_apply hH (cutKernel hκ hcut s).aemeasurable,
    lintegral_eq_zero_iff ((cutKernel hκ hcut s).measurable_coe hH)] at h0
  filter_upwards [h0] with M hM
  exact ae_iff.2 (measure_mono_null hsub hM)

omit hp h791 hGB hCB hGP hΨ hcut hκ in
theorem sel_aemeas (hΨ : ∀ s, Measurable (Ψ s)) {L : ℝ} (F : Family p ν Ψ cutAt L) {s : ℝ}
    (h : ∀ᵐ x ∂F.P, (F.κ x.data).map (fun y => Ψ s (x.data, y)) = selectedGrowth p x.data s) :
    AEMeasurable (fun x : OuterTrial => selectedGrowth p x.data s) F.P := by
  have := F.markov
  have hm : Measurable fun d : AnnularCut => (F.κ d).map (fun y => Ψ s (d, y)) := by
    refine Measure.measurable_of_measurable_coe _ fun A hA => ?_
    have hg : ∀ d : AnnularCut, Measurable fun y : DirectedPair => Ψ s (d, y) :=
      fun d => (hΨ s).comp measurable_prodMk_left
    simp only [Measure.map_apply (hg _) hA]
    exact Kernel.measurable_kernel_prodMk_left (κ := F.κ) ((hΨ s) hA)
  exact (hm.comp_aemeasurable F.data_aemeas).congr h

omit hκ hcut in
theorem sel_eq (hΨ : ∀ s, Measurable (Ψ s)) {L : ℝ} (F : Family p ν Ψ cutAt L) {s : ℝ} (hs : 0 < s) (hsL : s ≤ L)
    (hsep : ∀ᵐ x ∂F.P, Sep p x.data s) :
    ∀ᵐ x ∂F.P, (F.κ x.data).map (fun y => Ψ s (x.data, y)) = selectedGrowth p x.data s := by
  filter_upwards [F.facts, F.sel, hsep, F.psiae s] with x hx hk hsx hae
  have hmod : s ∈ Ioo 0 x.data.modulus := ⟨hs, lt_of_le_of_lt hsL hx.2.2.2.2⟩
  rw [hk]
  exact selected_map hp h791 hGB hCB hGP (hΨ s) hx.2.1 hmod hsx
    (hae hmod)

omit hκ hcut hΨ hCB hGP in
include h801 in
/-- For almost every level, growth of almost every data cut to that level is separated. -/
theorem levels_ae {L : ℝ} (F : Family p ν Ψ cutAt L) :
    ∀ᵐ s ∂(volume : Measure ℝ), ∀ᵐ x ∂F.P, s ∈ Ioo 0 x.data.modulus → Sep p x.data s := by
  have := F.prob
  have hdm : AEMeasurable OuterTrial.data F.P := F.data_aemeas
  set d := hdm.mk OuterTrial.data with hd
  have hdmeas : Measurable d := hdm.measurable_mk
  have hde : OuterTrial.data =ᵐ[F.P] d := hdm.ae_eq_mk
  have hK : ∀ K : ℕ, ∀ᵐ s ∂(volume.restrict (Ioc (0 : ℝ) K)), ∀ᵐ x ∂F.P,
      s ∈ Ioo 0 x.data.modulus → Sep p x.data s := by
    intro K
    set lam := volume.restrict (Ioc (0 : ℝ) K) with hlam
    set Io := {w : OuterTrial × ℝ | w.2 ∈ Ioo 0 (d w.1).modulus} with hIo
    have hIom : MeasurableSet Io := by
      have h1 : MeasurableSet {w : OuterTrial × ℝ | 0 < w.2} := measurableSet_lt measurable_const measurable_snd
      have h2 : MeasurableSet {w : OuterTrial × ℝ | w.2 < (d w.1).modulus} :=
        measurableSet_lt measurable_snd (meas_modulus.comp (hdmeas.comp measurable_fst))
      exact h1.inter h2
    set m := (F.P.prod lam).restrict Io with hm
    set φ := fun w : OuterTrial × ℝ => (d w.1, w.2) with hφ
    have hφm : Measurable φ := (hdmeas.comp measurable_fst).prodMk measurable_snd
    have hdfst : ∀ᵐ w ∂F.P.prod lam, w.1.data = d w.1 :=
      (Measure.quasiMeasurePreserving_fst (μ := F.P) (ν := lam)).ae hde
    have hgood : ∀ᵐ w ∂F.P.prod lam, Good p (d w.1) := by
      have h0 : ∀ᵐ x ∂F.P, Good p (d x) := by
        filter_upwards [F.facts, hde] with x hx he
        rw [← he]; exact hx.2.1
      exact (Measure.quasiMeasurePreserving_fst (μ := F.P) (ν := lam)).ae h0
    have hR : ∀ᵐ z ∂m.map φ, z.1.marked ∧ z.1.separated ∧ z.1.outer.matched p ∧ z.2 ∈ Ioo 0 z.1.modulus := by
      have : IsFiniteMeasure lam := by rw [hlam]; infer_instance
      have : IsFiniteMeasure m := by rw [hm]; infer_instance
      have hset : NullMeasurableSet {z : AnnularCut × ℝ | Good p z.1 ∧ z.2 ∈ Ioo 0 z.1.modulus} (m.map φ) := by
        have h1 : MeasurableSet {z : AnnularCut × ℝ | 0 < z.2} := measurableSet_lt measurable_const measurable_snd
        have h2 : MeasurableSet {z : AnnularCut × ℝ | z.2 < z.1.modulus} :=
          measurableSet_lt measurable_snd (meas_modulus.comp measurable_fst)
        exact (good_null_fst hGB _).inter (h1.inter h2).nullMeasurableSet
      have h1 : ∀ᵐ z ∂m.map φ, Good p z.1 ∧ z.2 ∈ Ioo 0 z.1.modulus := by
        refine ae_map_null hφm.aemeasurable hset ?_
        filter_upwards [ae_restrict_of_ae hgood, ae_restrict_mem hIom] with w a b
        exact ⟨a, b⟩
      filter_upwards [h1] with z hz
      exact ⟨hz.1.1, hz.1.2.1, hz.1.2.2, hz.2⟩
    have hex : ∃ I : AnnularCut, Good p I := by
      have : (ae F.P).NeBot := ae_neBot.2 (IsProbabilityMeasure.ne_zero F.P)
      obtain ⟨x, hx⟩ := F.facts.exists
      exact ⟨x.data, hx.2.1⟩
    obtain ⟨I0, hI0⟩ := hex
    have hgm : AnnularCut.growthMeasurable p := (h791 p I0 hp hI0.1 hI0.2.1 hI0.2.2).2.2.2.2.2.2.1
    have hmeas := (hgm (m.map φ) inferInstance hR).1
    have hmeas' : AEMeasurable (fun w : OuterTrial × ℝ => (d w.1).growthLaw p w.2) m :=
      hmeas.comp_measurable hφm
    set g := fun w : OuterTrial × ℝ => (d w.1).growthLaw p w.2 {J | J.separated}ᶜ with hg
    have hgae : AEMeasurable g m :=
      (Measure.measurable_coe meas_separated.compl).comp_aemeasurable hmeas'
    set g' := hgae.mk g with hg'
    have hg'm : Measurable g' := hgae.measurable_mk
    have hgg : ∀ᵐ x ∂F.P, ∀ᵐ s ∂lam, (x, s) ∈ Io → g (x, s) = g' (x, s) :=
      Measure.ae_ae_of_ae_prod ((ae_restrict_iff' hIom).1 hgae.ae_eq_mk)
    have hzero : ∀ᵐ x ∂F.P, ∀ᵐ s ∂lam, (x, s) ∈ Io → g (x, s) = 0 := by
      filter_upwards [F.facts, hde] with x hx he
      have hI : Good p x.data := hx.2.1
      have h3 := (h801 p hp x.data.outer hI.1.1 hI.2.2).2.2 x.data hI.1 hI.2.1 rfl
      have h4 : ∀ᵐ s ∂(volume : Measure ℝ), s ∈ Ioo 0 x.data.modulus → g (x, s) = 0 := by
        rw [ae_restrict_iff' measurableSet_Ioo] at h3
        filter_upwards [h3] with s hs hmem
        have h5 : Sep p x.data s := by
          refine (ae_map_iff (growth_aemeas hp h791 hI hmem) meas_separated).2 ?_
          filter_upwards [hs hmem] with h hh using hh.1
        have h6 := ae_iff.1 h5
        change (d x).growthLaw p s {J | J.separated}ᶜ = 0
        rw [← he]; exact h6
      filter_upwards [ae_restrict_of_ae h4] with s hs hmem
      have : s ∈ Ioo 0 x.data.modulus := by rw [he]; exact hmem
      exact hs this
    have hz' : ∀ᵐ w ∂F.P.prod lam, w ∈ Io → g' w = 0 := by
      have hset : MeasurableSet {w : OuterTrial × ℝ | w ∈ Io → g' w = 0} := by
        have e : {w : OuterTrial × ℝ | w ∈ Io → g' w = 0} = Ioᶜ ∪ g' ⁻¹' {0} := by
          ext w
          simp only [mem_setOf_eq, mem_union, mem_compl_iff, mem_preimage, mem_singleton_iff]
          tauto
        rw [e]
        exact hIom.compl.union (hg'm (measurableSet_singleton 0))
      refine (Measure.ae_prod_iff_ae_ae hset).2 ?_
      filter_upwards [hgg, hzero] with x a b
      filter_upwards [a, b] with s a b hmem
      rw [← a hmem]; exact b hmem
    have hnull : (F.P.prod lam) {w | w ∈ Io ∧ g w ≠ 0} = 0 := by
      have h1 : ∀ᵐ w ∂F.P.prod lam, w ∈ Io → g w = 0 := by
        filter_upwards [(ae_restrict_iff' hIom).1 hgae.ae_eq_mk, hz'] with w a b hmem
        rw [a hmem]; exact b hmem
      have h2 := ae_iff.1 h1
      simpa only [Classical.not_imp] using h2
    have hsw : ∀ᵐ w ∂lam.prod F.P, w.swap ∈ Io → g w.swap = 0 := by
      obtain ⟨H, hsub, hH, h0⟩ := exists_measurable_superset_of_null hnull
      have h1 : (lam.prod F.P) (Prod.swap ⁻¹' H) = 0 := by
        rw [← Measure.map_apply measurable_swap hH, Measure.prod_swap]
        exact h0
      refine ae_iff.2 (measure_mono_null (fun w hw => ?_) h1)
      rw [mem_setOf_eq, Classical.not_imp] at hw
      exact hsub hw
    filter_upwards [Measure.ae_ae_of_ae_prod hsw] with s hs
    filter_upwards [hs, hde] with x a he hmem
    have hw : (x, s) ∈ Io := by change s ∈ Ioo 0 (d x).modulus; rw [← he]; exact hmem
    have h0 := a hw
    refine ae_iff.2 ?_
    change (d x).growthLaw p s {J | J.separated}ᶜ = 0 at h0
    rw [← he] at h0
    exact h0
  have hall : ∀ K : ℕ, ∀ᵐ s ∂(volume : Measure ℝ), s ∈ Ioc (0 : ℝ) K → ∀ᵐ x ∂F.P,
      s ∈ Ioo 0 x.data.modulus → Sep p x.data s :=
    fun K => (ae_restrict_iff' measurableSet_Ioc).1 (hK K)
  filter_upwards [ae_all_iff.2 hall] with s hs
  by_cases h0 : 0 < s
  · obtain ⟨K, hK⟩ := exists_nat_ge s
    exact hs K ⟨h0, hK⟩
  · exact Filter.Eventually.of_forall fun x hx => absurd hx.1 h0

omit hκ hcut hΨ hCB hGP in
include h801 hD in
/-- levels: levels tending to infinity at which growth of the data cuts of every family is separated. -/
theorem levels (s0 : ℝ) (F : ∀ N : ℕ, Family p ν Ψ cutAt N) :
    ∃ s : ℕ → ℝ, StrictMono s ∧ Tendsto s atTop atTop ∧ s0 ≤ s 0 ∧ (∀ n, 0 < s n) ∧
      ∀ n N, ∀ᵐ x ∂(F N).P, s n ∈ Ioo 0 x.data.modulus → Sep p x.data (s n) := by
  have hae : ∀ᵐ s ∂(volume : Measure ℝ), ∀ N : ℕ, ∀ᵐ x ∂(F N).P,
      s ∈ Ioo 0 x.data.modulus → Sep p x.data s :=
    ae_all_iff.2 fun N => levels_ae hp h791 h801 hGB (F N)
  have hpick : ∀ a : ℝ, ∃ s ∈ Ioo a (a+1), ∀ N : ℕ, ∀ᵐ x ∂(F N).P,
      s ∈ Ioo 0 x.data.modulus → Sep p x.data s := by
    intro a
    have h1 : (ae (volume.restrict (Ioo a (a+1)))).NeBot := by
      rw [ae_neBot, Ne, Measure.restrict_eq_zero, Real.volume_Ioo]
      simp
    obtain ⟨s, hs1, hs2⟩ := ((ae_restrict_mem (μ := volume) measurableSet_Ioo (s := Ioo a (a+1))).and
      (ae_restrict_of_ae hae)).exists
    exact ⟨s, hs1, hs2⟩
  choose pick hpick1 hpick2 using hpick
  let s : ℕ → ℝ := fun n => Nat.rec (pick (max s0 0)) (fun _ a => pick (a+1)) n
  have h0 : s 0 = pick (max s0 0) := rfl
  have hsucc : ∀ n, s (n+1) = pick (s n + 1) := fun n => rfl
  have hstep : ∀ n, s n + 1 < s (n+1) := fun n => by
    rw [hsucc]; exact (hpick1 _).1
  have hmono : StrictMono s := strictMono_nat_of_lt_succ fun n => by linarith [hstep n]
  have hs00 : max s0 0 < s 0 := by rw [h0]; exact (hpick1 _).1
  have hge : ∀ n : ℕ, (n : ℝ) ≤ s n := by
    intro n
    induction n with
    | zero => simpa using le_of_lt (lt_of_le_of_lt (le_max_right s0 0) hs00)
    | succ n ih =>
      push_cast
      linarith [hstep n]
  refine ⟨s, hmono, tendsto_atTop_mono hge tendsto_natCast_atTop_atTop,
    le_of_lt (lt_of_le_of_lt (le_max_left s0 0) hs00), fun n => ?_, fun n N => ?_⟩
  · exact lt_of_lt_of_le (lt_of_le_of_lt (le_max_right s0 0) hs00) (hmono.monotone (Nat.zero_le n))
  · cases n with
    | zero => exact hpick2 _ N
    | succ n => exact hpick2 _ N

include hD in
/-- The cuts of level `s` are good, lie over their observation and have modulus `s`. -/
theorem fibres {L : ℝ} (F : Family p ν Ψ cutAt L) {s : ℝ} (hs : 0 < s) (hsL : s ≤ L)
    (hsep : ∀ᵐ x ∂F.P, Sep p x.data s) :
    ∀ᵐ M ∂ν.map Prod.fst, ∀ᵐ J ∂cutKernel hκ hcut s M, Good p J ∧ J.outer = M ∧ J.modulus = s := by
  have := F.prob
  have hν : IsProbabilityMeasure ν := hD.1
  set m := ν.map Prod.fst with hmd
  have : IsProbabilityMeasure m := (Measure.isProbabilityMeasure_map_iff measurable_fst.aemeasurable).2 hν
  have hMs := cutKernel_markov hκ hcut s
  have hdata : ∀ᵐ x ∂F.P, Good p x.data ∧ s ∈ Ioo 0 x.data.modulus ∧ Sep p x.data s := by
    filter_upwards [F.facts, hsep] with x hx a
    exact ⟨hx.2.1, ⟨hs, lt_of_le_of_lt hsL hx.2.2.2.2⟩, a⟩
  have hac : ∀ x : OuterTrial, selectedGrowth p x.data s ≪ x.data.growthLaw p s :=
    fun x => withDensity_absolutelyContinuous _ _
  have hm1 := sel_aemeas hΨ F (sel_eq hp h791 hGB hCB hGP hΨ hΨ F hs hsL hsep)
  set q := (cutKernel hκ hcut s) ∘ₘ m with hq
  have hqf : IsFiniteMeasure q := by rw [hq]; infer_instance
  obtain ⟨G, hGm, hGS, hGae⟩ := hGB (fun _ => q) (fun _ => hqf)
  obtain ⟨N, hsub, hNm, hN0⟩ := exists_measurable_superset_of_null (ae_iff.1 (hGae 0))
  have hN := (transfer hp h791 hGB hCB hGP hκ hΨ hcut F hs hsL hsep hm1 hNm).1 hN0
  set W := {w : OuterObservation × AnnularCut |
    ¬ (w.2 ∈ G ∧ w.2.separated ∧ w.2.outer = w.1 ∧ w.2.modulus = s)} with hW
  have hWm : MeasurableSet W := by
    have h1 : MeasurableSet {w : OuterObservation × AnnularCut | w.2.outer = w.1} :=
      ((meas_outer.comp measurable_snd).prodMk measurable_fst) outer_diag
    exact ((measurable_snd hGm).inter ((measurable_snd meas_separated).inter
      (h1.inter ((meas_modulus.comp measurable_snd) (measurableSet_singleton s))))).compl
  have h := cut_law hp h791 hGB hCB hGP hκ hΨ hcut F hs hsL hsep
    (f := W.indicator 1) (measurable_one.indicator hWm)
  have h0 : ∫⁻ x, ∫⁻ J, W.indicator 1 (x.data.outer, J) ∂selectedGrowth p x.data s ∂F.P = 0 := by
    refine lintegral_eq_zero_of_ae_eq_zero ?_
    filter_upwards [hdata, hN] with x hx hNx
    refine lintegral_eq_zero_of_ae_eq_zero ?_
    have hnN : ∀ᵐ J ∂selectedGrowth p x.data s, J ∉ N := measure_eq_zero_iff_ae_notMem.1 hNx
    filter_upwards [(hac x).ae_le (grown_good hp h791 hGB hGP hx.1 hx.2.1 hx.2.2), hnN] with J hJ hJN
    refine indicator_of_notMem (s := W) (a := (x.data.outer, J)) (fun hw => ?_) _
    have hJG : J ∈ G := by_contra fun hn => hJN (hsub fun h => hn (h hJ.1.1 hJ.1.2.2))
    exact hw ⟨hJG, hJ.1.2.1, hJ.2.1, hJ.2.2⟩
  have h1 : (m ⊗ₘ cutKernel hκ hcut s) W = 0 := by
    rw [← lintegral_indicator_one hWm, Measure.lintegral_compProd (measurable_one.indicator hWm), h, h0]
  have h2 : ∀ᵐ w ∂m ⊗ₘ cutKernel hκ hcut s, w ∉ W := measure_eq_zero_iff_ae_notMem.1 h1
  filter_upwards [Measure.ae_ae_of_ae_compProd h2] with M hM
  filter_upwards [hM] with J hJ
  have a := not_not.1 hJ
  exact ⟨⟨(hGS a.1).1, a.2.1, (hGS a.1).2⟩, a.2.2⟩

omit h801 in
include hD in
/-- identity: the law of a lower cut is the weighted growth of the law of a higher cut. -/
theorem identity {L : ℝ} (F : Family p ν Ψ cutAt L) {s u : ℝ} (hu : 0 < u) (hus : u < s) (hsL : s ≤ L)
    (hsep : ∀ᵐ x ∂F.P, Sep p x.data s) (hsepu : ∀ᵐ x ∂F.P, Sep p x.data u) :
    (∀ᵐ M ∂ν.map Prod.fst, ∀ᵐ J ∂cutKernel hκ hcut s M, Good p J ∧ J.outer = M ∧ J.modulus = s ∧ Sep p J u) ∧
    ∀ᵐ M ∂ν.map Prod.fst,
      cutKernel hκ hcut u M = Measure.bind (cutKernel hκ hcut s M) (fun I => selectedGrowth p I u) := by
  have := F.prob
  have := F.markov
  have hν : IsProbabilityMeasure ν := hD.1
  have hs : 0 < s := hu.trans hus
  have huL : u ≤ L := hus.le.trans hsL
  have hm1 := sel_aemeas hΨ F (sel_eq hp h791 hGB hCB hGP hΨ hΨ F hs hsL hsep)
  set m := ν.map Prod.fst with hmd
  have : IsProbabilityMeasure m := (Measure.isProbabilityMeasure_map_iff measurable_fst.aemeasurable).2 hν
  have hMs := cutKernel_markov hκ hcut s
  have hMu := cutKernel_markov hκ hcut u
  set q := (cutKernel hκ hcut s) ∘ₘ m with hq
  have hqprob : IsProbabilityMeasure q := by rw [hq]; infer_instance
  -- per data cut facts
  have hdata : ∀ᵐ x ∂F.P, Good p x.data ∧ s ∈ Ioo 0 x.data.modulus ∧ Sep p x.data s ∧ Sep p x.data u := by
    filter_upwards [F.facts, hsep, hsepu] with x hx a b
    exact ⟨hx.2.1, ⟨hs, lt_of_le_of_lt hsL hx.2.2.2.2⟩, a, b⟩
  have hfrom : ∀ {Q : AnnularCut → Prop}, (∀ᵐ J ∂q, Q J) → ∀ᵐ x ∂F.P, ∀ᵐ J ∂selectedGrowth p x.data s, Q J := by
    intro Q h
    obtain ⟨H, hsub, hH, h0⟩ := exists_measurable_superset_of_null (ae_iff.1 h)
    have h1 := (transfer hp h791 hGB hCB hGP hκ hΨ hcut F hs hsL hsep hm1 hH).1 h0
    filter_upwards [h1] with x hx
    exact ae_iff.2 (measure_mono_null hsub hx)
  have hto : ∀ H : Set AnnularCut, MeasurableSet H → (∀ᵐ x ∂F.P, selectedGrowth p x.data s H = 0) → q H = 0 :=
    fun H hH h => (transfer hp h791 hGB hCB hGP hκ hΨ hcut F hs hsL hsep hm1 hH).2 h
  have hac : ∀ x : OuterTrial, selectedGrowth p x.data s ≪ x.data.growthLaw p s :=
    fun x => withDensity_absolutelyContinuous _ _
  have hfib := fibres hp h791 hGB hCB hGP hD hκ hΨ hcut F hs hsL hsep
  have hqgood : ∀ᵐ J ∂q, Good p J ∧ J.modulus = s := by
    obtain ⟨G, hGm, hGS, hGae⟩ := hGB (fun _ => q) (fun _ => inferInstance)
    obtain ⟨N, hsub, hNm, hN0⟩ := exists_measurable_superset_of_null (ae_iff.1 (hGae 0))
    set T := G ∩ {J : AnnularCut | J.separated} ∩ {J | J.modulus = s} with hT
    have hTm : MeasurableSet T := (hGm.inter meas_separated).inter (meas_modulus (measurableSet_singleton s))
    have h1 : ∀ᵐ J ∂q, J ∈ T := by
      refine ae_iff.2 (hto _ hTm.compl ?_)
      filter_upwards [hdata, (transfer hp h791 hGB hCB hGP hκ hΨ hcut F hs hsL hsep hm1 hNm).1 hN0] with x hx hNx
      have hnN : ∀ᵐ J ∂selectedGrowth p x.data s, J ∉ N := measure_eq_zero_iff_ae_notMem.1 hNx
      refine ae_iff.1 (?_ : ∀ᵐ J ∂selectedGrowth p x.data s, J ∈ T)
      filter_upwards [(hac x).ae_le (grown_good hp h791 hGB hGP hx.1 hx.2.1 hx.2.2.1), hnN] with J hJ hJN
      have hJG : J ∈ G := by_contra fun hn => hJN (hsub fun h => hn (h hJ.1.1 hJ.1.2.2))
      exact ⟨⟨hJG, hJ.1.2.1⟩, hJ.2.2⟩
    filter_upwards [h1] with J hJ
    exact ⟨⟨(hGS hJ.1.1).1, hJ.1.2, (hGS hJ.1.1).2⟩, hJ.2⟩
  -- growth from the cuts of level s, as a measurable kernel
  have hex : ∃ I0 : AnnularCut, Good p I0 := by
    have : (ae F.P).NeBot := ae_neBot.2 (IsProbabilityMeasure.ne_zero F.P)
    obtain ⟨x, hx⟩ := F.facts.exists
    exact ⟨x.data, hx.2.1⟩
  obtain ⟨I0, hI0⟩ := hex
  have hgm : AnnularCut.growthMeasurable p := (h791 p I0 hp hI0.1 hI0.2.1 hI0.2.2).2.2.2.2.2.2.1
  have hpair : ∀ v : ℝ, Measurable fun J : AnnularCut => (J, v) := fun v => measurable_prodMk_right
  have hlevel : ∀ (r : Measure AnnularCut) [IsFiniteMeasure r] (v : ℝ), (∀ᵐ J ∂r, Good p J ∧ v ∈ Ioo 0 J.modulus) →
      ∀ᵐ z ∂r.map (fun J => (J, v)), z.1.marked ∧ z.1.separated ∧ z.1.outer.matched p ∧
        z.2 ∈ Ioo 0 z.1.modulus := by
    intro r _ v h
    have hset : NullMeasurableSet {z : AnnularCut × ℝ | Good p z.1 ∧ z.2 ∈ Ioo 0 z.1.modulus}
        (r.map fun J => (J, v)) := by
      have h1 : MeasurableSet {z : AnnularCut × ℝ | 0 < z.2} := measurableSet_lt measurable_const measurable_snd
      have h2 : MeasurableSet {z : AnnularCut × ℝ | z.2 < z.1.modulus} :=
        measurableSet_lt measurable_snd (meas_modulus.comp measurable_fst)
      exact (good_null_fst hGB _).inter (h1.inter h2).nullMeasurableSet
    have h1 : ∀ᵐ z ∂r.map (fun J => (J, v)), Good p z.1 ∧ z.2 ∈ Ioo 0 z.1.modulus :=
      ae_map_null (hpair v).aemeasurable hset h
    filter_upwards [h1] with z hz
    exact ⟨hz.1.1, hz.1.2.1, hz.1.2.2, hz.2⟩
  have hqu : ∀ᵐ J ∂q, Good p J ∧ u ∈ Ioo 0 J.modulus := by
    filter_upwards [hqgood] with J hJ
    exact ⟨hJ.1, hu, hus.trans_eq hJ.2.symm⟩
  have hRq : IsFiniteMeasure (q.map fun J => (J, u)) := inferInstance
  have hgrow : AEMeasurable (fun J : AnnularCut => J.growthLaw p u) q :=
    (hgm _ hRq (hlevel q u hqu)).1.comp_measurable (hpair u)
  have hsp : AEMeasurable (fun J : AnnularCut => J.successProbability p) q :=
    (hgm _ hRq (hlevel q u hqu)).2.comp_measurable (hpair u)
  set g := hgrow.mk _ with hgd
  have hgmeas : Measurable g := hgrow.measurable_mk
  have hge : ∀ᵐ J ∂q, J.growthLaw p u = g J := hgrow.ae_eq_mk
  set E := {J : AnnularCut | g J univ ≤ 1} with hEd
  have hE : MeasurableSet E :=
    ((Measure.measurable_coe MeasurableSet.univ).comp hgmeas) measurableSet_Iic
  let g1 : Kernel AnnularCut AnnularCut := ⟨E.piecewise g (fun _ => 0),
    Measurable.piecewise hE hgmeas measurable_const⟩
  have hg1fin : IsFiniteKernel g1 := by
    refine ⟨⟨1, ENNReal.one_lt_top, fun J => ?_⟩⟩
    change (E.piecewise g (fun _ => 0) J) univ ≤ 1
    by_cases hJ : J ∈ E
    · rw [piecewise_eq_of_mem _ _ _ hJ]; exact hJ
    · rw [piecewise_eq_of_notMem _ _ _ hJ]; simp
  have hg1 : ∀ᵐ J ∂q, g1 J = J.growthLaw p u := by
    filter_upwards [hge, hqu] with J he hJ
    have huni : J.growthLaw p u univ = 1 := by
      have := hGP J hJ.1.1
      unfold AnnularCut.growthLaw
      rw [Measure.map_apply_of_aemeasurable (growth_aemeas hp h791 hJ.1 hJ.2) MeasurableSet.univ,
        preimage_univ, measure_univ]
    have hmem : J ∈ E := by change g J univ ≤ 1; rw [← he, huni]
    change E.piecewise g (fun _ => 0) J = _
    rw [piecewise_eq_of_mem _ _ _ hmem, he]
  set q' := g1 ∘ₘ q with hq'
  have hq'fin : IsFiniteMeasure q' := by rw [hq']; infer_instance
  have hgrown : ∀ᵐ J ∂q, Sep p J u := by
    set ns := fun J : AnnularCut => g1 J {J' | J'.separated}ᶜ with hns
    have hnsm : Measurable ns := g1.measurable_coe meas_separated.compl
    have h1 : ∀ᵐ J ∂q, ns J = 0 := by
      refine ae_iff.2 (hto _ (hnsm (measurableSet_singleton 0)).compl ?_)
      filter_upwards [hdata, hfrom hg1] with x hx h1
      have h2 := (compose hp h791 hGB hCB hGP hx.1 hx.2.1 ⟨hu, hus⟩ hx.2.2.1 hx.2.2.2).1
      refine ae_iff.1 ?_
      filter_upwards [(hac x).ae_le h2, h1] with J a b
      change g1 J {J' | J'.separated}ᶜ = 0
      rw [b]
      exact ae_iff.1 a
    filter_upwards [h1, hg1] with J a b
    refine ae_iff.2 ?_
    change J.growthLaw p u {J' | J'.separated}ᶜ = 0
    rw [← b]; exact a
  have hgrowngood : ∀ᵐ J' ∂q', Good p J' ∧ u/2 ∈ Ioo 0 J'.modulus := by
    obtain ⟨G, hGm, hGS, hGae⟩ := hGB (fun _ => q') (fun _ => hq'fin)
    obtain ⟨N, hsub, hNm, hN0⟩ := exists_measurable_superset_of_null (ae_iff.1 (hGae 0))
    rw [hq', Measure.bind_apply hNm g1.aemeasurable, lintegral_eq_zero_iff (g1.measurable_coe hNm)] at hN0
    set T := G ∩ {J : AnnularCut | J.separated} ∩ {J | J.modulus = u} with hT
    have hTm : MeasurableSet T := (hGm.inter meas_separated).inter (meas_modulus (measurableSet_singleton u))
    have h1 : q' Tᶜ = 0 := by
      rw [hq', Measure.bind_apply hTm.compl g1.aemeasurable]
      refine lintegral_eq_zero_of_ae_eq_zero ?_
      filter_upwards [hg1, hgrown, hqu, hN0] with J a b c d
      have hnN : ∀ᵐ J' ∂g1 J, J' ∉ N := measure_eq_zero_iff_ae_notMem.1 d
      change g1 J Tᶜ = 0
      rw [a] at hnN ⊢
      refine ae_iff.1 (?_ : ∀ᵐ J' ∂J.growthLaw p u, J' ∈ T)
      filter_upwards [grown_good hp h791 hGB hGP c.1 c.2 b, hnN] with J' hJ' hJN
      have hJG : J' ∈ G := by_contra fun hn => hJN (hsub fun h => hn (h hJ'.1.1 hJ'.1.2.2))
      exact ⟨⟨hJG, hJ'.1.2.1⟩, hJ'.2.2⟩
    have h2 : ∀ᵐ J' ∂q', J' ∈ T := ae_iff.2 h1
    filter_upwards [h2] with J' hJ'
    refine ⟨⟨(hGS hJ'.1.1).1, hJ'.1.2, (hGS hJ'.1.1).2⟩, by positivity, ?_⟩
    rw [hJ'.2]; linarith
  have hsp' : AEMeasurable (fun J : AnnularCut => J.successProbability p) q' :=
    (hgm _ inferInstance (hlevel q' (u/2) hgrowngood)).2.comp_measurable (hpair (u/2))
  set h1 := hsp.mk _ with hh1
  set h2 := hsp'.mk _ with hh2
  have h1m : Measurable h1 := hsp.measurable_mk
  have h2m : Measurable h2 := hsp'.measurable_mk
  let dens : AnnularCut → AnnularCut → ℝ≥0∞ := fun J J' => h2 J' / h1 J
  have hdens : Measurable (Function.uncurry dens) :=
    (h2m.comp measurable_snd).div (h1m.comp measurable_fst)
  set k := Kernel.withDensity g1 dens with hk
  have hkval : ∀ᵐ J ∂q, k J = selectedGrowth p J u := by
    have hbad : ∀ᵐ J ∂q, ∀ᵐ J' ∂g1 J, J'.successProbability p = h2 J' := by
      obtain ⟨H, hsub, hH, h0⟩ := exists_measurable_superset_of_null (ae_iff.1 hsp'.ae_eq_mk)
      rw [hq', Measure.bind_apply hH g1.aemeasurable, lintegral_eq_zero_iff (g1.measurable_coe hH)] at h0
      filter_upwards [h0] with J hJ
      exact ae_iff.2 (measure_mono_null hsub hJ)
    filter_upwards [hbad, hsp.ae_eq_mk, hg1] with J a b c
    rw [hk, Kernel.withDensity_apply _ hdens, c, selectedGrowth]
    refine withDensity_congr_ae ?_
    rw [c] at a
    filter_upwards [a] with J' hJ'
    change h2 J' / h1 J = J'.successProbability p / J.successProbability p
    rw [← hJ', hh1, ← b]
  set E3 := {J : AnnularCut | k J univ ≤ 1} with hE3d
  have hE3 : MeasurableSet E3 := (k.measurable_coe MeasurableSet.univ) measurableSet_Iic
  let k3 : Kernel AnnularCut AnnularCut := ⟨E3.piecewise k (fun _ => 0),
    Measurable.piecewise hE3 k.measurable measurable_const⟩
  have hk3fin : IsFiniteKernel k3 := by
    refine ⟨⟨1, ENNReal.one_lt_top, fun J => ?_⟩⟩
    change (E3.piecewise k (fun _ => 0) J) univ ≤ 1
    by_cases hJ : J ∈ E3
    · rw [piecewise_eq_of_mem _ _ _ hJ]; exact hJ
    · rw [piecewise_eq_of_notMem _ _ _ hJ]; simp
  have hk3 : ∀ᵐ J ∂q, k3 J = selectedGrowth p J u := by
    filter_upwards [hkval, hqu, hgrown] with J a b c
    have huni : selectedGrowth p J u univ = 1 := by
      have hsj := success_on hp h791 hGB hCB hGP b.1 b.2 c
      have h5 := hsj.2 univ MeasurableSet.univ
      rw [preimage_univ, univ_inter, Measure.restrict_univ] at h5
      rw [selectedGrowth, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
      simp only [div_eq_mul_inv]
      rw [lintegral_mul_const'' _ hsj.1, ← h5]
      exact ENNReal.mul_inv_cancel (sp_pos hp h791 b.1).ne' (sp_ne_top hGP b.1)
    have hmem : J ∈ E3 := by change k J univ ≤ 1; rw [a, huni]
    change E3.piecewise k (fun _ => 0) J = _
    rw [piecewise_eq_of_mem _ _ _ hmem, a]
  have hfibk : ∀ᵐ M ∂m, ∀ᵐ J ∂cutKernel hκ hcut s M, k3 J = selectedGrowth p J u :=
    to_fibres hκ hcut s hk3
  have hfibsep : ∀ᵐ M ∂m, ∀ᵐ J ∂cutKernel hκ hcut s M, Sep p J u := to_fibres hκ hcut s hgrown
  refine ⟨?_, ?_⟩
  · filter_upwards [hfib, hfibsep] with M a b
    filter_upwards [a, b] with J a b
    exact ⟨a.1, a.2.1, a.2.2, b⟩
  set η := k3 ∘ₖ cutKernel hκ hcut s with hη
  have hηfin : IsFiniteKernel η := by rw [hη]; infer_instance
  have hcomp : m ⊗ₘ cutKernel hκ hcut u = m ⊗ₘ η := by
    refine Measure.ext_prod fun {A B} hA hB => ?_
    rw [Measure.compProd_apply_prod hA hB, Measure.compProd_apply_prod hA hB]
    have f1 : Measurable fun w : OuterObservation × AnnularCut => (A.indicator 1 w.1 : ℝ≥0∞) * B.indicator 1 w.2 :=
      by
        refine Measurable.mul ?_ ?_
        exacts [(measurable_one.indicator hA).comp measurable_fst, (measurable_one.indicator hB).comp measurable_snd]
    have f2 : Measurable fun w : OuterObservation × AnnularCut => (A.indicator 1 w.1 : ℝ≥0∞) * k3 w.2 B :=
      by
        refine Measurable.mul ?_ ?_
        exacts [(measurable_one.indicator hA).comp measurable_fst, (k3.measurable_coe hB).comp measurable_snd]
    have l1 := cut_law hp h791 hGB hCB hGP hκ hΨ hcut F hu huL hsepu f1
    have l2 := cut_law hp h791 hGB hCB hGP hκ hΨ hcut F hs hsL hsep f2
    have e1 : ∫⁻ M in A, cutKernel hκ hcut u M B ∂m =
        ∫⁻ M, ∫⁻ J, A.indicator 1 M * B.indicator 1 J ∂cutKernel hκ hcut u M ∂m := by
      rw [← lintegral_indicator hA]
      refine lintegral_congr fun M => ?_
      rw [lintegral_const_mul _ (measurable_one.indicator hB), lintegral_indicator_one hB]
      by_cases hM : M ∈ A <;> simp [hM]
    have e2 : ∫⁻ M in A, η M B ∂m =
        ∫⁻ M, ∫⁻ J, A.indicator 1 M * k3 J B ∂cutKernel hκ hcut s M ∂m := by
      rw [← lintegral_indicator hA]
      refine lintegral_congr fun M => ?_
      rw [lintegral_const_mul _ (k3.measurable_coe hB)]
      by_cases hM : M ∈ A <;> simp [hM, hη, Kernel.comp_apply' _ _ _ hB]
    rw [e1, e2, l1, l2]
    refine lintegral_congr_ae ?_
    filter_upwards [hdata, hfrom hk3] with x hx h5
    have h6 := (compose hp h791 hGB hCB hGP hx.1 hx.2.1 ⟨hu, hus⟩ hx.2.2.1 hx.2.2.2).2 B hB
    change ∫⁻ J, A.indicator 1 x.data.outer * B.indicator 1 J ∂selectedGrowth p x.data u =
      ∫⁻ J, A.indicator 1 x.data.outer * k3 J B ∂selectedGrowth p x.data s
    rw [lintegral_const_mul _ (measurable_one.indicator hB), lintegral_indicator_one hB,
      lintegral_const_mul _ (k3.measurable_coe hB), ← h6]
    refine congrArg _ (lintegral_congr_ae ?_)
    filter_upwards [h5] with J hJ
    rw [hJ]
  have heq : ∀ᵐ M ∂m, cutKernel hκ hcut u M = η M := Kernel.ae_eq_of_compProd_eq hcomp
  filter_upwards [heq, hfibk] with M a b
  rw [a, hη, Kernel.comp_apply]
  exact Measure.bind_congr_right b

end Main


end IGBlueprint.SelSupplier3
end
end SelSupplier3


/-!
# Root of the piece `InitialGivenObservation` of node 81.2

The piece is proved from the texts of 79.1, 80.1, 80.4, 80.5 (with one added clause) and 77.2,
and the pieces `RetainedMeas`, `GoodBorelAE`, `GaussianProb`, `GrowthAlong`, `StubStatistic`.

The argument.  The conditional law of the two paths given the outer observation is that of the
successful trials of a base experiment.  For almost every observation `M` the cuts of the deep
trials have the selected transitions, so 80.4 and 80.5 represent their law as a mixture over the
slope of the entrance references.  At a cut the stub is the initial part of the first path, so the
first statistic of the path is read from early stubs, both under the reference of slope `c` and
under the paths.  Hence the slope is the first statistic, the mixture is one reference, and its
initial stub is dominated by the canonical law.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Root812I

open IGBlueprint IGBlueprint.AnnularCut IGBlueprint.SelSupplier3

-- the curve space keeps only the topology of its metric, as elsewhere in the library
attribute [-instance] curveTopology

/-! ### Node texts -/

/-- 77.2, word for word. -/
def T77_2 : Prop := ∀ (p : PairParameters) (P : Measure DirectedPair), p.good →
    OrderedResampling p P →
    ∀ j : Bool, let J := if j then P.map directedReverse else P
      let v := if j then p.swap else p
      (∀ᵐ x ∂J, stubGeometry x.1 ∧ stubGeometry x.2) ∧
      ∀ τ : Curve → ℝ, Measurable τ →
        let N := J.restrict {x | singleTip x.1 (τ x.1)}
        Conditional N Prod.fst Prod.snd (fun A M => prefixProduct v A (τ A) M)

/-- 80.4, word for word. -/
def T804 : Prop := ∀ (p : PairParameters) (M : OuterObservation), p.good → M.good → M.matched p →
    ∃ s₀ : ℝ, ∀ (s : ℕ → ℝ) (μ : ℕ → Measure AnnularCut), s₀ ≤ s 0 →
      selectedTransitions p M s μ →
      ∃ R : Measure (markedHistory M), unselectedEntrance p M s μ R ∧
        ∃! ζ : Measure ℝ, (∀ c : ℝ, ζ (Icc (-c) c) < ⊤) ∧
          gaussianSteps p s ζ (R.map Prod.fst)

/-- 80.5 word for word, with `AEMeasurable L ζ` added: without it `Measure.bind ζ L` says nothing
about `L`. -/
def T805M : Prop := ∀ (p : PairParameters) (M : OuterObservation), p.good → M.good → M.matched p →
    ∀ (s : ℕ → ℝ) (μ : ℕ → Measure AnnularCut), selectedTransitions p M s μ →
    ∀ (R : Measure (markedHistory M)), unselectedEntrance p M s μ R →
    ∀ (ζ : Measure ℝ), gaussianSteps p s ζ (R.map Prod.fst) →
    let F := fun x : markedHistory M => annularLimit p x.1
    let V := win (D \ {0})
    ∃ L : ℝ → Measure (markedHistory M), AEMeasurable L ζ ∧ R = Measure.bind ζ L ∧
      ∀ᵐ c ∂ζ,
        IsProbabilityMeasure (L c) ∧
        HasLawOn (L c) (fun x => M.diskFieldAtZero p x.2)
          ((M.regularDisk p c).map (restrictField V)) ∧
        (∀ n, Conditional (L c) (fun x => x.1 n) id
          (fun I J => HasLawOn J (fun x => restrictField I.window x.2) (I.gaussian p))) ∧
        ∃ t₀ : ℝ, ∀ t ≤ t₀,
          durableInitial p M c t (L c) ∧
          durableInitial p M c t (normalize ((L c).withDensity
            (fun x => (x.1 0).successProbability p))) ∧
          (∀ᵐ x ∂L c, F x = c)

example : T804 := fun p M hp hM hm => n80_4 p M hp hM hm
example : T791 := fun p I hp hI hs hm => n79_1 p I hp hI hs hm
example : T801 := fun p hp M hM hm => n80_1 p hp M hM hm

/-! ### Pieces -/

/-- The cut of modulus `s`, for the trials of countably many experiments: one Borel function of (data cut, crossing)
and one of (observation, paths) which, for almost every successful trial of each experiment, give the growth of the
data cut, agree on the trial, and have the initial part of the first path as stub. -/
def GrowthAlong (p : PairParameters) : Prop :=
  ∀ R : ℕ → Measure OuterTrial, (∀ n, IsFiniteMeasure (R n)) → (∀ n, OuterTrial.observationKernel p (R n)) →
  (∀ n, ∀ᵐ x ∂ R n, x.success → stubGeometry x.full.1) →
  (∀ n, ∀ᵐ x ∂ R n, x.success → Lib.N15_3R.NoReturn x.full.1) →
  ∃ (Ψ : ℝ → AnnularCut × DirectedPair → AnnularCut)
    (cutAt : ℝ → OuterObservation × DirectedPair → AnnularCut),
    (∀ s, Measurable (Ψ s)) ∧ (∀ s, Measurable (cutAt s)) ∧
    ∀ (s : ℝ) (n : ℕ), ∀ᵐ x ∂ R n, x.success → s ∈ Ioo 0 x.data.modulus →
      (∀ᵐ h ∂x.data.gaussian p, x.data.crossing (x.data.experiment p h) →
        x.data.unselectedGrowth p s h = Ψ s (x.data, x.data.experiment p h)) ∧
      Ψ s (x.data, x.crossing) = cutAt s (x.observation, x.full) ∧
      (stubGeometry x.full.1 →
        (cutAt s (x.observation, x.full)).stub =
          orderedPrefix x.full.1 (cutAt s (x.observation, x.full)).time)

/-- The first statistic is read from a stub at any integer level: it is the parameter under the
canonical law, and the first statistic of a path under a pair with fixed ends. -/
def StubStatistic : Prop := ∀ (p : PairParameters), p.good → ∀ l : ℕ, ∃ Φ : Curve → ℝ, Measurable Φ ∧
  (∀ β : ℝ, ∀ᵐ γ ∂canonicalStub p β (-(l : ℝ)), Φ γ = β) ∧
  ∀ (j : ℝ × ℝ) (P : Measure DirectedPair), fixedEnds p j P →
    ∀ᵐ x ∂P, Φ (orderedPrefix x.1 (-(l : ℝ))) = j.1

/-! ### The piece, word for word -/

/-- An experiment of 78.1 over the single-tip event at the two levels. -/
def baseExperiment (p : PairParameters) (P : Measure DirectedPair) (s t : ℝ)
    (R : Measure OuterTrial) : Prop :=
  0 < P {x | singleEnds x.1 s t} ∧
  R.map OuterTrial.full = P.restrict {x | singleEnds x.1 s t} ∧
  OuterTrial.observationKernel p R ∧ ∀ D : ℝ, ∃ R', OuterTrial.deeper p R R' D

def onSuccess (R : Measure OuterTrial) : Measure OuterTrial := R.restrict {x | x.test = true}

/-- Given the outer observation, the initial stub at an early level is dominated by the canonical
law for the first winding statistic. -/
def InitialGivenObservation : Prop := ∀ (p : PairParameters), p.good → ∀ (j : ℝ × ℝ)
  (P : Measure DirectedPair), fixedEnds p j P →
  ∀ (s t : ℝ) (R : Measure OuterTrial), baseExperiment p P s t R →
  ∃ (D : ℕ → Set OuterTrial) (l : ℕ → ℕ), (∀ k, MeasurableSet (D k)) ∧
    onSuccess R (⋃ k, D k)ᶜ = 0 ∧
    ∀ k, ((onSuccess R).restrict (D k)).map
        (fun x => (orderedPrefix x.full.1 (-(l k : ℝ)), x.observation)) ≪
      (canonicalStub p j.1 (-(l k : ℝ))).prod
        (((onSuccess R).restrict (D k)).map OuterTrial.observation)

/-! ### Measure facts -/

/-- An almost-everywhere fact about a joint law holds for almost every fibre. -/
theorem ae_fibres {ν : Measure (OuterObservation × DirectedPair)}
    {κ : OuterObservation → Measure DirectedPair} (hκ : Disint ν κ)
    {Q : OuterObservation × DirectedPair → Prop} (h : ∀ᵐ z ∂ν, Q z) :
    ∀ᵐ M ∂ν.map Prod.fst, ∀ᵐ y ∂κ M, Q (M, y) := by
  obtain ⟨N, hsub, hN, hN0⟩ := exists_measurable_superset_of_null (ae_iff.1 h)
  have hm : Measurable fun M : OuterObservation => (κ M).map (Prod.mk M) := by
    refine Measure.measurable_of_measurable_coe _ fun A hA => ?_
    simp only [Measure.map_apply measurable_prodMk_left hA]
    have : ∀ M, IsProbabilityMeasure (κ M) := hκ.1
    let k : Kernel OuterObservation DirectedPair := ⟨κ, hκ.2.1⟩
    have : IsMarkovKernel k := ⟨hκ.1⟩
    exact Kernel.measurable_kernel_prodMk_left (κ := k) hA
  have h0 : ∫⁻ M, κ M (Prod.mk M ⁻¹' N) ∂ν.map Prod.fst = 0 := by
    have e : ν N = ∫⁻ M, κ M (Prod.mk M ⁻¹' N) ∂ν.map Prod.fst := by
      conv_lhs => rw [hκ.2.2]
      rw [Measure.bind_apply hN hm.aemeasurable]
      exact lintegral_congr fun M => Measure.map_apply measurable_prodMk_left hN
    rw [← e, hN0]
  have hmeas : Measurable fun M : OuterObservation => κ M (Prod.mk M ⁻¹' N) := by
    have : ∀ M, IsProbabilityMeasure (κ M) := hκ.1
    let k : Kernel OuterObservation DirectedPair := ⟨κ, hκ.2.1⟩
    have : IsMarkovKernel k := ⟨hκ.1⟩
    exact Kernel.measurable_kernel_prodMk_left (κ := k) hN
  filter_upwards [(lintegral_eq_zero_iff hmeas).1 h0] with M hM
  rw [ae_iff]
  exact measure_mono_null (fun y hy => hsub hy) hM

/-! ### The selected transitions for almost every observation -/

section Sel
variable {p : PairParameters} (hp : p.good) (h791 : T791) (h801 : T801) (hGB : GoodBorelAE p)
  (hCB : CrossingBorel) (hGP : GaussianProb p)
  {ν : Measure (OuterObservation × DirectedPair)} (hD : DeepTrials p ν)
  {κ : OuterObservation → Measure DirectedPair} (hκ : Disint ν κ)
  {Ψ : ℝ → AnnularCut × DirectedPair → AnnularCut} {cutAt : ℝ → OuterObservation × DirectedPair → AnnularCut}
  (hΨ : ∀ s, Measurable (Ψ s)) (hcut : ∀ s, Measurable (cutAt s))
  (F : ∀ N : ℕ, Family p ν Ψ cutAt N)

include hp h791 h801 hGB hCB hGP hD hκ hΨ hcut F in
/-- The body of the selector, kept for almost every observation and one countable family of levels. -/
theorem selector_ae : ∃ s : ℕ → ℕ → ℝ, (∀ Z : ℕ, (Z : ℝ) ≤ s Z 0) ∧ (∀ Z n, 0 < s Z n) ∧
    ∀ᵐ M ∂ν.map Prod.fst, M.good ∧ M.matched p ∧
      ∀ Z, selectedTransitions p M (s Z) (fun n => cutKernel hκ hcut (s Z n) M) := by
  have hν : IsProbabilityMeasure ν := hD.1
  set m := ν.map Prod.fst with hmd
  have hZ := fun Z : ℕ => levels hp h791 h801 hGB hD (Z : ℝ) F
  choose s hmono htop hs0 hpos hsep using hZ
  let N : ℕ → ℕ → ℕ := fun Z n => ⌈s Z n⌉₊ + 1
  have hNgt : ∀ Z n, s Z n ≤ (N Z n : ℝ) := fun Z n => by
    have := Nat.le_ceil (s Z n)
    push_cast [N]; linarith
  have hsepN : ∀ Z n i, i ≤ n → ∀ᵐ x ∂(F (N Z n)).P, Sep p x.data (s Z i) := by
    intro Z n i hin
    filter_upwards [hsep Z i (N Z n), (F (N Z n)).facts] with x a b
    refine a ⟨hpos Z i, ?_⟩
    exact lt_of_le_of_lt (((hmono Z).monotone hin).trans (hNgt Z n)) b.2.2.2.2
  have hid : ∀ Z n i, i < n →
      (∀ᵐ M ∂m, ∀ᵐ J ∂cutKernel hκ hcut (s Z n) M,
        Good p J ∧ J.outer = M ∧ J.modulus = s Z n ∧ Sep p J (s Z i)) ∧
      ∀ᵐ M ∂m, cutKernel hκ hcut (s Z i) M =
        Measure.bind (cutKernel hκ hcut (s Z n) M) (fun I => selectedGrowth p I (s Z i)) :=
    fun Z n i hin => identity hp h791 hGB hCB hGP hD hκ hΨ hcut (F (N Z n)) (hpos Z i)
      (hmono Z hin) (hNgt Z n) (hsepN Z n n le_rfl) (hsepN Z n i hin.le)
  have hgood : ∀ Z n, ∀ᵐ M ∂m, ∀ᵐ J ∂cutKernel hκ hcut (s Z n) M,
      Good p J ∧ J.outer = M ∧ J.modulus = s Z n :=
    fun Z n => fibres hp h791 hGB hCB hGP hD hκ hΨ hcut (F (N Z n)) (hpos Z n) (hNgt Z n)
      (hsepN Z n n le_rfl)
  have hall : ∀ᵐ M ∂m, ∀ Z n, (∀ᵐ J ∂cutKernel hκ hcut (s Z n) M,
      Good p J ∧ J.outer = M ∧ J.modulus = s Z n) ∧
      ∀ i < n, (∀ᵐ J ∂cutKernel hκ hcut (s Z n) M, Sep p J (s Z i)) ∧
        cutKernel hκ hcut (s Z i) M =
          Measure.bind (cutKernel hκ hcut (s Z n) M) (fun I => selectedGrowth p I (s Z i)) := by
    refine ae_all_iff.2 fun Z => ae_all_iff.2 fun n => (hgood Z n).and ?_
    refine ae_all_iff.2 fun i => ?_
    by_cases hin : i < n
    · filter_upwards [(hid Z n i hin).1, (hid Z n i hin).2] with M a b _
      exact ⟨by filter_upwards [a] with J hJ using hJ.2.2.2, b⟩
    · exact Filter.Eventually.of_forall fun M h => absurd h hin
  refine ⟨s, hs0, hpos, ?_⟩
  filter_upwards [hall] with M hx
  have hMM : M.good ∧ M.matched p := by
    have := cutKernel_markov hκ hcut (s 0 0) (ν := ν)
    obtain ⟨J, hJ⟩ := (hx 0 0).1.exists
    exact ⟨hJ.2.1 ▸ hJ.1.1.1, hJ.2.1 ▸ hJ.1.2.2⟩
  refine ⟨hMM.1, hMM.2, fun Z => ⟨hmono Z, htop Z, fun n => ?_, fun i n hin => ((hx Z n).2 i hin).2⟩⟩
  have := cutKernel_markov hκ hcut (s Z n)
  refine ⟨inferInstance, ?_⟩
  have hsepall : ∀ᵐ J ∂cutKernel hκ hcut (s Z n) M, ∀ i < n, Sep p J (s Z i) := by
    refine ae_all_iff.2 fun i => ?_
    by_cases hin : i < n
    · filter_upwards [((hx Z n).2 i hin).1] with J hJ _ using hJ
    · exact Filter.Eventually.of_forall fun J h => absurd h hin
  filter_upwards [(hx Z n).1, hsepall] with J a b
  refine ⟨a.1.1, a.1.2.1, a.2.1, a.2.2, sp_pos hp h791 a.1, fun i hin => ?_⟩
  have hmod : s Z i ∈ Ioo 0 J.modulus := ⟨hpos Z i, a.2.2 ▸ hmono Z hin⟩
  filter_upwards [grown_good hp h791 hGB hGP a.1 hmod (b i hin)] with J' hJ'
  exact ⟨hJ'.1.1, hJ'.1.2.1⟩

end Sel

/-! ### One observation -/

/-- For one observation: if the cuts of one level are read along the paths, the early stub of the
first path has a law dominated by the canonical law. -/
theorem one_observation (p : PairParameters) (hp : p.good) (h791 : T791) (h801 : T801) (h804 : T804)
    (h805 : T805M) (hGP : GaussianProb p) (M : OuterObservation) (hM : M.good) (hm : M.matched p)
    (β : ℝ) (Φ : ℕ → Curve → ℝ) (hΦm : ∀ l, Measurable (Φ l))
    (hΦc : ∀ (l : ℕ) (c : ℝ), ∀ᵐ γ ∂canonicalStub p c (-(l : ℝ)), Φ l γ = c)
    (H : ℕ → Curve × ℝ → Curve) (hHm : ∀ l, Measurable (H l))
    (hH : ∀ (l : ℕ) (e : PlaneRay) (T : ℝ), (-(l : ℝ)) ≤ T → e.geometricTo T →
      e.prefixTo (-(l : ℝ)) = H l (e.prefixTo T, T))
    (s : ℕ → ℕ → ℝ) (hs0 : ∀ Z : ℕ, (Z : ℝ) ≤ s Z 0) (hspos : ∀ Z n, 0 < s Z n)
    (μ : ℕ → ℕ → Measure AnnularCut) (hsel : ∀ Z, selectedTransitions p M (s Z) (μ Z))
    (hΦμ : ∀ Z l : ℕ, ∀ᵐ J ∂μ Z 0, (-(l : ℝ)) ≤ J.time → Φ l (H l (J.stub, J.time)) = β) :
    ∃ Z l₀ : ℕ, ∀ l ≥ l₀, (∀ᵐ J ∂μ Z 0, (-(l : ℝ)) ≤ J.time) ∧
      (μ Z 0).map (fun J => H l (J.stub, J.time)) ≪ canonicalStub p β (-(l : ℝ)) := by
  obtain ⟨s4, h4⟩ := h804 p M hp hM hm
  obtain ⟨⟨cr, s1, -, h1⟩, -⟩ := h801 p hp M hM hm
  obtain ⟨Z, hZ⟩ := exists_nat_ge (max s4 s1)
  have hs4 : s4 ≤ s Z 0 := (le_max_left _ _).trans (hZ.trans (hs0 Z))
  have hs1 : s1 ≤ s Z 0 := (le_max_right _ _).trans (hZ.trans (hs0 Z))
  obtain ⟨R, hR, ζ, ⟨hζfin, hζ⟩, -⟩ := h4 (s Z) (μ Z) hs4 (hsel Z)
  obtain ⟨L, hLm, hbind, hL⟩ := h805 p M hp hM hm (s Z) (μ Z) (hsel Z) R hR ζ hζ
  obtain ⟨hμp, hμae⟩ := (hsel Z).2.2.1 0
  set m0 := μ Z 0 with hm0
  -- the times of the cuts are bounded below
  set r : ℝ := Real.log ‖deriv (localCoord M.diskChart) 0‖ with hr
  obtain ⟨l1, hl1⟩ := exists_nat_ge (max 0 (s Z 0 + cr - r + 1))
  have htime : ∀ l ≥ l1, ∀ᵐ J ∂m0, (-(l : ℝ)) ≤ J.time := by
    intro l hl
    filter_upwards [hμae] with J hJ
    have hcl : (l1 : ℝ) ≤ l := by exact_mod_cast hl
    have h0 : (0 : ℝ) ≤ l := Nat.cast_nonneg l
    have hbig : s Z 0 + cr - r + 1 ≤ l := (le_max_right _ _).trans (hl1.trans hcl)
    have hest := (h1 J hJ.1 hJ.2.2.1 (by rw [hJ.2.2.2.1]; exact hs1)).1
    have hrad : J.radius = ‖deriv (localCoord M.diskChart) 0‖ := by
      unfold AnnularCut.radius; rw [hJ.2.2.1]
    rw [hrad, ← hr, hJ.2.2.2.1] at hest
    by_contra hlt
    rw [not_le] at hlt
    have he : Real.exp J.time ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
    have hcr : 0 ≤ cr := by
      by_contra hneg
      rw [not_le] at hneg
      have := (abs_nonneg _).trans hest
      exact absurd this (not_le.2 (mul_neg_of_neg_of_pos hneg (Real.exp_pos _)))
    have hce : cr * Real.exp J.time ≤ cr := by
      simpa using mul_le_mul_of_nonneg_left he hcr
    have := (abs_le.1 (hest.trans hce)).1
    linarith
  -- success probabilities
  have hsp01 : ∀ᵐ J ∂m0, J.successProbability p ≠ 0 ∧ J.successProbability p ≠ ⊤ ∧
      J.successProbability p ≤ 1 := by
    filter_upwards [hμae] with J hJ
    have := hGP J hJ.1
    have h1 : J.successProbability p ≤ 1 := by
      unfold AnnularCut.successProbability; exact prob_le_one
    exact ⟨hJ.2.2.2.2.1.ne', ne_top_of_le_ne_top ENNReal.one_ne_top h1, h1⟩
  have hspm : AEMeasurable (fun J : AnnularCut => J.successProbability p) m0 := by
    have hgm : AnnularCut.growthMeasurable p := by
      have : (ae m0).NeBot := ae_neBot.2 (IsProbabilityMeasure.ne_zero m0)
      obtain ⟨J, hJ⟩ := hμae.exists
      exact (h791 p J hp hJ.1 hJ.2.1 (hJ.2.2.1 ▸ hm)).2.2.2.2.2.2.1
    have hpair : Measurable fun J : AnnularCut => (J, s Z 0 / 2) := measurable_id.prodMk measurable_const
    have h := (hgm (m0.map (fun J => (J, s Z 0 / 2))) inferInstance ?_).2
    · exact h.comp_measurable hpair
    · refine (measurableEmbedding_prod_mk_right (s Z 0 / 2)).ae_map_iff.2 ?_
      have hZ0 : 0 < s Z 0 := hspos Z 0
      filter_upwards [hμae] with J hJ
      refine ⟨hJ.1, hJ.2.1, hJ.2.2.1 ▸ hm, show 0 < s Z 0 / 2 by linarith, ?_⟩
      show s Z 0 / 2 < J.modulus
      rw [hJ.2.2.2.1]; linarith
  obtain ⟨sp, hsp, hspe⟩ := hspm
  -- the marginal of the first cut
  have hpr : Measurable fun x : markedHistory M => x.1 0 := (measurable_pi_apply 0).comp measurable_fst
  have hRpr : R.map (fun x => x.1 0) = removeSelection p m0 := (hR.1 0).1
  have hrem : removeSelection p m0 ≪ m0 := withDensity_absolutelyContinuous _ _
  have hfsp : ∀ᵐ x ∂ R, (x.1 0).successProbability p = sp (x.1 0) ∧ sp (x.1 0) ≠ 0 ∧
      sp (x.1 0) ≤ 1 := by
    have h : ∀ᵐ J ∂ R.map (fun x => x.1 0), J.successProbability p = sp J ∧ sp J ≠ 0 ∧ sp J ≤ 1 := by
      rw [hRpr]
      refine hrem.ae_le ?_
      filter_upwards [hsp01, hspe] with J a b
      have b' : J.successProbability p = sp J := b
      exact ⟨b', by rw [← b']; exact a.1, by rw [← b']; exact a.2.2⟩
    exact ae_of_ae_map hpr.aemeasurable h
  set f : markedHistory M → ℝ≥0∞ := fun x => sp (x.1 0) with hf
  have hfm : Measurable f := hsp.comp hpr
  have hfe : (fun x : markedHistory M => (x.1 0).successProbability p) =ᵐ[R] f :=
    hfsp.mono fun x hx => hx.1
  set Dm := R.withDensity f with hDm
  have hDmap : Dm.map (fun x => x.1 0) = m0 := by
    rw [hDm, ← withDensity_congr_ae hfe]
    exact hR.2.2.2 0
  -- the statistic under the success weighted reference
  set l2 := l1 with hl2
  have hstat : ∀ᵐ x ∂ R, (∀ l ≥ l2, (-(l : ℝ)) ≤ (x.1 0).time ∧
      Φ l (H l ((x.1 0).stub, (x.1 0).time)) = β) ∧ (x.1 0).marked := by
    have hac : R ≪ Dm := withDensity_absolutelyContinuous' hfm.aemeasurable
      (hfsp.mono fun x hx => hx.2.1)
    refine hac.ae_le ?_
    have h : ∀ᵐ J ∂Dm.map (fun x => x.1 0), (∀ l ≥ l2, (-(l : ℝ)) ≤ J.time ∧
        Φ l (H l (J.stub, J.time)) = β) ∧ J.marked := by
      rw [hDmap]
      have hall : ∀ᵐ J ∂m0, ∀ l ≥ l2, (-(l : ℝ)) ≤ J.time ∧ Φ l (H l (J.stub, J.time)) = β := by
        refine ae_all_iff.2 fun l => ?_
        by_cases hl : l ≥ l2
        · filter_upwards [htime l hl, hΦμ Z l] with J a b _ using ⟨a, b a⟩
        · exact Eventually.of_forall fun J h => absurd h hl
      filter_upwards [hall, hμae] with J a b using ⟨a, b.1⟩
    exact ae_of_ae_map hpr.aemeasurable h
  have hR0ne : R ≠ 0 := by
    intro h0
    have : Dm = 0 := by rw [hDm, h0, withDensity_zero_left]
    rw [this, Measure.map_zero] at hDmap
    exact IsProbabilityMeasure.ne_zero m0 hDmap.symm
  -- the references
  have hbindae : ∀ {Q : markedHistory M → Prop}, (∀ᵐ x ∂ R, Q x) → ∀ᵐ c ∂ζ, ∀ᵐ x ∂L c, Q x := by
    intro Q hQ
    rw [hbind] at hQ
    exact Measure.ae_ae_of_ae_bind hLm hQ
  have hfec : ∀ᵐ c ∂ζ, ∀ᵐ x ∂L c, (x.1 0).successProbability p = f x := hbindae hfe
  have hfc : ∀ᵐ c ∂ζ, ∀ᵐ x ∂L c, sp (x.1 0) ≠ 0 ∧ sp (x.1 0) ≤ 1 :=
    hbindae (hfsp.mono fun x hx => hx.2)
  -- one reference
  have hone : ∀ᵐ c ∂ζ, c = β ∧ ∃ t₀ : ℝ, ∀ t ≤ t₀,
      durableInitial p M c t (normalize ((L c).withDensity f)) := by
    filter_upwards [hL, hbindae hstat, hfec, hfc] with c hc hst he hsp1
    obtain ⟨hLp, -, -, t₀, ht⟩ := hc
    have hw : (L c).withDensity (fun x => (x.1 0).successProbability p) = (L c).withDensity f :=
      withDensity_congr_ae he
    have hdur : ∀ t ≤ t₀, durableInitial p M c t (normalize ((L c).withDensity f)) := fun t h => by
      rw [← hw]; exact (ht t h).2.1
    refine ⟨?_, t₀, hdur⟩
    obtain ⟨l, hl⟩ := exists_nat_ge (max (l2 : ℝ) (-t₀))
    have hll : l ≥ l2 := by exact_mod_cast (le_max_left _ _).trans hl
    have htl : (-(l : ℝ)) ≤ t₀ := by
      have := (le_max_right (l2 : ℝ) (-t₀)).trans hl
      linarith
    set Q := normalize ((L c).withDensity f) with hQ
    have hWQ : Q ≪ L c := by
      rw [hQ]; unfold normalize
      exact Measure.smul_absolutelyContinuous.trans (withDensity_absolutelyContinuous _ _)
    have hQp : IsProbabilityMeasure Q := by
      have h0 : (L c).withDensity f univ ≠ 0 := by
        rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, Ne,
          lintegral_eq_zero_iff hfm]
        intro h
        have : (ae (L c)).NeBot := ae_neBot.2 (IsProbabilityMeasure.ne_zero (L c))
        obtain ⟨x, hx, hx'⟩ := (h.and hsp1).exists
        exact hx'.1 hx
      have h1 : (L c).withDensity f univ ≠ ⊤ := by
        rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
        refine ne_top_of_le_ne_top ENNReal.one_ne_top ?_
        calc ∫⁻ x, f x ∂L c ≤ ∫⁻ _, 1 ∂L c := lintegral_mono_ae (hsp1.mono fun x hx => hx.2)
          _ = 1 := by rw [lintegral_one, measure_univ]
      refine ⟨?_⟩
      rw [hQ]; unfold normalize
      rw [Measure.smul_apply, smul_eq_mul, ENNReal.inv_mul_cancel h0 h1]
    obtain ⟨hG, hdom⟩ := hdur _ htl
    have hGH : (fun x : markedHistory M => ((x.1 0).geometricRay).prefixTo (-(l : ℝ))) =ᵐ[Q]
        fun x => H l ((x.1 0).stub, (x.1 0).time) := by
      filter_upwards [hWQ.ae_le hst] with x hx
      obtain ⟨e, he, hstub, -⟩ := hx.2.2.2.2.2.2.2.2.1
      have hex : ∃ a : PlaneRay, a.geometricTo (x.1 0).time ∧ (x.1 0).stub = a.prefixTo (x.1 0).time :=
        ⟨e, he _, hstub⟩
      have hspec : ((x.1 0).geometricRay).geometricTo (x.1 0).time ∧
          (x.1 0).stub = ((x.1 0).geometricRay).prefixTo (x.1 0).time := Classical.epsilon_spec hex
      rw [hH l _ _ (hx.1 l hll).1 hspec.1, ← hspec.2]
    rw [Measure.map_congr hGH] at hdom
    have hHx : Measurable fun x : markedHistory M => H l ((x.1 0).stub, (x.1 0).time) :=
      (hHm l).comp ((cut_tuple.snd.fst.comp hpr).prodMk (cut_tuple.snd.snd.fst.comp hpr))
    have hc' : ∀ᵐ x ∂Q, Φ l (H l ((x.1 0).stub, (x.1 0).time)) = c := by
      have h : ∀ᵐ γ ∂Q.map (fun x => H l ((x.1 0).stub, (x.1 0).time)), Φ l γ = c :=
        hdom.ae_le (hΦc l c)
      exact ae_of_ae_map hHx.aemeasurable h
    have : (ae Q).NeBot := ae_neBot.2 (IsProbabilityMeasure.ne_zero Q)
    obtain ⟨x, hx1, hx2⟩ := (hc'.and (hWQ.ae_le hst)).exists
    exact hx1.symm.trans (hx2.1 l hll).2
  have hζ0 : ζ ≠ 0 := by
    intro h0
    apply hR0ne
    rw [hbind, h0, Measure.bind_zero_left]
  have : (ae ζ).NeBot := ae_neBot.2 hζ0
  have hβ : ∃ t₀ : ℝ, ∀ t ≤ t₀, durableInitial p M β t (normalize ((L β).withDensity f)) := by
    obtain ⟨c, hc⟩ := hone.exists
    exact hc.1 ▸ hc.2
  have hcβ : ∀ᵐ c ∂ζ, c = β := hone.mono fun c hc => hc.1
  have hζfinu : ζ univ ≠ ⊤ := by
    have h : ζ univ ≤ ζ (Icc (-(|β| + 1)) (|β| + 1)) := by
      refine measure_mono_ae (hcβ.mono fun c hc _ => ?_)
      rw [hc]
      exact ⟨by linarith [neg_abs_le β], by linarith [le_abs_self β]⟩
    exact ne_top_of_le_ne_top (hζfin _).ne h
  have hRL : R = ζ univ • L β := by
    refine Measure.ext fun S hS => ?_
    conv_lhs => rw [hbind]
    rw [Measure.bind_apply hS hLm, Measure.smul_apply, smul_eq_mul, mul_comm, ← lintegral_const]
    exact lintegral_congr_ae (hcβ.mono fun c hc => by simp only [hc])
  have hDL : Dm = ζ univ • (L β).withDensity f := by
    rw [hDm, hRL, withDensity_smul_measure]
  have hLDm : (L β).withDensity f ≠ 0 := by
    intro h0
    rw [h0, smul_zero] at hDL
    rw [hDL, Measure.map_zero] at hDmap
    exact IsProbabilityMeasure.ne_zero m0 hDmap.symm
  have hfin : (L β).withDensity f univ ≠ ⊤ := by
    intro htop
    have h1 : Dm univ = m0 univ := by rw [← hDmap, Measure.map_apply hpr MeasurableSet.univ, preimage_univ]
    rw [hDL, Measure.smul_apply, smul_eq_mul, htop, ENNReal.mul_top (by
      intro h
      exact hζ0 (Measure.measure_univ_eq_zero.1 h))] at h1
    exact measure_ne_top m0 univ h1.symm
  obtain ⟨t₀, hdur⟩ := hβ
  obtain ⟨l3, hl3⟩ := exists_nat_ge (max (l2 : ℝ) (-t₀))
  refine ⟨Z, l3, fun l hl => ?_⟩
  have hll : l ≥ l2 := by
    have : (l2 : ℝ) ≤ l := ((le_max_left _ _).trans hl3).trans (by exact_mod_cast hl)
    exact_mod_cast this
  have htl : (-(l : ℝ)) ≤ t₀ := by
    have h1 := (le_max_right (l2 : ℝ) (-t₀)).trans hl3
    have h2 : (l3 : ℝ) ≤ l := by exact_mod_cast hl
    linarith
  refine ⟨htime l hll, ?_⟩
  set Q := normalize ((L β).withDensity f) with hQ
  have hHx : Measurable fun x : markedHistory M => H l ((x.1 0).stub, (x.1 0).time) :=
    (hHm l).comp ((cut_tuple.snd.fst.comp hpr).prodMk (cut_tuple.snd.snd.fst.comp hpr))
  have hHJ : Measurable fun J : AnnularCut => H l (J.stub, J.time) :=
    (hHm l).comp (cut_tuple.snd.fst.prodMk cut_tuple.snd.snd.fst)
  have hWQ : (L β).withDensity f ≪ Q := by
    rw [hQ]; unfold normalize
    exact Measure.absolutelyContinuous_smul (ENNReal.inv_ne_zero.2 hfin)
  have hDQ : Dm ≪ Q := by
    rw [hDL]; exact Measure.smul_absolutelyContinuous.trans hWQ
  have hQD : Q ≪ Dm := by
    rw [hQ, hDL]; unfold normalize
    refine Measure.smul_absolutelyContinuous.trans (Measure.absolutelyContinuous_smul ?_)
    intro h
    exact hζ0 (Measure.measure_univ_eq_zero.1 h)
  obtain ⟨-, hdom⟩ := hdur _ htl
  have hGH : (fun x : markedHistory M => ((x.1 0).geometricRay).prefixTo (-(l : ℝ))) =ᵐ[Q]
      fun x => H l ((x.1 0).stub, (x.1 0).time) := by
    have hDR : Dm ≪ R := withDensity_absolutelyContinuous _ _
    filter_upwards [(hQD.trans hDR).ae_le hstat] with x hx
    obtain ⟨e, he, hstub, -⟩ := hx.2.2.2.2.2.2.2.2.1
    have hex : ∃ a : PlaneRay, a.geometricTo (x.1 0).time ∧ (x.1 0).stub = a.prefixTo (x.1 0).time :=
      ⟨e, he _, hstub⟩
    have hspec : ((x.1 0).geometricRay).geometricTo (x.1 0).time ∧
        (x.1 0).stub = ((x.1 0).geometricRay).prefixTo (x.1 0).time := Classical.epsilon_spec hex
    rw [hH l _ _ (hx.1 l hll).1 hspec.1, ← hspec.2]
  rw [Measure.map_congr hGH] at hdom
  have e : m0.map (fun J => H l (J.stub, J.time)) =
      Dm.map (fun x => H l ((x.1 0).stub, (x.1 0).time)) := by
    rw [← hDmap, Measure.map_map hHJ hpr]
    rfl
  rw [e]
  exact (hDQ.map hHx).trans hdom

/-! ### The root -/

set_option maxHeartbeats 1000000 in
theorem initial_root (h772 : T77_2) (h791 : T791) (h801 : T801) (h804 : T804) (h805 : T805M)
    (hRM : RetainedMeas) (hGB : ∀ p, p.good → GoodBorelAE p) (hGP : ∀ p, p.good → GaussianProb p)
    (hgb : ∀ p, p.good → GrowthAlong p) (hStat : StubStatistic) : InitialGivenObservation := by
  intro p hp j P hP s t R hbase
  have hR : OrderedResampling p P := hP.1
  have hPp : IsProbabilityMeasure P := hR.1
  obtain ⟨-, hfull, hok, hdeeper⟩ := hbase
  have hfm : Measurable (fun x : OuterTrial => x.full) := trial_tuple.snd.snd.snd.snd.fst
  have hom : Measurable (fun x : OuterTrial => x.observation) := trial_tuple.fst
  have hofm : Measurable (fun x : OuterTrial => (x.observation, x.full)) := hom.prodMk hfm
  have hRf : IsFiniteMeasure R := by
    have h1 : R.map OuterTrial.full univ = P.restrict {x | singleEnds x.1 s t} univ := by rw [hfull]
    rw [Measure.map_apply hfm MeasurableSet.univ, preimage_univ] at h1
    exact ⟨by rw [h1]; exact measure_lt_top _ _⟩
  by_cases hS0 : onSuccess R = 0
  · refine ⟨fun _ => univ, fun _ => 0, fun _ => MeasurableSet.univ, by rw [hS0]; rfl, fun k => ?_⟩
    rw [hS0, Measure.restrict_zero, Measure.map_zero]
    exact Measure.AbsolutelyContinuous.zero _
  set S := onSuccess R with hSdef
  have hSf : IsFiniteMeasure S := by rw [hSdef]; unfold onSuccess; infer_instance
  set ν := (normalize S).map (fun x => (x.observation, x.full)) with hνd
  have hSu : S univ ≠ 0 := fun h => hS0 (Measure.measure_univ_eq_zero.1 h)
  have hnS : IsProbabilityMeasure (normalize S) := by
    refine ⟨?_⟩
    unfold normalize
    rw [Measure.smul_apply, smul_eq_mul, ENNReal.inv_mul_cancel hSu (measure_ne_top S univ)]
  have hν : IsProbabilityMeasure ν := (Measure.isProbabilityMeasure_map_iff hofm.aemeasurable).2 hnS
  have hD : DeepTrials p ν := by
    refine ⟨hν, fun L => ?_⟩
    obtain ⟨R', hR'f, hR'ok, hR'mod, hR'law⟩ := hdeeper L
    refine ⟨R', hR'f, hR'ok, hR'mod, ?_⟩
    have hu : (R'.restrict {x | x.test = true}) univ = S univ := by
      have := congrArg (fun m : Measure (OuterObservation × DirectedPair) => m univ) hR'law
      simpa only [Measure.map_apply hofm MeasurableSet.univ, preimage_univ, hSdef, onSuccess] using this
    rw [hνd]
    unfold normalize
    rw [Measure.map_smul, Measure.map_smul, hu, hR'law]
    · rfl
    all_goals exact hofm.aemeasurable
  -- countably many experiments over the same observations, and the cut maps for them
  choose T hTf hTok hTmod hTlaw using fun n : ℕ => hD.2 (n : ℝ)
  -- almost-everywhere facts about the paths
  have hνP : ν.map Prod.snd ≪ P := by
    have e : ν.map Prod.snd = (normalize S).map (fun x => x.full) := by
      rw [hνd, Measure.map_map measurable_snd hofm]
      rfl
    have h1 : normalize S ≪ R :=
      (show normalize S ≪ S by unfold normalize; exact Measure.smul_absolutelyContinuous).trans
        (Measure.absolutelyContinuous_of_le (show S ≤ R from Measure.restrict_le_self))
    rw [e]
    refine (h1.map hfm).trans ?_
    rw [hfull]
    exact Measure.absolutelyContinuous_of_le Measure.restrict_le_self
  have hνae : ∀ {Q : DirectedPair → Prop}, (∀ᵐ y ∂P, Q y) → ∀ᵐ z ∂ν, Q z.2 := fun h =>
    ae_of_ae_map measurable_snd.aemeasurable (hνP.ae_le h)
  have hgeo : ∀ᵐ y ∂P, stubGeometry y.1 := by
    have h : ∀ᵐ x ∂(if false = true then P.map directedReverse else P), stubGeometry x.1 ∧ stubGeometry x.2 :=
      (h772 p P hp hR false).1
    rw [if_neg Bool.false_ne_true] at h
    exact h.mono fun y h => h.1
  have hsg : ∀ n, ∀ᵐ x ∂T n, x.success → stubGeometry x.full.1 := by
    intro n
    have := hTf n
    have hlaw : (normalize ((T n).restrict {x | x.test = true})).map (fun x => (x.observation, x.full)) = ν :=
      hTlaw n
    have h : ∀ᵐ z ∂ν, stubGeometry z.2.1 := hνae hgeo
    rw [← hlaw] at h
    have h' : ∀ᵐ x ∂normalize ((T n).restrict {x | x.test = true}), stubGeometry x.full.1 :=
      ae_of_ae_map hofm.aemeasurable h
    have hac : (T n).restrict {x | x.test = true} ≪ normalize ((T n).restrict {x | x.test = true}) := by
      unfold normalize
      exact Measure.absolutelyContinuous_smul (ENNReal.inv_ne_zero.2 (measure_ne_top _ _))
    filter_upwards [(ae_restrict_iff' test_set).1 (hac.ae_le h'), (hTok n).2.1] with x hx ht hs
    exact hx (ht.2 hs)
  have hnrP : ∀ᵐ y ∂P, Lib.N15_3R.NoReturn y.1 := by
    refine hR.2.1.mono fun y hy t ht ht0 hrun => ?_
    rcases ht.2.lt_or_eq with h1 | h1
    · exact Set.disjoint_left.1 hy.1.2.2 (mem_image_of_mem _ ⟨ht0, h1⟩) (Or.inl hrun)
    · have hfin : y.1.run 1 = pole := hy.1.2.1
      rw [h1, hfin] at hrun
      exact OnePoint.infty_ne_coe 0 hrun
  have hnr : ∀ n, ∀ᵐ x ∂T n, x.success → Lib.N15_3R.NoReturn x.full.1 := by
    intro n
    have := hTf n
    have hlaw : (normalize ((T n).restrict {x | x.test = true})).map (fun x => (x.observation, x.full)) = ν :=
      hTlaw n
    have h : ∀ᵐ z ∂ν, Lib.N15_3R.NoReturn z.2.1 := hνae hnrP
    rw [← hlaw] at h
    have h' : ∀ᵐ x ∂normalize ((T n).restrict {x | x.test = true}), Lib.N15_3R.NoReturn x.full.1 :=
      ae_of_ae_map hofm.aemeasurable h
    have hac : (T n).restrict {x | x.test = true} ≪ normalize ((T n).restrict {x | x.test = true}) := by
      unfold normalize
      exact Measure.absolutelyContinuous_smul (ENNReal.inv_ne_zero.2 (measure_ne_top _ _))
    filter_upwards [(ae_restrict_iff' test_set).1 (hac.ae_le h'), (hTok n).2.1] with x hx ht hs
    exact hx (ht.2 hs)
  obtain ⟨Ψ, cutAt, hΨ, hcut, halong⟩ := hgb p hp T hTf hTok hsg hnr
  have F : ∀ N : ℕ, Family p ν Ψ cutAt N := fun N =>
    (family p hp h791 ν hν Ψ cutAt (N : ℝ) (T N) (hTf N) (hTok N) (hTmod N) (hTlaw N)
      (fun s => (halong s N).mono fun x h a b => (h a b).1)
      (fun s => (halong s N).mono fun x h a b => (h a b).2.1)).some
  -- the stubs at the integer levels
  have hΓ : ∀ l : ℕ, AEMeasurable (fun x : DirectedPair => orderedPrefix x.1 (-(l : ℝ))) P := by
    intro l
    have h := (hRM p hp P hR (-(l : ℝ)) (-(l : ℝ)))
    exact measurable_fst.comp_aemeasurable h
  choose Γ hΓm hΓe using hΓ
  choose Φ hΦm hΦc hΦP using hStat p hp
  choose H hHm hH0 using fun l : ℕ => IGBlueprint.Lib.N81_2Fin.prefix_of_level (-(l : ℝ))
  have hH : ∀ (l : ℕ) (e : PlaneRay) (T : ℝ), (-(l : ℝ)) ≤ T → e.geometricTo T →
      e.prefixTo (-(l : ℝ)) = H l (e.prefixTo T, T) := fun l => hH0 l
  obtain ⟨κ, hκ⟩ := disint ν
  obtain ⟨sZ, hs0, hspos, hsel⟩ := selector_ae hp h791 h801 (hGB p hp)
    IGBlueprint.CrossBorel.crossingBorel (hGP p hp) hD hκ hΨ hcut F
  set m := ν.map Prod.fst with hmd
  -- the cuts are read along the paths
  have hread : ∀ Z l : ℕ, ∀ᵐ z ∂ν, (-(l : ℝ)) ≤ (cutAt (sZ Z 0) z).time →
      Γ l z.2 = H l ((cutAt (sZ Z 0) z).stub, (cutAt (sZ Z 0) z).time) := by
    intro Z l
    set n := ⌈sZ Z 0⌉₊ + 1 with hn
    have hlt : sZ Z 0 < (n : ℝ) := by
      have := Nat.le_ceil (sZ Z 0)
      rw [hn]; push_cast; linarith
    have hlaw : (normalize ((T n).restrict {x | x.test = true})).map (fun x => (x.observation, x.full)) = ν :=
      hTlaw n
    have hQm : MeasurableSet {z : OuterObservation × DirectedPair |
        (-(l : ℝ)) ≤ (cutAt (sZ Z 0) z).time →
          Γ l z.2 = H l ((cutAt (sZ Z 0) z).stub, (cutAt (sZ Z 0) z).time)} := by
      have h1 : Measurable fun z => (cutAt (sZ Z 0) z).time := cut_tuple.snd.snd.fst.comp (hcut _)
      have h2 : Measurable fun z => (cutAt (sZ Z 0) z).stub := cut_tuple.snd.fst.comp (hcut _)
      have h3 : MeasurableSet {z : OuterObservation × DirectedPair |
          Γ l z.2 = H l ((cutAt (sZ Z 0) z).stub, (cutAt (sZ Z 0) z).time)} :=
        measurableSet_eq_fun ((hΓm l).comp measurable_snd) ((hHm l).comp (h2.prodMk h1))
      have h4 : MeasurableSet {z : OuterObservation × DirectedPair |
          (-(l : ℝ)) ≤ (cutAt (sZ Z 0) z).time} := measurableSet_le measurable_const h1
      have e : {z : OuterObservation × DirectedPair | (-(l : ℝ)) ≤ (cutAt (sZ Z 0) z).time →
          Γ l z.2 = H l ((cutAt (sZ Z 0) z).stub, (cutAt (sZ Z 0) z).time)} =
          {z | (-(l : ℝ)) ≤ (cutAt (sZ Z 0) z).time}ᶜ ∪
            {z | Γ l z.2 = H l ((cutAt (sZ Z 0) z).stub, (cutAt (sZ Z 0) z).time)} := by
        ext z; simp only [mem_setOf_eq, mem_union, mem_compl_iff, imp_iff_not_or]
      rw [e]; exact h4.compl.union h3
    have hfacts : ∀ᵐ x ∂normalize ((T n).restrict {x | x.test = true}),
        stubGeometry x.full.1 ∧ Γ l x.full = orderedPrefix x.full.1 (-(l : ℝ)) := by
      have h : ∀ᵐ z ∂ν, stubGeometry z.2.1 ∧ Γ l z.2 = orderedPrefix z.2.1 (-(l : ℝ)) :=
        hνae (hgeo.and ((hΓe l).mono fun y h => h.symm))
      rw [← hlaw] at h
      exact ae_of_ae_map hofm.aemeasurable h
    have htrial : ∀ᵐ x ∂normalize ((T n).restrict {x | x.test = true}),
        (-(l : ℝ)) ≤ (cutAt (sZ Z 0) (x.observation, x.full)).time →
          Γ l x.full = H l ((cutAt (sZ Z 0) (x.observation, x.full)).stub,
            (cutAt (sZ Z 0) (x.observation, x.full)).time) := by
      have hac : normalize ((T n).restrict {x | x.test = true}) ≪ (T n).restrict {x | x.test = true} := by
        unfold normalize; exact Measure.smul_absolutelyContinuous
      have hsucc : ∀ᵐ x ∂T n, x.test = true → x.success := (hTok n).2.1.mono fun x h => h.1
      filter_upwards [hfacts, hac.ae_le (ae_restrict_mem test_set),
        hac.ae_le (ae_restrict_of_ae (halong (sZ Z 0) n)), hac.ae_le (ae_restrict_of_ae hsucc),
        hac.ae_le (ae_restrict_of_ae (hTmod n))] with x hx ht hal hsu hmod htime
      have hstub := (hal (hsu ht) ⟨hspos Z 0, hlt.trans (hmod ht)⟩).2.2 hx.1
      obtain ⟨-, hgen, -⟩ := hx.1
      rw [hx.2, hstub]
      exact hH l _ _ htime (hgen _)
    rw [← hlaw]
    exact (ae_map_iff hofm.aemeasurable hQm).2 htrial
  have hstatν : ∀ l : ℕ, ∀ᵐ z ∂ν, Φ l (Γ l z.2) = j.1 := fun l =>
    hνae (by
      filter_upwards [hΦP l j P hP, hΓe l] with y a b
      exact (congrArg (Φ l) b.symm).trans a)
  have hκread : ∀ᵐ M ∂m, ∀ Z l : ℕ, ∀ᵐ y ∂κ M, (-(l : ℝ)) ≤ (cutAt (sZ Z 0) (M, y)).time →
      Γ l y = H l ((cutAt (sZ Z 0) (M, y)).stub, (cutAt (sZ Z 0) (M, y)).time) :=
    ae_all_iff.2 fun Z => ae_all_iff.2 fun l => ae_fibres hκ (hread Z l)
  have hκstat : ∀ᵐ M ∂m, ∀ l : ℕ, ∀ᵐ y ∂κ M, Φ l (Γ l y) = j.1 :=
    ae_all_iff.2 fun l => ae_fibres hκ (hstatν l)
  -- the kernel of the stubs
  let k : Kernel OuterObservation DirectedPair := ⟨κ, hκ.2.1⟩
  have hk : IsMarkovKernel k := ⟨hκ.1⟩
  have hfinc : ∀ l : ℕ, IsFiniteMeasure (canonicalStub p j.1 (-(l : ℝ))) := by
    intro l
    have hρ : -2 < p.ρ := by
      have hl : 0 < lam p.q := by
        have : 0 < p.q := hp.1.1
        have : 0 < Real.sqrt p.q := Real.sqrt_pos.2 this
        unfold lam InteractingSLE.sleLambda
        exact div_pos Real.pi_pos this
      have e : p.ρ = p.r/lam p.q - 2 := by
        unfold PairParameters.ρ PairParameters.left PairParameters.right; ring
      have : 0 < p.r/lam p.q := div_pos (hp.2.1.trans hp.2.2) hl
      linarith
    have : IsProbabilityMeasure (wpLaw p.q p.ρ (-j.1/Real.sqrt p.q)) :=
      (Classical.epsilon_spec (IGBlueprint.Lib.N20_0.exists_planeLaw hp.1.1 hρ)).1
    unfold canonicalStub; infer_instance
  let E : ℕ → Set OuterObservation := fun l =>
    {M | (k.map (Γ l)) M ≪ (Kernel.const OuterObservation (canonicalStub p j.1 (-(l : ℝ)))) M}
  have hEm : ∀ l, MeasurableSet (E l) := by
    intro l
    have := hfinc l
    have : IsMarkovKernel (k.map (Γ l)) := Kernel.IsMarkovKernel.map k (hΓm l)
    exact Kernel.measurableSet_absolutelyContinuous _ _
  have hEmem : ∀ (l : ℕ) (M : OuterObservation),
      M ∈ E l ↔ (κ M).map (Γ l) ≪ canonicalStub p j.1 (-(l : ℝ)) := by
    intro l M
    show (k.map (Γ l)) M ≪ _ ↔ _
    rw [Kernel.map_apply _ (hΓm l), Kernel.const_apply]
    rfl
  have hcover : ∀ᵐ M ∂m, ∃ l : ℕ, M ∈ E l := by
    filter_upwards [hsel, hκread, hκstat] with M hsM hrM hstM
    have : IsProbabilityMeasure (κ M) := hκ.1 M
    have hcm : ∀ Z, Measurable fun y : DirectedPair => cutAt (sZ Z 0) (M, y) := fun Z =>
      (hcut _).comp measurable_prodMk_left
    have hHJ : ∀ l : ℕ, Measurable fun J : AnnularCut => H l (J.stub, J.time) := fun l =>
      (hHm l).comp (cut_tuple.snd.fst.prodMk cut_tuple.snd.snd.fst)
    have hΦμ : ∀ Z l : ℕ, ∀ᵐ J ∂cutKernel hκ hcut (sZ Z 0) M,
        (-(l : ℝ)) ≤ J.time → Φ l (H l (J.stub, J.time)) = j.1 := by
      intro Z l
      have hQm : MeasurableSet {J : AnnularCut |
          (-(l : ℝ)) ≤ J.time → Φ l (H l (J.stub, J.time)) = j.1} := by
        have h1 : MeasurableSet {J : AnnularCut | (-(l : ℝ)) ≤ J.time} :=
          measurableSet_le measurable_const cut_tuple.snd.snd.fst
        have h2 : MeasurableSet {J : AnnularCut | Φ l (H l (J.stub, J.time)) = j.1} :=
          ((hΦm l).comp (hHJ l)) (measurableSet_singleton j.1)
        have e : {J : AnnularCut | (-(l : ℝ)) ≤ J.time → Φ l (H l (J.stub, J.time)) = j.1} =
            {J | (-(l : ℝ)) ≤ J.time}ᶜ ∪ {J | Φ l (H l (J.stub, J.time)) = j.1} := by
          ext J; simp only [mem_setOf_eq, mem_union, mem_compl_iff, imp_iff_not_or]
        rw [e]; exact h1.compl.union h2
      refine (ae_map_iff (hcm Z).aemeasurable hQm).2 ?_
      filter_upwards [hrM Z l, hstM l] with y a b htime
      rw [← a htime]; exact b
    obtain ⟨Z, l₀, h⟩ := one_observation p hp h791 h801 h804 h805 (hGP p hp) M hsM.1 hsM.2.1 j.1 Φ hΦm
      (fun l c => hΦc l c) H hHm hH sZ hs0 hspos (fun Z n => cutKernel hκ hcut (sZ Z n) M) hsM.2.2 hΦμ
    refine ⟨l₀, (hEmem l₀ M).2 ?_⟩
    obtain ⟨htime, hdom⟩ := h l₀ le_rfl
    have htime' : ∀ᵐ y ∂κ M, (-(l₀ : ℝ)) ≤ (cutAt (sZ Z 0) (M, y)).time :=
      ae_of_ae_map (hcm Z).aemeasurable htime
    have e : (κ M).map (Γ l₀) =
        (cutKernel hκ hcut (sZ Z 0) M).map (fun J => H l₀ (J.stub, J.time)) := by
      show _ = ((κ M).map (fun y => cutAt (sZ Z 0) (M, y))).map _
      rw [Measure.map_map (hHJ l₀) (hcm Z)]
      refine Measure.map_congr ?_
      filter_upwards [hrM Z l₀, htime'] with y a b using a b
    rw [e]; exact hdom
  -- assembly
  have hSmap : ∀ᵐ x ∂S, ∃ l, x.observation ∈ E l := by
    have hac : S ≪ normalize S := by
      unfold normalize
      exact Measure.absolutelyContinuous_smul (ENNReal.inv_ne_zero.2 (measure_ne_top S univ))
    refine hac.ae_le ?_
    have e : m = (normalize S).map (fun x => x.observation) := by
      rw [hmd, hνd, Measure.map_map measurable_fst hofm]
      rfl
    rw [e] at hcover
    exact ae_of_ae_map hom.aemeasurable hcover
  refine ⟨fun l => {x | x.observation ∈ E l}, fun l => l, fun l => hom (hEm l), ?_, fun l => ?_⟩
  · refine measure_mono_null (fun x hx => ?_) (ae_iff.1 hSmap)
    simp only [mem_compl_iff, mem_iUnion, mem_setOf_eq] at hx ⊢
    exact hx
  set Sl := S.restrict {x | x.observation ∈ E l} with hSl
  have hSlS : Sl ≪ S := Measure.absolutelyContinuous_of_le Measure.restrict_le_self
  have hSn : S ≪ normalize S := by
    unfold normalize
    exact Measure.absolutelyContinuous_smul (ENNReal.inv_ne_zero.2 (measure_ne_top S univ))
  have hΓS : ∀ᵐ x ∂Sl, orderedPrefix x.full.1 (-(l : ℝ)) = Γ l x.full := by
    refine (hSlS.trans hSn).ae_le ?_
    have h : ∀ᵐ z ∂ν, orderedPrefix z.2.1 (-(l : ℝ)) = Γ l z.2 := hνae (hΓe l)
    rw [hνd] at h
    exact ae_of_ae_map hofm.aemeasurable h
  have hpair : Measurable fun x : OuterTrial => (Γ l x.full, x.observation) :=
    ((hΓm l).comp hfm).prodMk hom
  have hcongr : Sl.map (fun x => (orderedPrefix x.full.1 (-(l : ℝ)), x.observation)) =
      Sl.map (fun x => (Γ l x.full, x.observation)) :=
    Measure.map_congr (hΓS.mono fun x h => by simp only [h])
  show Sl.map _ ≪ (canonicalStub p j.1 (-(l : ℝ))).prod (Sl.map OuterTrial.observation)
  rw [hcongr]
  have := hfinc l
  have hSlf : IsFiniteMeasure Sl := by rw [hSl]; infer_instance
  refine Measure.AbsolutelyContinuous.mk fun T hT h0 => ?_
  set β := Sl.map OuterTrial.observation with hβ
  rw [Measure.prod_apply_symm hT, lintegral_eq_zero_iff (measurable_measure_prodMk_right hT)] at h0
  set B : Set OuterObservation := {M | canonicalStub p j.1 (-(l : ℝ)) ((fun γ => (γ, M)) ⁻¹' T) ≠ 0}
    with hB
  have hBm : MeasurableSet B := (measurable_measure_prodMk_right hT) (measurableSet_singleton 0).compl
  have hBβ : β B = 0 := ae_iff.1 h0
  have hSB : Sl {x | x.observation ∈ B} = 0 := by
    rw [hβ, Measure.map_apply hom hBm] at hBβ
    exact hBβ
  rw [Measure.map_apply hpair hT]
  have hgood : ∀ᵐ x ∂Sl, x.observation ∈ E l ∧ x.observation ∉ B :=
    (ae_restrict_mem (hom (hEm l))).and (measure_eq_zero_iff_ae_notMem.1 hSB)
  -- on the good observations the sections are null for the stub law
  have hZm : MeasurableSet {z : OuterObservation × DirectedPair |
      z.1 ∈ E l ∧ z.1 ∉ B → (Γ l z.2, z.1) ∉ T} := by
    have h1 : MeasurableSet {z : OuterObservation × DirectedPair | z.1 ∈ E l ∧ z.1 ∉ B} :=
      (measurable_fst (hEm l)).inter (measurable_fst hBm).compl
    have h2 : MeasurableSet {z : OuterObservation × DirectedPair | (Γ l z.2, z.1) ∈ T} :=
      (((hΓm l).comp measurable_snd).prodMk measurable_fst) hT
    have e : {z : OuterObservation × DirectedPair | z.1 ∈ E l ∧ z.1 ∉ B → (Γ l z.2, z.1) ∉ T} =
        {z | z.1 ∈ E l ∧ z.1 ∉ B}ᶜ ∪ {z | (Γ l z.2, z.1) ∈ T}ᶜ := by
      ext z; simp only [mem_setOf_eq, mem_union, mem_compl_iff, imp_iff_not_or]
    rw [e]; exact h1.compl.union h2.compl
  have hZν : ∀ᵐ z ∂ν, z.1 ∈ E l ∧ z.1 ∉ B → (Γ l z.2, z.1) ∉ T := by
    have hm' : Measurable fun M : OuterObservation => (κ M).map (Prod.mk M) := by
      refine Measure.measurable_of_measurable_coe _ fun A hA => ?_
      simp only [Measure.map_apply measurable_prodMk_left hA]
      exact Kernel.measurable_kernel_prodMk_left (κ := k) hA
    rw [ae_iff]
    conv_lhs => rw [hκ.2.2]
    have hZc := hZm.compl
    rw [compl_setOf] at hZc
    rw [Measure.bind_apply hZc hm'.aemeasurable]
    refine lintegral_eq_zero_of_ae_eq_zero (Eventually.of_forall fun M => ?_)
    show (κ M).map (Prod.mk M) _ = 0
    rw [Measure.map_apply measurable_prodMk_left hZc]
    by_cases hM : M ∈ E l ∧ M ∉ B
    · have h1 : canonicalStub p j.1 (-(l : ℝ)) ((fun γ => (γ, M)) ⁻¹' T) = 0 := by
        by_contra h; exact hM.2 h
      have h2 := (hEmem l M).1 hM.1 h1
      rw [Measure.map_apply (hΓm l) (measurable_prodMk_right hT)] at h2
      refine measure_mono_null (fun y hy => ?_) h2
      simp only [mem_preimage, mem_setOf_eq, Classical.not_imp, not_not] at hy
      exact hy.2
    · refine measure_mono_null (t := ∅) (fun y hy => ?_) measure_empty
      simp only [mem_preimage, mem_setOf_eq, Classical.not_imp, not_not] at hy
      exact (hM hy.1).elim
  have hZx : ∀ᵐ x ∂Sl, x.observation ∈ E l ∧ x.observation ∉ B → (Γ l x.full, x.observation) ∉ T := by
    refine (hSlS.trans hSn).ae_le ?_
    rw [hνd] at hZν
    exact ae_of_ae_map hofm.aemeasurable hZν
  refine measure_eq_zero_iff_ae_notMem.2 ?_
  filter_upwards [hgood, hZx] with x a b
  exact b a


end IGBlueprint.Root812I

#print axioms IGBlueprint.Root812I.initial_root

section ClockMod
set_option autoImplicit false
attribute [-instance] IGBlueprint.curveTopology
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical
namespace IGBlueprint.Lib.N36_2Fin
open IGBlueprint
local notation "I" => unitInterval

def NC (F : ℝ → Sph) : Prop := ∀ a ∈ I, ∀ b ∈ I, a < b → ∃ t ∈ Icc a b, F t ≠ F a

theorem raw_iso {p : RawCurve} (h : ∀ a b : I, a < b → ∃ t, a ≤ t ∧ t ≤ b ∧ p t ≠ p a) :
    ∃ e : I ≃o I, ∀ t, (Curve.ofRaw p).run (e t) = p t := by
  obtain ⟨t, -, -, ht⟩ := h 0 1 zero_lt_one
  have hL : 0 < Curve.clock p 1 := N5_2.clock_pos_of_ne p ht
  have hm : StrictMono (N4_3Rep.Phi p) := (N4_3Rep.Phi_mono p).strictMono_of_injective fun a b hab => by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hl | hl
    · obtain ⟨t, h1, h2, h3⟩ := h a b hl
      exact h3 (N1_1.const_of_Phi_eq hL hl.le hab ⟨h1, h2⟩)
    · obtain ⟨t, h1, h2, h3⟩ := h b a hl
      exact h3 (N1_1.const_of_Phi_eq hL hl.le hab.symm ⟨h1, h2⟩)
  refine ⟨hm.orderIsoOfSurjective _ (N4_3Rep.Phi_surj p hL), fun t => ?_⟩
  exact (N1_2.run_eq_rep _ _).trans (N1_1.rep_ofRaw_Phi hL t)

theorem exists_raw {F : ℝ → Sph} (hF : ContinuousOn F I) : ∃ p : RawCurve, (∀ t : I, p t = F t) ∧ Curve.ofFun F = Curve.ofRaw p := by
  refine ⟨⟨fun t => F t, hF.comp_continuous continuous_subtype_val fun t => t.2⟩, fun t => rfl, ?_⟩
  exact N17_2Chart.ofFun_eq fun t => rfl

theorem NC.raw {F : ℝ → Sph} (h : NC F) {p : RawCurve} (hp : ∀ t : I, p t = F t) :
    ∀ a b : I, a < b → ∃ t, a ≤ t ∧ t ≤ b ∧ p t ≠ p a := fun a b hab => by
  obtain ⟨t, ht, hne⟩ := h a a.2 b b.2 hab
  exact ⟨⟨t, a.2.1.trans ht.1, ht.2.trans b.2.2⟩, ht.1, ht.2, by rw [hp, hp]; exact hne⟩

theorem run_iso {F : ℝ → Sph} (hF : ContinuousOn F I) (h : NC F) : ∃ e : I ≃o I, ∀ t : I, (Curve.ofFun F).run (e t) = F t := by
  obtain ⟨p, hp, he⟩ := exists_raw hF
  obtain ⟨e, h1⟩ := raw_iso (h.raw hp)
  exact ⟨e, fun t => by rw [he, h1, hp]⟩

theorem rep_nc {A : Curve} (h : A.start ≠ A.finish) : NC A.run := by
  intro a ha b hb hab
  obtain ⟨t, h1, h2, h3⟩ := N1_1.rep_ne_on_interval A (N1_1.Lc_pos_of_ne h) (a := ⟨a, ha⟩) (b := ⟨b, hb⟩) hab
  refine ⟨t, ⟨h1, h2⟩, ?_⟩
  rw [N1_2.run_eq_rep, show a = ((⟨a, ha⟩ : I) : ℝ) from rfl, N1_2.run_eq_rep]
  exact h3

end IGBlueprint.Lib.N36_2Fin
end ClockMod

section N77_5RayCodeMod
set_option autoImplicit false
attribute [-instance] IGBlueprint.curveTopology

/-!
# Node 77.5: the capacity parametrisation of a curve is a Borel function of the curve

A generated plane ray is determined by its path, and the dependence is Borel: the capacity of the
initial piece `{0} ∪ η (-∞, q]` must be `q`, and this pins down the parametrisation.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology Metric
open TopologicalSpace (NonemptyCompacts)

namespace IGBlueprint.Lib.N77_5RayCode

open IGBlueprint IGBlueprint.Lib

local instance : BorelSpace Sph := ⟨rfl⟩

attribute [local instance] N21_3.ncSigma N21_3.ncBorel CurveBorel.sphMetric
  CurveBorel.sph_secondCountable

/-- The initial piece of a ray, with its starting point. -/
def initial (η : ℝ → ℂ) (q : ℝ) : Set ℂ := insert 0 (η '' Iic q)

/-- The paths which start at `0` and end at infinity. -/
def Ends : Set C(ℝ, ℂ) := {η | Tendsto η atBot (𝓝 0) ∧ Tendsto η atTop (Bornology.cobounded ℂ)}

theorem measurableSet_ends : MeasurableSet Ends := by
  have h1 : {η : C(ℝ, ℂ) | Tendsto η atBot (𝓝 0)} =
      ⋂ m : ℕ, ⋃ N : ℕ, ⋂ t : ℝ, ⋂ _ : t ≤ -(N : ℝ), {η : C(ℝ, ℂ) | ‖η t‖ ≤ 1 / ((m : ℝ) + 1)} := by
    ext η
    simp only [mem_setOf_eq, mem_iInter, mem_iUnion]
    constructor
    · intro h m
      have h0 := (tendsto_zero_iff_norm_tendsto_zero.1 h).eventually_le_const
        (show (0 : ℝ) < 1 / ((m : ℝ) + 1) by positivity)
      obtain ⟨a, ha⟩ := eventually_atBot.1 h0
      obtain ⟨N, hN⟩ := exists_nat_ge (-a)
      exact ⟨N, fun t ht => ha t (by linarith)⟩
    · intro h
      rw [Metric.tendsto_nhds]
      intro ε hε
      obtain ⟨m, hm⟩ := exists_nat_one_div_lt hε
      obtain ⟨N, hN⟩ := h m
      filter_upwards [eventually_le_atBot (-(N : ℝ))] with t ht
      rw [dist_zero_right]
      exact lt_of_le_of_lt (hN t ht) hm
  have h2 : {η : C(ℝ, ℂ) | Tendsto η atTop (Bornology.cobounded ℂ)} =
      ⋂ m : ℕ, ⋃ N : ℕ, ⋂ t : ℝ, ⋂ _ : (N : ℝ) ≤ t, {η : C(ℝ, ℂ) | (m : ℝ) ≤ ‖η t‖} := by
    ext η
    simp only [mem_setOf_eq, mem_iInter, mem_iUnion]
    rw [← tendsto_norm_atTop_iff_cobounded]
    constructor
    · intro h m
      obtain ⟨a, ha⟩ := eventually_atTop.1 (h.eventually_ge_atTop (m : ℝ))
      obtain ⟨N, hN⟩ := exists_nat_ge a
      exact ⟨N, fun t ht => ha t (le_trans hN ht)⟩
    · intro h
      rw [Filter.tendsto_atTop]
      intro b
      obtain ⟨m, hm⟩ := exists_nat_ge b
      obtain ⟨N, hN⟩ := h m
      filter_upwards [eventually_ge_atTop (N : ℝ)] with t ht
      exact le_trans hm (hN t ht)
  have hc (t : ℝ) : Continuous (fun η : C(ℝ, ℂ) => ‖η t‖) := (continuous_eval_const t).norm
  have hcl1 : ∀ m : ℕ, ∀ N : ℕ, IsClosed
      (⋂ t : ℝ, ⋂ _ : t ≤ -(N : ℝ), {η : C(ℝ, ℂ) | ‖η t‖ ≤ 1 / ((m : ℝ) + 1)}) := fun m N =>
    isClosed_iInter fun t => isClosed_iInter fun _ => isClosed_le (hc t) continuous_const
  have hcl2 : ∀ m : ℕ, ∀ N : ℕ, IsClosed
      (⋂ t : ℝ, ⋂ _ : (N : ℝ) ≤ t, {η : C(ℝ, ℂ) | (m : ℝ) ≤ ‖η t‖}) := fun m N =>
    isClosed_iInter fun t => isClosed_iInter fun _ => isClosed_le continuous_const (hc t)
  show MeasurableSet ({η : C(ℝ, ℂ) | Tendsto η atBot (𝓝 0)} ∩
    {η : C(ℝ, ℂ) | Tendsto η atTop (Bornology.cobounded ℂ)})
  refine MeasurableSet.inter ?_ ?_
  · rw [h1]
    exact MeasurableSet.iInter fun m => MeasurableSet.iUnion fun N => (hcl1 m N).measurableSet
  · rw [h2]
    exact MeasurableSet.iInter fun m => MeasurableSet.iUnion fun N => (hcl2 m N).measurableSet

/-! ## The initial pieces as compact sets -/

/-- The initial piece run through on the unit interval. -/
def run (η : ℝ → ℂ) (q : ℝ) (u : unitInterval) : ℂ :=
  if (u : ℝ) = 0 then 0 else η (q + Real.log u)

theorem continuous_run {η : ℝ → ℂ} (hη : Continuous η) (h0 : Tendsto η atBot (𝓝 0)) (q : ℝ) :
    Continuous (run η q) := by
  have h : Continuous fun x : ℝ => if x ≤ 0 then (0 : ℂ) else η (q + Real.log x) := by
    refine continuous_iff_continuousAt.2 fun x => ?_
    rcases lt_trichotomy x 0 with hx | hx | hx
    · refine (continuousAt_const (y := (0 : ℂ))).congr ?_
      filter_upwards [Iio_mem_nhds hx] with y hy
      rw [if_pos (le_of_lt hy)]
    · subst hx
      rw [continuousAt_iff_continuous_left_right]
      constructor
      · refine (continuousWithinAt_const (b := (0 : ℂ))).congr (fun y hy => ?_) (by simp)
        rw [if_pos (mem_Iic.1 hy)]
      · rw [← continuousWithinAt_Ioi_iff_Ici]
        have hl : Tendsto (fun y : ℝ => q + Real.log y) (𝓝[>] 0) atBot :=
          tendsto_atBot_add_const_left _ q Real.tendsto_log_nhdsGT_zero
        show Tendsto _ (𝓝[>] (0 : ℝ)) (𝓝 (if (0 : ℝ) ≤ 0 then (0 : ℂ) else η (q + Real.log 0)))
        rw [if_pos le_rfl]
        refine (h0.comp hl).congr' ?_
        filter_upwards [self_mem_nhdsWithin] with y hy
        rw [if_neg (not_le.2 hy)]
        rfl
    · have : ContinuousAt (fun y => η (q + Real.log y)) x :=
        hη.continuousAt.comp (continuousAt_const.add (Real.continuousAt_log hx.ne'))
      refine this.congr ?_
      filter_upwards [Ioi_mem_nhds hx] with y hy
      rw [if_neg (not_le.2 hy)]
  refine (h.comp continuous_subtype_val).congr fun u => ?_
  unfold run
  by_cases hu : (u : ℝ) = 0
  · simp [hu]
  · have : ¬ (u : ℝ) ≤ 0 := fun hle => hu (le_antisymm hle u.2.1)
    simp [hu, this]

theorem range_run (η : ℝ → ℂ) (q : ℝ) : range (run η q) = initial η q := by
  apply Subset.antisymm
  · rintro _ ⟨u, rfl⟩
    unfold run
    split_ifs with hu
    · exact mem_insert _ _
    · have hpos : 0 < (u : ℝ) := lt_of_le_of_ne u.2.1 (Ne.symm hu)
      refine mem_insert_of_mem _ ⟨_, ?_, rfl⟩
      have := Real.log_nonpos hpos.le u.2.2
      exact mem_Iic.2 (by linarith)
  · rintro z (rfl | ⟨t, ht, rfl⟩)
    · exact ⟨0, by simp [run]⟩
    · have hle : Real.exp (t - q) ≤ 1 := by
        rw [Real.exp_le_one_iff]
        have := mem_Iic.1 ht
        linarith
      refine ⟨⟨Real.exp (t - q), (Real.exp_pos _).le, hle⟩, ?_⟩
      unfold run
      rw [if_neg (Real.exp_pos _).ne', Real.log_exp]
      congr 1
      ring

theorem isCompact_initial {η : ℝ → ℂ} (hη : Continuous η) (h0 : Tendsto η atBot (𝓝 0)) (q : ℝ) :
    IsCompact (initial η q) := by
  rw [← range_run]
  exact isCompact_range (continuous_run hη h0 q)

/-- The initial piece as a compact set. -/
def piece (q : ℝ) (η : Ends) : NonemptyCompacts ℂ :=
  ⟨⟨initial η.1 q, isCompact_initial η.1.continuous η.2.1 q⟩, ⟨0, mem_insert _ _⟩⟩

/-- A finite stretch of the initial piece. -/
def stretch (q : ℝ) (n : ℕ) (η : C(ℝ, ℂ)) : NonemptyCompacts ℂ :=
  ⟨⟨insert 0 (η '' Icc (q - n) q), (isCompact_Icc.image η.continuous).insert 0⟩,
    ⟨0, mem_insert _ _⟩⟩

theorem continuous_stretch (q : ℝ) (n : ℕ) : Continuous (stretch q n) := by
  refine continuous_iff_continuousAt.2 fun η => ?_
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  have hu := (ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn.1
    (tendsto_id : Tendsto id (𝓝 η) (𝓝 η))) (Icc (q - n) q) isCompact_Icc
  have h := (Metric.tendstoUniformlyOn_iff.1 hu) (ε / 2) (by positivity)
  filter_upwards [h] with ζ hζ
  have hd : dist (stretch q n ζ) (stretch q n η) ≤ ε / 2 := by
    rw [Metric.NonemptyCompacts.dist_eq]
    refine hausdorffDist_le_of_mem_dist (by positivity) ?_ ?_
    · rintro x (rfl | ⟨t, ht, rfl⟩)
      · exact ⟨0, mem_insert _ _, by rw [dist_self]; positivity⟩
      · refine ⟨η t, mem_insert_of_mem _ ⟨t, ht, rfl⟩, ?_⟩
        rw [dist_comm]
        exact (hζ t ht).le
    · rintro x (rfl | ⟨t, ht, rfl⟩)
      · exact ⟨0, mem_insert _ _, by rw [dist_self]; positivity⟩
      · exact ⟨ζ t, mem_insert_of_mem _ ⟨t, ht, rfl⟩, (hζ t ht).le⟩
  exact lt_of_le_of_lt hd (by linarith)

theorem tendsto_stretch (q : ℝ) (η : Ends) :
    Tendsto (fun n => stretch q n η.1) atTop (𝓝 (piece q η)) := by
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  have h0 := Metric.tendsto_nhds.1 η.2.1 (ε / 2) (by positivity)
  obtain ⟨a, ha⟩ := eventually_atBot.1 h0
  obtain ⟨N, hN⟩ := exists_nat_ge (q - a)
  filter_upwards [eventually_ge_atTop N] with n hn
  have hn' : (N : ℝ) ≤ n := by exact_mod_cast hn
  have hd : dist (stretch q n η.1) (piece q η) ≤ ε / 2 := by
    rw [Metric.NonemptyCompacts.dist_eq]
    refine hausdorffDist_le_of_mem_dist (by positivity) ?_ ?_
    · intro x hx
      refine ⟨x, ?_, by rw [dist_self]; positivity⟩
      exact insert_subset_insert (image_mono (fun t ht => mem_Iic.2 ht.2)) hx
    · rintro x (rfl | ⟨t, ht, rfl⟩)
      · exact ⟨0, mem_insert _ _, by rw [dist_self]; positivity⟩
      · by_cases hq : q - n ≤ t
        · exact ⟨η.1 t, mem_insert_of_mem _ ⟨t, ⟨hq, ht⟩, rfl⟩, by rw [dist_self]; positivity⟩
        · refine ⟨0, mem_insert _ _, (ha t ?_).le⟩
          linarith [not_le.1 hq]
  exact lt_of_le_of_lt hd (by linarith)

theorem measurable_piece (q : ℝ) : Measurable (piece q) := by
  refine measurable_of_tendsto_metrizable (f := fun n (η : Ends) => stretch q n η.1)
    (fun n => ((continuous_stretch q n).comp continuous_subtype_val).measurable) ?_
  exact tendsto_pi_nhds.2 fun η => tendsto_stretch q η

/-! ## The path -/

/-- The path of a ray on the unit interval. -/
def rawFun (η : ℝ → ℂ) (u : unitInterval) : Sph :=
  if (u : ℝ) ≤ 0 then pt 0 else if (u : ℝ) < 1 then pt (η (Real.log ((u : ℝ) / (1 - u))))
    else pole

theorem continuous_rawFun {η : ℝ → ℂ} (hη : Continuous η) (h0 : Tendsto η atBot (𝓝 0))
    (h1 : Tendsto η atTop (Bornology.cobounded ℂ)) : Continuous (rawFun η) := by
  set F : ℝ → Sph := fun x => if x ≤ 0 then pt 0 else if x < 1 then
    pt (η (Real.log (x / (1 - x)))) else pole with hF
  have hpt : Continuous (pt : ℂ → Sph) := OnePoint.continuous_coe
  have hmid : ∀ x : ℝ, 0 < x → x < 1 →
      ContinuousAt (fun y => pt (η (Real.log (y / (1 - y))))) x := by
    intro x hx hx1
    have h1x : (0 : ℝ) < 1 - x := by linarith
    have hd : ContinuousAt (fun y : ℝ => y / (1 - y)) x :=
      continuousAt_id.div (continuousAt_const.sub continuousAt_id) h1x.ne'
    have hl : ContinuousAt (fun y : ℝ => Real.log (y / (1 - y))) x :=
      hd.log (div_pos hx h1x).ne'
    exact hpt.continuousAt.comp (hη.continuousAt.comp hl)
  have hzero : Tendsto (fun y : ℝ => pt (η (Real.log (y / (1 - y))))) (𝓝[>] 0) (𝓝 (pt 0)) := by
    have hd : Tendsto (fun y : ℝ => y / (1 - y)) (𝓝[>] 0) (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · have : ContinuousAt (fun y : ℝ => y / (1 - y)) 0 :=
          continuousAt_id.div (continuousAt_const.sub continuousAt_id) (by simp)
        simpa using this.tendsto.mono_left nhdsWithin_le_nhds
      · filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with y hy
        exact div_pos hy.1 (by linarith [hy.2])
    exact (hpt.tendsto 0).comp (h0.comp (Real.tendsto_log_nhdsGT_zero.comp hd))
  have hone : Tendsto (fun y : ℝ => pt (η (Real.log (y / (1 - y))))) (𝓝[<] 1) (𝓝 pole) := by
    have hd : Tendsto (fun y : ℝ => y / (1 - y)) (𝓝[<] 1) atTop := by
      have hs : Tendsto (fun y : ℝ => 1 - y) (𝓝[<] 1) (𝓝[>] 0) := by
        refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
        · have : Tendsto (fun y : ℝ => 1 - y) (𝓝 1) (𝓝 (1 - 1)) :=
            tendsto_const_nhds.sub tendsto_id
          simpa using this.mono_left nhdsWithin_le_nhds
        · filter_upwards [self_mem_nhdsWithin] with y hy
          exact sub_pos.2 (mem_Iio.1 hy)
      have hinv := tendsto_inv_nhdsGT_zero.comp hs
      have hid : Tendsto (fun y : ℝ => y) (𝓝[<] 1) (𝓝 1) := tendsto_id.mono_left nhdsWithin_le_nhds
      exact (Filter.Tendsto.pos_mul_atTop one_pos hid hinv).congr fun y => by
        simp [div_eq_mul_inv]
    have hcob : Tendsto (fun y : ℝ => η (Real.log (y / (1 - y)))) (𝓝[<] 1) (coclosedCompact ℂ) := by
      rw [coclosedCompact_eq_cocompact, ← cobounded_eq_cocompact]
      exact h1.comp (Real.tendsto_log_atTop.comp hd)
    exact OnePoint.tendsto_coe_infty.comp hcob
  have h : Continuous F := by
    refine continuous_iff_continuousAt.2 fun x => ?_
    rcases lt_trichotomy x 0 with hx | hx | hx
    · refine (continuousAt_const (y := pt 0)).congr ?_
      filter_upwards [Iio_mem_nhds hx] with y hy
      simp [hF, le_of_lt (mem_Iio.1 hy)]
    · subst hx
      rw [continuousAt_iff_continuous_left_right]
      constructor
      · refine (continuousWithinAt_const (b := pt 0)).congr (fun y hy => ?_) (by simp [hF])
        simp [hF, mem_Iic.1 hy]
      · rw [← continuousWithinAt_Ioi_iff_Ici]
        have h00 : F 0 = pt 0 := by simp [hF]
        show Tendsto F (𝓝[>] 0) (𝓝 (F 0))
        rw [h00]
        refine hzero.congr' ?_
        filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with y hy
        simp [hF, not_le.2 hy.1, hy.2]
    rcases lt_trichotomy x 1 with hx1 | hx1 | hx1
    · refine (hmid x hx hx1).congr ?_
      filter_upwards [Ioo_mem_nhds hx hx1] with y hy
      simp [hF, not_le.2 hy.1, hy.2]
    · subst hx1
      have h11 : F 1 = pole := by
        simp only [hF]
        rw [if_neg (by norm_num), if_neg (by norm_num)]
      rw [continuousAt_iff_continuous_left_right]
      constructor
      · rw [← continuousWithinAt_Iio_iff_Iic]
        show Tendsto F (𝓝[<] 1) (𝓝 (F 1))
        rw [h11]
        refine hone.congr' ?_
        filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num)] with y hy
        simp [hF, not_le.2 hy.1, hy.2]
      · refine (continuousWithinAt_const (b := pole)).congr (fun y hy => ?_) h11
        have hy' : 1 ≤ y := mem_Ici.1 hy
        simp only [hF]
        rw [if_neg (by linarith), if_neg (not_lt.2 hy')]
    · refine (continuousAt_const (y := pole)).congr ?_
      filter_upwards [Ioi_mem_nhds hx1] with y hy
      have hy' : 1 < y := hy
      simp only [hF]
      rw [if_neg (by linarith), if_neg (not_lt.2 hy'.le)]
  exact (h.comp continuous_subtype_val).congr fun u => rfl

/-- The path as a parametrised curve. -/
def raw (η : Ends) : RawCurve :=
  ⟨rawFun η.1, continuous_rawFun η.1.continuous η.2.1 η.2.2⟩

theorem measurable_raw : Measurable raw := by
  refine ContinuousMap.measurable_iff_eval.2 fun u => ?_
  change Measurable fun η : Ends => rawFun η.1 u
  unfold rawFun
  split_ifs
  · exact measurable_const
  · exact (OnePoint.continuous_coe.comp
      ((continuous_eval_const _).comp continuous_subtype_val)).measurable
  · exact measurable_const

theorem path_eq (e : PlaneRay) (η : Ends) (he : ⇑η.1 = e.η) : e.path = Curve.ofRaw (raw η) := by
  unfold PlaneRay.path Curve.ofFun
  congr 1
  have hraw : ∀ u : unitInterval, raw η u = (fun t : ℝ => if t ≤ 0 then pt 0 else if t < 1 then
      pt (e.η (Real.log (t / (1 - t)))) else pole) u := by
    intro u
    change rawFun η.1 u = _
    rw [he]
    rfl
  have hs := Classical.epsilon_spec (p := fun p : RawCurve => ∀ u : unitInterval, p u =
    (fun t : ℝ => if t ≤ 0 then pt 0 else if t < 1 then
      pt (e.η (Real.log (t / (1 - t)))) else pole) u) ⟨raw η, hraw⟩
  exact ContinuousMap.ext fun u => (hs u).trans (hraw u).symm

/-- Curves at matching cost zero have the same initial images. -/
theorem initial_images {f g : RawCurve} (h : matchCost f g = 0) (s : unitInterval) :
    ∃ σ : unitInterval, f '' Iic s = g '' Iic σ := by
  have hex : ∀ n : ℕ, ∃ e : unitInterval ≃o unitInterval,
      ∀ u, sdist (f u) (g (e u)) < 1 / ((n : ℝ) + 1) := by
    intro n
    have hlt : matchCost f g < 1 / ((n : ℝ) + 1) := by rw [h]; positivity
    unfold matchCost at hlt
    obtain ⟨r, ⟨e, rfl⟩, hr⟩ := exists_lt_of_csInf_lt
      (show {r | ∃ e : unitInterval ≃o unitInterval,
        r = sSup (range fun u => sdist (f u) (g (e u)))}.Nonempty from
        ⟨_, OrderIso.refl _, rfl⟩) hlt
    refine ⟨e, fun u => lt_of_le_of_lt (le_csSup ?_ (mem_range_self u)) hr⟩
    exact ⟨Real.pi, by rintro _ ⟨v, rfl⟩; exact CurveBorel.sdist_le_pi _ _⟩
  choose e he using hex
  obtain ⟨σ, -, φ, hφ, hσ⟩ := isCompact_univ.tendsto_subseq (x := fun n => e n s)
    fun _ => mem_univ _
  have hlim : ∀ (u : ℕ → unitInterval) (a b : unitInterval) (ψ : ℕ → ℕ), StrictMono ψ →
      Tendsto u atTop (𝓝 a) → Tendsto (fun n => e (ψ n) (u n)) atTop (𝓝 b) → f a = g b := by
    intro u a b ψ hψ hu hv
    have h1 : Tendsto (fun n => dist (f (u n)) (g (e (ψ n) (u n)))) atTop
        (𝓝 (dist (f a) (g b))) :=
      ((f.continuous.tendsto a).comp hu).dist ((g.continuous.tendsto b).comp hv)
    have h2 : Tendsto (fun n => dist (f (u n)) (g (e (ψ n) (u n)))) atTop (𝓝 0) := by
      refine squeeze_zero (fun _ => dist_nonneg) (fun n => ?_)
        tendsto_one_div_add_atTop_nhds_zero_nat
      refine le_trans (CurveBorel.dist_le_sdist _ _) (le_trans (he (ψ n) (u n)).le ?_)
      have : (n : ℝ) ≤ ψ n := by exact_mod_cast hψ.id_le n
      exact one_div_le_one_div_of_le (by positivity) (by linarith)
    exact dist_eq_zero.1 (tendsto_nhds_unique h1 h2)
  refine ⟨σ, Subset.antisymm ?_ ?_⟩
  · rintro _ ⟨u, hu, rfl⟩
    obtain ⟨b, -, ψ, hψ, hb⟩ := isCompact_univ.tendsto_subseq (x := fun n => e (φ n) u)
      fun _ => mem_univ _
    have hbσ : b ≤ σ := le_of_tendsto_of_tendsto' hb (hσ.comp hψ.tendsto_atTop)
      fun n => (e (φ (ψ n))).monotone hu
    refine ⟨b, hbσ, ?_⟩
    exact (hlim (fun _ => u) u b (φ ∘ ψ) (hφ.comp hψ) tendsto_const_nhds hb).symm
  · rintro _ ⟨v, hv, rfl⟩
    rcases lt_or_eq_of_le (mem_Iic.1 hv) with hlt | heq
    · have hev : ∀ᶠ n in atTop, v ≤ e (φ n) s :=
        (hσ.eventually (Ioi_mem_nhds hlt)).mono fun _ hn => le_of_lt hn
      obtain ⟨N, hN⟩ := eventually_atTop.1 hev
      set u : ℕ → unitInterval := fun n => (e (φ (n + N))).symm v with hu
      have hus : ∀ n, u n ≤ s := by
        intro n
        have := (e (φ (n + N))).symm.monotone (hN (n + N) (by omega))
        simpa [hu] using this
      obtain ⟨a, -, ψ, hψ, ha⟩ := isCompact_univ.tendsto_subseq (x := u) fun _ => mem_univ _
      have has : a ≤ s := le_of_tendsto' ha fun n => hus _
      refine ⟨a, has, ?_⟩
      refine hlim (u ∘ ψ) a v (fun n => φ (ψ n + N)) (fun i j hij => hφ ?_) ha ?_
      · have := hψ hij; omega
      · refine tendsto_const_nhds.congr fun n => ?_
        simp [hu]
    · subst heq
      exact ⟨s, mem_Iic.2 le_rfl, hlim (fun _ => s) s v φ hφ tendsto_const_nhds hσ⟩

/-! ## The parametrisation is pinned down by the capacities -/

/-- A Borel version of the capacity. -/
def cap : NonemptyCompacts ℂ → ℝ := Classical.choose N24_3.exists_measurable_hullCapacity

theorem measurable_cap : Measurable cap :=
  (Classical.choose_spec N24_3.exists_measurable_hullCapacity).1

theorem cap_eq {K : NonemptyCompacts ℂ} (hK : K ∈ N23_1.ExteriorHull) :
    cap K = N23_1.hullCapacity K :=
  (Classical.choose_spec N24_3.exists_measurable_hullCapacity).2 hK

/-- Rays which leave `0` at once, with each rational initial piece of the right capacity. -/
def Clocked : Set Ends :=
  {η | ∀ q : ℚ, (∃ t : ℚ, (t : ℝ) ≤ q ∧ η.1 t ≠ 0) ∧ cap (piece q η) = q}

theorem measurableSet_clocked : MeasurableSet Clocked := by
  have h : Clocked = ⋂ q : ℚ, (⋃ t : ℚ, ⋃ _ : (t : ℝ) ≤ q, {η : Ends | η.1 t ≠ 0}) ∩
      {η : Ends | cap (piece q η) = q} := by
    ext η
    simp [Clocked]
  rw [h]
  refine MeasurableSet.iInter fun q => MeasurableSet.inter ?_ ?_
  · refine MeasurableSet.iUnion fun t => MeasurableSet.iUnion fun _ => ?_
    exact (isOpen_ne_fun ((continuous_eval_const _).comp continuous_subtype_val)
      continuous_const).measurableSet
  · exact measurableSet_eq_fun (measurable_cap.comp (measurable_piece q)) measurable_const

theorem piece_mem {η : Ends} {q : ℝ} (hn : ∃ t : ℝ, t ≤ q ∧ η.1 t ≠ 0) :
    piece q η ∈ N23_1.ExteriorHull := by
  have hc := continuous_run η.1.continuous η.2.1 q
  have hcp : Continuous fun u => (pt (run η.1 q u) : Sph) := OnePoint.continuous_coe.comp hc
  have himg : pt '' (piece q η : Set ℂ) = range fun u => pt (run η.1 q u) := by
    change pt '' initial η.1 q = _
    rw [← range_run, ← range_comp]
    rfl
  refine N23_1.mem_exteriorHull_of_continuum (mem_insert _ _) ?_ ?_ ?_
  · rw [himg]
    exact isConnected_range hcp
  · obtain ⟨t, ht, h0⟩ := hn
    refine ⟨pt 0, ⟨0, mem_insert _ _, rfl⟩, pt (η.1 t), ⟨_, mem_insert_of_mem _ ⟨t, ht, rfl⟩, rfl⟩,
      fun h => h0 (OnePoint.coe_injective h).symm⟩
  · rw [himg]
    have hq : IsQuotientMap (rangeFactorization fun u => pt (run η.1 q u)) :=
      IsQuotientMap.of_surjective_continuous rangeFactorization_surjective
        (hcp.subtype_mk _)
    haveI : LocallyPathConnectedSpace unitInterval :=
      (convex_Icc (0 : ℝ) 1).locallyPathConnectedSpace
    exact hq.locallyConnectedSpace

theorem capacity_mono {K L : NonemptyCompacts ℂ} (hK : K ∈ N23_1.ExteriorHull)
    (hL : L ∈ N23_1.ExteriorHull) (h : (K : Set ℂ) ⊆ L) :
    N23_1.hullCapacity K ≤ N23_1.hullCapacity L := by
  have hsub : unboundedComp (L : Set ℂ) ⊆ unboundedComp (K : Set ℂ) :=
    connectedComponentIn_mono _ (compl_subset_compl.2 (image_mono h))
  rcases hsub.eq_or_ssubset with he | hs
  · have h1 := N23_1.reciprocal_hullChart hK
    have h2 := N23_1.reciprocal_hullChart hL
    have h1' : reciprocalDisk (L : Set ℂ) (N23_1.hullCapacity K) (N23_1.hullChart K) := by
      unfold reciprocalDisk at h1 ⊢
      rwa [he]
    exact (N26_1.reciprocalDisk_time_unique hL.1 h1' h2).le
  · exact (N24_3.hullCapacity_lt hK hL hs).le

theorem eq_of_path_eq {η ζ : Ends} (hη : η ∈ Clocked) (hζ : ζ ∈ Clocked)
    (h : Curve.ofRaw (raw η) = Curve.ofRaw (raw ζ)) : η = ζ := by
  have hm : ∀ (ξ : Ends), ξ ∈ Clocked → ∀ q : ℚ, piece q ξ ∈ N23_1.ExteriorHull ∧
      N23_1.hullCapacity (piece q ξ) = q := by
    intro ξ hξ q
    obtain ⟨⟨t, ht, h0⟩, hc⟩ := hξ q
    have hmem := piece_mem (η := ξ) (q := q) ⟨t, ht, h0⟩
    exact ⟨hmem, (cap_eq hmem).symm.trans hc⟩
  have himg : ∀ (ξ : Ends) (q : ℝ) (u : unitInterval),
      (u : ℝ) = Real.exp q / (1 + Real.exp q) → raw ξ '' Iic u = pt '' initial ξ.1 q := by
    intro ξ q u hu
    have he := Real.exp_pos q
    have hu1 : (u : ℝ) < 1 := by rw [hu, div_lt_one (by positivity)]; linarith
    apply Subset.antisymm
    · rintro _ ⟨v, hv, rfl⟩
      change rawFun ξ.1 v ∈ _
      have hvu : (v : ℝ) ≤ u := hv
      unfold rawFun
      split_ifs with h0 h1
      · exact ⟨0, mem_insert _ _, rfl⟩
      · have hv0 : (0 : ℝ) < v := not_le.1 h0
        refine ⟨_, mem_insert_of_mem _ ⟨_, ?_, rfl⟩, rfl⟩
        have h1v : (0 : ℝ) < 1 - v := by linarith
        have hle : (v : ℝ) / (1 - v) ≤ Real.exp q := by
          rw [div_le_iff₀ h1v]
          rw [hu, le_div_iff₀ (by positivity)] at hvu
          nlinarith
        have := Real.log_le_log (div_pos hv0 h1v) hle
        rw [Real.log_exp] at this
        exact this
      · exact absurd (lt_of_le_of_lt hvu hu1) h1
    · rintro _ ⟨z, (rfl | ⟨t, ht, rfl⟩), rfl⟩
      · refine ⟨0, u.2.1, ?_⟩
        change rawFun ξ.1 0 = pt 0
        simp [rawFun]
      · have het := Real.exp_pos t
        have hle : Real.exp t ≤ Real.exp q := Real.exp_le_exp.2 ht
        have hv1 : Real.exp t / (1 + Real.exp t) < 1 := by
          rw [div_lt_one (by positivity)]; linarith
        have hv0 : 0 < Real.exp t / (1 + Real.exp t) := by positivity
        refine ⟨⟨Real.exp t / (1 + Real.exp t), hv0.le, hv1.le⟩, ?_, ?_⟩
        · change Real.exp t / (1 + Real.exp t) ≤ (u : ℝ)
          rw [hu, div_le_div_iff₀ (by positivity) (by positivity)]
          nlinarith
        · change rawFun ξ.1 _ = _
          unfold rawFun
          rw [if_neg (not_le.2 hv0), if_pos hv1]
          have h2 : (Real.exp t / (1 + Real.exp t)) / (1 - Real.exp t / (1 + Real.exp t)) =
              Real.exp t := by
            have : (1 : ℝ) + Real.exp t ≠ 0 := by positivity
            field_simp
            ring
          change pt (ξ.1 (Real.log ((Real.exp t / (1 + Real.exp t)) /
            (1 - Real.exp t / (1 + Real.exp t))))) = pt (ξ.1 t)
          rw [h2, Real.log_exp]
  have hmc := matchCost_eq_zero_of_ofRaw_eq h
  have hsame : ∀ q : ℚ, initial η.1 q = initial ζ.1 q := by
    intro q
    have he := Real.exp_pos (q : ℝ)
    set u : unitInterval := ⟨Real.exp q / (1 + Real.exp q), by positivity,
      by rw [div_le_one (by positivity)]; linarith⟩ with hu
    obtain ⟨v, hv⟩ := initial_images hmc u
    rw [himg η q u rfl] at hv
    have hv1 : (v : ℝ) < 1 := by
      refine lt_of_le_of_ne v.2.2 fun h1 => ?_
      have : (pole : Sph) ∈ raw ζ '' Iic v := by
        refine ⟨v, mem_Iic.2 le_rfl, ?_⟩
        change rawFun ζ.1 v = pole
        unfold rawFun
        rw [h1, if_neg (by norm_num), if_neg (by norm_num)]
      rw [← hv] at this
      obtain ⟨z, -, hz⟩ := this
      exact OnePoint.coe_ne_infty z hz
    have hv0 : 0 < (v : ℝ) := by
      refine lt_of_le_of_ne v.2.1 fun h0 => ?_
      obtain ⟨⟨t, ht, hne⟩, -⟩ := hη q
      have : pt (η.1 t) ∈ raw ζ '' Iic v := by
        rw [← hv]
        exact ⟨_, mem_insert_of_mem _ ⟨t, ht, rfl⟩, rfl⟩
      obtain ⟨w, hw, hwz⟩ := this
      have hw0 : (w : ℝ) ≤ 0 := by
        have : (w : ℝ) ≤ v := hw
        linarith
      change rawFun ζ.1 w = _ at hwz
      unfold rawFun at hwz
      rw [if_pos hw0] at hwz
      exact hne (OnePoint.coe_injective hwz).symm
    have h1v : (0 : ℝ) < 1 - v := by linarith
    set σ := Real.log ((v : ℝ) / (1 - v)) with hσ
    have hvσ : (v : ℝ) = Real.exp σ / (1 + Real.exp σ) := by
      rw [hσ, Real.exp_log (div_pos hv0 h1v)]
      have : (1 : ℝ) - v ≠ 0 := h1v.ne'
      field_simp
      ring
    rw [himg ζ σ v hvσ] at hv
    have hK : initial η.1 q = initial ζ.1 σ :=
      OnePoint.coe_injective.image_injective hv
    have hσq : σ = q := by
      obtain ⟨hmem, hc⟩ := hm η hη q
      refine le_antisymm ?_ ?_
      · by_contra hlt
        obtain ⟨r, hr1, hr2⟩ := exists_rat_btwn (not_le.1 hlt)
        obtain ⟨hmr, hcr⟩ := hm ζ hζ r
        have hsub : (piece r ζ : Set ℂ) ⊆ piece q η := by
          change initial ζ.1 r ⊆ initial η.1 q
          rw [hK]
          exact insert_subset_insert (image_mono (Iic_subset_Iic.2 hr2.le))
        have := capacity_mono hmr hmem hsub
        rw [hc, hcr] at this
        exact absurd hr1 (not_lt.2 this)
      · by_contra hlt
        obtain ⟨r, hr1, hr2⟩ := exists_rat_btwn (not_le.1 hlt)
        obtain ⟨hmr, hcr⟩ := hm ζ hζ r
        have hsub : (piece q η : Set ℂ) ⊆ piece r ζ := by
          change initial η.1 q ⊆ initial ζ.1 r
          rw [hK]
          exact insert_subset_insert (image_mono (Iic_subset_Iic.2 hr1.le))
        have := capacity_mono hmem hmr hsub
        rw [hc, hcr] at this
        exact absurd hr2 (not_lt.2 this)
    rw [hK, hσq]
  refine Subtype.ext (ContinuousMap.ext fun s => ?_)
  refine eq_of_forall_dist_le fun ε hε => ?_
  have hη' := Metric.continuousAt_iff.1 (η.1.continuous.continuousAt (x := s)) (ε / 2) (by positivity)
  have hζ' := Metric.continuousAt_iff.1 (ζ.1.continuous.continuousAt (x := s)) (ε / 2) (by positivity)
  obtain ⟨d1, hd1, h1⟩ := hη'
  obtain ⟨d2, hd2, h2⟩ := hζ'
  have hd : 0 < min d1 d2 := lt_min hd1 hd2
  obtain ⟨a, ha1, ha2⟩ := exists_rat_btwn (show s - min d1 d2 < s by linarith)
  obtain ⟨b, hb1, hb2⟩ := exists_rat_btwn (show s < s + min d1 d2 by linarith)
  have hne : ¬ initial η.1 b ⊆ initial η.1 a := by
    intro hsub
    have h3 := capacity_mono (hm η hη b).1 (hm η hη a).1 hsub
    rw [(hm η hη b).2, (hm η hη a).2] at h3
    have : (b : ℝ) ≤ a := h3
    linarith
  obtain ⟨z, hzb, hza⟩ := not_subset.1 hne
  have hfind : ∀ ξ : Ends, z ∈ initial ξ.1 b → z ∉ initial ξ.1 a →
      ∃ t : ℝ, (a : ℝ) < t ∧ t ≤ b ∧ ξ.1 t = z := by
    intro ξ hb ha
    rcases hb with rfl | ⟨t, ht, rfl⟩
    · exact absurd (mem_insert _ _) ha
    · exact ⟨t, not_le.1 fun hle => ha (mem_insert_of_mem _ ⟨t, hle, rfl⟩), ht, rfl⟩
  obtain ⟨t, hta, htb, htz⟩ := hfind η hzb hza
  obtain ⟨t', hta', htb', htz'⟩ := hfind ζ (hsame b ▸ hzb) (hsame a ▸ hza)
  have hclose : ∀ r : ℝ, (a : ℝ) < r → r ≤ b → dist r s < min d1 d2 := by
    intro r hr1 hr2
    rw [Real.dist_eq, abs_sub_lt_iff]
    constructor <;> linarith
  have e1 := h1 (lt_of_lt_of_le (hclose t hta htb) (min_le_left _ _))
  have e2 := h2 (lt_of_lt_of_le (hclose t' hta' htb') (min_le_right _ _))
  rw [htz, dist_comm] at e1
  rw [htz'] at e2
  calc dist (η.1 s) (ζ.1 s) ≤ dist (η.1 s) z + dist z (ζ.1 s) := dist_triangle _ _ _
    _ ≤ ε := by linarith

/-! ## Generated rays -/

theorem continuous_of_generated {e : PlaneRay} (he : e.generated) : Continuous e.η :=
  continuous_iff_continuousAt.2 fun s =>
    ((he (s + 1)).2.2.1).continuousAt (Iic_mem_nhds (by linarith))

theorem reciprocal_of_generated {e : PlaneRay} (he : e.generated) (s : ℝ) :
    reciprocalDisk (initial e.η s) s (exteriorInverse (initial e.η s) s) :=
  ((he s).2.2.2 s le_rfl).2.1.1

theorem clocked_of_generated {e : PlaneRay} (he : e.generated) (η : Ends) (hη : ⇑η.1 = e.η) :
    η ∈ Clocked := by
  have hrec : ∀ s : ℝ, reciprocalDisk (piece s η : Set ℂ) s
      (exteriorInverse (piece s η : Set ℂ) s) := by
    intro s
    change reciprocalDisk (initial η.1 s) s (exteriorInverse (initial η.1 s) s)
    rw [hη]
    exact reciprocal_of_generated he s
  intro q
  have hmem : piece q η ∈ N23_1.ExteriorHull := ⟨mem_insert _ _, q, hrec q⟩
  refine ⟨?_, (cap_eq hmem).trans (N27_1.hullCapacity_eq (hrec q) (mem_insert _ _))⟩
  by_contra hno
  push Not at hno
  have hzero : ∀ s : ℝ, s ≤ q → initial η.1 s = {0} := by
    intro s hs
    have hz : ∀ t : ℝ, t ≤ q → η.1 t = 0 := by
      have hcl : IsClosed {t : ℝ | η.1 t = 0} := isClosed_eq η.1.continuous continuous_const
      intro t ht
      have hsub : Iio (q : ℝ) ⊆ closure (Iio (q : ℝ) ∩ range ((↑) : ℚ → ℝ)) :=
        Rat.denseRange_cast.open_subset_closure_inter isOpen_Iio
      have h2 : closure (Iio (q : ℝ) ∩ range ((↑) : ℚ → ℝ)) ⊆ {t : ℝ | η.1 t = 0} := by
        refine hcl.closure_subset_iff.2 ?_
        rintro _ ⟨hx, r, rfl⟩
        exact hno r (le_of_lt hx)
      have h3 := closure_mono (hsub.trans h2)
      rw [closure_Iio, hcl.closure_eq] at h3
      exact h3 ht
    apply Subset.antisymm
    · rintro z (rfl | ⟨t, ht, rfl⟩)
      · rfl
      · exact hz t (le_trans ht hs)
    · rintro z rfl
      exact mem_insert _ _
  have h1 : reciprocalDisk ({0} : Set ℂ) q (exteriorInverse (piece q η : Set ℂ) q) := by
    have := hrec q
    change reciprocalDisk (initial η.1 q) q _ at this
    rwa [hzero q le_rfl] at this
  have h2 : reciprocalDisk ({0} : Set ℂ) ((q : ℝ) - 1)
      (exteriorInverse (piece ((q : ℝ) - 1) η : Set ℂ) ((q : ℝ) - 1)) := by
    have := hrec ((q : ℝ) - 1)
    change reciprocalDisk (initial η.1 ((q : ℝ) - 1)) _ _ at this
    rwa [hzero _ (by linarith)] at this
  have := N26_1.reciprocalDisk_time_unique (mem_singleton 0) h1 h2
  linarith

/-- **The capacity parametrisation of a ray is a Borel function of its path.** -/
theorem exists_measurable_capRay :
    ∃ ψ : Curve → C(ℝ, ℂ), Measurable ψ ∧ ∀ e : PlaneRay, e.generated →
      Tendsto e.η atTop (Bornology.cobounded ℂ) → ⇑(ψ e.path) = e.η := by
  haveI : StandardBorelSpace Ends := measurableSet_ends.standardBorel
  haveI : StandardBorelSpace Clocked := measurableSet_clocked.standardBorel
  have hf : Measurable fun η : Clocked => Curve.ofRaw (raw η.1) :=
    CurveBorel.continuous_ofRaw.measurable.comp (measurable_raw.comp measurable_subtype_coe)
  have hinj : Function.Injective fun η : Clocked => Curve.ofRaw (raw η.1) := fun η ζ h =>
    Subtype.ext (eq_of_path_eq η.2 ζ.2 h)
  have hemb := hf.measurableEmbedding hinj
  obtain ⟨ψ, hψ, hcomp⟩ := hemb.exists_measurable_extend
    (g := fun η : Clocked => (η.1.1 : C(ℝ, ℂ)))
    (measurable_subtype_coe.comp measurable_subtype_coe) (fun _ => ⟨0⟩)
  refine ⟨ψ, hψ, fun e he hinf => ?_⟩
  let η : Ends := ⟨⟨e.η, continuous_of_generated he⟩, (he 0).1, hinf⟩
  have hη : η ∈ Clocked := clocked_of_generated he η rfl
  have h := congrFun hcomp ⟨η, hη⟩
  rw [path_eq e η rfl]
  change ⇑(ψ (Curve.ofRaw (raw η))) = e.η
  rw [show ψ (Curve.ofRaw (raw η)) = η.1 from h]
  rfl

end IGBlueprint.Lib.N77_5RayCode


end
end N77_5RayCodeMod

section N77_5RayMeasMod
set_option autoImplicit false
attribute [-instance] IGBlueprint.curveTopology

/-!
# Node 77.5: measurability of what is read on the capacity ray of a curve

On proper curves with stub geometry the capacity ray, its initial pieces and the time of a tip are
functions of the curve which are measurable for every completed law.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology
open scoped Real Classical

namespace IGBlueprint.Lib.N77_5RayMeas

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N77_5RayCode

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable

local instance : BorelSpace Sph := ⟨rfl⟩

/-! ## The ray -/

/-- Every level has a time of the curve where the initial piece of the ray ends. -/
theorem prefix_nonempty {A : Curve} (h : stubGeometry A) (s : ℝ) :
    {t ∈ unitInterval | A.part 0 t = (coordinateRay A).prefixTo s}.Nonempty := by
  have hm : StrictMono ((coordinateRay A).capTime A) := h.2.2.2.1
  have h0 : ∀ u, 0 ≤ (coordinateRay A).capTime A u := fun u =>
    Real.sInf_nonneg fun t ht => ht.1.1
  have hpos : 0 < (coordinateRay A).capTime A s := (h0 (s - 1)).trans_lt (hm (by linarith))
  rcases Set.eq_empty_or_nonempty
    {t ∈ unitInterval | A.part 0 t = (coordinateRay A).prefixTo s} with he | hne
  · rw [PlaneRay.capTime, he, Real.sInf_empty] at hpos
    exact absurd hpos (lt_irrefl 0)
  · exact hne

/-- The ray of a proper curve runs off to infinity. -/
theorem tendsto_ray {A : Curve} (hA : A ∈ properCurves) (h : stubGeometry A) :
    Tendsto (coordinateRay A).η atTop (Bornology.cobounded ℂ) := by
  have hg : (coordinateRay A).generated := h.2.1
  have hlim : Tendsto ((coordinateRay A).capTime A) atTop (𝓝 1) := h.2.2.2.2.2.2.1
  choose τ hτ using prefix_nonempty h
  have hle : ∀ s, (coordinateRay A).capTime A s ≤ τ s := fun s =>
    csInf_le ⟨0, fun t ht => ht.1.1⟩ (hτ s)
  have hτ1 : Tendsto τ atTop (𝓝 1) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le hlim tendsto_const_nhds hle fun s => (hτ s).1.2
  have hrun : ∀ s, A.run (τ s) = pt ((coordinateRay A).η s) := by
    intro s
    rw [← N31_6.finish_part A 0 (τ s), (hτ s).2, N27_1.PrefixState.finish_prefixTo hg]
  have h1 : Tendsto (fun s => pt ((coordinateRay A).η s)) atTop (𝓝 (A.run 1)) :=
    (((N17_2Window.continuous_run A).tendsto 1).comp hτ1).congr hrun
  have h2 : A.run 1 = pole := hA.2.1
  rw [h2] at h1
  rw [Metric.cobounded_eq_cocompact, ← coclosedCompact_eq_cocompact, ← OnePoint.comap_coe_nhds_infty,
    tendsto_comap_iff]
  exact h1

/-- The capacity ray as a Borel function of the curve. -/
def rayη : Curve → C(ℝ, ℂ) := Classical.choose exists_measurable_capRay

theorem measurable_rayη : Measurable rayη := (Classical.choose_spec exists_measurable_capRay).1

theorem rayη_eq {A : Curve} (hA : A ∈ properCurves) (h : stubGeometry A) :
    ⇑(rayη A) = (coordinateRay A).η := by
  have h1 := (Classical.choose_spec exists_measurable_capRay).2 (coordinateRay A) h.2.1
    (tendsto_ray hA h)
  have h2 : (coordinateRay A).path = A := h.1
  rw [h2] at h1
  exact h1

theorem rayη_mem {A : Curve} (hA : A ∈ properCurves) (h : stubGeometry A) : rayη A ∈ N77_5RayCode.Ends := by
  have he := rayη_eq hA h
  have hg : (coordinateRay A).generated := h.2.1
  refine ⟨?_, ?_⟩
  · rw [he]; exact (hg 0).1
  · rw [he]; exact tendsto_ray hA h

/-! ## The initial pieces -/

/-- The initial piece of a ray as a parametrised curve. -/
def prefRaw (η : N77_5RayCode.Ends) (s : ℝ) : RawCurve :=
  ⟨fun u => pt (N77_5RayCode.run η.1 s u),
    OnePoint.continuous_coe.comp (continuous_run η.1.continuous η.2.1 s)⟩

/-- The initial piece, for all continuous maps. -/
def pref (s : ℝ) (η : C(ℝ, ℂ)) : Curve :=
  if h : η ∈ N77_5RayCode.Ends then Curve.ofRaw (prefRaw ⟨η, h⟩ s) else default

theorem measurable_pref (s : ℝ) : Measurable (pref s) := by
  refine Measurable.dite (s := N77_5RayCode.Ends) (f := fun η : N77_5RayCode.Ends => Curve.ofRaw (prefRaw η s))
    (g := fun _ => default) ?_ measurable_const measurableSet_ends
  refine CurveBorel.continuous_ofRaw.measurable.comp ?_
  refine ContinuousMap.measurable_iff_eval.2 fun u => ?_
  change Measurable fun η : N77_5RayCode.Ends => (pt (N77_5RayCode.run η.1 s u) : Sph)
  unfold N77_5RayCode.run
  split_ifs
  · exact measurable_const
  · exact (OnePoint.continuous_coe.comp
      ((continuous_eval_const _).comp continuous_subtype_val)).measurable

theorem pref_eq (s : ℝ) (e : PlaneRay) (η : C(ℝ, ℂ)) (hη : η ∈ N77_5RayCode.Ends) (he : ⇑η = e.η) :
    pref s η = e.prefixTo s := by
  unfold pref
  rw [dif_pos hη]
  unfold PlaneRay.prefixTo Curve.ofFun
  congr 1
  have hraw : ∀ u : unitInterval, prefRaw ⟨η, hη⟩ s u = (fun t : ℝ => if t ≤ 0 then pt 0 else
      pt (e.η (s + Real.log t))) u := by
    intro u
    change pt (N77_5RayCode.run η s u) = _
    unfold N77_5RayCode.run
    by_cases hu : (u : ℝ) = 0
    · simp [hu]
    · have h0 : ¬ (u : ℝ) ≤ 0 := fun hle => hu (le_antisymm hle u.2.1)
      simp [hu, h0, he]
  have hs := Classical.epsilon_spec (p := fun p : RawCurve => ∀ u : unitInterval, p u =
    (fun t : ℝ => if t ≤ 0 then pt 0 else pt (e.η (s + Real.log t))) u) ⟨_, hraw⟩
  exact ContinuousMap.ext fun u => (hraw u).trans (hs u).symm

/-- The initial piece as a Borel function of the curve. -/
def prefMap (s : ℝ) (A : Curve) : Curve := pref s (rayη A)

theorem measurable_prefMap (s : ℝ) : Measurable (prefMap s) :=
  (measurable_pref s).comp measurable_rayη

theorem prefMap_eq {A : Curve} (hA : A ∈ properCurves) (h : stubGeometry A) (s : ℝ) :
    prefMap s A = orderedPrefix A s :=
  pref_eq s _ _ (rayη_mem hA h) (rayη_eq hA h)

/-- The tip at a level, as a Borel function of the curve. -/
def tipMap (s : ℝ) (A : Curve) : ℂ := rayη A s

theorem measurable_tipMap (s : ℝ) : Measurable (tipMap s) :=
  (continuous_eval_const s).measurable.comp measurable_rayη

theorem tipMap_eq {A : Curve} (hA : A ∈ properCurves) (h : stubGeometry A) (s : ℝ) :
    tipMap s A = (coordinateRay A).η s :=
  congrFun (rayη_eq hA h) s

/-! ## The times -/

/-- The first time of the curve where the initial piece ends. -/
def capMap (s : ℝ) (A : Curve) : ℝ := sInf {t ∈ unitInterval | A.part 0 t = prefMap s A}

theorem capMap_eq {A : Curve} (hA : A ∈ properCurves) (h : stubGeometry A) (s : ℝ) :
    capMap s A = (coordinateRay A).capTime A s := by
  unfold capMap PlaneRay.capTime
  rw [prefMap_eq hA h s]
  rfl

section
variable {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω]
  (P : Measure Ω) [IsFiniteMeasure P] {A : Ω → Curve}

theorem nullMeasurable_fst {T : Set (Ω × ℝ)} (hT : MeasurableSet T) :
    NullMeasurableSet (Prod.fst '' T) P := by
  letI := upgradeStandardBorel Ω
  exact N36_3.nullMeasurableSet_of_analytic P (hT.analyticSet_image measurable_fst)

theorem aemeasurable_capMap (hA : Measurable A) (s : ℝ)
    (h : ∀ᵐ x ∂P, A x ∈ properCurves ∧ stubGeometry (A x)) :
    AEMeasurable (fun x => capMap s (A x)) P := by
  refine NullMeasurable.aemeasurable ?_
  refine measurable_of_Iio (δ := NullMeasurableSpace Ω P) fun c => ?_
  set T : Set (Ω × ℝ) := {q | q.2 ∈ unitInterval ∧
    (A q.1).part 0 q.2 = prefMap s (A q.1) ∧ q.2 < c} with hTdef
  have hT : MeasurableSet T := by
    refine (measurableSet_Icc.preimage measurable_snd).inter (MeasurableSet.inter ?_
      (measurableSet_lt measurable_snd measurable_const))
    have h1 : Measurable fun q : Ω × ℝ => (A q.1).part 0 q.2 :=
      CurveMeas.measurable_part.comp
        ((hA.comp measurable_fst).prodMk (measurable_const.prodMk measurable_snd))
    exact measurableSet_eq_fun h1 ((measurable_prefMap s).comp (hA.comp measurable_fst))
  refine (nullMeasurable_fst P hT).congr ?_
  filter_upwards [h] with x hx
  have hne : {t ∈ unitInterval | (A x).part 0 t = prefMap s (A x)}.Nonempty := by
    rw [prefMap_eq hx.1 hx.2]
    exact prefix_nonempty hx.2 s
  have hbd : BddBelow {t ∈ unitInterval | (A x).part 0 t = prefMap s (A x)} :=
    ⟨0, fun t ht => ht.1.1⟩
  refine propext ?_
  change x ∈ Prod.fst '' T ↔ capMap s (A x) < c
  unfold capMap
  rw [csInf_lt_iff hbd hne]
  constructor
  · rintro ⟨q, hq, rfl⟩
    exact ⟨q.2, ⟨hq.1, hq.2.1⟩, hq.2.2⟩
  · rintro ⟨t, ht, htc⟩
    exact ⟨(x, t), ⟨ht.1, ht.2, htc⟩, rfl⟩

/-- Whether the curve is at a point once, at a given time, is measurable for the completed law. -/
theorem nullMeasurableSet_once (hA : Measurable A) {z : Ω → Sph} (hz : AEMeasurable z P)
    {c : Ω → ℝ} (hc : AEMeasurable c P) :
    NullMeasurableSet {x | (A x).times (z x) = {c x}} P := by
  set z' := hz.mk z with hz'
  set c' := hc.mk c with hc'
  have hzm : Measurable z' := hz.measurable_mk
  have hcm : Measurable c' := hc.measurable_mk
  have hrun : Measurable fun q : Ω × ℝ => (A q.1).run q.2 :=
    N27_4.measurable_curve_run_uncurry.comp (measurable_snd.prodMk (hA.comp measurable_fst))
  have hrc : Measurable fun x => (A x).run (c' x) :=
    N27_4.measurable_curve_run_uncurry.comp (hcm.prodMk hA)
  set T : Set (Ω × ℝ) := {q | q.2 ∈ unitInterval ∧ (A q.1).run q.2 = z' q.1 ∧ q.2 ≠ c' q.1}
    with hTdef
  have hT : MeasurableSet T := by
    refine (measurableSet_Icc.preimage measurable_snd).inter (MeasurableSet.inter ?_ ?_)
    · exact measurableSet_eq_fun hrun (hzm.comp measurable_fst)
    · exact (measurableSet_eq_fun measurable_snd (hcm.comp measurable_fst)).compl
  have h1 : MeasurableSet {x | c' x ∈ unitInterval ∧ (A x).run (c' x) = z' x} :=
    (measurableSet_Icc.preimage hcm).inter (measurableSet_eq_fun hrc hzm)
  refine (h1.nullMeasurableSet.diff (nullMeasurable_fst P hT)).congr ?_
  filter_upwards [hz.ae_eq_mk, hc.ae_eq_mk] with x hx1 hx2
  refine propext ?_
  change (x ∈ {x | c' x ∈ unitInterval ∧ (A x).run (c' x) = z' x} ∧ x ∉ Prod.fst '' T) ↔
    (A x).times (z x) = {c x}
  rw [show z x = z' x from hx1, show c x = c' x from hx2, eq_singleton_iff_unique_mem]
  refine and_congr Iff.rfl ⟨fun h t ht => ?_, fun h hmem => ?_⟩
  · by_contra hne
    exact h ⟨(x, t), ⟨ht.1, ht.2, hne⟩, rfl⟩
  · obtain ⟨q, hq, rfl⟩ := hmem
    exact hq.2.2 (h q.2 ⟨hq.1, hq.2.1⟩)

end

/-! ## The winding between two times -/

/-- The `k`-th of `n` equal steps from `t` to `u`. -/
def node (t u : ℝ) (n k : ℕ) : ℝ := t + k * ((u - t) / n)

/-- The variation of the argument, read on finer and finer steps. -/
def wind (A : Curve) (t u : ℝ) : ℝ :=
  limsup (fun n : ℕ => ∑ k ∈ Finset.range n,
    (value (A.run (node t u n (k + 1))) / value (A.run (node t u n k))).arg) atTop

theorem measurable_wind {Ω : Type*} [MeasurableSpace Ω] {A : Ω → Curve} {t u : Ω → ℝ}
    (hA : Measurable A) (ht : Measurable t) (hu : Measurable u) :
    Measurable fun x => wind (A x) (t x) (u x) := by
  refine Measurable.limsup fun n => Finset.measurable_sum _ fun k _ => ?_
  have h : ∀ j : ℕ, Measurable fun x => value ((A x).run (node (t x) (u x) n j)) := by
    intro j
    refine N1_1.measurable_value.comp (N27_4.measurable_curve_run_uncurry.comp
      (Measurable.prodMk ?_ hA))
    exact ht.add (measurable_const.mul ((hu.sub ht).div_const _))
  exact Complex.measurable_arg.comp ((h (k + 1)).div (h k))

theorem value_ne {A : Curve} {θ : ℝ → ℝ} (hθ : A.argLift θ) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    value (A.run t) ≠ 0 ∧ value (A.run t) = ‖value (A.run t)‖ * cis (θ t) := by
  obtain ⟨h1, h2, h3⟩ := hθ.2 t ht
  have hne : value (A.run t) ≠ 0 := by
    intro h0
    revert h1 h2 h0
    induction A.run t using OnePoint.rec with
    | infty => exact fun h1 _ _ => h1 rfl
    | coe z =>
      intro _ h2 h0
      have : z = 0 := h0
      exact h2 (by rw [this]; rfl)
  refine ⟨hne, ?_⟩
  have hn : (‖value (A.run t)‖ : ℂ) ≠ 0 := by
    exact_mod_cast (norm_pos_iff.2 hne).ne'
  rw [h3, mul_div_cancel₀ _ hn]

theorem wind_eq {A : Curve} {θ : ℝ → ℝ} (hθ : A.argLift θ) {t u : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1)
    (hu : u ∈ Ioo (0 : ℝ) 1) : wind A t u = θ u - θ t := by
  have hsub : uIcc t u ⊆ Ioo (0 : ℝ) 1 := (convex_Ioo 0 1).ordConnected.uIcc_subset ht hu
  have huc := isCompact_uIcc.uniformContinuousOn_of_continuous (hθ.1.mono hsub)
  obtain ⟨δ, hδ, hδθ⟩ := Metric.uniformContinuousOn_iff.1 huc π Real.pi_pos
  have hmem : ∀ n k : ℕ, n ≠ 0 → k ≤ n → node t u n k ∈ uIcc t u := by
    intro n k hn hk
    have hn' : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
    have hr0 : (0 : ℝ) ≤ k / n := by positivity
    have hr1 : (k : ℝ) / n ≤ 1 := by
      rw [div_le_one hn']; exact_mod_cast hk
    rw [← segment_eq_uIcc]
    refine ⟨1 - (k : ℝ) / n, (k : ℝ) / n, by linarith, hr0, by ring, ?_⟩
    unfold node
    simp only [smul_eq_mul]
    ring
  have hev : ∀ᶠ n : ℕ in atTop, (∑ k ∈ Finset.range n,
      (value (A.run (node t u n (k + 1))) / value (A.run (node t u n k))).arg) = θ u - θ t := by
    obtain ⟨N, hN⟩ := exists_nat_gt (|u - t| / δ)
    filter_upwards [eventually_gt_atTop N] with n hn
    have hn0 : n ≠ 0 := by omega
    have hn' : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn0
    have hstep : |u - t| / n < δ := by
      rw [div_lt_iff₀ hn']
      rw [div_lt_iff₀ hδ] at hN
      have : (N : ℝ) < n := by exact_mod_cast hn
      nlinarith
    have hterm : ∀ k ∈ Finset.range n,
        (value (A.run (node t u n (k + 1))) / value (A.run (node t u n k))).arg =
          θ (node t u n (k + 1)) - θ (node t u n k) := by
      intro k hk
      have hk' := Finset.mem_range.1 hk
      have ha := hmem n k hn0 hk'.le
      have hb := hmem n (k + 1) hn0 hk'
      obtain ⟨ha0, ha1⟩ := value_ne hθ (hsub ha)
      obtain ⟨hb0, hb1⟩ := value_ne hθ (hsub hb)
      have hd : dist (node t u n (k + 1)) (node t u n k) < δ := by
        have : node t u n (k + 1) - node t u n k = (u - t) / n := by
          unfold node; push_cast; ring
        rw [Real.dist_eq, this, abs_div, Nat.abs_cast]
        exact hstep
      have hθd := hδθ _ hb _ ha hd
      rw [Real.dist_eq, abs_lt] at hθd
      set a := node t u n k
      set b := node t u n (k + 1)
      have hr : 0 < ‖value (A.run b)‖ / ‖value (A.run a)‖ :=
        div_pos (norm_pos_iff.2 hb0) (norm_pos_iff.2 ha0)
      have hq : value (A.run b) / value (A.run a) =
          ((‖value (A.run b)‖ / ‖value (A.run a)‖ : ℝ) : ℂ) *
            (Complex.cos ((θ b - θ a : ℝ) : ℂ) + Complex.sin ((θ b - θ a : ℝ) : ℂ) * Complex.I) := by
        rw [← Complex.exp_mul_I]
        conv_lhs => rw [hb1, ha1]
        unfold cis
        rw [Complex.ofReal_div, Complex.ofReal_sub, sub_mul, Complex.exp_sub, mul_div_mul_comm]
      rw [hq, Complex.arg_real_mul _ hr, Complex.arg_cos_add_sin_mul_I ⟨hθd.1, hθd.2.le⟩]
    rw [Finset.sum_congr rfl hterm, Finset.sum_range_sub (fun k => θ (node t u n k))]
    have h1 : node t u n n = u := by
      unfold node
      rw [mul_div_cancel₀ _ hn'.ne']
      ring
    have h0 : node t u n 0 = t := by
      unfold node; simp
    rw [h1, h0]
  unfold wind
  rw [limsup_congr hev, limsup_const]

/-- A proper curve has a continuous argument between its ends. -/
theorem exists_argLift {A : Curve} (hA : A ∈ properCurves) : ∃ θ : ℝ → ℝ, A.argLift θ := by
  have hav : ∀ t ∈ Ioo (0 : ℝ) 1, A.run t ≠ pole ∧ A.run t ≠ pt 0 := by
    intro t ht
    have h : A.run t ∈ A.openTrace := ⟨t, ht, rfl⟩
    refine ⟨fun h0 => ?_, fun h0 => ?_⟩
    · exact hA.2.2.le_bot ⟨h, by rw [h0]; exact Or.inr rfl⟩
    · exact hA.2.2.le_bot ⟨h, by rw [h0]; exact Or.inl rfl⟩
  have hpt : ∀ q : Sph, q ≠ pole → q ≠ pt 0 → pt (value q) = q ∧ value q ≠ 0 := by
    intro q
    induction q using OnePoint.rec with
    | infty => exact fun h _ => absurd rfl h
    | coe z =>
      intro _ h0
      refine ⟨rfl, fun hz => h0 ?_⟩
      have : z = 0 := hz
      rw [this]; rfl
  haveI : ContractibleSpace (Ioo (0 : ℝ) 1) :=
    (convex_Ioo (0 : ℝ) 1).contractibleSpace (nonempty_Ioo.2 one_pos)
  haveI : LocallyPathConnectedSpace (Ioo (0 : ℝ) 1) := (convex_Ioo (0 : ℝ) 1).locallyPathConnectedSpace
  set f : Ioo (0 : ℝ) 1 → ℂ := fun t => value (A.run t) with hf
  have hfc : Continuous f := by
    refine OnePoint.isOpenEmbedding_coe.isInducing.continuous_iff.2 ?_
    have h : (fun t : Ioo (0 : ℝ) 1 => A.run t) = ((↑) : ℂ → Sph) ∘ f := by
      funext t
      exact ((hpt _ (hav t t.2).1 (hav t t.2).2).1).symm
    rw [← h]
    exact (N17_2Window.continuous_run A).comp continuous_subtype_val
  have hf0 : ∀ t, f t ≠ 0 := fun t => (hpt _ (hav t t.2).1 (hav t t.2).2).2
  obtain ⟨l, hl, hexp⟩ := N27_5.exists_continuous_log f hfc hf0
  refine ⟨fun t => if h : t ∈ Ioo (0 : ℝ) 1 then (l ⟨t, h⟩).im else 0, ?_, fun t ht => ?_⟩
  · rw [continuousOn_iff_continuous_restrict]
    refine (Complex.continuous_im.comp hl).congr fun t => ?_
    change (l t).im = if h : (t : ℝ) ∈ Ioo (0 : ℝ) 1 then (l ⟨t, h⟩).im else 0
    rw [dif_pos t.2]
  · refine ⟨(hav t ht).1, (hav t ht).2, ?_⟩
    have he : Complex.exp (l ⟨t, ht⟩) = value (A.run t) := hexp ⟨t, ht⟩
    simp only [dif_pos ht]
    rw [← he, Complex.norm_exp, cis, eq_div_iff (by
      exact_mod_cast (Real.exp_pos _).ne'), mul_comm, Complex.ofReal_exp, ← Complex.exp_add,
      Complex.re_add_im]

/-- The number of turns, in a form which is Borel in the curve and the two times. -/
def turnsMap (A : Curve) (t u : ℝ) : ℤ :=
  ⌊(wind A t u - (value (A.run u)).arg + (value (A.run t)).arg) / fullTurn⌋

theorem measurable_turnsMap {Ω : Type*} [MeasurableSpace Ω] {A : Ω → Curve} {t u : Ω → ℝ}
    (hA : Measurable A) (ht : Measurable t) (hu : Measurable u) :
    Measurable fun x => turnsMap (A x) (t x) (u x) := by
  have h : ∀ v : Ω → ℝ, Measurable v → Measurable fun x => (value ((A x).run (v x))).arg :=
    fun v hv => Complex.measurable_arg.comp (N1_1.measurable_value.comp
      (N27_4.measurable_curve_run_uncurry.comp (hv.prodMk hA)))
  exact Int.measurable_floor.comp
    ((((measurable_wind hA ht hu).sub (h u hu)).add (h t ht)).div_const _)

theorem turnsMap_eq {A : Curve} (hA : A ∈ properCurves) {t u : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1)
    (hu : u ∈ Ioo (0 : ℝ) 1) : turnsMap A t u = middleTurns A t u := by
  have hθ : A.argLift (Classical.epsilon A.argLift) := Classical.epsilon_spec (exists_argLift hA)
  unfold turnsMap middleTurns
  rw [wind_eq hθ ht hu]

end IGBlueprint.Lib.N77_5RayMeas


end
end N77_5RayMeasMod

section N77_5RayOuterMod
set_option autoImplicit false
attribute [-instance] IGBlueprint.curveTopology

/-!
# Node 77.5: the outer time, and the measurability of the retained data

The outer time is the first time of the curve at the inversion of a tip of the capacity ray of the
inverted reversed curve. On proper curves with stub geometry it lies strictly inside the curve, and
it is measurable for every completed law.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology
open scoped Real

namespace IGBlueprint.Lib.N77_5RayMeas

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N77_5RayCode

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable

local instance : BorelSpace Sph := ⟨rfl⟩

/-! ## The inverted reversed curve -/

theorem invert_pt (w : ℂ) : invert (pt w) = if w = 0 then pole else pt w⁻¹ := rfl

theorem invert_ne_zero (q : Sph) : invert q = pt 0 → q = pole := by
  intro h
  induction q using OnePoint.rec with
  | infty => rfl
  | coe w =>
    change invert (pt w) = pt 0 at h
    rw [invert_pt] at h
    split_ifs at h with hw
    · exact absurd h (OnePoint.infty_ne_coe 0)
    · exact absurd (OnePoint.coe_injective h) (inv_ne_zero hw)

theorem invert_zero : invert (pt 0) = pole := by rw [invert_pt, if_pos rfl]

theorem invert_pole : invert pole = pt 0 := rfl

/-- The inverted reversed curve runs through the inverted points backwards. -/
theorem invertedReverse_run {A : Curve} (h : A.start ≠ A.finish) :
    ∃ e : unitInterval ≃o unitInterval, ∀ t : unitInterval,
      (invertedReverse A).run (e t) = invert (A.run (1 - t)) := by
  have nA := N36_2Fin.rep_nc h
  have n1 : N36_2Fin.NC fun s => A.run (1 + (0 - 1) * s) := fun a ha b hb hab => by
    by_contra hn
    push Not at hn
    obtain ⟨t, h2, h3⟩ := nA (1 - b) ⟨by linarith [hb.2], by linarith [hb.1]⟩ (1 - a)
      ⟨by linarith [ha.2], by linarith [ha.1]⟩ (by linarith)
    have h4 := hn (1 - t) ⟨by linarith [h2.2], by linarith [h2.1]⟩
    have h5 := hn b ⟨hab.le, le_rfl⟩
    rw [show (1 : ℝ) + (0 - 1) * (1 - t) = t by ring] at h4
    rw [show (1 : ℝ) + (0 - 1) * b = 1 - b by ring] at h5
    rw [show (1 : ℝ) + (0 - 1) * a = 1 - a by ring] at h4 h5
    exact h3 (h4.trans h5.symm)
  have c1 : Continuous fun s : ℝ => A.run (1 + (0 - 1) * s) :=
    (N17_2Window.continuous_run A).comp (by fun_prop)
  obtain ⟨e₁, h1⟩ := N36_2Fin.run_iso c1.continuousOn n1
  have h1' : ∀ t : unitInterval, A.rev.run (e₁ t) = A.run (1 - t) := by
    intro t
    refine (h1 t).trans ?_
    show A.run (1 + (0 - 1) * (t : ℝ)) = A.run (1 - t)
    congr 1
    ring
  have h0 : e₁ 0 = 0 := by
    have := e₁.map_bot
    exact this
  have h11 : e₁ 1 = 1 := by
    have := e₁.map_top
    exact this
  have hrev : A.rev.start ≠ A.rev.finish := by
    intro hc
    have a0 := h1' 0
    have a1 := h1' 1
    rw [h0] at a0
    rw [h11] at a1
    simp only [Set.Icc.coe_zero, Set.Icc.coe_one, sub_zero, sub_self] at a0 a1
    exact h (a1.symm.trans (hc.symm.trans a0))
  have nrev := N36_2Fin.rep_nc hrev
  have hinj : Function.Injective invert :=
    Function.Involutive.injective Lib.SphereTopology.invert_invert
  have n2 : N36_2Fin.NC (invert ∘ A.rev.run) := fun a ha b hb hab => by
    obtain ⟨t, t1, t2⟩ := nrev a ha b hb hab
    exact ⟨t, t1, fun e => t2 (hinj e)⟩
  have c2 : Continuous (invert ∘ A.rev.run) :=
    Lib.SphereTopology.continuous_invert.comp (N17_2Window.continuous_run _)
  obtain ⟨e₂, h2⟩ := N36_2Fin.run_iso c2.continuousOn n2
  refine ⟨e₁.trans e₂, fun t => ?_⟩
  show (invertedReverse A).run (e₂ (e₁ t)) = _
  refine (h2 (e₁ t)).trans ?_
  show invert (A.rev.run (e₁ t)) = _
  rw [h1' t]

theorem iso_mem_Ioo (e : unitInterval ≃o unitInterval) {t : unitInterval}
    (ht : (t : ℝ) ∈ Ioo (0 : ℝ) 1) : ((e t : unitInterval) : ℝ) ∈ Ioo (0 : ℝ) 1 := by
  have h0 : (0 : unitInterval) < t := ht.1
  have h1 : t < (1 : unitInterval) := ht.2
  have e0 : e 0 = 0 := e.map_bot
  have e1 : e 1 = 1 := e.map_top
  have a := e.strictMono h0
  have b := e.strictMono h1
  rw [e0] at a
  rw [e1] at b
  exact ⟨a, b⟩

theorem proper_ne {A : Curve} (hA : A ∈ properCurves) : A.start ≠ A.finish := by
  rw [hA.1, hA.2.1]
  exact OnePoint.coe_ne_infty 0

theorem proper_invertedReverse {A : Curve} (hA : A ∈ properCurves) :
    invertedReverse A ∈ properCurves := by
  obtain ⟨e, he⟩ := invertedReverse_run (proper_ne hA)
  have hs : (invertedReverse A).start = pt 0 := by
    have h := he 0
    rw [show e 0 = 0 from e.map_bot] at h
    simp only [Set.Icc.coe_zero, sub_zero] at h
    exact h.trans ((congrArg invert hA.2.1).trans invert_pole)
  have hf : (invertedReverse A).finish = pole := by
    have h := he 1
    rw [show e 1 = 1 from e.map_top] at h
    simp only [Set.Icc.coe_one, sub_self] at h
    exact h.trans ((congrArg invert hA.1).trans invert_zero)
  refine ⟨hs, hf, Set.disjoint_left.2 ?_⟩
  rintro q ⟨u, hu, rfl⟩ hq
  set v : unitInterval := e.symm ⟨u, hu.1.le, hu.2.le⟩ with hv
  have hvI : (v : ℝ) ∈ Ioo (0 : ℝ) 1 :=
    iso_mem_Ioo e.symm (t := ⟨u, hu.1.le, hu.2.le⟩) hu
  have h := he v
  rw [hv, e.apply_symm_apply] at h
  have hmem : A.run (1 - v) ∈ A.openTrace :=
    ⟨1 - v, ⟨by linarith [hvI.2], by linarith [hvI.1]⟩, rfl⟩
  refine hA.2.2.le_bot ⟨hmem, ?_⟩
  change (invertedReverse A).run u = pt 0 ∨ (invertedReverse A).run u = pole at hq
  change A.run (1 - v) = pt 0 ∨ A.run (1 - v) = pole
  have hb : (invertedReverse A).run u = invert (A.run (1 - v)) := h
  rcases hq with hq | hq
  · exact Or.inr (invert_ne_zero _ (hb.symm.trans hq))
  · refine Or.inl ?_
    have h2 := congrArg invert (hb.symm.trans hq)
    rwa [Lib.SphereTopology.invert_invert, invert_pole] at h2

/-! ## Where the times lie -/

theorem capTime_mem {A : Curve} (h : stubGeometry A) (s : ℝ) :
    (coordinateRay A).capTime A s ∈ Ioo (0 : ℝ) 1 := by
  have hm : StrictMono ((coordinateRay A).capTime A) := h.2.2.2.1
  have h0 : ∀ u, 0 ≤ (coordinateRay A).capTime A u := fun u =>
    Real.sInf_nonneg fun t ht => ht.1.1
  have h1 : ∀ u, (coordinateRay A).capTime A u ≤ 1 := by
    intro u
    obtain ⟨t, ht⟩ := prefix_nonempty h u
    exact le_trans (csInf_le ⟨0, fun v hv => hv.1.1⟩ ht) ht.1.2
  exact ⟨(h0 (s - 1)).trans_lt (hm (by linarith)), (hm (by linarith : s < s + 1)).trans_le (h1 _)⟩

/-- The tip at a level is a point of the curve other than its ends. -/
theorem tip_on_curve {B : Curve} (hB : B ∈ properCurves) (h : stubGeometry B) (s : ℝ) :
    ∃ t ∈ Ioo (0 : ℝ) 1, B.run t = pt ((coordinateRay B).η s) := by
  have hg : (coordinateRay B).generated := h.2.1
  obtain ⟨t, ht⟩ := prefix_nonempty h s
  have hrun : B.run t = pt ((coordinateRay B).η s) := by
    rw [← N31_6.finish_part B 0 t, ht.2, N27_1.PrefixState.finish_prefixTo hg]
  have hc := capTime_mem h s
  have hle : (coordinateRay B).capTime B s ≤ t := csInf_le ⟨0, fun v hv => hv.1.1⟩ ht
  refine ⟨t, ⟨hc.1.trans_le hle, lt_of_le_of_ne ht.1.2 fun h1 => ?_⟩, hrun⟩
  have hpole : B.run t = pole := by
    rw [h1]
    exact hB.2.1
  rw [hrun] at hpole
  exact OnePoint.coe_ne_infty _ hpole

/-- The outer time, as a function of the curve. -/
def outerAt (A : Curve) (t : ℝ) : ℝ :=
  A.firstTime {invert (pt ((coordinateRay (invertedReverse A)).η t))}

theorem outerAt_mem {A : Curve} (hA : A ∈ properCurves) (h : stubGeometry (invertedReverse A))
    (t : ℝ) : outerAt A t ∈ Ioo (0 : ℝ) 1 := by
  obtain ⟨e, he⟩ := invertedReverse_run (proper_ne hA)
  obtain ⟨u, hu, hrun⟩ := tip_on_curve (proper_invertedReverse hA) h t
  set v : unitInterval := e.symm ⟨u, hu.1.le, hu.2.le⟩ with hv
  have hvI : (v : ℝ) ∈ Ioo (0 : ℝ) 1 :=
    iso_mem_Ioo e.symm (t := ⟨u, hu.1.le, hu.2.le⟩) hu
  have h1 := he v
  rw [hv, e.apply_symm_apply] at h1
  have hz : A.run (1 - v) = invert (pt ((coordinateRay (invertedReverse A)).η t)) := by
    have h2 := congrArg invert (h1.symm.trans hrun)
    rwa [Lib.SphereTopology.invert_invert] at h2
  unfold outerAt Curve.firstTime
  set z := invert (pt ((coordinateRay (invertedReverse A)).η t)) with hzdef
  set S : Set ℝ := insert 1 {t ∈ unitInterval | A.run t ∈ ({z} : Set Sph)} with hS
  have hcl : IsClosed S := by
    refine (isClosed_singleton.union ?_)
    exact isClosed_Icc.inter (isClosed_singleton.preimage (N17_2Window.continuous_run A))
  have hbd : BddBelow S := by
    refine ⟨0, fun x hx => ?_⟩
    rcases hx with rfl | hx
    · exact zero_le_one
    · exact hx.1.1
  have hmem : (1 : ℝ) - v ∈ S :=
    Or.inr ⟨⟨by linarith [hvI.2], by linarith [hvI.1]⟩, hz⟩
  have hin := hcl.csInf_mem ⟨_, hmem⟩ hbd
  have hlt : sInf S < 1 := (csInf_le hbd hmem).trans_lt (by linarith [hvI.1])
  have hz0 : z ≠ pt 0 := by
    intro h0
    rw [hzdef] at h0
    exact OnePoint.coe_ne_infty _ (invert_ne_zero _ h0)
  rcases hin with h1' | h1'
  · exact absurd h1' hlt.ne
  · refine ⟨lt_of_le_of_ne h1'.1.1 fun h0 => ?_, hlt⟩
    have h2 : A.run (sInf S) = z := h1'.2
    rw [← h0] at h2
    exact hz0 (h2.symm.trans hA.1)

/-! ## Measurability -/

theorem continuous_invertedReverse : Continuous invertedReverse :=
  (N17_2Chart.continuous_mapCurve Lib.SphereTopology.continuous_invert).comp
    N17_2Rev.continuous_rev

/-- The outer time in a Borel form. -/
def outerMap (t : ℝ) (A : Curve) : ℝ :=
  A.firstTime {invert (pt (tipMap t (invertedReverse A)))}

/-- The first visit of a curve to a point which depends measurably on the curve. -/
theorem measurable_firstTime_comp {g : Curve → Sph} (hg : Measurable g) :
    Measurable fun A : Curve => A.firstTime {g A} := by
  have h := N14_1.measurable_firstTime_point.comp (measurable_id.prodMk hg)
  simpa only [Function.comp_def, id_eq] using h

theorem measurable_invert_pt {f : Curve → ℂ} (hf : Measurable f) :
    Measurable fun A : Curve => invert (pt (f A)) :=
  Lib.SphereTopology.continuous_invert.measurable.comp (OnePoint.continuous_coe.measurable.comp hf)

theorem measurable_outerMap (t : ℝ) : Measurable (outerMap t) :=
  measurable_firstTime_comp (measurable_invert_pt
    ((measurable_tipMap t).comp continuous_invertedReverse.measurable))

theorem outerMap_eq {A : Curve} (hA : A ∈ properCurves) (h : stubGeometry (invertedReverse A))
    (t : ℝ) : outerMap t A = outerAt A t := by
  unfold outerMap outerAt
  rw [tipMap_eq (proper_invertedReverse hA) h]

section
variable {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω]
  (P : Measure Ω) [IsFiniteMeasure P] {A : Ω → Curve} (hA : Measurable A)
  (h : ∀ᵐ x ∂P, A x ∈ properCurves ∧ stubGeometry (A x) ∧ stubGeometry (invertedReverse (A x)))
include hA h

theorem aemeasurable_capTime (s : ℝ) :
    AEMeasurable (fun x => (coordinateRay (A x)).capTime (A x) s) P := by
  refine (aemeasurable_capMap P hA s (h.mono fun x hx => ⟨hx.1, hx.2.1⟩)).congr ?_
  filter_upwards [h] with x hx using capMap_eq hx.1 hx.2.1 s

theorem aemeasurable_outerAt (t : ℝ) : AEMeasurable (fun x => outerAt (A x) t) P := by
  refine ((measurable_outerMap t).comp hA).aemeasurable.congr ?_
  filter_upwards [h] with x hx using outerMap_eq hx.1 hx.2.2 t

theorem aemeasurable_orderedPrefix (s : ℝ) :
    AEMeasurable (fun x => orderedPrefix (A x) s) P := by
  refine ((measurable_prefMap s).comp hA).aemeasurable.congr ?_
  filter_upwards [h] with x hx using prefMap_eq hx.1 hx.2.1 s

theorem aemeasurable_orderedPrefix_reverse (t : ℝ) :
    AEMeasurable (fun x => orderedPrefix (invertedReverse (A x)) t) P := by
  refine ((measurable_prefMap t).comp
    (continuous_invertedReverse.measurable.comp hA)).aemeasurable.congr ?_
  filter_upwards [h] with x hx using prefMap_eq (proper_invertedReverse hx.1) hx.2.2 t

theorem aemeasurable_turns (s t : ℝ) :
    AEMeasurable (fun x => middleTurns (A x) ((coordinateRay (A x)).capTime (A x) s)
      (outerAt (A x) t)) P := by
  have hc := aemeasurable_capTime P hA h s
  have ho := aemeasurable_outerAt P hA h t
  refine (measurable_turnsMap hA hc.measurable_mk ho.measurable_mk).aemeasurable.congr ?_
  filter_upwards [h, hc.ae_eq_mk, ho.ae_eq_mk] with x hx h1 h2
  rw [← h1, ← h2]
  exact turnsMap_eq hx.1 (capTime_mem hx.2.1 s) (outerAt_mem hx.1 hx.2.2 t)

theorem nullMeasurableSet_singleTip (s : ℝ) : NullMeasurableSet {x | singleTip (A x) s} P := by
  have hz : AEMeasurable (fun x => pt (tipMap s (A x))) P :=
    (OnePoint.continuous_coe.measurable.comp ((measurable_tipMap s).comp hA)).aemeasurable
  have hc := aemeasurable_capMap P hA s (h.mono fun x hx => ⟨hx.1, hx.2.1⟩)
  refine (nullMeasurableSet_once P hA hz hc).congr ?_
  filter_upwards [h] with x hx
  refine propext ?_
  change (A x).times (pt (tipMap s (A x))) = {capMap s (A x)} ↔ singleTip (A x) s
  rw [tipMap_eq hx.1 hx.2.1, capMap_eq hx.1 hx.2.1]
  rfl

theorem nullMeasurableSet_singleTip_reverse (t : ℝ) :
    NullMeasurableSet {x | singleTip (invertedReverse (A x)) t} P := by
  have hB : Measurable fun x => invertedReverse (A x) :=
    continuous_invertedReverse.measurable.comp hA
  have hz : AEMeasurable (fun x => pt (tipMap t (invertedReverse (A x)))) P :=
    (OnePoint.continuous_coe.measurable.comp ((measurable_tipMap t).comp hB)).aemeasurable
  have hc := aemeasurable_capMap P hB t
    (h.mono fun x hx => ⟨proper_invertedReverse hx.1, hx.2.2⟩)
  refine (nullMeasurableSet_once P hB hz hc).congr ?_
  filter_upwards [h] with x hx
  have hBp := proper_invertedReverse hx.1
  refine propext ?_
  change (invertedReverse (A x)).times (pt (tipMap t (invertedReverse (A x)))) =
    {capMap t (invertedReverse (A x))} ↔ singleTip (invertedReverse (A x)) t
  rw [tipMap_eq hBp hx.2.2, capMap_eq hBp hx.2.2]
  rfl

theorem nullMeasurableSet_cap_lt_outer (s t : ℝ) :
    NullMeasurableSet {x | (coordinateRay (A x)).capTime (A x) s < outerAt (A x) t} P := by
  have hc := aemeasurable_capTime P hA h s
  have ho := aemeasurable_outerAt P hA h t
  refine (measurableSet_lt hc.measurable_mk ho.measurable_mk).nullMeasurableSet.congr ?_
  filter_upwards [hc.ae_eq_mk, ho.ae_eq_mk] with x h1 h2
  refine propext ?_
  change hc.mk _ x < ho.mk _ x ↔ _
  rw [← h1, ← h2]

end

end IGBlueprint.Lib.N77_5RayMeas


end
end N77_5RayOuterMod

section RetMod
set_option autoImplicit false
attribute [-instance] IGBlueprint.curveTopology
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical
namespace IGBlueprint.Root812I
open IGBlueprint IGBlueprint.Lib IGBlueprint.SelSupplier3 IGBlueprint.Lib.N77_5RayMeas

theorem retained_meas_of (h772 : T77_2) : RetainedMeas := by
  intro p hp P hP s t
  have := hP.1
  have h0 : ∀ᵐ x ∂(if false = true then P.map directedReverse else P), stubGeometry x.1 ∧ stubGeometry x.2 :=
    (h772 p P hp hP false).1
  have h1 : ∀ᵐ x ∂(if true = true then P.map directedReverse else P), stubGeometry x.1 ∧ stubGeometry x.2 :=
    (h772 p P hp hP true).1
  rw [if_neg Bool.false_ne_true] at h0
  rw [if_pos rfl] at h1
  have hrm : Measurable directedReverse :=
    (continuous_invertedReverse.measurable.comp measurable_fst).prodMk
      (continuous_invertedReverse.measurable.comp measurable_snd)
  have h : ∀ᵐ x ∂P, x.1 ∈ properCurves ∧ stubGeometry x.1 ∧ stubGeometry (invertedReverse x.1) := by
    filter_upwards [hP.2.1, h0, ae_of_ae_map hrm.aemeasurable h1] with x a b c using ⟨a.1, b.1, c.1⟩
  exact (aemeasurable_orderedPrefix P measurable_fst h s).prodMk
    ((aemeasurable_orderedPrefix_reverse P measurable_fst h t).prodMk
      (aemeasurable_turns P measurable_fst h s t))

#print axioms retained_meas_of

def StubMeasurability : Prop := ∀ (p : PairParameters), p.good → ∀ (P : Measure DirectedPair),
  OrderedResampling p P → ∀ s t : ℝ,
    AEMeasurable (fun x : DirectedPair => retainedPair x.1 s t) P ∧
    NullMeasurableSet {x : DirectedPair | singleEnds x.1 s t} P

theorem stub_measurability_of (h772 : T77_2) : StubMeasurability := by
  intro p hp P hP s t
  refine ⟨retained_meas_of h772 p hp P hP s t, ?_⟩
  have := hP.1
  have h0 : ∀ᵐ x ∂(if false = true then P.map directedReverse else P), stubGeometry x.1 ∧ stubGeometry x.2 :=
    (h772 p P hp hP false).1
  have h1 : ∀ᵐ x ∂(if true = true then P.map directedReverse else P), stubGeometry x.1 ∧ stubGeometry x.2 :=
    (h772 p P hp hP true).1
  rw [if_neg Bool.false_ne_true] at h0
  rw [if_pos rfl] at h1
  have hrm : Measurable directedReverse :=
    (continuous_invertedReverse.measurable.comp measurable_fst).prodMk
      (continuous_invertedReverse.measurable.comp measurable_snd)
  have h : ∀ᵐ x ∂P, x.1 ∈ properCurves ∧ stubGeometry x.1 ∧ stubGeometry (invertedReverse x.1) := by
    filter_upwards [hP.2.1, h0, ae_of_ae_map hrm.aemeasurable h1] with x a b c using ⟨a.1, b.1, c.1⟩
  exact (nullMeasurableSet_singleTip P measurable_fst h s).inter
    ((nullMeasurableSet_singleTip_reverse P measurable_fst h t).inter
      (nullMeasurableSet_cap_lt_outer P measurable_fst h (s:ℝ) (t:ℝ)))

#print axioms stub_measurability_of

end IGBlueprint.Root812I
end RetMod

section GaussMod
set_option autoImplicit false
attribute [-instance] IGBlueprint.curveTopology
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical
namespace IGBlueprint.AnnularCut
open IGBlueprint

def markedW (I : AnnularCut) :=
  I.outer.good ∧ I.fill ⊆ I.outer.region ∧ IsCompact I.fill ∧
    0 < I.modulus ∧ Extended I.map (pt '' ring I.modulus) I.region ∧
    I.logPoint (I.driver*Complex.I) = I.stub.finish ∧
    I.force-I.driver ∈ Icc 0 fullTurn ∧
    (∃ e : PlaneRay, e.generated ∧ I.stub = e.prefixTo I.time) ∧ I.fits

theorem markedW_of (I : AnnularCut) (h : I.marked) : I.markedW := by
  obtain ⟨h1,h2,h3,h4,h5,h6,h7,⟨e,hg,hs,-⟩,hf⟩ := h
  exact ⟨h1,h2,h3,h4,h5,h6,h7,⟨e,hg,hs⟩,hf⟩

end IGBlueprint.AnnularCut

section File_w2_Cylinder
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology Metric Complex IGBlueprint.Lib.N79_2
open scoped Real

namespace IGBlueprint
namespace AnnularCut

/-! ### w2: `harmonicCylinder` exists, is unique, and has its left data as a two dimensional limit -/

theorem edgeAngle_props {I : AnnularCut} (hI : I.markedW) :
    Continuous I.edgeAngle ∧ StrictMono I.edgeAngle := by
  have hm : 0 < I.modulus := hI.2.2.2.1
  have ho := hI.1
  have hc : Extended I.outer.diskChart disc I.outer.region := ho.2.2.2.1
  obtain ⟨e, hg, hs⟩ := hI.2.2.2.2.2.2.2.1
  have h0 : pt 0 ∈ I.fill := by
    have h := pt_zero_mem_fill hg I.time
    rw [← hs] at h
    exact h
  have h0' : I.outer.diskChart (pt 0) ∉ I.region := by
    rw [ho.2.2.1]
    exact fun h => h.2 h0
  have h := ((stripDisk_edge hm hI.2.2.2.2.1 hc (show I.region ⊆ I.outer.region from sdiff_subset)
    h0' (pole_not_mem_region ho.1 _) hI.2.2.2.2.2.2.2.2.1 hI.2.2.2.2.2.2.2.2.2.2 _ rfl).2
    I.edgeAngle rfl)
  exact ⟨h.1, h.2.1⟩

/-- `harmonicCylinder` is `IsCylinder`. -/
theorem harmonicCylinder_iff (p : PairParameters) (I : AnnularCut) (u : ℂ → ℝ) :
    harmonicCylinder p I u ↔ IsCylinder I.modulus p.r I.driver I.force (-π * chi p.q / 2)
      (-lam p.q) (lam p.q - p.r) I.rightBank u := by
  have hd (z : ℂ) : deck 1 z = z + (2 * π : ℝ) * Complex.I := by
    simp [deck, fullTurn]
  unfold harmonicCylinder IsCylinder Harmonic
  simp only [hd]
  rfl

theorem exists_harmonicCylinder (p : PairParameters) {I : AnnularCut} (hI : I.markedW) :
    ∃ u, harmonicCylinder p I u := by
  obtain ⟨hc, hm⟩ := edgeAngle_props hI
  obtain ⟨u, hu⟩ := exists_isCylinder hI.2.2.2.1 p.r I.driver I.force (-π * chi p.q / 2)
    (-lam p.q) (lam p.q - p.r) I.outer.jumps hc hm.injective
  exact ⟨u, (harmonicCylinder_iff p I u).2 hu⟩

theorem regularMean_spec (p : PairParameters) {I : AnnularCut} (hI : I.markedW) :
    harmonicCylinder p I (I.regularMean p) :=
  Classical.epsilon_spec (exists_harmonicCylinder p hI)

theorem harmonicCylinder_unique (p : PairParameters) {I : AnnularCut} (hI : I.markedW)
    {u : ℂ → ℝ} (hu : harmonicCylinder p I u) : EqOn u (I.regularMean p) I.openStrip :=
  isCylinder_unique hI.2.2.2.1 ((harmonicCylinder_iff p I u).1 hu)
    ((harmonicCylinder_iff p I _).1 (regularMean_spec p hI))

theorem regularMean_bounded (p : PairParameters) {I : AnnularCut} (hI : I.markedW) :
    ∃ C, ∀ w ∈ I.openStrip, |I.regularMean p w| ≤ C :=
  (regularMean_spec p hI).2.2.1

theorem regularMean_bank (p : PairParameters) {I : AnnularCut} (hI : I.markedW) :
    ∀ y : ℝ, (∀ j : ℤ, y ≠ I.driver + fullTurn * j ∧ y ≠ I.force + fullTurn * j) →
      Tendsto (I.regularMean p) (𝓝[I.openStrip] ((y : ℂ) * Complex.I))
        (𝓝 (leftHeight p I y + γ p * y)) := fun _ hy =>
  tendsto_cylinder_left hI.2.2.2.1 ((harmonicCylinder_iff p I _).1 (regularMean_spec p hI)) hy

end AnnularCut
end IGBlueprint
end
end File_w2_Cylinder

namespace IGBlueprint.QLines
open IGBlueprint IGBlueprint.AnnularCut
/-! ### w2: the exterior chart of the stub and the disk lift of a cut -/

open IGBlueprint.Lib.N79_2 IGBlueprint.Lib.N21_3

theorem cut_fill {I : AnnularCut} {e : PlaneRay} (hg : e.generated)
    (hs : I.stub = e.prefixTo I.time) : I.fill = (e.domain I.time)ᶜ := by
  unfold AnnularCut.fill
  rw [hs, IGBlueprint.Lib.N27_1.PrefixState.trace_prefixTo hg]
  rfl

/-- What the lemmas of the Lib.N79_2.strip ask of a marked cut. -/
theorem cut_data {I : AnnularCut} (hI : I.markedW) {e : PlaneRay} (hg : e.generated)
    (hs : I.stub = e.prefixTo I.time) :
    reciprocalDisk (e.trace I.time) I.time (e.inv I.time) ∧
      Extended I.map (pt '' ringSet I.modulus) (I.outer.region ∩ e.domain I.time) ∧
      (e.domain I.time)ᶜ ⊆ I.outer.region ∧ ((e.domain I.time)ᶜ).Nonempty ∧
      I.region = I.outer.region ∩ e.domain I.time ∧ IsOpen I.outer.region ∧
      IsPreconnected I.outer.region ∧ pole ∉ I.outer.region ∧
      Extended I.outer.diskChart disc I.outer.region ∧
      I.outer.diskChart (pt 0) ∉ I.outer.region ∩ e.domain I.time ∧
      Tendsto (stripDisk I.modulus I.map I.outer.diskChart)
        (𝓝[Lib.N79_2.strip I.modulus] (I.modulus : ℂ)) (𝓝 1) := by
  have hfill := cut_fill hg hs
  have hreg : I.region = I.outer.region ∩ e.domain I.time := by
    unfold AnnularCut.region
    rw [hfill, sdiff_eq, compl_compl]
  have ho := hI.1
  have hc : Extended I.outer.diskChart disc I.outer.region := ho.2.2.2.1
  have h0 : pt 0 ∈ (e.domain I.time)ᶜ := by
    have h := pt_zero_mem_fill hg I.time
    rw [← hs] at h
    exact hfill ▸ h
  refine ⟨((hg I.time).2.2.2 I.time le_rfl).2.1.1, hreg ▸ hI.2.2.2.2.1, hfill ▸ hI.2.1,
    ⟨_, h0⟩, hreg, hc.1.2.1.1, hc.1.2.1.2.isPreconnected,
    pole_not_mem_region ho.1 _, hc, ?_, hI.2.2.2.2.2.2.2.2.1⟩
  rw [ho.2.2.1]
  exact fun h => h0 h.2

/-- The logarithm of the disk coordinate of a marked cut and its turning. -/
theorem cut_lift {I : AnnularCut} (hI : I.markedW) :
    (DifferentiableOn ℂ I.diskLift (Lib.N79_2.strip I.modulus) ∧
      (∀ w ∈ Lib.N79_2.strip I.modulus, Complex.exp (I.diskLift w) = I.diskLog w) ∧
      Tendsto I.diskLift (𝓝[Lib.N79_2.strip I.modulus] (I.modulus : ℂ)) (𝓝 0)) ∧
      (∀ w ∈ Lib.N79_2.strip I.modulus,
        I.diskLift (w + (2 * π : ℝ) * Complex.I) = I.diskLift w + (2 * π : ℝ) * Complex.I) ∧
      InnerProductSpace.HarmonicOnNhd (fun w => (I.diskLift w).im) (Lib.N79_2.strip I.modulus) ∧
      Lift (Lib.N79_2.strip I.modulus) I.diskLift I.diskTurn ∧
      Tendsto I.diskTurn (𝓝[Lib.N79_2.strip I.modulus] (I.modulus : ℂ)) (𝓝 0) ∧
      InnerProductSpace.HarmonicOnNhd I.diskTurn (Lib.N79_2.strip I.modulus) ∧
      (∀ w ∈ Lib.N79_2.strip I.modulus, I.diskTurn (w + (2 * π : ℝ) * Complex.I) = I.diskTurn w) := by
  have hm : 0 < I.modulus := hI.2.2.2.1
  obtain ⟨e, hg, hs⟩ := hI.2.2.2.2.2.2.2.1
  obtain ⟨hf, hF, hK, hKne, hreg, hO, hOc, hpole, hc, h0, h1⟩ := cut_data hI hg hs
  have hdom : IsOpen (e.domain I.time) := hf.1.1.2.1.1
  have hsp := (stripDisk_edge hm hF hc inter_subset_left h0 hpole h1
    hI.2.2.2.2.2.2.2.2.2.2 _ rfl).1
  have hζ : DifferentiableOn ℂ I.diskLift (Lib.N79_2.strip I.modulus) ∧
      (∀ w ∈ Lib.N79_2.strip I.modulus, Complex.exp (I.diskLift w) =
        stripDisk I.modulus I.map I.outer.diskChart w) ∧
      Tendsto I.diskLift (𝓝[Lib.N79_2.strip I.modulus] (I.modulus : ℂ)) (𝓝 0) := hsp
  obtain ⟨hζp, hζh, τ, hτl, hτ0, hτh, hτp, hτu⟩ := disk_turn hm hF hO hOc hpole hdom hK hKne hc
    h0 hζ.1 hζ.2.1 hζ.2.2
  have hasp : Lift (Lib.N79_2.strip I.modulus) I.diskLift I.diskTurn ∧
      Tendsto I.diskTurn (𝓝[Lib.N79_2.strip I.modulus] (I.modulus : ℂ)) (𝓝 0) :=
    Classical.epsilon_spec (p := fun a => Lift (Lib.N79_2.strip I.modulus) I.diskLift a ∧
      Tendsto a (𝓝[Lib.N79_2.strip I.modulus] (I.modulus : ℂ)) (𝓝 0)) ⟨τ, hτl, hτ0⟩
  have heq : EqOn I.diskTurn τ (Lib.N79_2.strip I.modulus) := hτu _ hasp.1 hasp.2
  have hsh {w : ℂ} (hw : w ∈ Lib.N79_2.strip I.modulus) : w + (2 * π : ℝ) * Complex.I ∈ Lib.N79_2.strip I.modulus := by
    simpa [Lib.N79_2.strip] using hw
  refine ⟨⟨hζ.1, hζ.2.1, hζ.2.2⟩, hζp, hζh, hasp.1, hasp.2, fun w hw => ?_, fun w hw => ?_⟩
  · refine (InnerProductSpace.harmonicAt_congr_nhds ?_).2 (hτh w hw)
    exact heq.eventuallyEq_of_mem ((isOpen_strip _).mem_nhds hw)
  · rw [heq (hsh hw), heq hw]
    exact hτp w hw

/-- A harmonic function read through a holomorphic map is harmonic. -/
theorem harmonicAt_comp_of_analyticAt {u : ℂ → ℝ} {g : ℂ → ℂ} {z : ℂ} {S : Set ℂ} (hS : IsOpen S)
    (hu : InnerProductSpace.HarmonicOnNhd u S) (hg : AnalyticAt ℂ g z) (hz : g z ∈ S) :
    InnerProductSpace.HarmonicAt (fun w => u (g w)) z := by
  obtain ⟨t, ht, hsub⟩ := Metric.isOpen_iff.1 hS _ hz
  have hvt : InnerProductSpace.HarmonicOnNhd u (Metric.ball (g z) t) := fun w hw => hu w (hsub hw)
  obtain ⟨F, hFa, hFe⟩ := hvt.exists_analyticOnNhd_ball_re_eq
  have ha : AnalyticAt ℂ (fun w => F (g w)) z :=
    AnalyticAt.comp (hFa _ (Metric.mem_ball_self ht)) hg
  refine (InnerProductSpace.harmonicAt_congr_nhds ?_).1 ha.harmonicAt_re
  filter_upwards [hg.continuousAt.eventually_mem (Metric.ball_mem_nhds _ ht)] with w hw using hFe hw

/-- The mean of the physical field of a marked cut is harmonic on its window. -/
theorem physicalMean_harmonic (p : PairParameters) {I : AnnularCut} (hI : I.markedW) :
    Harmonic (points I.window) (I.physicalMean p) := by
  have hm : 0 < I.modulus := hI.2.2.2.1
  obtain ⟨e, hg, hs⟩ := hI.2.2.2.2.2.2.2.1
  obtain ⟨-, hF, -, -, hreg, hO, -, hpole, -⟩ := cut_data hI hg hs
  have hV : pole ∉ I.outer.region ∩ e.domain I.time := fun h => hpole h.1
  obtain ⟨hLd, hLpt, -, hLinj, hLimg⟩ := logMap_props hF hV
  have hsopen : IsOpen (Lib.N79_2.strip I.modulus) :=
    (isOpen_Ioo (a := (0 : ℝ)) (b := I.modulus)).preimage Complex.continuous_re
  have hmemj (j : ℤ) (w : ℂ) (hw : w ∈ Lib.N79_2.strip I.modulus) :
      w + (j * (2 * π) : ℝ) * Complex.I ∈ Lib.N79_2.strip I.modulus := by
    simpa [Lib.N79_2.strip] using hw
  have hlog (w : ℂ) (hw : w ∈ Lib.N79_2.strip I.modulus) : I.logPoint w = pt (logMap I.modulus I.map w) := by
    rw [hLpt w hw]; rfl
  have hlper (j : ℤ) (w : ℂ) : I.logPoint (w + (j * (2 * π) : ℝ) * Complex.I) = I.logPoint w := by
    unfold AnnularCut.logPoint
    have e1 : w + (j * (2 * π) : ℝ) * Complex.I - (I.modulus : ℂ) =
        (w - I.modulus) + j * (2 * π * Complex.I) := by push_cast; ring
    rw [e1, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  obtain ⟨-, hζper, hζh, -, -, hτh, hτper⟩ := cut_lift hI
  have hu := (AnnularCut.harmonicCylinder_iff p I _).1 (AnnularCut.regularMean_spec p hI)
  set v : ℂ → ℝ := fun w =>
    I.regularMean p w + AnnularCut.γ p * ((I.diskLift w).im - w.im) + chi p.q * I.diskTurn w with hv
  have hvh : InnerProductSpace.HarmonicOnNhd v (Lib.N79_2.strip I.modulus) := by
    intro w hw
    have h1 : InnerProductSpace.HarmonicAt (I.regularMean p) w := hu.1 w hw
    have h2 : InnerProductSpace.HarmonicAt (fun w => (I.diskLift w).im) w := hζh w hw
    have h3 : InnerProductSpace.HarmonicAt (fun w : ℂ => w.im) w :=
      (analyticAt_id (𝕜 := ℂ) (z := w)).harmonicAt_im
    have h4 : InnerProductSpace.HarmonicAt I.diskTurn w := hτh w hw
    have h := (h1.add ((h2.sub h3).const_smul (c := AnnularCut.γ p))).add
      (h4.const_smul (c := chi p.q))
    refine (InnerProductSpace.harmonicAt_congr_nhds ?_).1 h
    refine Filter.Eventually.of_forall fun z => ?_
    simp only [hv, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  have hvper (w : ℂ) (hw : w ∈ Lib.N79_2.strip I.modulus) :
      v (w + (2 * π : ℝ) * Complex.I) = v w := by
    have h1 := hu.2.1 w hw
    have h2 := hζper w hw
    have h3 := hτper w hw
    simp only [hv]
    rw [h1, h2, h3]
    simp
  have hvj (j : ℤ) (w : ℂ) (hw : w ∈ Lib.N79_2.strip I.modulus) :
      v (w + (j * (2 * π) : ℝ) * Complex.I) = v w := by
    have hstep (k : ℤ) : v (w + ((k + 1 : ℤ) * (2 * π) : ℝ) * Complex.I) =
        v (w + (k * (2 * π) : ℝ) * Complex.I) := by
      have e1 : w + ((k + 1 : ℤ) * (2 * π) : ℝ) * Complex.I =
          (w + (k * (2 * π) : ℝ) * Complex.I) + (2 * π : ℝ) * Complex.I := by push_cast; ring
      rw [e1, hvper _ (hmemj k w hw)]
    induction j using Int.induction_on with
    | zero => simp
    | succ k ih => rw [hstep k, ih]
    | pred k ih =>
      have h := hstep (-(k : ℤ) - 1)
      rw [sub_add_cancel] at h
      rw [← h, ih]
  intro z hz
  have hzV : pt z ∈ I.outer.region ∩ e.domain I.time := by
    have h : pt z ∈ I.region := interior_subset (s := pt ⁻¹' I.region) hz
    rwa [hreg] at h
  obtain ⟨w0, hw0, hw0z⟩ : z ∈ logMap I.modulus I.map '' Lib.N79_2.strip I.modulus := by
    rw [hLimg]; exact hzV
  set B : Set ℂ := Lib.N79_2.strip I.modulus ∩ Metric.ball w0 π with hB
  have hBo : IsOpen B := hsopen.inter Metric.isOpen_ball
  have hw0B : w0 ∈ B := ⟨hw0, Metric.mem_ball_self Real.pi_pos⟩
  set f := logMap I.modulus I.map with hf
  have hfd : DifferentiableOn ℂ f B := hLd.mono Set.inter_subset_left
  have hfi : Set.InjOn f B := by
    intro a ha b hb hab
    obtain ⟨j, hj⟩ := hLinj a ha.1 b hb.1 hab
    have hd : dist b a < 2 * π := by
      have h1 := Metric.mem_ball.1 ha.2
      have h2 := Metric.mem_ball'.1 hb.2
      have h3 := dist_triangle b w0 a
      rw [dist_comm w0 b] at h2
      rw [dist_comm a w0] at h1
      linarith
    have hd' : |(j : ℝ)| * (2 * π) < 2 * π := by
      have e1 : dist b a = |(j : ℝ)| * (2 * π) := by
        rw [hj, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_I, mul_one,
          Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos Real.two_pi_pos]
      rwa [e1] at hd
    have hj1 : |(j : ℝ)| < 1 := by
      have := Real.two_pi_pos
      nlinarith
    have hj0 : j = 0 := Int.abs_lt_one_iff.1 (by exact_mod_cast hj1)
    rw [hj, hj0]; simp
  set g := Function.invFunOn f B with hgdef
  have hgf : ∀ w ∈ B, g (f w) = w := fun w hw => hfi.leftInvOn_invFunOn hw
  have hfg : ∀ y ∈ f '' B, g y ∈ B ∧ f (g y) = y := fun y hy =>
    ⟨Function.invFunOn_mem hy, Function.invFunOn_eq hy⟩
  have himo : IsOpen (f '' B) :=
    (IGBlueprint.Lib.N4_1.imgWin ⟨B, hBo⟩ f hfd hfi).isOpen
  have hgd : DifferentiableOn ℂ g (f '' B) := fun y hy =>
    (SmallGammaGeodesics.CC.hasDerivAt_leftInv hBo hfd hfi hgf hy).differentiableAt
      |>.differentiableWithinAt
  have hzim : z ∈ f '' B := ⟨w0, hw0B, hw0z⟩
  have hga : AnalyticAt ℂ g z := hgd.analyticAt (himo.mem_nhds hzim)
  have hgz : g z ∈ Lib.N79_2.strip I.modulus := (hfg z hzim).1.1
  have h := harmonicAt_comp_of_analyticAt hsopen hvh hga hgz
  refine (InnerProductSpace.harmonicAt_congr_nhds ?_).1 h
  filter_upwards [himo.mem_nhds hzim] with y hy
  obtain ⟨hyB, hfy⟩ := hfg y hy
  have hex : ∃ w : ℂ, w.re ∈ Set.Ioo 0 I.modulus ∧ w.im ∈ Set.Ico 0 fullTurn ∧
      I.logPoint w = pt y := by
    set j : ℤ := -⌊(g y).im / (2 * π)⌋ with hj
    refine ⟨g y + (j * (2 * π) : ℝ) * Complex.I, hmemj j _ hyB.1, ?_, ?_⟩
    · have h1 := Int.floor_le ((g y).im / (2 * π))
      have h2 := Int.lt_floor_add_one ((g y).im / (2 * π))
      rw [le_div_iff₀ Real.two_pi_pos] at h1
      rw [div_lt_iff₀ Real.two_pi_pos] at h2
      have e1 : (g y + (j * (2 * π) : ℝ) * Complex.I).im =
          (g y).im - ⌊(g y).im / (2 * π)⌋ * (2 * π) := by
        simp [hj]; ring
      rw [e1]
      refine ⟨by linarith, ?_⟩
      show _ < 2 * π
      linarith
    · rw [hlper, hlog _ hyB.1]
      exact congrArg pt hfy
  obtain ⟨h1, -, h3⟩ := Classical.epsilon_spec hex
  set w1 := Classical.epsilon fun w : ℂ => w.re ∈ Set.Ioo 0 I.modulus ∧
    w.im ∈ Set.Ico 0 fullTurn ∧ I.logPoint w = pt y with hw1
  have hf1 : f (g y) = f w1 := by
    have h4 : pt (f w1) = pt y := by rw [← hlog w1 h1]; exact h3
    rw [hfy]
    exact (OnePoint.coe_injective h4).symm
  obtain ⟨j, hj⟩ := hLinj (g y) hyB.1 w1 h1 hf1
  show v (g y) = v w1
  rw [hj, hvj j _ hyB.1]

/-! ### w2: the Gaussian law of a marked cut is a probability -/

theorem cut_window_admissible {I : AnnularCut} (hI : I.markedW) : LQGMetric.ZBAdmissible I.window := by
  obtain ⟨e, hg, hs⟩ := hI.2.2.2.2.2.2.2.1
  obtain ⟨-, -, -, -, hreg, -, -, hpole, hc, -, -⟩ := cut_data hI hg hs
  have hc' : Extended I.outer.diskChart (pt '' Metric.ball (0 : ℂ) 1) I.outer.region := hc
  obtain ⟨-, hpt, hφd, hφi⟩ := IGBlueprint.Lib.N79_2.plane_chart Metric.isOpen_ball hc' hpole
  set φ : ℂ → ℂ := localCoord I.outer.diskChart with hφ
  have ho := QuantumZipper.CA.isOpen_image_of_injOn' Metric.isOpen_ball hφd hφi
  have hsub : points I.window ⊆ φ '' Metric.ball (0 : ℂ) 1 := by
    intro z hz
    have h : pt z ∈ I.region := interior_subset (s := pt ⁻¹' I.region) hz
    rw [hreg] at h
    obtain ⟨x, ⟨b, hb, rfl⟩, hbz⟩ := hc'.1.2.2.1.surjOn h.1
    exact ⟨b, hb, OnePoint.coe_injective ((hpt b hb).trans hbz)⟩
  set g : ℂ → ℂ := Function.invFunOn φ (Metric.ball 0 1) with hgdef
  have hgd : DifferentiableOn ℂ g (points I.window) := by
    intro z hz
    obtain ⟨b, hb, rfl⟩ := hsub hz
    exact (QuantumZipper.CA.Koebe.hasDerivAt_invFunOn_of_injOn Metric.isOpen_ball hφd hφi
      hb).differentiableAt.differentiableWithinAt
  have hgi : InjOn g (points I.window) := by
    intro a ha b hb h
    obtain ⟨a', ha', rfl⟩ := hsub ha
    obtain ⟨b', hb', rfl⟩ := hsub hb
    have e1 : g (φ a') = a' := hφi.leftInvOn_invFunOn ha'
    have e2 : g (φ b') = b' := hφi.leftInvOn_invFunOn hb'
    rw [e1, e2] at h
    rw [h]
  have hgD : MapsTo g (points I.window) (Metric.ball 0 1) := fun z hz =>
    Function.invFunOn_mem (hsub hz)
  exact SupercriticalConformalCovariance.ZBConformal.zbAdmissible_of_conf
    (IGBlueprint.Lib.N4_1.bij_imgWin hgd hgi)
    (IGBlueprint.Lib.N79_2.zbAdmissible_of_subset_disk hgD.image_subset)

/-- `GaussianProb`: the Gaussian law of a marked cut is a probability. -/
theorem gaussian_prob (p : PairParameters) :
    ∀ I : AnnularCut, I.markedW → IsProbabilityMeasure (I.gaussian p) := by
  intro I hI
  have h : ContinuousOn (I.physicalMean p) (points I.window) := fun z hz =>
    (physicalMean_harmonic p hI z hz).1.continuousAt.continuousWithinAt
  exact IGBlueprint.Lib.N25_2.isProbabilityMeasure_gffLaw (cut_window_admissible hI)
    (h.locallyIntegrableOn I.window.isOpen.measurableSet)

#print axioms gaussian_prob

end IGBlueprint.QLines
end GaussMod

/-! # StubStatistic (piece of node 81.2), from the stub geometry of node 77.2 -/

section WindHelpers

set_option autoImplicit false
noncomputable section Nc_WindHelpers

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical
attribute [-instance] IGBlueprint.curveTopology

namespace IGBlueprint.Piece

open MeasureTheory Set Filter Topology IGBlueprint IGBlueprint.Lib
open scoped unitInterval Real

/-! ### The winding between two times -/

/-- The sum of the principal angles of a polygon inscribed in the curve between two times. -/
noncomputable def wind (c : Curve) (s t : ℝ) : ℝ :=
  limUnder atTop fun n : ℕ => ∑ k ∈ Finset.range (n+1),
    Complex.arg (value (c.run (s + (k+1 : ℕ) * (t-s) / (n+1))) /
      value (c.run (s + (k : ℕ) * (t-s) / (n+1))))

theorem continuousOn_run (c : Curve) : ContinuousOn c.run unitInterval := by
  have h : Continuous fun q : ℝ => c.rep (projIcc (0 : ℝ) 1 zero_le_one q) := c.rep.continuous.comp continuous_projIcc
  refine h.continuousOn.congr fun q hq => ?_
  unfold Curve.run
  simp only [dif_pos hq, projIcc_of_mem zero_le_one hq]

theorem measurable_value : Measurable value := by
  haveI : BorelSpace Sph := ⟨rfl⟩
  refine measurable_of_continuousOn_compl_singleton pole fun y hy => ?_
  refine ContinuousAt.continuousWithinAt ?_
  induction y using OnePoint.rec with
  | infty => exact absurd rfl hy
  | coe z => exact OnePoint.continuousAt_coe.2 continuousAt_id

theorem continuousAt_value {y : Sph} (hy : y ≠ pole) : ContinuousAt value y := by
  induction y using OnePoint.rec with
  | infty => exact absurd rfl hy
  | coe z => exact OnePoint.continuousAt_coe.2 continuousAt_id

theorem run_proj (c : Curve) (q : ℝ) : c.run q = c.rep (projIcc (0 : ℝ) 1 zero_le_one q) := by
  unfold Curve.run
  by_cases h : q ∈ I
  · rw [dif_pos h, projIcc_of_mem zero_le_one h]
  · rw [dif_neg h]
    split_ifs with h0
    · rw [projIcc_of_le_left zero_le_one h0.le]; rfl
    · have h1 : (1 : ℝ) ≤ q := by
        by_contra h1
        exact h ⟨not_lt.1 h0, (not_le.1 h1).le⟩
      rw [projIcc_of_right_le zero_le_one h1]; rfl

theorem measurable_value_run {τ : Curve → ℝ} (hτ : Measurable τ) :
    Measurable fun c : Curve => value (c.run (τ c)) := by
  haveI : BorelSpace Sph := ⟨rfl⟩
  have h : Measurable fun c : Curve => (c.rep, projIcc (0 : ℝ) 1 zero_le_one (τ c)) :=
    CurveRepMeasurable.measurable_rep.prodMk (continuous_projIcc.measurable.comp hτ)
  have he : Measurable fun q : RawCurve × I => q.1 q.2 := continuous_eval.measurable
  have h2 := measurable_value.comp (he.comp h)
  simpa only [Function.comp_def, ← run_proj] using h2

theorem measurable_wind {s t : Curve → ℝ} (hs : Measurable s) (ht : Measurable t) :
    Measurable fun c : Curve => wind c (s c) (t c) := by
  refine (StronglyMeasurable.limUnder fun n : ℕ => ?_).measurable
  refine (Finset.measurable_sum _ fun k _ => ?_).stronglyMeasurable
  refine Complex.measurable_arg.comp (Measurable.div ?_ ?_)
  · exact measurable_value_run (hs.add ((measurable_const.mul (ht.sub hs)).div_const _))
  · exact measurable_value_run (hs.add ((measurable_const.mul (ht.sub hs)).div_const _))

theorem wind_eq {c : Curve} {θ : ℝ → ℝ} (hθ : c.argLift θ) {s t : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1)
    (ht : t ∈ Ioo (0 : ℝ) 1) : wind c s t = θ t - θ s := by
  have hsub : uIcc s t ⊆ Ioo (0 : ℝ) 1 := ordConnected_Ioo.uIcc_subset hs ht
  have hu := isCompact_uIcc.uniformContinuousOn_of_continuous (hθ.1.mono hsub)
  obtain ⟨δ, hδ, hd⟩ := Metric.uniformContinuousOn_iff.1 hu π Real.pi_pos
  have hmem : ∀ n k : ℕ, k ≤ n+1 → s + (k : ℕ) * (t-s) / (n+1) ∈ uIcc s t := by
    intro n k hk
    have hn : (0 : ℝ) < n+1 := by positivity
    have h1 : (k : ℝ) / (n+1) ∈ Icc (0 : ℝ) 1 :=
      ⟨by positivity, (div_le_one hn).2 (by exact_mod_cast hk)⟩
    have h2 := (convex_uIcc s t).add_smul_sub_mem (left_mem_uIcc) (right_mem_uIcc) h1
    rw [smul_eq_mul] at h2
    convert h2 using 2; ring
  refine Tendsto.limUnder_eq (tendsto_const_nhds.congr' ?_)
  have hsmall : ∀ᶠ n : ℕ in atTop, |t-s| / (n+1) < δ := by
    have h := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul |t-s|
    rw [mul_zero] at h
    filter_upwards [h.eventually_lt_const hδ] with n hn
    rwa [mul_one_div] at hn
  filter_upwards [hsmall] with n hn
  set u : ℕ → ℝ := fun k => s + (k : ℕ) * (t-s) / (n+1) with hudef
  have hterm : ∀ k ∈ Finset.range (n+1),
      Complex.arg (value (c.run (u (k+1))) / value (c.run (u k))) = θ (u (k+1)) - θ (u k) := by
    intro k hk
    rw [Finset.mem_range] at hk
    have h0 : u k ∈ uIcc s t := hmem n k (by omega)
    have h1 : u (k+1) ∈ uIcc s t := hmem n (k+1) (by omega)
    have hstep : dist (u (k+1)) (u k) < δ := by
      have e : u (k+1) - u k = (t-s) / (n+1) := by
        simp only [hudef]; push_cast; ring
      rw [Real.dist_eq, e, abs_div, abs_of_pos (by positivity : (0 : ℝ) < n+1)]
      exact hn
    have hsmallθ := hd _ h1 _ h0 hstep
    rw [Real.dist_eq, abs_lt] at hsmallθ
    have hval : ∀ v ∈ uIcc s t, value (c.run v) ≠ 0 ∧
        value (c.run v) = (‖value (c.run v)‖ : ℂ) * cis (θ v) := by
      intro v hv
      obtain ⟨hp, h0', hc⟩ := hθ.2 v (hsub hv)
      have hne : value (c.run v) ≠ 0 := by
        intro hz
        apply h0'
        revert hz hp
        induction c.run v using OnePoint.rec with
        | infty => exact fun hp _ => absurd rfl hp
        | coe z => exact fun _ (hz : z = 0) => by rw [hz]; rfl
      refine ⟨hne, ?_⟩
      rw [hc, mul_div_cancel₀]
      exact_mod_cast (norm_pos_iff.2 hne).ne'
    obtain ⟨n0, e0⟩ := hval _ h0
    obtain ⟨n1, e1⟩ := hval _ h1
    have hq : value (c.run (u (k+1))) / value (c.run (u k))
        = ((‖value (c.run (u (k+1)))‖ / ‖value (c.run (u k))‖ : ℝ) : ℂ) *
          (Complex.cos ((θ (u (k+1)) - θ (u k) : ℝ) : ℂ) +
            Complex.sin ((θ (u (k+1)) - θ (u k) : ℝ) : ℂ) * Complex.I) := by
      rw [← Complex.exp_mul_I]
      conv_lhs => rw [e1, e0]
      have e2 : Complex.exp (((θ (u (k+1)) - θ (u k) : ℝ) : ℂ) * Complex.I)
          = cis (θ (u (k+1))) / cis (θ (u k)) := by
        unfold cis
        rw [← Complex.exp_sub]; congr 1; push_cast; ring
      rw [e2, Complex.ofReal_div, div_mul_div_comm]
    rw [hq, Complex.arg_mul_cos_add_sin_mul_I
      (div_pos (norm_pos_iff.2 n1) (norm_pos_iff.2 n0)) ⟨hsmallθ.1, hsmallθ.2.le⟩]
  have h := Finset.sum_range_sub (fun k => θ (u k)) (n+1)
  rw [← Finset.sum_congr rfl hterm] at h
  have e0 : u 0 = s := by simp [hudef]
  have e1 : u (n+1) = t := by
    have hn : (n : ℝ) + 1 ≠ 0 := by positivity
    simp only [hudef]; push_cast; field_simp; ring
  rw [e0, e1] at h
  exact h.symm

/-! ### The first and the last time at a radius -/

/-- The times at which the curve has modulus `r`. -/
def radTimes (A : Curve) (r : ℝ) : Set ℝ := {t ∈ unitInterval | A.run t ∈ radiusSet r}

theorem mem_radiusSet {y : Sph} {r : ℝ} : y ∈ radiusSet r ↔ y ≠ pole ∧ ‖value y‖ = r := by
  induction y using OnePoint.rec with
  | infty =>
    constructor
    · rintro ⟨z, -, hz⟩
      exact absurd hz (OnePoint.coe_ne_infty z)
    · exact fun h => absurd rfl h.1
  | coe z =>
    constructor
    · rintro ⟨w, hw, he⟩
      obtain rfl : w = z := OnePoint.coe_injective he
      exact ⟨OnePoint.coe_ne_infty _, hw⟩
    · exact fun h => ⟨z, h.2, rfl⟩

theorem isClosed_radiusSet (r : ℝ) : IsClosed (radiusSet r : Set Sph) := by
  have h : IsCompact {z : ℂ | ‖z‖ = r} := by
    have e : {z : ℂ | ‖z‖ = r} = Metric.sphere 0 r := by ext z; simp
    rw [e]; exact isCompact_sphere _ _
  exact (h.image OnePoint.continuous_coe).isClosed

theorem compact_radTimes (A : Curve) (r : ℝ) : IsCompact (radTimes A r) := by
  have h : IsClosed (unitInterval ∩ A.run ⁻¹' radiusSet r) :=
    (continuousOn_run A).preimage_isClosed_of_isClosed isClosed_Icc (isClosed_radiusSet r)
  exact isCompact_Icc.of_isClosed_subset h inter_subset_left

theorem proper_run {A : Curve} (hA : A ∈ properCurves) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    A.run t ≠ pt 0 ∧ A.run t ≠ pole := by
  have h : A.run t ∈ A.openTrace := ⟨t, ht, rfl⟩
  have h2 := disjoint_left.1 hA.2.2 h
  simp only [mem_insert_iff, mem_singleton_iff, not_or] at h2
  exact h2

theorem radTimes_facts {A : Curve} (hA : A ∈ properCurves) {r : ℝ} (hr : 0 < r) :
    (radTimes A r).Nonempty ∧ radTimes A r ⊆ Ioo (0 : ℝ) 1 := by
  have h0 : A.run 0 = pt 0 := hA.1
  have h1 : A.run 1 = pole := hA.2.1
  refine ⟨?_, fun t ht => ?_⟩
  · have hO : IsOpen ((((↑) : ℂ → OnePoint ℂ) '' Metric.closedBall (0 : ℂ) r)ᶜ) :=
      OnePoint.isOpen_compl_image_coe.2 ⟨Metric.isClosed_closedBall, isCompact_closedBall _ _⟩
    have hpole : A.run 1 ∈ (((↑) : ℂ → OnePoint ℂ) '' Metric.closedBall (0 : ℂ) r)ᶜ := by
      rw [h1]; exact OnePoint.infty_notMem_image_coe
    have hnear : ∀ᶠ t in 𝓝[<] (1 : ℝ),
        t ∈ Ioo (0 : ℝ) 1 ∧ A.run t ∈ (((↑) : ℂ → OnePoint ℂ) '' Metric.closedBall (0 : ℂ) r)ᶜ := by
      have hI : 𝓝[<] (1 : ℝ) ≤ 𝓝[unitInterval] 1 := by
        rw [← nhdsWithin_Ioo_eq_nhdsLT (zero_lt_one' ℝ)]
        exact nhdsWithin_mono _ Ioo_subset_Icc_self
      refine Filter.Eventually.and (Ioo_mem_nhdsLT (zero_lt_one' ℝ)) (hI ?_)
      exact (continuousOn_run A 1 (right_mem_Icc.2 zero_le_one)).preimage_mem_nhdsWithin
        (hO.mem_nhds hpole)
    obtain ⟨t1, ht1, hout⟩ := hnear.exists
    have hfin : ∀ t ∈ Icc 0 t1, A.run t ≠ pole := by
      intro t ht
      rcases ht.1.eq_or_lt with h | h
      · rw [← h, h0]; exact OnePoint.coe_ne_infty _
      · exact (proper_run hA ⟨h, ht.2.trans_lt ht1.2⟩).2
    have hcont : ContinuousOn (fun t => ‖value (A.run t)‖) (Icc 0 t1) := by
      intro t ht
      have hsub : Icc (0 : ℝ) t1 ⊆ unitInterval := Icc_subset_Icc_right ht1.2.le
      exact ((continuousAt_value (hfin t ht)).comp_continuousWithinAt
        ((continuousOn_run A t (hsub ht)).mono hsub)).norm
    have hbig : r ≤ ‖value (A.run t1)‖ := by
      have hp := hfin t1 (right_mem_Icc.2 ht1.1.le)
      revert hp hout
      induction A.run t1 using OnePoint.rec with
      | infty => exact fun _ hp => absurd rfl hp
      | coe z =>
        intro hout _
        by_contra h
        have h' : ‖z‖ < r := not_le.1 h
        exact hout ⟨z, mem_closedBall_zero_iff.2 h'.le, rfl⟩
    have hz : ‖value (A.run 0)‖ = 0 := by
      rw [h0]; exact norm_zero
    obtain ⟨t, ht, he⟩ := intermediate_value_Icc ht1.1.le hcont
      (show r ∈ Icc ‖value (A.run 0)‖ ‖value (A.run t1)‖ from ⟨le_of_eq_of_le hz hr.le, hbig⟩)
    exact ⟨t, ⟨ht.1, ht.2.trans ht1.2.le⟩, mem_radiusSet.2 ⟨hfin t ht, he⟩⟩
  · obtain ⟨htI, htr⟩ := ht
    obtain ⟨hp, hn⟩ := mem_radiusSet.1 htr
    refine ⟨htI.1.lt_of_ne fun h => ?_, htI.2.lt_of_ne fun h => ?_⟩
    · rw [← h, h0] at hn
      have hz : ‖value (pt 0)‖ = 0 := norm_zero
      exact hr.ne (hz.symm.trans hn)
    · rw [h, h1] at hp
      exact hp rfl

theorem firstRadius_eq {A : Curve} {r : ℝ} (h : (radTimes A r).Nonempty) :
    A.firstRadius r = sInf (radTimes A r) := by
  have hb : BddBelow (radTimes A r) := (compact_radTimes A r).bddBelow
  have h1 : sInf (radTimes A r) ≤ 1 := by
    obtain ⟨t, ht⟩ := h
    exact (csInf_le hb ht).trans ht.1.2
  show sInf (insert 1 (radTimes A r)) = _
  rw [csInf_insert hb h, inf_eq_right.2 h1]

theorem first_mem {A : Curve} (hA : A ∈ properCurves) {r : ℝ} (hr : 0 < r) :
    A.firstRadius r ∈ radTimes A r ∧ A.firstRadius r ∈ Ioo (0 : ℝ) 1 := by
  have h := radTimes_facts hA hr
  have hm := (compact_radTimes A r).sInf_mem h.1
  rw [← firstRadius_eq h.1] at hm
  exact ⟨hm, h.2 hm⟩

theorem last_mem {A : Curve} (hA : A ∈ properCurves) {r : ℝ} (hr : 0 < r) :
    A.lastRadius r ∈ radTimes A r ∧ A.lastRadius r ∈ Ioo (0 : ℝ) 1 := by
  have h := radTimes_facts hA hr
  have hm := (compact_radTimes A r).sSup_mem h.1
  exact ⟨hm, h.2 hm⟩

/-! ### Measurability of these times -/

/-- A continuous function on the sphere which vanishes exactly on the circle of radius `r`. -/
noncomputable def hitFn (r : ℝ) (y : Sph) : ℝ := OnePoint.rec 1 (fun z => min 1 |‖z‖ - r|) y

theorem hitFn_nonneg (r : ℝ) (y : Sph) : 0 ≤ hitFn r y := by
  induction y using OnePoint.rec with
  | infty => exact zero_le_one
  | coe z => exact le_min zero_le_one (abs_nonneg _)

theorem hitFn_eq_zero {r : ℝ} {y : Sph} : hitFn r y = 0 ↔ y ∈ radiusSet r := by
  rw [mem_radiusSet]
  induction y using OnePoint.rec with
  | infty =>
    exact ⟨fun h => absurd h one_ne_zero, fun h => absurd rfl h.1⟩
  | coe z =>
    change min 1 |‖z‖ - r| = 0 ↔ (OnePoint.some z : Sph) ≠ pole ∧ ‖z‖ = r
    constructor
    · intro h
      refine ⟨OnePoint.coe_ne_infty _, ?_⟩
      rcases le_total 1 |‖z‖ - r| with h1 | h1
      · rw [min_eq_left h1] at h
        exact absurd h one_ne_zero
      · rw [min_eq_right h1, abs_eq_zero, sub_eq_zero] at h
        exact h
    · rintro ⟨-, h⟩
      rw [h, sub_self, abs_zero, min_eq_right zero_le_one]

theorem continuous_hitFn (r : ℝ) : Continuous (hitFn r) := by
  refine continuous_iff_continuousAt.2 fun y => ?_
  induction y using OnePoint.rec with
  | infty =>
    refine OnePoint.continuousAt_infty'.2 (tendsto_const_nhds.congr' ?_)
    have h : (Metric.closedBall (0 : ℂ) (r+1))ᶜ ∈ coclosedCompact ℂ :=
      compl_mem_coclosedCompact.2 (by
        rw [Metric.isClosed_closedBall.closure_eq]; exact isCompact_closedBall _ _)
    filter_upwards [h] with z hz
    rw [mem_compl_iff, mem_closedBall_zero_iff, not_le] at hz
    change (1 : ℝ) = min 1 |‖z‖ - r|
    rw [min_eq_left]
    rw [abs_of_pos (by linarith)]; linarith
  | coe z =>
    refine OnePoint.continuousAt_coe.2 (Continuous.continuousAt ?_)
    exact continuous_const.min (continuous_norm.sub continuous_const).abs

theorem measurableSet_hit (r : ℝ) {u v : ℚ} (hu : 0 ≤ u) (huv : u ≤ v) (hv : v ≤ 1) :
    MeasurableSet {c : Curve | ∃ t ∈ Icc (u : ℝ) v, c.run t ∈ radiusSet r} := by
  haveI : BorelSpace Sph := ⟨rfl⟩
  let Q := {p : ℚ // p ∈ Icc u v}
  haveI : Nonempty Q := ⟨⟨u, le_rfl, huv⟩⟩
  let m : Curve → ℝ := fun c => ⨅ p : Q, hitFn r (c.run (p.1 : ℝ))
  have hm : Measurable m := Measurable.iInf fun p =>
    (continuous_hitFn r).measurable.comp (N1_1.measurable_run _)
  have hsub : Icc (u : ℝ) v ⊆ unitInterval :=
    Icc_subset_Icc (by exact_mod_cast hu) (by exact_mod_cast hv)
  have huv' : (u : ℝ) ≤ v := by exact_mod_cast huv
  have e : {c : Curve | ∃ t ∈ Icc (u : ℝ) v, c.run t ∈ radiusSet r} = m ⁻¹' {0} := by
    ext c
    have hg : ContinuousOn (fun t => hitFn r (c.run t)) (Icc (u : ℝ) v) :=
      (continuous_hitFn r).comp_continuousOn ((continuousOn_run c).mono hsub)
    have hb : BddBelow (range fun p : Q => hitFn r (c.run (p.1 : ℝ))) :=
      ⟨0, by rintro _ ⟨p, rfl⟩; exact hitFn_nonneg _ _⟩
    have hm0 : 0 ≤ m c := le_ciInf fun p => hitFn_nonneg _ _
    constructor
    · rintro ⟨t, ht, htr⟩
      have h0 : hitFn r (c.run t) = 0 := hitFn_eq_zero.2 htr
      refine le_antisymm (le_of_forall_pos_le_add fun ε hε => ?_) hm0
      obtain ⟨δ, hδ, hd⟩ := Metric.continuousOn_iff.1 hg t ht ε hε
      have hq : ∃ p : ℚ, p ∈ Icc u v ∧ dist (p : ℝ) t < δ := by
        rcases huv.eq_or_lt with h | h
        · have ht' : t = u := le_antisymm (by rw [h]; exact ht.2) ht.1
          exact ⟨u, ⟨le_rfl, huv⟩, by rw [ht', dist_self]; exact hδ⟩
        · have huv'' : (u : ℝ) < v := by exact_mod_cast h
          have hlt : max (u : ℝ) (t-δ) < min (v : ℝ) (t+δ) :=
            max_lt (lt_min huv'' (by linarith [ht.1])) (lt_min (by linarith [ht.2]) (by linarith))
          obtain ⟨p, hp1, hp2⟩ := exists_rat_btwn hlt
          rw [max_lt_iff] at hp1
          rw [lt_min_iff] at hp2
          refine ⟨p, ⟨by exact_mod_cast hp1.1.le, by exact_mod_cast hp2.1.le⟩, ?_⟩
          rw [Real.dist_eq, abs_lt]
          constructor <;> linarith [hp1.2, hp2.2]
      obtain ⟨p, hp, hpt⟩ := hq
      have hp' : (p : ℝ) ∈ Icc (u : ℝ) v := ⟨by exact_mod_cast hp.1, by exact_mod_cast hp.2⟩
      have h1 := hd _ hp' hpt
      rw [Real.dist_eq, h0, sub_zero] at h1
      have h2 : m c ≤ hitFn r (c.run (p : ℝ)) := ciInf_le hb (⟨p, hp⟩ : Q)
      linarith [(le_abs_self (hitFn r (c.run (p : ℝ))))]
    · intro h
      have h' : m c = 0 := h
      obtain ⟨t, ht, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.2 huv') hg
      refine ⟨t, ht, hitFn_eq_zero.1 (le_antisymm ?_ (hitFn_nonneg _ _))⟩
      rw [← h']
      refine le_ciInf fun p => hmin ?_
      exact ⟨by exact_mod_cast p.2.1, by exact_mod_cast p.2.2⟩
  rw [e]
  exact hm (measurableSet_singleton 0)

theorem measurable_firstRadius (r : ℝ) : Measurable fun c : Curve => c.firstRadius r := by
  refine measurable_of_Iio fun a => ?_
  have hlt : ∀ c : Curve, c.firstRadius r < a ↔ 1 < a ∨ ∃ t ∈ radTimes c r, t < a := by
    intro c
    have hb : BddBelow (insert 1 (radTimes c r)) :=
      ((compact_radTimes c r).insert 1).bddBelow
    show sInf (insert 1 (radTimes c r)) < a ↔ _
    rw [csInf_lt_iff hb (insert_nonempty _ _)]
    simp only [mem_insert_iff, exists_eq_or_imp]
  by_cases ha : 1 < a
  · have e : (fun c : Curve => c.firstRadius r) ⁻¹' Iio a = univ :=
      eq_univ_of_forall fun c => (hlt c).2 (Or.inl ha)
    rw [e]; exact MeasurableSet.univ
  have e : (fun c : Curve => c.firstRadius r) ⁻¹' Iio a
      = ⋃ q : ℚ, ⋃ (_ : 0 ≤ q ∧ (q : ℝ) < a),
        {c : Curve | ∃ t ∈ Icc ((0 : ℚ) : ℝ) q, c.run t ∈ radiusSet r} := by
    ext c
    simp only [mem_preimage, mem_Iio, mem_iUnion, mem_setOf_eq, exists_prop, Rat.cast_zero]
    rw [hlt, or_iff_right ha]
    constructor
    · rintro ⟨t, ht, hta⟩
      obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn hta
      have h0 : (0 : ℝ) ≤ q := ht.1.1.trans hq1.le
      exact ⟨q, ⟨by exact_mod_cast h0, hq2⟩, t, ⟨ht.1.1, hq1.le⟩, ht.2⟩
    · rintro ⟨q, ⟨-, hqa⟩, t, ht, htr⟩
      have hq1 : (q : ℝ) ≤ 1 := hqa.le.trans (not_lt.1 ha)
      exact ⟨t, ⟨⟨ht.1, ht.2.trans hq1⟩, htr⟩, ht.2.trans_lt hqa⟩
  rw [e]
  refine MeasurableSet.iUnion fun q => MeasurableSet.iUnion fun hq => ?_
  have hq1 : (q : ℝ) ≤ 1 := hq.2.le.trans (not_lt.1 ha)
  exact measurableSet_hit r le_rfl hq.1 (by exact_mod_cast hq1)

theorem measurable_lastRadius (r : ℝ) : Measurable fun c : Curve => c.lastRadius r := by
  refine measurable_of_Ioi fun a => ?_
  have hS : ∀ c : Curve, c.lastRadius r = sSup (radTimes c r) := fun c => rfl
  by_cases ha : a < 0
  · have e : (fun c : Curve => c.lastRadius r) ⁻¹' Ioi a = univ :=
      eq_univ_of_forall fun c => by
        show a < c.lastRadius r
        rw [hS]
        exact ha.trans_le (Real.sSup_nonneg fun t ht => ht.1.1)
    rw [e]; exact MeasurableSet.univ
  have ha0 : 0 ≤ a := not_lt.1 ha
  have e : (fun c : Curve => c.lastRadius r) ⁻¹' Ioi a
      = ⋃ q : ℚ, ⋃ (_ : a < (q : ℝ) ∧ q ≤ 1),
        {c : Curve | ∃ t ∈ Icc (q : ℝ) ((1 : ℚ) : ℝ), c.run t ∈ radiusSet r} := by
    ext c
    simp only [mem_preimage, mem_Ioi, mem_iUnion, mem_setOf_eq, exists_prop, Rat.cast_one]
    rw [hS]
    constructor
    · intro h
      have hne : (radTimes c r).Nonempty := by
        by_contra h0
        rw [not_nonempty_iff_eq_empty.1 h0, Real.sSup_empty] at h
        exact ha h
      obtain ⟨t, ht, hat⟩ := exists_lt_of_lt_csSup hne h
      obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn hat
      have h1 : (q : ℝ) ≤ 1 := hq2.le.trans ht.1.2
      exact ⟨q, ⟨hq1, by exact_mod_cast h1⟩, t, ⟨hq2.le, ht.1.2⟩, ht.2⟩
    · rintro ⟨q, ⟨haq, -⟩, t, ht, htr⟩
      have h0 : (0 : ℝ) ≤ t := (ha0.trans haq.le).trans ht.1
      exact haq.trans_le (ht.1.trans
        (le_csSup (compact_radTimes c r).bddAbove ⟨⟨h0, ht.2⟩, htr⟩))
  rw [e]
  refine MeasurableSet.iUnion fun q => MeasurableSet.iUnion fun hq => ?_
  have h0 : (0 : ℝ) ≤ q := ha0.trans hq.1.le
  exact measurableSet_hit r (by exact_mod_cast h0) hq.2 le_rfl

end IGBlueprint.Piece

end Nc_WindHelpers
end WindHelpers

section RayHelpers

set_option autoImplicit false
noncomputable section Nc_RayHelpers

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Piece

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N75_0Fin IGBlueprint.Lib.CurveBorel

attribute [-instance] curveTopology

/-- The capacity time of a parameter of the raw path of a ray. -/
def logit (x : ℝ) : ℝ := Real.log (x/(1-x))

/-- The inverse of `logit`. -/
def expit (y : ℝ) : ℝ := Real.exp y/(1+Real.exp y)

theorem expit_mem (y : ℝ) : expit y ∈ Ioo (0 : ℝ) 1 := by
  have h := Real.exp_pos y
  exact ⟨div_pos h (by linarith), (div_lt_one (by linarith)).2 (by linarith)⟩

theorem logit_expit (y : ℝ) : logit (expit y) = y := by
  have h := Real.exp_pos y
  have h1 : expit y/(1-expit y) = Real.exp y := by
    unfold expit
    have h2 : (1:ℝ)+Real.exp y ≠ 0 := by positivity
    rw [one_sub_div h2, add_sub_cancel_right, div_div_div_cancel_right₀ h2, div_one]
  unfold logit
  rw [h1, Real.log_exp]

theorem logit_lt {x y : ℝ} (hx : x ∈ Ioo (0:ℝ) 1) (hy : y ∈ Ioo (0:ℝ) 1) (h : x < y) : logit x < logit y := by
  have h1 : 0 < 1-x := by linarith [hx.2]
  have h2 : 0 < 1-y := by linarith [hy.2]
  refine Real.log_lt_log (div_pos hx.1 h1) ?_
  rw [div_lt_div_iff₀ h1 h2]
  nlinarith

theorem logit_le_iff {x y : ℝ} (hx : x ∈ Ioo (0:ℝ) 1) (hy : y ∈ Ioo (0:ℝ) 1) : logit x ≤ logit y ↔ x ≤ y := by
  constructor
  · intro h
    exact not_lt.1 fun hh => absurd (logit_lt hy hx hh) (not_lt.2 h)
  · intro h
    rcases h.lt_or_eq with h | rfl
    · exact (logit_lt hx hy h).le
    · rfl

/-- The argument of the tip is carried to the normalized path, and to the first visits of circles. -/
theorem curve_lift {e : PlaneRay} (hg : e.generated) (ht : Tendsto e.η atTop (Bornology.cobounded ℂ))
    (hne : ∀ t, e.η t ≠ 0) {θ : ℝ → ℝ} (hθ : e.physicalArg θ) :
    ∃ θ' : ℝ → ℝ, e.path.argLift θ' ∧ ∀ r > 0, e.path.firstRadius r ∈ Ioo (0:ℝ) 1 ∧
      θ' (e.path.firstRadius r) = θ (e.firstRadius r) := by
  set p := N24_5Ray.rawPath hg ht with hp
  have hpath : e.path = Curve.ofRaw p := N24_5Ray.path_eq_ofRaw hg ht
  have hmid (x : unitInterval) (h0 : 0 < (x:ℝ)) (h1 : (x:ℝ) < 1) : p x = pt (e.η (logit x)) := by
    show N24_5Ray.pathFun e x = _
    unfold N24_5Ray.pathFun
    rw [ite_eq_right (not_le.2 h0), ite_eq_left h1]
    rfl
  have hp0 (x : unitInterval) (h : (x:ℝ) ≤ 0) : p x = pt 0 := by
    show N24_5Ray.pathFun e x = _
    unfold N24_5Ray.pathFun
    rw [ite_eq_left h]
  have hp1 (x : unitInterval) (h : 1 ≤ (x:ℝ)) : p x = pole := by
    show N24_5Ray.pathFun e x = _
    unfold N24_5Ray.pathFun
    rw [ite_eq_right (by linarith), ite_eq_right (not_lt.2 h)]
  have hpt : Function.Injective (pt : ℂ → Sph) := fun a b h => OnePoint.coe_injective h
  have hnc : ∀ a b : unitInterval, a < b → ∃ x ∈ Icc a b, p x ≠ p a := by
    intro a b hab
    by_contra hc
    push Not at hc
    have hab' : (a:ℝ) < b := hab
    obtain ⟨c, hac, hcb⟩ := exists_between hab'
    obtain ⟨d, hcd, hdb⟩ := exists_between hcb
    have hc01 : c ∈ Ioo (0:ℝ) 1 := ⟨lt_of_le_of_lt a.2.1 hac, lt_of_lt_of_le hcb b.2.2⟩
    have hd01 : d ∈ Ioo (0:ℝ) 1 := ⟨hc01.1.trans hcd, lt_of_lt_of_le hdb b.2.2⟩
    have key (y : ℝ) (hy : y ∈ Icc (logit c) (logit d)) : pt (e.η y) = p a := by
      have hx := expit_mem y
      have h1 : c ≤ expit y := (logit_le_iff hc01 hx).1 (by rw [logit_expit]; exact hy.1)
      have h2 : expit y ≤ d := (logit_le_iff hx hd01).1 (by rw [logit_expit]; exact hy.2)
      have h3 := hc ⟨expit y, hx.1.le, hx.2.le⟩ ⟨show (a:ℝ) ≤ expit y from hac.le.trans h1,
        show expit y ≤ (b:ℝ) from h2.trans hdb.le⟩
      rw [hmid _ hx.1 hx.2] at h3
      simpa [logit_expit] using h3
    refine N24_5Ray.not_const_eta hg (logit_lt hc01 hd01 hcd) fun y hy => hpt ?_
    rw [key y hy, key _ (left_mem_Icc.2 (logit_lt hc01 hd01 hcd).le)]
  obtain ⟨E, hE, hEs, hE0, hE1, hrun⟩ := N30_1RawClock.exists_raw_clock hnc
  have hs0 : E.symm 0 = 0 := by
    conv_lhs => rw [← hE0]
    exact E.symm_apply_apply _
  have hs1 : E.symm 1 = 1 := by
    conv_lhs => rw [← hE1]
    exact E.symm_apply_apply _
  set w : ℝ → unitInterval := fun y => E.symm (projIcc 0 1 zero_le_one y) with hw
  have hw01 (y : ℝ) (hy : y ∈ Ioo (0:ℝ) 1) : (w y : ℝ) ∈ Ioo (0:ℝ) 1 := by
    have h : projIcc (0:ℝ) 1 zero_le_one y = ⟨y, hy.1.le, hy.2.le⟩ := projIcc_of_mem _ ⟨hy.1.le, hy.2.le⟩
    have h0 : (0 : unitInterval) < ⟨y, hy.1.le, hy.2.le⟩ := hy.1
    have h1 : (⟨y, hy.1.le, hy.2.le⟩ : unitInterval) < 1 := hy.2
    have h0' := hEs h0
    have h1' := hEs h1
    rw [hs0] at h0'
    rw [hs1] at h1'
    simp only [hw, h]
    exact ⟨h0', h1'⟩
  refine ⟨fun y => θ (logit (w y)), ⟨?_, ?_⟩, ?_⟩
  · have hwc : Continuous fun y => (w y : ℝ) :=
      continuous_subtype_val.comp (E.symm.continuous.comp continuous_projIcc)
    refine hθ.1.comp_continuousOn (ContinuousOn.log (hwc.continuousOn.div
      (continuousOn_const.sub hwc.continuousOn) fun y hy => ?_) fun y hy => ?_)
    · have := (hw01 y hy).2
      exact (by linarith : (0:ℝ) < 1 - (w y : ℝ)).ne'
    · have h := hw01 y hy
      exact (div_pos h.1 (by linarith [h.2])).ne'
  · intro t ht'
    have h01 := hw01 t ht'
    have h : projIcc (0:ℝ) 1 zero_le_one t = ⟨t, ht'.1.le, ht'.2.le⟩ := projIcc_of_mem _ ⟨ht'.1.le, ht'.2.le⟩
    have hval : e.path.run t = pt (e.η (logit (w t))) := by
      have h2 := hrun (w t)
      have h3 : (E (w t) : ℝ) = t := by simp only [hw, h, E.apply_symm_apply]
      rw [h3, ← hpath] at h2
      rw [h2, hmid _ h01.1 h01.2]
    rw [hval]
    refine ⟨OnePoint.coe_ne_infty _, fun hh => hne _ (hpt hh), ?_⟩
    exact (hθ.2 _).2
  · intro r hr
    obtain ⟨-, -, hT, hlt⟩ := N75_0Fin.timeStep e hg ht r hr
    set T := e.firstRadius r with hTdef
    have hx := expit_mem T
    set x0 : unitInterval := ⟨expit T, hx.1.le, hx.2.le⟩ with hx0
    have hrunx (x : unitInterval) : e.path.run (E x) = p x := by rw [hpath]; exact hrun x
    have hfirst : e.path.firstRadius r = (E x0 : ℝ) := by
      refine IsLeast.csInf_eq ⟨mem_insert_of_mem _ ⟨(E x0).2, ?_⟩, ?_⟩
      · rw [hrunx, hmid x0 hx.1 hx.2]
        refine ⟨_, ?_, rfl⟩
        show ‖e.η (logit (expit T))‖ = r
        rw [logit_expit, hT]
      · rintro t (rfl | ⟨htI, htr⟩)
        · exact (E x0).2.2
        set x := E.symm ⟨t, htI⟩ with hxdef
        have htx : (E x : ℝ) = t := by rw [hxdef, E.apply_symm_apply]
        rw [← htx, hrunx] at htr
        obtain ⟨z, hz, hzp⟩ := htr
        have hz' : ‖z‖ = r := hz
        have h0 : 0 < (x:ℝ) := by
          refine not_le.1 fun hh => ?_
          rw [hp0 x hh] at hzp
          rw [hpt hzp, norm_zero] at hz'
          exact hr.ne hz'
        have h1 : (x:ℝ) < 1 := by
          refine not_le.1 fun hh => ?_
          rw [hp1 x hh] at hzp
          exact OnePoint.coe_ne_infty _ hzp
        rw [hmid x h0 h1] at hzp
        have h2 : T ≤ logit x := not_lt.1 fun hh => by
          have h3 := hlt _ hh
          rw [← hpt hzp, hz'] at h3
          exact lt_irrefl _ h3
        have h4 : x0 ≤ x := (logit_le_iff hx ⟨h0, h1⟩).1 (by rw [logit_expit]; exact h2)
        rw [← htx]
        exact hE.monotone h4
    have hwx : w (E x0 : ℝ) = x0 := by
      simp only [hw, projIcc_val, E.symm_apply_apply]
    have h0 : (0 : unitInterval) < x0 := hx.1
    have h1 : x0 < 1 := hx.2
    have h0' := hE h0
    have h1' := hE h1
    rw [hE0] at h0'
    rw [hE1] at h1'
    rw [hfirst]
    refine ⟨⟨h0', h1'⟩, ?_⟩
    show θ (logit (w (E x0 : ℝ))) = θ T
    rw [hwx]
    show θ (logit (expit T)) = θ T
    rw [logit_expit]

/-- The center of the driver has the expected rate in the past too. -/
theorem back_rate {q ρ : ℝ} (μ : ℝ) (hq : 0 < q) (hρ : -2 < ρ) : ∀ᵐ e ∂wpLaw q ρ μ,
    Tendsto (fun t => e.reciprocalCenter ρ t/t) atBot (𝓝 (-(2*q*μ)/(ρ+2))) := by
  have hsq : 0 < Real.sqrt q := Real.sqrt_pos.2 hq
  have hρ2 : ρ+2 ≠ 0 := by linarith
  set P := wpLaw q ρ μ with hP
  have := (N38_6Fin.wp_law' μ hq hρ).1
  set Z : ℝ≥0 → PlaneRay → ℝ := fun s e => -(ρ+2)/(2*Real.sqrt q)*
    (e.reciprocalCenter ρ (-(s:ℝ))-e.reciprocalCenter ρ 0)+Real.sqrt q*μ*s with hZ
  have key (n : ℝ≥0) : ∃ B : ℝ≥0 → PlaneRay → ℝ, IsBrownianReal B P ∧ ∀ s ≤ n, ∀ e, Z s e = B (n-s) e - B n e := by
    obtain ⟨B, -, hB, he⟩ := N75_0Fin.driftStep q ρ μ hq hρ (-(n:ℝ))
    refine ⟨B, hB, fun s hs e => ?_⟩
    have h1 := he e (n-s)
    have h2 := he e n
    rw [NNReal.coe_sub hs] at h1
    rw [show -(n:ℝ)+((n:ℝ)-s) = -(s:ℝ) by ring] at h1
    rw [show -(n:ℝ)+(n:ℝ) = 0 by ring] at h2
    have h3 : e.reciprocalCenter ρ (-(s:ℝ))-e.reciprocalCenter ρ 0 =
        -2*(Real.sqrt q*B (n-s) e+q*μ*((n:ℝ)-s))/(ρ+2) - -2*(Real.sqrt q*B n e+q*μ*n)/(ρ+2) := by
      rw [← h1, ← h2]; ring
    have h4 : Real.sqrt q*Real.sqrt q = q := Real.mul_self_sqrt hq.le
    simp only [hZ, h3]
    field_simp
    linear_combination (μ*(s:ℝ))*h4
  have hGauss : IsGaussianProcess Z P := by
    refine ⟨fun I => ?_⟩
    set n := I.sup id with hn
    obtain ⟨B, hB, hZB⟩ := key n
    set J : Finset ℝ≥0 := insert n (I.image fun s => n-s) with hJ
    have hnJ : n ∈ J := Finset.mem_insert_self _ _
    have hmJ (s : I) : n-(s:ℝ≥0) ∈ J := Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ s.2)
    set L : (J → ℝ) →L[ℝ] (I → ℝ) := ContinuousLinearMap.pi fun s =>
      ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : J => ℝ) ⟨n-(s:ℝ≥0), hmJ s⟩ -
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : J => ℝ) ⟨n, hnJ⟩ with hL
    have h := (hB.toIsPreBrownianReal.isGaussianProcess.hasGaussianLaw J).map_fun L
    refine h.congr (Eventually.of_forall fun e => ?_)
    funext s
    have hs : (s:ℝ≥0) ≤ n := Finset.le_sup (f := id) s.2
    show B (n-(s:ℝ≥0)) e - B n e = Z s e
    rw [hZB s hs]
  have hmean (t : ℝ≥0) : ∫ e, Z t e ∂P = 0 := by
    obtain ⟨B, hB, hZB⟩ := key t
    have hB' := hB.toIsPreBrownianReal
    rw [show Z t = fun e => B (t-t) e - B t e from funext (hZB t le_rfl),
      integral_sub (hB'.integrable_eval _) (hB'.integrable_eval _), hB'.integral_eval, hB'.integral_eval, sub_zero]
  have hcov (s t : ℝ≥0) (hst : s ≤ t) : cov[Z s, Z t; P] = s := by
    obtain ⟨B, hB, hZB⟩ := key t
    have hB' := hB.toIsPreBrownianReal
    have hm (u : ℝ≥0) : MemLp (B u) 2 P := (hB'.isGaussianProcess.hasGaussianLaw_eval u).memLp_two
    rw [show Z s = B (t-s) - B t from funext (hZB s hst), show Z t = B (t-t) - B t from funext (hZB t le_rfl),
      tsub_self, covariance_sub_left (hm _) (hm _) ((hm _).sub (hm _)),
      covariance_sub_right (hm _) (hm _) (hm _), covariance_sub_right (hm _) (hm _) (hm _),
      hB'.covariance_eval, hB'.covariance_eval, hB'.covariance_eval, hB'.covariance_eval]
    rw [min_eq_right zero_le, min_eq_left (tsub_le_self : t-s ≤ t), min_eq_right zero_le, min_self,
      NNReal.coe_sub hst]
    simp
  have hcont : ∀ᵐ e ∂P, Continuous (Z · e) := by
    filter_upwards [(N38_6Fin.wp_law' μ hq hρ).2.1] with e he
    have hU := N24_5.continuous_U_of_generated he.1
    have hX : Continuous e.X := he.2.1
    have hc : Continuous fun t => e.reciprocalCenter ρ t := by
      unfold PlaneRay.reciprocalCenter PlaneRay.reciprocalU PlaneRay.reciprocalGap
      fun_prop
    exact (continuous_const.mul ((hc.comp NNReal.continuous_coe.neg).sub continuous_const)).add
      (continuous_const.mul NNReal.continuous_coe)
  have hZb : IsBrownianReal Z P :=
    { toIsPreBrownianReal := hGauss.isPreBrownianReal_of_covariance hmean hcov, cont := hcont }
  filter_upwards [QuantumZipper.BMLLN.ae_tendsto_div_atTop hZb] with e he
  have hneg : Tendsto (fun t : ℝ => (-t).toNNReal) atBot atTop :=
    tendsto_real_toNNReal_atTop.comp tendsto_neg_atBot_atTop
  have h1 := he.comp hneg
  have h2 : Tendsto (fun t : ℝ => e.reciprocalCenter ρ 0/t) atBot (𝓝 0) :=
    tendsto_const_nhds.div_atBot tendsto_id
  have h3 := h2.add ((h1.sub_const (Real.sqrt q*μ)).const_mul (2*Real.sqrt q/(ρ+2)))
  have h4 : 0+2*Real.sqrt q/(ρ+2)*(0-Real.sqrt q*μ) = -(2*q*μ)/(ρ+2) := by
    have h5 : Real.sqrt q*Real.sqrt q = q := Real.mul_self_sqrt hq.le
    field_simp
    linear_combination (-(2*μ))*h5
  rw [h4] at h3
  refine h3.congr' ?_
  filter_upwards [eventually_lt_atBot (0:ℝ)] with t ht
  have hc : (((-t).toNNReal : ℝ≥0) : ℝ) = -t := Real.coe_toNNReal _ (by linarith)
  simp only [Function.comp_apply, hZ, hc, neg_neg]
  have ht' : t ≠ 0 := ht.ne
  field_simp
  ring

/-- The winding rate of the first visits of small circles, read on the normalized path. -/
def EndSet (L : ℝ) : Set Curve :=
  {A | ∃ θ : ℝ → ℝ, A.argLift θ ∧ Tendsto (fun r => θ (A.firstRadius r)/Real.log r) (𝓝[>] 0) (𝓝 L)}

theorem ray_end {q ρ : ℝ} (μ : ℝ) (hq : 0 < q) (hρ : -2 < ρ) : ∀ᵐ e ∂wpLaw q ρ μ,
    e.path ∈ EndSet (2*q*μ/(ρ+2)) := by
  obtain ⟨-, C, -, H⟩ := N75_0Fin.corrected q ρ μ hq hρ
  filter_upwards [N38_6Fin.wp_reg μ hq hρ, H, back_rate μ hq hρ] with e ⟨hg, ht, hne⟩ ⟨h1, h2⟩ hb
  obtain ⟨θ, hθ⟩ := N76_9Fin.exists_physicalArg (N24_5.continuous_η_of_generated hg) hne
  obtain ⟨b₀, -, h4⟩ := h2 (-θ) (by unfold negativeAngle; rwa [neg_neg])
  obtain ⟨θ', hlift, hfirst⟩ := curve_lift hg ht hne hθ
  refine ⟨θ', hlift, ?_⟩
  set K := C+fullTurn*|ρ|/(ρ+2)+|b₀| with hK
  set T : ℝ → ℝ := fun r => e.firstRadius r with hTd
  have hlog : Tendsto Real.log (𝓝[>] 0) atBot := Real.tendsto_log_nhdsGT_zero
  have hinv : Tendsto (fun r => (Real.log r)⁻¹) (𝓝[>] 0) (𝓝 0) := hlog.inv_tendsto_atBot
  have hT (r : ℝ) (hr : 0 < r) : Real.log r - Real.log 4 ≤ T r ∧ T r ≤ Real.log r ∧ |θ (T r)+e.reciprocalCenter ρ (T r)| ≤ K := by
    obtain ⟨ha, hb', hc⟩ := h4 r hr
    rw [Real.log_div hr.ne' (by norm_num)] at ha
    refine ⟨ha, hb', ?_⟩
    have hd := h1 (T r)
    rw [abs_le] at hc hd ⊢
    have he := abs_le.1 (le_refl |b₀|)
    simp only [Pi.neg_apply] at hc
    constructor <;> linarith [hc.1, hc.2, hd.1, hd.2, he.1, he.2]
  have hTb : Tendsto T (𝓝[>] 0) atBot :=
    tendsto_atBot_mono' _ (by filter_upwards [self_mem_nhdsWithin] with r hr using (hT r hr).2.1) hlog
  have hratio : Tendsto (fun r => T r/Real.log r) (𝓝[>] 0) (𝓝 1) := by
    have h5 : Tendsto (fun r => (T r-Real.log r)*(Real.log r)⁻¹) (𝓝[>] 0) (𝓝 0) := by
      refine squeeze_zero_norm' (a := fun r => Real.log 4*|(Real.log r)⁻¹|) ?_
        (by simpa using hinv.abs.const_mul (Real.log 4))
      filter_upwards [self_mem_nhdsWithin] with r hr
      obtain ⟨ha, hb', -⟩ := hT r hr
      have h4' : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
      rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
      refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
      rw [abs_le]; exact ⟨by linarith, by linarith⟩
    have h6 := h5.add_const 1
    rw [zero_add] at h6
    refine h6.congr' ?_
    filter_upwards [hlog.eventually_lt_atBot 0] with r hr
    have : Real.log r ≠ 0 := hr.ne
    field_simp
    ring
  have hrc := (hb.comp hTb).mul hratio
  have herr : Tendsto (fun r => (θ (T r)+e.reciprocalCenter ρ (T r))*(Real.log r)⁻¹) (𝓝[>] 0) (𝓝 0) := by
    refine squeeze_zero_norm' (a := fun r => K*|(Real.log r)⁻¹|) ?_ (by simpa using hinv.abs.const_mul K)
    filter_upwards [self_mem_nhdsWithin] with r hr
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (hT r hr).2.2 (abs_nonneg _)
  have h7 := herr.sub hrc
  rw [show (0:ℝ) - -(2*q*μ)/(ρ+2)*1 = 2*q*μ/(ρ+2) by ring] at h7
  refine h7.congr' ?_
  filter_upwards [self_mem_nhdsWithin, hlog.eventually_lt_atBot 0, hTb.eventually_lt_atBot 0] with r hr hl hTr
  have hl' : Real.log r ≠ 0 := hl.ne
  have hT' : T r ≠ 0 := hTr.ne
  rw [(hfirst r hr).2]
  simp only [Function.comp_apply]
  show _ = θ (T r)/Real.log r
  field_simp
  ring

end IGBlueprint.Piece

end Nc_RayHelpers
end RayHelpers

section StubHelpers

set_option autoImplicit false
noncomputable section Nc_StubHelpers

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Piece

open IGBlueprint IGBlueprint.Lib

/-! ### The initial piece of a ray as a parametrised curve -/

/-- The initial piece run through on the unit interval. -/
def prun (η : ℝ → ℂ) (q : ℝ) (u : unitInterval) : ℂ :=
  if (u : ℝ) = 0 then 0 else η (q + Real.log u)

theorem continuous_prun {η : ℝ → ℂ} (hη : Continuous η) (h0 : Tendsto η atBot (𝓝 0)) (q : ℝ) :
    Continuous (prun η q) := by
  have h : Continuous fun x : ℝ => if x ≤ 0 then (0 : ℂ) else η (q + Real.log x) := by
    refine continuous_iff_continuousAt.2 fun x => ?_
    rcases lt_trichotomy x 0 with hx | hx | hx
    · refine (continuousAt_const (y := (0 : ℂ))).congr ?_
      filter_upwards [Iio_mem_nhds hx] with y hy
      exact (ite_eq_left (le_of_lt hy)).symm
    · subst hx
      rw [continuousAt_iff_continuous_left_right]
      constructor
      · refine (continuousWithinAt_const (b := (0 : ℂ))).congr (fun y hy => ?_) (by simp)
        exact ite_eq_left (mem_Iic.1 hy)
      · rw [← continuousWithinAt_Ioi_iff_Ici]
        have hl : Tendsto (fun y : ℝ => q + Real.log y) (𝓝[>] 0) atBot :=
          tendsto_atBot_add_const_left _ q Real.tendsto_log_nhdsGT_zero
        show Tendsto _ (𝓝[>] (0 : ℝ)) (𝓝 (if (0 : ℝ) ≤ 0 then (0 : ℂ) else η (q + Real.log 0)))
        rw [ite_eq_left (le_refl (0:ℝ))]
        refine (h0.comp hl).congr' ?_
        filter_upwards [self_mem_nhdsWithin] with y hy
        exact (ite_eq_right (not_le.2 hy)).symm
    · have : ContinuousAt (fun y => η (q + Real.log y)) x :=
        hη.continuousAt.comp (continuousAt_const.add (Real.continuousAt_log hx.ne'))
      refine this.congr ?_
      filter_upwards [Ioi_mem_nhds hx] with y hy
      exact (ite_eq_right (not_le.2 hy)).symm
  refine (h.comp continuous_subtype_val).congr fun u => ?_
  unfold prun
  by_cases hu : (u : ℝ) = 0
  · simp [hu]
  · have h0' : ¬ (u : ℝ) ≤ 0 := fun hle => hu (le_antisymm hle u.2.1)
    simp [hu, h0']

/-- The initial piece of a generated ray as a raw curve. -/
def prefRaw {e : PlaneRay} (hg : e.generated) (s : ℝ) : RawCurve :=
  ⟨fun u => pt (prun e.η s u), OnePoint.continuous_coe.comp
    (continuous_prun (N24_5.continuous_η_of_generated hg) (hg 0).1 s)⟩

theorem prefixTo_eq_ofRaw {e : PlaneRay} (hg : e.generated) (s : ℝ) : e.prefixTo s = Curve.ofRaw (prefRaw hg s) := by
  unfold PlaneRay.prefixTo Curve.ofFun
  congr 1
  have hraw : ∀ u : unitInterval, prefRaw hg s u = (fun t : ℝ => if t ≤ 0 then pt 0 else
      pt (e.η (s + Real.log t))) u := by
    intro u
    change pt (prun e.η s u) = _
    unfold prun
    by_cases hu : (u : ℝ) = 0
    · simp [hu]
    · have h0 : ¬ (u : ℝ) ≤ 0 := fun hle => hu (le_antisymm hle u.2.1)
      simp [hu, h0]
  have hs := Classical.epsilon_spec (p := fun p : RawCurve => ∀ u : unitInterval, p u =
    (fun t : ℝ => if t ≤ 0 then pt 0 else pt (e.η (s + Real.log t))) u) ⟨_, hraw⟩
  exact ContinuousMap.ext fun u => (hs u).trans (hraw u).symm

/-- The argument of the tip is carried to the initial piece, and to the first visits of small circles. -/
theorem prefix_lift {e : PlaneRay} (hg : e.generated) (ht : Tendsto e.η atTop (Bornology.cobounded ℂ))
    (hne : ∀ t, e.η t ≠ 0) {θ : ℝ → ℝ} (hθ : e.physicalArg θ) (s : ℝ) :
    ∃ θ' : ℝ → ℝ, (e.prefixTo s).argLift θ' ∧ ∀ r > 0, r < ‖e.η (s-1)‖ →
      (e.prefixTo s).firstRadius r ∈ Ioo (0:ℝ) 1 ∧ θ' ((e.prefixTo s).firstRadius r) = θ (e.firstRadius r) := by
  set p := prefRaw hg s with hp
  have hpath : e.prefixTo s = Curve.ofRaw p := prefixTo_eq_ofRaw hg s
  have hmid (x : unitInterval) (h0 : 0 < (x:ℝ)) : p x = pt (e.η (s + Real.log x)) := by
    show pt (prun e.η s x) = _
    unfold prun
    rw [ite_eq_right h0.ne']
  have hp0 (x : unitInterval) (h : (x:ℝ) = 0) : p x = pt 0 := by
    show pt (prun e.η s x) = _
    unfold prun
    rw [ite_eq_left h]
  have hpt : Function.Injective (pt : ℂ → Sph) := fun a b h => OnePoint.coe_injective h
  have hnc : ∀ a b : unitInterval, a < b → ∃ x ∈ Icc a b, p x ≠ p a := by
    intro a b hab
    by_contra hc
    push Not at hc
    have hab' : (a:ℝ) < b := hab
    obtain ⟨c, hac, hcb⟩ := exists_between hab'
    obtain ⟨d, hcd, hdb⟩ := exists_between hcb
    have hc0 : 0 < c := lt_of_le_of_lt a.2.1 hac
    have hd0 : 0 < d := hc0.trans hcd
    have key (y : ℝ) (hy : y ∈ Icc (s + Real.log c) (s + Real.log d)) : pt (e.η y) = p a := by
      have h1 : c ≤ Real.exp (y-s) := by
        rw [← Real.log_le_iff_le_exp hc0]; linarith [hy.1]
      have h2 : Real.exp (y-s) ≤ d := by
        rw [← Real.le_log_iff_exp_le hd0]; linarith [hy.2]
      have hx1 : Real.exp (y-s) ≤ 1 := h2.trans (hdb.le.trans b.2.2)
      have h3 := hc ⟨Real.exp (y-s), (Real.exp_pos _).le, hx1⟩ ⟨show (a:ℝ) ≤ Real.exp (y-s) from hac.le.trans h1,
        show Real.exp (y-s) ≤ (b:ℝ) from h2.trans hdb.le⟩
      rw [hmid _ (Real.exp_pos _)] at h3
      simpa [Real.log_exp] using h3
    have hlt : s + Real.log c < s + Real.log d := by
      have := Real.log_lt_log hc0 hcd
      linarith
    refine N24_5Ray.not_const_eta hg hlt fun y hy => hpt ?_
    rw [key y hy, key _ (left_mem_Icc.2 hlt.le)]
  obtain ⟨E, hE, hEs, hE0, hE1, hrun⟩ := N30_1RawClock.exists_raw_clock hnc
  have hs0 : E.symm 0 = 0 := by
    conv_lhs => rw [← hE0]
    exact E.symm_apply_apply _
  have hs1 : E.symm 1 = 1 := by
    conv_lhs => rw [← hE1]
    exact E.symm_apply_apply _
  set w : ℝ → unitInterval := fun y => E.symm (projIcc 0 1 zero_le_one y) with hw
  have hw01 (y : ℝ) (hy : y ∈ Ioo (0:ℝ) 1) : (w y : ℝ) ∈ Ioo (0:ℝ) 1 := by
    have h : projIcc (0:ℝ) 1 zero_le_one y = ⟨y, hy.1.le, hy.2.le⟩ := projIcc_of_mem _ ⟨hy.1.le, hy.2.le⟩
    have h0 : (0 : unitInterval) < ⟨y, hy.1.le, hy.2.le⟩ := hy.1
    have h1 : (⟨y, hy.1.le, hy.2.le⟩ : unitInterval) < 1 := hy.2
    have h0' := hEs h0
    have h1' := hEs h1
    rw [hs0] at h0'
    rw [hs1] at h1'
    simp only [hw, h]
    exact ⟨h0', h1'⟩
  refine ⟨fun y => θ (s + Real.log (w y)), ⟨?_, ?_⟩, ?_⟩
  · have hwc : Continuous fun y => (w y : ℝ) :=
      continuous_subtype_val.comp (E.symm.continuous.comp continuous_projIcc)
    refine hθ.1.comp_continuousOn (continuousOn_const.add
      (ContinuousOn.log hwc.continuousOn fun y hy => ?_))
    exact (hw01 y hy).1.ne'
  · intro t ht'
    have h01 := hw01 t ht'
    have h : projIcc (0:ℝ) 1 zero_le_one t = ⟨t, ht'.1.le, ht'.2.le⟩ := projIcc_of_mem _ ⟨ht'.1.le, ht'.2.le⟩
    have hval : (e.prefixTo s).run t = pt (e.η (s + Real.log (w t))) := by
      have h2 := hrun (w t)
      have h3 : (E (w t) : ℝ) = t := by simp only [hw, h, E.apply_symm_apply]
      rw [h3, ← hpath] at h2
      rw [h2, hmid _ h01.1]
    rw [hval]
    refine ⟨OnePoint.coe_ne_infty _, fun hh => hne _ (hpt hh), ?_⟩
    exact (hθ.2 _).2
  · intro r hr hrs
    obtain ⟨-, -, hT, hlt⟩ := N75_0Fin.timeStep e hg ht r hr
    set T := e.firstRadius r with hTdef
    have hTs : T ≤ s-1 := not_lt.1 fun hh => absurd (hlt _ hh) (not_lt.2 hrs.le)
    have hx1 : Real.exp (T-s) < 1 := Real.exp_lt_one_iff.2 (by linarith)
    set x0 : unitInterval := ⟨Real.exp (T-s), (Real.exp_pos _).le, hx1.le⟩ with hx0
    have hrunx (x : unitInterval) : (e.prefixTo s).run (E x) = p x := by rw [hpath]; exact hrun x
    have hlog : s + Real.log (x0:ℝ) = T := by
      show s + Real.log (Real.exp (T-s)) = T
      rw [Real.log_exp]; ring
    have hfirst : (e.prefixTo s).firstRadius r = (E x0 : ℝ) := by
      refine IsLeast.csInf_eq ⟨mem_insert_of_mem _ ⟨(E x0).2, ?_⟩, ?_⟩
      · rw [hrunx, hmid x0 (Real.exp_pos _), hlog]
        exact ⟨_, hT, rfl⟩
      · rintro t (rfl | ⟨htI, htr⟩)
        · exact (E x0).2.2
        set x := E.symm ⟨t, htI⟩ with hxdef
        have htx : (E x : ℝ) = t := by rw [hxdef, E.apply_symm_apply]
        rw [← htx, hrunx] at htr
        obtain ⟨z, hz, hzp⟩ := htr
        have hz' : ‖z‖ = r := hz
        have h0 : 0 < (x:ℝ) := by
          refine lt_of_le_of_ne x.2.1 fun hh => ?_
          rw [hp0 x hh.symm] at hzp
          rw [hpt hzp, norm_zero] at hz'
          exact hr.ne hz'
        rw [hmid x h0] at hzp
        have h2 : T ≤ s + Real.log x := not_lt.1 fun hh => by
          have h3 := hlt _ hh
          rw [← hpt hzp, hz'] at h3
          exact lt_irrefl _ h3
        have h4 : x0 ≤ x := by
          show Real.exp (T-s) ≤ (x:ℝ)
          rw [← Real.le_log_iff_exp_le h0]; linarith
        rw [← htx]
        exact hE.monotone h4
    have h0 : (0 : unitInterval) < x0 := Real.exp_pos (T-s)
    have h1 : x0 < 1 := hx1
    have h0' := hE h0
    have h1' := hE h1
    rw [hE0] at h0'
    rw [hE1] at h1'
    have hwx : w (E x0 : ℝ) = x0 := by
      simp only [hw, projIcc_val, E.symm_apply_apply]
    rw [hfirst]
    refine ⟨⟨h0', h1'⟩, ?_⟩
    show θ (s + Real.log (w (E x0 : ℝ))) = θ T
    rw [hwx, hlog]

/-! ### The statistic -/

/-- The winding rate at the start of a curve, read along the radii `1/(n+2)`. -/
def stubStat (g : ℝ) (c : Curve) : ℝ :=
  limUnder atTop fun n : ℕ => -g * wind c (1/2) (c.firstRadius (1/((n:ℝ)+2))) / Real.log (1/((n:ℝ)+2))

theorem measurable_stubStat (g : ℝ) : Measurable (stubStat g) := by
  refine (StronglyMeasurable.limUnder fun n => ?_).measurable
  exact ((measurable_const.mul (measurable_wind measurable_const (measurable_firstRadius _))).div_const
    _).stronglyMeasurable

/-- The statistic of any initial piece of a ray is the winding rate of the whole path at the start. -/
theorem stub_value (g s : ℝ) {e : PlaneRay} (hg : e.generated) (ht : Tendsto e.η atTop (Bornology.cobounded ℂ))
    (hne : ∀ t, e.η t ≠ 0) {θ : ℝ → ℝ} (hθ : e.path.argLift θ) {j : ℝ}
    (hj : Tendsto (fun r => -g*θ (e.path.firstRadius r)/Real.log r) (𝓝[>] 0) (𝓝 j)) :
    stubStat g (e.prefixTo s) = j := by
  obtain ⟨Θ, hΘ⟩ := N76_9Fin.exists_physicalArg (N24_5.continuous_η_of_generated hg) hne
  obtain ⟨θp, hp, hpf⟩ := curve_lift hg ht hne hΘ
  obtain ⟨θs, hs, hsf⟩ := prefix_lift hg ht hne hΘ s
  set r0 : ℕ → ℝ := fun n => 1/((n:ℝ)+2) with hr0
  have h2 : Tendsto (fun n : ℕ => (n:ℝ)+2) atTop atTop :=
    tendsto_atTop_add_const_right atTop 2 tendsto_natCast_atTop_atTop
  have h3 : Tendsto r0 atTop (𝓝[>] 0) := by
    have : r0 = fun n : ℕ => ((n:ℝ)+2)⁻¹ := by
      funext n; simp only [hr0, one_div]
    rw [this]
    exact tendsto_inv_atTop_nhdsGT_zero.comp h2
  have hl0 : Tendsto (fun n => (Real.log (r0 n))⁻¹) atTop (𝓝 0) :=
    (Real.tendsto_log_nhdsGT_zero.comp h3).inv_tendsto_atBot
  have hhalf : (1/2 : ℝ) ∈ Ioo (0 : ℝ) 1 := by constructor <;> norm_num
  have hsmall : ∀ᶠ n in atTop, r0 n < ‖e.η (s-1)‖ :=
    (h3.mono_right nhdsWithin_le_nhds).eventually_lt_const (norm_pos_iff.2 (hne _))
  have h := (hj.comp h3).add (hl0.const_mul (g*(θs (1/2) - θp (1/2) + θ (1/2))))
  rw [mul_zero, add_zero] at h
  refine Tendsto.limUnder_eq (h.congr' ?_)
  filter_upwards [hsmall] with n hn
  have hr : 0 < r0 n := by positivity
  obtain ⟨hpm, hpv⟩ := hpf (r0 n) hr
  obtain ⟨hsm, hsv⟩ := hsf (r0 n) hr hn
  have e1 := wind_eq hθ hhalf hpm
  have e2 := wind_eq hp hhalf hpm
  have e3 := wind_eq hs hhalf hsm
  have e4 : θ (e.path.firstRadius (r0 n)) = Θ (e.firstRadius (r0 n)) - θp (1/2) + θ (1/2) := by
    linarith
  change _ = -g * wind (e.prefixTo s) (1/2) ((e.prefixTo s).firstRadius (r0 n)) / Real.log (r0 n)
  simp only [Function.comp_apply]
  rw [e3, hsv, e4]
  ring

/-! ### The ray of a proper curve with stub geometry -/

theorem prefix_nonempty {A : Curve} (h : stubGeometry A) (s : ℝ) :
    {t ∈ unitInterval | A.part 0 t = (coordinateRay A).prefixTo s}.Nonempty := by
  have hm : StrictMono ((coordinateRay A).capTime A) := h.2.2.2.1
  have h0 : ∀ u, 0 ≤ (coordinateRay A).capTime A u := fun u =>
    Real.sInf_nonneg fun t ht => ht.1.1
  have hpos : 0 < (coordinateRay A).capTime A s := (h0 (s - 1)).trans_lt (hm (by linarith))
  rcases Set.eq_empty_or_nonempty
    {t ∈ unitInterval | A.part 0 t = (coordinateRay A).prefixTo s} with he | hne
  · rw [PlaneRay.capTime, he, Real.sInf_empty] at hpos
    exact absurd hpos (lt_irrefl 0)
  · exact hne

/-- The tip of the ray is a point of the curve, at a time which is not the first one. -/
theorem tip_time {A : Curve} (h : stubGeometry A) :
    ∃ τ : ℝ → ℝ, (∀ s, τ s ∈ Ioc (0:ℝ) 1 ∧ A.run (τ s) = pt ((coordinateRay A).η s)) ∧ Tendsto τ atTop (𝓝 1) := by
  have hg : (coordinateRay A).generated := h.2.1
  have hm : StrictMono ((coordinateRay A).capTime A) := h.2.2.2.1
  have hlim : Tendsto ((coordinateRay A).capTime A) atTop (𝓝 1) := h.2.2.2.2.2.2.1
  choose τ hτ using prefix_nonempty h
  have hle : ∀ s, (coordinateRay A).capTime A s ≤ τ s := fun s =>
    csInf_le ⟨0, fun t ht => ht.1.1⟩ (hτ s)
  have h0 : ∀ u, 0 ≤ (coordinateRay A).capTime A u := fun u =>
    Real.sInf_nonneg fun t ht => ht.1.1
  refine ⟨τ, fun s => ⟨⟨((h0 (s-1)).trans_lt (hm (by linarith))).trans_le (hle s), (hτ s).1.2⟩, ?_⟩, ?_⟩
  · rw [← N31_6.finish_part A 0 (τ s), (hτ s).2, N27_1.PrefixState.finish_prefixTo hg]
  · exact tendsto_of_tendsto_of_tendsto_of_le_of_le hlim tendsto_const_nhds hle fun s => (hτ s).1.2

/-- The ray of a proper curve with an argument runs off to infinity and avoids the origin. -/
theorem ray_facts {A : Curve} (hA : A ∈ properCurves) (h : stubGeometry A) {θ : ℝ → ℝ} (hθ : A.argLift θ) :
    Tendsto (coordinateRay A).η atTop (Bornology.cobounded ℂ) ∧ ∀ s, (coordinateRay A).η s ≠ 0 := by
  obtain ⟨τ, hτ, hτ1⟩ := tip_time h
  have h2 : A.run 1 = pole := hA.2.1
  refine ⟨?_, fun s hs => ?_⟩
  · have h1 : Tendsto (fun s => pt ((coordinateRay A).η s)) atTop (𝓝 (A.run 1)) :=
      (((N17_2Window.continuous_run A).tendsto 1).comp hτ1).congr fun s => (hτ s).2
    rw [h2] at h1
    rw [Metric.cobounded_eq_cocompact, ← coclosedCompact_eq_cocompact, ← OnePoint.comap_coe_nhds_infty,
      tendsto_comap_iff]
    exact h1
  · have hlt : τ s < 1 := lt_of_le_of_ne (hτ s).1.2 fun hh => by
      have h3 := (hτ s).2
      rw [hh, h2] at h3
      exact OnePoint.coe_ne_infty _ h3.symm
    refine (hθ.2 _ ⟨(hτ s).1.1, hlt⟩).2.1 ?_
    rw [(hτ s).2, hs]

/-! ### The initial piece of the stationary ray is a random curve -/

theorem aemeasurable_stub {q ρ : ℝ} (μ : ℝ) (hq : 0 < q) (hρ : -2 < ρ) (s : ℝ) :
    AEMeasurable (fun a : PlaneRay => a.prefixTo s) (wpLaw q ρ μ) := by
  refine ⟨N26_1Fin.prefCurve (fun _ => s), N26_1Fin.measurable_prefCurve measurable_const, ?_⟩
  have hP := N38_6Fin.wp_law' μ hq hρ
  filter_upwards [hP.2.1] with e he
  have hg : e.generated := he.1
  have hU : Continuous e.U := continuous_iff_continuousAt.2 fun u =>
    ((hg (u + 1)).2.1 u (by simp)).continuousAt (Iic_mem_nhds (by linarith))
  exact (N26_1Fin.prefCurve_eq (fun _ => s) (N22_1Fin.starts_of
    ⟨hU, N24_5.continuous_η_of_generated hg, he.2.1⟩ (hg 0).1)).symm

end IGBlueprint.Piece

end Nc_StubHelpers
end StubHelpers

section StubRoot

set_option autoImplicit false
noncomputable section Nc_StubRoot

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Root812I

open IGBlueprint IGBlueprint.AnnularCut

-- the curve space keeps only the topology of its metric, as elsewhere in the library
attribute [-instance] curveTopology

theorem stubStatistic (h772 : T77_2) : StubStatistic := by
  intro p hp l
  refine ⟨IGBlueprint.Piece.stubStat (AnnularCut.γ p), IGBlueprint.Piece.measurable_stubStat _,
    fun β => ?_, fun j P hP => ?_⟩
  · have hq : 0 < p.q ∧ p.q < 4 := hp.1
    have hr : 0 < p.r := hp.2.1.trans hp.2.2
    have hsq : 0 < Real.sqrt p.q := Real.sqrt_pos.2 hq.1
    have hlam : lam p.q = π/Real.sqrt p.q := rfl
    have hρ2 : p.ρ+2 = p.r*Real.sqrt p.q/π := by
      unfold PairParameters.ρ PairParameters.left PairParameters.right
      rw [hlam]
      field_simp
      ring
    have hρ : -2 < p.ρ := by
      have h1 : 0 < p.r*Real.sqrt p.q/π := div_pos (mul_pos hr hsq) Real.pi_pos
      linarith
    have e : -(AnnularCut.γ p)*(2*p.q*(-β/Real.sqrt p.q)/(p.ρ+2)) = β := by
      have h1 : Real.sqrt p.q*Real.sqrt p.q = p.q := Real.mul_self_sqrt hq.1.le
      have hs : Real.sqrt p.q ≠ 0 := hsq.ne'
      have hpi : (π:ℝ) ≠ 0 := Real.pi_ne_zero
      have hr' : p.r ≠ 0 := hr.ne'
      unfold AnnularCut.γ fullTurn
      rw [hρ2]
      field_simp
      linear_combination (-β)*h1
    have hae : ∀ᵐ a ∂wpLaw p.q p.ρ (-β/Real.sqrt p.q),
        IGBlueprint.Piece.stubStat (AnnularCut.γ p) (a.prefixTo (-(l : ℝ))) = β := by
      filter_upwards [IGBlueprint.Lib.N38_6Fin.wp_reg (-β/Real.sqrt p.q) hq.1 hρ,
        IGBlueprint.Piece.ray_end (-β/Real.sqrt p.q) hq.1 hρ] with a ⟨hg, ht, hne⟩ ⟨θ, hθ, hlim⟩
      have h2 := hlim.const_mul (-(AnnularCut.γ p))
      rw [e] at h2
      exact IGBlueprint.Piece.stub_value _ _ hg ht hne hθ (h2.congr fun r => (mul_div_assoc _ _ _).symm)
    exact (ae_map_iff (IGBlueprint.Piece.aemeasurable_stub _ hq.1 hρ _)
      (IGBlueprint.Piece.measurable_stubStat _ (measurableSet_singleton β))).2 hae
  · filter_upwards [(h772 p P hp hP.1 false).1, hP.1.2.1, hP.2] with x hx hpr hw
    obtain ⟨θ, hθ, h0, -⟩ := hw.1
    have hfacts := IGBlueprint.Piece.ray_facts hpr.1 hx.1 hθ
    have hpath : (coordinateRay x.1).path = x.1 := hx.1.1
    have hθ' : (coordinateRay x.1).path.argLift θ := by rw [hpath]; exact hθ
    refine IGBlueprint.Piece.stub_value _ _ hx.1.2.1 hfacts.1 hfacts.2 hθ' ?_
    rw [hpath]; exact h0

end IGBlueprint.Root812I


end Nc_StubRoot
end StubRoot


#print axioms IGBlueprint.Root812I.stubStatistic

section Eight
set_option autoImplicit false
attribute [-instance] IGBlueprint.curveTopology
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical
namespace IGBlueprint.Root812I
open IGBlueprint IGBlueprint.AnnularCut IGBlueprint.SelSupplier3

/-- The root with `RetainedMeas` and `GaussianProb` proved. -/
theorem initial_root7 (h772 : T77_2) (h791 : T791) (h801 : T801) (h804 : T804) (h805 : T805M)
    (hGB : ∀ p, p.good → GoodBorelAE p) (hgb : ∀ p, p.good → GrowthAlong p) : InitialGivenObservation :=
  initial_root h772 h791 h801 h804 h805 (retained_meas_of h772) hGB
    (fun p _ I hI => IGBlueprint.QLines.gaussian_prob p I (I.markedW_of hI)) hgb (stubStatistic h772)

#print axioms initial_root7

end IGBlueprint.Root812I
end Eight
