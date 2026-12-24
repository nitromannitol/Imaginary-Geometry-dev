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
import IGBlueprint.Lib.N74_0FinMar
import IGBlueprint.Lib.N81_1FinRev
import IGBlueprint.Lib.N27_1StoppedRead
import IGBlueprint.S73ChangesData
import IGBlueprint.S79GaussianData
import IGBlueprint.Lib.N10_9MsFin
import IGBlueprint.Lib.DefectA06Cut
import IGBlueprint.Lib.N77_2FinMea
import IGBlueprint.Lib.N22_1CurveParts
import IGBlueprint.Lib.N30_1PastGeometry
import IGBlueprint.Lib.N2_9Base
import IGBlueprint.S77OrderedData
import IGBlueprint.S77SupportData
import IGBlueprint.S78AnnulusData
import IGBlueprint.S80ClockData
import IGBlueprint.S80EntranceData
import IGBlueprint.S81EndsData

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





section File_S78Annulus

set_option autoImplicit false
noncomputable section Nc_S78Annulus

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint

theorem n78_2 (I : AnnularCut) (p : PairParameters) (hp : p.good)
    (hI : I.marked) (hs : I.separated) (hm : I.outer.matched p) :
    ∀ P Q : Measure DirectedPair, I.twoRules p P → I.twoRules p Q → P = Q := by
  sorry

theorem n78_1 (p : PairParameters) (P : Measure DirectedPair)
    (hp : p.good) (hP : OrderedResampling p P) :
    ∃ N : ℕ,
      (∃ s t : ℚ, s ≤ -(N : ℚ) ∧ t ≤ -(N : ℚ) ∧ 0 < P {x | singleEnds x.1 s t}) ∧
      ∀ s t : ℚ, s ≤ -(N : ℚ) → t ≤ -(N : ℚ) →
      let F := fun x : DirectedPair => retainedPair x.1 s t
      let J := P.restrict {x | singleEnds x.1 s t}
      ∃ (R : ℕ → Measure OuterTrial) (L : ℕ → (Curve × Curve × ℤ) → Measure OuterTrial),
        (∀ n, (R n).map OuterTrial.full = J ∧ OuterTrial.observationKernel p (R n) ∧
          Given (R n) (fun x => F x.full) id (L n) ∧ ∀ D : ℝ, ∃ R', OuterTrial.deeper p (R n) R' D) ∧
        ∀ᵐ z ∂J.map F, ∃ n, 0 < L n z {x | x.test = true} := by
  sorry

end IGBlueprint

end Nc_S78Annulus
end File_S78Annulus


section File_S79Gaussian

set_option autoImplicit false
noncomputable section Nc_S79Gaussian

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint

theorem n79_1 (p : PairParameters) (I : AnnularCut) (hp : p.good)
    (hI : I.marked) (hs : I.separated) (hm : I.outer.matched p) :
    I.twoGraphs p (I.experiment p) ∧
      (∀ A, I.twoGraphs p A → A =ᵐ[I.gaussian p] I.experiment p) ∧
      0 < I.successProbability p ∧
      I.twoRules p (I.selected p) ∧
      (∀ R, I.twoRules p R → R = I.selected p) ∧
      (∀ R : Measure OuterTrial, OuterTrial.observationKernel p R →
        Given (normalize (R.restrict {x | x.test = true})) OuterTrial.data OuterTrial.crossing
          (fun J => J.selected p)) ∧
      AnnularCut.growthMeasurable p ∧
      ∀ s ∈ Ioo 0 I.modulus, I.grows p s (I.unselectedGrowth p s) ∧ I.restarts p s ∧ I.growsAlong p s := by
  sorry

end IGBlueprint

end Nc_S79Gaussian
end File_S79Gaussian


section File_S80Clock

set_option autoImplicit false
noncomputable section Nc_S80Clock

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint
theorem n80_1 (p : PairParameters) (hp : p.good) (M : OuterObservation) (hM : M.good) (hm : M.matched p) :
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
            ∀ A, I.lineBefore p h false A → ((A.map (I.logPoint ∘ value)).times J.stub.finish).encard ≤ 1 := by
  sorry

theorem n80_2 (p : PairParameters) (hp : p.good) (M : OuterObservation) (hM : M.good) (hm : M.matched p)
    (a : ℝ) (ha : a ∈ Ioo 0 1) :
    let L := Real.log a⁻¹
    ∃ s₀ > L, ∀ I : AnnularCut, I.marked → I.separated → I.outer = M →
      s₀ ≤ I.modulus → testCircle I a →
      NormalAt ((I.gaussian p).map (fixedCircle p I a))
        (L*I.slope p) (L-L^2/I.modulus) ∧
      (∀ s ∈ Ioo s₀ I.modulus,
        (∀ᵐ J ∂I.growthLaw p s, testCircle J a ∧ J.separated) →
        NormalAt ((I.growthLaw p s).map (fun J => J.slope p-I.slope p)) 0
          (s⁻¹-I.modulus⁻¹)) ∧
      ∀ F : Fld I.window → AnnularCut, AEMeasurable F (I.gaussian p) →
        (∀ᵐ h ∂I.gaussian p, I.grownIn p h (F h).modulus (F h) ∧
          (F h).modulus ∈ Icc (I.modulus-2) I.modulus ∧ testCircle (F h) a) →
        Conditional (I.gaussian p) F id
          (fun J R => HasLawOn R (restrictField J.window) (J.gaussian p)) →
        2 < I.modulus →
        (∫ h, ((F h).slope p-I.slope p)^2 ∂I.gaussian p) ≤
          (I.modulus-2)⁻¹-I.modulus⁻¹ := by
  sorry

theorem n80_3 (p : PairParameters) (hp : p.good) (M : OuterObservation) (hM : M.good) (hm : M.matched p) :
    ∃ s₀, ∀ a b C : ℝ, s₀ ≤ a → a ≤ b → 0 ≤ C →
      ∃ ε > (0 : ℝ≥0∞), ∀ I : AnnularCut,
        I.marked → I.separated → I.outer = M → I.modulus ∈ Icc a b →
        |I.slope p| ≤ C → ε ≤ I.successProbability p := by
  sorry

end IGBlueprint

end Nc_S80Clock
end File_S80Clock


section File_S80Entrance

set_option autoImplicit false
noncomputable section Nc_S80Entrance

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint
theorem n80_4 (p : PairParameters) (M : OuterObservation) (hp : p.good) (hM : M.good) (hm : M.matched p) :
    ∃ s₀ : ℝ, ∀ (s : ℕ → ℝ) (μ : ℕ → Measure AnnularCut), s₀ ≤ s 0 →
      selectedTransitions p M s μ →
      ∃ R : Measure (markedHistory M), unselectedEntrance p M s μ R ∧
        ∃! ζ : Measure ℝ, (∀ c : ℝ, ζ (Icc (-c) c) < ⊤) ∧
          gaussianSteps p s ζ (R.map Prod.fst) := by
  sorry

/-- The reference on an initial segment includes its whole past
from minus infinity in physical log-capacity time. -/
theorem n80_5 (p : PairParameters) (M : OuterObservation) (hp : p.good) (hM : M.good) (hm : M.matched p)
    (s : ℕ → ℝ) (μ : ℕ → Measure AnnularCut) (hs : selectedTransitions p M s μ)
    (R : Measure (markedHistory M)) (h : unselectedEntrance p M s μ R)
    (ζ : Measure ℝ) (hζ : gaussianSteps p s ζ (R.map Prod.fst)) :
    let F := fun x : markedHistory M => annularLimit p x.1
    let V := win (D \ {0})
    ∃ L : ℝ → Measure (markedHistory M), R = Measure.bind ζ L ∧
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
          (∀ᵐ x ∂L c, F x = c) := by
  sorry

end IGBlueprint

end Nc_S80Entrance
end File_S80Entrance


section File_S81Ends

set_option autoImplicit false
noncomputable section Nc_S81Ends

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint
theorem n81_1 (p : PairParameters) (hp : p.good) (P : Measure DirectedPair)
    (hP : OrderedResampling p P) :
    (∀ᵐ x ∂P, let j := windingStats p x.1
      x.1.windingEnds p j.1 j.2 ∧ x.2.windingEnds p j.1 j.2 ∧
        windingStats p x.2 = j) ∧
    Recovers P Prod.fst (fun x => windingStats p x.1) ∧
    Recovers P Prod.snd (fun x => windingStats p x.1) ∧
    Conditional P (windingStats p ∘ Prod.fst) id (fun _ J => OrderedResampling p J) ∧
    (∀ β, ∀ᵐ x ∂canonicalPair p β, (windingStats p x.1).1 = β) ∧
    OrderedResampling p.swap (P.map directedReverse) := by
  sorry

theorem n81_2 (p : PairParameters) (hp : p.good) (j : ℝ × ℝ) (P : Measure DirectedPair)
    (hP : fixedEnds p j P) :
    ∃ N : ℕ, ∃ E : ℕ → Set DirectedPair,
      Monotone E ∧ (∀ n, MeasurableSet (E n)) ∧ P (⋃ n, E n)ᶜ = 0 ∧
      ∀ n ≥ N, ∀ m ≥ n,
        ((P.restrict (E n)).map (tailStubObservation m ∘ Prod.fst)) ≪
          stubReference p j (-(m : ℝ)) (-(m : ℝ)) := by
  sorry

theorem n81_3 (p : PairParameters) (hp : p.good) (j : ℝ × ℝ) :
    let R := twoCanonicalEnds p j
    (∀ β t, let P := wpLaw p.q p.ρ (-β/Real.sqrt p.q)
      Recovers P (fun e s => cis (circlePhase p e (min t s)))
        (fun e => (e.prefixTo t,angleCorrection p e t))) ∧
    (∃ P : Measure (ℝ → ℝ),
      CircleBrownian (circleVariance p) (circleDrift p j.1) (circleDrift p j.2) P ∧
      (∀ S > (0 : ℝ), ∃ (K : ℕ → ((ℝ → ℂ) × (ℝ → ℂ) × ℝ) → Measure ((ℝ → ℂ) × ℝ)),
        (∀ n, Given P (circleTails n) (recentCircle S) (K n)) ∧
        ∀ᵐ X ∂P, Tendsto
          (fun n => tv (K n (circleTails n X)) (P.map (recentCircle S))) atTop (𝓝 0)) ∧
      (∀ S > (0 : ℝ), ∀ n : ℕ, S < n →
        Conditional P (circleTails n) (midDisplacement S) (fun z J =>
          NormalAt J (S*z.2.2/n) (2*circleVariance p*S*(1-S/n)))) ∧
      ∃ F : ℕ → ((ℝ → ℂ) × (ℝ → ℂ) × ℝ) → Curve × Curve × ℤ,
        (∀ n, Equivalent ((P.map (circleTails n)).map (F n)) (R.map (stubWithInteger p n))) ∧
        ∀ V, commonTailValue P circleTails V → ∃ c, ∀ᵐ X ∂P, V X = c) ∧
    ∀ Q : Measure ((PlaneRay × PlaneRay) × ℤ), Q ≪ R → IsProbabilityMeasure Q →
      ∀ V, commonTailValue Q (stubWithInteger p) V → ∃ c, ∀ᵐ x ∂Q, V x = c := by
  sorry

/-- The uniqueness statement is on a fiber with both winding
statistics held fixed. Dilation acts on the pair in the same chart. -/
theorem n77_0 (p : PairParameters) (hp : p.good) :
    (∀ j P Q, fixedEnds p j P → fixedEnds p j Q → P = Q) ∧
    (∀ j P, fixedEnds p j P →
      j.1 = j.2 ∧ P = canonicalPair p j.1 ∧
      (∀ a > 0, P.map (fun x => (x.1.map (dilation a),x.2.map (dilation a))) = P) ∧
      ∀ F, commonVariable P F → ∃ c, ∀ᵐ x ∂P, F x = c) ∧
    (∀ β, fixedEnds p (β,β) (canonicalPair p β)) := by
  sorry

end IGBlueprint

end Nc_S81Ends
end File_S81Ends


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

namespace IGBlueprint.Root812I
open MeasureTheory Set
open IGBlueprint IGBlueprint.AnnularCut IGBlueprint.SelSupplier3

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

end IGBlueprint.Root812I


/-! # The first end of the canonical pair (piece of node 81.1), with the marginal law of node 74.0 put in

The two definitions are those of the node file, word for word. -/

set_option autoImplicit false
noncomputable section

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
    ∃ θ' : ℝ → ℝ, e.path.argLift θ' ∧ ∀ r > 0, θ' (e.path.firstRadius r) = θ (e.firstRadius r) := by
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
    show θ (logit (w (e.path.firstRadius r))) = θ T
    rw [hfirst, hwx]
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
  rw [hfirst r hr]
  simp only [Function.comp_apply]
  show _ = θ (T r)/Real.log r
  field_simp
  ring

theorem trace_end {q ρ : ℝ} (μ : ℝ) (hq : 0 < q ∧ q < 4) (hρ : -2 < ρ) : ∀ᵐ A ∂wpTrace q ρ μ,
    A ∈ EndSet (2*q*μ/(ρ+2)) := by
  have := (N38_6Fin.wp_law' μ hq.1 hρ).1
  set Q := wpLaw q ρ μ with hQ
  set Nice : PlaneRay → Prop := fun e => (e.generated ∧ Tendsto e.η atTop (Bornology.cobounded ℂ) ∧ Continuous e.X) ∧
    N24_5.pathM e ∈ EndSet (2*q*μ/(ρ+2)) with hNice
  have hae : ∀ᵐ e ∂Q, Nice e := by
    filter_upwards [N38_6Fin.wp_reg μ hq.1 hρ, (N38_6Fin.wp_law' μ hq.1 hρ).2.1, ray_end μ hq.1 hρ] with e h1 h2 h3
    refine ⟨⟨h1.1, h1.2.1, h2.2.1⟩, ?_⟩
    rwa [← N24_5.path_eq_pathM (N24_5.mem_regSet h1.1 h1.2.1)]
  set N := toMeasurable Q {e | ¬ Nice e} with hNd
  have hN : Q N = 0 := by rw [measure_toMeasurable]; exact hae
  have hsub : ∀ e ∉ N, Nice e := fun e he => not_not.1 fun hh => he (subset_toMeasurable _ _ hh)
  set A := N23_1Fin.decodeRay ⁻¹' Nᶜ with hAd
  have hA : MeasurableSet A := N23_1Fin.measurable_decodeRay (measurableSet_toMeasurable _ _).compl
  have hf : Measurable (N24_5.pathM ∘ N23_1Fin.decodeRay) := N24_5.measurable_pathM.comp N23_1Fin.measurable_decodeRay
  set S := (N24_5.pathM ∘ N23_1Fin.decodeRay) '' A with hSd
  have hSG : S ⊆ EndSet (2*q*μ/(ρ+2)) := by
    rintro _ ⟨c, hc, rfl⟩
    exact (hsub _ hc).2
  have hS : AnalyticSet S := hA.analyticSet_image hf
  have hQm : wpTrace q ρ μ = Q.map N24_5.pathM := N73_1Fin.wpTrace_eq hq hρ
  rw [hQm]
  have hnull : NullMeasurableSet S (Q.map N24_5.pathM) :=
    InteractingSLE.analyticSet_nullMeasurableSet hS _
  have h0 : (Q.map N24_5.pathM) Sᶜ = 0 := by
    rw [Measure.map_apply₀ N24_5.measurable_pathM.aemeasurable hnull.compl]
    refine measure_mono_null (fun e he => ?_) hN
    by_contra hh
    obtain ⟨⟨hg, htr, hX⟩, -⟩ := hsub e hh
    have h3 : N23_1Fin.decodeRay (N23_1Fin.encodeRay e) = e :=
      N23_1Fin.decode_encode ⟨N24_5.continuous_U_of_generated hg, N24_5.continuous_η_of_generated hg, hX⟩
    refine he ⟨N23_1Fin.encodeRay e, ?_, ?_⟩
    · rw [hAd, mem_preimage, h3]; exact hh
    · simp only [Function.comp_apply, h3]
  refine (ae_iff.2 h0).mono fun x hx => hSG hx

end IGBlueprint.Piece

namespace IGBlueprint.Root811

attribute [-instance] curveTopology

/-- The statistic of the end at the start of the curve. -/
def firstEnd (p : PairParameters) (A : Curve) (c : ℝ) : Prop :=
  ∃ θ : ℝ → ℝ, A.argLift θ ∧
    Tendsto (fun r => -(AnnularCut.γ p)*θ (A.firstRadius r)/Real.log r) (𝓝[>] 0) (𝓝 c)

/-- In the canonical law the statistic of the first end is the parameter. -/
def CanonicalFirstEnd : Prop := ∀ (p : PairParameters), p.good → ∀ β : ℝ,
  ∀ᵐ x ∂canonicalPair p β, firstEnd p x.1 β

theorem canonicalFirstEnd_of_marg (h : ∀ p : PairParameters, p.good → ∀ β : ℝ,
    (canonicalPair p β).map Prod.fst = wpTrace p.q p.ρ (-β / Real.sqrt p.q)) : CanonicalFirstEnd := by
  intro p hp β
  have hq : 0 < p.q ∧ p.q < 4 := hp.1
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
  have hA := IGBlueprint.Piece.trace_end (-β/Real.sqrt p.q) hq hρ
  rw [← h p hp β] at hA
  filter_upwards [ae_of_ae_map measurable_fst.aemeasurable hA] with x ⟨θ, hθ, ht⟩
  refine ⟨θ, hθ, ?_⟩
  have e : -(AnnularCut.γ p)*(2*p.q*(-β/Real.sqrt p.q)/(p.ρ+2)) = β := by
    have h1 : Real.sqrt p.q*Real.sqrt p.q = p.q := Real.mul_self_sqrt hq.1.le
    have hs : Real.sqrt p.q ≠ 0 := hsq.ne'
    have hpi : (π:ℝ) ≠ 0 := Real.pi_ne_zero
    have hr' : p.r ≠ 0 := hr.ne'
    unfold AnnularCut.γ fullTurn
    rw [hρ2]
    field_simp
    linear_combination (-β)*h1
  have h2 := ht.const_mul (-(AnnularCut.γ p))
  rw [e] at h2
  exact h2.congr fun r => (mul_div_assoc _ _ _).symm

theorem canonicalFirstEnd : CanonicalFirstEnd :=
  canonicalFirstEnd_of_marg fun p hp β => (IGBlueprint.Lib.N74_0Fin.marginalStep p hp β).1

end IGBlueprint.Root811

#print axioms IGBlueprint.Root811.canonicalFirstEnd

section GermFile

/-! The first end of a curve, as a germ at its start. It is unchanged by passing to a longer curve. -/

noncomputable section

open Set Filter Topology
open scoped Real unitInterval

namespace IGBlueprint.Root811.Germ

open IGBlueprint.Lib.N81_1Fin (NC run_iso rep_nc)

def germLift (A : Curve) (δ : ℝ) (θ : ℝ → ℝ) : Prop :=
  ContinuousOn θ (Ioo 0 δ) ∧
    ∀ t ∈ Ioo (0 : ℝ) δ, A.run t ≠ pole ∧ A.run t ≠ pt 0 ∧
      cis (θ t) = value (A.run t)/‖value (A.run t)‖

def germEnd (p : PairParameters) (A : Curve) (c : ℝ) : Prop :=
  A.run 0 = pt 0 ∧ ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ ∃ θ, germLift A δ θ ∧
    Tendsto (fun r => -(AnnularCut.γ p)*θ (A.firstRadius r)/Real.log r) (𝓝[>] 0) (𝓝 c)

theorem contAt_value {q : Sph} (h : q ≠ pole) : ContinuousAt value q := by
  induction q using OnePoint.rec with
  | infty => exact absurd rfl h
  | coe z =>
    rw [OnePoint.continuousAt_coe]
    exact continuousAt_id

theorem value_pt (z : ℂ) : value (pt z) = z := rfl

theorem mem_radiusSet {q : Sph} {r : ℝ} (hr : 0 < r) :
    q ∈ radiusSet r ↔ q ≠ pole ∧ ‖value q‖ = r := by
  constructor
  · rintro ⟨z, hz, rfl⟩
    exact ⟨OnePoint.coe_ne_infty z, hz⟩
  · rintro ⟨h, hv⟩
    induction q using OnePoint.rec with
    | infty => exact absurd rfl h
    | coe z => exact ⟨z, hv, rfl⟩

/-- **Transport along a clock.** -/
theorem germ_transport (p : PairParameters) {A B : Curve} {h : ℝ → ℝ} {a c : ℝ} (ha : 0 < a) (ha1 : a ≤ 1)
    (hc : ContinuousOn h (Icc 0 a)) (hm : StrictMonoOn h (Icc 0 a)) (h0 : h 0 = 0) (h1 : h a ≤ 1)
    (hrun : ∀ s ∈ Icc 0 a, B.run (h s) = A.run s) (hA0 : A.run 0 = pt 0) (hB : germEnd p B c) :
    germEnd p A c := by
  obtain ⟨-, δ, hδ, hδ1, θ, ⟨hθc, hθ⟩, hlim⟩ := hB
  have hz : (0 : ℝ) ∈ Icc 0 a := ⟨le_rfl, ha.le⟩
  have hpos : ∀ s ∈ Ioc 0 a, 0 < h s := fun s hs => by
    have := hm hz (Ioc_subset_Icc_self hs) hs.1
    rwa [h0] at this
  obtain ⟨a0, ha0, ha0a, hsm⟩ : ∃ a0, 0 < a0 ∧ a0 ≤ a ∧ h a0 < δ := by
    have ht : Tendsto h (𝓝[Ioc 0 a] 0) (𝓝 0) := by
      have := (hc 0 hz).mono (Ioc_subset_Icc_self (a := (0 : ℝ)) (b := a))
      rwa [ContinuousWithinAt, h0] at this
    have hne : (𝓝[Ioc 0 a] (0 : ℝ)).NeBot := left_nhdsWithin_Ioc_neBot ha
    obtain ⟨a0, h2, h3⟩ := ((ht.eventually (Iio_mem_nhds hδ)).and self_mem_nhdsWithin).exists
    exact ⟨a0, h3.1, h3.2, h2⟩
  have hsub : Icc 0 a0 ⊆ Icc 0 a := Icc_subset_Icc_right ha0a
  have hin : ∀ s ∈ Ioc 0 a0, h s ∈ Ioo 0 δ := fun s hs => by
    refine ⟨hpos s ⟨hs.1, hs.2.trans ha0a⟩, lt_of_le_of_lt ?_ hsm⟩
    exact hm.monotoneOn (hsub (Ioc_subset_Icc_self hs)) (hsub ⟨ha0.le, le_rfl⟩) hs.2
  have hA : ∀ s ∈ Ioc 0 a0, A.run s ≠ pole ∧ A.run s ≠ pt 0 ∧
      cis (θ (h s)) = value (A.run s)/‖value (A.run s)‖ := fun s hs => by
    rw [← hrun s (hsub (Ioc_subset_Icc_self hs))]
    exact hθ _ (hin s hs)
  have hA' : ∀ s ∈ Icc 0 a0, A.run s ≠ pole := fun s hs => by
    rcases eq_or_lt_of_le hs.1 with h' | h'
    · rw [← h', hA0]
      exact OnePoint.coe_ne_infty 0
    · exact (hA s ⟨h', hs.2⟩).1
  set f := fun s => ‖value (A.run s)‖ with hf
  have hfc : ContinuousOn f (Icc 0 a0) := by
    intro s hs
    have h01 : Icc 0 a0 ⊆ unitInterval := Icc_subset_Icc_right (ha0a.trans ha1)
    have := (contAt_value (hA' s hs)).comp_continuousWithinAt
      (((IGBlueprint.Lib.N1_2.continuousOn_run A) s (h01 hs)).mono h01)
    exact this.norm
  have hf0 : f 0 = 0 := by simp only [hf, hA0, value_pt, norm_zero]
  have hfa : 0 < f a0 := by
    have h2 := hA a0 ⟨ha0, le_rfl⟩
    refine norm_pos_iff.2 fun h3 => ?_
    have h4 : A.run a0 ∈ radiusSet 0 ∨ True := Or.inr trivial
    have h5 : ∀ q : Sph, q ≠ pole → value q = 0 → q = pt 0 := by
      intro q hq hv
      induction q using OnePoint.rec with
      | infty => exact absurd rfl hq
      | coe z => exact congrArg pt hv
    exact h2.2.1 (h5 _ h2.1 h3)
  refine ⟨hA0, a0, ha0, ha0a.trans ha1, θ ∘ h, ⟨?_, fun s hs => hA s (Ioo_subset_Ioc_self hs)⟩, ?_⟩
  · refine hθc.comp (hc.mono (Ioo_subset_Icc_self.trans hsub)) fun s hs => ?_
    exact hin s (Ioo_subset_Ioc_self hs)
  refine hlim.congr' ?_
  have hsmall : ∀ᶠ r in 𝓝[>] (0 : ℝ), r < f a0 :=
    mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hfa)
  filter_upwards [hsmall, self_mem_nhdsWithin] with r hr (hr0 : 0 < r)
  set K := Icc 0 a0 ∩ f ⁻¹' {r} with hK
  have hKc : IsCompact K :=
    isCompact_Icc.of_isClosed_subset (hfc.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton)
      inter_subset_left
  have hKne : K.Nonempty := by
    obtain ⟨s, hs, he⟩ := intermediate_value_Icc ha0.le hfc (show r ∈ Icc (f 0) (f a0) from
      ⟨by rw [hf0]; exact hr0.le, hr.le⟩)
    exact ⟨s, hs, he⟩
  obtain ⟨T, hTK, hTmin⟩ := hKc.exists_isLeast hKne
  have hT0 : 0 < T := by
    refine lt_of_le_of_ne hTK.1.1 fun h' => ?_
    have : f T = r := hTK.2
    rw [← h', hf0] at this
    exact hr0.ne this
  have hTmem : A.run T ∈ radiusSet r := (mem_radiusSet hr0).2 ⟨hA' T hTK.1, hTK.2⟩
  have hTa : T ∈ Icc 0 a := hsub hTK.1
  have hA1 : A.firstRadius r = T := by
    refine IsLeast.csInf_eq ⟨Or.inr ⟨⟨hTK.1.1, hTK.1.2.trans (ha0a.trans ha1)⟩, hTmem⟩, fun t ht => ?_⟩
    rcases ht with rfl | ⟨htI, ht⟩
    · exact hTK.1.2.trans (ha0a.trans ha1)
    rcases le_or_gt t a0 with h' | h'
    · exact hTmin ⟨⟨htI.1, h'⟩, ((mem_radiusSet hr0).1 ht).2⟩
    · exact hTK.1.2.trans h'.le
  have hhT : h T ≤ 1 := (hm.monotoneOn hTa ⟨ha.le, le_rfl⟩ hTa.2).trans h1
  have hB1 : B.firstRadius r = h T := by
    refine IsLeast.csInf_eq ⟨Or.inr ⟨⟨(hpos T ⟨hT0, hTa.2⟩).le, hhT⟩, ?_⟩, fun u hu => ?_⟩
    · rwa [hrun T hTa]
    rcases hu with rfl | ⟨huI, hu⟩
    · exact hhT
    by_contra hlt
    push Not at hlt
    have himg : u ∈ h '' Icc 0 T := by
      have hcT : ContinuousOn h (Icc 0 T) := hc.mono (Icc_subset_Icc_right hTa.2)
      exact intermediate_value_Icc hT0.le hcT ⟨by rw [h0]; exact huI.1, hlt.le⟩
    obtain ⟨s, hs, rfl⟩ := himg
    have hsa : s ∈ Icc 0 a := ⟨hs.1, hs.2.trans hTa.2⟩
    rw [hrun s hsa] at hu
    have h2 : T ≤ s := hTmin ⟨⟨hs.1, hs.2.trans hTK.1.2⟩, ((mem_radiusSet hr0).1 hu).2⟩
    rw [le_antisymm hs.2 h2] at hlt
    exact lt_irrefl _ hlt
  simp only [Function.comp, hA1, hB1]

/-! ## Clocks of curves constant on no interval -/

def ext (e : unitInterval ≃o unitInterval) (x : ℝ) : ℝ := e (projIcc 0 1 zero_le_one x)

theorem ext_coe (e : unitInterval ≃o unitInterval) (t : unitInterval) : ext e t = e t := by
  rw [ext, projIcc_val]

theorem ext_mem (e : unitInterval ≃o unitInterval) (x : ℝ) : ext e x ∈ unitInterval := (e _).2

theorem ext_cont (e : unitInterval ≃o unitInterval) : Continuous (ext e) :=
  continuous_subtype_val.comp (e.continuous.comp continuous_projIcc)

theorem ext_mono (e : unitInterval ≃o unitInterval) : StrictMonoOn (ext e) (Icc 0 1) := by
  intro x hx y hy hxy
  have h1 := ext_coe e ⟨x, hx⟩
  have h2 := ext_coe e ⟨y, hy⟩
  simp only at h1 h2
  rw [h1, h2]
  exact e.strictMono (a := ⟨x, hx⟩) (b := ⟨y, hy⟩) hxy

theorem ext_zero (e : unitInterval ≃o unitInterval) : ext e 0 = 0 := by
  have h := ext_coe e ⊥
  have hb : ((⊥ : unitInterval) : ℝ) = 0 := rfl
  rw [e.map_bot, hb] at h
  exact h

theorem ext_one (e : unitInterval ≃o unitInterval) : ext e 1 = 1 := by
  have h := ext_coe e ⊤
  have hb : ((⊤ : unitInterval) : ℝ) = 1 := rfl
  rw [e.map_top, hb] at h
  exact h

theorem ext_symm (e : unitInterval ≃o unitInterval) {x : ℝ} (hx : x ∈ unitInterval) :
    ext e (ext e.symm x) = x := by
  have h1 := ext_coe e.symm ⟨x, hx⟩
  simp only at h1
  rw [h1, ext_coe, e.apply_symm_apply]

/-- The path of the prefix of a ray. -/
def pre (e : PlaneRay) (T s : ℝ) : Sph := if s ≤ 0 then pt 0 else pt (e.η (T + Real.log s))

theorem prefix_eq (e : PlaneRay) (T : ℝ) : e.prefixTo T = Curve.ofFun (pre e T) := rfl

theorem pre_cont {e : PlaneRay} {T : ℝ} (hg : e.geometricTo T) : ContinuousOn (pre e T) unitInterval := by
  set G := fun s : ℝ => if s ≤ 0 then (0 : ℂ) else e.η (T + Real.log s) with hG
  have he : pre e T = fun s => pt (G s) := by
    funext s
    simp only [pre, hG]
    split_ifs <;> rfl
  rw [he]
  refine OnePoint.continuous_coe.comp_continuousOn fun s hs => ?_
  rcases eq_or_lt_of_le hs.1 with h | h
  · subst h
    have h0 : G 0 = 0 := by simp [hG]
    rw [ContinuousWithinAt, h0, Metric.tendsto_nhdsWithin_nhds]
    intro ε hε
    have h1 : ∀ᶠ x in atBot, dist (e.η x) 0 < ε := Metric.tendsto_nhds.1 hg.1 ε hε
    obtain ⟨M, hM⟩ := eventually_atBot.1 h1
    refine ⟨Real.exp (M - T), Real.exp_pos _, fun {x} hx hd => ?_⟩
    simp only [hG]
    split_ifs with h2
    · simpa using hε
    push Not at h2
    refine hM _ ?_
    rw [Real.dist_eq, sub_zero, abs_of_pos h2] at hd
    have := (Real.log_lt_log h2 hd).le
    rw [Real.log_exp] at this
    linarith
  · have hat : ContinuousWithinAt (fun x => e.η (T + Real.log x)) (unitInterval ∩ Ioi 0) s := by
      have hmap : MapsTo (fun x => T + Real.log x) (unitInterval ∩ Ioi 0) (Iic T) := fun x hx => by
        have := Real.log_nonpos hx.1.1 hx.1.2
        show T + Real.log x ≤ T
        linarith
      have hl : ContinuousWithinAt (fun x => T + Real.log x) (unitInterval ∩ Ioi 0) s :=
        (continuousAt_const.add (Real.continuousAt_log h.ne')).continuousWithinAt
      exact ContinuousWithinAt.comp (g := e.η) (f := fun x => T + Real.log x) (s := unitInterval ∩ Ioi 0)
        (t := Iic T) (x := s) (hg.2.2.1 _ (hmap ⟨hs, h⟩)) hl hmap
    have h2 : ContinuousWithinAt G (unitInterval ∩ Ioi 0) s := by
      refine hat.congr (fun x hx => ?_) ?_
      · simp only [hG, if_neg (not_le.2 (show 0 < x from hx.2))]
      · simp only [hG, if_neg (not_le.2 h)]
    exact h2.mono_of_mem_nhdsWithin (inter_mem_nhdsWithin _ (Ioi_mem_nhds h))

theorem pre_nc {e : PlaneRay} {T : ℝ} (hg : e.geometricTo T) : NC (pre e T) := by
  intro a ha b hb hab
  by_contra hn
  push Not at hn
  set a' := (a+b)/2 with ha'
  have h1 : a < a' := by simp only [ha']; linarith
  have h2 : a' < b := by simp only [ha']; linarith
  have h3 : 0 < a' := lt_of_le_of_lt ha.1 h1
  have hb0 : 0 < b := h3.trans h2
  have hl : T + Real.log b ≤ T := by
    have := Real.log_nonpos hb0.le hb.2
    linarith
  have hlt : T + Real.log a' < T + Real.log b := by
    have := Real.log_lt_log h3 h2
    linarith
  have hconst : ∀ x ∈ Icc (T + Real.log a') (T + Real.log b), pt (e.η x) = pre e T a := by
    intro x hx
    set u := Real.exp (x - T) with hu
    have hu1 : a' ≤ u := by
      rw [hu, ← Real.exp_log h3]
      exact Real.exp_le_exp.2 (by linarith [hx.1])
    have hu2 : u ≤ b := by
      rw [hu, ← Real.exp_log hb0]
      exact Real.exp_le_exp.2 (by linarith [hx.2])
    have := hn u ⟨h1.le.trans hu1, hu2⟩
    rw [← this]
    simp only [pre, if_neg (not_le.2 (Real.exp_pos (x - T))), hu, Real.log_exp]
    rw [show T + (x - T) = x by ring]
  refine IGBlueprint.Lib.N27_1.StoppedRead.not_const_eta_to hg hlt hl fun x hx => ?_
  exact OnePoint.coe_injective ((hconst x hx).trans (hconst _ ⟨le_rfl, hlt.le⟩).symm)

/-- The canonical run of a ray prefix. -/
theorem pre_run {e : PlaneRay} {T : ℝ} (hg : e.geometricTo T) :
    ∃ d : unitInterval ≃o unitInterval, ∀ s ∈ unitInterval, (e.prefixTo T).run (ext d s) = pre e T s := by
  obtain ⟨d, hd⟩ := run_iso (pre_cont hg) (pre_nc hg)
  refine ⟨d, fun s hs => ?_⟩
  have h1 := ext_coe d ⟨s, hs⟩
  simp only at h1
  rw [h1, prefix_eq]
  exact hd ⟨s, hs⟩

theorem pre_start {e : PlaneRay} {T : ℝ} (hg : e.geometricTo T) : (e.prefixTo T).run 0 = pt 0 := by
  obtain ⟨d, hd⟩ := pre_run hg
  have := hd 0 ⟨le_rfl, zero_le_one⟩
  rw [ext_zero] at this
  rw [this, pre, if_pos le_rfl]

theorem prefix_nc {e : PlaneRay} {T : ℝ} (hg : e.geometricTo T) : NC (e.prefixTo T).run := by
  obtain ⟨d, hd⟩ := pre_run hg
  intro a ha b hb hab
  have hab' : ext d.symm a < ext d.symm b := ext_mono d.symm ha hb hab
  obtain ⟨t, ht, hne⟩ := pre_nc hg _ (ext_mem d.symm a) _ (ext_mem d.symm b) hab'
  have htI : t ∈ unitInterval := ⟨(ext_mem d.symm a).1.trans ht.1, ht.2.trans (ext_mem d.symm b).2⟩
  have hmo := (ext_mono d).monotoneOn
  refine ⟨ext d t, ⟨?_, ?_⟩, ?_⟩
  · have := hmo (ext_mem d.symm a) htI ht.1
    rwa [ext_symm d ha] at this
  · have := hmo htI (ext_mem d.symm b) ht.2
    rwa [ext_symm d hb] at this
  · rw [hd t htI]
    have h2 := hd _ (ext_mem d.symm a)
    rw [ext_symm d ha] at h2
    rwa [h2]

/-- **A ray prefix and a longer curve have the same first end.** -/
theorem germ_of_prefix (p : PairParameters) {e : PlaneRay} {T : ℝ} (hg : e.geometricTo T) {B : Curve}
    (hB : NC B.run) (hp : Curve.Prefix (e.prefixTo T) B) (c : ℝ) :
    germEnd p (e.prefixTo T) c ↔ germEnd p B c := by
  obtain ⟨t, htI, ht⟩ := hp
  set A := e.prefixTo T with hA
  have hA0 : A.run 0 = pt 0 := pre_start hg
  have hGc : ContinuousOn (fun s => B.run (t*s)) unitInterval := by
    refine (IGBlueprint.Lib.N1_2.continuousOn_run B).comp (continuousOn_const.mul continuousOn_id)
      fun s hs => ⟨mul_nonneg htI.1 hs.1, mul_le_one₀ htI.2 hs.1 hs.2⟩
  have hAo : A = Curve.ofFun fun s => B.run (t*s) := by
    rw [← ht]
    simp only [Curve.part, zero_add, sub_zero]
  have ht0 : 0 < t := by
    refine lt_of_le_of_ne htI.1 fun h => ?_
    obtain ⟨u, -, hne⟩ := prefix_nc hg 0 ⟨le_rfl, zero_le_one⟩ 1 ⟨zero_le_one, le_rfl⟩ zero_lt_one
    have hc : A = Curve.ofFun fun _ => B.run 0 := by
      rw [hAo, ← h]
      simp only [zero_mul]
    have h1 : ∀ y, A.run y = B.run 0 := fun y => by
      have := IGBlueprint.Lib.N10_9Fin.run_mem (Curve.const (B.run 0)) y
      rw [IGBlueprint.Lib.DefectA06.trace_const, mem_singleton_iff] at this
      rw [show A = Curve.const (B.run 0) from hc]
      exact this
    have hconst : ∀ x, A.run x = A.run 0 := fun x => (h1 x).trans (h1 0).symm
    exact hne (hconst u)
  have hGn : NC fun s => B.run (t*s) := by
    intro a ha b hb hab
    have hm : ∀ x ∈ unitInterval, t*x ∈ unitInterval := fun x hx =>
      ⟨mul_nonneg htI.1 hx.1, mul_le_one₀ htI.2 hx.1 hx.2⟩
    obtain ⟨u, hu, hne⟩ := hB _ (hm a ha) _ (hm b hb) (mul_lt_mul_of_pos_left hab ht0)
    refine ⟨u/t, ⟨(le_div_iff₀ ht0).2 (by rw [mul_comm]; exact hu.1),
      (div_le_iff₀ ht0).2 (by rw [mul_comm b]; exact hu.2)⟩, ?_⟩
    simpa only [mul_div_cancel₀ _ ht0.ne'] using hne
  obtain ⟨d, hd⟩ := run_iso hGc hGn
  rw [← hAo] at hd
  have hAB : ∀ s ∈ unitInterval, A.run (ext d s) = B.run (t*s) := fun s hs => by
    have h1 := ext_coe d ⟨s, hs⟩
    simp only at h1
    rw [h1]
    exact hd ⟨s, hs⟩
  have hB0 : B.run 0 = pt 0 := by
    have := hAB 0 ⟨le_rfl, zero_le_one⟩
    rwa [ext_zero, mul_zero, hA0, eq_comm] at this
  constructor
  · intro h
    refine germ_transport p (h := fun s => ext d (s/t)) (a := t) ht0 htI.2
      ((ext_cont d).comp (continuous_id.div_const t)).continuousOn ?_ ?_ ?_ ?_ hB0 h
    · intro x hx y hy hxy
      have hm : ∀ z ∈ Icc (0 : ℝ) t, z/t ∈ Icc (0 : ℝ) 1 := fun z hz =>
        ⟨div_nonneg hz.1 ht0.le, (div_le_one ht0).2 hz.2⟩
      exact ext_mono d (hm x hx) (hm y hy) (div_lt_div_of_pos_right hxy ht0)
    · simp only [zero_div, ext_zero]
    · simp only [div_self ht0.ne', ext_one, le_refl]
    · intro s hs
      have hm : s/t ∈ unitInterval := ⟨div_nonneg hs.1 ht0.le, (div_le_one ht0).2 hs.2⟩
      have := hAB _ hm
      rwa [mul_div_cancel₀ _ ht0.ne'] at this
  · intro h
    refine germ_transport p (h := fun s => t * ext d.symm s) (a := 1) zero_lt_one le_rfl
      (continuous_const.mul (ext_cont d.symm)).continuousOn ?_ ?_ ?_ ?_ hA0 h
    · intro x hx y hy hxy
      exact mul_lt_mul_of_pos_left (ext_mono d.symm hx hy hxy) ht0
    · simp only [ext_zero, mul_zero]
    · simp only [ext_one, mul_one]
      exact htI.2
    · intro s hs
      have := hAB _ (ext_mem d.symm s)
      rwa [ext_symm d hs, eq_comm] at this

/-- Two prefixes of one ray have the same first end. -/
theorem germ_ray (p : PairParameters) {e : PlaneRay} {S T : ℝ} (hST : S ≤ T) (hg : e.geometricTo T)
    (c : ℝ) : germEnd p (e.prefixTo S) c ↔ germEnd p (e.prefixTo T) c := by
  have hgS : e.geometricTo S := IGBlueprint.Lib.N30_1PastGeometry.geometricTo_mono hg hST
  obtain ⟨dS, hS⟩ := pre_run hgS
  obtain ⟨dT, hT⟩ := pre_run hg
  set k := Real.exp (S - T) with hk
  have hk0 : 0 < k := Real.exp_pos _
  have hk1 : k ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  have hkI : ∀ x ∈ unitInterval, k*x ∈ unitInterval := fun x hx =>
    ⟨mul_nonneg hk0.le hx.1, mul_le_one₀ hk1 hx.1 hx.2⟩
  have hF : ∀ x ∈ unitInterval, pre e S x = pre e T (k*x) := by
    intro x hx
    rcases eq_or_lt_of_le hx.1 with h | h
    · rw [← h, mul_zero, pre, pre, if_pos le_rfl, if_pos le_rfl]
    rw [pre, pre, if_neg (not_le.2 h), if_neg (not_le.2 (mul_pos hk0 h)), Real.log_mul hk0.ne' h.ne', hk,
      Real.log_exp, show T + (S - T + Real.log x) = S + Real.log x by ring]
  have hdk : ext dT k ≤ 1 := (ext_mem dT k).2
  have hdk0 : 0 < ext dT k := by
    have := ext_mono dT ⟨le_rfl, zero_le_one⟩ ⟨hk0.le, hk1⟩ hk0
    rwa [ext_zero] at this
  constructor
  · intro h
    -- the longer prefix, up to the time of `S`
    have hb : ∀ s ∈ Icc 0 (ext dT k), ext dT.symm s ∈ Icc 0 k := fun s hs => by
      have hsI : s ∈ unitInterval := ⟨hs.1, hs.2.trans hdk⟩
      refine ⟨(ext_mem _ _).1, ?_⟩
      by_contra hn
      push Not at hn
      have := ext_mono dT ⟨hk0.le, hk1⟩ (ext_mem dT.symm s) hn
      rw [ext_symm dT hsI] at this
      exact (not_lt.2 hs.2) this
    have hdiv : ∀ s ∈ Icc 0 (ext dT k), ext dT.symm s / k ∈ unitInterval := fun s hs =>
      ⟨div_nonneg (hb s hs).1 hk0.le, (div_le_one hk0).2 (hb s hs).2⟩
    refine germ_transport p (h := fun s => ext dS (ext dT.symm s / k)) (a := ext dT k) hdk0 hdk
      ((ext_cont dS).comp ((ext_cont dT.symm).div_const k)).continuousOn ?_ ?_ ?_ ?_ (pre_start hg) h
    · intro x hx y hy hxy
      have hxI : x ∈ unitInterval := ⟨hx.1, hx.2.trans hdk⟩
      have hyI : y ∈ unitInterval := ⟨hy.1, hy.2.trans hdk⟩
      exact ext_mono dS (hdiv x hx) (hdiv y hy)
        (div_lt_div_of_pos_right (ext_mono dT.symm hxI hyI hxy) hk0)
    · simp only [ext_zero, zero_div]
    · exact (ext_mem _ _).2
    · intro s hs
      have hsI : s ∈ unitInterval := ⟨hs.1, hs.2.trans hdk⟩
      rw [hS _ (hdiv s hs), hF _ (hdiv s hs), mul_div_cancel₀ _ hk0.ne', ← hT _ (ext_mem _ _),
        ext_symm dT hsI]
  · intro h
    refine germ_transport p (h := fun s => ext dT (k * ext dS.symm s)) (a := 1) zero_lt_one le_rfl
      ((ext_cont dT).comp (continuous_const.mul (ext_cont dS.symm))).continuousOn ?_ ?_ ?_ ?_
      (pre_start hgS) h
    · intro x hx y hy hxy
      exact ext_mono dT (hkI _ (ext_mem _ _)) (hkI _ (ext_mem _ _))
        (mul_lt_mul_of_pos_left (ext_mono dS.symm hx hy hxy) hk0)
    · simp only [ext_zero, mul_zero]
    · exact (ext_mem _ _).2
    · intro s hs
      rw [hT _ (hkI _ (ext_mem _ _)), ← hF _ (ext_mem _ _), ← hS _ (ext_mem _ _), ext_symm dS hs]

theorem first_hit {A : Curve} {a r : ℝ} (ha : 0 < a) (ha1 : a ≤ 1) (hA0 : A.run 0 = pt 0)
    (hA : ∀ s ∈ Icc 0 a, A.run s ≠ pole) (hr : 0 < r) (hra : r < ‖value (A.run a)‖) :
    A.firstRadius r ∈ Ioc 0 a := by
  set f := fun s => ‖value (A.run s)‖ with hf
  have h01 : Icc 0 a ⊆ unitInterval := Icc_subset_Icc_right ha1
  have hfc : ContinuousOn f (Icc 0 a) := fun s hs =>
    ((contAt_value (hA s hs)).comp_continuousWithinAt
      (((IGBlueprint.Lib.N1_2.continuousOn_run A) s (h01 hs)).mono h01)).norm
  have hf0 : f 0 = 0 := by simp only [hf, hA0, value_pt, norm_zero]
  set K := Icc 0 a ∩ f ⁻¹' {r} with hK
  have hKc : IsCompact K :=
    isCompact_Icc.of_isClosed_subset (hfc.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton)
      inter_subset_left
  have hKne : K.Nonempty := by
    obtain ⟨s, hs, he⟩ := intermediate_value_Icc ha.le hfc (show r ∈ Icc (f 0) (f a) from
      ⟨by rw [hf0]; exact hr.le, hra.le⟩)
    exact ⟨s, hs, he⟩
  obtain ⟨T, hTK, hTmin⟩ := hKc.exists_isLeast hKne
  have hT0 : 0 < T := by
    refine lt_of_le_of_ne hTK.1.1 fun h' => ?_
    have : f T = r := hTK.2
    rw [← h', hf0] at this
    exact hr.ne this
  have hTmem : A.run T ∈ radiusSet r := (mem_radiusSet hr).2 ⟨hA T hTK.1, hTK.2⟩
  have h1 : A.firstRadius r = T := by
    refine IsLeast.csInf_eq ⟨Or.inr ⟨h01 hTK.1, hTmem⟩, fun t ht => ?_⟩
    rcases ht with rfl | ⟨htI, ht⟩
    · exact hTK.1.2.trans ha1
    rcases le_or_gt t a with h' | h'
    · exact hTmin ⟨⟨htI.1, h'⟩, ((mem_radiusSet hr).1 ht).2⟩
    · exact hTK.1.2.trans h'.le
  rw [h1]
  exact ⟨hT0, hTK.1.2⟩

/-- A germ extends to a lift of the whole curve when the curve does not come back. -/
theorem argLift_of_germ (p : PairParameters) {A : Curve} {c : ℝ} (h : germEnd p A c) (hA0 : A.run 0 = pt 0)
    (hA : ∀ t ∈ Ioo (0 : ℝ) 1, A.run t ≠ pole ∧ A.run t ≠ pt 0) :
    ∃ θ : ℝ → ℝ, A.argLift θ ∧
      Tendsto (fun r => -(AnnularCut.γ p)*θ (A.firstRadius r)/Real.log r) (𝓝[>] 0) (𝓝 c) := by
  obtain ⟨-, δ, hδ, hδ1, θ, ⟨hθc, hθ⟩, hlim⟩ := h
  set J := Ioo (0 : ℝ) 1 with hJ
  have hsc : ContractibleSpace J := (convex_Ioo (0 : ℝ) 1).contractibleSpace ⟨1/2, by norm_num [hJ]⟩
  have hlp : LocallyPathConnectedSpace J := isOpen_Ioo.locallyPathConnectedSpace
  have hv : ∀ t : J, value (A.run t) ≠ 0 := fun t h0 => by
    have h2 := hA t t.2
    refine h2.2 ?_
    induction hq : A.run t using OnePoint.rec with
    | infty => exact absurd hq h2.1
    | coe z =>
      rw [hq] at h0
      exact congrArg pt h0
  have hvc : Continuous fun t : J => value (A.run t) := by
    refine continuous_iff_continuousAt.2 fun t => ?_
    have h1 : ContinuousAt A.run (t : ℝ) :=
      (IGBlueprint.Lib.N1_2.continuousOn_run A).continuousAt (Icc_mem_nhds t.2.1 t.2.2)
    exact ContinuousAt.comp (g := value) (f := fun t : J => A.run t) (contAt_value (hA t t.2).1)
      (ContinuousAt.comp (g := A.run) (f := Subtype.val) h1 continuousAt_subtype_val)
  have hmem : ∀ t : J, value (A.run t) / (‖value (A.run t)‖ : ℂ) ∈ Metric.sphere (0 : ℂ) 1 := fun t => by
    rw [mem_sphere_zero_iff_norm, norm_div, Complex.norm_real, norm_norm,
      div_self (norm_ne_zero_iff.2 (hv t))]
  let f : C(J, Circle) := ⟨fun t => ⟨_, hmem t⟩,
    (hvc.div (Complex.continuous_ofReal.comp hvc.norm) fun t =>
      Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 (hv t))).subtype_mk hmem⟩
  have hexp : ∀ (u : ℝ) (t : J), cis u = value (A.run t) / (‖value (A.run t)‖ : ℂ) → Circle.exp u = f t :=
    fun u t h => Subtype.ext h
  have h2 : δ/2 ∈ Ioo (0 : ℝ) δ := ⟨by linarith, by linarith⟩
  have h2J : δ/2 ∈ J := ⟨h2.1, lt_of_lt_of_le h2.2 hδ1⟩
  obtain ⟨F, ⟨hF0, hF⟩, -⟩ := Circle.isCoveringMap_exp.existsUnique_continuousMap_lifts f ⟨δ/2, h2J⟩
    (θ (δ/2)) (hexp _ ⟨δ/2, h2J⟩ (hθ _ h2).2.2)
  set θ' : ℝ → ℝ := fun x => if hx : x ∈ J then F ⟨x, hx⟩ else 0 with hθ'
  have hθF : ∀ t : J, θ' t = F t := fun t => by simp only [hθ', dif_pos t.2]
  have hlift : ∀ t : J, cis (θ' t) = value (A.run t) / (‖value (A.run t)‖ : ℂ) := fun t => by
    rw [hθF]
    exact congrArg (fun z : Circle => (z : ℂ)) (congrFun hF t)
  have hθ'c : ContinuousOn θ' J := by
    rw [continuousOn_iff_continuous_restrict]
    exact F.continuous.congr fun t => (hθF t).symm
  have hsub : Ioo (0 : ℝ) δ ⊆ J := Ioo_subset_Ioo_right hδ1
  have hagree : EqOn θ' θ (Ioo 0 δ) := by
    have : PreconnectedSpace (Ioo (0 : ℝ) δ) := Subtype.preconnectedSpace isPreconnected_Ioo
    have he := Circle.isCoveringMap_exp.eq_of_comp_eq
      (g₁ := fun t : Ioo (0 : ℝ) δ => θ' t) (g₂ := fun t : Ioo (0 : ℝ) δ => θ t)
      (continuousOn_iff_continuous_restrict.1 (hθ'c.mono hsub))
      (continuousOn_iff_continuous_restrict.1 hθc)
      (funext fun t => (hexp _ ⟨t, hsub t.2⟩ (hlift ⟨t, hsub t.2⟩)).trans
        (hexp _ ⟨t, hsub t.2⟩ (hθ t t.2).2.2).symm)
      ⟨δ/2, h2⟩ (by
        show θ' (δ/2) = θ (δ/2)
        rw [show θ' (δ/2) = F ⟨δ/2, h2J⟩ from hθF ⟨δ/2, h2J⟩]
        exact hF0)
    exact fun t ht => congrFun he ⟨t, ht⟩
  refine ⟨θ', ⟨hθ'c, fun t ht => ⟨(hA t ht).1, (hA t ht).2, hlift ⟨t, ht⟩⟩⟩, ?_⟩
  refine hlim.congr' ?_
  have hpos : 0 < ‖value (A.run (δ/2))‖ := norm_pos_iff.2 (hv ⟨δ/2, h2J⟩)
  have hsmall : ∀ᶠ r in 𝓝[>] (0 : ℝ), r < ‖value (A.run (δ/2))‖ :=
    mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hpos)
  filter_upwards [hsmall, self_mem_nhdsWithin] with r hr (hr0 : 0 < r)
  have h3 := first_hit (A := A) h2.1 h2J.2.le hA0 (fun s hs => by
    rcases eq_or_lt_of_le hs.1 with h' | h'
    · rw [← h', hA0]
      exact OnePoint.coe_ne_infty 0
    · exact (hθ s ⟨h', lt_of_le_of_lt hs.2 h2.2⟩).1) hr0 hr
  rw [hagree (show A.firstRadius r ∈ Ioo 0 δ from ⟨h3.1, lt_of_le_of_lt h3.2 h2.2⟩)]

/-! ## An earlier prefix is read from a later one by its capacity -/

section Read
open TopologicalSpace (NonemptyCompacts)
attribute [local instance] IGBlueprint.Lib.N21_3.ncSigma IGBlueprint.Lib.N21_3.ncBorel

theorem stub_read (t : ℝ) : ∃ g : Curve → Curve, Measurable g ∧
    ∀ (e : PlaneRay) (T : ℝ), e.geometricTo T → t ≤ T → g (e.prefixTo T) = e.prefixTo t := by
  obtain ⟨gcap, hg, hge⟩ := IGBlueprint.Lib.N77_2Fin.exists_cap_read
  set G : ℝ → Curve → ℝ := fun x A => gcap (limUnder atTop fun n =>
    IGBlueprint.Lib.N21_3.gridNC (IGBlueprint.Lib.N77_2Fin.hl x A) 0 n) with hGdef
  have hGm (x : ℝ) : Measurable (G x) := by
    refine hg.comp (MeasureTheory.StronglyMeasurable.limUnder fun n =>
      ((IGBlueprint.Lib.N21_3.continuous_finNC _).measurable.comp
        (measurable_pi_iff.2 fun i => IGBlueprint.Lib.N1_1.measurable_value.comp
          (IGBlueprint.Lib.N1_1.measurable_run _))).stronglyMeasurable).measurable
  let Q := {q : ℚ // (q : ℝ) ∈ Ioo (0 : ℝ) 1}
  have : Nonempty Q := ⟨⟨1/2, by constructor <;> norm_num⟩⟩
  set Y : Curve → ℝ := fun A => ⨆ q : Q, if G (q : ℚ) A < t then ((q : ℚ) : ℝ) else 0 with hYdef
  have hYm : Measurable Y :=
    Measurable.iSup fun q => Measurable.ite (measurableSet_lt (hGm _) measurable_const)
      measurable_const measurable_const
  refine ⟨fun A => A.part 0 (Y A), ?_, fun e T hgT ht => ?_⟩
  · exact IGBlueprint.Lib.CurveMeas.measurable_part.comp
      (measurable_id.prodMk (measurable_const.prodMk hYm))
  obtain ⟨d, hd⟩ := pre_run hgT
  set A := e.prefixTo T with hA
  set φ : ℝ → ℝ := ext d.symm with hφ
  have hdφ {x : ℝ} (hx : x ∈ unitInterval) : ext d (φ x) = x := ext_symm d hx
  have hφd {x : ℝ} (hx : x ∈ unitInterval) : φ (ext d x) = x := by
    have := ext_symm d.symm hx
    rwa [d.symm_symm] at this
  have hrun (u : ℝ) (hu : u ∈ unitInterval) : A.run u = pre e T (φ u) := by
    have := hd (φ u) (ext_mem _ _)
    rwa [hdφ hu] at this
  have h0I : (0 : ℝ) ∈ unitInterval := ⟨le_rfl, zero_le_one⟩
  have h1I : (1 : ℝ) ∈ unitInterval := ⟨zero_le_one, le_rfl⟩
  have hφ0 : φ 0 = 0 := ext_zero _
  have hφpos {u : ℝ} (hu : u ∈ Ioc (0 : ℝ) 1) : 0 < φ u := by
    have := ext_mono d.symm h0I (⟨hu.1.le, hu.2⟩ : u ∈ unitInterval) hu.1
    rwa [← hφ, hφ0] at this
  have hφle (u : ℝ) : φ u ≤ 1 := (ext_mem _ _).2
  have key (x : ℝ) (hx : x ∈ Ioo (0 : ℝ) 1) : G x A = T + Real.log (φ x) := by
    have hxI : x ∈ unitInterval := ⟨hx.1.le, hx.2.le⟩
    have hmem (r : ℝ) : x * Real.exp (min r 0) ∈ Ioc (0 : ℝ) 1 := by
      have h1 : Real.exp (min r 0) ≤ 1 := Real.exp_le_one_iff.2 (min_le_right _ _)
      exact ⟨mul_pos hx.1 (Real.exp_pos _), (mul_le_of_le_one_right hx.1.le h1).trans hx.2.le⟩
    have hmemI (r : ℝ) : x * Real.exp (min r 0) ∈ unitInterval := ⟨(hmem r).1.le, (hmem r).2⟩
    set ρ : ℝ → ℝ := fun r => T + Real.log (φ (x * Real.exp (min r 0))) with hρ
    have hρT (r : ℝ) : ρ r ≤ T := by
      have := Real.log_nonpos (hφpos (hmem r)).le (hφle (x * Real.exp (min r 0)))
      simp only [hρ]; linarith
    have hη : (IGBlueprint.Lib.N77_2Fin.hl x A).η = fun r => e.η (ρ r) := by
      funext r
      change value (A.run (x * Real.exp (min r 0))) = _
      rw [hrun _ (hmemI r), pre, if_neg (not_le.2 (hφpos (hmem r)))]
      rfl
    have hray : IGBlueprint.Lib.N21_3.GoodRay (IGBlueprint.Lib.N77_2Fin.hl x A) := by
      have hin : Continuous fun r : ℝ => x * Real.exp (min r 0) := by fun_prop
      constructor
      · rw [hη]
        refine hgT.2.2.1.comp_continuous ?_ hρT
        exact continuous_const.add (((ext_cont d.symm).comp hin).log fun r => (hφpos (hmem r)).ne')
      · rw [hη]
        refine hgT.1.comp (tendsto_atBot_add_const_left _ T (Real.tendsto_log_nhdsGT_zero.comp ?_))
        refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun r => hφpos (hmem r)⟩
        have h1 : Tendsto (fun r : ℝ => x * Real.exp (min r 0)) atBot (𝓝 0) := by
          have h2 : Tendsto (fun r : ℝ => x * Real.exp r) atBot (𝓝 (x * 0)) :=
            Real.tendsto_exp_atBot.const_mul x
          rw [mul_zero] at h2
          exact h2.congr' (by filter_upwards [eventually_le_atBot 0] with r hr; rw [min_eq_left hr])
        have h3 := ((ext_cont d.symm).tendsto 0).comp h1
        rwa [← hφ, hφ0] at h3
    set S := T + Real.log (φ x) with hS
    have hxoc : x ∈ Ioc (0 : ℝ) 1 := ⟨hx.1, hx.2.le⟩
    have hST : S ≤ T := by
      have := Real.log_nonpos (hφpos hxoc).le (hφle x)
      linarith
    have himg : (fun r => e.η (ρ r)) '' Iic 0 = e.η '' Iic S := by
      ext w
      constructor
      · rintro ⟨r, -, rfl⟩
        refine ⟨ρ r, ?_, rfl⟩
        have h1 : x * Real.exp (min r 0) ≤ x :=
          mul_le_of_le_one_right hx.1.le (Real.exp_le_one_iff.2 (min_le_right _ _))
        have h2 : φ (x * Real.exp (min r 0)) ≤ φ x :=
          (ext_mono d.symm).monotoneOn (hmemI r) hxI h1
        have h3 := Real.log_le_log (hφpos (hmem r)) h2
        simp only [mem_Iic, hρ, hS]; linarith
      · rintro ⟨q, hq, rfl⟩
        set s := Real.exp (q - T) with hs
        have hs0 : 0 < s := Real.exp_pos _
        have hsx : s ≤ φ x := by
          rw [← Real.exp_log (hφpos hxoc)]
          refine Real.exp_le_exp.2 ?_
          have : q ≤ S := hq
          rw [hS] at this; linarith
        have hsI : s ∈ unitInterval := ⟨hs0.le, hsx.trans (hφle x)⟩
        set u := ext d s with hu
        have hux : u ≤ x := by
          have h1 := (ext_mono d).monotoneOn hsI (ext_mem d.symm x) hsx
          rwa [← hφ, hdφ hxI] at h1
        have hu0 : 0 < u := by
          have := ext_mono d h0I hsI hs0
          rwa [ext_zero] at this
        have h1 : u / x ≤ 1 := (div_le_one hx.1).2 hux
        have h2 : 0 < u / x := div_pos hu0 hx.1
        have hr : Real.log (u / x) ≤ 0 := Real.log_nonpos h2.le h1
        refine ⟨Real.log (u / x), hr, ?_⟩
        have hxu : x * Real.exp (min (Real.log (u / x)) 0) = u := by
          rw [min_eq_left hr, Real.exp_log h2, mul_div_cancel₀ _ hx.1.ne']
        have : ρ (Real.log (u / x)) = q := by
          simp only [hρ]
          rw [hxu, hu, hφd hsI, hs, Real.log_exp]; ring
        simp only [this]
    have htr : (IGBlueprint.Lib.N77_2Fin.hl x A).trace 0 = e.trace S := by
      unfold PlaneRay.trace
      rw [hη, himg]
    have hH := IGBlueprint.Lib.N24_3Fin.hull_trace hgT hST
    have hK : ((IGBlueprint.Lib.N21_3.hullNC (IGBlueprint.Lib.N77_2Fin.hl x A) 0 : NonemptyCompacts ℂ) :
        Set ℂ) = e.trace S := by
      rw [IGBlueprint.Lib.N21_3.coe_hullNC hray, htr, hH.comp.isClosed.closure_eq]
    simp only [hGdef]
    rw [(IGBlueprint.Lib.N21_3.tendsto_gridNC hray 0).limUnder_eq, hge _ (by rw [hK]; exact hH), hK,
      IGBlueprint.Lib.N24_3Fin.capOf_trace hgT hST]
  set c := Real.exp (t - T) with hc
  have hc0 : 0 < c := Real.exp_pos _
  have hc1 : c ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  have hcI : c ∈ unitInterval := ⟨hc0.le, hc1⟩
  set y := ext d c with hy
  have hyI : y ∈ unitInterval := ext_mem _ _
  have hy0 : 0 < y := by
    have := ext_mono d h0I hcI hc0
    rwa [ext_zero] at this
  have hφy : φ y = c := hφd hcI
  have hiff (x : ℝ) (hx : x ∈ Ioo (0 : ℝ) 1) : G x A < t ↔ x < y := by
    have hxI : x ∈ unitInterval := ⟨hx.1.le, hx.2.le⟩
    have hp := hφpos (u := x) ⟨hx.1, hx.2.le⟩
    rw [key x hx]
    have h1 : T + Real.log (φ x) < t ↔ φ x < c := by
      rw [hc, ← Real.log_lt_iff_lt_exp hp]
      constructor <;> intro h <;> linarith
    rw [h1, ← hφy]
    exact (ext_mono d.symm).lt_iff_lt hxI hyI
  have hY : Y A = y := by
    refine ciSup_eq_of_forall_le_of_forall_lt_exists_gt (fun q => ?_) (fun w hw => ?_)
    · split_ifs with h
      · exact ((hiff _ q.2).1 h).le
      · exact hy0.le
    · obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (max_lt hw hy0)
      have hq : (q : ℝ) ∈ Ioo (0 : ℝ) 1 :=
        ⟨(le_max_right _ _).trans_lt hq1, hq2.trans_le hyI.2⟩
      refine ⟨⟨q, hq⟩, ?_⟩
      rw [if_pos ((hiff _ hq).2 hq2)]
      exact (le_max_left _ _).trans_lt hq1
  change A.part 0 (Y A) = e.prefixTo t
  rw [hY, prefix_eq e t]
  have hgt := IGBlueprint.Lib.N30_1PastGeometry.geometricTo_mono hgT ht
  set ψ : ℝ → ℝ := fun s => φ (y * s) / c with hψ
  have hys (s : ℝ) (hs : s ∈ unitInterval) : y * s ∈ unitInterval :=
    ⟨mul_nonneg hy0.le hs.1, mul_le_one₀ hyI.2 hs.1 hs.2⟩
  have h1 : A.part 0 y = Curve.ofFun (pre e t ∘ ψ) := by
    have hcong : ∀ u : unitInterval, A.run (0 + (y - 0) * u) = (pre e t ∘ ψ) u := by
      intro u
      rw [zero_add, sub_zero, hrun _ (hys u u.2), Function.comp_apply]
      have hw : 0 ≤ φ (y * u) := (ext_mem _ _).1
      rcases hw.eq_or_lt with h0 | h0
      · have : ψ u = 0 := by simp only [hψ, ← h0, zero_div]
        rw [this, ← h0, pre, pre, if_pos le_rfl, if_pos le_rfl]
      · have h2 : 0 < ψ u := div_pos h0 hc0
        rw [pre, pre, if_neg (not_le.2 h0), if_neg (not_le.2 h2)]
        congr 2
        simp only [hψ]
        rw [Real.log_div h0.ne' hc0.ne', hc, Real.log_exp]; ring
    have e1 : (fun p : RawCurve => ∀ u : unitInterval, p u = A.run (0 + (y - 0) * u)) =
        (fun p => ∀ u : unitInterval, p u = (pre e t ∘ ψ) u) :=
      funext fun p => propext ⟨fun hp u => (hp u).trans (hcong u),
        fun hp u => (hp u).trans (hcong u).symm⟩
    unfold Curve.part Curve.ofFun
    rw [e1]
  rw [h1]
  refine IGBlueprint.Lib.StrongMarkov.ofFun_comp' (pre_cont hgt) (fun u hu => ?_) ?_ ?_ ?_ ?_
  · refine ⟨div_nonneg (ext_mem _ _).1 hc0.le, (div_le_one hc0).2 ?_⟩
    rw [← hφy]
    exact (ext_mono d.symm).monotoneOn (hys u hu) hyI (mul_le_of_le_one_right hy0.le hu.2)
  · exact (((ext_cont d.symm).comp (continuous_const.mul continuous_id)).div_const _).continuousOn
  · intro a ha b hb hab
    refine div_le_div_of_nonneg_right ?_ hc0.le
    exact (ext_mono d.symm).monotoneOn (hys a ha) (hys b hb) (mul_le_mul_of_nonneg_left hab hy0.le)
  · simp only [hψ, mul_zero, hφ0, zero_div]
  · simp only [hψ, mul_one, hφy, div_self hc0.ne']

end Read

/-! ## The germ set is Borel -/

/-- The winding of a curve about zero from the time `δ/2`. -/
def wnd (δ : ℝ) (A : Curve) (t : ℝ) : ℝ :=
  limUnder atTop fun m : ℕ => ∑ k ∈ Finset.range m,
    Complex.arg (value (A.run (δ/2 + (t - δ/2) * ((k+1 : ℕ) : ℝ) / m)) /
      value (A.run (δ/2 + (t - δ/2) * (k : ℝ) / m)))

theorem meas_wnd {Z : Type} [MeasurableSpace Z] (δ : ℝ) {A : Z → Curve} {t : Z → ℝ}
    (hA : Measurable A) (ht : Measurable t) : Measurable fun z => wnd δ (A z) (t z) := by
  refine (MeasureTheory.StronglyMeasurable.limUnder fun m => Measurable.stronglyMeasurable ?_).measurable
  refine Finset.measurable_sum _ fun k _ => Complex.measurable_arg.comp ?_
  have h (j : ℕ) : Measurable fun z => value ((A z).run (δ/2 + (t z - δ/2) * (j : ℝ) / m)) := by
    refine IGBlueprint.Lib.N1_1.measurable_value.comp (IGBlueprint.Lib.N77_2Fin.meas_runs.comp
      (hA.prodMk ?_))
    exact measurable_const.add (((ht.sub measurable_const).mul measurable_const).div_const _)
  exact (h (k+1)).div (h k)

theorem wnd_eq {δ : ℝ} (hδ : 0 < δ) {A : Curve} {θ : ℝ → ℝ} (h : germLift A δ θ) {t : ℝ}
    (ht : t ∈ Ioo 0 δ) : wnd δ A t = θ t - θ (δ/2) := by
  set t0 := δ/2 with ht0
  have h0 : t0 ∈ Ioo 0 δ := ⟨by rw [ht0]; linarith, by rw [ht0]; linarith⟩
  set K := uIcc t0 t with hK
  have hKs : K ⊆ Ioo 0 δ := Set.OrdConnected.uIcc_subset ordConnected_Ioo h0 ht
  have hu : UniformContinuousOn θ K :=
    isCompact_uIcc.uniformContinuousOn_of_continuous (h.1.mono hKs)
  obtain ⟨η, hη, hu⟩ := Metric.uniformContinuousOn_iff.1 hu Real.pi Real.pi_pos
  refine Tendsto.limUnder_eq (tendsto_const_nhds.congr' ?_)
  have hsm : ∀ᶠ m : ℕ in atTop, |t - t0| / m < η :=
    (tendsto_const_div_atTop_nhds_zero_nat (|t - t0|)).eventually (Iio_mem_nhds hη)
  filter_upwards [hsm, eventually_gt_atTop 0] with m hm hm0
  have hmr : (0 : ℝ) < m := Nat.cast_pos.2 hm0
  set u : ℕ → ℝ := fun j => t0 + (t - t0) * (j : ℝ) / m with huu
  have hmem (j : ℕ) (hj : j ≤ m) : u j ∈ K := by
    have h1 : (j : ℝ) / m ∈ Icc (0 : ℝ) 1 :=
      ⟨div_nonneg (Nat.cast_nonneg _) hmr.le, (div_le_one hmr).2 (Nat.cast_le.2 hj)⟩
    have h2 : u j = t0 + (j : ℝ) / m * (t - t0) := by simp only [huu]; ring
    rw [hK, ← segment_eq_uIcc, segment_eq_image']
    exact ⟨_, h1, by rw [h2]; rfl⟩
  have hstep : ∀ k ∈ Finset.range m, Complex.arg (value (A.run (u (k+1))) / value (A.run (u k))) =
      θ (u (k+1)) - θ (u k) := by
    intro k hk
    have hk' := Finset.mem_range.1 hk
    have m1 := hmem k hk'.le
    have m2 := hmem (k+1) hk'
    have hd : |θ (u (k+1)) - θ (u k)| < Real.pi := by
      refine hu _ m2 _ m1 ?_
      have : u (k+1) - u k = (t - t0) / m := by simp only [huu]; push_cast; ring
      rwa [Real.dist_eq, this, abs_div, Nat.abs_cast]
    have hw (j : ℝ) (hj : j ∈ Ioo 0 δ) : value (A.run j) ≠ 0 ∧
        value (A.run j) = (‖value (A.run j)‖ : ℂ) * Complex.exp ((θ j : ℂ) * Complex.I) := by
      obtain ⟨hp, hz, hc⟩ := h.2 j hj
      have hne : value (A.run j) ≠ 0 := fun h0 => by
        revert hp hz h0
        induction A.run j using OnePoint.rec with
        | infty => exact fun hp _ _ => hp rfl
        | coe z => exact fun _ hz h0 => hz (congrArg pt h0)
      refine ⟨hne, ?_⟩
      rw [show Complex.exp ((θ j : ℂ) * Complex.I) = cis (θ j) from rfl, hc,
        mul_div_cancel₀ _ (Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 hne))]
    obtain ⟨n1, e1⟩ := hw _ (hKs m1)
    obtain ⟨n2, e2⟩ := hw _ (hKs m2)
    set r1 := ‖value (A.run (u k))‖ with hr1
    set r2 := ‖value (A.run (u (k+1)))‖ with hr2
    have p1 : 0 < r1 := norm_pos_iff.2 n1
    have p2 : 0 < r2 := norm_pos_iff.2 n2
    set D := θ (u (k+1)) - θ (u k) with hD
    have hq : value (A.run (u (k+1))) / value (A.run (u k)) =
        ((r2/r1 : ℝ) : ℂ) * (Complex.cos D + Complex.sin D * Complex.I) := by
      rw [e1, e2, ← Complex.exp_mul_I, hD]
      push_cast
      rw [sub_mul, Complex.exp_sub]
      ring
    rw [hq, Complex.arg_mul_cos_add_sin_mul_I (div_pos p2 p1)]
    exact ⟨(abs_lt.1 hd).1, (abs_lt.1 hd).2.le⟩
  have hsum : ∑ k ∈ Finset.range m, Complex.arg (value (A.run (u (k+1))) / value (A.run (u k))) =
      θ t - θ t0 := by
    rw [Finset.sum_congr rfl hstep, Finset.sum_range_sub (fun j => θ (u j))]
    have e1 : u m = t := by simp only [huu]; rw [mul_div_assoc, div_self hmr.ne']; ring
    have e0 : u 0 = t0 := by simp only [huu, Nat.cast_zero, mul_zero, zero_div, add_zero]
    simp only [e0, e1]
  exact hsum.symm

def Clear (δ : ℝ) (A : Curve) : Prop := ∀ t ∈ Ioo (0 : ℝ) δ, A.run t ≠ pole ∧ A.run t ≠ pt 0

theorem meas_clear {δ : ℝ} (hδ : δ ≤ 1) : MeasurableSet {A : Curve | Clear δ A} := by
  set U : Set Sph := {pole, pt 0}ᶜ with hU
  have hUo : IsOpen U := (Set.toFinite _).isClosed.isOpen_compl
  have hUm (q : Sph) : q ∈ U ↔ q ≠ pole ∧ q ≠ pt 0 := by
    simp only [hU, mem_compl_iff, mem_insert_iff, mem_singleton_iff, not_or]
  let K : ℚ → ℚ → Set unitInterval := fun a b => Subtype.val ⁻¹' Icc (a : ℝ) b
  have e : {A : Curve | Clear δ A} = ⋂ (a : ℚ) (b : ℚ) (_ : (0 : ℝ) < a) (_ : (b : ℝ) < δ),
      Curve.rep ⁻¹' {f : RawCurve | MapsTo f (K a b) U} := by
    ext A
    simp only [mem_setOf_eq, mem_iInter, mem_preimage]
    constructor
    · intro h a b ha hb s hs
      have h1 := h s ⟨lt_of_lt_of_le ha hs.1, lt_of_le_of_lt hs.2 hb⟩
      rw [IGBlueprint.Lib.N17_2Window.run_eq, projIcc_val] at h1
      exact (hUm _).2 h1
    · intro h t ht
      obtain ⟨a, a0, at'⟩ := exists_rat_btwn ht.1
      obtain ⟨b, tb, bd⟩ := exists_rat_btwn ht.2
      have htI : t ∈ unitInterval := ⟨ht.1.le, ht.2.le.trans hδ⟩
      have h1 := (hUm _).1 (h a b a0 bd (show (⟨t, htI⟩ : unitInterval) ∈ K a b from ⟨at'.le, tb.le⟩))
      rw [IGBlueprint.Lib.N17_2Window.run_eq, projIcc_of_mem _ htI]
      exact h1
  rw [e]
  refine .iInter fun a => .iInter fun b => .iInter fun _ => .iInter fun _ => ?_
  refine (IsOpen.measurableSet ?_).preimage IGBlueprint.Lib.CurveRepMeasurable.measurable_rep
  exact ContinuousMap.isOpen_setOf_mapsTo (isClosed_Icc.preimage continuous_subtype_val).isCompact hUo

theorem exists_germLift {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) {A : Curve} (hA : Clear δ A) :
    ∃ θ, germLift A δ θ := by
  set J := Ioo (0 : ℝ) δ with hJ
  have h2J : δ/2 ∈ J := ⟨by linarith, by linarith⟩
  have hsc : ContractibleSpace J := (convex_Ioo (0 : ℝ) δ).contractibleSpace ⟨δ/2, h2J⟩
  have hlp : LocallyPathConnectedSpace J := isOpen_Ioo.locallyPathConnectedSpace
  have hv : ∀ t : J, value (A.run t) ≠ 0 := fun t h0 => by
    have h2 := hA t t.2
    refine h2.2 ?_
    induction hq : A.run t using OnePoint.rec with
    | infty => exact absurd hq h2.1
    | coe z =>
      rw [hq] at h0
      exact congrArg pt h0
  have hsub : J ⊆ Ioo 0 1 := Ioo_subset_Ioo_right hδ1
  have hvc : Continuous fun t : J => value (A.run t) := by
    refine continuous_iff_continuousAt.2 fun t => ?_
    have h1 : ContinuousAt A.run (t : ℝ) :=
      (IGBlueprint.Lib.N1_2.continuousOn_run A).continuousAt (Icc_mem_nhds (hsub t.2).1 (hsub t.2).2)
    exact ContinuousAt.comp (g := value) (f := fun t : J => A.run t) (contAt_value (hA t t.2).1)
      (ContinuousAt.comp (g := A.run) (f := Subtype.val) h1 continuousAt_subtype_val)
  have hmem : ∀ t : J, value (A.run t) / (‖value (A.run t)‖ : ℂ) ∈ Metric.sphere (0 : ℂ) 1 := fun t => by
    rw [mem_sphere_zero_iff_norm, norm_div, Complex.norm_real, norm_norm,
      div_self (norm_ne_zero_iff.2 (hv t))]
  let f : C(J, Circle) := ⟨fun t => ⟨_, hmem t⟩,
    (hvc.div (Complex.continuous_ofReal.comp hvc.norm) fun t =>
      Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 (hv t))).subtype_mk hmem⟩
  obtain ⟨F, ⟨-, hF⟩, -⟩ := Circle.isCoveringMap_exp.existsUnique_continuousMap_lifts f ⟨δ/2, h2J⟩
    (Complex.arg (f ⟨δ/2, h2J⟩ : ℂ)) (Circle.exp_arg _)
  set θ : ℝ → ℝ := fun x => if hx : x ∈ J then F ⟨x, hx⟩ else 0 with hθ
  have hθF : ∀ t : J, θ t = F t := fun t => by simp only [hθ, dif_pos t.2]
  refine ⟨θ, ?_, fun t ht => ⟨(hA t ht).1, (hA t ht).2, ?_⟩⟩
  · rw [continuousOn_iff_continuous_restrict]
    exact F.continuous.congr fun t => (hθF t).symm
  · rw [show θ t = F ⟨t, ht⟩ from hθF ⟨t, ht⟩]
    exact congrArg (fun z : Circle => (z : ℂ)) (congrFun hF ⟨t, ht⟩)

theorem isClosed_radiusSet (r : ℝ) : IsClosed (radiusSet r) := by
  have e : {z : ℂ | ‖z‖ = r} = Metric.sphere (0 : ℂ) r := by
    ext z; rw [mem_setOf_eq, mem_sphere_zero_iff_norm]
  unfold radiusSet
  rw [e]
  exact ((isCompact_sphere (0 : ℂ) r).image OnePoint.continuous_coe).isClosed

/-- The first end read from the winding, along rational radii. -/
def Fq (p : PairParameters) (δ : ℝ) (q : ℚ) (A : Curve) : ℝ :=
  -(AnnularCut.γ p) * wnd δ A (A.firstRadius q) / Real.log q

def ratLim : Filter ℚ := comap (fun q : ℚ => (q : ℝ)) (𝓝[>] 0)

theorem germ_iff (p : PairParameters) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) {A : Curve} (hA0 : A.run 0 = pt 0)
    {θ : ℝ → ℝ} (hθ : germLift A δ θ) (c : ℝ) :
    Tendsto (fun r => -(AnnularCut.γ p)*θ (A.firstRadius r)/Real.log r) (𝓝[>] 0) (𝓝 c) ↔
      Tendsto (fun q => Fq p δ q A) ratLim (𝓝 c) := by
  set γ := AnnularCut.γ p with hγ
  set f : ℝ → ℝ := fun r => -γ*θ (A.firstRadius r)/Real.log r with hf
  have h2 : δ/2 ∈ Ioo (0 : ℝ) δ := ⟨by linarith, by linarith⟩
  set ρ := ‖value (A.run (δ/2))‖ with hρ
  have hρ0 : 0 < ρ := by
    obtain ⟨hp, hz, -⟩ := hθ.2 _ h2
    refine norm_pos_iff.2 fun h0 => ?_
    revert hp hz h0
    induction A.run (δ/2) using OnePoint.rec with
    | infty => exact fun hp _ _ => hp rfl
    | coe z => exact fun _ hz h0 => hz (congrArg pt h0)
  have h01 : Icc 0 (δ/2) ⊆ unitInterval := Icc_subset_Icc_right (by linarith)
  have hfin : ∀ s ∈ Icc 0 (δ/2), A.run s ≠ pole := fun s hs => by
    rcases eq_or_lt_of_le hs.1 with h | h
    · rw [← h, hA0]; exact OnePoint.coe_ne_infty _
    · exact (hθ.2 s ⟨h, lt_of_le_of_lt hs.2 h2.2⟩).1
  set w : ℝ → ℝ := fun s => ‖value (A.run s)‖ with hw
  have hwc : ContinuousOn w (Icc 0 (δ/2)) := fun s hs =>
    ((contAt_value (hfin s hs)).comp_continuousWithinAt
      (((IGBlueprint.Lib.N1_2.continuousOn_run A) s (h01 hs)).mono h01)).norm
  have hw0 : w 0 = 0 := by simp only [hw, hA0, value_pt, norm_zero]
  have hfr : ∀ r ∈ Ioo 0 ρ, A.firstRadius r ∈ Ioc 0 (δ/2) := fun r hr =>
    first_hit h2.1 (by linarith) hA0 hfin hr.1 hr.2
  -- the first time of radius `r`
  have hval : ∀ r ∈ Ioo 0 ρ, w (A.firstRadius r) = r ∧ ∀ s ∈ Ico 0 (A.firstRadius r), w s < r := by
    intro r hr
    have hT := hfr r hr
    set S := {t ∈ unitInterval | A.run t ∈ radiusSet r} with hS
    have hSc : IsClosed S := by
      have : S = unitInterval ∩ A.run ⁻¹' radiusSet r := rfl
      rw [this]
      exact (IGBlueprint.Lib.N1_2.continuousOn_run A).preimage_isClosed_of_isClosed isClosed_Icc
        (isClosed_radiusSet r)
    have hmem : A.firstRadius r ∈ insert 1 S :=
      (show IsClosed (insert (1 : ℝ) S) by
        rw [insert_eq]; exact isClosed_singleton.union hSc).csInf_mem (insert_nonempty _ _)
        ((bddBelow_Icc.mono fun t ht => ht.1 : BddBelow S).insert 1)
    have hne1 : A.firstRadius r ≠ 1 := fun h => by
      have := hT.2; rw [h] at this; linarith
    have hmem' : A.firstRadius r ∈ S := hmem.resolve_left hne1
    refine ⟨((mem_radiusSet hr.1).1 hmem'.2).2, fun s hs => ?_⟩
    by_contra hn
    push Not at hn
    have hsI : Icc 0 s ⊆ Icc 0 (δ/2) := Icc_subset_Icc_right (hs.2.le.trans hT.2)
    obtain ⟨u, hu, he⟩ := intermediate_value_Icc hs.1 (hwc.mono hsI)
      (show r ∈ Icc (w 0) (w s) from ⟨by rw [hw0]; exact hr.1.le, hn⟩)
    have huS : u ∈ S := ⟨h01 (hsI hu), (mem_radiusSet hr.1).2 ⟨hfin u (hsI hu), he⟩⟩
    have : A.firstRadius r ≤ u :=
      csInf_le ((bddBelow_Icc.mono fun t ht => ht.1 : BddBelow S).insert 1) (Or.inr huS)
    linarith [hu.2, hs.2]
  -- left continuity
  have hleft : ∀ r ∈ Ioo 0 ρ, Tendsto A.firstRadius (𝓝[<] r) (𝓝 (A.firstRadius r)) := by
    intro r hr
    have hT := hfr r hr
    have hle : ∀ s ∈ Ioo 0 r, A.firstRadius s ≤ A.firstRadius r := by
      intro s hs
      have hs' : s ∈ Ioo 0 ρ := ⟨hs.1, hs.2.trans hr.2⟩
      by_contra hn
      push Not at hn
      have h1 := (hval s hs').2 _ ⟨hT.1.le, hn⟩
      rw [(hval r hr).1] at h1
      linarith [hs.2]
    refine tendsto_order.2 ⟨fun a ha => ?_, fun a ha => ?_⟩
    · rcases lt_or_ge a 0 with h0 | h0
      · filter_upwards [Ioo_mem_nhdsLT hr.1] with s hs
        exact h0.trans (hfr s ⟨hs.1, hs.2.trans hr.2⟩).1
      have haI : Icc 0 a ⊆ Icc 0 (δ/2) := Icc_subset_Icc_right (ha.le.trans hT.2)
      obtain ⟨m, hm, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.2 h0) (hwc.mono haI)
      have hMr : w m < r := (hval r hr).2 m ⟨hm.1, lt_of_le_of_lt hm.2 ha⟩
      filter_upwards [Ioo_mem_nhdsLT (max_lt hMr hr.1)] with s hs
      have hs' : s ∈ Ioo 0 ρ := ⟨(le_max_right _ _).trans_lt hs.1, hs.2.trans hr.2⟩
      by_contra hn
      push Not at hn
      have h1 : w (A.firstRadius s) ≤ w m := hmax ⟨(hfr s hs').1.le, hn⟩
      rw [(hval s hs').1] at h1
      linarith [le_max_left (w m) 0, hs.1]
    · filter_upwards [Ioo_mem_nhdsLT hr.1] with s hs
      exact (hle s hs).trans_lt ha
  have hfleft : ∀ r ∈ Ioo 0 (min ρ 1), Tendsto f (𝓝[<] r) (𝓝 (f r)) := by
    intro r hr
    have hr' : r ∈ Ioo 0 ρ := ⟨hr.1, lt_of_lt_of_le hr.2 (min_le_left _ _)⟩
    have hT := hfr r hr'
    have hTδ : A.firstRadius r ∈ Ioo 0 δ := ⟨hT.1, lt_of_le_of_lt hT.2 h2.2⟩
    have h1 : Tendsto (fun s => θ (A.firstRadius s)) (𝓝[<] r) (𝓝 (θ (A.firstRadius r))) :=
      (hθ.1.continuousAt (isOpen_Ioo.mem_nhds hTδ)).tendsto.comp (hleft r hr')
    have h3 : Tendsto Real.log (𝓝[<] r) (𝓝 (Real.log r)) :=
      (Real.continuousAt_log hr.1.ne').tendsto.mono_left nhdsWithin_le_nhds
    have hlog : Real.log r ≠ 0 := (Real.log_neg hr.1 (lt_of_lt_of_le hr.2 (min_le_right _ _))).ne
    exact (tendsto_const_nhds.mul h1).div h3 hlog
  -- the difference with `Fq`
  have hlogt : Tendsto (fun r : ℝ => γ*θ (δ/2)/Real.log r) (𝓝[>] 0) (𝓝 0) :=
    Real.tendsto_log_nhdsGT_zero.const_div_atBot _
  have hdiff : ∀ᶠ q : ℚ in ratLim, Fq p δ q A = f q + γ*θ (δ/2)/Real.log q := by
    refine (show ∀ᶠ r : ℝ in 𝓝[>] 0, r ∈ Ioo 0 ρ from Ioo_mem_nhdsGT hρ0).comap _ |>.mono
      fun q hq => ?_
    have hT := hfr _ hq
    rw [Fq, wnd_eq hδ hθ ⟨hT.1, lt_of_le_of_lt hT.2 h2.2⟩]
    simp only [hf, ← hγ]
    ring
  have hQ : Tendsto (fun q : ℚ => γ*θ (δ/2)/Real.log q) ratLim (𝓝 0) := hlogt.comp tendsto_comap
  have hrat : Tendsto (fun q => Fq p δ q A) ratLim (𝓝 c) ↔ Tendsto (fun q : ℚ => f q) ratLim (𝓝 c) := by
    constructor
    · intro h
      have := h.sub hQ
      rw [sub_zero] at this
      refine this.congr' (hdiff.mono fun q hq => ?_)
      simp only [hq]; ring
    · intro h
      have := h.add hQ
      rw [add_zero] at this
      exact this.congr' (hdiff.mono fun q hq => hq.symm)
  rw [hrat]
  refine ⟨fun h => h.comp tendsto_comap, fun h => ?_⟩
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  have h1 := Metric.tendsto_nhds.1 h (ε/2) (half_pos hε)
  obtain ⟨S, hS, hSf⟩ := mem_comap.1 h1
  obtain ⟨η, hη, hηS⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 hS
  filter_upwards [Ioo_mem_nhdsGT (lt_min hη (lt_min hρ0 zero_lt_one))] with r hr
  have hrm : r ∈ Ioo 0 (min ρ 1) := ⟨hr.1, lt_of_lt_of_le hr.2 (min_le_right _ _)⟩
  have hrη : r < η := lt_of_lt_of_le hr.2 (min_le_left _ _)
  have hq (n : ℕ) : ∃ q : ℚ, r - r/(n+2) < (q : ℝ) ∧ (q : ℝ) < r :=
    exists_rat_btwn (by have : 0 < r/((n : ℝ)+2) := div_pos hr.1 (by positivity); linarith)
  choose q hq1 hq2 using hq
  have hq0 (n : ℕ) : 0 < (q n : ℝ) := by
    have h2 : r/((n : ℝ)+2) ≤ r := div_le_self hr.1.le (by linarith [Nat.cast_nonneg (α := ℝ) n])
    linarith [hq1 n]
  have hqt : Tendsto (fun n => (q n : ℝ)) atTop (𝓝[<] r) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall hq2⟩
    have h3 : Tendsto (fun n : ℕ => r - r/((n : ℝ)+2)) atTop (𝓝 (r - 0)) :=
      tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop
        (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop))
    rw [sub_zero] at h3
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le h3 tendsto_const_nhds (fun n => (hq1 n).le)
      fun n => (hq2 n).le
  have hlim := ((hfleft r hrm).comp hqt).dist (tendsto_const_nhds (x := c))
  have h4 : dist (f r) c ≤ ε/2 := by
    refine le_of_tendsto' hlim fun n => ?_
    exact (hSf (show q n ∈ (fun q : ℚ => (q : ℝ)) ⁻¹' S from
      hηS ⟨hq0 n, (hq2 n).trans hrη⟩)).le
  linarith

theorem meas_germ (p : PairParameters) : MeasurableSet {A : Curve | ∃ c, germEnd p A c} := by
  have hδ (n : ℕ) : (0 : ℝ) < 1/((n : ℝ)+1) := by positivity
  have hδ1 (n : ℕ) : 1/((n : ℝ)+1) ≤ (1 : ℝ) := by
    rw [div_le_one (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) n]
  have : ratLim.IsCountablyGenerated := by unfold ratLim; infer_instance
  have e : {A : Curve | ∃ c, germEnd p A c} = {A : Curve | A.run 0 = pt 0} ∩
      ⋃ n : ℕ, ({A : Curve | Clear (1/((n : ℝ)+1)) A} ∩
        {A : Curve | ∃ c, Tendsto (fun q => Fq p (1/((n : ℝ)+1)) q A) ratLim (𝓝 c)}) := by
    ext A
    simp only [mem_setOf_eq, mem_inter_iff, mem_iUnion]
    constructor
    · rintro ⟨c, hA0, δ, hd, hd1, θ, hθ, hlim⟩
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt hd
      have hθn : germLift A (1/((n : ℝ)+1)) θ :=
        ⟨hθ.1.mono (Ioo_subset_Ioo_right hn.le), fun t ht => hθ.2 t ⟨ht.1, ht.2.trans hn⟩⟩
      exact ⟨hA0, n, fun t ht => ⟨(hθn.2 t ht).1, (hθn.2 t ht).2.1⟩, c,
        (germ_iff p (hδ n) (hδ1 n) hA0 hθn c).1 hlim⟩
    · rintro ⟨hA0, n, hC, c, hlim⟩
      obtain ⟨θ, hθ⟩ := exists_germLift (hδ n) (hδ1 n) hC
      exact ⟨c, hA0, _, hδ n, hδ1 n, θ, hθ, (germ_iff p (hδ n) (hδ1 n) hA0 hθ c).2 hlim⟩
  rw [e]
  refine MeasurableSet.inter ?_ (.iUnion fun n => (meas_clear (hδ1 n)).inter ?_)
  · exact (measurableSet_singleton (pt 0)).preimage
      (IGBlueprint.Lib.N77_2Fin.meas_runs.comp (measurable_id.prodMk measurable_const))
  refine MeasureTheory.measurableSet_exists_tendsto fun q => ?_
  have hfr : Measurable fun A : Curve => A.firstRadius q :=
    IGBlueprint.Lib.N2_9.measurable_firstTime (isClosed_radiusSet q)
  exact (measurable_const.mul (meas_wnd _ measurable_id hfr)).div_const _

end IGBlueprint.Root811.Germ



end
end GermFile

/-! # FirstEndExists of node 81.1 (igx-w2)

From one pair of levels `(s,t)` at which the two paths have single tips almost surely, with the trials of 78.1
at these levels (`T781H`: 78.1 under the hypothesis `H(u)` at one generic `u`), and nodes 79.1, 80.1, 80.4, 80.5. -/

namespace IGBlueprint.Root811

open IGBlueprint.SelSupplier3
open IGBlueprint.Root812I (GrowthAlong)
open IGBlueprint.Root811.Germ

attribute [-instance] curveTopology

/-- `FirstEndExists`, word for word as in the node file. -/
def FirstEndExists : Prop := ∀ (p : PairParameters), p.good → ∀ (P : Measure DirectedPair),
  OrderedResampling p P → ∀ᵐ x ∂P, ∃ c : ℝ, firstEnd p x.1 c

/-! ## Hypotheses: node statements -/

/-- 78.1 at one pair of levels with almost surely single tips. -/
def T781H : Prop := ∀ (p : PairParameters) (P : Measure DirectedPair), p.good → OrderedResampling p P →
  ∃ s t : ℝ, (∀ᵐ x ∂P, singleEnds x.1 s t) ∧
    AEMeasurable (fun x : DirectedPair => retainedPair x.1 s t) P ∧
    ∃ (R : ℕ → Measure OuterTrial) (L : ℕ → (Curve × Curve × ℤ) → Measure OuterTrial),
      (∀ n, (R n).map OuterTrial.full = P ∧ OuterTrial.observationKernel p (R n) ∧
        Given (R n) (fun x => retainedPair x.full.1 s t) id (L n) ∧
        ∀ D : ℝ, ∃ R', OuterTrial.deeper p (R n) R' D) ∧
      ∀ᵐ z ∂P.map (fun x => retainedPair x.1 s t), ∃ n, 0 < L n z {x | x.test = true}

/-- The words of node 80.4. -/
def T804 : Prop := ∀ (p : PairParameters) (M : OuterObservation), p.good → M.good → M.matched p →
    ∃ s₀ : ℝ, ∀ (s : ℕ → ℝ) (μ : ℕ → Measure AnnularCut), s₀ ≤ s 0 →
      selectedTransitions p M s μ →
      ∃ R : Measure (markedHistory M), unselectedEntrance p M s μ R ∧
        ∃! ζ : Measure ℝ, (∀ c : ℝ, ζ (Icc (-c) c) < ⊤) ∧
          gaussianSteps p s ζ (R.map Prod.fst)

/-- The words of node 80.5, with the measurability of the kernel added (the frozen text lacks it). -/
def T805 : Prop := ∀ (p : PairParameters) (M : OuterObservation), p.good → M.good → M.matched p →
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

/-- The first clause of 77.2 which is used: the first path is a Loewner curve. -/
def StubGeom : Prop := ∀ (p : PairParameters) (P : Measure DirectedPair), p.good → OrderedResampling p P →
  ∀ᵐ x ∂P, stubGeometry x.1

/-! ## Open pieces (curves and rays) -/

/-- The whole-plane rays of the canonical law are generated and have the first end. -/
def WpFirst : Prop := ∀ (p : PairParameters), p.good → ∀ c : ℝ,
  ∀ᵐ e ∂wpLaw p.q p.ρ (-c/Real.sqrt p.q), e.generated ∧ germEnd p (e.prefixTo 0) c

def EndMeas : Prop := ∀ (p : PairParameters), p.good → MeasurableSet {A : Curve | ∃ c, germEnd p A c}

theorem endMeas : EndMeas := fun p _ => Germ.meas_germ p

/-- The first path goes from zero to infinity and does not come back to either. -/
def ProperPair : Prop := ∀ (p : PairParameters) (P : Measure DirectedPair), p.good → OrderedResampling p P →
  ∀ᵐ x ∂P, x.1.run 0 = pt 0 ∧ x.1.start ≠ x.1.finish ∧
    ∀ t ∈ Ioo (0 : ℝ) 1, x.1.run t ≠ pole ∧ x.1.run t ≠ pt 0

theorem properPair : ProperPair := by
  intro p P _ hP
  filter_upwards [hP.2.1] with x hx
  obtain ⟨h0, h1, h2⟩ := hx.1
  refine ⟨h0, ?_, fun t ht => ?_⟩
  · rw [h0, h1]
    exact OnePoint.coe_ne_infty _
  · have hm : x.1.run t ∈ x.1.openTrace := mem_image_of_mem _ ht
    exact ⟨fun h => disjoint_left.1 h2 hm (Or.inr h), fun h => disjoint_left.1 h2 hm (Or.inl h)⟩

/-- What is used of one path. -/
def Geo (A : Curve) : Prop := stubGeometry A ∧ A.start ≠ A.finish

/-- The prefixes of the coordinate ray are prefixes of the curve. -/
theorem prefix_of_geom {A : Curve} (h : stubGeometry A) (s : ℝ) :
    Curve.Prefix ((coordinateRay A).prefixTo s) A := by
  have hm := h.2.2.2.1
  have h0 : ∀ u, 0 ≤ (coordinateRay A).capTime A u := fun u => Real.sInf_nonneg fun t ht => ht.1.1
  have hne : {t ∈ unitInterval | A.part 0 t = (coordinateRay A).prefixTo s}.Nonempty := by
    by_contra hn
    have he : (coordinateRay A).capTime A s = 0 := by
      rw [PlaneRay.capTime, Set.not_nonempty_iff_eq_empty.1 hn, Real.sInf_empty]
    have := hm (show s - 1 < s by linarith)
    rw [he] at this
    exact (not_lt.2 (h0 (s-1))) this
  obtain ⟨t, ht⟩ := hne
  exact ⟨t, ht.1, ht.2⟩

theorem germ_full (p : PairParameters) {A : Curve} (h : Geo A) (s c : ℝ) :
    germEnd p ((coordinateRay A).prefixTo s) c ↔ germEnd p A c :=
  germ_of_prefix p (h.1.2.1 s) (IGBlueprint.Lib.N81_1Fin.rep_nc h.2) (prefix_of_geom h.1 s) c

/-- An earlier prefix is a Borel function of a later one. -/
def StubRead : Prop := ∀ t : ℝ, ∃ g : Curve → Curve, Measurable g ∧
  ∀ (e : PlaneRay) (T : ℝ), e.geometricTo T → t ≤ T → g (e.prefixTo T) = e.prefixTo t

theorem stubRead : StubRead := Germ.stub_read

/-! ## Adapter to the words of 78.1(u) (w1, `frontier-audit/tasks/78.1/PiecesE3.lean`) -/

def SingleTips (P : Measure DirectedPair) (u : ℝ) : Prop :=
  ∀ᵐ x ∂P, ∀ r : ℚ, singleTip x.1 (u + r) ∧ singleTip (invertedReverse x.1) (u + r)

/-- A part of `ExperimentsEndWell`. -/
def T781u : Prop := ∀ (p : PairParameters) (P : Measure DirectedPair),
    p.good → OrderedResampling p P → ∀ u : ℝ, SingleTips P u →
    ∃ N : ℕ, ∀ s t : ℚ, s ≤ -(N : ℚ) → t ≤ -(N : ℚ) →
      let F := fun x : DirectedPair => retainedPair x.1 (u + s) (u + t)
      let J := P.restrict {x | singleEnds x.1 (u + s) (u + t)}
      ∃ (R : ℕ → Measure OuterTrial) (L : ℕ → (Curve × Curve × ℤ) → Measure OuterTrial),
        (∀ n, (R n).map OuterTrial.full = J ∧ OuterTrial.observationKernel p (R n) ∧
          Given (R n) (fun x => F x.full) id (L n) ∧ (∀ D : ℝ, ∃ R', OuterTrial.deeper p (R n) R' D)) ∧
        ∀ᵐ z ∂J.map F, ∃ n, 0 < L n z {x | x.test = true}

/-- Single tips at some level (from `singleTips_of_xone`, which gives almost every level). -/
def HasSingleTips : Prop := ∀ (p : PairParameters) (P : Measure DirectedPair), p.good → OrderedResampling p P →
  ∃ u : ℝ, SingleTips P u

/-- The words of `ends_ae`. -/
def EndsAeW : Prop := ∀ (p : PairParameters) (P : Measure DirectedPair), p.good →
  OrderedResampling p P → ∀ u : ℝ, SingleTips P u → ∀ s t : ℚ, u + s ≤ -2 → u + t ≤ -2 →
    ∀ᵐ x ∂P, singleEnds x.1 (u + s) (u + t)

/-- The words of `retained_measurable`. -/
def RetainedMeasW : Prop := ∀ (p : PairParameters) (P : Measure DirectedPair), p.good →
  OrderedResampling p P → ∀ u : ℝ, SingleTips P u → ∀ s t : ℚ,
    NullMeasurableSet {x : DirectedPair | singleEnds x.1 (u + s) (u + t)} P ∧
      AEMeasurable (fun x : DirectedPair => retainedPair x.1 (u + s) (u + t))
        (P.restrict {x | singleEnds x.1 (u + s) (u + t)})

theorem t781h (h781 : T781u) (hST : HasSingleTips) (hEA : EndsAeW) (hRM : RetainedMeasW) : T781H := by
  intro p P hp hP
  obtain ⟨u, hu⟩ := hST p P hp hP
  obtain ⟨N, h⟩ := h781 p P hp hP u hu
  set M := max N ⌈u + 2⌉₊ with hM
  set q : ℚ := -(M : ℚ) with hq
  have hN : q ≤ -(N : ℚ) := neg_le_neg (by exact_mod_cast le_max_left N ⌈u + 2⌉₊)
  have h2 : u + (q : ℝ) ≤ -2 := by
    have h2 : u + 2 ≤ (M : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast le_max_right N ⌈u + 2⌉₊)
    have h1 : (q : ℝ) = -(M : ℝ) := by rw [hq]; push_cast; rfl
    linarith
  have hends := hEA p P hp hP u hu q q h2 h2
  have hJ : P.restrict {x | singleEnds x.1 (u + q) (u + q)} = P := Measure.restrict_eq_self_of_ae_mem hends
  have hFm := (hRM p P hp hP u hu q q).2
  rw [hJ] at hFm
  obtain ⟨R, L, hR, hae⟩ := h q q hN hN
  rw [hJ] at hae
  exact ⟨u + q, u + q, hends, hFm, R, L,
    fun n => ⟨(hR n).1.trans hJ, (hR n).2.1, (hR n).2.2.1, (hR n).2.2.2⟩, hae⟩

/-- The initial piece of the stationary ray is a random curve. -/
theorem aemeasurable_prefix_wp {p : PairParameters} (hp : p.good) (μ s : ℝ) :
    AEMeasurable (fun a : PlaneRay => a.prefixTo s) (wpLaw p.q p.ρ μ) := by
  obtain ⟨⟨hq, -⟩, h3, h4⟩ := hp
  have hρ : -2 < p.ρ := by
    have hl : 0 < lam p.q := by
      unfold lam
      exact div_pos Real.pi_pos (Real.sqrt_pos.2 hq)
    have : 0 < p.r / lam p.q := div_pos (h3.trans h4) hl
    have e : p.ρ = p.r / lam p.q - 2 := by
      unfold PairParameters.ρ PairParameters.left PairParameters.right
      ring
    rw [e]
    linarith
  refine ⟨Lib.N26_1Fin.prefCurve (fun _ => s), Lib.N26_1Fin.measurable_prefCurve measurable_const, ?_⟩
  have hP := Lib.N38_6Fin.wp_law' μ hq hρ
  filter_upwards [hP.2.1] with e he
  have hg : e.generated := he.1
  have hU : Continuous e.U := continuous_iff_continuousAt.2 fun u =>
    ((hg (u + 1)).2.1 u (by simp)).continuousAt (Iic_mem_nhds (by linarith))
  exact (Lib.N26_1Fin.prefCurve_eq (fun _ => s) (Lib.N22_1Fin.starts_of
    ⟨hU, Lib.N24_5.continuous_η_of_generated hg, he.2.1⟩ (hg 0).1)).symm

/-! ## The entrance: the longest marked stub has a first end -/

theorem stub_ae (p : PairParameters) (hp : p.good) (h801 : T801) (h804 : T804) (h805 : T805)
    (hGP : GaussianProb p) (hwp : WpFirst) (hem : EndMeas)
    (hsr : StubRead) (M : OuterObservation) (hM : M.good) (hm : M.matched p) :
    ∃ s₁ : ℝ, ∀ (s : ℕ → ℝ) (μ : ℕ → Measure AnnularCut), s₁ ≤ s 0 → selectedTransitions p M s μ →
      ∀ᵐ J ∂μ 0, J.stub ∈ {A : Curve | ∃ c, germEnd p A c} := by
  obtain ⟨s₀, h4⟩ := h804 p M hp hM hm
  obtain ⟨⟨c₁, s₂, hc₁, hb⟩, -⟩ := h801 p hp M hM hm
  refine ⟨max s₀ s₂, fun s μ hs0 hs => ?_⟩
  set Φ := {A : Curve | ∃ c, germEnd p A c} with hΦ
  obtain ⟨R, hR, ζ, ⟨-, hζ⟩, -⟩ := h4 s μ (le_trans (le_max_left _ _) hs0) hs
  obtain ⟨L, hLae, hbind, hL⟩ := h805 p M hp hM hm s μ hs R hR ζ hζ
  obtain ⟨h1, -, -, h4'⟩ := hR
  have hμ0 := hs.2.2.1 0
  have := hμ0.1
  have hx0 : Measurable (fun x : markedHistory M => x.1 0) := (measurable_pi_apply 0).comp measurable_fst
  have hstubm : Measurable (fun I : AnnularCut => I.stub) := cut_tuple.snd.fst
  have hS : MeasurableSet {J : AnnularCut | J.stub ∈ Φ} := hstubm (hem p hp)
  have hQ : ∀ᵐ x ∂ R, (x.1 0).marked ∧ (x.1 0).outer = M ∧ (x.1 0).modulus = s 0 := by
    have h : ∀ᵐ J ∂ R.map (fun x => x.1 0), J.marked ∧ J.outer = M ∧ J.modulus = s 0 := by
      have e : R.map (fun x => x.1 0) = removeSelection p (μ 0) := (h1 0).1
      rw [e]
      refine (withDensity_absolutelyContinuous _ _).ae_le ?_
      filter_upwards [hμ0.2] with J hJ using ⟨hJ.1, hJ.2.2.1, hJ.2.2.2.1⟩
    exact ae_of_ae_map hx0.aemeasurable h
  have hQL := Measure.ae_ae_of_ae_bind hLae (hbind ▸ hQ)
  have key : ∀ᵐ c ∂ζ, ∀ᵐ x ∂L c, (x.1 0).stub ∈ Φ := by
    filter_upwards [hL, hQL] with c hc hq
    obtain ⟨hprob, -, -, t₀, ht⟩ := hc
    set r : ℝ := ‖deriv (localCoord M.diskChart) 0‖ with hr
    set t : ℝ := min t₀ (min 0 (Real.log r - s 0 - c₁ - 1)) with htd
    have htime : ∀ᵐ x ∂L c, t ≤ (x.1 0).time := by
      filter_upwards [hq] with x hx
      obtain ⟨hmk, ho, hmod⟩ := hx
      have h := (hb (x.1 0) hmk ho (by rw [hmod]; exact le_trans (le_max_right _ _) hs0)).1
      have hrad : (x.1 0).radius = r :=
        congrArg (fun N : OuterObservation => ‖deriv (localCoord N.diskChart) 0‖) ho
      rw [hrad, hmod] at h
      by_contra hlt
      push Not at hlt
      have ht0 : t ≤ 0 := le_trans (min_le_right _ _) (min_le_left _ _)
      have ht1 : t ≤ Real.log r - s 0 - c₁ - 1 := le_trans (min_le_right _ _) (min_le_right _ _)
      have he : Real.exp (x.1 0).time ≤ 1 := Real.exp_le_one_iff.2 (le_of_lt (lt_of_lt_of_le hlt ht0))
      have h' := (abs_le.1 h).1
      have : c₁ * Real.exp (x.1 0).time ≤ c₁ := by
        simpa using mul_le_mul_of_nonneg_left he hc₁.le
      linarith
    have hray : ∀ᵐ x ∂L c, ((x.1 0).geometricRay).geometricTo (x.1 0).time ∧
        (x.1 0).stub = ((x.1 0).geometricRay).prefixTo (x.1 0).time := by
      filter_upwards [hq] with x hx
      obtain ⟨e, he, hst, -⟩ := hx.1.2.2.2.2.2.2.2.1
      exact Classical.epsilon_spec (p := fun e : PlaneRay =>
        e.geometricTo (x.1 0).time ∧ (x.1 0).stub = e.prefixTo (x.1 0).time) ⟨e, he _, hst⟩
    have hdur := (ht t (min_le_left _ _)).1
    obtain ⟨g, hg, hgr⟩ := hsr t
    set G := fun x : markedHistory M => ((x.1 0).geometricRay).prefixTo t with hGd
    have hG : AEMeasurable G (L c) := by
      refine (hg.comp (hstubm.comp hx0)).aemeasurable.congr ?_
      filter_upwards [htime, hray] with x a b
      change g (x.1 0).stub = G x
      rw [b.2]
      exact hgr _ _ b.1 a
    have hmap : (L c).map G ≪ (wpLaw p.q p.ρ (-c/Real.sqrt p.q)).map (fun e => e.prefixTo t) := hdur.2
    have hpre : AEMeasurable (fun e : PlaneRay => e.prefixTo t) (wpLaw p.q p.ρ (-c/Real.sqrt p.q)) :=
      aemeasurable_prefix_wp hp _ t
    have hwpΦ : ∀ᵐ A ∂(wpLaw p.q p.ρ (-c/Real.sqrt p.q)).map (fun e => e.prefixTo t), A ∈ Φ := by
      refine (ae_map_iff hpre (hem p hp)).2 ?_
      filter_upwards [hwp p hp c] with e he
      exact ⟨c, (germ_ray p (le_trans (min_le_right _ _) (min_le_left _ _)) (he.1 0) c).2 he.2⟩
    have hGΦ : ∀ᵐ x ∂L c, G x ∈ Φ := ae_of_ae_map hG (hmap.ae_le hwpΦ)
    filter_upwards [hGΦ, htime, hray] with x a b d
    obtain ⟨c', hc'⟩ := a
    refine ⟨c', ?_⟩
    rw [d.2]
    exact (germ_ray p b d.1 c').1 hc'
  have hRΦ : ∀ᵐ x ∂ R, (x.1 0).stub ∈ Φ := by
    have hbad : MeasurableSet {x : markedHistory M | ¬ (x.1 0).stub ∈ Φ} := (hx0 hS).compl
    rw [ae_iff, hbind, Measure.bind_apply hbad hLae]
    exact lintegral_eq_zero_of_ae_eq_zero (key.mono fun c hc => ae_iff.1 hc)
  have h : ∀ᵐ J ∂(R.withDensity (fun x => (x.1 0).successProbability p)).map (fun x => x.1 0),
      J.stub ∈ Φ :=
    (ae_map_iff hx0.aemeasurable hS).2 ((withDensity_absolutelyContinuous _ _).ae_le hRΦ)
  have e : (R.withDensity (fun x => (x.1 0).successProbability p)).map (fun x => x.1 0) = μ 0 := h4' 0
  rwa [e] at h

/-! ## From a grown cut back to the data cut -/

theorem grown_stub (p : PairParameters) (hp : p.good) (h791 : T791) (hGB : GoodBorelAE p)
    (hCB : CrossingBorel) (hGP : GaussianProb p) {I : AnnularCut} (hI : Good p I) {s : ℝ}
    (hs : s ∈ Ioo 0 I.modulus) (hsep : Sep p I s)
    (h : ∀ᵐ J ∂selectedGrowth p I s, J.stub ∈ {A : Curve | ∃ c, germEnd p A c}) :
    I.stub ∈ {A : Curve | ∃ c, germEnd p A c} := by
  have hgr := ((h791 p I hp hI.1 hI.2.1 hI.2.2).2.2.2.2.2.2.2 s hs).1
  have := hGP I hI.1
  have hf : AEMeasurable (fun J => J.successProbability p / I.successProbability p) (I.growthLaw p s) := by
    have h := (success_on hp h791 hGB hCB hGP hI hs hsep).1
    simp only [div_eq_mul_inv]
    exact h.mul_const _
  have hItop : I.successProbability p ≠ ⊤ := measure_ne_top _ _
  have hg : ∀ᵐ J ∂I.growthLaw p s, J.stub ∈ {A : Curve | ∃ c, germEnd p A c} := by
    filter_upwards [(ae_withDensity_iff' hf).1 h, grown_good hp h791 hGB hGP hI hs hsep] with J a b
    exact a (ENNReal.div_ne_zero.2 ⟨(sp_pos hp h791 b.1).ne', hItop⟩)
  have h2 : ∀ᵐ x ∂I.gaussian p, (I.unselectedGrowth p s x).stub ∈ {A : Curve | ∃ c, germEnd p A c} :=
    ae_of_ae_map hgr.1 hg
  have : (ae (I.gaussian p)).NeBot := ae_neBot.2 (IsProbabilityMeasure.ne_zero _)
  obtain ⟨x, ⟨c, hc⟩, A, -, hG⟩ := (h2.and hgr.2.1).exists
  have hmk : (I.unselectedGrowth p s x).marked := hG.2.1
  have hpref : I.stub.StrictPrefix (I.unselectedGrowth p s x).stub := hG.2.2.2.2.1
  obtain ⟨e, he, hst, -⟩ := hI.1.2.2.2.2.2.2.2.1
  obtain ⟨e', he', hst', -⟩ := hmk.2.2.2.2.2.2.2.1
  refine ⟨c, ?_⟩
  have hB : IGBlueprint.Lib.N81_1Fin.NC (I.unselectedGrowth p s x).stub.run := by
    rw [hst']
    exact prefix_nc (he' _)
  rw [hst]
  exact (germ_of_prefix p (he _) hB (hst ▸ hpref.1) c).2 hc

/-! ## Deep trials: the first path has a first end -/

theorem deep_first (p : PairParameters) (hp : p.good) (h791 : T791) (h801 : T801) (h804 : T804) (h805 : T805)
    (hGB : GoodBorelAE p) (hCB : CrossingBorel) (hGP : GaussianProb p) (hgb : GrowthAlong p)
    (hwp : WpFirst) (hem : EndMeas) (hsr : StubRead)
    (ν : Measure (OuterObservation × DirectedPair)) (hD : DeepTrials p ν)
    (hQ : ∀ᵐ z ∂ν, Geo z.2.1) (hQn : ∀ᵐ z ∂ν, IGBlueprint.Lib.N15_3R.NoReturn z.2.1) :
    ∀ᵐ z ∂ν, z.2.1 ∈ {A : Curve | ∃ c, germEnd p A c} := by
  set Φ := {A : Curve | ∃ c, germEnd p A c} with hΦ
  have hν : IsProbabilityMeasure ν := hD.1
  obtain ⟨κ, hκ⟩ := disint ν
  choose T hTf hTok hTmod hTlaw using fun n : ℕ => hD.2 (n : ℝ)
  have hofm : Measurable (fun x : OuterTrial => (x.observation, x.full)) :=
    trial_tuple.fst.prodMk trial_tuple.snd.snd.snd.snd.fst
  have htransfer : ∀ (Q : DirectedPair → Prop), (∀ᵐ z ∂ν, Q z.2) → ∀ n, ∀ᵐ x ∂T n, x.success → Q x.full := by
    intro Q h n
    have := hTf n
    have hlaw : (normalize ((T n).restrict {x | x.test = true})).map (fun x => (x.observation, x.full)) = ν :=
      hTlaw n
    rw [← hlaw] at h
    have h' : ∀ᵐ x ∂normalize ((T n).restrict {x | x.test = true}), Q x.full :=
      ae_of_ae_map hofm.aemeasurable h
    have hac : (T n).restrict {x | x.test = true} ≪ normalize ((T n).restrict {x | x.test = true}) := by
      unfold normalize
      exact Measure.absolutelyContinuous_smul (ENNReal.inv_ne_zero.2 (measure_ne_top _ _))
    filter_upwards [(ae_restrict_iff' test_set).1 (hac.ae_le h'), (hTok n).2.1] with x hx ht hs
    exact hx (ht.2 hs)
  obtain ⟨Ψ, cutAt, hΨ, hcut, halong⟩ := hgb T hTf hTok
    (htransfer (fun y => stubGeometry y.1) (hQ.mono fun z h => h.1))
    (htransfer (fun y => IGBlueprint.Lib.N15_3R.NoReturn y.1) hQn)
  have F : ∀ N : ℕ, Family p ν Ψ cutAt N := fun N =>
    (family p hp h791 ν hν Ψ cutAt (N : ℝ) (T N) (hTf N) (hTok N) (hTmod N) (hTlaw N)
      (fun s => (halong s N).mono fun x h a b => (h a b).1)
      (fun s => (halong s N).mono fun x h a b => (h a b).2.1)).some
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
  have htr : ∀ᵐ M ∂m, M.good ∧ M.matched p ∧
      ∀ Z, selectedTransitions p M (s Z) (fun n => cutKernel hκ hcut (s Z n) M) := by
    filter_upwards [hall] with M hx
    have hex : M.good ∧ M.matched p := by
      have := cutKernel_markov hκ hcut (s 0 0)
      have : (ae (cutKernel hκ hcut (s 0 0) M)).NeBot := ae_neBot.2 (IsProbabilityMeasure.ne_zero _)
      obtain ⟨J, hJ⟩ := (hx 0 0).1.exists
      exact ⟨hJ.2.1 ▸ hJ.1.1.1, hJ.2.1 ▸ hJ.1.2.2⟩
    refine ⟨hex.1, hex.2, fun Z => ⟨hmono Z, htop Z, fun n => ?_, fun i n hin => ((hx Z n).2 i hin).2⟩⟩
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
  have hstubm : Measurable (fun I : AnnularCut => I.stub) := cut_tuple.snd.fst
  have hS : MeasurableSet {J : AnnularCut | ¬ J.stub ∈ Φ} := (hstubm (hem p hp)).compl
  -- the outer data at which the cut of level `s Z 0` has a first end
  set GZ : ℕ → Set OuterObservation := fun Z =>
    {M | cutKernel hκ hcut (s Z 0) M {J | ¬ J.stub ∈ Φ} = 0} with hGZ
  have hGZm : ∀ Z, MeasurableSet (GZ Z) := fun Z =>
    ((cutKernel hκ hcut (s Z 0)).measurable_coe hS) (measurableSet_singleton 0)
  have hexZ : ∀ᵐ M ∂m, ∃ Z, M ∈ GZ Z := by
    filter_upwards [htr] with M hM
    obtain ⟨s₁, hs₁⟩ := stub_ae p hp h801 h804 h805 hGP hwp hem hsr M hM.1 hM.2.1
    obtain ⟨Z, hZ⟩ := exists_nat_ge s₁
    exact ⟨Z, ae_iff.1 (hs₁ (s Z) _ (le_trans hZ (hs0 Z)) (hM.2.2 Z))⟩
  have htrans : ∀ Z, ∀ᵐ z ∂ν, z.1 ∈ GZ Z → z.2.1 ∈ Φ := by
    intro Z
    set G := F (N Z 0) with hGd
    have := G.prob
    have hsepG := hsepN Z 0 0 le_rfl
    set f : OuterObservation × AnnularCut → ℝ≥0∞ :=
      (GZ Z ×ˢ {J | ¬ J.stub ∈ Φ}).indicator 1 with hfd
    have hf : Measurable f := measurable_one.indicator ((hGZm Z).prod hS)
    have h0 : ∫⁻ M, ∫⁻ J, f (M, J) ∂cutKernel hκ hcut (s Z 0) M ∂m = 0 := by
      refine lintegral_eq_zero_of_ae_eq_zero (Filter.Eventually.of_forall fun M => ?_)
      by_cases hM : M ∈ GZ Z
      · refine lintegral_eq_zero_of_ae_eq_zero ?_
        have : ∀ᵐ J ∂cutKernel hκ hcut (s Z 0) M, J.stub ∈ Φ := ae_iff.2 hM
        filter_upwards [this] with J hJ
        exact indicator_of_notMem (fun h => h.2 hJ) _
      · refine lintegral_eq_zero_of_ae_eq_zero (Filter.Eventually.of_forall fun J => ?_)
        exact indicator_of_notMem (fun h => hM h.1) _
    have h1 := cut_law hp h791 hGB hCB hGP hκ hΨ hcut G (hpos Z 0) (hNgt Z 0) hsepG hf
    rw [h0] at h1
    have hmsel : ∀ᵐ x ∂G.P, x.data.outer ∈ GZ Z → x.full.1 ∈ Φ ∨ ¬ Geo x.full.1 := by
      have hfin : ∀ᵐ x ∂G.P, ∫⁻ J, f (x.data.outer, J) ∂selectedGrowth p x.data (s Z 0) = 0 := by
        have hmeas : AEMeasurable
            (fun x : OuterTrial => ∫⁻ J, f (x.data.outer, J) ∂selectedGrowth p x.data (s Z 0)) G.P := by
          have hQm : Measurable fun w : AnnularCut × DirectedPair => f (w.1.outer, Ψ (s Z 0) w) :=
            hf.comp ((meas_outer.comp measurable_fst).prodMk (hΨ (s Z 0)))
          have hk : Measurable fun d : AnnularCut => ∫⁻ y, f (d.outer, Ψ (s Z 0) (d, y)) ∂G.κ d := by
            have := G.markov
            exact Measurable.lintegral_kernel_prod_right (κ := G.κ)
              (f := fun d y => f (d.outer, Ψ (s Z 0) (d, y))) hQm
          refine (hk.comp_aemeasurable G.data_aemeas).congr ?_
          filter_upwards [G.facts, G.sel, hsepG, G.psiae (s Z 0)] with x hx hk' hsx hpsi
          have hsm : s Z 0 ∈ Ioo 0 x.data.modulus := ⟨hpos Z 0, lt_of_le_of_lt (hNgt Z 0) hx.2.2.2.2⟩
          change ∫⁻ y, f (x.data.outer, Ψ (s Z 0) (x.data, y)) ∂G.κ x.data = _
          rw [hk', ← selected_map hp h791 hGB hCB hGP (hΨ (s Z 0)) hx.2.1 hsm hsx
            (hpsi hsm)]
          exact (lintegral_map (hf.comp (measurable_const.prodMk measurable_id))
            ((hΨ (s Z 0)).comp measurable_prodMk_left)).symm
        exact (lintegral_eq_zero_iff' hmeas).1 h1.symm
      filter_upwards [hfin, G.facts, hsepG] with x hx hfx hsx hmem
      by_cases hsg : Geo x.full.1
      swap
      · exact Or.inr hsg
      refine Or.inl ?_
      have hsm : s Z 0 ∈ Ioo 0 x.data.modulus := ⟨hpos Z 0, lt_of_le_of_lt (hNgt Z 0) hfx.2.2.2.2⟩
      have hae : ∀ᵐ J ∂selectedGrowth p x.data (s Z 0), J.stub ∈ Φ := by
        have hfm : Measurable fun J => f (x.data.outer, J) :=
          hf.comp (measurable_const.prodMk measurable_id)
        filter_upwards [(lintegral_eq_zero_iff hfm).1 hx] with J hJ
        by_contra hn
        have : f (x.data.outer, J) = 1 := indicator_of_mem (s := GZ Z ×ˢ {J : AnnularCut | ¬ J.stub ∈ Φ})
          (a := (x.data.outer, J)) ⟨hmem, hn⟩ 1
        rw [this] at hJ
        exact one_ne_zero hJ
      have hd := grown_stub p hp h791 hGB hCB hGP hfx.2.1 hsm hsx hae
      have hsu := hfx.1
      have hmp : markedPrefix x.data x.full.1 := hsu.2.2.2.2.1
      obtain ⟨c, hc⟩ := hd
      rw [hmp.1] at hc
      exact ⟨c, (germ_full p hsg x.data.time c).1 hc⟩
    have hmeas : Measurable (fun x : OuterTrial => (x.observation, x.full)) :=
      trial_tuple.fst.prodMk trial_tuple.snd.snd.snd.snd.fst
    have hsgG : ∀ᵐ x ∂G.P, Geo x.full.1 := by
      have h : ∀ᵐ z ∂G.P.map (fun x => (x.observation, x.full)), Geo z.2.1 := by
        rw [G.law]; exact hQ
      exact ae_of_ae_map hmeas.aemeasurable h
    have hfin : ∀ᵐ z ∂G.P.map (fun x => (x.observation, x.full)), z.1 ∈ GZ Z → z.2.1 ∈ Φ := by
      have hset : MeasurableSet {z : OuterObservation × DirectedPair | z.1 ∈ GZ Z → z.2.1 ∈ Φ} := by
        have h1 : MeasurableSet {z : OuterObservation × DirectedPair | z.1 ∈ GZ Z} :=
          measurable_fst (hGZm Z)
        have h2 : MeasurableSet {z : OuterObservation × DirectedPair | z.2.1 ∈ Φ} :=
          (measurable_fst.comp measurable_snd) (hem p hp)
        have e : {z : OuterObservation × DirectedPair | z.1 ∈ GZ Z → z.2.1 ∈ Φ} =
            {z | z.1 ∈ GZ Z}ᶜ ∪ {z | z.2.1 ∈ Φ} := by
          ext z; simp only [mem_setOf_eq, mem_union, mem_compl_iff]; tauto
        rw [e]; exact h1.compl.union h2
      refine (ae_map_iff hmeas.aemeasurable hset).2 ?_
      filter_upwards [hmsel, hsgG, G.facts] with x a b d hmem
      rw [← d.2.2.2.1] at hmem
      exact (a hmem).resolve_right (not_not_intro b)
    rw [G.law] at hfin
    exact hfin
  have hex' : ∀ᵐ z ∂ν, ∃ Z, z.1 ∈ GZ Z := ae_of_ae_map measurable_fst.aemeasurable hexZ
  filter_upwards [hex', ae_all_iff.2 htrans] with z ⟨Z, hz⟩ h
  exact h Z hz

/-! ## FirstEndExists -/

theorem firstEndExists (h781 : T781H) (h791 : T791) (h801 : T801) (h804 : T804) (h805 : T805)
    (hsg : StubGeom) (hGB : ∀ p : PairParameters, p.good → GoodBorelAE p) (hCB : CrossingBorel)
    (hGP : ∀ p : PairParameters, p.good → GaussianProb p)
    (hgb : ∀ p : PairParameters, p.good → GrowthAlong p)
    (hwp : WpFirst) :
    FirstEndExists := by
  intro p hp P hP
  set Φ := {A : Curve | ∃ c, germEnd p A c} with hΦ
  have hPp : IsProbabilityMeasure P := hP.1
  obtain ⟨s, t, hends, hFm, R, L, hR, hae⟩ := h781 p P hp hP
  have hpr := properPair p P hp hP
  have hsgP : ∀ᵐ x ∂P, Geo x.1 := by
    filter_upwards [hsg p P hp hP, hpr] with x a b using ⟨a, b.2.1⟩
  have hnrP : ∀ᵐ y ∂P, IGBlueprint.Lib.N15_3R.NoReturn y.1 := by
    refine hpr.mono fun y hy t ht ht0 hrun => ?_
    rcases ht.2.lt_or_eq with h1 | h1
    · exact (hy.2.2 t ⟨ht0, h1⟩).2 hrun
    · rw [h1] at hrun
      exact hy.2.1 (hy.1.trans hrun.symm)
  set F := fun x : DirectedPair => retainedPair x.1 s t with hFd
  have hfm : Measurable (fun x : OuterTrial => x.full) := trial_tuple.snd.snd.snd.snd.fst
  set T := {x : OuterTrial | x.test = true} with hT
  have hfull1 : Measurable (fun x : OuterTrial => x.full.1) := measurable_fst.comp hfm
  have hbad : MeasurableSet {x : OuterTrial | ¬ x.full.1 ∈ Φ} := (hfull1 (endMeas p hp)).compl
  have hbad1 : MeasurableSet {z : Curve × Curve × ℤ | ¬ z.1 ∈ Φ} := (measurable_fst (endMeas p hp)).compl
  -- successful trials
  have hsucc : ∀ n, ∀ᵐ x ∂(R n), x.test = true → x.full.1 ∈ Φ := by
    intro n
    obtain ⟨hfull, hok, -, hdeep⟩ := hR n
    have hfin : IsFiniteMeasure (R n) := by
      refine ⟨?_⟩
      have : (R n) univ = P univ := by
        rw [← hfull, Measure.map_apply hfm MeasurableSet.univ, preimage_univ]
      rw [this]
      exact measure_lt_top P univ
    by_cases h0 : R n T = 0
    · have : ∀ᵐ x ∂(R n), x ∉ T := measure_eq_zero_iff_ae_notMem.1 h0
      filter_upwards [this] with x hx hxt using absurd hxt hx
    set f := fun x : OuterTrial => (x.observation, x.full) with hf
    have hfmeas : Measurable f := trial_tuple.fst.prodMk hfm
    set S := (R n).restrict T with hS
    have hS0 : S univ ≠ 0 := by rwa [hS, Measure.restrict_apply_univ]
    have hStop : S univ ≠ ⊤ := measure_ne_top S univ
    have hprob : IsProbabilityMeasure (normalize S) := by
      refine ⟨?_⟩
      change (S univ)⁻¹ * S univ = 1
      exact ENNReal.inv_mul_cancel hS0 hStop
    have hD : DeepTrials p ((normalize S).map f) := by
      refine ⟨(Measure.isProbabilityMeasure_map_iff hfmeas.aemeasurable).2 hprob, fun D => ?_⟩
      obtain ⟨R', h1, h2, h3, h4⟩ := hdeep D
      refine ⟨R', h1, h2, h3, ?_⟩
      have hu : (R'.restrict T) univ = S univ := by
        have e : ∀ μ : Measure OuterTrial, μ univ = (μ.map f) univ := fun μ => by
          rw [Measure.map_apply hfmeas MeasurableSet.univ, preimage_univ]
        rw [e, e S]
        exact congrArg (fun m : Measure (OuterObservation × DirectedPair) => m univ) h4
      unfold normalize
      rw [hu, Measure.map_smul, Measure.map_smul]
      · exact congrArg _ h4
      all_goals exact hfmeas.aemeasurable
    have hac : normalize S ≪ R n := by
      unfold normalize
      exact Measure.smul_absolutelyContinuous.trans Measure.absolutelyContinuous_restrict
    have hQ : ∀ᵐ z ∂(normalize S).map f, Geo z.2.1 := by
      have h1 : ∀ᵐ y ∂(R n).map OuterTrial.full, Geo y.1 := by rw [hfull]; exact hsgP
      have h2 : ∀ᵐ x ∂(R n), Geo x.full.1 := ae_of_ae_map hfm.aemeasurable h1
      have h3 : ((normalize S).map f).map Prod.snd = (normalize S).map OuterTrial.full := by
        rw [Measure.map_map measurable_snd hfmeas]; rfl
      have h4 : ∀ᵐ y ∂((normalize S).map f).map Prod.snd, Geo y.1 := by
        rw [h3]
        refine (hac.map hfm).ae_le ?_
        rw [hfull]; exact hsgP
      exact ae_of_ae_map measurable_snd.aemeasurable h4
    have hQn : ∀ᵐ z ∂(normalize S).map f, IGBlueprint.Lib.N15_3R.NoReturn z.2.1 := by
      have h3 : ((normalize S).map f).map Prod.snd = (normalize S).map OuterTrial.full := by
        rw [Measure.map_map measurable_snd hfmeas]; rfl
      have h4 : ∀ᵐ y ∂((normalize S).map f).map Prod.snd, IGBlueprint.Lib.N15_3R.NoReturn y.1 := by
        rw [h3]
        refine (hac.map hfm).ae_le ?_
        rw [hfull]; exact hnrP
      exact ae_of_ae_map measurable_snd.aemeasurable h4
    have h := deep_first p hp h791 h801 h804 h805 (hGB p hp) hCB (hGP p hp) (hgb p hp) hwp endMeas
      stubRead _ hD hQ hQn
    have h' : ∀ᵐ x ∂normalize S, x.full.1 ∈ Φ := ae_of_ae_map hfmeas.aemeasurable h
    have hS' : ∀ᵐ x ∂S, x.full.1 ∈ Φ := by
      have e : normalize S = (S univ)⁻¹ • S := rfl
      rw [e] at h'
      exact (Measure.ae_ennreal_smul_measure_iff (ENNReal.inv_ne_zero.2 hStop)).1 h'
    exact (ae_restrict_iff' test_set).1 hS'
  -- through the retained data
  have hret : ∀ᵐ x ∂P, (F x).1 ∈ Φ ↔ x.1 ∈ Φ := by
    filter_upwards [hsgP] with x hx
    have e : (F x).1 = (coordinateRay x.1).prefixTo s := rfl
    rw [e]
    exact exists_congr fun c => germ_full p hx s c
  have hz : ∀ n, ∀ᵐ z ∂P.map F, 0 < L n z T → z.1 ∈ Φ := by
    intro n
    obtain ⟨hfull, -, ⟨hG, -, hK, -, hdis⟩, -⟩ := hR n
    have hFR : AEMeasurable F ((R n).map OuterTrial.full) := by rw [hfull]; exact hFm
    have e : (R n).map (fun x => F x.full) = P.map F := by
      rw [← hfull]
      exact (AEMeasurable.map_map_of_aemeasurable hFR hfm.aemeasurable).symm
    have h2 : ∀ᵐ x ∂(R n), x.test = true → (F x.full).1 ∈ Φ := by
      have h1 : ∀ᵐ y ∂(R n).map OuterTrial.full, (F y).1 ∈ Φ ↔ y.1 ∈ Φ := by rw [hfull]; exact hret
      filter_upwards [hsucc n, ae_of_ae_map hfm.aemeasurable h1] with x a b ht
      exact b.2 (a ht)
    set B := {z : Curve × Curve × ℤ | ¬ z.1 ∈ Φ} with hB
    have h3 := hdis B T hbad1 test_set
    have h4 : (R n) ((fun x => F x.full) ⁻¹' B ∩ id ⁻¹' T) = 0 := by
      refine measure_mono_null (fun x hx => ?_) (ae_iff.1 h2)
      exact fun h => hx.1 (h hx.2)
    replace h3 := h4.symm.trans (show (R n) ((fun x => F x.full) ⁻¹' B ∩ id ⁻¹' T) = _ from h3)
    have h5 : AEMeasurable (fun z => L n z T) ((R n).map (fun x => F x.full)) :=
      (Measure.measurable_coe test_set).comp_aemeasurable hK
    have hF' : AEMeasurable (fun x => F x.full) (R n) := hFR.comp_aemeasurable hfm.aemeasurable
    have h3' : ∫⁻ z in B, L n z T ∂(R n).map (fun x => F x.full) = 0 := by
      have h7 : AEMeasurable (fun z => L n z T) (Measure.map (fun x => F x.full)
          ((R n).restrict ((fun x => F x.full) ⁻¹' B))) := by
        rw [← Measure.restrict_map_of_aemeasurable hF' hbad1]; exact h5.restrict
      rw [Measure.restrict_map_of_aemeasurable hF' hbad1, lintegral_map' h7 hF'.restrict]
      exact h3.symm
    have h6 := (lintegral_eq_zero_iff' h5.restrict).1 h3'
    rw [e] at h6
    have h7 := (ae_restrict_iff' hbad1).1 h6
    filter_upwards [h7] with z hz hpos
    by_contra hn
    exact hpos.ne' (hz hn)
  have hF1 : ∀ᵐ x ∂P, (F x).1 ∈ Φ := by
    have h : ∀ᵐ z ∂P.map F, z.1 ∈ Φ := by
      filter_upwards [hae, ae_all_iff.2 hz] with z ⟨n, hn⟩ h using h n hn
    exact ae_of_ae_map hFm h
  filter_upwards [hF1, hret, hpr] with x a b d
  obtain ⟨c, hc⟩ := b.1 a
  exact ⟨c, argLift_of_germ p hc d.1 d.2.2⟩

/-- The same from the words of 78.1(u). -/
theorem firstEndExists_of_78u (h781 : T781u) (hST : HasSingleTips) (hEA : EndsAeW) (hRM : RetainedMeasW)
    (h791 : T791) (h801 : T801) (h804 : T804) (h805 : T805)
    (hsg : StubGeom) (hGB : ∀ p : PairParameters, p.good → GoodBorelAE p) (hCB : CrossingBorel)
    (hGP : ∀ p : PairParameters, p.good → GaussianProb p)
    (hgb : ∀ p : PairParameters, p.good → GrowthAlong p)
    (hwp : WpFirst) :
    FirstEndExists :=
  firstEndExists (t781h h781 hST hEA hRM) h791 h801 h804 h805 hsg hGB hCB hGP hgb hwp

end IGBlueprint.Root811

#print axioms IGBlueprint.Root811.firstEndExists
#print axioms IGBlueprint.Root811.firstEndExists_of_78u
