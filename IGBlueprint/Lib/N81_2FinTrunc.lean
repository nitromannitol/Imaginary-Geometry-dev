import IGBlueprint.Lib.CurveBorel
import IGBlueprint.Lib.N17_2
import IGBlueprint.Lib.N24_3CapacityRead
import IGBlueprint.Lib.N26_1GeometricRead
import IGBlueprint.Lib.N27_1HullRead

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
def Clocked (t : ℝ) : Set From0 :=
  {η | (∀ u : ℝ, η.1 u = η.1 (min u t)) ∧
    ∀ q : ℚ, (q : ℝ) < t → (∃ r : ℚ, (r : ℝ) ≤ q ∧ η.1 r ≠ 0) ∧ cap (piece q η) = q}

theorem measurableSet_clocked (t : ℝ) : MeasurableSet (Clocked t) := by
  have h : Clocked t = (⋂ u : ℝ, {η : From0 | η.1 u = η.1 (min u t)}) ∩ ⋂ q : ℚ, ⋂ _ : (q : ℝ) < t,
      (⋃ r : ℚ, ⋃ _ : (r : ℝ) ≤ q, {η : From0 | η.1 r ≠ 0}) ∩ {η : From0 | cap (piece q η) = q} := by
    ext η
    simp [Clocked]
  rw [h]
  refine MeasurableSet.inter (isClosed_iInter fun u => ?_).measurableSet
    (MeasurableSet.iInter fun q => MeasurableSet.iInter fun _ => MeasurableSet.inter ?_ ?_)
  · exact isClosed_eq ((continuous_eval_const _).comp continuous_subtype_val)
      ((continuous_eval_const _).comp continuous_subtype_val)
  · refine MeasurableSet.iUnion fun r => MeasurableSet.iUnion fun _ => ?_
    exact (isOpen_ne_fun ((continuous_eval_const _).comp continuous_subtype_val)
      continuous_const).measurableSet
  · exact measurableSet_eq_fun (measurable_cap.comp (measurable_piece q)) measurable_const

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
theorem eq_of_curve_eq {t : ℝ} {η ζ : From0} (hη : η ∈ Clocked t) (hζ : ζ ∈ Clocked t)
    (h : Curve.ofRaw (raw t η) = Curve.ofRaw (raw t ζ)) : η = ζ := by
  have hm : ∀ (ξ : From0), ξ ∈ Clocked t → ∀ q : ℚ, (q : ℝ) < t → piece q ξ ∈ N23_1.ExteriorHull ∧
      N23_1.hullCapacity (piece q ξ) = q := by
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
        exact absurd hr1 (not_lt.2 this)
      · by_contra hlt
        obtain ⟨r, hr1, hr2⟩ := exists_rat_btwn (not_le.1 hlt)
        obtain ⟨hmr, hcr⟩ := hm ζ hζ r (hr2.trans hq)
        have hsub : (piece q η : Set ℂ) ⊆ piece r ζ := by
          change initial η.1 q ⊆ initial ζ.1 r
          rw [hK]
          exact insert_subset_insert (image_mono (Iic_subset_Iic.2 hr1.le))
        have := capacity_mono hmem hmr hsub
        rw [hc, hcr] at this
        exact absurd hr2 (not_lt.2 this)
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
      have : (b : ℝ) ≤ a := h3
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

/-! ## Generated rays -/

theorem continuous_of_generated {e : PlaneRay} (he : e.generated) : Continuous e.η :=
  continuous_iff_continuousAt.2 fun s =>
    ((he (s + 1)).2.2.1).continuousAt (Iic_mem_nhds (by linarith))

/-- The ray stopped at the level `t`. -/
def stopped (e : PlaneRay) (he : e.generated) (t : ℝ) : From0 :=
  ⟨⟨fun u => e.η (min u t), (continuous_of_generated he).comp (continuous_id.min continuous_const)⟩, by
    refine ((he t).1).congr' ?_
    filter_upwards [eventually_le_atBot t] with u hu
    change e.η u = e.η (min u t)
    rw [min_eq_left hu]⟩

theorem stopped_apply (e : PlaneRay) (he : e.generated) {t u : ℝ} (hu : u ≤ t) : (stopped e he t).1 u = e.η u := by
  change e.η (min u t) = e.η u
  rw [min_eq_left hu]

theorem clocked_stopped (e : PlaneRay) (he : e.generated) (t : ℝ) : stopped e he t ∈ Clocked t := by
  have hrec : ∀ s : ℝ, reciprocalDisk (initial e.η s) s (exteriorInverse (initial e.η s) s) :=
    fun s => ((he s).2.2.2 s le_rfl).2.1.1
  have hpiece : ∀ q : ℝ, q ≤ t → initial (stopped e he t).1 q = initial e.η q := by
    intro q hq
    unfold initial
    rw [show ((stopped e he t).1 : ℝ → ℂ) '' Iic q = e.η '' Iic q from
      image_congr fun u hu => stopped_apply e he ((mem_Iic.1 hu).trans hq)]
  refine ⟨fun u => ?_, fun q hq => ?_⟩
  · change e.η (min u t) = e.η (min (min u t) t)
    rw [min_assoc, min_self]
  have hr : ∀ s : ℝ, s ≤ t → reciprocalDisk (piece s (stopped e he t) : Set ℂ) s
      (exteriorInverse (piece s (stopped e he t) : Set ℂ) s) := by
    intro s hs
    change reciprocalDisk (initial (stopped e he t).1 s) s (exteriorInverse (initial (stopped e he t).1 s) s)
    rw [hpiece s hs]
    exact hrec s
  have hmem : piece q (stopped e he t) ∈ N23_1.ExteriorHull := ⟨mem_insert _ _, q, hr q hq.le⟩
  refine ⟨?_, (cap_eq hmem).trans (N27_1.hullCapacity_eq (hr q hq.le) (mem_insert _ _))⟩
  by_contra hno
  push Not at hno
  have hzero : ∀ s : ℝ, s ≤ q → initial e.η s = {0} := by
    intro s hs
    have hz : ∀ x : ℝ, x ≤ q → e.η x = 0 := by
      have hcl : IsClosed {x : ℝ | e.η x = 0} := isClosed_eq (continuous_of_generated he) continuous_const
      intro x hx
      have hsub : Iio (q : ℝ) ⊆ closure (Iio (q : ℝ) ∩ range ((↑) : ℚ → ℝ)) :=
        Rat.denseRange_cast.open_subset_closure_inter isOpen_Iio
      have h2 : closure (Iio (q : ℝ) ∩ range ((↑) : ℚ → ℝ)) ⊆ {x : ℝ | e.η x = 0} := by
        refine hcl.closure_subset_iff.2 ?_
        rintro _ ⟨hy, r, rfl⟩
        have := hno r (le_of_lt hy)
        rwa [stopped_apply e he ((le_of_lt hy).trans hq.le)] at this
      have h3 := closure_mono (hsub.trans h2)
      rw [closure_Iio, hcl.closure_eq] at h3
      exact h3 hx
    apply Subset.antisymm
    · rintro z (rfl | ⟨x, hx, rfl⟩)
      · rfl
      · exact hz x (le_trans hx hs)
    · rintro z rfl
      exact mem_insert _ _
  have h1 : reciprocalDisk ({0} : Set ℂ) q (exteriorInverse (initial e.η q) q) := by
    have := hrec q
    rwa [hzero q le_rfl] at this ⊢
  have h2 : reciprocalDisk ({0} : Set ℂ) ((q : ℝ) - 1) (exteriorInverse (initial e.η ((q : ℝ) - 1)) ((q : ℝ) - 1)) := by
    have := hrec ((q : ℝ) - 1)
    rwa [hzero _ (by linarith)] at this ⊢
  have := N26_1.reciprocalDisk_time_unique (mem_singleton 0) h1 h2
  linarith

/-- **A shorter initial piece is a Borel function of a longer one**, the same function for every generated ray. -/
theorem prefix_of_prefix {s t : ℝ} (hst : s ≤ t) :
    ∃ f : Curve → Curve, Measurable f ∧ ∀ e : PlaneRay, e.generated → e.prefixTo s = f (e.prefixTo t) := by
  haveI : StandardBorelSpace From0 := measurableSet_from0.standardBorel
  haveI : StandardBorelSpace (Clocked t) := (measurableSet_clocked t).standardBorel
  have hf : Measurable fun η : Clocked t => Curve.ofRaw (raw t η.1) :=
    CurveBorel.continuous_ofRaw.measurable.comp ((measurable_raw t).comp measurable_subtype_coe)
  have hinj : Function.Injective fun η : Clocked t => Curve.ofRaw (raw t η.1) := fun η ζ h =>
    Subtype.ext (eq_of_curve_eq η.2 ζ.2 h)
  have hemb := hf.measurableEmbedding hinj
  obtain ⟨G, hG, hcomp⟩ := hemb.exists_measurable_extend
    (g := fun η : Clocked t => (η.1.1 : C(ℝ, ℂ)))
    (measurable_subtype_coe.comp measurable_subtype_coe) (fun _ => ⟨0⟩)
  refine ⟨fun B => cut s (G B), (measurable_cut s).comp hG, fun e he => ?_⟩
  set η := stopped e he t with hη
  have hcur : Curve.ofRaw (raw t η) = e.prefixTo t := by
    have := cut_eq t e η.1 η.2 (fun u hu => stopped_apply e he hu)
    unfold cut at this
    rwa [dif_pos η.2] at this
  have hGe : G (e.prefixTo t) = η.1 := by
    have h := congrFun hcomp ⟨η, clocked_stopped e he t⟩
    rw [← hcur]
    exact h
  change e.prefixTo s = cut s (G (e.prefixTo t))
  rw [hGe]
  exact (cut_eq s e η.1 η.2 (fun u hu => stopped_apply e he (hu.trans hst))).symm

end IGBlueprint.Lib.N81_2Fin

#print axioms IGBlueprint.Lib.N81_2Fin.prefix_of_prefix
