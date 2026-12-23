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

#print axioms IGBlueprint.Lib.N81_2Fin.prefix_of_level
#print axioms IGBlueprint.Lib.N81_2Fin.prefix_of_prefix
