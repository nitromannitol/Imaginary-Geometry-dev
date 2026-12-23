import IGBlueprint.S77OrderedData
import IGBlueprint.Lib.CurveBorel
import IGBlueprint.Lib.N17_2
import IGBlueprint.Lib.N24_3CapacityRead
import IGBlueprint.Lib.N26_1GeometricRead
import IGBlueprint.Lib.N27_1HullRead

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
attribute [-instance] IGBlueprint.curveTopology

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

#print axioms IGBlueprint.Lib.N77_5RayCode.exists_measurable_capRay
