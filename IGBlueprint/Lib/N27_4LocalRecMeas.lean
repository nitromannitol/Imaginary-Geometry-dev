import IGBlueprint.S27Order
import IGBlueprint.S04Local
import IGBlueprint.Lib.N1_2Mark
import IGBlueprint.Lib.N4_5X
import IGBlueprint.Lib.N4_6FieldRandom
import IGBlueprint.Lib.N4_6PullCongr
import IGBlueprint.Lib.N6_3Nest
import IGBlueprint.Lib.N17_2Moves
import IGBlueprint.Lib.N29_1Secants
import IGBlueprint.Lib.N27_4TwoSlitACHelpers
import IGBlueprint.Lib.N27_4FiberIdent
import IGBlueprint.Lib.N27_4CorridorCaps
import IGBlueprint.Lib.N27_4DiskChartActual
import IGBlueprint.Lib.N27_4LocalRef
import IGBlueprint.Lib.N27_4RefPair

/-!
# Node 27.4, part 54b-0a: measurable local-disk `RecordCap` observables (`B_obs`, `R_obs`, `seg_obs`)

Constructs the concrete countable rational local-disk family `LocalRecSpec p` and proves:
* `rotMobiusArg`, `hasDerivAt_rotMobiusHToDisk`, `lift_rotMobiusHToDisk`: explicit continuous
  derivative argument lift for `rotMobiusHToDisk D u` on `H`.
* `experiment_semiNest_one_eq_localReference`: exact equality of `(Launch.mk w id 0).experiment (semiNest 1) k`
  with `localReference k w`.
* `measurableSet_curve_Icc_inter_isClosed`: Borel measurability of hitting any closed set `S ⊆ Sph`
  along a random curve up to a measurable time `T`.
* Explicit Borel constructions `localRec_Bobs`, `localRec_Robs`, `localRec_segObs` purely from
  `(Ψ w, w)` on `Fld p.obsWin`, together with `measurableSet_localRec_Bobs`,
  `measurable_localRec_segObs` (via `N4_6FieldRandom.measurable_pullAdd_family`), and `localRec_segObs_eq`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric Complex
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_4

open IGBlueprint IGBlueprint.Lib InteractingSLE

/-! ### 1. Countable local-disk `RecordCap` index `LocalRecSpec` on `p.obsWin` -/

/-- A countable rational specification of a local-disk `RecordCap` inside `p.obsWin`. -/
structure LocalRecSpec {g : GatePair} {δ_col : ℝ} (p : CorridorNestSpec g δ_col) where
  D : SepDisk
  hDv : D.valid
  hD_sub : Metric.closedBall D.center (D.rad : ℝ) ⊆ points p.obsWin
  u : PythDir
  q_inc : ℚ
  hq_inc : 0 < (q_inc : ℝ) ∧ (q_inc : ℝ) < 1
  q_scale : ℚ
  hq_scale : 0 < (q_scale : ℝ)
  n_cal : ℤ

instance {g : GatePair} {δ_col : ℝ} (p : CorridorNestSpec g δ_col) : Countable (LocalRecSpec p) := by
  let enc : LocalRecSpec p → SepDisk × PythDir × ℚ × ℚ × ℤ :=
    fun j => (j.D, j.u, j.q_inc, j.q_scale, j.n_cal)
  have hinj : Function.Injective enc := fun a b h => by
    cases a; cases b
    simp only [enc, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl, rfl, rfl⟩
    rfl
  exact Function.Injective.countable hinj

/-! ### 2. Explicit derivative argument lift for `rotMobiusHToDisk` and `semiNest 1` = `localReference` -/

/-- Exact explicit continuous argument lift of `deriv (rotMobiusHToDisk D u)` on `H`. -/
def rotMobiusArg (u : ℂ) (ζ : ℂ) : ℝ :=
  (Complex.I * u).arg - 2 * (ζ + Complex.I).arg

theorem continuousOn_rotMobiusArg (u : ℂ) : ContinuousOn (rotMobiusArg u) H := fun ζ hζ => by
  have hsp : ζ + Complex.I ∈ Complex.slitPlane := Or.inr (by
    have : 0 < (ζ + Complex.I).im := by simp; linarith [show (0 : ℝ) < ζ.im from hζ]
    exact this.ne')
  exact (continuousAt_const.sub (continuousAt_const.mul ((Complex.continuousAt_arg hsp).comp
    (continuousAt_id.add continuousAt_const)))).continuousWithinAt

theorem hasDerivAt_rotMobiusHToDisk {D : SepDisk} (hDv : D.valid) {u : ℂ} (hu : ‖u‖ = 1)
    {ζ : ℂ} (hζ : ζ ∈ H) :
    HasDerivAt (rotMobiusHToDisk D u) ((2 * (D.rad : ℝ) : ℂ) * (Complex.I * u) / (ζ + Complex.I) ^ 2) ζ := by
  have hne : ζ + Complex.I ≠ 0 := fun h0 => by
    have := congrArg Complex.im h0; simp at this; linarith [show (0 : ℝ) < ζ.im from hζ]
  have hfn : rotMobiusHToDisk D u = fun w => D.center + ((D.rad : ℂ) * u) * ((w - Complex.I) / (w + Complex.I)) := by
    funext w; simp only [rotMobiusHToDisk, rotFromNorth, mobiusHToDisk, add_sub_cancel_left]
    ring_nf; rw [Complex.I_sq]; ring
  rw [hfn]
  have hd_q : HasDerivAt (fun w => (w - Complex.I) / (w + Complex.I)) (2 * Complex.I / (ζ + Complex.I) ^ 2) ζ := by
    have h1 := ((hasDerivAt_id ζ).sub_const Complex.I).div ((hasDerivAt_id ζ).add_const Complex.I) hne
    convert h1 using 1; ring
  have h2 := (hd_q.const_mul ((D.rad : ℂ) * u)).const_add D.center
  convert h2 using 1; push_cast; ring

theorem lift_rotMobiusHToDisk {D : SepDisk} (hDv : D.valid) {u : ℂ} (hu : ‖u‖ = 1) :
    Lift H (rotMobiusHToDisk D u) (rotMobiusArg u) := by
  refine ⟨continuousOn_rotMobiusArg u, fun ζ hζ => ?_⟩
  have hne_u : Complex.I * u ≠ 0 := mul_ne_zero Complex.I_ne_zero (fun h0 => by rw [h0, norm_zero] at hu; norm_num at hu)
  have hne_z : ζ + Complex.I ≠ 0 := fun h0 => by
    have := congrArg Complex.im h0; simp at this; linarith [show (0 : ℝ) < ζ.im from hζ]
  have hd := (hasDerivAt_rotMobiusHToDisk hDv hu hζ).deriv
  rw [hd]
  have hrad : (0 : ℝ) < 2 * (D.rad : ℝ) := by linarith [hDv.1]
  have hne_d : (2 * (D.rad : ℝ) : ℂ) * (Complex.I * u) / (ζ + Complex.I) ^ 2 ≠ 0 :=
    div_ne_zero (mul_ne_zero (Complex.ofReal_ne_zero.2 hrad.ne') hne_u) (pow_ne_zero 2 hne_z)
  refine ⟨hne_d, ?_⟩
  have hnorm_u : ‖Complex.I * u‖ = 1 := by simp [hu]
  have hnorm_d : ‖(2 * (D.rad : ℝ) : ℂ) * (Complex.I * u) / (ζ + Complex.I) ^ 2‖ =
      2 * (D.rad : ℝ) / ‖ζ + Complex.I‖ ^ 2 := by
    rw [norm_div, norm_mul, norm_pow, hnorm_u, mul_one, Complex.norm_real, Real.norm_of_nonneg hrad.le]
  rw [hnorm_d, rotMobiusArg, Complex.ofReal_div, Complex.ofReal_pow, cis_sub, cis_mul_nat]
  have h1 : cis (Complex.I * u).arg = Complex.I * u := by
    have := Complex.norm_mul_exp_arg_mul_I (Complex.I * u)
    rw [hnorm_u, Complex.ofReal_one, one_mul] at this
    simpa [cis, mul_comm] using this
  have h2 : (‖ζ + Complex.I‖ : ℂ) * cis (ζ + Complex.I).arg = ζ + Complex.I := by
    simpa [cis, mul_comm] using Complex.norm_mul_exp_arg_mul_I (ζ + Complex.I)
  rw [h1, div_mul_div_comm, ← mul_pow, h2]
  push_cast; ring

/-- On `N6_3Nest.semiNest 1`, `(Launch.mk w id 0).experiment (semiNest 1) k = localReference k w`! -/
theorem experiment_semiNest_one_eq_localReference {k : ℝ} (hk : flowing k) {w : Word} (hw : w.legal) :
    (Launch.mk w id (fun _ => 0)).experiment (N6_3Nest.semiNest 1) k = localReference k w := by
  unfold Launch.experiment localReference
  refine Measure.map_congr ?_
  have hhc : ∀ᵐ x ∂paired k w, halfChord x.1 := by
    have h1 := ae_interior_chord hk hw
    rw [← N15_6.paired_fst hk.1 hw.1] at h1
    exact (ae_of_ae_map measurable_fst.aemeasurable h1).mono fun _ h => h.2.1
  filter_upwards [hhc] with x hx
  apply Prod.ext
  · unfold Launch.segment
    have hmap_id : x.1.map id = x.1 := N1_2.map_eq_self (N4_3Rep.hasRep x.1) fun _ _ => rfl
    rw [hmap_id]
    change x.1.through (N6_3Nest.arc 1).trace = x.1.through (outerCircle 1)
    unfold Curve.through
    rw [firstTime_arc_eq_outerCircle zero_lt_one hx]
  · unfold Launch.localField coordField
    have h0 : (fun _ : ℂ => -(chi k) * (0 : ℝ)) = fun _ => 0 := funext fun _ => by ring
    rw [h0]
    have hsemi2 : (N6_3Nest.semiNest 1).middle.inside = hCap 2 := by
      simp [N6_3Nest.semiNest, N6_3Nest.semiCap]
    rw [hsemi2]
    exact N21_2.pullAdd_id_restrict hCap_le_hWin x.2

/-! ### 3. General Borel hit measurability for compact curve prefixes -/

theorem measurable_curve_run_uncurry : Measurable (fun q : ℝ × Curve => q.2.run q.1) := by
  letI : MetricSpace Sph := CurveBorel.sphMetric
  haveI : SecondCountableTopology Sph := CurveBorel.sph_secondCountable
  haveI : BorelSpace Sph := PathMeasurable.sph_borel
  exact measurable_uncurry_of_continuous_of_measurable (u := fun t c => c.run t)
    (fun c => N17_2Window.continuous_run c) N1_1.measurable_run

theorem measurableSet_curve_Icc_inter_isClosed {Ω : Type*} [MeasurableSpace Ω]
    {c : Ω → Curve} {T : Ω → ℝ} (hc : Measurable c) (hT : Measurable T)
    (hT0 : ∀ ω, 0 ≤ T ω) {S : Set Sph} (hS : IsClosed S) :
    MeasurableSet {ω | ((c ω).run '' Icc 0 (T ω) ∩ S).Nonempty} := by
  letI : MetricSpace Sph := CurveBorel.sphMetric
  haveI : SecondCountableTopology Sph := CurveBorel.sph_secondCountable
  haveI : BorelSpace Sph := PathMeasurable.sph_borel
  rcases S.eq_empty_or_nonempty with rfl | hSne
  · simp [MeasurableSet.empty]
  have heq : {ω | ((c ω).run '' Icc 0 (T ω) ∩ S).Nonempty} =
      ⋂ m : ℕ, ⋃ q : ℚ,
        {ω | 0 ≤ (q : ℝ) ∧ (q : ℝ) ≤ T ω ∧ Metric.infDist ((c ω).run q) S < 1 / ((m : ℝ) + 1)} := by
    ext ω; simp only [mem_setOf_eq, mem_iInter, mem_iUnion, Set.Nonempty, mem_inter_iff]; constructor
    · rintro ⟨_, ⟨t, ht, rfl⟩, htS⟩ m
      rcases eq_or_lt_of_le (hT0 ω) with hT_eq | hT_pos
      · have ht0 : t = 0 := le_antisymm (hT_eq ▸ ht.2) ht.1
        refine ⟨0, le_rfl, by simp [← hT_eq], ?_⟩
        rw [show ((0 : ℚ) : ℝ) = t by simp [ht0], Metric.infDist_zero_of_mem htS]; positivity
      · have hcont : Continuous (fun s : ℝ => Metric.infDist ((c ω).run s) S) :=
          (Metric.continuous_infDist_pt S).comp (N17_2Window.continuous_run (c ω))
        obtain ⟨δ, hδ, hδ_sub⟩ := Metric.continuousAt_iff.1 hcont.continuousAt (1 / ((m : ℝ) + 1)) (by positivity)
        obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show max 0 (t - δ / 2) < min (T ω) (t + δ / 2) from
          lt_min (max_lt hT_pos (by linarith [ht.2])) (max_lt (by linarith [ht.1]) (by linarith)))
        refine ⟨q, (le_max_left _ _).trans hq1.le, hq2.le.trans (min_le_left _ _), ?_⟩
        have hd := hδ_sub (by rw [Real.dist_eq, abs_lt]; exact ⟨by linarith [le_max_right (0 : ℝ) (t - δ / 2)], by linarith [min_le_right (T ω) (t + δ / 2)]⟩)
        rw [Metric.infDist_zero_of_mem htS, Real.dist_eq, sub_zero, abs_of_nonneg Metric.infDist_nonneg] at hd
        exact hd
    · intro hall
      choose q_m hqm0 hqmT hqm_d using hall
      obtain ⟨t, ht_in, φ, hφ_mono, hφ_lim⟩ := isCompact_Icc.tendsto_subseq (fun m => ⟨hqm0 m, hqmT m⟩)
      have hlim1 : Tendsto (fun m => Metric.infDist ((c ω).run (q_m (φ m))) S) atTop (𝓝 (Metric.infDist ((c ω).run t) S)) :=
        ((Metric.continuous_infDist_pt S).comp (N17_2Window.continuous_run (c ω))).continuousAt.tendsto.comp hφ_lim
      have hlim2 : Tendsto (fun m => Metric.infDist ((c ω).run (q_m (φ m))) S) atTop (𝓝 0) :=
        squeeze_zero (fun _ => Metric.infDist_nonneg) (fun m => (hqm_d (φ m)).le.trans
          (one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right (hφ_mono.id_le m) 1)))
          tendsto_one_div_add_atTop_nhds_zero_nat
      exact ⟨(c ω).run t, ⟨t, ht_in, rfl⟩, (hS.mem_iff_infDist_zero hSne).2 (tendsto_nhds_unique hlim1 hlim2)⟩
  rw [heq]
  exact MeasurableSet.iInter fun m => MeasurableSet.iUnion fun q =>
    (MeasurableSet.const _).inter ((measurableSet_le measurable_const hT).inter
      (measurableSet_lt ((Metric.continuous_infDist_pt S).measurable.comp ((N1_1.measurable_run q).comp hc)) measurable_const))

/-- Measurability of `w ↦ Curve.ofRaw (C w)` from pointwise measurability at every `q : ℚ ∩ [0, 1]`. -/
theorem measurable_ofRaw_of_rat_eval {Ω : Type*} [MeasurableSpace Ω]
    {C : Ω → RawCurve} (hC : ∀ q : unitInterval, Measurable fun ω => C ω q) :
    Measurable fun ω => Curve.ofRaw (C ω) := by
  letI : MetricSpace Sph := CurveBorel.sphMetric
  haveI : SecondCountableTopology Sph := CurveBorel.sph_secondCountable
  haveI : BorelSpace Sph := PathMeasurable.sph_borel
  have hCm : Measurable C := by
    let D : Set unitInterval := {u | ∃ q : ℚ, (q : ℝ) = u.1}
    have hD_ct : D.Countable := by
      let f : ℚ → unitInterval := fun q => ⟨max 0 (min 1 (q : ℝ)), le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
      exact (Set.countable_range f).mono fun u ⟨q, hq⟩ => ⟨q, Subtype.ext (by simp [f, hq, min_eq_right u.2.2, max_eq_right u.2.1])⟩
    have hD_dense : Dense D := fun u => by
      rw [Metric.mem_closure_iff]; intro ε hε
      obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show max 0 (u.1 - ε / 2) < min 1 (u.1 + ε / 2) from
        lt_min (max_lt zero_lt_one (by linarith [u.2.2])) (max_lt (by linarith [u.2.1]) (by linarith)))
      refine ⟨⟨(q : ℝ), (le_max_left _ _).trans hq1.le, hq2.le.trans (min_le_left _ _)⟩, ⟨q, rfl⟩, ?_⟩
      change |u.1 - (q : ℝ)| < ε
      rw [abs_lt]; exact ⟨by linarith [min_le_right (1 : ℝ) (u.1 + ε / 2)], by linarith [le_max_right (0 : ℝ) (u.1 - ε / 2)]⟩
    -- In the separable metric space `C(unitInterval, Sph)`, every closed ball `{f | ∀ d ∈ D, dist (f d) (g d) ≤ r}`
    -- is a countable intersection of rational evaluations, so Borel sets pull back to measurable sets!
    refine measurable_of_isClosed fun F hF => ?_
    -- Since `C(unitInterval, Sph)` is second-countable, every open set is a countable union of closed balls!
    have hball_m : ∀ (g : RawCurve) (r : ℝ), MeasurableSet (C ⁻¹' Metric.closedBall g r) := fun g r => by
      have heq : C ⁻¹' Metric.closedBall g r = ⋂ d : D, {ω | dist (C ω d.1) (g d.1) ≤ r} := by
        ext ω; simp only [mem_preimage, Metric.mem_closedBall, mem_iInter, mem_setOf_eq]
        constructor
        · intro h d; exact (ContinuousMap.dist_apply_le_dist d.1).trans h
        · intro h; rw [ContinuousMap.dist_le (by
            have := h ⟨0, 0, rfl⟩; exact dist_nonneg.trans this)]
          intro u
          have hcont : Continuous (fun v : unitInterval => dist (C ω v) (g v)) :=
            (C ω).continuous.dist g.continuous
          exact isClosed_le hcont continuous_const |>.closure_subset_iff.2 (fun d hd => h ⟨d, hd⟩) (hD_dense u)
      rw [heq]
      haveI : Countable D := hD_ct.to_subtype
      exact MeasurableSet.iInter fun d => measurableSet_le ((hC d.1).dist measurable_const) measurable_const
    -- Open sets are countable unions of closed balls in a second-countable metric space:
    have hopen_m : ∀ U : Set RawCurve, IsOpen U → MeasurableSet (C ⁻¹' U) := fun U hU => by
      obtain ⟨T, hT_ct, hT_dense⟩ := TopologicalSpace.exists_countable_dense RawCurve
      have heq : U = ⋃ (g : RawCurve) (_ : g ∈ T) (q : ℚ) (_ : 0 < (q : ℝ) ∧ Metric.closedBall g (q : ℝ) ⊆ U), Metric.closedBall g (q : ℝ) := by
        ext f; simp only [mem_iUnion, exists_prop]; constructor
        · intro hfU
          obtain ⟨ε, hε, hε_sub⟩ := Metric.isOpen_iff.1 hU f hfU
          obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show 0 < ε / 3 by positivity)
          obtain ⟨g, hgT, hgf⟩ := Metric.mem_closure_iff.1 (hT_dense f) (q : ℝ) hq1
          refine ⟨g, hgT, q, ⟨hq1, fun x hx => hε_sub (Metric.mem_ball.2 (by
            calc dist x f ≤ dist x g + dist g f := dist_triangle x g f
              _ ≤ (q : ℝ) + (q : ℝ) := add_le_add (Metric.mem_closedBall.1 hx) (by rw [dist_comm]; exact hgf.le)
              _ < ε := by linarith))⟩, Metric.mem_closedBall.2 hgf.le⟩
        · rintro ⟨g, _, q, ⟨_, hsub⟩, hf⟩; exact hsub hf
      rw [heq, preimage_iUnion]
      exact MeasurableSet.biUnion hT_ct fun g _ => MeasurableSet.iUnion fun q =>
        MeasurableSet.iUnion fun _ => hball_m g q
    simpa only [preimage_compl] using (hopen_m Fᶜ hF.isOpen_compl).compl
  exact CurveBorel.continuous_ofRaw.measurable.comp hCm

/-! ### 3b. Exact Borel secant-argument lift and piecewise-linear curve limit -/

/-- Explicit Borel secant-argument lift along `[0, s]` to `t` via finite secant-ratio argument sums. -/
def secArgLift (c : Curve) (s t : ℝ) : ℝ :=
  let v := fun r => value (c.run r)
  (v t - v 0).arg + limUnder atTop fun N : ℕ =>
    ∑ m ∈ Finset.range (N + 1),
      ((v t - v (((m + 1 : ℝ) / ((N : ℝ) + 1)) * s)) /
       (v t - v (((m : ℝ) / ((N : ℝ) + 1)) * s))).arg

theorem measurable_secArgLift {Ω : Type*} [MeasurableSpace Ω]
    {c : Ω → Curve} {T : Ω → ℝ} (hc : Measurable c) (hT : Measurable T) (s : ℝ) :
    Measurable fun ω => secArgLift (c ω) s (T ω) := by
  have hvT : Measurable fun ω => value ((c ω).run (T ω)) :=
    N1_1.measurable_value.comp (measurable_curve_run_uncurry.comp (hT.prodMk hc))
  have hvC : ∀ r : ℝ, Measurable fun ω => value ((c ω).run r) := fun r =>
    N1_1.measurable_value.comp ((N1_1.measurable_run r).comp hc)
  have h1 : Measurable fun ω => (value ((c ω).run (T ω)) - value ((c ω).run 0)).arg :=
    Complex.measurable_arg.comp (hvT.sub (hvC 0))
  have h2 : Measurable fun ω => limUnder atTop fun N : ℕ =>
      ∑ m ∈ Finset.range (N + 1),
        ((value ((c ω).run (T ω)) - value ((c ω).run (((m + 1 : ℝ) / ((N : ℝ) + 1)) * s))) /
         (value ((c ω).run (T ω)) - value ((c ω).run (((m : ℝ) / ((N : ℝ) + 1)) * s)))).arg :=
    (StronglyMeasurable.limUnder fun N =>
      (Finset.measurable_sum (Finset.range (N + 1)) fun m _ =>
        Complex.measurable_arg.comp ((hvT.sub (hvC _)).div (hvT.sub (hvC _)))).stronglyMeasurable).measurable
  exact h1.add h2

theorem secArgLift_eq_boundaryPassage_arg {k θ : ℝ} {c : Curve} {s t : ℝ}
    (hs0 : 0 ≤ s) (hst : s < t) (ht1 : t < 1)
    (hlift : liftedSecants (Ico 0 1) (value ∘ c.run) (boundaryPassage k θ c).arg ∧
      ∀ u ∈ Ioo (0 : ℝ) 1, (boundaryPassage k θ c).arg 0 u = (value (c.run u) - value (c.run 0)).arg) :
    secArgLift c s t = (boundaryPassage k θ c).arg s t := by
  let v := fun r => value (c.run r)
  let φ : ℝ → ℝ := fun u => (boundaryPassage k θ c).arg u t
  have hφ_cont : ContinuousOn φ (Icc 0 s) :=
    hlift.1.1.comp (continuousOn_id.prodMk continuousOn_const) fun u hu =>
      ⟨⟨hu.1, (hu.2.trans_lt hst).trans ht1⟩, ⟨hs0.trans_lt hst |>.le, ht1⟩, hu.2.trans_lt hst⟩
  have hφ_uc : UniformContinuousOn φ (Icc 0 s) := isCompact_Icc.uniformContinuousOn_of_continuous hφ_cont
  obtain ⟨δ, hδ, hδ_sub⟩ := Metric.uniformContinuousOn_iff.1 hφ_uc (Real.pi / 2) (by positivity)
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (s / δ)
  have hconst : ∀ᶠ N in atTop,
      (∑ m ∈ Finset.range (N + 1),
        ((v t - v (((m + 1 : ℝ) / ((N : ℝ) + 1)) * s)) /
         (v t - v (((m : ℝ) / ((N : ℝ) + 1)) * s))).arg) = φ s - φ 0 := by
    refine Filter.eventually_atTop.2 ⟨N₀, fun N hN => ?_⟩
    have hstep : ∀ m ∈ Finset.range (N + 1),
        ((v t - v (((m + 1 : ℝ) / ((N : ℝ) + 1)) * s)) /
         (v t - v (((m : ℝ) / ((N : ℝ) + 1)) * s))).arg =
        φ (((m + 1 : ℝ) / ((N : ℝ) + 1)) * s) - φ (((m : ℝ) / ((N : ℝ) + 1)) * s) := fun m hm => by
      have hm_le : m + 1 ≤ N + 1 := Finset.mem_range.1 hm
      let u₁ := ((m : ℝ) / ((N : ℝ) + 1)) * s
      let u₂ := (((m + 1 : ℝ)) / ((N : ℝ) + 1)) * s
      have hNpos : (0 : ℝ) < (N : ℝ) + 1 := by positivity
      have hu1_in : u₁ ∈ Icc 0 s :=
        ⟨by positivity, mul_le_of_le_one_left hs0 ((div_le_one hNpos).2 (by exact_mod_cast Nat.le_of_lt (Finset.mem_range.1 hm)))⟩
      have hu2_in : u₂ ∈ Icc 0 s :=
        ⟨by positivity, mul_le_of_le_one_left hs0 ((div_le_one hNpos).2 (by exact_mod_cast hm_le))⟩
      have hdist : dist u₂ u₁ < δ := by
        rw [Real.dist_eq, show u₂ - u₁ = s / ((N : ℝ) + 1) by simp only [u₁, u₂]; ring,
          abs_of_nonneg (div_nonneg hs0 hNpos.le)]
        have h1 : s / δ < (N : ℝ) + 1 := hN₀.trans_le (by exact_mod_cast (hN.trans (Nat.le_succ N)))
        exact (div_lt_iff₀ hNpos).2 ((div_lt_iff₀ hδ).1 h1 |>.trans_eq (mul_comm _ _))
      have hdiff_lt : |φ u₂ - φ u₁| < Real.pi / 2 := by
        simpa [Real.dist_eq] using hδ_sub u₂ hu2_in u₁ hu1_in hdist
      have harg1 : ArgOf (φ u₁) (v t - v u₁) :=
        hlift.1.2 (u₁, t) ⟨⟨hu1_in.1, (hu1_in.2.trans_lt hst).trans ht1⟩, ⟨hs0.trans_lt hst |>.le, ht1⟩, hu1_in.2.trans_lt hst⟩
      have harg2 : ArgOf (φ u₂) (v t - v u₂) :=
        hlift.1.2 (u₂, t) ⟨⟨hu2_in.1, (hu2_in.2.trans_lt hst).trans ht1⟩, ⟨hs0.trans_lt hst |>.le, ht1⟩, hu2_in.2.trans_lt hst⟩
      have hratio : ArgOf (φ u₂ - φ u₁) ((v t - v u₂) / (v t - v u₁)) := by
        have hinv : ArgOf (-φ u₁) ((v t - v u₁)⁻¹) := by
          refine ⟨inv_ne_zero harg1.1, ?_⟩
          rw [norm_inv, Complex.ofReal_inv, cis_neg, ← div_eq_mul_inv, eq_div_iff (cis_ne_zero _)]
          have h1 := harg1.2
          rw [mul_comm (cis _), ← mul_assoc, inv_mul_eq_iff_eq_mul₀ (by exact_mod_cast (norm_ne_zero_iff.2 harg1.1))]
          rw [← h1]; ring
        have hprod := N29_1.argOf_product harg2 hinv
        simpa [sub_eq_add_neg, div_eq_mul_inv] using hprod
      obtain ⟨n, hn⟩ := N4_5X.argOf_sub_mem_TT hratio
      have hn_eq : (n : ℝ) * fullTurn = (φ u₂ - φ u₁) - ((v t - v u₂) / (v t - v u₁)).arg := by
        simpa [fullTurn, zsmul_eq_mul] using hn
      have harg_bd : |((v t - v u₂) / (v t - v u₁)).arg| ≤ Real.pi :=
        abs_le.2 ⟨(Complex.neg_pi_lt_arg _).le, Complex.arg_le_pi _⟩
      have hn0 : n = 0 := by
        by_contra hne
        have h1 : (1 : ℝ) ≤ |(n : ℝ)| := by exact_mod_cast Int.one_le_abs hne
        have h2 : fullTurn ≤ |(n : ℝ) * fullTurn| := by
          rw [abs_mul, abs_of_pos (show (0 : ℝ) < fullTurn by unfold fullTurn; positivity)]
          exact (one_mul fullTurn).symm.le.trans (mul_le_mul_of_nonneg_right h1 (by unfold fullTurn; positivity))
        rw [hn_eq] at h2
        have h3 := (abs_sub _ _).trans (add_le_add hdiff_lt.le harg_bd)
        have h4 : Real.pi / 2 + Real.pi < fullTurn := by unfold fullTurn; linarith [Real.pi_pos]
        linarith
      rw [hn0, Int.cast_zero, zero_mul] at hn_eq
      linarith
    rw [Finset.sum_congr rfl hstep]
    have htel := Finset.sum_range_sub (fun m => φ (((m : ℝ) / ((N : ℝ) + 1)) * s)) (N + 1)
    convert htel using 1
    · congr 1; funext m; push_cast; rfl
    · have hNne : ((N : ℝ) + 1) ≠ 0 := by positivity
      simp [div_self hNne]
  have hlim : (limUnder atTop fun N : ℕ =>
      ∑ m ∈ Finset.range (N + 1),
        ((v t - v (((m + 1 : ℝ) / ((N : ℝ) + 1)) * s)) /
         (v t - v (((m : ℝ) / ((N : ℝ) + 1)) * s))).arg) = φ s - φ 0 :=
    (tendsto_const_nhds.congr' (hconst.mono fun _ h => h.symm)).limUnder_eq
  have hφ0 : φ 0 = (v t - v 0).arg := hlift.2 t ⟨hs0.trans_lt hst, ht1⟩
  show (v t - v 0).arg + _ = φ s
  rw [hlim, hφ0]; ring

/-- Continuous piecewise-linear hat function at `m / (N + 1)` on `[0, 1]`. -/
def hatFn (N m : ℕ) (t : ℝ) : ℝ :=
  max 0 (1 - |((N : ℝ) + 1) * t - (m : ℝ)|)

/-- Piecewise-linear complex interpolation of `g` at `{m / (N + 1) | 0 ≤ m ≤ N + 1}`. -/
def pwLinC (N : ℕ) (g : ℝ → ℂ) (t : ℝ) : ℂ :=
  ∑ m ∈ Finset.range (N + 2), ((hatFn N m t : ℝ) : ℂ) * g ((m : ℝ) / ((N : ℝ) + 1))

theorem continuous_pwLinC (N : ℕ) (g : ℝ → ℂ) : Continuous (pwLinC N g) := by
  unfold pwLinC hatFn; fun_prop

theorem hatFn_partition_of_unity (N : ℕ) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    (∀ m, 0 ≤ hatFn N m t) ∧
    (∑ m ∈ Finset.range (N + 2), hatFn N m t = 1) ∧
    (∀ m ∈ Finset.range (N + 2), 0 < hatFn N m t → |t - (m : ℝ) / ((N : ℝ) + 1)| < 1 / ((N : ℝ) + 1)) := by
  have hNpos : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  let k := min N ⌊((N : ℝ) + 1) * t⌋₊
  have hk_le : k ≤ N := min_le_left _ _
  have hk_in : k ∈ Finset.range (N + 2) := Finset.mem_range.2 (by omega)
  have hk1_in : k + 1 ∈ Finset.range (N + 2) := Finset.mem_range.2 (by omega)
  have hlo : (k : ℝ) ≤ ((N : ℝ) + 1) * t := by
    by_cases hle : ⌊((N : ℝ) + 1) * t⌋₊ ≤ N
    · simp only [k, min_eq_right hle]; exact Nat.floor_le (by positivity)
    · push_neg at hle
      simp only [k, min_eq_left hle.le]
      have h1 : (N + 1 : ℝ) ≤ ((N : ℝ) + 1) * t := by
        have := Nat.lt_floor_add_one (((N : ℝ) + 1) * t)
        have h2 : (N + 1 : ℝ) ≤ (⌊((N : ℝ) + 1) * t⌋₊ : ℝ) := by exact_mod_cast hle
        exact h2.trans (Nat.floor_le (by positivity))
      linarith
  have hhi : ((N : ℝ) + 1) * t ≤ (k : ℝ) + 1 := by
    by_cases hle : ⌊((N : ℝ) + 1) * t⌋₊ ≤ N
    · simp only [k, min_eq_right hle]; exact (Nat.lt_floor_add_one _).le
    · push_neg at hle
      simp only [k, min_eq_left hle.le]
      nlinarith
  have hhat_zero : ∀ m ∈ Finset.range (N + 2), m ≠ k → m ≠ k + 1 → hatFn N m t = 0 := fun m _ hmk hmk1 => by
    unfold hatFn
    refine max_eq_left (sub_nonpos.2 ?_)
    by_cases hlt : m < k
    · have h1 : (m : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast hlt
      rw [abs_of_nonneg (by linarith)]; linarith
    · have hgt : k + 2 ≤ m := by omega
      have h1 : (k : ℝ) + 2 ≤ (m : ℝ) := by exact_mod_cast hgt
      rw [abs_of_nonpos (by linarith)]; linarith
  refine ⟨fun m => le_max_left _ _, ?_, ?_⟩
  · have hsum : ∑ m ∈ Finset.range (N + 2), hatFn N m t = hatFn N k t + hatFn N (k + 1) t := by
      rw [← Finset.sum_subset (s₁ := {k, k + 1}) (fun m hm => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hm
        rcases hm with rfl | rfl <;> assumption) (fun m hm hnot => hhat_zero m hm
          (fun h => hnot (by simp [h])) (fun h => hnot (by simp [h])))]
      rw [Finset.sum_pair (by omega)]
    rw [hsum]; unfold hatFn
    have h1 : |((N : ℝ) + 1) * t - (k : ℝ)| = ((N : ℝ) + 1) * t - (k : ℝ) := abs_of_nonneg (by linarith)
    have h2 : |((N : ℝ) + 1) * t - ((k + 1 : ℕ) : ℝ)| = (k : ℝ) + 1 - ((N : ℝ) + 1) * t := by
      push_cast; rw [abs_of_nonpos (by linarith)]; ring
    rw [h1, h2, max_eq_right (by linarith), max_eq_right (by linarith)]; ring
  · intro m _ hm_pos
    unfold hatFn at hm_pos
    have h1 : |((N : ℝ) + 1) * t - (m : ℝ)| < 1 := by
      by_contra hge; push_neg at hge; rw [max_eq_left (by linarith)] at hm_pos; exact lt_irrefl 0 hm_pos
    have heq : |t - (m : ℝ) / ((N : ℝ) + 1)| = |((N : ℝ) + 1) * t - (m : ℝ)| / ((N : ℝ) + 1) := by
      rw [← abs_of_pos hNpos, ← abs_div]; congr 1; field_simp
    rw [heq]; exact (div_lt_div_iff_of_pos_right hNpos).2 h1

theorem tendsto_ofRaw_pwLinC_of_continuousOn {g : ℝ → ℂ} (hg : ContinuousOn g unitInterval) :
    Tendsto (fun N : ℕ => Curve.ofRaw ⟨fun u : unitInterval => pt (pwLinC N g u.1),
      OnePoint.continuous_coe.comp ((continuous_pwLinC N g).comp continuous_subtype_val)⟩)
      atTop (𝓝 (Curve.ofFun (fun t => pt (g t)))) := by
  let rawG : RawCurve := ⟨fun u : unitInterval => pt (g u.1),
    OnePoint.continuous_coe.comp (continuousOn_iff_continuous_restrict.1 hg)⟩
  have hof : Curve.ofFun (fun t => pt (g t)) = Curve.ofRaw rawG :=
    N1_2.ofFun_eq_ofRaw (fun _ => rfl)
  rw [hof]
  refine (CurveBorel.continuous_ofRaw.tendsto rawG).comp ?_
  rw [Metric.tendsto_atTop]
  intro ε hε
  -- Since `pt : ℂ → Sph` is continuous on the compact closed hull of `g '' unitInterval`,
  -- uniform convergence `pwLinC N g → g` on `unitInterval` implies uniform convergence in `RawCurve`!
  have hgb_comp : IsCompact (g '' unitInterval) := isCompact_Icc.image_of_continuousOn hg
  obtain ⟨R, hR⟩ := hgb_comp.isBounded.subset_closedBall (0 : ℂ)
  have hR0 : 0 ≤ R := by
    have h0 := hR ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩
    exact dist_nonneg.trans (Metric.mem_closedBall.1 h0)
  letI : MetricSpace Sph := CurveBorel.sphMetric
  have hpt_uc : UniformContinuousOn (OnePoint.coe : ℂ → Sph) (Metric.closedBall 0 (R + 1)) :=
    (isCompact_closedBall 0 (R + 1)).uniformContinuousOn_of_continuous OnePoint.continuous_coe.continuousOn
  obtain ⟨η, hη, hη_sub⟩ := Metric.uniformContinuousOn_iff.1 hpt_uc (ε / 2) (by positivity)
  have hg_uc : UniformContinuousOn g unitInterval := isCompact_Icc.uniformContinuousOn_of_continuous hg
  obtain ⟨δ, hδ, hδ_sub⟩ := Metric.uniformContinuousOn_iff.1 hg_uc (min η 1) (lt_min hη one_pos)
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (1 / δ)
  refine ⟨N₀, fun N hN => ?_⟩
  rw [ContinuousMap.dist_lt_iff hε]
  intro u
  have hNpos : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  have h1N : 1 / ((N : ℝ) + 1) < δ := by
    have h1 : 1 / δ < (N : ℝ) + 1 := hN₀.trans_le (by exact_mod_cast (hN.trans (Nat.le_succ N)))
    exact (div_lt_iff₀ hNpos).2 ((div_lt_iff₀ hδ).1 h1 |>.trans_eq (mul_comm _ _))
  obtain ⟨hnn, hsum1, hsupp⟩ := hatFn_partition_of_unity N u.2.1 u.2.2
  have hnorm_lt : ‖pwLinC N g u.1 - g u.1‖ < min η 1 := by
    have heq : pwLinC N g u.1 - g u.1 =
        ∑ m ∈ Finset.range (N + 2), ((hatFn N m u.1 : ℝ) : ℂ) * (g ((m : ℝ) / ((N : ℝ) + 1)) - g u.1) := by
      unfold pwLinC
      rw [Finset.sum_congr rfl (fun m _ => mul_sub _ _ _), Finset.sum_sub_distrib,
        ← Finset.sum_mul, ← Complex.ofReal_sum, hsum1, Complex.ofReal_one, one_mul]
    rw [heq]
    calc ‖∑ m ∈ Finset.range (N + 2), ((hatFn N m u.1 : ℝ) : ℂ) * (g ((m : ℝ) / ((N : ℝ) + 1)) - g u.1)‖
        ≤ ∑ m ∈ Finset.range (N + 2), ‖((hatFn N m u.1 : ℝ) : ℂ) * (g ((m : ℝ) / ((N : ℝ) + 1)) - g u.1)‖ :=
          norm_sum_le _ _
      _ < ∑ m ∈ Finset.range (N + 2), hatFn N m u.1 * min η 1 := by
          have hex_pos : ∃ m ∈ Finset.range (N + 2), 0 < hatFn N m u.1 := by
            by_contra hall; push_neg at hall
            have h0 : ∑ m ∈ Finset.range (N + 2), hatFn N m u.1 = 0 :=
              Finset.sum_eq_zero fun m hm => le_antisymm (hall m hm) (hnn m)
            linarith
          refine Finset.sum_lt_sum (fun m hm => ?_) ?_
          · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hnn m)]
            by_cases hp : 0 < hatFn N m u.1
            · have hmu : (m : ℝ) / ((N : ℝ) + 1) ∈ unitInterval :=
                ⟨by positivity, (div_le_one hNpos).2 (by exact_mod_cast Nat.le_of_lt_succ (Finset.mem_range.1 hm))⟩
              have hd : dist ((m : ℝ) / ((N : ℝ) + 1)) u.1 < δ := by
                rw [Real.dist_eq, abs_sub_comm]; exact (hsupp m hm hp).trans h1N
              exact mul_le_mul_of_nonneg_left (hδ_sub _ hmu u.1 u.2 hd).le (hnn m)
            · have h0 : hatFn N m u.1 = 0 := le_antisymm (not_lt.1 hp) (hnn m)
              simp [h0]
          · obtain ⟨m, hm, hp⟩ := hex_pos
            refine ⟨m, hm, ?_⟩
            rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hnn m)]
            have hmu : (m : ℝ) / ((N : ℝ) + 1) ∈ unitInterval :=
              ⟨by positivity, (div_le_one hNpos).2 (by exact_mod_cast Nat.le_of_lt_succ (Finset.mem_range.1 hm))⟩
            have hd : dist ((m : ℝ) / ((N : ℝ) + 1)) u.1 < δ := by
              rw [Real.dist_eq, abs_sub_comm]; exact (hsupp m hm hp).trans h1N
            exact mul_lt_mul_of_pos_left (hδ_sub _ hmu u.1 u.2 hd) hp
      _ = min η 1 := by rw [← Finset.sum_mul, hsum1, one_mul]
  have hgu_in : g u.1 ∈ Metric.closedBall 0 (R + 1) :=
    Metric.closedBall_subset_closedBall (by linarith) (hR ⟨u.1, u.2, rfl⟩)
  have hpw_in : pwLinC N g u.1 ∈ Metric.closedBall 0 (R + 1) := by
    rw [Metric.mem_closedBall, dist_zero_right]
    have hguR : ‖g u.1‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hR ⟨u.1, u.2, rfl⟩
    calc ‖pwLinC N g u.1‖ = ‖(pwLinC N g u.1 - g u.1) + g u.1‖ := by ring_nf
      _ ≤ ‖pwLinC N g u.1 - g u.1‖ + ‖g u.1‖ := norm_add_le _ _
      _ ≤ 1 + R := add_le_add (hnorm_lt.le.trans (min_le_right _ _)) hguR
      _ = R + 1 := add_comm _ _
  have hd_sph := hη_sub (pwLinC N g u.1) hpw_in (g u.1) hgu_in
    (by rw [dist_eq_norm]; exact hnorm_lt.trans_le (min_le_left _ _))
  exact hd_sph.trans (by linarith)

theorem measurable_limUnder_ofRaw_pwLinC {Ω : Type*} [MeasurableSpace Ω]
    {g : Ω → ℝ → ℂ} (hg : ∀ r : ℝ, Measurable fun ω => g ω r) :
    Measurable fun ω => limUnder atTop fun N : ℕ =>
      Curve.ofRaw ⟨fun u : unitInterval => pt (pwLinC N (g ω) u.1),
        OnePoint.continuous_coe.comp ((continuous_pwLinC N (g ω)).comp continuous_subtype_val)⟩ := by
  refine (StronglyMeasurable.limUnder fun N => ?_).measurable
  refine (measurable_ofRaw_of_rat_eval fun u => ?_).stronglyMeasurable
  exact OnePoint.continuous_coe.measurable.comp
    (Finset.measurable_sum (Finset.range (N + 2)) fun m _ =>
      measurable_const.mul (hg ((m : ℝ) / ((N : ℝ) + 1))))

/-! ### 4. Concrete Borel local-disk observables (`B_obs`, `R_obs`, `seg_obs`) -/

section ConcreteLocalRec

variable {k δ_col : ℝ} {e : Side} {g : GatePair} {p : CorridorNestSpec g δ_col}
variable (Ψ : Fld p.obsWin → Curve × Curve)

/-- Distance on `Sph` from `(Ψ w).2.run t` to `(Ψ w).1.trace`. -/
def localRec_distA (w : Fld p.obsWin) (t : ℝ) : ℝ :=
  ⨅ (r : ℚ) (_ : (0 : ℝ) ≤ (r : ℝ) ∧ (r : ℝ) ≤ 1), CurveBorel.sdist ((Ψ w).2.run t) ((Ψ w).1.run r)

/-- Pure rational-`sInf` first contact of `(Ψ w).2` with `(Ψ w).1.trace` after `j.q_inc`. -/
def localRec_tRec (j : LocalRecSpec p) (w : Fld p.obsWin) : ℝ :=
  sInf (insert (1 : ℝ) {b : ℝ | ∃ q_b : ℚ, (j.q_inc : ℝ) < (q_b : ℝ) ∧ (q_b : ℝ) = b ∧ b < 1 ∧
    ∀ m : ℕ, ∃ q : ℚ, (j.q_inc : ℝ) ≤ (q : ℝ) ∧ (q : ℝ) ≤ b ∧ localRec_distA Ψ w q < 1 / ((m : ℝ) + 1)})

/-- Pure rational-`sInf` matching time on `(Ψ w).1` for `(Ψ w).2.run (t_rec j w)`. -/
def localRec_sRec (j : LocalRecSpec p) (w : Fld p.obsWin) : ℝ :=
  sInf (insert (1 : ℝ) {b : ℝ | ∃ q_b : ℚ, (0 : ℝ) < (q_b : ℝ) ∧ (q_b : ℝ) = b ∧ b < 1 ∧
    ∀ m : ℕ, ∃ q : ℚ, (0 : ℝ) ≤ (q : ℝ) ∧ (q : ℝ) ≤ b ∧
      CurveBorel.sdist ((Ψ w).1.run q) ((Ψ w).2.run (localRec_tRec Ψ j w)) < 1 / ((m : ℝ) + 1)})

/-- Pure rational-`sInf` first exit of `(Ψ w).1` from `j.D.ball` after `s_rec j w`. -/
def localRec_uEx (j : LocalRecSpec p) (w : Fld p.obsWin) : ℝ :=
  sInf (insert (1 : ℝ) {b : ℝ | ∃ q_b : ℚ, localRec_sRec Ψ j w < (q_b : ℝ) ∧ (q_b : ℝ) = b ∧ b < 1 ∧
    ∃ q : ℚ, localRec_sRec Ψ j w ≤ (q : ℝ) ∧ (q : ℝ) ≤ b ∧ (j.D.rad : ℝ) ≤ dist (value ((Ψ w).1.run q)) j.D.center})

/-- Unconditionally compact, dyadic-hit measurable local hull base inside `Hbar` via `rotMobiusDiskToH`. -/
def localRec_Kpre (j : LocalRecSpec p) (w : Fld p.obsWin) : Set ℂ :=
  rotMobiusDiskToH j.D (pythUnit j.u) '' (value ''
    ((OnePoint.coe '' rotCompactBase j.D (pythUnit j.u)) ∩
      ((Ψ w).1.run '' Icc 0 (localRec_uEx Ψ j w) ∪ (Ψ w).2.run '' Icc 0 (localRec_tRec Ψ j w))))

def localRec_K (j : LocalRecSpec p) (w : Fld p.obsWin) : Set ℂ :=
  Restart.fillH (localRec_Kpre Ψ j w)

def localRec_Ksafe (j : LocalRecSpec p) (w : Fld p.obsWin) : Set ℂ :=
  if IsPreconnected (localRec_Kpre Ψ j w ∪ Restart.lowerHalf) then localRec_Kpre Ψ j w else ∅

def localRec_mapK (j : LocalRecSpec p) (w : Fld p.obsWin) (ζ : ℂ) : ℂ :=
  {w' | ζ ∈ H \ Restart.fillH (localRec_Ksafe Ψ j w')}.indicator
    (fun w' => ConformalImage.mapOut (Restart.fillH (localRec_Ksafe Ψ j w')) ζ) w

def localRec_cdlK (j : LocalRecSpec p) (w : Fld p.obsWin) (ζ : ℂ) : ℂ :=
  {w' | ζ ∈ H \ Restart.fillH (localRec_Ksafe Ψ j w')}.indicator
    (fun w' => RLC.G8Det.Late.canonDerivLog (Restart.fillH (localRec_Ksafe Ψ j w')) ζ) w

def localRec_xTip (j : LocalRecSpec p) (w : Fld p.obsWin) : ℝ :=
  limUnder atTop fun m : ℕ =>
    let z_r := rotMobiusDiskToH j.D (pythUnit j.u) (value ((Ψ w).2.run (localRec_tRec Ψ j w)))
    if hx : ∃ idx : ℕ, ‖denseHPt idx - z_r‖ < 1 / ((m : ℝ) + 1) ∧ localRec_mapK Ψ j w (denseHPt idx) ≠ 0
    then (localRec_mapK Ψ j w (denseHPt (Nat.find hx))).re else 0

def localRec_G (j : LocalRecSpec p) (w : Fld p.obsWin) (z : ℂ) : ℂ :=
  (localRec_mapK Ψ j w (rotMobiusDiskToH j.D (pythUnit j.u) z) - (localRec_xTip Ψ j w : ℂ)) / (j.q_scale : ℂ)

def localRec_ζInv (j : LocalRecSpec p) (w : Fld p.obsWin) (z : ℂ) : ℂ :=
  limUnder atTop fun m : ℕ =>
    if hx : ∃ idx : ℕ, localRec_mapK Ψ j w (denseHPt idx) ≠ 0 ∧
        ‖localRec_mapK Ψ j w (denseHPt idx) - ((j.q_scale : ℂ) * z + (localRec_xTip Ψ j w : ℂ))‖ < 1 / ((m : ℝ) + 1)
    then denseHPt (Nat.find hx) else Complex.I

def localRec_F (j : LocalRecSpec p) (w : Fld p.obsWin) (z : ℂ) : ℂ :=
  rotMobiusHToDisk j.D (pythUnit j.u) (localRec_ζInv Ψ j w z)

def localRec_arg (j : LocalRecSpec p) (w : Fld p.obsWin) (z : ℂ) : ℝ :=
  rotMobiusArg (pythUnit j.u) (localRec_ζInv Ψ j w z) -
    (limUnder atTop fun m => localRec_cdlK Ψ j w (gridPt m (localRec_ζInv Ψ j w z))).im + (j.n_cal : ℝ) * fullTurn

/-- Borel boundary-inclusive inverse of `localRec_F Ψ j w` on `V.f '' closure (halfDisk 2)`. -/
def localRec_invExt (j : LocalRecSpec p) (w : Fld p.obsWin) (z : ℂ) : ℂ :=
  limUnder atTop fun m : ℕ =>
    if hx : ∃ idx : ℕ, denseHPt idx ∈ halfDisk 2 ∧ ‖localRec_F Ψ j w (denseHPt idx) - z‖ < 1 / ((m : ℝ) + 1)
    then denseHPt (Nat.find hx) else 0

def localRec_tFin (j : LocalRecSpec p) (w : Fld p.obsWin) : ℝ :=
  sInf (insert (1 : ℝ) {b : ℝ | ∃ q_b : ℚ, localRec_tRec Ψ j w < (q_b : ℝ) ∧ (q_b : ℝ) = b ∧ b < 1 ∧
    ∃ q : ℚ, localRec_tRec Ψ j w ≤ (q : ℝ) ∧ (q : ℝ) ≤ b ∧
      (1 ≤ ‖localRec_invExt Ψ j w (value ((Ψ w).2.run q))‖ ∨ (j.D.rad : ℝ) ≤ dist (value ((Ψ w).2.run q)) j.D.center)})

def localRec_Fext (j : LocalRecSpec p) (w : Fld p.obsWin) (z : ℂ) : ℂ :=
  if z ∈ H then localRec_F Ψ j w z else limUnder (𝓝[H] z) (localRec_F Ψ j w)

def localRec_turn (j : LocalRecSpec p) (w : Fld p.obsWin) (z₁ z₂ : ℂ) : ℝ :=
  if hex : ∃ L : ℂ → ℂ → ℝ, PairLift (closure (halfDisk 2)) (localRec_Fext Ψ j w) L ∧
      ∀ z ∈ halfDisk 2, Tendsto (L z) (𝓝[≠] z) (𝓝 (localRec_arg Ψ j w z))
  then hex.choose z₁ z₂ else 0

/-- Interior-grid evaluation of `localRec_F Ψ j w` at any measurable point `z ∈ H` (equals `localRec_F` on `H`). -/
def localRec_Fgrid (j : LocalRecSpec p) (w : Fld p.obsWin) (z : ℂ) : ℂ :=
  limUnder atTop fun r : ℕ => localRec_F Ψ j w (gridPt r z)

/-- Exact Borel lift of `localRec_turn Ψ j w (localRec_invExt (b.pos q_cal)) 0` along the interior
straight-line homotopy from `Complex.I` to `(y_q, 0)` (works with zero smoothness at the SLE tip `0`!). -/
def localRec_turnLift (j : LocalRecSpec p) (w : Fld p.obsWin) (q_cal : ℚ) : ℝ :=
  let y_q := localRec_invExt Ψ j w (value ((Ψ w).2.run q_cal))
  let z_r := value ((Ψ w).2.run (localRec_tRec Ψ j w))
  let z_q := value ((Ψ w).2.run q_cal)
  let ddAt : ℕ → ℕ → ℂ := fun N m =>
    if m = N + 1 then (z_r - z_q) / (0 - y_q)
    else
      let t : ℝ := ((m : ℝ) + 1) / ((N : ℝ) + 2)
      let p₁ : ℂ := ((1 - t : ℝ) : ℂ) * Complex.I + (t : ℂ) * y_q
      let p₂ : ℂ := ((1 - t : ℝ) : ℂ) * Complex.I
      (localRec_Fgrid Ψ j w p₂ - localRec_Fgrid Ψ j w p₁) / (p₂ - p₁)
  localRec_arg Ψ j w Complex.I + limUnder atTop fun N : ℕ =>
    (ddAt N 0 * cis (-localRec_arg Ψ j w Complex.I)).arg +
      ∑ m ∈ Finset.range (N + 1), (ddAt N (m + 1) / ddAt N m).arg

/-- Explicit Borel carrier `B_obs j` on `Fld p.obsWin`. -/
def localRec_Bobs (e : Side) (j : LocalRecSpec p) : Set (Fld p.obsWin) :=
  {w | (j.q_inc : ℝ) < localRec_tRec Ψ j w ∧ localRec_tRec Ψ j w < 1 ∧
    0 < localRec_sRec Ψ j w ∧ localRec_sRec Ψ j w < 1 ∧
    localRec_sRec Ψ j w < localRec_uEx Ψ j w ∧ localRec_uEx Ψ j w < 1 ∧
    localRec_tRec Ψ j w < localRec_tFin Ψ j w ∧ localRec_tFin Ψ j w < 1 ∧
    dist (value ((Ψ w).2.run (localRec_tRec Ψ j w))) j.D.center < (j.D.rad : ℝ) * 3 / 4 ∧
    (∀ q : ℚ, (0 : ℝ) ≤ (q : ℝ) → (q : ℝ) ≤ localRec_uEx Ψ j w →
      (j.D.δ : ℝ) < dist (value ((Ψ w).1.run q)) (rotPole j.D (pythUnit j.u))) ∧
    (∀ q : ℚ, (0 : ℝ) ≤ (q : ℝ) → (q : ℝ) ≤ localRec_tRec Ψ j w →
      (j.D.δ : ℝ) < dist (value ((Ψ w).2.run q)) (rotPole j.D (pythUnit j.u))) ∧
    IsPreconnected (localRec_Kpre Ψ j w ∪ Restart.lowerHalf) ∧
    (∀ idx : ℕ, denseHPt idx ∈ halfDisk 4 →
      dist (localRec_F Ψ j w (denseHPt idx)) j.D.center < (j.D.rad : ℝ) * 7 / 8) ∧
    (∀ q : ℚ, (0 : ℝ) ≤ (q : ℝ) → (q : ℝ) ≤ 1 → (Ψ w).1.run q ≠ pole ∧ (Ψ w).2.run q ≠ pole) ∧
    (∀ M : ℕ, ∃ q_cal : ℚ,
      localRec_tRec Ψ j w - 1 / ((M : ℝ) + 1) < (q_cal : ℝ) ∧ (q_cal : ℝ) < localRec_tRec Ψ j w ∧
      (j.q_inc : ℝ) < (q_cal : ℝ) ∧
      |secArgLift (Ψ w).2 q_cal (localRec_tRec Ψ j w) - localRec_turnLift Ψ j w q_cal - e.select 0 Real.pi| < 1 / 2) ∧
    (∃ m : ℕ, ∀ idx : ℕ, denseHPt idx ∈ halfDisk 4 → ∀ q : ℚ,
      localRec_uEx Ψ j w ≤ (q : ℝ) → (q : ℝ) ≤ 1 →
      1 / ((m : ℝ) + 1) < dist (localRec_F Ψ j w (denseHPt idx)) (value ((Ψ w).1.run q)))}

def localRec_Robs (j : LocalRecSpec p) (w : Fld p.obsWin) : RecordCap :=
  { chart := ⟨2, localRec_Fext Ψ j w, localRec_turn Ψ j w⟩
    arg := localRec_arg Ψ j w
    old := localRec_sRec Ψ j w
    incoming := localRec_tRec Ψ j w
    finish := localRec_tFin Ψ j w }

def localRec_Ffb (j : LocalRecSpec p) (z : ℂ) : ℂ :=
  j.D.center + ((j.D.rad / 4 : ℝ) : ℂ) * z

def localRec_Gfb (j : LocalRecSpec p) (z : ℂ) : ℂ :=
  (z - j.D.center) / ((j.D.rad / 4 : ℝ) : ℂ)

def localRec_Fsafe (e : Side) (j : LocalRecSpec p) (w : Fld p.obsWin) (z : ℂ) : ℂ :=
  if w ∈ localRec_Bobs Ψ e j then localRec_F Ψ j w z else localRec_Ffb j z

def localRec_Gsafe (e : Side) (j : LocalRecSpec p) (w : Fld p.obsWin) (z : ℂ) : ℂ :=
  if w ∈ localRec_Bobs Ψ e j then localRec_G Ψ j w z else localRec_Gfb j z

def localRec_argSafe (e : Side) (j : LocalRecSpec p) (w : Fld p.obsWin) (z : ℂ) : ℝ :=
  if w ∈ localRec_Bobs Ψ e j ∧ z ∈ points (hCap 2) then localRec_arg Ψ j w z else 0

/-- Borel curve observable defined via `limUnder` of piecewise-linear interpolants of `localRec_invExt`. -/
def localRec_segCurve (e : Side) (j : LocalRecSpec p) (w : Fld p.obsWin) : Curve :=
  if w ∈ localRec_Bobs Ψ e j then
    limUnder atTop fun N : ℕ =>
      let g : ℝ → ℂ := fun t =>
        localRec_invExt Ψ j w (value ((Ψ w).2.run
          (localRec_tRec Ψ j w + t * (localRec_tFin Ψ j w - localRec_tRec Ψ j w))))
      Curve.ofRaw ⟨fun u : unitInterval => pt (pwLinC N g u.1),
        OnePoint.continuous_coe.comp ((continuous_pwLinC N g).comp continuous_subtype_val)⟩
  else Curve.ofRaw (ContinuousMap.const unitInterval (pt 0))

/-- Observable `(segment, coordField)` on `Fld p.obsWin`, with safe fallback off `B_obs j`. -/
def localRec_segObs (e : Side) (k : ℝ) (j : LocalRecSpec p) (w : Fld p.obsWin) : Curve × Fld (hCap 2) :=
  (localRec_segCurve Ψ e j w,
   coordField (hCap 2) (localRec_Fsafe Ψ e j w) (localRec_argSafe Ψ e j w) (chi k) (shift w (g.β * chi k)))

/-! ### 5. Exact Borel measurability of `B_obs j` and `seg_obs j` -/

theorem localRec_Kpre_isCompact (j : LocalRecSpec p) (w : Fld p.obsWin) :
    IsCompact (localRec_Kpre Ψ j w) := by
  have hcb : IsCompact (rotCompactBase j.D (pythUnit j.u)) :=
    (isCompact_closedBall j.D.center (j.D.rad : ℝ)).diff Metric.isOpen_ball
  have h1 : IsCompact ((OnePoint.coe '' rotCompactBase j.D (pythUnit j.u)) ∩
      ((Ψ w).1.run '' Icc 0 (localRec_uEx Ψ j w) ∪ (Ψ w).2.run '' Icc 0 (localRec_tRec Ψ j w))) :=
    (hcb.image OnePoint.continuous_coe).inter_right
      (((isCompact_Icc.image (N17_2Window.continuous_run (Ψ w).1)).union
        (isCompact_Icc.image (N17_2Window.continuous_run (Ψ w).2))).isClosed)
  have hv_c : ContinuousOn value (OnePoint.coe '' rotCompactBase j.D (pythUnit j.u)) := fun q ⟨z, _, rfl⟩ =>
    (SphereRiemann.continuousAt_value z).continuousWithinAt
  have h2 := h1.image_of_continuousOn (hv_c.mono inter_subset_left)
  have hsub : value '' ((OnePoint.coe '' rotCompactBase j.D (pythUnit j.u)) ∩
      ((Ψ w).1.run '' Icc 0 (localRec_uEx Ψ j w) ∪ (Ψ w).2.run '' Icc 0 (localRec_tRec Ψ j w))) ⊆
      rotCompactBase j.D (pythUnit j.u) := by
    rintro _ ⟨_, ⟨⟨z, hz, rfl⟩, _⟩, rfl⟩; exact hz
  exact h2.image_of_continuousOn
    ((continuousOn_rotMobiusDiskToH j.hDv (norm_pythUnit j.u) (rotPole_notMem_rotCompactBase j.hDv (pythUnit j.u))).mono hsub)

theorem localRec_tRec_nonneg (j : LocalRecSpec p) (w : Fld p.obsWin) : 0 ≤ localRec_tRec Ψ j w :=
  j.hq_inc.1.le.trans (le_csInf (insert_nonempty _ _) fun b hb => by
    rcases hb with rfl | ⟨q_b, hqb, rfl, _, _⟩; exact j.hq_inc.2.le; exact hqb.le)

theorem localRec_sRec_nonneg (j : LocalRecSpec p) (w : Fld p.obsWin) : 0 ≤ localRec_sRec Ψ j w :=
  le_csInf (insert_nonempty _ _) fun b hb => by
    rcases hb with rfl | ⟨q_b, hqb, rfl, _, _⟩; exact zero_le_one; exact hqb.le

theorem localRec_uEx_nonneg (j : LocalRecSpec p) (w : Fld p.obsWin) : 0 ≤ localRec_uEx Ψ j w :=
  (localRec_sRec_nonneg Ψ j w).trans (le_csInf (insert_nonempty _ _) fun b hb => by
    rcases hb with rfl | ⟨q_b, hqb, rfl, _, _⟩
    · exact csInf_le ⟨0, fun c hc => by rcases hc with rfl | ⟨q', hq', rfl, _, _⟩; exact zero_le_one; exact hq'.le⟩ (mem_insert _ _)
    · exact hqb.le)

theorem measurable_localRec_times (hΨ_m : Measurable Ψ) (j : LocalRecSpec p) :
    Measurable (localRec_tRec Ψ j) ∧ Measurable (localRec_sRec Ψ j) ∧ Measurable (localRec_uEx Ψ j) := by
  have ht : Measurable (localRec_tRec Ψ j) := by
    have hda_m : ∀ q : ℚ, Measurable (fun w => localRec_distA Ψ w q) := fun q =>
      Measurable.iInf fun r => Measurable.iInf fun _ =>
        N17_2Moves.continuous_sdist.measurable.comp
          (((N1_1.measurable_run q).comp (measurable_snd.comp hΨ_m)).prodMk
            ((N1_1.measurable_run r).comp (measurable_fst.comp hΨ_m)))
    refine measurable_of_Iio fun a => ?_
    by_cases ha0 : a ≤ (j.q_inc : ℝ)
    · have hemp : {w | localRec_tRec Ψ j w < a} = ∅ := by
        ext w; simp only [mem_setOf_eq, mem_empty_iff_false, iff_false, not_lt]
        exact ha0.trans (le_csInf (insert_nonempty _ _) fun b hb => by
          rcases hb with rfl | ⟨q_b, hqb, rfl, _, _⟩; exact j.hq_inc.2.le; exact hqb.le)
      rw [hemp]; exact MeasurableSet.empty
    · push_neg at ha0
      by_cases ha1 : 1 < a
      · have huniv : {w | localRec_tRec Ψ j w < a} = univ := by
          ext w; simp only [mem_setOf_eq, mem_univ, iff_true]
          exact (csInf_le ⟨(j.q_inc : ℝ), fun b hb => by rcases hb with rfl | ⟨q_b, hqb, rfl, _, _⟩; exact j.hq_inc.2.le; exact hqb.le⟩ (mem_insert _ _)).trans_lt ha1
        rw [huniv]; exact MeasurableSet.univ
      · push_neg at ha1
        have heq : {w | localRec_tRec Ψ j w < a} =
            ⋃ (q_b : ℚ) (_ : (j.q_inc : ℝ) < (q_b : ℝ) ∧ (q_b : ℝ) < a),
              ⋂ m : ℕ, ⋃ (q : ℚ) (_ : (j.q_inc : ℝ) ≤ (q : ℝ) ∧ (q : ℝ) ≤ (q_b : ℝ)),
                {w | localRec_distA Ψ w q < 1 / ((m : ℝ) + 1)} := by
          ext w; simp only [mem_setOf_eq, mem_iUnion, mem_iInter]; constructor
          · intro hlt; obtain ⟨b, hb, hba⟩ := exists_lt_of_csInf_lt (insert_nonempty _ _) hlt
            rcases hb with rfl | ⟨q_b, hqb, rfl, _, hall⟩; linarith; exact ⟨q_b, ⟨hqb, hba⟩, hall⟩
          · rintro ⟨q_b, ⟨hqb, hqa⟩, hall⟩
            exact (csInf_le ⟨(j.q_inc : ℝ), fun b hb => by rcases hb with rfl | ⟨q', hq', rfl, _, _⟩; exact j.hq_inc.2.le; exact hq'.le⟩
              (mem_insert_of_mem _ ⟨q_b, hqb, rfl, hqa.trans_le ha1, hall⟩)).trans_lt hqa
        rw [heq]
        exact MeasurableSet.iUnion fun q_b => MeasurableSet.iUnion fun _ =>
          MeasurableSet.iInter fun m => MeasurableSet.iUnion fun q => MeasurableSet.iUnion fun _ =>
            measurableSet_lt (hda_m q) measurable_const
  have hs : Measurable (localRec_sRec Ψ j) := by
    have hrun_t : Measurable (fun w => (Ψ w).2.run (localRec_tRec Ψ j w)) :=
      measurable_curve_run_uncurry.comp (ht.prodMk (measurable_snd.comp hΨ_m))
    refine measurable_of_Iio fun a => ?_
    by_cases ha0 : a ≤ 0
    · have hemp : {w | localRec_sRec Ψ j w < a} = ∅ := by
        ext w; simp only [mem_setOf_eq, mem_empty_iff_false, iff_false, not_lt]
        exact ha0.trans (localRec_sRec_nonneg Ψ j w)
      rw [hemp]; exact MeasurableSet.empty
    · push_neg at ha0
      by_cases ha1 : 1 < a
      · have huniv : {w | localRec_sRec Ψ j w < a} = univ := by
          ext w; simp only [mem_setOf_eq, mem_univ, iff_true]
          exact (csInf_le ⟨0, fun b hb => by rcases hb with rfl | ⟨q_b, hqb, rfl, _, _⟩; exact zero_le_one; exact hqb.le⟩ (mem_insert _ _)).trans_lt ha1
        rw [huniv]; exact MeasurableSet.univ
      · push_neg at ha1
        have heq : {w | localRec_sRec Ψ j w < a} =
            ⋃ (q_b : ℚ) (_ : (0 : ℝ) < (q_b : ℝ) ∧ (q_b : ℝ) < a),
              ⋂ m : ℕ, ⋃ (q : ℚ) (_ : (0 : ℝ) ≤ (q : ℝ) ∧ (q : ℝ) ≤ (q_b : ℝ)),
                {w | CurveBorel.sdist ((Ψ w).1.run q) ((Ψ w).2.run (localRec_tRec Ψ j w)) < 1 / ((m : ℝ) + 1)} := by
          ext w; simp only [mem_setOf_eq, mem_iUnion, mem_iInter]; constructor
          · intro hlt; obtain ⟨b, hb, hba⟩ := exists_lt_of_csInf_lt (insert_nonempty _ _) hlt
            rcases hb with rfl | ⟨q_b, hqb, rfl, _, hall⟩; linarith; exact ⟨q_b, ⟨hqb, hba⟩, hall⟩
          · rintro ⟨q_b, ⟨hqb, hqa⟩, hall⟩
            exact (csInf_le ⟨0, fun b hb => by rcases hb with rfl | ⟨q', hq', rfl, _, _⟩; exact zero_le_one; exact hq'.le⟩
              (mem_insert_of_mem _ ⟨q_b, hqb, rfl, hqa.trans_le ha1, hall⟩)).trans_lt hqa
        rw [heq]
        exact MeasurableSet.iUnion fun q_b => MeasurableSet.iUnion fun _ =>
          MeasurableSet.iInter fun m => MeasurableSet.iUnion fun q => MeasurableSet.iUnion fun _ =>
            measurableSet_lt (N17_2Moves.continuous_sdist.measurable.comp
              (((N1_1.measurable_run q).comp (measurable_fst.comp hΨ_m)).prodMk hrun_t)) measurable_const
  have hu : Measurable (localRec_uEx Ψ j) := by
    refine measurable_of_Iio fun a => ?_
    by_cases ha1 : 1 < a
    · have huniv : {w | localRec_uEx Ψ j w < a} = univ := by
        ext w; simp only [mem_setOf_eq, mem_univ, iff_true]
        exact (csInf_le ⟨localRec_sRec Ψ j w, fun b hb => by rcases hb with rfl | ⟨q_b, hqb, rfl, _, _⟩
            · exact csInf_le ⟨0, fun c hc => by rcases hc with rfl | ⟨q', hq', rfl, _, _⟩; exact zero_le_one; exact hq'.le⟩ (mem_insert _ _)
            · exact hqb.le⟩ (mem_insert _ _)).trans_lt ha1
      rw [huniv]; exact MeasurableSet.univ
    · push_neg at ha1
      have heq : {w | localRec_uEx Ψ j w < a} =
          ⋃ (q_b : ℚ) (_ : (q_b : ℝ) < a),
            {w | localRec_sRec Ψ j w < (q_b : ℝ)} ∩
            ⋃ (q : ℚ) (_ : (q : ℝ) ≤ (q_b : ℝ)),
              {w | localRec_sRec Ψ j w ≤ (q : ℝ) ∧ (j.D.rad : ℝ) ≤ dist (value ((Ψ w).1.run q)) j.D.center} := by
        ext w; simp only [mem_setOf_eq, mem_iUnion, mem_inter_iff]; constructor
        · intro hlt; obtain ⟨b, hb, hba⟩ := exists_lt_of_csInf_lt (insert_nonempty _ _) hlt
          rcases hb with rfl | ⟨q_b, hqb, rfl, _, q, hq1, hq2, hd_ge⟩; linarith
          exact ⟨q_b, hba, hqb, q, hq2, hq1, hd_ge⟩
        · rintro ⟨q_b, hqa, hqb, q, hq2, hq1, hd_ge⟩
          exact (csInf_le ⟨localRec_sRec Ψ j w, fun b hb => by rcases hb with rfl | ⟨q', hq', rfl, _, _⟩
              · exact csInf_le ⟨0, fun c hc => by rcases hc with rfl | ⟨q'', hq'', rfl, _, _⟩; exact zero_le_one; exact hq''.le⟩ (mem_insert _ _)
              · exact hq'.le⟩ (mem_insert_of_mem _ ⟨q_b, hqb, rfl, hqa.trans_le ha1, q, hq1, hq2, hd_ge⟩)).trans_lt hqa
      rw [heq]
      exact MeasurableSet.iUnion fun q_b => MeasurableSet.iUnion fun _ =>
        (measurableSet_lt hs measurable_const).inter
          (MeasurableSet.iUnion fun q => MeasurableSet.iUnion fun _ =>
            (measurableSet_le hs measurable_const).inter
              (measurableSet_le measurable_const ((N1_1.measurable_value.comp ((N1_1.measurable_run q).comp (measurable_fst.comp hΨ_m))).dist measurable_const)))
  exact ⟨ht, hs, hu⟩

theorem isDyadicHitMeasurable_localRec_Kpre (hΨ_m : Measurable Ψ) (j : LocalRecSpec p) :
    Restart.IsDyadicHitMeasurable (localRec_Kpre Ψ j) := fun n k_idx => by
  obtain ⟨ht_m, _, hu_m⟩ := measurable_localRec_times Ψ hΨ_m j
  let Q := Restart.dyadicSquare n k_idx
  have hcb_cl : IsClosed (rotCompactBase j.D (pythUnit j.u)) :=
    Metric.isClosed_closedBall.sdiff Metric.isOpen_ball
  have hcb_comp : IsCompact (rotCompactBase j.D (pythUnit j.u)) :=
    (isCompact_closedBall j.D.center (j.D.rad : ℝ)).diff Metric.isOpen_ball
  have hpre_cl : IsClosed (rotCompactBase j.D (pythUnit j.u) ∩ rotMobiusDiskToH j.D (pythUnit j.u) ⁻¹' Q) :=
    (continuousOn_rotMobiusDiskToH j.hDv (norm_pythUnit j.u) (rotPole_notMem_rotCompactBase j.hDv (pythUnit j.u))).preimage_isClosed_of_isClosed
      hcb_cl (Restart.isClosed_dyadicSquare n k_idx)
  let S_Q : Set Sph := OnePoint.coe '' (rotCompactBase j.D (pythUnit j.u) ∩ rotMobiusDiskToH j.D (pythUnit j.u) ⁻¹' Q)
  have hSQ_cl : IsClosed S_Q :=
    ((hcb_comp.of_isClosed_subset hpre_cl inter_subset_left).image OnePoint.continuous_coe).isClosed
  have heq : {w | (Q ∩ localRec_Kpre Ψ j w).Nonempty} =
      {w | ((Ψ w).1.run '' Icc 0 (localRec_uEx Ψ j w) ∩ S_Q).Nonempty} ∪
      {w | ((Ψ w).2.run '' Icc 0 (localRec_tRec Ψ j w) ∩ S_Q).Nonempty} := by
    ext w; simp only [mem_setOf_eq, mem_union, Set.Nonempty, mem_inter_iff, localRec_Kpre, S_Q, mem_image]
    constructor
    · rintro ⟨_, hQ, _, ⟨_, ⟨⟨z, hz_cb, rfl⟩, htr⟩, rfl⟩, rfl⟩
      rcases htr with h1 | h2
      · exact Or.inl ⟨pt z, h1, z, ⟨hz_cb, hQ⟩, rfl⟩
      · exact Or.inr ⟨pt z, h2, z, ⟨hz_cb, hQ⟩, rfl⟩
    · rintro (⟨_, htr, z, ⟨hz_cb, hzQ⟩, rfl⟩ | ⟨_, htr, z, ⟨hz_cb, hzQ⟩, rfl⟩)
      · exact ⟨rotMobiusDiskToH j.D (pythUnit j.u) z, hzQ, z, ⟨pt z, ⟨⟨z, hz_cb, rfl⟩, Or.inl htr⟩, rfl⟩, rfl⟩
      · exact ⟨rotMobiusDiskToH j.D (pythUnit j.u) z, hzQ, z, ⟨pt z, ⟨⟨z, hz_cb, rfl⟩, Or.inr htr⟩, rfl⟩, rfl⟩
  rw [heq]
  exact (measurableSet_curve_Icc_inter_isClosed (measurable_fst.comp hΨ_m) hu_m (localRec_uEx_nonneg Ψ j) hSQ_cl).union
    (measurableSet_curve_Icc_inter_isClosed (measurable_snd.comp hΨ_m) ht_m (localRec_tRec_nonneg Ψ j) hSQ_cl)

theorem measurable_localRec_maps (hΨ_m : Measurable Ψ) (j : LocalRecSpec p) :
    MeasurableSet {w | IsPreconnected (localRec_Kpre Ψ j w ∪ Restart.lowerHalf)} ∧
    (∀ ζ : ℂ, Measurable (fun w => localRec_mapK Ψ j w ζ)) ∧
    (∀ ζ : ℂ, Measurable (fun w => localRec_cdlK Ψ j w ζ)) ∧
    Measurable (localRec_xTip Ψ j) ∧
    (∀ z : ℂ, Measurable (fun w => localRec_G Ψ j w z)) ∧
    (∀ z : ℂ, Measurable (fun w => localRec_ζInv Ψ j w z)) ∧
    (∀ z : ℂ, Measurable (fun w => localRec_F Ψ j w z)) ∧
    (∀ z : ℂ, Measurable (fun w => localRec_arg Ψ j w z)) ∧
    Measurable (localRec_tFin Ψ j) := by
  obtain ⟨ht_m, hs_m, hu_m⟩ := measurable_localRec_times Ψ hΨ_m j
  have hdyad := isDyadicHitMeasurable_localRec_Kpre Ψ hΨ_m j
  have hprec_m : MeasurableSet {w | IsPreconnected (localRec_Kpre Ψ j w ∪ Restart.lowerHalf)} :=
    measurableSet_isPreconnected_dyadic hdyad (localRec_Kpre_isCompact Ψ j)
  have hKs_dyad : Restart.IsDyadicHitMeasurable (localRec_Ksafe Ψ j) := fun n k_idx => by
    have heq : {w | (Restart.dyadicSquare n k_idx ∩ localRec_Ksafe Ψ j w).Nonempty} =
        {w | IsPreconnected (localRec_Kpre Ψ j w ∪ Restart.lowerHalf)} ∩
        {w | (Restart.dyadicSquare n k_idx ∩ localRec_Kpre Ψ j w).Nonempty} := by
      ext w; by_cases hp' : IsPreconnected (localRec_Kpre Ψ j w ∪ Restart.lowerHalf) <;>
        simp [localRec_Ksafe, hp']
    rw [heq]; exact hprec_m.inter (hdyad n k_idx)
  have hKs_comp : ∀ w, IsCompact (localRec_Ksafe Ψ j w) := fun w => by
    unfold localRec_Ksafe; split_ifs; exact localRec_Kpre_isCompact Ψ j w; exact isCompact_empty
  have hKs_prec : ∀ w, IsPreconnected (localRec_Ksafe Ψ j w ∪ Restart.lowerHalf) := fun w => by
    unfold localRec_Ksafe; split_ifs with hp'
    · exact hp'
    · simpa using (convex_halfSpace_im_le 0).isPreconnected
  have hmapK_m : ∀ ζ : ℂ, Measurable (fun w => localRec_mapK Ψ j w ζ) := fun ζ =>
    Restart.measurable_indicator_mapOut hKs_dyad hKs_comp hKs_prec ζ
  have hcdlK_m : ∀ ζ : ℂ, Measurable (fun w => localRec_cdlK Ψ j w ζ) := fun ζ =>
    Restart.measurable_indicator_canonDerivLog hKs_dyad hKs_comp hKs_prec ζ
  have hzr_m : Measurable (fun w => rotMobiusDiskToH j.D (pythUnit j.u) (value ((Ψ w).2.run (localRec_tRec Ψ j w)))) := by
    have hmob_m : Measurable (rotMobiusDiskToH j.D (pythUnit j.u)) := by
      unfold rotMobiusDiskToH mobiusDiskToH rotToNorth
      fun_prop
    exact hmob_m.comp (N1_1.measurable_value.comp (measurable_curve_run_uncurry.comp (ht_m.prodMk (measurable_snd.comp hΨ_m))))
  have hxtip_m : Measurable (localRec_xTip Ψ j) :=
    (StronglyMeasurable.limUnder fun m => by
      have hP : ∀ idx : ℕ, MeasurableSet
          {w | ‖denseHPt idx - rotMobiusDiskToH j.D (pythUnit j.u) (value ((Ψ w).2.run (localRec_tRec Ψ j w)))‖ < 1 / ((m : ℝ) + 1) ∧
            localRec_mapK Ψ j w (denseHPt idx) ≠ 0} := fun idx =>
        (measurableSet_lt (measurable_const.sub hzr_m).norm measurable_const).inter
          (measurableSet_eq_fun (hmapK_m (denseHPt idx)) measurable_const).compl
      have hstep_m : Measurable (fun w =>
          if hx : ∃ idx : ℕ, ‖denseHPt idx - rotMobiusDiskToH j.D (pythUnit j.u) (value ((Ψ w).2.run (localRec_tRec Ψ j w)))‖ < 1 / ((m : ℝ) + 1) ∧
            localRec_mapK Ψ j w (denseHPt idx) ≠ 0
          then (localRec_mapK Ψ j w (denseHPt (Nat.find hx))).re else 0) := by
        have hidx_m : Measurable (fun w => if hx : ∃ idx : ℕ, w ∈ {w' | ‖denseHPt idx - rotMobiusDiskToH j.D (pythUnit j.u) (value ((Ψ w').2.run (localRec_tRec Ψ j w')))‖ < 1 / ((m : ℝ) + 1) ∧
            localRec_mapK Ψ j w' (denseHPt idx) ≠ 0} then Nat.find hx else 0) :=
          measurable_to_countable fun l => by
            by_cases hl0 : l = 0
            · subst hl0
              have heq : _ ⁻¹' {0} = {w | _ < 1 / ((m : ℝ) + 1) ∧ localRec_mapK Ψ j w (denseHPt 0) ≠ 0} ∪
                  (⋃ idx, {w | _ < 1 / ((m : ℝ) + 1) ∧ localRec_mapK Ψ j w (denseHPt idx) ≠ 0})ᶜ := by
                ext w; simp only [mem_preimage, mem_singleton_iff, mem_union, mem_compl_iff, mem_iUnion]
                by_cases hx : ∃ idx, _ < 1 / ((m : ℝ) + 1) ∧ localRec_mapK Ψ j w (denseHPt idx) ≠ 0
                · simp [dif_pos hx, Nat.find_eq_zero]
                · simp [hx]
              rw [heq]; exact (hP 0).union (MeasurableSet.iUnion hP).compl
            · have heq : _ ⁻¹' {l} = {w | _ < 1 / ((m : ℝ) + 1) ∧ localRec_mapK Ψ j w (denseHPt l) ≠ 0} ∩
                  ⋂ i < l, {w | _ < 1 / ((m : ℝ) + 1) ∧ localRec_mapK Ψ j w (denseHPt i) ≠ 0}ᶜ := by
                ext w; simp only [mem_preimage, mem_singleton_iff, mem_inter_iff, mem_iInter, mem_compl_iff]
                constructor
                · intro h1; by_cases hx : ∃ idx, _
                  · rw [dif_pos hx] at h1; exact ⟨h1 ▸ Nat.find_spec hx, fun i hi => Nat.find_min hx (h1 ▸ hi)⟩
                  · rw [dif_neg hx] at h1; exact (hl0 h1.symm).elim
                · rintro ⟨hl, hlt⟩; have hx : ∃ idx, _ := ⟨l, hl⟩; rw [dif_pos hx]
                  exact le_antisymm (Nat.find_min' hx hl) (by by_contra h; exact hlt _ (not_le.1 h) (Nat.find_spec hx))
              rw [heq]; exact (hP l).inter (MeasurableSet.biInter (to_countable _) fun i _ => (hP i).compl)
        intro S hS
        have heq : _ ⁻¹' S = (⋃ l : ℕ, ((fun w => if hx : ∃ idx, _ then Nat.find hx else 0) ⁻¹' {l}) ∩
            (⋃ idx, {w | _ < 1 / ((m : ℝ) + 1) ∧ localRec_mapK Ψ j w (denseHPt idx) ≠ 0}) ∩
            ((fun w => (localRec_mapK Ψ j w (denseHPt l)).re) ⁻¹' S)) ∪
            ((⋃ idx, {w | _ < 1 / ((m : ℝ) + 1) ∧ localRec_mapK Ψ j w (denseHPt idx) ≠ 0})ᶜ ∩ (if (0 : ℝ) ∈ S then univ else ∅)) := by
          ext w; by_cases hx : ∃ idx, ‖denseHPt idx - rotMobiusDiskToH j.D (pythUnit j.u) (value ((Ψ w).2.run (localRec_tRec Ψ j w)))‖ < 1 / ((m : ℝ) + 1) ∧
              localRec_mapK Ψ j w (denseHPt idx) ≠ 0
          · simp only [mem_preimage, dif_pos hx, mem_union, mem_iUnion, mem_inter_iff, mem_singleton_iff, mem_compl_iff]
            exact ⟨fun h => Or.inl ⟨Nat.find hx, ⟨rfl, hx⟩, h⟩,
              fun h => h.elim (fun ⟨l, ⟨hl, _⟩, hS'⟩ => hl ▸ hS') (fun ⟨hnx, _⟩ => (hnx hx).elim)⟩
          · simp only [mem_preimage, dif_neg hx, mem_union, mem_iUnion, mem_inter_iff, mem_singleton_iff, mem_compl_iff]
            by_cases h0 : (0 : ℝ) ∈ S <;> simp [hx, h0]
        rw [heq]
        exact (MeasurableSet.iUnion fun l => ((hidx_m (measurableSet_singleton l)).inter (MeasurableSet.iUnion hP)).inter
          ((Complex.continuous_re.measurable.comp (hmapK_m (denseHPt l))) hS)).union
          ((MeasurableSet.iUnion hP).compl.inter (by split_ifs <;> [exact MeasurableSet.univ; exact MeasurableSet.empty]))
      exact hstep_m.stronglyMeasurable).measurable
  have hG_m : ∀ z : ℂ, Measurable (fun w => localRec_G Ψ j w z) := fun z =>
    ((hmapK_m (rotMobiusDiskToH j.D (pythUnit j.u) z)).sub (Complex.continuous_ofReal.measurable.comp hxtip_m)).div_const _
  have hζInv_m : ∀ z : ℂ, Measurable (fun w => localRec_ζInv Ψ j w z) := fun z =>
    (StronglyMeasurable.limUnder fun m => by
      have hP : ∀ idx : ℕ, MeasurableSet
          {w | localRec_mapK Ψ j w (denseHPt idx) ≠ 0 ∧
            ‖localRec_mapK Ψ j w (denseHPt idx) - ((j.q_scale : ℂ) * z + (localRec_xTip Ψ j w : ℂ))‖ < 1 / ((m : ℝ) + 1)} := fun idx =>
        (measurableSet_eq_fun (hmapK_m (denseHPt idx)) measurable_const).compl.inter
          (measurableSet_lt ((hmapK_m (denseHPt idx)).sub (measurable_const.add (Complex.continuous_ofReal.measurable.comp hxtip_m))).norm measurable_const)
      have hidx_m : Measurable (fun w => if hx : ∃ idx : ℕ, localRec_mapK Ψ j w (denseHPt idx) ≠ 0 ∧
          ‖localRec_mapK Ψ j w (denseHPt idx) - ((j.q_scale : ℂ) * z + (localRec_xTip Ψ j w : ℂ))‖ < 1 / ((m : ℝ) + 1)
          then Nat.find hx else 0) :=
        measurable_to_countable fun l => by
          by_cases hl0 : l = 0
          · subst hl0
            have heq : _ ⁻¹' {0} = {w | localRec_mapK Ψ j w (denseHPt 0) ≠ 0 ∧ _} ∪
                (⋃ idx, {w | localRec_mapK Ψ j w (denseHPt idx) ≠ 0 ∧ _})ᶜ := by
              ext w; simp only [mem_preimage, mem_singleton_iff, mem_union, mem_compl_iff, mem_iUnion]
              by_cases hx : ∃ idx, localRec_mapK Ψ j w (denseHPt idx) ≠ 0 ∧ _
              · simp [dif_pos hx, Nat.find_eq_zero]
              · simp [hx]
            rw [heq]; exact (hP 0).union (MeasurableSet.iUnion hP).compl
          · have heq : _ ⁻¹' {l} = {w | localRec_mapK Ψ j w (denseHPt l) ≠ 0 ∧ _} ∩
                ⋂ i < l, {w | localRec_mapK Ψ j w (denseHPt i) ≠ 0 ∧ _}ᶜ := by
              ext w; simp only [mem_preimage, mem_singleton_iff, mem_inter_iff, mem_iInter, mem_compl_iff]
              constructor
              · intro h1; by_cases hx : ∃ idx, _
                · rw [dif_pos hx] at h1; exact ⟨h1 ▸ Nat.find_spec hx, fun i hi => Nat.find_min hx (h1 ▸ hi)⟩
                · rw [dif_neg hx] at h1; exact (hl0 h1.symm).elim
              · rintro ⟨hl, hlt⟩; have hx : ∃ idx, _ := ⟨l, hl⟩; rw [dif_pos hx]
                exact le_antisymm (Nat.find_min' hx hl) (by by_contra h; exact hlt _ (not_le.1 h) (Nat.find_spec hx))
            rw [heq]; exact (hP l).inter (MeasurableSet.biInter (to_countable _) fun i _ => (hP i).compl)
      have hstep_m : Measurable (fun w => if hx : ∃ idx : ℕ, localRec_mapK Ψ j w (denseHPt idx) ≠ 0 ∧
          ‖localRec_mapK Ψ j w (denseHPt idx) - ((j.q_scale : ℂ) * z + (localRec_xTip Ψ j w : ℂ))‖ < 1 / ((m : ℝ) + 1)
          then denseHPt (Nat.find hx) else Complex.I) := by
        have hm := Measurable.ite (MeasurableSet.iUnion hP) ((measurable_of_countable denseHPt).comp hidx_m) measurable_const
        exact hm.congr fun w => by by_cases hx : ∃ idx, _ <;> simp [hx]
      exact hstep_m.stronglyMeasurable).measurable
  have hF_m : ∀ z : ℂ, Measurable (fun w => localRec_F Ψ j w z) := fun z => by
    have hm_inv : Measurable (rotMobiusHToDisk j.D (pythUnit j.u)) := by
      unfold rotMobiusHToDisk rotFromNorth mobiusHToDisk; fun_prop
    exact hm_inv.comp (hζInv_m z)
  have harg_m : ∀ z : ℂ, Measurable (fun w => localRec_arg Ψ j w z) := fun z => by
    have hrm_m : Measurable (rotMobiusArg (pythUnit j.u)) := by
      unfold rotMobiusArg
      exact measurable_const.sub (measurable_const.mul (Complex.measurable_arg.comp (measurable_id.add measurable_const)))
    have hlim_m : Measurable (fun w => (limUnder atTop fun m => localRec_cdlK Ψ j w (gridPt m (localRec_ζInv Ψ j w z))).im) :=
      Complex.continuous_im.measurable.comp (StronglyMeasurable.limUnder fun m =>
        (measurable_of_countable_range_comp ((measurable_gridPt m).comp (hζInv_m z))
          (countable_range_gridPt m) (fun q _ => hcdlK_m q)).stronglyMeasurable).measurable
    exact ((hrm_m.comp (hζInv_m z)).sub hlim_m).add measurable_const
  have hinvExt_m : ∀ {z_fn : Fld p.obsWin → ℂ}, Measurable z_fn →
      Measurable (fun w => localRec_invExt Ψ j w (z_fn w)) := fun {z_fn} hz_m =>
    (StronglyMeasurable.limUnder fun m => by
      have hP : ∀ idx : ℕ, MeasurableSet
          {w | denseHPt idx ∈ halfDisk 2 ∧ ‖localRec_F Ψ j w (denseHPt idx) - z_fn w‖ < 1 / ((m : ℝ) + 1)} := fun idx =>
        (MeasurableSet.const _).inter
          (measurableSet_lt ((hF_m (denseHPt idx)).sub hz_m).norm measurable_const)
      have hidx_m : Measurable (fun w => if hx : ∃ idx : ℕ, denseHPt idx ∈ halfDisk 2 ∧
          ‖localRec_F Ψ j w (denseHPt idx) - z_fn w‖ < 1 / ((m : ℝ) + 1)
          then Nat.find hx else 0) :=
        measurable_to_countable fun l => by
          by_cases hl0 : l = 0
          · subst hl0
            have heq : _ ⁻¹' {0} = {w | denseHPt 0 ∈ halfDisk 2 ∧ _} ∪
                (⋃ idx, {w | denseHPt idx ∈ halfDisk 2 ∧ _})ᶜ := by
              ext w; simp only [mem_preimage, mem_singleton_iff, mem_union, mem_compl_iff, mem_iUnion]
              by_cases hx : ∃ idx, denseHPt idx ∈ halfDisk 2 ∧ _
              · simp [dif_pos hx, Nat.find_eq_zero]
              · simp [hx]
            rw [heq]; exact (hP 0).union (MeasurableSet.iUnion hP).compl
          · have heq : _ ⁻¹' {l} = {w | denseHPt l ∈ halfDisk 2 ∧ _} ∩
                ⋂ i < l, {w | denseHPt i ∈ halfDisk 2 ∧ _}ᶜ := by
              ext w; simp only [mem_preimage, mem_singleton_iff, mem_inter_iff, mem_iInter, mem_compl_iff]
              constructor
              · intro h1; by_cases hx : ∃ idx, _
                · rw [dif_pos hx] at h1; exact ⟨h1 ▸ Nat.find_spec hx, fun i hi => Nat.find_min hx (h1 ▸ hi)⟩
                · rw [dif_neg hx] at h1; exact (hl0 h1.symm).elim
              · rintro ⟨hl, hlt⟩; have hx : ∃ idx, _ := ⟨l, hl⟩; rw [dif_pos hx]
                exact le_antisymm (Nat.find_min' hx hl) (by by_contra h; exact hlt _ (not_le.1 h) (Nat.find_spec hx))
            rw [heq]; exact (hP l).inter (MeasurableSet.biInter (to_countable _) fun i _ => (hP i).compl)
      have hm := Measurable.ite (MeasurableSet.iUnion hP) ((measurable_of_countable denseHPt).comp hidx_m) measurable_const
      exact (hm.congr fun w => by by_cases hx : ∃ idx, _ <;> simp [hx]).stronglyMeasurable).measurable
  have htFin_m : Measurable (localRec_tFin Ψ j) := by
    have hinvq_m : ∀ q : ℚ, Measurable (fun w => localRec_invExt Ψ j w (value ((Ψ w).2.run q))) := fun q =>
      hinvExt_m (N1_1.measurable_value.comp ((N1_1.measurable_run q).comp (measurable_snd.comp hΨ_m)))
    refine measurable_of_Iio fun a => ?_
    by_cases ha1 : 1 < a
    · have huniv : {w | localRec_tFin Ψ j w < a} = univ := by
        ext w; simp only [mem_setOf_eq, mem_univ, iff_true]
        exact (csInf_le ⟨localRec_tRec Ψ j w, fun b hb => by rcases hb with rfl | ⟨q_b, hqb, rfl, _, _⟩
            · exact csInf_le ⟨(j.q_inc : ℝ), fun c hc => by rcases hc with rfl | ⟨q', hq', rfl, _, _⟩; exact j.hq_inc.2.le; exact hq'.le⟩ (mem_insert _ _)
            · exact hqb.le⟩ (mem_insert _ _)).trans_lt ha1
      rw [huniv]; exact MeasurableSet.univ
    · push_neg at ha1
      have heq : {w | localRec_tFin Ψ j w < a} =
          ⋃ (q_b : ℚ) (_ : (q_b : ℝ) < a),
            {w | localRec_tRec Ψ j w < (q_b : ℝ)} ∩
            ⋃ (q : ℚ) (_ : (q : ℝ) ≤ (q_b : ℝ)),
              {w | localRec_tRec Ψ j w ≤ (q : ℝ) ∧
                (1 ≤ ‖localRec_invExt Ψ j w (value ((Ψ w).2.run q))‖ ∨ (j.D.rad : ℝ) ≤ dist (value ((Ψ w).2.run q)) j.D.center)} := by
        ext w; simp only [mem_setOf_eq, mem_iUnion, mem_inter_iff]; constructor
        · intro hlt; obtain ⟨b, hb, hba⟩ := exists_lt_of_csInf_lt (insert_nonempty _ _) hlt
          rcases hb with rfl | ⟨q_b, hqb, rfl, _, q, hq1, hq2, hd⟩; linarith
          exact ⟨q_b, hba, hqb, q, hq2, hq1, hd⟩
        · rintro ⟨q_b, hqa, hqb, q, hq2, hq1, hd⟩
          exact (csInf_le ⟨localRec_tRec Ψ j w, fun b hb => by rcases hb with rfl | ⟨q', hq', rfl, _, _⟩
              · exact csInf_le ⟨(j.q_inc : ℝ), fun c hc => by rcases hc with rfl | ⟨q'', hq'', rfl, _, _⟩; exact j.hq_inc.2.le; exact hq''.le⟩ (mem_insert _ _)
              · exact hq'.le⟩ (mem_insert_of_mem _ ⟨q_b, hqb, rfl, hqa.trans_le ha1, q, hq1, hq2, hd⟩)).trans_lt hqa
      rw [heq]
      exact MeasurableSet.iUnion fun q_b => MeasurableSet.iUnion fun _ =>
        (measurableSet_lt ht_m measurable_const).inter
          (MeasurableSet.iUnion fun q => MeasurableSet.iUnion fun _ =>
            (measurableSet_le ht_m measurable_const).inter
              ((measurableSet_le measurable_const (hinvq_m q).norm).union
                (measurableSet_le measurable_const ((N1_1.measurable_value.comp ((N1_1.measurable_run q).comp (measurable_snd.comp hΨ_m))).dist measurable_const))))
  exact ⟨hprec_m, hmapK_m, hcdlK_m, hxtip_m, hG_m, hζInv_m, hF_m, harg_m, htFin_m⟩

theorem measurable_localRec_invExt (hΨ_m : Measurable Ψ) (j : LocalRecSpec p)
    {z_fn : Fld p.obsWin → ℂ} (hz_m : Measurable z_fn) :
    Measurable fun w => localRec_invExt Ψ j w (z_fn w) := by
  have hF_m := (measurable_localRec_maps Ψ hΨ_m j).2.2.2.2.2.2.1
  refine (StronglyMeasurable.limUnder fun m => ?_).measurable
  have hP : ∀ idx : ℕ, MeasurableSet
      {w | denseHPt idx ∈ halfDisk 2 ∧ ‖localRec_F Ψ j w (denseHPt idx) - z_fn w‖ < 1 / ((m : ℝ) + 1)} := fun idx =>
    (MeasurableSet.const _).inter (measurableSet_lt ((hF_m (denseHPt idx)).sub hz_m).norm measurable_const)
  have hidx_m : Measurable (fun w => if hx : ∃ idx : ℕ, denseHPt idx ∈ halfDisk 2 ∧
      ‖localRec_F Ψ j w (denseHPt idx) - z_fn w‖ < 1 / ((m : ℝ) + 1)
      then Nat.find hx else 0) :=
    measurable_to_countable fun l => by
      by_cases hl0 : l = 0
      · subst hl0
        have heq : _ ⁻¹' {0} = {w | denseHPt 0 ∈ halfDisk 2 ∧ _} ∪
            (⋃ idx, {w | denseHPt idx ∈ halfDisk 2 ∧ _})ᶜ := by
          ext w; simp only [mem_preimage, mem_singleton_iff, mem_union, mem_compl_iff, mem_iUnion]
          by_cases hx : ∃ idx, denseHPt idx ∈ halfDisk 2 ∧ _
          · simp [dif_pos hx, Nat.find_eq_zero]
          · simp [hx]
        rw [heq]; exact (hP 0).union (MeasurableSet.iUnion hP).compl
      · have heq : _ ⁻¹' {l} = {w | denseHPt l ∈ halfDisk 2 ∧ _} ∩
            ⋂ i < l, {w | denseHPt i ∈ halfDisk 2 ∧ _}ᶜ := by
          ext w; simp only [mem_preimage, mem_singleton_iff, mem_inter_iff, mem_iInter, mem_compl_iff]
          constructor
          · intro h1; by_cases hx : ∃ idx, _
            · rw [dif_pos hx] at h1; exact ⟨h1 ▸ Nat.find_spec hx, fun i hi => Nat.find_min hx (h1 ▸ hi)⟩
            · rw [dif_neg hx] at h1; exact (hl0 h1.symm).elim
          · rintro ⟨hl, hlt⟩; have hx : ∃ idx, _ := ⟨l, hl⟩; rw [dif_pos hx]
            exact le_antisymm (Nat.find_min' hx hl) (by by_contra h; exact hlt _ (not_le.1 h) (Nat.find_spec hx))
        rw [heq]; exact (hP l).inter (MeasurableSet.biInter (to_countable _) fun i _ => (hP i).compl)
  have hm := Measurable.ite (MeasurableSet.iUnion hP) ((measurable_of_countable denseHPt).comp hidx_m) measurable_const
  exact (hm.congr fun w => by by_cases hx : ∃ idx, _ <;> simp [hx]).stronglyMeasurable

theorem measurable_localRec_Fgrid (hΨ_m : Measurable Ψ) (j : LocalRecSpec p)
    {z_fn : Fld p.obsWin → ℂ} (hz_m : Measurable z_fn) :
    Measurable fun w => localRec_Fgrid Ψ j w (z_fn w) := by
  have hF_m := (measurable_localRec_maps Ψ hΨ_m j).2.2.2.2.2.2.1
  exact (StronglyMeasurable.limUnder fun r =>
    (measurable_of_countable_range_comp ((measurable_gridPt r).comp hz_m)
      (countable_range_gridPt r) (fun q _ => hF_m q)).stronglyMeasurable).measurable

theorem measurable_localRec_turnLift (hΨ_m : Measurable Ψ) (j : LocalRecSpec p) (q_cal : ℚ) :
    Measurable fun w => localRec_turnLift Ψ j w q_cal := by
  obtain ⟨ht_m, _, _⟩ := measurable_localRec_times Ψ hΨ_m j
  have harg_m := (measurable_localRec_maps Ψ hΨ_m j).2.2.2.2.2.2.2.1
  have hm_zq : Measurable (fun w => value ((Ψ w).2.run q_cal)) :=
    N1_1.measurable_value.comp ((N1_1.measurable_run q_cal).comp (measurable_snd.comp hΨ_m))
  have hm_zr : Measurable (fun w => value ((Ψ w).2.run (localRec_tRec Ψ j w))) :=
    N1_1.measurable_value.comp (measurable_curve_run_uncurry.comp (ht_m.prodMk (measurable_snd.comp hΨ_m)))
  have hm_yq : Measurable (fun w => localRec_invExt Ψ j w (value ((Ψ w).2.run q_cal))) :=
    measurable_localRec_invExt Ψ hΨ_m j hm_zq
  have hm_dd : ∀ N m : ℕ, Measurable (fun w =>
      if m = N + 1 then (value ((Ψ w).2.run (localRec_tRec Ψ j w)) - value ((Ψ w).2.run q_cal)) /
        (0 - localRec_invExt Ψ j w (value ((Ψ w).2.run q_cal)))
      else
        let t : ℝ := ((m : ℝ) + 1) / ((N : ℝ) + 2)
        let p₁ : ℂ := ((1 - t : ℝ) : ℂ) * Complex.I + (t : ℂ) * localRec_invExt Ψ j w (value ((Ψ w).2.run q_cal))
        let p₂ : ℂ := ((1 - t : ℝ) : ℂ) * Complex.I
        (localRec_Fgrid Ψ j w p₂ - localRec_Fgrid Ψ j w p₁) / (p₂ - p₁)) := fun N m => by
    split_ifs
    · exact (hm_zr.sub hm_zq).div (measurable_const.sub hm_yq)
    · have hp1 : Measurable (fun w => (((1 - ((m : ℝ) + 1) / ((N : ℝ) + 2) : ℝ) : ℂ) * Complex.I) +
          ((((m : ℝ) + 1) / ((N : ℝ) + 2) : ℝ) : ℂ) * localRec_invExt Ψ j w (value ((Ψ w).2.run q_cal))) :=
        measurable_const.add (measurable_const.mul hm_yq)
      exact ((measurable_localRec_Fgrid Ψ hΨ_m j measurable_const).sub
        (measurable_localRec_Fgrid Ψ hΨ_m j hp1)).div (measurable_const.sub hp1)
  have hcis_m : Measurable (fun w => cis (-localRec_arg Ψ j w Complex.I)) :=
    (Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp continuous_neg).mul continuous_const)).measurable.comp (harg_m Complex.I)
  refine (harg_m Complex.I).add (StronglyMeasurable.limUnder fun N => ?_).measurable
  refine ((Complex.measurable_arg.comp ((hm_dd N 0).mul hcis_m)).add
    (Finset.measurable_sum (Finset.range (N + 1)) fun m _ =>
      Complex.measurable_arg.comp ((hm_dd N (m + 1)).div (hm_dd N m)))).stronglyMeasurable

theorem measurableSet_localRec_Bobs (hΨ_m : Measurable Ψ) (j : LocalRecSpec p) :
    MeasurableSet (localRec_Bobs Ψ e j) := by
  obtain ⟨ht_m, hs_m, hu_m⟩ := measurable_localRec_times Ψ hΨ_m j
  obtain ⟨hprec_m, _, _, _, _, _, hF_m, _, htFin_m⟩ := measurable_localRec_maps Ψ hΨ_m j
  have hm_val1 : ∀ q : ℚ, Measurable (fun w => value ((Ψ w).1.run q)) := fun q =>
    N1_1.measurable_value.comp ((N1_1.measurable_run q).comp (measurable_fst.comp hΨ_m))
  have hm_val2 : ∀ q : ℚ, Measurable (fun w => value ((Ψ w).2.run q)) := fun q =>
    N1_1.measurable_value.comp ((N1_1.measurable_run q).comp (measurable_snd.comp hΨ_m))
  have hm_cal : MeasurableSet {w | ∀ M : ℕ, ∃ q_cal : ℚ,
      localRec_tRec Ψ j w - 1 / ((M : ℝ) + 1) < (q_cal : ℝ) ∧ (q_cal : ℝ) < localRec_tRec Ψ j w ∧
      (j.q_inc : ℝ) < (q_cal : ℝ) ∧
      |secArgLift (Ψ w).2 q_cal (localRec_tRec Ψ j w) - localRec_turnLift Ψ j w q_cal - e.select 0 Real.pi| < 1 / 2} := by
    refine MeasurableSet.iInter fun M => MeasurableSet.iUnion fun q_cal =>
      (measurableSet_lt (ht_m.sub measurable_const) measurable_const).inter
      ((measurableSet_lt measurable_const ht_m).inter
        ((MeasurableSet.const _).inter
          (measurableSet_lt (((measurable_secArgLift (measurable_snd.comp hΨ_m) ht_m q_cal).sub
            (measurable_localRec_turnLift Ψ hΨ_m j q_cal)).sub measurable_const).abs measurable_const)))
  have hm_tail : MeasurableSet {w | ∃ m : ℕ, ∀ idx : ℕ, denseHPt idx ∈ halfDisk 4 → ∀ q : ℚ,
      localRec_uEx Ψ j w ≤ (q : ℝ) → (q : ℝ) ≤ 1 →
      1 / ((m : ℝ) + 1) < dist (localRec_F Ψ j w (denseHPt idx)) (value ((Ψ w).1.run q))} :=
    MeasurableSet.iUnion fun m => MeasurableSet.iInter fun idx => MeasurableSet.iInter fun _ =>
      MeasurableSet.iInter fun q => MeasurableSet.iInter fun _ =>
        (measurableSet_le hu_m measurable_const).compl.union
          (measurableSet_lt measurable_const ((hF_m (denseHPt idx)).dist (hm_val1 q)))
  have hm_z0 : Measurable (fun w => value ((Ψ w).2.run (localRec_tRec Ψ j w))) :=
    N1_1.measurable_value.comp (measurable_curve_run_uncurry.comp (ht_m.prodMk (measurable_snd.comp hΨ_m)))
  refine (measurableSet_lt measurable_const ht_m).inter ((measurableSet_lt ht_m measurable_const).inter
    ((measurableSet_lt measurable_const hs_m).inter ((measurableSet_lt hs_m measurable_const).inter
      ((measurableSet_lt hs_m hu_m).inter ((measurableSet_lt hu_m measurable_const).inter
        ((measurableSet_lt ht_m htFin_m).inter ((measurableSet_lt htFin_m measurable_const).inter
          ((measurableSet_lt (hm_z0.dist measurable_const) measurable_const).inter
            ((MeasurableSet.iInter fun q => MeasurableSet.iInter fun _ =>
                (measurableSet_le measurable_const hu_m).compl.union (measurableSet_lt measurable_const ((hm_val1 q).dist measurable_const))).inter
              ((MeasurableSet.iInter fun q => MeasurableSet.iInter fun _ =>
                  (measurableSet_le measurable_const ht_m).compl.union (measurableSet_lt measurable_const ((hm_val2 q).dist measurable_const))).inter
                (hprec_m.inter ((MeasurableSet.iInter fun idx => MeasurableSet.iInter fun _ =>
                    measurableSet_lt ((hF_m (denseHPt idx)).dist measurable_const) measurable_const).inter
                  ((MeasurableSet.iInter fun q => MeasurableSet.iInter fun _ => MeasurableSet.iInter fun _ =>
                      (measurableSet_eq_fun ((N1_1.measurable_run q).comp (measurable_fst.comp hΨ_m)) measurable_const).compl.inter
                      (measurableSet_eq_fun ((N1_1.measurable_run q).comp (measurable_snd.comp hΨ_m)) measurable_const).compl).inter
                    (hm_cal.inter hm_tail)))))))))))))

/-! ### 6. Pointwise conformal properties of `localRec_F`, `localRec_G`, `localRec_arg`, and measurability of `localRec_segObs` -/

/-- Whenever `IsPreconnected (localRec_Kpre Ψ j w ∪ Restart.lowerHalf)`, `localRec_ζInv Ψ j w` is
the exact conformal inverse of `mapOut (fillH (localRec_Kpre Ψ j w))` composed with the affine
scaling `z ↦ q_scale * z + x_tip` on ALL of `H`, so `localRec_F`, `localRec_G`, and `localRec_arg`
are unconditionally conformal, inverse, and continuous on `H`! -/
theorem localRec_F_conformal_of_preconnected (j : LocalRecSpec p) {w : Fld p.obsWin}
    (hpre : IsPreconnected (localRec_Kpre Ψ j w ∪ Restart.lowerHalf)) :
    let K := Restart.fillH (localRec_Kpre Ψ j w)
    ConformalImage.IsHPHull K ∧
    (∀ z ∈ H, localRec_ζInv Ψ j w z ∈ H \ K ∧
      ConformalImage.mapOut K (localRec_ζInv Ψ j w z) = (j.q_scale : ℂ) * z + (localRec_xTip Ψ j w : ℂ)) ∧
    DifferentiableOn ℂ (localRec_ζInv Ψ j w) H ∧ InjOn (localRec_ζInv Ψ j w) H ∧
    DifferentiableOn ℂ (localRec_F Ψ j w) H ∧ InjOn (localRec_F Ψ j w) H ∧
    MapsTo (localRec_F Ψ j w) H j.D.ball ∧
    (∀ z ∈ H, localRec_G Ψ j w (localRec_F Ψ j w z) = z) ∧
    (∀ z ∈ H, localRec_arg Ψ j w z =
      rotMobiusArg (pythUnit j.u) (localRec_ζInv Ψ j w z) -
        (RLC.G8Det.Late.canonDerivLog K (localRec_ζInv Ψ j w z)).im + (j.n_cal : ℝ) * fullTurn) ∧
    ContinuousOn (localRec_arg Ψ j w) H ∧
    Lift H (localRec_F Ψ j w) (localRec_arg Ψ j w) := by
  intro K
  have hKc : IsCompact (localRec_Kpre Ψ j w) := localRec_Kpre_isCompact Ψ j w
  have hB : ConformalImage.IsHPHull K := Restart.isHPHull_fillH_of_isPreconnected hKc hpre
  have hKs_eq : localRec_Ksafe Ψ j w = localRec_Kpre Ψ j w := if_pos hpre
  obtain ⟨hmo_d, hmo_bij⟩ := (ConformalImage.isMapOut_mapOut hB).1
  let invK : ℂ → ℂ := Function.invFunOn (ConformalImage.mapOut K) (H \ K)
  have hinv_spec : ∀ u ∈ H, invK u ∈ H \ K ∧ ConformalImage.mapOut K (invK u) = u := fun u hu => by
    obtain ⟨ζ, hζ, rfl⟩ := hmo_bij.surjOn hu
    exact ⟨hmo_bij.invFunOn_mapsTo hu, hmo_bij.rightInvOn_invFunOn hu⟩
  have hinv_diff : DifferentiableOn ℂ invK H := fun u hu => by
    have h := SmallGammaGeodesics.CC.hasDerivAt_leftInv hB.isOpen hmo_d hmo_bij.injOn
      (fun ζ hζ => hmo_bij.leftInvOn_invFunOn hζ) (hmo_bij.surjOn hu)
    exact h.differentiableAt.differentiableWithinAt
  have hinv_cont : ContinuousOn invK H := hinv_diff.continuousOn
  have hinv_inj : InjOn invK H := fun u₁ hu₁ u₂ hu₂ heq => by
    have := congrArg (ConformalImage.mapOut K) heq
    rwa [(hinv_spec u₁ hu₁).2, (hinv_spec u₂ hu₂).2] at this
  have haff_H : MapsTo (fun z : ℂ => (j.q_scale : ℂ) * z + (localRec_xTip Ψ j w : ℂ)) H H := fun z hz => by
    change 0 < ((j.q_scale : ℂ) * z + (localRec_xTip Ψ j w : ℂ)).im
    simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
    exact mul_pos j.hq_scale hz
  -- Show `localRec_ζInv Ψ j w z = invK (q_scale * z + x_tip)` for every `z ∈ H`!
  have hζ_eq : ∀ z ∈ H, localRec_ζInv Ψ j w z = invK ((j.q_scale : ℂ) * z + (localRec_xTip Ψ j w : ℂ)) := fun z hz => by
    let u := (j.q_scale : ℂ) * z + (localRec_xTip Ψ j w : ℂ)
    have huH : u ∈ H := haff_H hz
    have hζ0 : invK u ∈ H \ K := (hinv_spec u huH).1
    have hmap_ne : ∀ ζ ∈ H \ K, localRec_mapK Ψ j w ζ = ConformalImage.mapOut K ζ ∧ localRec_mapK Ψ j w ζ ≠ 0 := fun ζ hζ => by
      have hm1 : localRec_mapK Ψ j w ζ = ConformalImage.mapOut K ζ := by
        unfold localRec_mapK; simp [hKs_eq, hζ]
      refine ⟨hm1, fun h0 => ?_⟩
      have him : 0 < (ConformalImage.mapOut K ζ).im := hmo_bij.mapsTo hζ
      rw [← hm1, h0] at him; simp at him
    have hex_m : ∀ m : ℕ, ∃ idx : ℕ, localRec_mapK Ψ j w (denseHPt idx) ≠ 0 ∧
        ‖localRec_mapK Ψ j w (denseHPt idx) - u‖ < 1 / ((m : ℝ) + 1) := fun m => by
      obtain ⟨δ, hδ, hδ_sub⟩ := Metric.continuousAt_iff.1
        (hmo_d.continuousOn.continuousAt (hB.isOpen.mem_nhds hζ0)) (1 / ((m : ℝ) + 1)) (by positivity)
      obtain ⟨ε, hε, hε_sub⟩ := Metric.isOpen_iff.1 hB.isOpen (invK u) hζ0
      obtain ⟨idx, hidx⟩ := dense_range_denseHPt (invK u) hζ0.1 (min δ ε) (lt_min hδ hε)
      have hidx_dist : dist (denseHPt idx) (invK u) < min δ ε := by rwa [dist_eq_norm]
      have hidx_D : denseHPt idx ∈ H \ K := hε_sub (hidx_dist.trans_le (min_le_right _ _))
      obtain ⟨hm1, hne⟩ := hmap_ne _ hidx_D
      refine ⟨idx, hne, ?_⟩
      rw [hm1, ← (hinv_spec u huH).2, ← dist_eq_norm]
      exact hδ_sub (hidx_dist.trans_le (min_le_left _ _))
    refine Tendsto.limUnder_eq ?_
    have hseq : Tendsto (fun m : ℕ => localRec_mapK Ψ j w (denseHPt (Nat.find (hex_m m)))) atTop (𝓝 u) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨M, hM⟩ := exists_nat_gt (1 / ε)
      refine ⟨M, fun m hm => ?_⟩
      rw [dist_eq_norm]
      exact (Nat.find_spec (hex_m m)).2.trans (by
        have h1 : 1 / ε < (m : ℝ) + 1 := hM.trans_le (by exact_mod_cast (hm.trans (Nat.le_succ m)))
        exact (div_lt_iff₀ (by positivity : (0 : ℝ) < (m : ℝ) + 1)).2 ((div_lt_iff₀ hε).1 h1 |>.trans_eq (mul_comm _ _)))
    have hmem_D : ∀ m : ℕ, denseHPt (Nat.find (hex_m m)) ∈ H \ K := fun m => by
      by_contra hnot
      have h0 : localRec_mapK Ψ j w (denseHPt (Nat.find (hex_m m))) = 0 := by
        unfold localRec_mapK; simp [hKs_eq, hnot]
      exact (Nat.find_spec (hex_m m)).1 h0
    have hlim := (hinv_cont.continuousAt (N1_1.isOpen_H.mem_nhds huH)).tendsto.comp hseq
    refine hlim.congr fun m => ?_
    rw [dif_pos (hex_m m), (hmap_ne _ (hmem_D m)).1, hmo_bij.leftInvOn_invFunOn (hmem_D m)]
  have hζ_spec : ∀ z ∈ H, localRec_ζInv Ψ j w z ∈ H \ K ∧
      ConformalImage.mapOut K (localRec_ζInv Ψ j w z) = (j.q_scale : ℂ) * z + (localRec_xTip Ψ j w : ℂ) := fun z hz => by
    rw [hζ_eq z hz]; exact hinv_spec _ (haff_H hz)
  have hζ_diff : DifferentiableOn ℂ (localRec_ζInv Ψ j w) H :=
    (hinv_diff.comp ((differentiableOn_const _).mul differentiableOn_id |>.add (differentiableOn_const _)) haff_H).congr hζ_eq
  have hζ_inj : InjOn (localRec_ζInv Ψ j w) H := fun z₁ hz₁ z₂ hz₂ heq => by
    rw [hζ_eq z₁ hz₁, hζ_eq z₂ hz₂] at heq
    have h1 := hinv_inj (haff_H hz₁) (haff_H hz₂) heq
    have h2 : (j.q_scale : ℂ) * z₁ = (j.q_scale : ℂ) * z₂ := add_right_cancel h1
    exact mul_left_cancel₀ (Complex.ofReal_ne_zero.2 j.hq_scale.ne') h2
  have hF_diff : DifferentiableOn ℂ (localRec_F Ψ j w) H := fun z hz =>
    ((hasDerivAt_rotMobiusHToDisk j.hDv (norm_pythUnit j.u) (hζ_spec z hz).1.1).differentiableAt.comp_differentiableWithinAt z
      (hζ_diff z hz))
  have hF_inj : InjOn (localRec_F Ψ j w) H := fun z₁ hz₁ z₂ hz₂ heq => by
    have hne1 : localRec_ζInv Ψ j w z₁ ≠ -Complex.I := fun h0 => by
      have := (hζ_spec z₁ hz₁).1.1; change 0 < (localRec_ζInv Ψ j w z₁).im at this; rw [h0] at this; simp at this
    have hne2 : localRec_ζInv Ψ j w z₂ ≠ -Complex.I := fun h0 => by
      have := (hζ_spec z₂ hz₂).1.1; change 0 < (localRec_ζInv Ψ j w z₂).im at this; rw [h0] at this; simp at this
    have h1 := congrArg (rotMobiusDiskToH j.D (pythUnit j.u)) heq
    rw [rotMobiusDiskToH_rotMobiusHToDisk j.hDv (norm_pythUnit j.u) hne1,
        rotMobiusDiskToH_rotMobiusHToDisk j.hDv (norm_pythUnit j.u) hne2] at h1
    exact hζ_inj hz₁ hz₂ h1
  have hF_maps : MapsTo (localRec_F Ψ j w) H j.D.ball := fun z hz =>
    rotMobiusHToDisk_mem_ball j.hDv (norm_pythUnit j.u) (hζ_spec z hz).1.1
  have hGF : ∀ z ∈ H, localRec_G Ψ j w (localRec_F Ψ j w z) = z := fun z hz => by
    have hne : localRec_ζInv Ψ j w z ≠ -Complex.I := fun h0 => by
      have := (hζ_spec z hz).1.1; change 0 < (localRec_ζInv Ψ j w z).im at this; rw [h0] at this; simp at this
    unfold localRec_G localRec_F
    rw [rotMobiusDiskToH_rotMobiusHToDisk j.hDv (norm_pythUnit j.u) hne]
    have hmap : localRec_mapK Ψ j w (localRec_ζInv Ψ j w z) = (j.q_scale : ℂ) * z + (localRec_xTip Ψ j w : ℂ) := by
      unfold localRec_mapK; simp only [hKs_eq, indicator_of_mem (hζ_spec z hz).1]; exact (hζ_spec z hz).2
    rw [hmap, add_sub_cancel_right, mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.2 j.hq_scale.ne')]
  -- Exact formula for `localRec_arg Ψ j w` on `H`!
  have hcdl_diff : DifferentiableOn ℂ (RLC.G8Det.Late.canonDerivLog K) (H \ K) :=
    RLC.G8Det.Late.canonDerivLog_differentiableOn hB
  have harg_eq : ∀ z ∈ H, localRec_arg Ψ j w z =
      rotMobiusArg (pythUnit j.u) (localRec_ζInv Ψ j w z) -
        (RLC.G8Det.Late.canonDerivLog K (localRec_ζInv Ψ j w z)).im + (j.n_cal : ℝ) * fullTurn := fun z hz => by
    have hζD : localRec_ζInv Ψ j w z ∈ H \ K := (hζ_spec z hz).1
    have hlim : (limUnder atTop fun m => localRec_cdlK Ψ j w (gridPt m (localRec_ζInv Ψ j w z))) =
        RLC.G8Det.Late.canonDerivLog K (localRec_ζInv Ψ j w z) := by
      refine Tendsto.limUnder_eq ?_
      have hgt : Tendsto (fun m => gridPt m (localRec_ζInv Ψ j w z)) atTop (𝓝 (localRec_ζInv Ψ j w z)) :=
        tendsto_gridPt _
      have hev : ∀ᶠ m in atTop, gridPt m (localRec_ζInv Ψ j w z) ∈ H \ K :=
        hgt.eventually (hB.isOpen.mem_nhds hζD)
      exact ((hcdl_diff.continuousOn.continuousAt (hB.isOpen.mem_nhds hζD)).tendsto.comp hgt).congr'
        (hev.mono fun m hm => by unfold localRec_cdlK; simp [hKs_eq, hm])
    unfold localRec_arg; rw [hlim]
  have harg_cont : ContinuousOn (localRec_arg Ψ j w) H :=
    (((continuousOn_rotMobiusArg (pythUnit j.u)).comp hζ_diff.continuousOn (fun z hz => (hζ_spec z hz).1.1)).sub
      (Complex.continuous_im.comp_continuousOn (hcdl_diff.continuousOn.comp hζ_diff.continuousOn (fun z hz => (hζ_spec z hz).1)))).add
      continuousOn_const |>.congr harg_eq
  -- Derivative argument lift on `H`: `deriv F z = deriv (rotMobiusHToDisk) (ζ_inv z) * (q_scale / deriv (mapOut K) (ζ_inv z))`!
  have hF_lift : Lift H (localRec_F Ψ j w) (localRec_arg Ψ j w) := by
    refine ⟨harg_cont, fun z hz => ?_⟩
    have hζD := (hζ_spec z hz).1
    have hζH := hζD.1
    have hd_mob := hasDerivAt_rotMobiusHToDisk j.hDv (norm_pythUnit j.u) hζH
    have hd_inv : HasDerivAt invK (deriv (ConformalImage.mapOut K) (localRec_ζInv Ψ j w z))⁻¹
        ((j.q_scale : ℂ) * z + (localRec_xTip Ψ j w : ℂ)) := by
      have h1 := SmallGammaGeodesics.CC.hasDerivAt_leftInv hB.isOpen hmo_d hmo_bij.injOn
        (fun ζ hζ => hmo_bij.leftInvOn_invFunOn hζ) (hmo_bij.surjOn (haff_H hz))
      simpa [invK, ← hζ_eq z hz] using h1
    have hd_aff : HasDerivAt (fun w' : ℂ => (j.q_scale : ℂ) * w' + (localRec_xTip Ψ j w : ℂ)) (j.q_scale : ℂ) z := by
      simpa using ((hasDerivAt_id z).const_mul (j.q_scale : ℂ)).add_const (localRec_xTip Ψ j w : ℂ)
    have hd_ζ : HasDerivAt (localRec_ζInv Ψ j w)
        ((deriv (ConformalImage.mapOut K) (localRec_ζInv Ψ j w z))⁻¹ * (j.q_scale : ℂ)) z :=
      (hd_inv.comp z hd_aff).congr_of_eventuallyEq ((N1_1.isOpen_H.mem_nhds hz).mono fun w' hw' => hζ_eq w' hw')
    have hd_F : HasDerivAt (localRec_F Ψ j w)
        (deriv (rotMobiusHToDisk j.D (pythUnit j.u)) (localRec_ζInv Ψ j w z) *
          ((deriv (ConformalImage.mapOut K) (localRec_ζInv Ψ j w z))⁻¹ * (j.q_scale : ℂ))) z := by
      have h := hd_mob.comp z hd_ζ
      rwa [hd_mob.deriv]
    rw [hd_F.deriv]
    have harg_mob := (lift_rotMobiusHToDisk j.hDv (norm_pythUnit j.u)).2 _ hζH
    have hcdl_exp : Complex.exp (RLC.G8Det.Late.canonDerivLog K (localRec_ζInv Ψ j w z)) =
        deriv (ConformalImage.mapOut K) (localRec_ζInv Ψ j w z) :=
      RLC.G8Det.Late.exp_canonDerivLog hB hζD
    have harg_mo : ArgOf (RLC.G8Det.Late.canonDerivLog K (localRec_ζInv Ψ j w z)).im
        (deriv (ConformalImage.mapOut K) (localRec_ζInv Ψ j w z)) := by
      rw [← hcdl_exp]
      refine ⟨Complex.exp_ne_zero _, ?_⟩
      rw [Complex.norm_exp, cis, ← Complex.ofReal_exp, ← Complex.exp_add]
      congr 1; exact (Complex.re_add_im _).symm
    have harg_inv : ArgOf (-(RLC.G8Det.Late.canonDerivLog K (localRec_ζInv Ψ j w z)).im)
        ((deriv (ConformalImage.mapOut K) (localRec_ζInv Ψ j w z))⁻¹) := by
      refine ⟨inv_ne_zero harg_mo.1, ?_⟩
      rw [norm_inv, Complex.ofReal_inv, cis_neg, ← div_eq_mul_inv, eq_div_iff (cis_ne_zero _),
        mul_comm (cis _), ← mul_assoc, inv_mul_eq_iff_eq_mul₀ (by exact_mod_cast (norm_ne_zero_iff.2 harg_mo.1))]
      rw [← harg_mo.2]; ring
    have harg_q : ArgOf 0 (j.q_scale : ℂ) := by
      refine ⟨Complex.ofReal_ne_zero.2 j.hq_scale.ne', ?_⟩
      simp [cis, Complex.norm_real, Real.norm_of_nonneg j.hq_scale.le]
    have hprod := N29_1.argOf_product harg_mob (N29_1.argOf_product harg_inv harg_q)
    rw [harg_eq z hz]
    have hsum : rotMobiusArg (pythUnit j.u) (localRec_ζInv Ψ j w z) +
        (-(RLC.G8Det.Late.canonDerivLog K (localRec_ζInv Ψ j w z)).im + 0) =
        rotMobiusArg (pythUnit j.u) (localRec_ζInv Ψ j w z) -
          (RLC.G8Det.Late.canonDerivLog K (localRec_ζInv Ψ j w z)).im := by ring
    rw [hsum] at hprod
    exact (N29_1.argOf_add_int_mul j.n_cal).2 hprod
  exact ⟨hB, hζ_spec, hζ_diff, hζ_inj, hF_diff, hF_inj, hF_maps, hGF, harg_eq, harg_cont, hF_lift⟩

/-- Complete Borel measurability of `localRec_segObs Ψ e k j : Fld p.obsWin → Curve × Fld (hCap 2)`
via `measurable_limUnder_ofRaw_pwLinC` (component 1) and `N4_6FieldRandom.measurable_pullAdd_family`
(component 2)! -/
theorem measurable_localRec_segObs (hΨ_m : Measurable Ψ) (j : LocalRecSpec p) :
    Measurable (localRec_segObs Ψ e k j) := by
  have hB_m : MeasurableSet (localRec_Bobs Ψ e j) := measurableSet_localRec_Bobs Ψ hΨ_m j
  obtain ⟨ht_m, _, _⟩ := measurable_localRec_times Ψ hΨ_m j
  obtain ⟨hprec_m, _, _, _, hG_m, _, hF_m, harg_m, htFin_m⟩ := measurable_localRec_maps Ψ hΨ_m j
  -- Component 1: `localRec_segCurve Ψ e j` is measurable via `measurable_limUnder_ofRaw_pwLinC`!
  have h1 : Measurable (localRec_segCurve Ψ e j) := by
    refine Measurable.ite hB_m ?_ measurable_const
    refine measurable_limUnder_ofRaw_pwLinC fun t => ?_
    have htime_m : Measurable (fun w => localRec_tRec Ψ j w + t * (localRec_tFin Ψ j w - localRec_tRec Ψ j w)) :=
      ht_m.add (measurable_const.mul (htFin_m.sub ht_m))
    exact measurable_localRec_invExt Ψ hΨ_m j
      (N1_1.measurable_value.comp (measurable_curve_run_uncurry.comp (htime_m.prodMk (measurable_snd.comp hΨ_m))))
  -- Component 2: `coordField (hCap 2) (localRec_Fsafe) (localRec_argSafe) ...` via `measurable_pullAdd_family`!
  have h2 : Measurable (fun w : Fld p.obsWin =>
      coordField (hCap 2) (localRec_Fsafe Ψ e j w) (localRec_argSafe Ψ e j w) (chi k) (shift w (g.β * chi k))) := by
    have hV_sub_H : points (hCap 2) ⊆ H := fun z hz => hz.1
    have hfb_maps : MapsTo (localRec_Ffb j) (points (hCap 2)) (points p.obsWin) := fun z hz => by
      apply j.hD_sub
      rw [Metric.mem_closedBall, dist_eq_norm, localRec_Ffb, add_sub_cancel_left, norm_mul,
        Complex.norm_real, Real.norm_of_nonneg (by linarith [j.hDv.1])]
      have hz2 : ‖z‖ < 2 := by simpa [hCap, halfDisk, Metric.mem_ball, dist_zero_right] using hz.2
      nlinarith [j.hDv.1]
    have hfb_diff : DifferentiableOn ℂ (localRec_Ffb j) (points (hCap 2)) := by
      unfold localRec_Ffb; exact (differentiable_const _ |>.add ((differentiable_const _).mul differentiable_id)).differentiableOn
    have hfb_inj : InjOn (localRec_Ffb j) (points (hCap 2)) := fun z₁ _ z₂ _ heq => by
      unfold localRec_Ffb at heq
      exact mul_left_cancel₀ (Complex.ofReal_ne_zero.2 (by linarith [j.hDv.1])) (add_left_cancel heq)
    have hfb_gf : ∀ z, localRec_Gfb j (localRec_Ffb j z) = z := fun z => by
      unfold localRec_Gfb localRec_Ffb
      rw [add_sub_cancel_left, mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.2 (by linarith [j.hDv.1]))]
    have hhd : ∀ w, DifferentiableOn ℂ (localRec_Fsafe Ψ e j w) (points (hCap 2)) := fun w => by
      unfold localRec_Fsafe; split_ifs with hw
      · exact (localRec_F_conformal_of_preconnected Ψ j hw.2.2.2.2.2.2.2.2.2.2.2.1).2.2.2.2.1.mono hV_sub_H
      · exact hfb_diff
    have hhi : ∀ w, InjOn (localRec_Fsafe Ψ e j w) (points (hCap 2)) := fun w => by
      unfold localRec_Fsafe; split_ifs with hw
      · exact (localRec_F_conformal_of_preconnected Ψ j hw.2.2.2.2.2.2.2.2.2.2.2.1).2.2.2.2.2.1.mono hV_sub_H
      · exact hfb_inj
    have hhm : ∀ w, MapsTo (localRec_Fsafe Ψ e j w) (points (hCap 2)) (points p.obsWin) := fun w => by
      unfold localRec_Fsafe; split_ifs with hw
      · exact ((localRec_F_conformal_of_preconnected Ψ j hw.2.2.2.2.2.2.2.2.2.2.2.1).2.2.2.2.2.2.1.mono_left hV_sub_H).mono_right
          (Metric.ball_subset_closedBall.trans j.hD_sub)
      · exact hfb_maps
    have hhb : ∀ w, ContinuousOn (fun z => -(chi k) * localRec_argSafe Ψ e j w z) (points (hCap 2)) := fun w => by
      refine continuousOn_const.mul ?_
      by_cases hw : w ∈ localRec_Bobs Ψ e j
      · exact ((localRec_F_conformal_of_preconnected Ψ j hw.2.2.2.2.2.2.2.2.2.2.2.1).2.2.2.2.2.2.2.2.2.1.mono hV_sub_H).congr
          fun z hz => by simp [localRec_argSafe, hw, hz]
      · exact continuousOn_const.congr fun z _ => by simp [localRec_argSafe, hw]
    have hhg : ∀ w z, z ∈ points (hCap 2) → localRec_Gsafe Ψ e j w (localRec_Fsafe Ψ e j w z) = z := fun w z hz => by
      unfold localRec_Gsafe localRec_Fsafe; split_ifs with hw
      · exact (localRec_F_conformal_of_preconnected Ψ j hw.2.2.2.2.2.2.2.2.2.2.2.1).2.2.2.2.2.2.2.1 z (hV_sub_H hz)
      · exact hfb_gf z
    have hGm : ∀ z, Measurable fun w => localRec_Gsafe Ψ e j w z := fun z =>
      Measurable.ite hB_m (hG_m z) measurable_const
    have hdom : ∀ z, MeasurableSet {w | z ∈ localRec_Fsafe Ψ e j w '' points (hCap 2)} := fun z => by
      have hdyad := isDyadicHitMeasurable_localRec_Kpre Ψ hΨ_m j
      have hKs_dyad : Restart.IsDyadicHitMeasurable (localRec_Ksafe Ψ j) := fun n k_idx => by
        have heq : {w | (Restart.dyadicSquare n k_idx ∩ localRec_Ksafe Ψ j w).Nonempty} =
            {w | IsPreconnected (localRec_Kpre Ψ j w ∪ Restart.lowerHalf)} ∩
            {w | (Restart.dyadicSquare n k_idx ∩ localRec_Kpre Ψ j w).Nonempty} := by
          ext w; by_cases hp' : IsPreconnected (localRec_Kpre Ψ j w ∪ Restart.lowerHalf) <;> simp [localRec_Ksafe, hp']
        rw [heq]; exact hprec_m.inter (hdyad n k_idx)
      have hKs_comp : ∀ w, IsCompact (localRec_Ksafe Ψ j w) := fun w => by
        unfold localRec_Ksafe; split_ifs; exact localRec_Kpre_isCompact Ψ j w; exact isCompact_empty
      let ζ_z := rotMobiusDiskToH j.D (pythUnit j.u) z
      have hmem_D : MeasurableSet {w | ζ_z ∈ H \ Restart.fillH (localRec_Ksafe Ψ j w)} := by
        have heq : {w | ζ_z ∈ H \ Restart.fillH (localRec_Ksafe Ψ j w)} =
            ⋃ n : ℕ, {w | ζ_z ∈ H \ Restart.fillH (Restart.coverOf n (Restart.dyadicIdx n (localRec_Ksafe Ψ j w)))} := by
          ext w; simp only [mem_setOf_eq, mem_iUnion, ← Restart.dyadicCover_eq_coverOf]
          constructor
          · intro hz
            have hnot : ζ_z ∉ ⋂ n, Restart.fillH (Restart.dyadicCover n (localRec_Ksafe Ψ j w)) := by
              rw [Restart.iInter_fillH_dyadicCover (hKs_comp w)]; exact hz.2
            obtain ⟨n, hn⟩ := not_forall.1 (fun hall => hnot (mem_iInter.2 hall))
            exact ⟨n, hz.1, hn⟩
          · rintro ⟨n, h1, h2⟩; exact ⟨h1, fun hm => h2 (Restart.fillH_subset_fillH_dyadicCover n hm)⟩
        rw [heq]
        exact MeasurableSet.iUnion fun n =>
          Restart.measurableSet_comp_dyadicIdx hKs_dyad (fun w => (hKs_comp w).isBounded) n
            fun S => ζ_z ∈ H \ Restart.fillH (Restart.coverOf n S)
      have heq : {w | z ∈ localRec_Fsafe Ψ e j w '' points (hCap 2)} =
          (localRec_Bobs Ψ e j ∩ {w | z ∈ j.D.ball} ∩ {w | ζ_z ∈ H \ Restart.fillH (localRec_Ksafe Ψ j w)} ∩
            (fun w => localRec_G Ψ j w z) ⁻¹' points (hCap 2)) ∪
          ((localRec_Bobs Ψ e j)ᶜ ∩ {w | z ∈ localRec_Ffb j '' points (hCap 2)}) := by
        ext w; simp only [mem_setOf_eq, mem_union, mem_inter_iff, mem_compl_iff, mem_preimage]
        by_cases hw : w ∈ localRec_Bobs Ψ e j
        · simp only [localRec_Fsafe, if_pos hw, hw, true_and, not_true_eq_false, false_and, or_false]
          have hconf := localRec_F_conformal_of_preconnected Ψ j hw.2.2.2.2.2.2.2.2.2.2.2.1
          have hKs_eq : localRec_Ksafe Ψ j w = localRec_Kpre Ψ j w := if_pos hw.2.2.2.2.2.2.2.2.2.2.2.1
          constructor
          · rintro ⟨u, hu, rfl⟩
            have hball : localRec_F Ψ j w u ∈ j.D.ball := hconf.2.2.2.2.2.2.1 (hV_sub_H hu)
            have hne : localRec_ζInv Ψ j w u ≠ -Complex.I := fun h0 => by
              have := (hconf.2.1 u (hV_sub_H hu)).1.1; change 0 < (localRec_ζInv Ψ j w u).im at this; rw [h0] at this; simp at this
            have hζ_eq : rotMobiusDiskToH j.D (pythUnit j.u) (localRec_F Ψ j w u) = localRec_ζInv Ψ j w u :=
              rotMobiusDiskToH_rotMobiusHToDisk j.hDv (norm_pythUnit j.u) hne
            refine ⟨⟨hball, ?_⟩, ?_⟩
            · rw [hKs_eq, hζ_eq]; exact (hconf.2.1 u (hV_sub_H hu)).1
            · rw [hconf.2.2.2.2.2.2.2.1 u (hV_sub_H hu)]; exact hu
          · rintro ⟨⟨hball, hζD⟩, hGu⟩
            refine ⟨localRec_G Ψ j w z, hGu, ?_⟩
            have hGuH : localRec_G Ψ j w z ∈ H := hV_sub_H hGu
            have hζD' : ζ_z ∈ H \ Restart.fillH (localRec_Kpre Ψ j w) := by rwa [hKs_eq] at hζD
            have hmap_eq : (j.q_scale : ℂ) * localRec_G Ψ j w z + (localRec_xTip Ψ j w : ℂ) =
                ConformalImage.mapOut (Restart.fillH (localRec_Kpre Ψ j w)) ζ_z := by
              unfold localRec_G localRec_mapK
              simp only [hKs_eq, indicator_of_mem hζD']
              rw [mul_div_cancel₀ _ (Complex.ofReal_ne_zero.2 j.hq_scale.ne'), sub_add_cancel]
            have hζ_inv_eq : localRec_ζInv Ψ j w (localRec_G Ψ j w z) = ζ_z :=
              (ConformalImage.isMapOut_mapOut hconf.1).1.2.injOn
                (hconf.2.1 _ hGuH).1 hζD' ((hconf.2.1 _ hGuH).2.trans hmap_eq)
            unfold localRec_F; rw [hζ_inv_eq]
            have hz_ne : z ≠ rotPole j.D (pythUnit j.u) := fun h0 => by
              have h1 := Metric.mem_ball.1 hball
              rw [h0, dist_eq_norm, rotPole, add_sub_cancel_left, norm_mul,
                Complex.norm_real, Real.norm_of_nonneg j.hDv.1.le, norm_pythUnit j.u, mul_one] at h1
              exact lt_irrefl _ h1
            exact rotMobiusHToDisk_rotMobiusDiskToH j.hDv (norm_pythUnit j.u) hz_ne
        · simp [localRec_Fsafe, hw]
      rw [heq]
      exact (((hB_m.inter (MeasurableSet.const _)).inter hmem_D).inter ((hG_m z) (hCap 2).isOpen.measurableSet)).union
        (hB_m.compl.inter (MeasurableSet.const _))
    have hbm : Measurable fun q : Fld p.obsWin × ℂ => -(chi k) * localRec_argSafe Ψ e j q.1 q.2 := by
      refine measurable_const.mul ?_
      have heq : (fun q : Fld p.obsWin × ℂ => localRec_argSafe Ψ e j q.1 q.2) =
          (localRec_Bobs Ψ e j ×ˢ points (hCap 2)).indicator
            (fun q => limUnder atTop fun m => localRec_arg Ψ j q.1 (gridPt m q.2)) := by
        funext ⟨w, z⟩
        by_cases hmem : w ∈ localRec_Bobs Ψ e j ∧ z ∈ points (hCap 2)
        · simp only [localRec_argSafe, if_pos hmem, indicator_of_mem (show (w, z) ∈ _ from hmem)]
          have hcont := (localRec_F_conformal_of_preconnected Ψ j hmem.1.2.2.2.2.2.2.2.2.2.2.2.1).2.2.2.2.2.2.2.2.2.1
          exact ((hcont.continuousAt (N1_1.isOpen_H.mem_nhds hmem.2.1)).tendsto.comp (tendsto_gridPt z)).limUnder_eq.symm
        · simp only [localRec_argSafe, if_neg hmem, indicator_of_notMem (show (w, z) ∉ _ from hmem)]
      rw [heq]
      refine Measurable.indicator ?_ (hB_m.prod (hCap 2).isOpen.measurableSet)
      exact (StronglyMeasurable.limUnder fun m =>
        (measurable_of_countable_range_comp ((measurable_gridPt m).comp measurable_snd)
          (countable_range_gridPt m) (fun q _ => (harg_m q).comp measurable_fst)).stronglyMeasurable).measurable
    have hpa := N4_6FieldRandom.measurable_pullAdd_family hhd hhi hhm hhb hhg hdom hGm hbm
    have hsh : Measurable (fun w : Fld p.obsWin => shift w (g.β * chi k)) :=
      LQGMetric.measurable_distOn_iff.2 fun φ =>
        (LQGMetric.measurable_distOn_iff.1 measurable_id φ).add measurable_const
    exact hpa.comp (measurable_id.prodMk hsh)
  exact h1.prodMk h2

/-- On `w ∈ localRec_Bobs Ψ e j`, whenever `(localRec_Robs Ψ j w).valid e a b`, `localRec_segObs`
agrees identically with `((localRec_Robs Ψ j w).segment b, coordField ...)`! -/
theorem localRec_segObs_eq (j : LocalRecSpec p) {w : Fld p.obsWin}
    (hw : w ∈ localRec_Bobs Ψ e j)
    (hval : (localRec_Robs Ψ j w).valid e (boundaryPassage k g.α (Ψ w).1) (boundaryPassage k g.β (Ψ w).2)) :
    MapsTo (localRec_Robs Ψ j w).chart.f (points (hCap 2)) (points p.obsWin) ∧
    (localRec_Robs Ψ j w).incoming ∈ unitInterval ∧
    (localRec_Robs Ψ j w).finish ∈ unitInterval ∧
    localRec_segObs Ψ e k j w =
      ((localRec_Robs Ψ j w).segment (boundaryPassage k g.β (Ψ w).2),
       coordField (hCap 2) (localRec_Robs Ψ j w).chart.f (localRec_Robs Ψ j w).arg (chi k) (shift w (g.β * chi k))) := by
  have hconf := localRec_F_conformal_of_preconnected Ψ j hw.2.2.2.2.2.2.2.2.2.2.2.1
  have hmaps : MapsTo (localRec_Robs Ψ j w).chart.f (points (hCap 2)) (points p.obsWin) := fun z hz => by
    change localRec_Fext Ψ j w z ∈ points p.obsWin
    rw [localRec_Fext, if_pos hz.1]
    exact j.hD_sub (Metric.ball_subset_closedBall (hconf.2.2.2.2.2.2.1 hz.1))
  have hinc : (localRec_Robs Ψ j w).incoming ∈ unitInterval :=
    ⟨j.hq_inc.1.le.trans hw.1.le, hw.2.1.le⟩
  have hfin : (localRec_Robs Ψ j w).finish ∈ unitInterval :=
    ⟨hinc.1.trans hw.2.2.2.2.2.2.1.le, hw.2.2.2.2.2.2.2.1.le⟩
  refine ⟨hmaps, hinc, hfin, Prod.ext ?_ ?_⟩
  · -- Component 1: `localRec_segCurve Ψ e j w = (localRec_Robs Ψ j w).segment b`!
    let V := (localRec_Robs Ψ j w).chart
    let b := boundaryPassage k g.β (Ψ w).2
    obtain ⟨_, _, _, hb_ga, hinc_oo, ⟨x, y, hreal, _⟩, _, _, _, hb_in, hb_fin⟩ := hval
    obtain ⟨hVr, hVc, hVi, _, _, _, _, _, _, _, _⟩ := hreal
    -- On `V.f '' closure (halfDisk 2)`, `localRec_invExt Ψ j w` equals `V.inv` and is continuous!
    have hK_comp : IsCompact (closure (halfDisk 2)) :=
      (Metric.isBounded_ball.subset inter_subset_right).isCompact_closure
    haveI : CompactSpace (closure (halfDisk 2)) := isCompact_iff_compactSpace.1 hK_comp
    let eV : closure (halfDisk 2) ≃ₜ V.f '' closure (halfDisk 2) :=
      Continuous.homeoOfEquivCompactToT2
        (f := Equiv.ofBijective (fun z : closure (halfDisk 2) =>
          (⟨V.f z.1, ⟨z.1, z.2, rfl⟩⟩ : V.f '' closure (halfDisk 2)))
          ⟨fun z₁ z₂ h => Subtype.ext (hVi z₁.2 z₂.2 (congrArg Subtype.val h)),
           fun ⟨_, z, hz, rfl⟩ => ⟨⟨z, hz⟩, rfl⟩⟩)
        ((continuousOn_iff_continuous_domRestrict.1 hVc).codRestrict _)
    have hinv_eq : ∀ u ∈ closure (halfDisk 2), localRec_invExt Ψ j w (V.f u) = u ∧ V.inv (V.f u) = u := fun u hu => by
      have hVi_u : V.inv (V.f u) = u := by
        have hex : ∃ z, z ∈ closure (halfDisk 2) ∧ V.f z = V.f u := ⟨u, hu, rfl⟩
        have hspec := Classical.epsilon_spec hex
        exact hVi hspec.1 hu hspec.2
      refine ⟨?_, hVi_u⟩
      have hex_m : ∀ m : ℕ, ∃ idx : ℕ, denseHPt idx ∈ halfDisk 2 ∧ ‖localRec_F Ψ j w (denseHPt idx) - V.f u‖ < 1 / ((m : ℝ) + 1) := fun m => by
        obtain ⟨δ, hδ, hδ_sub⟩ := Metric.continuousWithinAt_iff.1 (hVc u hu) (1 / ((m : ℝ) + 1)) (by positivity)
        -- Since `u ∈ closure (halfDisk 2)`, there is `z₀ ∈ halfDisk 2` with `dist z₀ u < δ / 2`,
        -- and since `halfDisk 2` is open and `denseHPt` is dense in `H`, there is `idx` with `denseHPt idx ∈ halfDisk 2` and `dist (denseHPt idx) u < δ`!
        obtain ⟨z₀, hz₀_ball, hz₀_hd⟩ := Metric.mem_closure_iff.1 hu (δ / 2) (by positivity)
        obtain ⟨ε, hε, hε_sub⟩ := Metric.isOpen_iff.1 (hCap 2).isOpen z₀ hz₀_hd
        obtain ⟨idx, hidx⟩ := dense_range_denseHPt z₀ hz₀_hd.1 (min (δ / 2) ε) (lt_min (by positivity) hε)
        have hidx_dist : dist (denseHPt idx) z₀ < min (δ / 2) ε := by rwa [dist_eq_norm]
        have hidx_hd : denseHPt idx ∈ halfDisk 2 := hε_sub (hidx_dist.trans_le (min_le_right _ _))
        have hidx_u : dist (denseHPt idx) u < δ :=
          (dist_triangle _ z₀ _).trans_lt (add_lt_add (hidx_dist.trans_le (min_le_left _ _)) (by rw [dist_comm]; exact hz₀_ball))
        refine ⟨idx, hidx_hd, ?_⟩
        rw [← dist_eq_norm, show localRec_F Ψ j w (denseHPt idx) = V.f (denseHPt idx) by simp [V, localRec_Robs, localRec_Fext, hidx_hd.1]]
        exact hδ_sub (subset_closure hidx_hd) hidx_u
      refine Tendsto.limUnder_eq ?_
      have hseq_V : Tendsto (fun m : ℕ => (⟨V.f (denseHPt (Nat.find (hex_m m))),
          ⟨denseHPt (Nat.find (hex_m m)), subset_closure (Nat.find_spec (hex_m m)).1, rfl⟩⟩ : V.f '' closure (halfDisk 2)))
          atTop (𝓝 ⟨V.f u, ⟨u, hu, rfl⟩⟩) := by
        rw [tendsto_subtype_rng, Metric.tendsto_atTop]
        intro ε hε
        obtain ⟨M, hM⟩ := exists_nat_gt (1 / ε)
        refine ⟨M, fun m hm => ?_⟩
        have hhd := (Nat.find_spec (hex_m m)).1
        rw [dist_eq_norm, show V.f (denseHPt (Nat.find (hex_m m))) = localRec_F Ψ j w (denseHPt (Nat.find (hex_m m))) by
          simp [V, localRec_Robs, localRec_Fext, hhd.1]]
        exact (Nat.find_spec (hex_m m)).2.trans (by
          have h1 : 1 / ε < (m : ℝ) + 1 := hM.trans_le (by exact_mod_cast (hm.trans (Nat.le_succ m)))
          exact (div_lt_iff₀ (by positivity : (0 : ℝ) < (m : ℝ) + 1)).2 ((div_lt_iff₀ hε).1 h1 |>.trans_eq (mul_comm _ _)))
      have hlim := (continuous_subtype_val.comp eV.symm.continuous).tendsto _ |>.comp hseq_V
      have heq_u : (eV.symm ⟨V.f u, ⟨u, hu, rfl⟩⟩).1 = u := by
        change (eV.symm (eV ⟨u, hu⟩)).1 = u; rw [eV.symm_apply_apply]
      rw [heq_u] at hlim
      refine hlim.congr fun m => ?_
      rw [dif_pos (hex_m m)]
      change (eV.symm (eV ⟨denseHPt (Nat.find (hex_m m)), subset_closure (Nat.find_spec (hex_m m)).1⟩)).1 = _
      rw [eV.symm_apply_apply]
    -- On `t ∈ unitInterval`, `b.pos (t_rec + t * (t_fin - t_rec)) ∈ V.f '' closure (halfDisk 2)`!
    let τ_fn : ℝ → ℝ := fun t => localRec_tRec Ψ j w + t * (localRec_tFin Ψ j w - localRec_tRec Ψ j w)
    have hτ_mem : ∀ t ∈ unitInterval, b.pos (τ_fn t) ∈ V.f '' closure (halfDisk 2) := fun t ht => by
      have hsub1 : closure H ∩ Metric.ball 0 1 ⊆ closure (halfDisk 2) := fun z hz => by
        rw [Metric.mem_closure_iff]; intro ε hε
        obtain ⟨z₀, hz₀, hz₀H⟩ := Metric.mem_closure_iff.1 hz.1 (min ε (1 - ‖z‖)) (lt_min hε (by simpa [Metric.mem_ball, dist_zero_right] using hz.2 |> sub_pos.2))
        refine ⟨z₀, ⟨hz₀H, Metric.mem_ball.2 (by
          rw [dist_zero_right]; calc ‖z₀‖ ≤ ‖z‖ + dist z₀ z := by simpa [dist_eq_norm] using norm_le_norm_add_norm_sub' z₀ z
            _ < ‖z‖ + (1 - ‖z‖) := add_lt_add_left (by rw [dist_comm]; exact hz₀.trans_le (min_le_right _ _)) _
            _ < 2 := by norm_num)⟩, hz₀.trans_le (min_le_left _ _)⟩
      have hsub2 : closure H ∩ circle ⊆ closure (halfDisk 2) := fun z hz => by
        rw [Metric.mem_closure_iff]; intro ε hε
        obtain ⟨z₀, hz₀, hz₀H⟩ := Metric.mem_closure_iff.1 hz.1 (min ε 1) (lt_min hε one_pos)
        refine ⟨z₀, ⟨hz₀H, Metric.mem_ball.2 (by
          rw [dist_zero_right]; calc ‖z₀‖ ≤ ‖z‖ + dist z₀ z := by simpa [dist_eq_norm] using norm_le_norm_add_norm_sub' z₀ z
            _ < 1 + 1 := add_lt_add_of_le_of_lt (by simpa [circle, Metric.mem_sphere, dist_zero_right] using hz.2 |> le_of_eq)
                (by rw [dist_comm]; exact hz₀.trans_le (min_le_right _ _))
            _ = 2 := by norm_num)⟩, hz₀.trans_le (min_le_left _ _)⟩
      rcases eq_or_lt_of_le ht.2 with rfl | ht1
      · have hτ1 : τ_fn 1 = localRec_tFin Ψ j w := by simp [τ_fn]
        rw [hτ1]; exact image_mono hsub2 hb_fin
      · have hτ_in : τ_fn t ∈ Ico (localRec_tRec Ψ j w) (localRec_tFin Ψ j w) :=
          ⟨by nlinarith [ht.1, hw.2.2.2.2.2.2.1], by nlinarith [ht1, hw.2.2.2.2.2.2.1]⟩
        exact image_mono hsub1 (hb_in _ hτ_in)
    -- `b.pos ∘ τ_fn` is continuous on `unitInterval` (since `b.pos = value ∘ (Ψ w).2.run` and `(Ψ w).2.run` avoids `pole` on `Icc t_rec t_fin`!)
    have hb_cont : ContinuousOn (fun t => b.pos (τ_fn t)) unitInterval := by
      have hne_pole : ∀ t ∈ unitInterval, (Ψ w).2.run (τ_fn t) ≠ pole := fun t ht hp => by
        obtain ⟨u, hu, heq⟩ := hτ_mem t ht
        have h0 : b.pos (τ_fn t) = 0 := by simp [b, boundaryPassage, hp]
        -- Since `V.f '' closure (halfDisk 2) ⊆ H`, `0 ∉ V.f '' closure (halfDisk 2)`!
        have hH : V.f u ∈ H := hval.2.2.2.2.2.2.1 hu
        rw [heq, h0] at hH; simp [H] at hH
      have hτ_cont : Continuous τ_fn := by unfold τ_fn; fun_prop
      intro t ht
      have hval_c : ContinuousAt value ((Ψ w).2.run (τ_fn t)) := by
        obtain ⟨z, hz⟩ : ∃ z : ℂ, (Ψ w).2.run (τ_fn t) = OnePoint.coe z := by
          cases h : (Ψ w).2.run (τ_fn t) with
          | infty => exact (hne_pole t ht h).elim
          | coe z => exact ⟨z, rfl⟩
        rw [hz]; exact SphereRiemann.continuousAt_value z
      exact (hval_c.comp ((N17_2Window.continuous_run (Ψ w).2).comp hτ_cont).continuousAt).continuousWithinAt
    have hg_cont : ContinuousOn (fun t => localRec_invExt Ψ j w (b.pos (τ_fn t))) unitInterval := by
      have hcont_eV : ContinuousOn (fun t => (eV.symm ⟨b.pos (τ_fn t), hτ_mem t (by assumption)⟩).1) unitInterval := by
        rw [continuousOn_iff_continuous_domRestrict]
        exact continuous_subtype_val.comp (eV.symm.continuous.comp
          ((continuousOn_iff_continuous_domRestrict.1 hb_cont).codRestrict fun t => hτ_mem t.1 t.2))
      refine hcont_eV.congr fun t ht => ?_
      obtain ⟨u, hu, heq⟩ := hτ_mem t ht
      rw [← heq, (hinv_eq u hu).1]
      change u = (eV.symm (eV ⟨u, hu⟩)).1; rw [eV.symm_apply_apply]
    have hlim := tendsto_ofRaw_pwLinC_of_continuousOn hg_cont
    unfold localRec_segCurve; rw [if_pos hw, hlim.limUnder_eq]
    let rawSeg : RawCurve := ⟨fun u : unitInterval => pt (localRec_invExt Ψ j w (b.pos (τ_fn u.1))),
      OnePoint.continuous_coe.comp (continuousOn_iff_continuous_restrict.1 hg_cont)⟩
    have h1 : Curve.ofFun (fun t => pt (localRec_invExt Ψ j w (b.pos (τ_fn t)))) = Curve.ofRaw rawSeg :=
      N1_2.ofFun_eq_ofRaw (fun _ => rfl)
    have h2 : (localRec_Robs Ψ j w).segment b = Curve.ofRaw rawSeg := by
      unfold RecordCap.segment
      refine N1_2.ofFun_eq_ofRaw fun u => ?_
      obtain ⟨v, hv, heq⟩ := hτ_mem u.1 u.2
      change pt (localRec_invExt Ψ j w (b.pos (τ_fn u.1))) = pt (V.inv (b.pos (τ_fn u.1)))
      rw [← heq, (hinv_eq v hv).1, (hinv_eq v hv).2]
    exact h1.trans h2.symm
  · -- Component 2: `coordField` agrees identically on `points (hCap 2)`!
    unfold coordField
    refine N4_6FieldRead.pullAdd_congr_on (shift w (g.β * chi k)) (fun z hz => ?_) (fun z hz => ?_)
    · simp [localRec_Fsafe, hw, localRec_Robs, localRec_Fext, hz.1]
    · simp [localRec_argSafe, hw, hz, localRec_Robs]

end ConcreteLocalRec

end IGBlueprint.Lib.N27_4
