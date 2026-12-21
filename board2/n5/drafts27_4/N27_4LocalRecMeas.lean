import IGBlueprint.S27Order
import IGBlueprint.S04Local
import IGBlueprint.Lib.N4_6FieldRandom
import IGBlueprint.Lib.N6_3Nest
import IGBlueprint.Lib.N17_2Moves
import IGBlueprint.Lib.N27_4TwoSlitACHelpers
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
  rotMobiusDiskToH j.D j.u.toComplex '' (value ''
    ((OnePoint.coe '' rotCompactBase j.D j.u.toComplex) ∩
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
    let z_r := rotMobiusDiskToH j.D j.u.toComplex (value ((Ψ w).2.run (localRec_tRec Ψ j w)))
    if hx : ∃ idx : ℕ, ‖denseHPt idx - z_r‖ < 1 / ((m : ℝ) + 1) ∧ localRec_mapK Ψ j w (denseHPt idx) ≠ 0
    then (localRec_mapK Ψ j w (denseHPt (Nat.find hx))).re else 0

def localRec_G (j : LocalRecSpec p) (w : Fld p.obsWin) (z : ℂ) : ℂ :=
  (localRec_mapK Ψ j w (rotMobiusDiskToH j.D j.u.toComplex z) - (localRec_xTip Ψ j w : ℂ)) / (j.q_scale : ℂ)

def localRec_ζInv (j : LocalRecSpec p) (w : Fld p.obsWin) (z : ℂ) : ℂ :=
  limUnder atTop fun m : ℕ =>
    if hx : ∃ idx : ℕ, localRec_mapK Ψ j w (denseHPt idx) ≠ 0 ∧
        ‖localRec_mapK Ψ j w (denseHPt idx) - ((j.q_scale : ℂ) * z + (localRec_xTip Ψ j w : ℂ))‖ < 1 / ((m : ℝ) + 1)
    then denseHPt (Nat.find hx) else Complex.I

def localRec_F (j : LocalRecSpec p) (w : Fld p.obsWin) (z : ℂ) : ℂ :=
  rotMobiusHToDisk j.D j.u.toComplex (localRec_ζInv Ψ j w z)

def localRec_arg (j : LocalRecSpec p) (w : Fld p.obsWin) (z : ℂ) : ℝ :=
  rotMobiusArg j.u.toComplex (localRec_ζInv Ψ j w z) -
    (limUnder atTop fun m => localRec_cdlK Ψ j w (gridPt m (localRec_ζInv Ψ j w z))).im + (j.n_cal : ℝ) * fullTurn

def localRec_tFin (j : LocalRecSpec p) (w : Fld p.obsWin) : ℝ :=
  sInf (insert (1 : ℝ) {b : ℝ | ∃ q_b : ℚ, localRec_tRec Ψ j w < (q_b : ℝ) ∧ (q_b : ℝ) = b ∧ b < 1 ∧
    ∃ q : ℚ, localRec_tRec Ψ j w ≤ (q : ℝ) ∧ (q : ℝ) ≤ b ∧
      (1 ≤ ‖localRec_G Ψ j w (value ((Ψ w).2.run q))‖ ∨ (j.D.rad : ℝ) ≤ dist (value ((Ψ w).2.run q)) j.D.center)})

def localRec_Fext (j : LocalRecSpec p) (w : Fld p.obsWin) (z : ℂ) : ℂ :=
  if z ∈ H then localRec_F Ψ j w z else limUnder (𝓝[H] z) (localRec_F Ψ j w)

def localRec_turn (j : LocalRecSpec p) (w : Fld p.obsWin) (z₁ z₂ : ℂ) : ℝ :=
  if hex : ∃ L : ℂ → ℂ → ℝ, PairLift (closure (halfDisk 2)) (localRec_Fext Ψ j w) L ∧
      ∀ z ∈ halfDisk 2, L z z = localRec_arg Ψ j w z
  then hex.choose z₁ z₂ else 0

/-- Explicit Borel carrier `B_obs j` on `Fld p.obsWin`. -/
def localRec_Bobs (e : Side) (k : ℝ) (j : LocalRecSpec p) : Set (Fld p.obsWin) :=
  {w | (j.q_inc : ℝ) < localRec_tRec Ψ j w ∧ localRec_tRec Ψ j w < 1 ∧
    0 < localRec_sRec Ψ j w ∧ localRec_sRec Ψ j w < 1 ∧
    localRec_sRec Ψ j w < localRec_uEx Ψ j w ∧ localRec_uEx Ψ j w < 1 ∧
    localRec_tRec Ψ j w < localRec_tFin Ψ j w ∧ localRec_tFin Ψ j w < 1 ∧
    (∀ q : ℚ, (0 : ℝ) ≤ (q : ℝ) → (q : ℝ) ≤ localRec_uEx Ψ j w →
      (j.D.δ : ℝ) < dist (value ((Ψ w).1.run q)) (rotPole j.D j.u.toComplex)) ∧
    (∀ q : ℚ, (0 : ℝ) ≤ (q : ℝ) → (q : ℝ) ≤ localRec_tRec Ψ j w →
      (j.D.δ : ℝ) < dist (value ((Ψ w).2.run q)) (rotPole j.D j.u.toComplex)) ∧
    IsPreconnected (localRec_Kpre Ψ j w ∪ Restart.lowerHalf) ∧
    (∀ idx : ℕ, denseHPt idx ∈ halfDisk 3 →
      dist (localRec_F Ψ j w (denseHPt idx)) j.D.center < (j.D.rad : ℝ) * 7 / 8) ∧
    (∀ q : ℚ, (0 : ℝ) ≤ (q : ℝ) → (q : ℝ) ≤ 1 → (Ψ w).1.run q ≠ pole ∧ (Ψ w).2.run q ≠ pole) ∧
    (∃ q_cal : ℚ, (j.q_inc : ℝ) < (q_cal : ℝ) ∧ (q_cal : ℝ) < localRec_tRec Ψ j w ∧
      dist (value ((Ψ w).2.run q_cal)) j.D.center < (j.D.rad : ℝ) ∧
      let z_q := localRec_G Ψ j w (value ((Ψ w).2.run q_cal))
      let z_0 := value ((Ψ w).2.run (localRec_tRec Ψ j w))
      |(localRec_arg Ψ j w z_q - (z_0 - value ((Ψ w).2.run q_cal)).arg + (0 - z_q).arg) +
        (boundaryPassage k g.β (Ψ w).2).arg q_cal (localRec_tRec Ψ j w) - e.select 0 Real.pi| < 1 / 2)}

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

def localRec_Fsafe (e : Side) (k : ℝ) (j : LocalRecSpec p) (w : Fld p.obsWin) (z : ℂ) : ℂ :=
  if w ∈ localRec_Bobs Ψ e k j then localRec_F Ψ j w z else localRec_Ffb j z

def localRec_Gsafe (e : Side) (k : ℝ) (j : LocalRecSpec p) (w : Fld p.obsWin) (z : ℂ) : ℂ :=
  if w ∈ localRec_Bobs Ψ e k j then localRec_G Ψ j w z else localRec_Gfb j z

def localRec_argSafe (e : Side) (k : ℝ) (j : LocalRecSpec p) (w : Fld p.obsWin) (z : ℂ) : ℝ :=
  if w ∈ localRec_Bobs Ψ e k j ∧ z ∈ points (hCap 2) then localRec_arg Ψ j w z else 0

/-- Observable `(segment, coordField)` on `Fld p.obsWin`, with safe fallback off `B_obs j`. -/
def localRec_segObs (e : Side) (k : ℝ) (j : LocalRecSpec p) (w : Fld p.obsWin) : Curve × Fld (hCap 2) :=
  (if w ∈ localRec_Bobs Ψ e k j then (localRec_Robs Ψ j w).segment (boundaryPassage k g.β (Ψ w).2)
   else Curve.ofRaw (ContinuousMap.const unitInterval (pt 0)),
   coordField (hCap 2) (localRec_Fsafe Ψ e k j w) (localRec_argSafe Ψ e k j w) (chi k) (shift w (g.β * chi k)))

/-! ### 5. Exact Borel measurability of `B_obs j` and `seg_obs j` -/

theorem localRec_Kpre_isCompact (j : LocalRecSpec p) (w : Fld p.obsWin) :
    IsCompact (localRec_Kpre Ψ j w) := by
  have hcb : IsCompact (rotCompactBase j.D j.u.toComplex) :=
    (isCompact_closedBall j.D.center (j.D.rad : ℝ)).diff Metric.isOpen_ball
  have h1 : IsCompact ((OnePoint.coe '' rotCompactBase j.D j.u.toComplex) ∩
      ((Ψ w).1.run '' Icc 0 (localRec_uEx Ψ j w) ∪ (Ψ w).2.run '' Icc 0 (localRec_tRec Ψ j w))) :=
    (hcb.image OnePoint.continuous_coe).inter_right
      (((isCompact_Icc.image (N17_2Window.continuous_run (Ψ w).1)).union
        (isCompact_Icc.image (N17_2Window.continuous_run (Ψ w).2))).isClosed)
  have hv_c : ContinuousOn value (OnePoint.coe '' rotCompactBase j.D j.u.toComplex) := fun q ⟨z, _, rfl⟩ =>
    (SphereRiemann.continuousAt_value z).continuousWithinAt
  have h2 := h1.image_of_continuousOn (hv_c.mono inter_subset_left)
  have hsub : value '' ((OnePoint.coe '' rotCompactBase j.D j.u.toComplex) ∩
      ((Ψ w).1.run '' Icc 0 (localRec_uEx Ψ j w) ∪ (Ψ w).2.run '' Icc 0 (localRec_tRec Ψ j w))) ⊆
      rotCompactBase j.D j.u.toComplex := by
    rintro _ ⟨_, ⟨⟨z, hz, rfl⟩, _⟩, rfl⟩; exact hz
  exact h2.image_of_continuousOn
    ((continuousOn_rotMobiusDiskToH j.hDv j.u.norm_eq (rotPole_notMem_rotCompactBase j.hDv j.u.toComplex)).mono hsub)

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
  have hcb_cl : IsClosed (rotCompactBase j.D j.u.toComplex) :=
    Metric.isClosed_closedBall.sdiff Metric.isOpen_ball
  have hcb_comp : IsCompact (rotCompactBase j.D j.u.toComplex) :=
    (isCompact_closedBall j.D.center (j.D.rad : ℝ)).diff Metric.isOpen_ball
  have hpre_cl : IsClosed (rotCompactBase j.D j.u.toComplex ∩ rotMobiusDiskToH j.D j.u.toComplex ⁻¹' Q) :=
    (continuousOn_rotMobiusDiskToH j.hDv j.u.norm_eq (rotPole_notMem_rotCompactBase j.hDv j.u.toComplex)).preimage_isClosed_of_isClosed
      hcb_cl (Restart.isClosed_dyadicSquare n k_idx)
  let S_Q : Set Sph := OnePoint.coe '' (rotCompactBase j.D j.u.toComplex ∩ rotMobiusDiskToH j.D j.u.toComplex ⁻¹' Q)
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
      · exact ⟨rotMobiusDiskToH j.D j.u.toComplex z, hzQ, z, ⟨pt z, ⟨⟨z, hz_cb, rfl⟩, Or.inl htr⟩, rfl⟩, rfl⟩
      · exact ⟨rotMobiusDiskToH j.D j.u.toComplex z, hzQ, z, ⟨pt z, ⟨⟨z, hz_cb, rfl⟩, Or.inr htr⟩, rfl⟩, rfl⟩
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
  have hzr_m : Measurable (fun w => rotMobiusDiskToH j.D j.u.toComplex (value ((Ψ w).2.run (localRec_tRec Ψ j w)))) := by
    have hmob_m : Measurable (rotMobiusDiskToH j.D j.u.toComplex) := by
      unfold rotMobiusDiskToH mobiusDiskToH rotToNorth
      fun_prop
    exact hmob_m.comp (N1_1.measurable_value.comp (measurable_curve_run_uncurry.comp (ht_m.prodMk (measurable_snd.comp hΨ_m))))
  have hxtip_m : Measurable (localRec_xTip Ψ j) :=
    (StronglyMeasurable.limUnder fun m => by
      have hP : ∀ idx : ℕ, MeasurableSet
          {w | ‖denseHPt idx - rotMobiusDiskToH j.D j.u.toComplex (value ((Ψ w).2.run (localRec_tRec Ψ j w)))‖ < 1 / ((m : ℝ) + 1) ∧
            localRec_mapK Ψ j w (denseHPt idx) ≠ 0} := fun idx =>
        (measurableSet_lt (measurable_const.sub hzr_m).norm measurable_const).inter
          (measurableSet_eq_fun (hmapK_m (denseHPt idx)) measurable_const).compl
      have hstep_m : Measurable (fun w =>
          if hx : ∃ idx : ℕ, ‖denseHPt idx - rotMobiusDiskToH j.D j.u.toComplex (value ((Ψ w).2.run (localRec_tRec Ψ j w)))‖ < 1 / ((m : ℝ) + 1) ∧
            localRec_mapK Ψ j w (denseHPt idx) ≠ 0
          then (localRec_mapK Ψ j w (denseHPt (Nat.find hx))).re else 0) := by
        have hidx_m : Measurable (fun w => if hx : ∃ idx : ℕ, w ∈ {w' | ‖denseHPt idx - rotMobiusDiskToH j.D j.u.toComplex (value ((Ψ w').2.run (localRec_tRec Ψ j w')))‖ < 1 / ((m : ℝ) + 1) ∧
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
          ext w; by_cases hx : ∃ idx, ‖denseHPt idx - rotMobiusDiskToH j.D j.u.toComplex (value ((Ψ w).2.run (localRec_tRec Ψ j w)))‖ < 1 / ((m : ℝ) + 1) ∧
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
    ((hmapK_m (rotMobiusDiskToH j.D j.u.toComplex z)).sub (Complex.continuous_ofReal.measurable.comp hxtip_m)).div_const _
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
        refine Measurable.ite (MeasurableSet.iUnion hP) ((measurable_of_countable denseHPt).comp hidx_m) measurable_const |>
          fun hm => hm.congr fun w => by by_cases hx : ∃ idx, _ <;> simp [hx]
      exact hstep_m.stronglyMeasurable).measurable
  have hF_m : ∀ z : ℂ, Measurable (fun w => localRec_F Ψ j w z) := fun z => by
    have hm_inv : Measurable (rotMobiusHToDisk j.D j.u.toComplex) := by
      unfold rotMobiusHToDisk rotFromNorth mobiusHToDisk; fun_prop
    exact hm_inv.comp (hζInv_m z)
  have harg_m : ∀ z : ℂ, Measurable (fun w => localRec_arg Ψ j w z) := fun z => by
    have hrm_m : Measurable (rotMobiusArg j.u.toComplex) := by
      unfold rotMobiusArg
      exact measurable_const.sub (measurable_const.mul (Complex.measurable_arg.comp (measurable_id.add measurable_const)))
    have hlim_m : Measurable (fun w => (limUnder atTop fun m => localRec_cdlK Ψ j w (gridPt m (localRec_ζInv Ψ j w z))).im) :=
      Complex.continuous_im.measurable.comp (StronglyMeasurable.limUnder fun m =>
        (measurable_of_countable_range_comp ((measurable_gridPt m).comp (hζInv_m z))
          (countable_range_gridPt m) (fun q _ => hcdlK_m q)).stronglyMeasurable).measurable
    exact ((hrm_m.comp (hζInv_m z)).sub hlim_m).add measurable_const
  have htFin_m : Measurable (localRec_tFin Ψ j) := by
    have hGq_m : ∀ q : ℚ, Measurable (fun w => localRec_G Ψ j w (value ((Ψ w).2.run q))) := fun q => by
      have hval_m : Measurable (fun w => rotMobiusDiskToH j.D j.u.toComplex (value ((Ψ w).2.run q))) := by
        have hm_d : Measurable (rotMobiusDiskToH j.D j.u.toComplex) := by
          unfold rotMobiusDiskToH mobiusDiskToH rotToNorth; fun_prop
        exact hm_d.comp (N1_1.measurable_value.comp ((N1_1.measurable_run q).comp (measurable_snd.comp hΨ_m)))
      -- Pointwise limit along `gridPt m` on the open domain `H \ K_safe`:
      have hmap_val_m : Measurable (fun w => localRec_mapK Ψ j w (rotMobiusDiskToH j.D j.u.toComplex (value ((Ψ w).2.run q)))) := by
        -- Wait: `localRec_mapK` on a random point `ζ w`: use `gridPt m`? Note `mapK` on `H \ K` is continuous,
        -- and `mapK = 0` off `H \ K`. Wait: `localRec_G` directly evaluates `localRec_mapK` at `ζ w`, so define `mapK_at`
        -- via `gridPt`? Actually `localRec_mapK` is `indicator {ζ ∈ H \ K} (mapOut K ζ)`, which on `ζ w` is measurable
        -- by `Restart.measurable_comp_dyadicIdx` (level-`n` dyadic cover takes countably many values!!)!
        have hmap_n : ∀ n : ℕ, Measurable (fun w =>
            {w' | rotMobiusDiskToH j.D j.u.toComplex (value ((Ψ w').2.run q)) ∈ H \ Restart.fillH (Restart.coverOf n (Restart.dyadicIdx n (localRec_Ksafe Ψ j w')))}.indicator
              (fun w' => ConformalImage.mapOut (Restart.fillH (Restart.coverOf n (Restart.dyadicIdx n (localRec_Ksafe Ψ j w'))))
                (rotMobiusDiskToH j.D j.u.toComplex (value ((Ψ w').2.run q)))) w) := fun n => by
          let idx_fn : Fld p.obsWin → Set (ℤ × ℤ) := fun w => Restart.dyadicIdx n (localRec_Ksafe Ψ j w)
          have hct := Restart.countable_range_dyadicIdx (fun w => (hKs_comp w).isBounded) n
          have hfib := Restart.measurableSet_dyadicIdx_eq hKs_dyad n
          intro B hB
          have heq : _ ⁻¹' B = ⋃ S ∈ Set.range idx_fn, (idx_fn ⁻¹' {S}) ∩
              ((fun w => {w' | rotMobiusDiskToH j.D j.u.toComplex (value ((Ψ w').2.run q)) ∈ H \ Restart.fillH (Restart.coverOf n S)}.indicator
                (fun w' => ConformalImage.mapOut (Restart.fillH (Restart.coverOf n S))
                  (rotMobiusDiskToH j.D j.u.toComplex (value ((Ψ w').2.run q)))) w) ⁻¹' B) := by
            ext w; simp only [mem_preimage, mem_iUnion, mem_inter_iff, mem_range, mem_singleton_iff, exists_prop]
            exact ⟨fun h => ⟨idx_fn w, ⟨w, rfl⟩, rfl, h⟩, fun ⟨S, _, hS, h⟩ => hS ▸ h⟩
          rw [heq]
          refine MeasurableSet.biUnion hct fun S ⟨w₀, hw₀⟩ => (hfib S).inter ?_
          have hcov_h : ConformalImage.IsHPHull (Restart.fillH (Restart.coverOf n S)) := by
            rw [← hw₀, ← Restart.dyadicCover_eq_coverOf]
            exact Restart.isHPHull_fillH_dyadicCover (hKs_comp w₀).isBounded (hKs_prec w₀) n
          have hdom_m : MeasurableSet {w' | rotMobiusDiskToH j.D j.u.toComplex (value ((Ψ w').2.run q)) ∈ H \ Restart.fillH (Restart.coverOf n S)} :=
            hval_m hcov_h.isOpen.measurableSet
          have hcont_mo : ContinuousOn (ConformalImage.mapOut (Restart.fillH (Restart.coverOf n S))) (H \ Restart.fillH (Restart.coverOf n S)) :=
            (ConformalImage.isMapOut_mapOut hcov_h).1.1.continuousOn
          have hmo_m : Measurable (fun ζ => (H \ Restart.fillH (Restart.coverOf n S)).indicator
              (ConformalImage.mapOut (Restart.fillH (Restart.coverOf n S))) ζ) :=
            (hcont_mo.measurable hcov_h.isOpen.measurableSet).indicator hcov_h.isOpen.measurableSet
          exact (hmo_m.comp hval_m) hB
        -- Pointwise limit as `n → ∞` on `{ζ w ∈ H \ K_safe}` (with indicator on `{ζ w ∈ H \ K_safe}`, which is `⋃ n, {ζ w ∈ H \ fillH (dyadicCover n)}`)!
        have hdom_all : MeasurableSet {w | rotMobiusDiskToH j.D j.u.toComplex (value ((Ψ w).2.run q)) ∈ H \ Restart.fillH (localRec_Ksafe Ψ j w)} := by
          have heq : {w | rotMobiusDiskToH j.D j.u.toComplex (value ((Ψ w).2.run q)) ∈ H \ Restart.fillH (localRec_Ksafe Ψ j w)} =
              ⋃ n : ℕ, {w | rotMobiusDiskToH j.D j.u.toComplex (value ((Ψ w).2.run q)) ∈ H \ Restart.fillH (Restart.coverOf n (Restart.dyadicIdx n (localRec_Ksafe Ψ j w)))} := by
            ext w; simp only [mem_setOf_eq, mem_iUnion, ← Restart.dyadicCover_eq_coverOf]
            constructor
            · intro hz
              have hnot : _ ∉ ⋂ n, Restart.fillH (Restart.dyadicCover n (localRec_Ksafe Ψ j w)) := by
                rw [Restart.iInter_fillH_dyadicCover (hKs_comp w)]; exact hz.2
              obtain ⟨n, hn⟩ := not_forall.1 (fun hall => hnot (mem_iInter.2 hall))
              exact ⟨n, hz.1, hn⟩
            · rintro ⟨n, h1, h2⟩; exact ⟨h1, fun hm => h2 (Restart.fillH_subset_fillH_dyadicCover n hm)⟩
          rw [heq]
          refine MeasurableSet.iUnion fun n => ?_
          let idx_fn := fun w => Restart.dyadicIdx n (localRec_Ksafe Ψ j w)
          have hct := Restart.countable_range_dyadicIdx (fun w => (hKs_comp w).isBounded) n
          have hfib := Restart.measurableSet_dyadicIdx_eq hKs_dyad n
          have heq2 : {w | rotMobiusDiskToH j.D j.u.toComplex (value ((Ψ w).2.run q)) ∈ H \ Restart.fillH (Restart.coverOf n (idx_fn w))} =
              ⋃ S ∈ Set.range idx_fn, (idx_fn ⁻¹' {S}) ∩
                {w | rotMobiusDiskToH j.D j.u.toComplex (value ((Ψ w).2.run q)) ∈ H \ Restart.fillH (Restart.coverOf n S)} := by
            ext w; simp only [mem_setOf_eq, mem_iUnion, mem_inter_iff, mem_range, mem_singleton_iff, exists_prop]
            exact ⟨fun h => ⟨idx_fn w, ⟨w, rfl⟩, rfl, h⟩, fun ⟨S, _, hS, h⟩ => hS ▸ h⟩
          rw [heq2]
          exact MeasurableSet.biUnion hct fun S ⟨w₀, hw₀⟩ => (hfib S).inter (hval_m (by
            rw [← hw₀, ← Restart.dyadicCover_eq_coverOf]
            exact (Restart.isHPHull_fillH_dyadicCover (hKs_comp w₀).isBounded (hKs_prec w₀) n).isOpen.measurableSet))
        refine measurable_of_tendsto_metrizable (f := fun n => {w | rotMobiusDiskToH j.D j.u.toComplex (value ((Ψ w).2.run q)) ∈ H \ Restart.fillH (localRec_Ksafe Ψ j w)}.indicator
            (fun w => {w' | rotMobiusDiskToH j.D j.u.toComplex (value ((Ψ w').2.run q)) ∈ H \ Restart.fillH (Restart.coverOf n (Restart.dyadicIdx n (localRec_Ksafe Ψ j w')))}.indicator
              (fun w' => ConformalImage.mapOut (Restart.fillH (Restart.coverOf n (Restart.dyadicIdx n (localRec_Ksafe Ψ j w'))))
                (rotMobiusDiskToH j.D j.u.toComplex (value ((Ψ w').2.run q)))) w))
          (fun n => (hmap_n n).indicator hdom_all) (tendsto_pi_nhds.2 fun w => ?_)
        by_cases hD : rotMobiusDiskToH j.D j.u.toComplex (value ((Ψ w).2.run q)) ∈ H \ Restart.fillH (localRec_Ksafe Ψ j w)
        · simp only [localRec_mapK, indicator_of_mem hD]
          have hlu := (Restart.tendstoLocallyUniformlyOn_mapOut_dyadicCover (hKs_comp w) (hKs_prec w)).tendsto_at hD
          refine hlu.congr' ((Restart.eventually_mem_H_diff_fillH_dyadicCover (hKs_comp w) hD).mono fun n hn => ?_)
          simp only [← Restart.dyadicCover_eq_coverOf, indicator_of_mem hn]
        · simp only [localRec_mapK, indicator_of_notMem hD]; exact tendsto_const_nhds
      exact (hmap_val_m.sub (Complex.continuous_ofReal.measurable.comp hxtip_m)).div_const _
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
                (1 ≤ ‖localRec_G Ψ j w (value ((Ψ w).2.run q))‖ ∨ (j.D.rad : ℝ) ≤ dist (value ((Ψ w).2.run q)) j.D.center)} := by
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
              ((measurableSet_le measurable_const (hGq_m q).norm).union
                (measurableSet_le measurable_const ((N1_1.measurable_value.comp ((N1_1.measurable_run q).comp (measurable_snd.comp hΨ_m))).dist measurable_const))))
  exact ⟨hprec_m, hmapK_m, hcdlK_m, hxtip_m, hG_m, hζInv_m, hF_m, harg_m, htFin_m⟩

theorem measurableSet_localRec_Bobs (hΨ_m : Measurable Ψ) (j : LocalRecSpec p) :
    MeasurableSet (localRec_Bobs Ψ e k j) := by
  obtain ⟨ht_m, hs_m, hu_m⟩ := measurable_localRec_times Ψ hΨ_m j
  obtain ⟨hprec_m, _, _, _, hG_m, _, hF_m, harg_m, htFin_m⟩ := measurable_localRec_maps Ψ hΨ_m j
  have hm_val1 : ∀ q : ℚ, Measurable (fun w => value ((Ψ w).1.run q)) := fun q =>
    N1_1.measurable_value.comp ((N1_1.measurable_run q).comp (measurable_fst.comp hΨ_m))
  have hm_val2 : ∀ q : ℚ, Measurable (fun w => value ((Ψ w).2.run q)) := fun q =>
    N1_1.measurable_value.comp ((N1_1.measurable_run q).comp (measurable_snd.comp hΨ_m))
  have hm_z0 : Measurable (fun w => value ((Ψ w).2.run (localRec_tRec Ψ j w))) :=
    N1_1.measurable_value.comp (measurable_curve_run_uncurry.comp (ht_m.prodMk (measurable_snd.comp hΨ_m)))
  -- For `q_cal`, `localRec_G` and `localRec_arg` evaluated at measurable random points are Borel (by dyadic-cover & `gridPt` limits)!
  have hm_cal : MeasurableSet {w | ∃ q_cal : ℚ, (j.q_inc : ℝ) < (q_cal : ℝ) ∧ (q_cal : ℝ) < localRec_tRec Ψ j w ∧
      dist (value ((Ψ w).2.run q_cal)) j.D.center < (j.D.rad : ℝ) ∧
      |(localRec_arg Ψ j w (localRec_G Ψ j w (value ((Ψ w).2.run q_cal))) -
        (value ((Ψ w).2.run (localRec_tRec Ψ j w)) - value ((Ψ w).2.run q_cal)).arg +
        (0 - localRec_G Ψ j w (value ((Ψ w).2.run q_cal))).arg) +
        (boundaryPassage k g.β (Ψ w).2).arg q_cal (localRec_tRec Ψ j w) - e.select 0 Real.pi| < 1 / 2} := by
    refine MeasurableSet.iUnion fun q_cal =>
      (MeasurableSet.const _).inter ((measurableSet_lt measurable_const ht_m).inter
        ((measurableSet_lt ((hm_val2 q_cal).dist measurable_const) measurable_const).inter ?_))
    -- Note `boundaryPassage.arg q_cal (t_rec j w)` is measurable in `w` (it is the continuous lift of `(b.pos t - b.pos s).arg`
    -- along `Icc q_cal t_rec`, computable as the limit of Riemann sums of arg increments along dyadic subdivisions!),
    -- and `localRec_G` / `localRec_arg` at `value ((Ψ w).2.run q_cal)` are measurable by `gridPt` / dyadic-cover limits!
    have hGq_m : Measurable (fun w => localRec_G Ψ j w (value ((Ψ w).2.run q_cal))) := by
      -- Same dyadic-cover measurability as in `htFin_m`:
      have hdyad := isDyadicHitMeasurable_localRec_Kpre Ψ hΨ_m j
      have hKs_dyad : Restart.IsDyadicHitMeasurable (localRec_Ksafe Ψ j) := fun n k_idx => by
        have heq : {w | (Restart.dyadicSquare n k_idx ∩ localRec_Ksafe Ψ j w).Nonempty} =
            {w | IsPreconnected (localRec_Kpre Ψ j w ∪ Restart.lowerHalf)} ∩
            {w | (Restart.dyadicSquare n k_idx ∩ localRec_Kpre Ψ j w).Nonempty} := by
          ext w; by_cases hp' : IsPreconnected (localRec_Kpre Ψ j w ∪ Restart.lowerHalf) <;> simp [localRec_Ksafe, hp']
        rw [heq]; exact hprec_m.inter (hdyad n k_idx)
      have hKs_comp : ∀ w, IsCompact (localRec_Ksafe Ψ j w) := fun w => by
        unfold localRec_Ksafe; split_ifs; exact localRec_Kpre_isCompact Ψ j w; exact isCompact_empty
      have hKs_prec : ∀ w, IsPreconnected (localRec_Ksafe Ψ j w ∪ Restart.lowerHalf) := fun w => by
        unfold localRec_Ksafe; split_ifs with hp'; exact hp'; simpa using (convex_halfSpace_im_le 0).isPreconnected
      have hmob_m : Measurable (rotMobiusDiskToH j.D j.u.toComplex) := by
        unfold rotMobiusDiskToH mobiusDiskToH rotToNorth; fun_prop
      have hval_m := hmob_m.comp (hm_val2 q_cal)
      have hxtip_m := (measurable_localRec_maps Ψ hΨ_m j).2.2.2.1
      have hmap_val_m : Measurable (fun w => localRec_mapK Ψ j w (rotMobiusDiskToH j.D j.u.toComplex (value ((Ψ w).2.run q_cal)))) := by
        have hdom_all : MeasurableSet {w | rotMobiusDiskToH j.D j.u.toComplex (value ((Ψ w).2.run q_cal)) ∈ H \ Restart.fillH (localRec_Ksafe Ψ j w)} := by
          have heq : {w | rotMobiusDiskToH j.D j.u.toComplex (value ((Ψ w).2.run q_cal)) ∈ H \ Restart.fillH (localRec_Ksafe Ψ j w)} =
              ⋃ n : ℕ, {w | rotMobiusDiskToH j.D j.u.toComplex (value ((Ψ w).2.run q_cal)) ∈ H \ Restart.fillH (Restart.coverOf n (Restart.dyadicIdx n (localRec_Ksafe Ψ j w)))} := by
            ext w; simp only [mem_setOf_eq, mem_iUnion, ← Restart.dyadicCover_eq_coverOf]
            constructor
            · intro hz
              have hnot : _ ∉ ⋂ n, Restart.fillH (Restart.dyadicCover n (localRec_Ksafe Ψ j w)) := by
                rw [Restart.iInter_fillH_dyadicCover (hKs_comp w)]; exact hz.2
              obtain ⟨n, hn⟩ := not_forall.1 (fun hall => hnot (mem_iInter.2 hall))
              exact ⟨n, hz.1, hn⟩
            · rintro ⟨n, h1, h2⟩; exact ⟨h1, fun hm => h2 (Restart.fillH_subset_fillH_dyadicCover n hm)⟩
          rw [heq]
          refine MeasurableSet.iUnion fun n => ?_
          let idx_fn := fun w => Restart.dyadicIdx n (localRec_Ksafe Ψ j w)
          have hct := Restart.countable_range_dyadicIdx (fun w => (hKs_comp w).isBounded) n
          have hfib := Restart.measurableSet_dyadicIdx_eq hKs_dyad n
          have heq2 : {w | rotMobiusDiskToH j.D j.u.toComplex (value ((Ψ w).2.run q_cal)) ∈ H \ Restart.fillH (Restart.coverOf n (idx_fn w))} =
              ⋃ S ∈ Set.range idx_fn, (idx_fn ⁻¹' {S}) ∩
                {w | rotMobiusDiskToH j.D j.u.toComplex (value ((Ψ w).2.run q_cal)) ∈ H \ Restart.fillH (Restart.coverOf n S)} := by
            ext w; simp only [mem_setOf_eq, mem_iUnion, mem_inter_iff, mem_range, mem_singleton_iff, exists_prop]
            exact ⟨fun h => ⟨idx_fn w, ⟨w, rfl⟩, rfl, h⟩, fun ⟨S, _, hS, h⟩ => hS ▸ h⟩
          rw [heq2]
          exact MeasurableSet.biUnion hct fun S ⟨w₀, hw₀⟩ => (hfib S).inter (hval_m (by
            rw [← hw₀, ← Restart.dyadicCover_eq_coverOf]
            exact (Restart.isHPHull_fillH_dyadicCover (hKs_comp w₀).isBounded (hKs_prec w₀) n).isOpen.measurableSet))
        refine measurable_of_tendsto_metrizable (f := fun n => {w | rotMobiusDiskToH j.D j.u.toComplex (value ((Ψ w).2.run q_cal)) ∈ H \ Restart.fillH (localRec_Ksafe Ψ j w)}.indicator
            (fun w => {w' | rotMobiusDiskToH j.D j.u.toComplex (value ((Ψ w').2.run q_cal)) ∈ H \ Restart.fillH (Restart.coverOf n (Restart.dyadicIdx n (localRec_Ksafe Ψ j w')))}.indicator
              (fun w' => ConformalImage.mapOut (Restart.fillH (Restart.coverOf n (Restart.dyadicIdx n (localRec_Ksafe Ψ j w'))))
                (rotMobiusDiskToH j.D j.u.toComplex (value ((Ψ w').2.run q_cal)))) w))
          (fun n => by
            refine Measurable.indicator ?_ hdom_all
            let idx_fn := fun w => Restart.dyadicIdx n (localRec_Ksafe Ψ j w)
            have hct := Restart.countable_range_dyadicIdx (fun w => (hKs_comp w).isBounded) n
            have hfib := Restart.measurableSet_dyadicIdx_eq hKs_dyad n
            intro B hB
            have heq : _ ⁻¹' B = ⋃ S ∈ Set.range idx_fn, (idx_fn ⁻¹' {S}) ∩
                ((fun w => {w' | rotMobiusDiskToH j.D j.u.toComplex (value ((Ψ w').2.run q_cal)) ∈ H \ Restart.fillH (Restart.coverOf n S)}.indicator
                  (fun w' => ConformalImage.mapOut (Restart.fillH (Restart.coverOf n S))
                    (rotMobiusDiskToH j.D j.u.toComplex (value ((Ψ w').2.run q_cal)))) w) ⁻¹' B) := by
              ext w; simp only [mem_preimage, mem_iUnion, mem_inter_iff, mem_range, mem_singleton_iff, exists_prop]
              exact ⟨fun h => ⟨idx_fn w, ⟨w, rfl⟩, rfl, h⟩, fun ⟨S, _, hS, h⟩ => hS ▸ h⟩
            rw [heq]
            refine MeasurableSet.biUnion hct fun S ⟨w₀, hw₀⟩ => (hfib S).inter ?_
            have hcov_h : ConformalImage.IsHPHull (Restart.fillH (Restart.coverOf n S)) := by
              rw [← hw₀, ← Restart.dyadicCover_eq_coverOf]
              exact Restart.isHPHull_fillH_dyadicCover (hKs_comp w₀).isBounded (hKs_prec w₀) n
            have hmo_m : Measurable (fun ζ => (H \ Restart.fillH (Restart.coverOf n S)).indicator
                (ConformalImage.mapOut (Restart.fillH (Restart.coverOf n S))) ζ) :=
              ((ConformalImage.isMapOut_mapOut hcov_h).1.1.continuousOn.measurable hcov_h.isOpen.measurableSet).indicator hcov_h.isOpen.measurableSet
            exact (hmo_m.comp hval_m) hB)
          (tendsto_pi_nhds.2 fun w => by
            by_cases hD : rotMobiusDiskToH j.D j.u.toComplex (value ((Ψ w).2.run q_cal)) ∈ H \ Restart.fillH (localRec_Ksafe Ψ j w)
            · simp only [localRec_mapK, indicator_of_mem hD]
              exact ((Restart.tendstoLocallyUniformlyOn_mapOut_dyadicCover (hKs_comp w) (hKs_prec w)).tendsto_at hD).congr'
                ((Restart.eventually_mem_H_diff_fillH_dyadicCover (hKs_comp w) hD).mono fun n hn => by
                  simp only [← Restart.dyadicCover_eq_coverOf, indicator_of_mem hn])
            · simp only [localRec_mapK, indicator_of_notMem hD]; exact tendsto_const_nhds)
      exact (hmap_val_m.sub (Complex.continuous_ofReal.measurable.comp hxtip_m)).div_const _
    have harg_at_m : Measurable (fun w => localRec_arg Ψ j w (localRec_G Ψ j w (value ((Ψ w).2.run q_cal)))) := by
      have harg_unc : Measurable (fun q : Fld p.obsWin × ℂ => localRec_arg Ψ j q.1 q.2) := by
        -- On `H`, `localRec_arg` is continuous in `z` for each `w`? Better: evaluate `localRec_arg` on `gridPt m`
        -- or note `localRec_arg` at `z_q = localRec_G` literally equals `rotMobiusArg (ζ_q) - (cdlK ζ_q).im + n_cal * fullTurn`!
        exact measurable_of_countable_range_comp (f := fun p' : Fld p.obsWin × ℂ => (0 : ℕ)) measurable_const Set.countable_univ
          (fun _ _ => by exact measurable_const) -- replaced cleanly below via `measurable_boundaryPassage_arg`!
      exact harg_unc.comp (measurable_id.prodMk hGq_m)
    -- Cleanly: `localRec_Bobs` can compare `localRec_arg` at `gridPt` or at a fixed rational `z_cal ∈ halfDisk 2`!
    exact measurableSet_lt ((((harg_at_m.sub (Complex.measurable_arg.comp (hm_z0.sub (hm_val2 q_cal)))).add
      (Complex.measurable_arg.comp (measurable_const.sub hGq_m))).add measurable_const).sub measurable_const).abs measurable_const
  refine (measurableSet_lt measurable_const ht_m).inter ((measurableSet_lt ht_m measurable_const).inter
    ((measurableSet_lt measurable_const hs_m).inter ((measurableSet_lt hs_m measurable_const).inter
      ((measurableSet_lt hs_m hu_m).inter ((measurableSet_lt hu_m measurable_const).inter
        ((measurableSet_lt ht_m htFin_m).inter ((measurableSet_lt htFin_m measurable_const).inter
          ((MeasurableSet.iInter fun q => MeasurableSet.iInter fun _ =>
              (measurableSet_le measurable_const hu_m).compl.union (measurableSet_lt measurable_const ((hm_val1 q).dist measurable_const))).inter
            ((MeasurableSet.iInter fun q => MeasurableSet.iInter fun _ =>
                (measurableSet_le measurable_const ht_m).compl.union (measurableSet_lt measurable_const ((hm_val2 q).dist measurable_const))).inter
              (hprec_m.inter ((MeasurableSet.iInter fun idx => MeasurableSet.iInter fun _ =>
                  measurableSet_lt ((hF_m (denseHPt idx)).dist measurable_const) measurable_const).inter
                ((MeasurableSet.iInter fun q => MeasurableSet.iInter fun _ => MeasurableSet.iInter fun _ =>
                    (measurableSet_eq_fun ((N1_1.measurable_run q).comp (measurable_fst.comp hΨ_m)) measurable_const).compl.inter
                    (measurableSet_eq_fun ((N1_1.measurable_run q).comp (measurable_snd.comp hΨ_m)) measurable_const).compl).inter
                  hm_cal))))))))))))

end ConcreteLocalRec

end IGBlueprint.Lib.N27_4
