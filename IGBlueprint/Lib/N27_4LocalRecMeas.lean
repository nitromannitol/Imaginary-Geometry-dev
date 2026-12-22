import IGBlueprint.Lib.N27_4_CurveDecoder
import IGBlueprint.Lib.N27_4_CapBasics
import IGBlueprint.S27OrderData
import IGBlueprint.S04Local
import IGBlueprint.Lib.N1_2Mark
import IGBlueprint.Lib.N4_5X
import IGBlueprint.Lib.N4_6FieldRandom
import IGBlueprint.Lib.N4_6PullCongr
import IGBlueprint.Lib.N6_3Nest
import IGBlueprint.Lib.N17_2Moves
import IGBlueprint.Lib.N29_1Secants
import IGBlueprint.Lib.N27_4LocalRef
import IGBlueprint.Lib.N27_4RefPair
import IGBlueprint.Lib.N27_4_DiskAtlas
import IGBlueprint.Lib.N27_4_NestSpec
import InteractingSLE.Foundations.Loewner.HullKernel
import IGBlueprint.S05
import IGBlueprint.Lib.N4_1Pull
import IGBlueprint.Lib.N4_1Seg
import IGBlueprint.Lib.N4_1PairedSealedGeometry
import IGBlueprint.Lib.N4_1LaunchFilledCap
import IGBlueprint.Lib.N15_6
import IGBlueprint.Lib.N29_3R
import IGBlueprint.Lib.N1_1Cond
import IGBlueprint.Lib.N5_3MarkedPasted
import IGBlueprint.Lib.N4_5ZN
import IGBlueprint.Lib.N4_5W
import IGBlueprint.Lib.N25_2GffLaw
import IGBlueprint.Lib.N25_2Pin
import IGBlueprint.Lib.N26_2Hvalue
import IGBlueprint.Lib.N42_1WordField
import IGBlueprint.Lib.N62_4WindowReflection
import QuantumZipper.Proofs.Complex.BasicsUnivalent
import QuantumZipper.Proofs.Zipper.FieldLawler3Refl
import InteractingSLE.Spec.Sobolev.ThinRange
import InteractingSLE.Spec.Sec7.SideHeightGeom
import IGBlueprint.Lib.N4_1ImageMapOutMeas
import IGBlueprint.Lib.N29_2ChartPullback
import IGBlueprint.S27Secant
import IGBlueprint.Lib.N21_2PullRestrict
import IGBlueprint.Lib.N27_2Sector
import IGBlueprint.Lib.N17_2Window
import IGBlueprint.Lib.N5_2P
import IGBlueprint.Lib.N4_3Rep
import IGBlueprint.Lib.N61_1F
import IGBlueprint.S25Bank
import InteractingSLE.Spec.Restart.ChartMeasRandom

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
  have h0 : ContinuousAt (fun w : ℂ => w + Complex.I) ζ := by fun_prop
  have h1 : ContinuousAt (fun w : ℂ => (w + Complex.I).arg) ζ :=
    ContinuousAt.comp (f := fun w : ℂ => w + Complex.I) (g := Complex.arg) (Complex.continuousAt_arg hsp) h0
  exact (continuousAt_const.sub (continuousAt_const.mul h1)).continuousWithinAt

theorem hasDerivAt_rotMobiusHToDisk {D : SepDisk} (hDv : D.valid) {u : ℂ} (hu : ‖u‖ = 1)
    {ζ : ℂ} (hζ : ζ ∈ H) :
    HasDerivAt (rotMobiusHToDisk D u) ((2 * (D.rad : ℝ) : ℂ) * (Complex.I * u) / (ζ + Complex.I) ^ 2) ζ := by
  have hne : ζ + Complex.I ≠ 0 := fun h0 => ne_neg_I_of_mem_H hζ (eq_neg_of_add_eq_zero_left h0)
  have hfn : rotMobiusHToDisk D u =
      fun w => D.center + ((D.rad : ℂ) * u) * ((w - Complex.I) / (w + Complex.I)) := by
    funext w
    simp only [rotMobiusHToDisk, rotFromNorth, mobiusHToDisk, add_sub_cancel_left, Complex.ofReal_ratCast]
    linear_combination (-((D.rad : ℂ) * u * ((w - Complex.I) / (w + Complex.I)))) * Complex.I_mul_I
  rw [hfn]
  have ha : HasDerivAt (fun w : ℂ => w - Complex.I) 1 ζ := (hasDerivAt_id ζ).sub_const Complex.I
  have hb : HasDerivAt (fun w : ℂ => w + Complex.I) 1 ζ := (hasDerivAt_id ζ).add_const Complex.I
  have hd_q : HasDerivAt (fun w => (w - Complex.I) / (w + Complex.I)) (2 * Complex.I / (ζ + Complex.I) ^ 2) ζ :=
    (ha.div hb hne).congr_deriv (by ring)
  exact ((hd_q.const_mul ((D.rad : ℂ) * u)).const_add D.center).congr_deriv (by
    simp only [Complex.ofReal_ratCast]
    ring)

theorem lift_rotMobiusHToDisk {D : SepDisk} (hDv : D.valid) {u : ℂ} (hu : ‖u‖ = 1) :
    Lift H (rotMobiusHToDisk D u) (rotMobiusArg u) := by
  refine ⟨continuousOn_rotMobiusArg u, fun ζ hζ => ?_⟩
  have hne_u : Complex.I * u ≠ 0 :=
    mul_ne_zero Complex.I_ne_zero (fun h0 => by rw [h0, norm_zero] at hu; norm_num at hu)
  have hne_z : ζ + Complex.I ≠ 0 := fun h0 => ne_neg_I_of_mem_H hζ (eq_neg_of_add_eq_zero_left h0)
  have hrad : (0 : ℝ) < 2 * (D.rad : ℝ) := by linarith [hDv.1]
  have h := N29_1.argOf_product (N29_1.argOf_product (argOf_ofReal_pos hrad) (argOf_arg hne_u))
    (argOf_inv_neg (N29_1.argOf_product (argOf_arg hne_z) (argOf_arg hne_z)))
  have e1 : rotMobiusArg u ζ = 0 + (Complex.I * u).arg +
      -((ζ + Complex.I).arg + (ζ + Complex.I).arg) := by
    unfold rotMobiusArg
    ring
  have e2 : (2 * (D.rad : ℝ) : ℂ) * (Complex.I * u) / (ζ + Complex.I) ^ 2 =
      ((2 * (D.rad : ℝ) : ℝ) : ℂ) * (Complex.I * u) * ((ζ + Complex.I) * (ζ + Complex.I))⁻¹ := by
    rw [div_eq_mul_inv, pow_two, Complex.ofReal_mul, Complex.ofReal_ofNat]
  rw [(hasDerivAt_rotMobiusHToDisk hDv hu hζ).deriv, e1, e2]
  exact h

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
        refine ⟨0, by simp, by simp [← hT_eq], ?_⟩
        rw [show ((0 : ℚ) : ℝ) = t by simp [ht0], Metric.infDist_zero_of_mem htS]; positivity
      · have hcont : Continuous (fun s : ℝ => Metric.infDist ((c ω).run s) S) :=
          (Metric.continuous_infDist_pt S).comp (N17_2Window.continuous_run (c ω))
        obtain ⟨δ, hδ, hδ_sub⟩ := Metric.continuousAt_iff.1 hcont.continuousAt (1 / ((m : ℝ) + 1)) (by positivity)
        obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show max 0 (t - δ / 2) < min (T ω) (t + δ / 2) from
          lt_min (max_lt hT_pos (by linarith [ht.2])) (max_lt (by linarith [ht.1]) (by linarith)))
        refine ⟨q, (le_max_left _ _).trans hq1.le, hq2.le.trans (min_le_left _ _), ?_⟩
        have hq1' : t - δ / 2 < (q : ℝ) := (le_max_right _ _).trans_lt hq1
        have hq2' : (q : ℝ) < t + δ / 2 := hq2.trans_le (min_le_right _ _)
        have hdist : dist (q : ℝ) t < δ := by
          rw [Real.dist_eq, abs_lt]
          constructor <;> linarith
        have hd : dist (Metric.infDist ((c ω).run q) S) (Metric.infDist ((c ω).run t) S) < 1 / ((m : ℝ) + 1) :=
          hδ_sub hdist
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

/-! ### 3b. Borel secant-argument lift and the curve decoder -/

/-- The fixed countable set of times read by the curve decoder. -/
def decodeTime : ℕ → unitInterval := exists_curve_decoder.choose

/-- The Borel decoder of a curve from its values at `decodeTime`. -/
def decodeCurve : (ℕ → Sph) → Curve := exists_curve_decoder.choose_spec.choose

theorem measurable_decodeCurve : Measurable decodeCurve :=
  exists_curve_decoder.choose_spec.choose_spec.1

theorem decodeCurve_eq (c : RawCurve) :
    decodeCurve (fun n => c (decodeTime n)) = Curve.ofRaw c :=
  exists_curve_decoder.choose_spec.choose_spec.2 c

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
        have hinv : ArgOf (-φ u₁) ((v t - v u₁)⁻¹) := argOf_inv_neg harg1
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

/-! ### 4. Concrete Borel local-disk observables (`B_obs`, `R_obs`, `seg_obs`) -/

section ConcreteLocalRec

variable {k δ_col : ℝ} {e : Side} {g : GatePair} {p : CorridorNestSpec g δ_col}
variable (Ψ : Fld p.obsWin → Curve × Curve)

/-- The rational times in `[0, 1]`. -/
abbrev UnitRat : Type := {r : ℚ // (0 : ℝ) ≤ (r : ℝ) ∧ (r : ℝ) ≤ 1}

instance : Nonempty UnitRat := ⟨⟨0, by simp⟩⟩

/-- Distance on `Sph` from `(Ψ w).2.run t` to `(Ψ w).1.trace`. The infimum is over the subtype:
an infimum over a false condition is `0` in `ℝ`. -/
def localRec_distA (w : Fld p.obsWin) (t : ℝ) : ℝ :=
  ⨅ r : UnitRat, IGBlueprint.sdist ((Ψ w).2.run t) ((Ψ w).1.run ((r.1 : ℚ) : ℝ))

theorem localRec_distA_le (w : Fld p.obsWin) (t : ℝ) {r : ℚ} (h0 : (0 : ℝ) ≤ (r : ℝ))
    (h1 : (r : ℝ) ≤ 1) :
    localRec_distA Ψ w t ≤ IGBlueprint.sdist ((Ψ w).2.run t) ((Ψ w).1.run r) :=
  ciInf_le ⟨0, by rintro _ ⟨r', rfl⟩; exact IGBlueprint.Lib.N1_2.sdist_nonneg _ _⟩
    (⟨r, h0, h1⟩ : UnitRat)

theorem exists_of_localRec_distA_lt {w : Fld p.obsWin} {t x : ℝ} (h : localRec_distA Ψ w t < x) :
    ∃ r : ℚ, (0 : ℝ) ≤ (r : ℝ) ∧ (r : ℝ) ≤ 1 ∧
      IGBlueprint.sdist ((Ψ w).2.run t) ((Ψ w).1.run r) < x := by
  obtain ⟨⟨r, h0, h1⟩, hr⟩ := exists_lt_of_ciInf_lt h
  exact ⟨r, h0, h1, hr⟩

/-- Near a contact of the two curves the distance to the receiver is small. -/
theorem eventually_localRec_distA_lt {w : Fld p.obsWin} {t s ε : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    (h : (Ψ w).2.run t = (Ψ w).1.run s) (hε : 0 < ε) :
    ∀ᶠ u in 𝓝 t, localRec_distA Ψ w u < ε := by
  have h1 : Continuous fun u : ℝ => IGBlueprint.sdist ((Ψ w).2.run u) ((Ψ w).1.run s) :=
    continuous_sdist_comp (N17_2Window.continuous_run (Ψ w).2) continuous_const
  have h2 : IGBlueprint.sdist ((Ψ w).2.run t) ((Ψ w).1.run s) < ε := by
    rw [h, CurveBorel.sdist_self]
    exact hε
  filter_upwards [h1.continuousAt.eventually_lt_const h2] with u hu
  have h3 : Continuous fun v : ℝ => IGBlueprint.sdist ((Ψ w).2.run u) ((Ψ w).1.run v) :=
    continuous_sdist_comp continuous_const (N17_2Window.continuous_run (Ψ w).1)
  obtain ⟨δ, hδ, hδ_sub⟩ := Metric.eventually_nhds_iff.1 (h3.continuousAt.eventually_lt_const hu)
  obtain ⟨r, hr1, hr2⟩ := exists_rat_btwn (show max 0 (s - δ) < min 1 (s + δ) from
    lt_min (max_lt zero_lt_one (by linarith [hs.2])) (max_lt (by linarith [hs.1]) (by linarith)))
  refine (localRec_distA_le Ψ w u ((le_max_left _ _).trans hr1.le)
    (hr2.le.trans (min_le_left _ _))).trans_lt (hδ_sub ?_)
  rw [Real.dist_eq, abs_lt]
  exact ⟨by linarith [(le_max_right (0 : ℝ) (s - δ)).trans_lt hr1],
    by linarith [hr2.trans_le (min_le_right (1 : ℝ) (s + δ))]⟩

/-- Pure rational-`sInf` first contact of `(Ψ w).2` with `(Ψ w).1.trace` after `j.q_inc`. -/
def localRec_tRec (j : LocalRecSpec p) (w : Fld p.obsWin) : ℝ :=
  sInf (insert (1 : ℝ) {b : ℝ | ∃ q_b : ℚ, (j.q_inc : ℝ) < (q_b : ℝ) ∧ (q_b : ℝ) = b ∧ b < 1 ∧
    ∀ m : ℕ, ∃ q : ℚ, (j.q_inc : ℝ) ≤ (q : ℝ) ∧ (q : ℝ) ≤ b ∧ localRec_distA Ψ w q < 1 / ((m : ℝ) + 1)})

/-- Pure rational-`sInf` matching time on `(Ψ w).1` for `(Ψ w).2.run (t_rec j w)`. -/
def localRec_sRec (j : LocalRecSpec p) (w : Fld p.obsWin) : ℝ :=
  sInf (insert (1 : ℝ) {b : ℝ | ∃ q_b : ℚ, (0 : ℝ) < (q_b : ℝ) ∧ (q_b : ℝ) = b ∧ b < 1 ∧
    ∀ m : ℕ, ∃ q : ℚ, (0 : ℝ) ≤ (q : ℝ) ∧ (q : ℝ) ≤ b ∧
      IGBlueprint.sdist ((Ψ w).1.run q) ((Ψ w).2.run (localRec_tRec Ψ j w)) < 1 / ((m : ℝ) + 1)})

/-- Pure rational-`sInf` first exit of `(Ψ w).1` from `j.D.ball` after `s_rec j w`. -/
def localRec_uEx (j : LocalRecSpec p) (w : Fld p.obsWin) : ℝ :=
  sInf (insert (1 : ℝ) {b : ℝ | ∃ q_b : ℚ, localRec_sRec Ψ j w < (q_b : ℝ) ∧ (q_b : ℝ) = b ∧ b < 1 ∧
    ∃ q : ℚ, localRec_sRec Ψ j w ≤ (q : ℝ) ∧ (q : ℝ) ≤ b ∧ (j.D.rad : ℝ) ≤ dist (value ((Ψ w).1.run q)) j.D.center})

/-- Unconditionally compact, dyadic-hit measurable local hull base inside `Hbar` via `rotMobiusDiskToH`.
The whole observed receiver blocks, so later returns of the receiver to the disk are not crossed. -/
def localRec_Kpre (j : LocalRecSpec p) (w : Fld p.obsWin) : Set ℂ :=
  rotMobiusDiskToH j.D (pythUnit j.u) '' (value ''
    ((pt '' rotCompactBase j.D (pythUnit j.u)) ∩
      ((Ψ w).1.run '' Icc 0 1 ∪ (Ψ w).2.run '' Icc 0 (localRec_tRec Ψ j w))))

def localRec_Ksafe (j : LocalRecSpec p) (w : Fld p.obsWin) : Set ℂ :=
  if IsPreconnected (localRec_Kpre Ψ j w ∪ Restart.lowerHalf) then localRec_Kpre Ψ j w else ∅

def localRec_mapK (j : LocalRecSpec p) (w : Fld p.obsWin) (ζ : ℂ) : ℂ :=
  {w' | ζ ∈ H \ InteractingSLE.fillH (localRec_Ksafe Ψ j w')}.indicator
    (fun w' => ConformalImage.mapOut (InteractingSLE.fillH (localRec_Ksafe Ψ j w')) ζ) w

def localRec_cdlK (j : LocalRecSpec p) (w : Fld p.obsWin) (ζ : ℂ) : ℂ :=
  {w' | ζ ∈ H \ InteractingSLE.fillH (localRec_Ksafe Ψ j w')}.indicator
    (fun w' => InteractingSLE.Restart.canonDerivLog (InteractingSLE.fillH (localRec_Ksafe Ψ j w')) ζ) w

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

/-- First time after `tRec` at which the incoming curve reaches the closed unit arc of the cap or leaves
the disk. The approximation index `m` detects a hit at an irrational time. -/
def localRec_tFin (j : LocalRecSpec p) (w : Fld p.obsWin) : ℝ :=
  sInf (insert (1 : ℝ) {b : ℝ | ∃ q_b : ℚ, localRec_tRec Ψ j w < (q_b : ℝ) ∧ (q_b : ℝ) = b ∧ b < 1 ∧
    ∀ m : ℕ, ∃ q : ℚ, localRec_tRec Ψ j w ≤ (q : ℝ) ∧ (q : ℝ) ≤ b ∧
      (1 - 1 / ((m : ℝ) + 1) < ‖localRec_invExt Ψ j w (value ((Ψ w).2.run q))‖ ∨ (j.D.rad : ℝ) ≤ dist (value ((Ψ w).2.run q)) j.D.center)})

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

/-- The segment of the incoming path read in the local chart, decoded from its values at the
countable set of times `decodeTime`. -/
def localRec_segCurve (e : Side) (j : LocalRecSpec p) (w : Fld p.obsWin) : Curve :=
  if w ∈ localRec_Bobs Ψ e j then
    decodeCurve fun n => pt (localRec_invExt Ψ j w (value ((Ψ w).2.run
      (localRec_tRec Ψ j w +
        (decodeTime n : ℝ) * (localRec_tFin Ψ j w - localRec_tRec Ψ j w)))))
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
  have h1 : IsCompact ((pt '' rotCompactBase j.D (pythUnit j.u)) ∩
      ((Ψ w).1.run '' Icc 0 1 ∪ (Ψ w).2.run '' Icc 0 (localRec_tRec Ψ j w))) :=
    (hcb.image OnePoint.continuous_coe).inter_right
      (((isCompact_Icc.image (N17_2Window.continuous_run (Ψ w).1)).union
        (isCompact_Icc.image (N17_2Window.continuous_run (Ψ w).2))).isClosed)
  have hv_c : ContinuousOn value (pt '' rotCompactBase j.D (pythUnit j.u)) := by
    rintro _ ⟨z, _, rfl⟩
    exact (SphereRiemann.continuousAt_value z).continuousWithinAt
  have h2 := h1.image_of_continuousOn (hv_c.mono inter_subset_left)
  have hsub : value '' ((pt '' rotCompactBase j.D (pythUnit j.u)) ∩
      ((Ψ w).1.run '' Icc 0 1 ∪ (Ψ w).2.run '' Icc 0 (localRec_tRec Ψ j w))) ⊆
      rotCompactBase j.D (pythUnit j.u) := by
    rintro _ ⟨_, ⟨⟨z, hz, rfl⟩, _⟩, rfl⟩; exact hz
  exact h2.image_of_continuousOn
    ((continuousOn_rotMobiusDiskToH j.hDv (norm_pythUnit j.u) (rotPole_notMem_rotCompactBase j.hDv (pythUnit j.u))).mono hsub)

theorem localRec_qInc_le_tRec (j : LocalRecSpec p) (w : Fld p.obsWin) :
    (j.q_inc : ℝ) ≤ localRec_tRec Ψ j w :=
  le_sInf_insert_one j.hq_inc.2.le (by rintro b ⟨q_b, hqb, rfl, _⟩; exact hqb.le)

theorem localRec_tRec_nonneg (j : LocalRecSpec p) (w : Fld p.obsWin) : 0 ≤ localRec_tRec Ψ j w :=
  j.hq_inc.1.le.trans (localRec_qInc_le_tRec Ψ j w)

theorem localRec_tRec_le_one (j : LocalRecSpec p) (w : Fld p.obsWin) : localRec_tRec Ψ j w ≤ 1 :=
  sInf_insert_one_le j.hq_inc.2.le (by rintro b ⟨q_b, hqb, rfl, _⟩; exact hqb.le)

theorem localRec_sRec_nonneg (j : LocalRecSpec p) (w : Fld p.obsWin) : 0 ≤ localRec_sRec Ψ j w :=
  le_sInf_insert_one zero_le_one (by rintro b ⟨q_b, hqb, rfl, _⟩; exact hqb.le)

theorem localRec_sRec_le_one (j : LocalRecSpec p) (w : Fld p.obsWin) : localRec_sRec Ψ j w ≤ 1 :=
  sInf_insert_one_le zero_le_one (by rintro b ⟨q_b, hqb, rfl, _⟩; exact hqb.le)

theorem localRec_sRec_le_uEx (j : LocalRecSpec p) (w : Fld p.obsWin) :
    localRec_sRec Ψ j w ≤ localRec_uEx Ψ j w :=
  le_sInf_insert_one (localRec_sRec_le_one Ψ j w) (by rintro b ⟨q_b, hqb, rfl, _⟩; exact hqb.le)

theorem localRec_uEx_nonneg (j : LocalRecSpec p) (w : Fld p.obsWin) : 0 ≤ localRec_uEx Ψ j w :=
  (localRec_sRec_nonneg Ψ j w).trans (localRec_sRec_le_uEx Ψ j w)

theorem measurable_localRec_times (hΨ_m : Measurable Ψ) (j : LocalRecSpec p) :
    Measurable (localRec_tRec Ψ j) ∧ Measurable (localRec_sRec Ψ j) ∧ Measurable (localRec_uEx Ψ j) := by
  have hrun1 : ∀ r : ℝ, Measurable fun w => (Ψ w).1.run r := fun r =>
    (N1_1.measurable_run r).comp (measurable_fst.comp hΨ_m)
  have hrun2 : ∀ r : ℝ, Measurable fun w => (Ψ w).2.run r := fun r =>
    (N1_1.measurable_run r).comp (measurable_snd.comp hΨ_m)
  have hda_m : ∀ q : ℚ, Measurable (fun w => localRec_distA Ψ w q) := fun q => by
    unfold localRec_distA
    exact Measurable.iInf fun r => measurable_sdist_comp (hrun2 q) (hrun1 ((r.1 : ℚ) : ℝ))
  have ht : Measurable (localRec_tRec Ψ j) := by
    refine measurable_sInf_insert_one (lo := fun _ => (j.q_inc : ℝ)) (fun _ => j.hq_inc.2.le) ?_ ?_ fun q => ?_
    · rintro w b ⟨q_b, hqb, rfl, _⟩
      exact hqb.le
    · rintro w b ⟨q_b, _, hq, _⟩
      exact ⟨q_b, hq⟩
    · exact mset_exists fun q_b => mset_and (MeasurableSet.const _) (mset_and (MeasurableSet.const _)
        (mset_and (MeasurableSet.const _) (mset_forall fun m => mset_exists fun q' =>
          mset_and (MeasurableSet.const _) (mset_and (MeasurableSet.const _)
            (measurableSet_lt (hda_m q') measurable_const)))))
  have hrun_t : Measurable (fun w => (Ψ w).2.run (localRec_tRec Ψ j w)) :=
    measurable_curve_run_uncurry.comp (ht.prodMk (measurable_snd.comp hΨ_m))
  have hs : Measurable (localRec_sRec Ψ j) := by
    refine measurable_sInf_insert_one (lo := fun _ => (0 : ℝ)) (fun _ => zero_le_one) ?_ ?_ fun q => ?_
    · rintro w b ⟨q_b, hqb, rfl, _⟩
      exact hqb.le
    · rintro w b ⟨q_b, _, hq, _⟩
      exact ⟨q_b, hq⟩
    · exact mset_exists fun q_b => mset_and (MeasurableSet.const _) (mset_and (MeasurableSet.const _)
        (mset_and (MeasurableSet.const _) (mset_forall fun m => mset_exists fun q' =>
          mset_and (MeasurableSet.const _) (mset_and (MeasurableSet.const _)
            (measurableSet_lt (measurable_sdist_comp (hrun1 q') hrun_t) measurable_const)))))
  have hu : Measurable (localRec_uEx Ψ j) := by
    refine measurable_sInf_insert_one (lo := localRec_sRec Ψ j) (localRec_sRec_le_one Ψ j) ?_ ?_ fun q => ?_
    · rintro w b ⟨q_b, hqb, rfl, _⟩
      exact hqb.le
    · rintro w b ⟨q_b, _, hq, _⟩
      exact ⟨q_b, hq⟩
    · exact mset_exists fun q_b => mset_and (measurableSet_lt hs measurable_const)
        (mset_and (MeasurableSet.const _) (mset_and (MeasurableSet.const _) (mset_exists fun q' =>
          mset_and (measurableSet_le hs measurable_const) (mset_and (MeasurableSet.const _)
            (measurableSet_le measurable_const
              ((N1_1.measurable_value.comp (hrun1 q')).dist measurable_const))))))
  exact ⟨ht, hs, hu⟩

theorem isDyadicHitMeasurable_localRec_Kpre (hΨ_m : Measurable Ψ) (j : LocalRecSpec p) :
    Restart.IsDyadicHitMeasurable (localRec_Kpre Ψ j) := fun n k_idx => by
  obtain ⟨ht_m, _, _⟩ := measurable_localRec_times Ψ hΨ_m j
  let Q := Restart.dyadicSquare n k_idx
  have hcb_cl : IsClosed (rotCompactBase j.D (pythUnit j.u)) :=
    Metric.isClosed_closedBall.sdiff Metric.isOpen_ball
  have hcb_comp : IsCompact (rotCompactBase j.D (pythUnit j.u)) :=
    (isCompact_closedBall j.D.center (j.D.rad : ℝ)).diff Metric.isOpen_ball
  have hpre_cl : IsClosed (rotCompactBase j.D (pythUnit j.u) ∩ rotMobiusDiskToH j.D (pythUnit j.u) ⁻¹' Q) :=
    (continuousOn_rotMobiusDiskToH j.hDv (norm_pythUnit j.u) (rotPole_notMem_rotCompactBase j.hDv (pythUnit j.u))).preimage_isClosed_of_isClosed
      hcb_cl (Restart.isClosed_dyadicSquare n k_idx)
  let S_Q : Set Sph := pt '' (rotCompactBase j.D (pythUnit j.u) ∩ rotMobiusDiskToH j.D (pythUnit j.u) ⁻¹' Q)
  have hSQ_cl : IsClosed S_Q :=
    ((hcb_comp.of_isClosed_subset hpre_cl inter_subset_left).image OnePoint.continuous_coe).isClosed
  have heq : {w | (Q ∩ localRec_Kpre Ψ j w).Nonempty} =
      {w | ((Ψ w).1.run '' Icc 0 1 ∩ S_Q).Nonempty} ∪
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
  exact (measurableSet_curve_Icc_inter_isClosed (measurable_fst.comp hΨ_m) (measurable_const : Measurable fun _ : Fld p.obsWin => (1 : ℝ))
    (fun _ => zero_le_one) hSQ_cl).union
    (measurableSet_curve_Icc_inter_isClosed (measurable_snd.comp hΨ_m) ht_m (localRec_tRec_nonneg Ψ j) hSQ_cl)

theorem localRec_mapK_of_mem (j : LocalRecSpec p) {w : Fld p.obsWin}
    (hpre : IsPreconnected (localRec_Kpre Ψ j w ∪ Restart.lowerHalf)) {ζ : ℂ}
    (hζ : ζ ∈ H \ InteractingSLE.fillH (localRec_Kpre Ψ j w)) :
    localRec_mapK Ψ j w ζ = ConformalImage.mapOut (InteractingSLE.fillH (localRec_Kpre Ψ j w)) ζ := by
  have hK : localRec_Ksafe Ψ j w = localRec_Kpre Ψ j w := if_pos hpre
  have hmem : w ∈ {w' | ζ ∈ H \ InteractingSLE.fillH (localRec_Ksafe Ψ j w')} := by
    show ζ ∈ H \ InteractingSLE.fillH (localRec_Ksafe Ψ j w)
    rw [hK]
    exact hζ
  rw [localRec_mapK, indicator_of_mem hmem]
  exact congrArg (fun A => ConformalImage.mapOut (InteractingSLE.fillH A) ζ) hK

theorem localRec_mapK_of_notMem (j : LocalRecSpec p) {w : Fld p.obsWin}
    (hpre : IsPreconnected (localRec_Kpre Ψ j w ∪ Restart.lowerHalf)) {ζ : ℂ}
    (hζ : ζ ∉ H \ InteractingSLE.fillH (localRec_Kpre Ψ j w)) : localRec_mapK Ψ j w ζ = 0 := by
  have hK : localRec_Ksafe Ψ j w = localRec_Kpre Ψ j w := if_pos hpre
  have hmem : w ∉ {w' | ζ ∈ H \ InteractingSLE.fillH (localRec_Ksafe Ψ j w')} := fun h => by
    have h' : ζ ∈ H \ InteractingSLE.fillH (localRec_Ksafe Ψ j w) := h
    rw [hK] at h'
    exact hζ h'
  rw [localRec_mapK, indicator_of_notMem hmem]

theorem localRec_cdlK_of_mem (j : LocalRecSpec p) {w : Fld p.obsWin}
    (hpre : IsPreconnected (localRec_Kpre Ψ j w ∪ Restart.lowerHalf)) {ζ : ℂ}
    (hζ : ζ ∈ H \ InteractingSLE.fillH (localRec_Kpre Ψ j w)) :
    localRec_cdlK Ψ j w ζ =
      InteractingSLE.Restart.canonDerivLog (InteractingSLE.fillH (localRec_Kpre Ψ j w)) ζ := by
  have hK : localRec_Ksafe Ψ j w = localRec_Kpre Ψ j w := if_pos hpre
  have hmem : w ∈ {w' | ζ ∈ H \ InteractingSLE.fillH (localRec_Ksafe Ψ j w')} := by
    show ζ ∈ H \ InteractingSLE.fillH (localRec_Ksafe Ψ j w)
    rw [hK]
    exact hζ
  rw [localRec_cdlK, indicator_of_mem hmem]
  exact congrArg (fun A => InteractingSLE.Restart.canonDerivLog (InteractingSLE.fillH A) ζ) hK

theorem localRec_Ksafe_isCompact (j : LocalRecSpec p) (w : Fld p.obsWin) :
    IsCompact (localRec_Ksafe Ψ j w) := by
  unfold localRec_Ksafe
  split_ifs
  · exact localRec_Kpre_isCompact Ψ j w
  · exact isCompact_empty

theorem localRec_Ksafe_preconnected (j : LocalRecSpec p) (w : Fld p.obsWin) :
    IsPreconnected (localRec_Ksafe Ψ j w ∪ Restart.lowerHalf) := by
  unfold localRec_Ksafe
  split_ifs with hp'
  · exact hp'
  · rw [empty_union]
    exact (convex_halfSpace_im_le 0).isPreconnected

theorem measurableSet_localRec_preconnected (hΨ_m : Measurable Ψ) (j : LocalRecSpec p) :
    MeasurableSet {w | IsPreconnected (localRec_Kpre Ψ j w ∪ Restart.lowerHalf)} :=
  measurableSet_isPreconnected_dyadic (isDyadicHitMeasurable_localRec_Kpre Ψ hΨ_m j) (localRec_Kpre_isCompact Ψ j)

theorem isDyadicHitMeasurable_localRec_Ksafe (hΨ_m : Measurable Ψ) (j : LocalRecSpec p) :
    Restart.IsDyadicHitMeasurable (localRec_Ksafe Ψ j) := fun n k_idx => by
  have heq : {w | (Restart.dyadicSquare n k_idx ∩ localRec_Ksafe Ψ j w).Nonempty} =
      {w | IsPreconnected (localRec_Kpre Ψ j w ∪ Restart.lowerHalf)} ∩
      {w | (Restart.dyadicSquare n k_idx ∩ localRec_Kpre Ψ j w).Nonempty} := by
    ext w
    by_cases hp' : IsPreconnected (localRec_Kpre Ψ j w ∪ Restart.lowerHalf) <;>
      simp [localRec_Ksafe, hp']
  rw [heq]
  exact (measurableSet_localRec_preconnected Ψ hΨ_m j).inter (isDyadicHitMeasurable_localRec_Kpre Ψ hΨ_m j n k_idx)

/-- The boundary-inclusive inverse is measurable as soon as the chart is. -/
theorem measurable_invExt_of_F {j : LocalRecSpec p} (hF_m : ∀ z : ℂ, Measurable fun w => localRec_F Ψ j w z)
    {z_fn : Fld p.obsWin → ℂ} (hz_m : Measurable z_fn) :
    Measurable fun w => localRec_invExt Ψ j w (z_fn w) := by
  refine (StronglyMeasurable.limUnder fun m => Measurable.stronglyMeasurable ?_).measurable
  exact measurable_dite_find
    (P := fun idx w => denseHPt idx ∈ halfDisk 2 ∧
      ‖localRec_F Ψ j w (denseHPt idx) - z_fn w‖ < 1 / ((m : ℝ) + 1))
    (f := fun idx _ => denseHPt idx) (d := 0)
    (fun idx => mset_and (MeasurableSet.const _)
      (measurableSet_lt ((hF_m (denseHPt idx)).sub hz_m).norm measurable_const))
    (fun _ => measurable_const)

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
  have hKs_dyad := isDyadicHitMeasurable_localRec_Ksafe Ψ hΨ_m j
  have hKs_comp := localRec_Ksafe_isCompact Ψ j
  have hKs_prec := localRec_Ksafe_preconnected Ψ j
  have hval2 : ∀ r : ℝ, Measurable fun w => value ((Ψ w).2.run r) := fun r =>
    N1_1.measurable_value.comp ((N1_1.measurable_run r).comp (measurable_snd.comp hΨ_m))
  have hmapK_m : ∀ ζ : ℂ, Measurable (fun w => localRec_mapK Ψ j w ζ) := fun ζ =>
    Restart.measurable_indicator_mapOut hKs_dyad hKs_comp hKs_prec ζ
  have hcdlK_m : ∀ ζ : ℂ, Measurable (fun w => localRec_cdlK Ψ j w ζ) := fun ζ =>
    Restart.measurable_indicator_canonDerivLog hKs_dyad hKs_comp hKs_prec ζ
  have hzr_m : Measurable (fun w => rotMobiusDiskToH j.D (pythUnit j.u)
      (value ((Ψ w).2.run (localRec_tRec Ψ j w)))) := by
    have hmob_m : Measurable (rotMobiusDiskToH j.D (pythUnit j.u)) := by
      unfold rotMobiusDiskToH mobiusDiskToH rotToNorth
      fun_prop
    exact hmob_m.comp (N1_1.measurable_value.comp
      (measurable_curve_run_uncurry.comp (ht_m.prodMk (measurable_snd.comp hΨ_m))))
  have hne_m : ∀ ζ : ℂ, MeasurableSet {w | localRec_mapK Ψ j w ζ ≠ 0} := fun ζ =>
    (measurableSet_eq_fun (hmapK_m ζ) measurable_const).compl
  have hxtip_m : Measurable (localRec_xTip Ψ j) := by
    refine (StronglyMeasurable.limUnder fun m => Measurable.stronglyMeasurable ?_).measurable
    exact measurable_dite_find
      (P := fun idx w => ‖denseHPt idx - rotMobiusDiskToH j.D (pythUnit j.u)
          (value ((Ψ w).2.run (localRec_tRec Ψ j w)))‖ < 1 / ((m : ℝ) + 1) ∧
        localRec_mapK Ψ j w (denseHPt idx) ≠ 0)
      (f := fun idx w => (localRec_mapK Ψ j w (denseHPt idx)).re) (d := 0)
      (fun idx => mset_and (measurableSet_lt (measurable_const.sub hzr_m).norm measurable_const)
        (hne_m (denseHPt idx)))
      (fun idx => Complex.measurable_re.comp (hmapK_m (denseHPt idx)))
  have hxtipC_m : Measurable fun w => ((localRec_xTip Ψ j w : ℝ) : ℂ) :=
    Complex.measurable_ofReal.comp hxtip_m
  have hG_m : ∀ z : ℂ, Measurable (fun w => localRec_G Ψ j w z) := fun z =>
    ((hmapK_m (rotMobiusDiskToH j.D (pythUnit j.u) z)).sub hxtipC_m).div_const _
  have hζInv_m : ∀ z : ℂ, Measurable (fun w => localRec_ζInv Ψ j w z) := fun z => by
    refine (StronglyMeasurable.limUnder fun m => Measurable.stronglyMeasurable ?_).measurable
    exact measurable_dite_find
      (P := fun idx w => localRec_mapK Ψ j w (denseHPt idx) ≠ 0 ∧
        ‖localRec_mapK Ψ j w (denseHPt idx) - ((j.q_scale : ℂ) * z + (localRec_xTip Ψ j w : ℂ))‖ <
          1 / ((m : ℝ) + 1))
      (f := fun idx _ => denseHPt idx) (d := Complex.I)
      (fun idx => mset_and (hne_m (denseHPt idx))
        (measurableSet_lt ((hmapK_m (denseHPt idx)).sub (measurable_const.add hxtipC_m)).norm measurable_const))
      (fun _ => measurable_const)
  have hF_m : ∀ z : ℂ, Measurable (fun w => localRec_F Ψ j w z) := fun z => by
    have hm_inv : Measurable (rotMobiusHToDisk j.D (pythUnit j.u)) := by
      unfold rotMobiusHToDisk rotFromNorth mobiusHToDisk
      fun_prop
    exact hm_inv.comp (hζInv_m z)
  have harg_m : ∀ z : ℂ, Measurable (fun w => localRec_arg Ψ j w z) := fun z => by
    have hrm_m : Measurable (rotMobiusArg (pythUnit j.u)) := by
      unfold rotMobiusArg
      exact measurable_const.sub (measurable_const.mul
        (Complex.measurable_arg.comp (measurable_id.add measurable_const)))
    have hlim_m : Measurable (fun w => (limUnder atTop fun m =>
        localRec_cdlK Ψ j w (gridPt m (localRec_ζInv Ψ j w z))).im) := by
      refine Complex.measurable_im.comp
        (StronglyMeasurable.limUnder fun m => Measurable.stronglyMeasurable ?_).measurable
      exact measurable_of_countable_range_comp (f := fun w => gridPt m (localRec_ζInv Ψ j w z))
        (g := fun q w => localRec_cdlK Ψ j w q) ((measurable_gridPt m).comp (hζInv_m z))
        ((countable_range_gridPt m).mono (by rintro _ ⟨w, rfl⟩; exact mem_range_self _))
        (fun q _ => hcdlK_m q)
    exact ((hrm_m.comp (hζInv_m z)).sub hlim_m).add measurable_const
  have htFin_m : Measurable (localRec_tFin Ψ j) := by
    refine measurable_sInf_insert_one (lo := localRec_tRec Ψ j) (localRec_tRec_le_one Ψ j) ?_ ?_ fun q => ?_
    · rintro w b ⟨q_b, hqb, rfl, _⟩
      exact hqb.le
    · rintro w b ⟨q_b, _, hq, _⟩
      exact ⟨q_b, hq⟩
    · exact mset_exists fun q_b => mset_and (measurableSet_lt ht_m measurable_const)
        (mset_and (MeasurableSet.const _) (mset_and (MeasurableSet.const _) (mset_forall fun m =>
          mset_exists fun q' => mset_and (measurableSet_le ht_m measurable_const)
            (mset_and (MeasurableSet.const _)
              ((measurableSet_lt measurable_const (measurable_invExt_of_F Ψ hF_m (hval2 q')).norm).union
                (measurableSet_le measurable_const ((hval2 q').dist measurable_const)))))))
  exact ⟨measurableSet_localRec_preconnected Ψ hΨ_m j, hmapK_m, hcdlK_m, hxtip_m, hG_m, hζInv_m, hF_m,
    harg_m, htFin_m⟩

theorem measurable_localRec_invExt (hΨ_m : Measurable Ψ) (j : LocalRecSpec p)
    {z_fn : Fld p.obsWin → ℂ} (hz_m : Measurable z_fn) :
    Measurable fun w => localRec_invExt Ψ j w (z_fn w) :=
  measurable_invExt_of_F Ψ (measurable_localRec_maps Ψ hΨ_m j).2.2.2.2.2.2.1 hz_m

theorem measurable_localRec_Fgrid (hΨ_m : Measurable Ψ) (j : LocalRecSpec p)
    {z_fn : Fld p.obsWin → ℂ} (hz_m : Measurable z_fn) :
    Measurable fun w => localRec_Fgrid Ψ j w (z_fn w) := by
  have hF_m := (measurable_localRec_maps Ψ hΨ_m j).2.2.2.2.2.2.1
  refine (StronglyMeasurable.limUnder fun r => Measurable.stronglyMeasurable ?_).measurable
  exact measurable_of_countable_range_comp (f := fun w => gridPt r (z_fn w))
    (g := fun q w => localRec_F Ψ j w q) ((measurable_gridPt r).comp hz_m)
    ((countable_range_gridPt r).mono (by rintro _ ⟨w, rfl⟩; exact mem_range_self _)) (fun q _ => hF_m q)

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
  have hrun1 : ∀ r : ℝ, Measurable fun w => (Ψ w).1.run r := fun r =>
    (N1_1.measurable_run r).comp (measurable_fst.comp hΨ_m)
  have hrun2 : ∀ r : ℝ, Measurable fun w => (Ψ w).2.run r := fun r =>
    (N1_1.measurable_run r).comp (measurable_snd.comp hΨ_m)
  have hm_val1 : ∀ q : ℚ, Measurable (fun w => value ((Ψ w).1.run q)) := fun q =>
    N1_1.measurable_value.comp (hrun1 q)
  have hm_val2 : ∀ q : ℚ, Measurable (fun w => value ((Ψ w).2.run q)) := fun q =>
    N1_1.measurable_value.comp (hrun2 q)
  have hm_z0 : Measurable (fun w => value ((Ψ w).2.run (localRec_tRec Ψ j w))) :=
    N1_1.measurable_value.comp (measurable_curve_run_uncurry.comp (ht_m.prodMk (measurable_snd.comp hΨ_m)))
  have hpole : MeasurableSet ({pole}ᶜ : Set Sph) := by
    haveI : BorelSpace Sph := PathMeasurable.sph_borel
    exact isClosed_singleton.measurableSet.compl
  unfold localRec_Bobs
  refine mset_and (measurableSet_lt measurable_const ht_m) ?_
  refine mset_and (measurableSet_lt ht_m measurable_const) ?_
  refine mset_and (measurableSet_lt measurable_const hs_m) ?_
  refine mset_and (measurableSet_lt hs_m measurable_const) ?_
  refine mset_and (measurableSet_lt hs_m hu_m) ?_
  refine mset_and (measurableSet_lt hu_m measurable_const) ?_
  refine mset_and (measurableSet_lt ht_m htFin_m) ?_
  refine mset_and (measurableSet_lt htFin_m measurable_const) ?_
  refine mset_and (measurableSet_lt (hm_z0.dist measurable_const) measurable_const) ?_
  refine mset_and (mset_forall fun q => mset_imp (MeasurableSet.const _)
    (mset_imp (measurableSet_le measurable_const hu_m)
      (measurableSet_lt measurable_const ((hm_val1 q).dist measurable_const)))) ?_
  refine mset_and (mset_forall fun q => mset_imp (MeasurableSet.const _)
    (mset_imp (measurableSet_le measurable_const ht_m)
      (measurableSet_lt measurable_const ((hm_val2 q).dist measurable_const)))) ?_
  refine mset_and hprec_m ?_
  refine mset_and (mset_forall fun idx => mset_imp (MeasurableSet.const _)
    (measurableSet_lt ((hF_m (denseHPt idx)).dist measurable_const) measurable_const)) ?_
  refine mset_and (mset_forall fun q => mset_imp (MeasurableSet.const _) (mset_imp (MeasurableSet.const _)
    (mset_and (hrun1 q hpole) (hrun2 q hpole)))) ?_
  refine mset_and ?_ ?_
  · refine mset_forall fun M => mset_exists fun q_cal => ?_
    refine mset_and (measurableSet_lt (ht_m.sub measurable_const) measurable_const) ?_
    refine mset_and (measurableSet_lt measurable_const ht_m) ?_
    refine mset_and (MeasurableSet.const _) ?_
    exact measurableSet_lt (continuous_abs.measurable.comp
      (((measurable_secArgLift (measurable_snd.comp hΨ_m) ht_m (q_cal : ℝ)).sub
        (measurable_localRec_turnLift Ψ hΨ_m j q_cal)).sub measurable_const)) measurable_const
  · exact mset_exists fun m => mset_forall fun idx => mset_imp (MeasurableSet.const _)
      (mset_forall fun q => mset_imp (measurableSet_le hu_m measurable_const) (mset_imp (MeasurableSet.const _)
        (measurableSet_lt measurable_const ((hF_m (denseHPt idx)).dist (hm_val1 q)))))

/-! ### 6. Pointwise conformal properties of `localRec_F`, `localRec_G`, `localRec_arg`, and measurability of `localRec_segObs` -/

/-- Whenever `IsPreconnected (localRec_Kpre Ψ j w ∪ Restart.lowerHalf)`, `localRec_ζInv Ψ j w` is
the exact conformal inverse of `mapOut (fillH (localRec_Kpre Ψ j w))` composed with the affine
scaling `z ↦ q_scale * z + x_tip` on ALL of `H`, so `localRec_F`, `localRec_G`, and `localRec_arg`
are unconditionally conformal, inverse, and continuous on `H`! -/
theorem localRec_F_conformal_of_preconnected (j : LocalRecSpec p) {w : Fld p.obsWin}
    (hpre : IsPreconnected (localRec_Kpre Ψ j w ∪ Restart.lowerHalf)) :
    let K := InteractingSLE.fillH (localRec_Kpre Ψ j w)
    InteractingSLE.IsHPHull K ∧
    (∀ z ∈ H, localRec_ζInv Ψ j w z ∈ H \ K ∧
      ConformalImage.mapOut K (localRec_ζInv Ψ j w z) = (j.q_scale : ℂ) * z + (localRec_xTip Ψ j w : ℂ)) ∧
    DifferentiableOn ℂ (localRec_ζInv Ψ j w) H ∧ InjOn (localRec_ζInv Ψ j w) H ∧
    DifferentiableOn ℂ (localRec_F Ψ j w) H ∧ InjOn (localRec_F Ψ j w) H ∧
    MapsTo (localRec_F Ψ j w) H j.D.ball ∧
    (∀ z ∈ H, localRec_G Ψ j w (localRec_F Ψ j w z) = z) ∧
    (∀ z ∈ H, localRec_arg Ψ j w z =
      rotMobiusArg (pythUnit j.u) (localRec_ζInv Ψ j w z) -
        (InteractingSLE.Restart.canonDerivLog K (localRec_ζInv Ψ j w z)).im + (j.n_cal : ℝ) * fullTurn) ∧
    ContinuousOn (localRec_arg Ψ j w) H ∧
    Lift H (localRec_F Ψ j w) (localRec_arg Ψ j w) := by
  intro K
  have hKc : IsCompact (localRec_Kpre Ψ j w) := localRec_Kpre_isCompact Ψ j w
  have hB : InteractingSLE.IsHPHull K := InteractingSLE.Restart.isHPHull_fillH_of_compact hKc hpre
  have hKs_eq : localRec_Ksafe Ψ j w = localRec_Kpre Ψ j w := if_pos hpre
  obtain ⟨hmo_d, hmo_bij⟩ := (ConformalImage.isMapOut_mapOut hB).1
  let invK : ℂ → ℂ := Function.invFunOn (ConformalImage.mapOut K) (H \ K)
  have hinv_spec : ∀ u ∈ H, invK u ∈ H \ K ∧ ConformalImage.mapOut K (invK u) = u := fun u hu => by
    exact ⟨hmo_bij.surjOn.mapsTo_invFunOn hu, hmo_bij.surjOn.rightInvOn_invFunOn hu⟩
  have hinv_left : ∀ ζ ∈ H \ K, invK (ConformalImage.mapOut K ζ) = ζ := fun ζ hζ =>
    hmo_bij.injOn.leftInvOn_invFunOn hζ
  have hqc : (j.q_scale : ℂ) ≠ 0 := by
    have h := j.hq_scale.ne'
    exact_mod_cast h
  have hinv_diff : DifferentiableOn ℂ invK H := fun u hu => by
    have h := SmallGammaGeodesics.CC.hasDerivAt_leftInv hB.isOpen hmo_d hmo_bij.injOn
      hinv_left (hmo_bij.surjOn hu)
    exact h.differentiableAt.differentiableWithinAt
  have hinv_cont : ContinuousOn invK H := hinv_diff.continuousOn
  have hinv_inj : InjOn invK H := fun u₁ hu₁ u₂ hu₂ heq => by
    have := congrArg (ConformalImage.mapOut K) heq
    rwa [(hinv_spec u₁ hu₁).2, (hinv_spec u₂ hu₂).2] at this
  have haff_H : MapsTo (fun z : ℂ => (j.q_scale : ℂ) * z + (localRec_xTip Ψ j w : ℂ)) H H := fun z hz => by
    change 0 < ((j.q_scale : ℂ) * z + (localRec_xTip Ψ j w : ℂ)).im
    rw [Complex.add_im, Complex.ofReal_im, add_zero, ← Complex.ofReal_ratCast, Complex.im_ofReal_mul]
    exact mul_pos j.hq_scale hz
  -- Show `localRec_ζInv Ψ j w z = invK (q_scale * z + x_tip)` for every `z ∈ H`!
  have hζ_eq : ∀ z ∈ H, localRec_ζInv Ψ j w z = invK ((j.q_scale : ℂ) * z + (localRec_xTip Ψ j w : ℂ)) := fun z hz => by
    let u := (j.q_scale : ℂ) * z + (localRec_xTip Ψ j w : ℂ)
    have huH : u ∈ H := haff_H hz
    have hζ0 : invK u ∈ H \ K := (hinv_spec u huH).1
    have hmap_ne : ∀ ζ ∈ H \ K, localRec_mapK Ψ j w ζ = ConformalImage.mapOut K ζ ∧ localRec_mapK Ψ j w ζ ≠ 0 := fun ζ hζ => by
      have hm1 : localRec_mapK Ψ j w ζ = ConformalImage.mapOut K ζ := localRec_mapK_of_mem Ψ j hpre hζ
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
      have h0 : localRec_mapK Ψ j w (denseHPt (Nat.find (hex_m m))) = 0 :=
        localRec_mapK_of_notMem Ψ j hpre hnot
      exact (Nat.find_spec (hex_m m)).1 h0
    have hlim := (hinv_cont.continuousAt (N1_1.isOpen_H.mem_nhds huH)).tendsto.comp hseq
    refine hlim.congr fun m => ?_
    rw [dif_pos (hex_m m)]
    exact (congrArg invK (hmap_ne _ (hmem_D m)).1).trans (hinv_left _ (hmem_D m))
  have hζ_spec : ∀ z ∈ H, localRec_ζInv Ψ j w z ∈ H \ K ∧
      ConformalImage.mapOut K (localRec_ζInv Ψ j w z) = (j.q_scale : ℂ) * z + (localRec_xTip Ψ j w : ℂ) := fun z hz => by
    rw [hζ_eq z hz]; exact hinv_spec _ (haff_H hz)
  have hζ_diff : DifferentiableOn ℂ (localRec_ζInv Ψ j w) H :=
    (hinv_diff.comp ((differentiableOn_const _).mul differentiableOn_id |>.add (differentiableOn_const _)) haff_H).congr hζ_eq
  have hζ_inj : InjOn (localRec_ζInv Ψ j w) H := fun z₁ hz₁ z₂ hz₂ heq => by
    rw [hζ_eq z₁ hz₁, hζ_eq z₂ hz₂] at heq
    have h1 := hinv_inj (haff_H hz₁) (haff_H hz₂) heq
    have h2 : (j.q_scale : ℂ) * z₁ = (j.q_scale : ℂ) * z₂ := add_right_cancel h1
    exact mul_left_cancel₀ hqc h2
  have hF_diff : DifferentiableOn ℂ (localRec_F Ψ j w) H := fun z hz =>
    ((hasDerivAt_rotMobiusHToDisk j.hDv (norm_pythUnit j.u) (hζ_spec z hz).1.1).differentiableAt.comp_differentiableWithinAt z
      (hζ_diff z hz))
  have hF_inj : InjOn (localRec_F Ψ j w) H := fun z₁ hz₁ z₂ hz₂ heq => by
    have hne1 : localRec_ζInv Ψ j w z₁ ≠ -Complex.I := ne_neg_I_of_mem_H (hζ_spec z₁ hz₁).1.1
    have hne2 : localRec_ζInv Ψ j w z₂ ≠ -Complex.I := ne_neg_I_of_mem_H (hζ_spec z₂ hz₂).1.1
    have h1 : rotMobiusDiskToH j.D (pythUnit j.u) (rotMobiusHToDisk j.D (pythUnit j.u) (localRec_ζInv Ψ j w z₁)) =
        rotMobiusDiskToH j.D (pythUnit j.u) (rotMobiusHToDisk j.D (pythUnit j.u) (localRec_ζInv Ψ j w z₂)) :=
      congrArg (rotMobiusDiskToH j.D (pythUnit j.u)) heq
    rw [rotMobiusDiskToH_rotMobiusHToDisk j.hDv (norm_pythUnit j.u) hne1,
        rotMobiusDiskToH_rotMobiusHToDisk j.hDv (norm_pythUnit j.u) hne2] at h1
    exact hζ_inj hz₁ hz₂ h1
  have hF_maps : MapsTo (localRec_F Ψ j w) H j.D.ball := fun z hz =>
    rotMobiusHToDisk_mem_ball j.hDv (norm_pythUnit j.u) (hζ_spec z hz).1.1
  have hGF : ∀ z ∈ H, localRec_G Ψ j w (localRec_F Ψ j w z) = z := fun z hz => by
    have hne : localRec_ζInv Ψ j w z ≠ -Complex.I := ne_neg_I_of_mem_H (hζ_spec z hz).1.1
    unfold localRec_G localRec_F
    rw [rotMobiusDiskToH_rotMobiusHToDisk j.hDv (norm_pythUnit j.u) hne]
    have hmap : localRec_mapK Ψ j w (localRec_ζInv Ψ j w z) = (j.q_scale : ℂ) * z + (localRec_xTip Ψ j w : ℂ) :=
      (localRec_mapK_of_mem Ψ j hpre (hζ_spec z hz).1).trans (hζ_spec z hz).2
    rw [hmap, add_sub_cancel_right, mul_div_cancel_left₀ _ hqc]
  -- Exact formula for `localRec_arg Ψ j w` on `H`!
  have hcdl_diff : DifferentiableOn ℂ (InteractingSLE.Restart.canonDerivLog K) (H \ K) :=
    (InteractingSLE.Restart.isCanonicalDerivLog_canonDerivLog hB).1.1
  have harg_eq : ∀ z ∈ H, localRec_arg Ψ j w z =
      rotMobiusArg (pythUnit j.u) (localRec_ζInv Ψ j w z) -
        (InteractingSLE.Restart.canonDerivLog K (localRec_ζInv Ψ j w z)).im + (j.n_cal : ℝ) * fullTurn := fun z hz => by
    have hζD : localRec_ζInv Ψ j w z ∈ H \ K := (hζ_spec z hz).1
    have hlim : (limUnder atTop fun m => localRec_cdlK Ψ j w (gridPt m (localRec_ζInv Ψ j w z))) =
        InteractingSLE.Restart.canonDerivLog K (localRec_ζInv Ψ j w z) := by
      refine Tendsto.limUnder_eq ?_
      have hgt : Tendsto (fun m => gridPt m (localRec_ζInv Ψ j w z)) atTop (𝓝 (localRec_ζInv Ψ j w z)) :=
        tendsto_gridPt _
      have hev : ∀ᶠ m in atTop, gridPt m (localRec_ζInv Ψ j w z) ∈ H \ K :=
        hgt.eventually (hB.isOpen.mem_nhds hζD)
      exact ((hcdl_diff.continuousOn.continuousAt (hB.isOpen.mem_nhds hζD)).tendsto.comp hgt).congr'
        (hev.mono fun m hm => (localRec_cdlK_of_mem Ψ j hpre hm).symm)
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
      rw [hζ_eq z hz]
      exact SmallGammaGeodesics.CC.hasDerivAt_leftInv hB.isOpen hmo_d hmo_bij.injOn
        hinv_left (hmo_bij.surjOn (haff_H hz))
    have hd_aff : HasDerivAt (fun w' : ℂ => (j.q_scale : ℂ) * w' + (localRec_xTip Ψ j w : ℂ)) (j.q_scale : ℂ) z := by
      simpa using ((hasDerivAt_id z).const_mul (j.q_scale : ℂ)).add_const (localRec_xTip Ψ j w : ℂ)
    have hd_ζ : HasDerivAt (localRec_ζInv Ψ j w)
        ((deriv (ConformalImage.mapOut K) (localRec_ζInv Ψ j w z))⁻¹ * (j.q_scale : ℂ)) z := by
      have hcomp := hd_inv.comp z hd_aff
      refine hcomp.congr_of_eventuallyEq
        (Filter.eventually_of_mem (N1_1.isOpen_H.mem_nhds hz) fun w' hw' => ?_)
      exact hζ_eq w' hw'
    have hd_F : HasDerivAt (localRec_F Ψ j w)
        (deriv (rotMobiusHToDisk j.D (pythUnit j.u)) (localRec_ζInv Ψ j w z) *
          ((deriv (ConformalImage.mapOut K) (localRec_ζInv Ψ j w z))⁻¹ * (j.q_scale : ℂ))) z := by
      have h := hd_mob.comp z hd_ζ
      rwa [hd_mob.deriv]
    rw [hd_F.deriv]
    have harg_mob := (lift_rotMobiusHToDisk j.hDv (norm_pythUnit j.u)).2 _ hζH
    have hcdl_exp : Complex.exp (InteractingSLE.Restart.canonDerivLog K (localRec_ζInv Ψ j w z)) =
        deriv (ConformalImage.mapOut K) (localRec_ζInv Ψ j w z) :=
      (InteractingSLE.Restart.isCanonicalDerivLog_canonDerivLog hB).1.2 _ hζD
    have harg_mo : ArgOf (InteractingSLE.Restart.canonDerivLog K (localRec_ζInv Ψ j w z)).im
        (deriv (ConformalImage.mapOut K) (localRec_ζInv Ψ j w z)) := by
      rw [← hcdl_exp]
      exact N4_5X.argOf_exp _
    have harg_inv : ArgOf (-(InteractingSLE.Restart.canonDerivLog K (localRec_ζInv Ψ j w z)).im)
        ((deriv (ConformalImage.mapOut K) (localRec_ζInv Ψ j w z))⁻¹) := argOf_inv_neg harg_mo
    have harg_q : ArgOf 0 (j.q_scale : ℂ) := by
      have h := argOf_ofReal_pos j.hq_scale
      rwa [Complex.ofReal_ratCast] at h
    have hprod := N29_1.argOf_product harg_mob (N29_1.argOf_product harg_inv harg_q)
    rw [harg_eq z hz]
    have hsum : rotMobiusArg (pythUnit j.u) (localRec_ζInv Ψ j w z) +
        (-(InteractingSLE.Restart.canonDerivLog K (localRec_ζInv Ψ j w z)).im + 0) =
        rotMobiusArg (pythUnit j.u) (localRec_ζInv Ψ j w z) -
          (InteractingSLE.Restart.canonDerivLog K (localRec_ζInv Ψ j w z)).im := by ring
    rw [hsum] at hprod
    exact (N29_1.argOf_add_int_mul j.n_cal).2 hprod
  exact ⟨hB, hζ_spec, hζ_diff, hζ_inj, hF_diff, hF_inj, hF_maps, hGF, harg_eq, harg_cont, hF_lift⟩

/-- Complete Borel measurability of `localRec_segObs Ψ e k j : Fld p.obsWin → Curve × Fld (hCap 2)`
via `measurable_decodeCurve` (component 1) and `N4_6FieldRandom.measurable_pullAdd_family`
(component 2)! -/
theorem measurable_localRec_segObs (hΨ_m : Measurable Ψ) (j : LocalRecSpec p) :
    Measurable (localRec_segObs Ψ e k j) := by
  have hB_m : MeasurableSet (localRec_Bobs Ψ e j) := measurableSet_localRec_Bobs Ψ hΨ_m j
  obtain ⟨ht_m, _, _⟩ := measurable_localRec_times Ψ hΨ_m j
  obtain ⟨hprec_m, _, _, _, hG_m, _, hF_m, harg_m, htFin_m⟩ := measurable_localRec_maps Ψ hΨ_m j
  -- Component 1: `localRec_segCurve Ψ e j` is measurable through the decoder.
  have h1 : Measurable (localRec_segCurve Ψ e j) := by
    refine Measurable.ite hB_m ?_ measurable_const
    refine measurable_decodeCurve.comp (measurable_pi_iff.2 fun n => ?_)
    have htime_m : Measurable (fun w => localRec_tRec Ψ j w +
        (decodeTime n : ℝ) * (localRec_tFin Ψ j w - localRec_tRec Ψ j w)) :=
      ht_m.add (measurable_const.mul (htFin_m.sub ht_m))
    refine PathMeasurable.measurable_pt.comp ?_
    exact measurable_localRec_invExt Ψ hΨ_m j
      (N1_1.measurable_value.comp (measurable_curve_run_uncurry.comp (htime_m.prodMk (measurable_snd.comp hΨ_m))))
  -- Component 2: `coordField (hCap 2) (localRec_Fsafe) (localRec_argSafe) ...` via `measurable_pullAdd_family`!
  have h2 : Measurable (fun w : Fld p.obsWin =>
      coordField (hCap 2) (localRec_Fsafe Ψ e j w) (localRec_argSafe Ψ e j w) (chi k) (shift w (g.β * chi k))) := by
    have hV_sub_H : points (hCap 2) ⊆ H := fun z hz => (mem_points_hCap.1 hz).1
    have hfb_maps : MapsTo (localRec_Ffb j) (points (hCap 2)) (points p.obsWin) := fun z hz => by
      apply j.hD_sub
      rw [Metric.mem_closedBall, dist_eq_norm, localRec_Ffb, add_sub_cancel_left, norm_mul,
        Complex.norm_real, Real.norm_of_nonneg (by linarith [j.hDv.1])]
      have hz2 : ‖z‖ < 2 := mem_ball_zero_iff.1 (mem_points_hCap.1 hz).2
      nlinarith [j.hDv.1, norm_nonneg z]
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
      · exact (continuousOn_const (c := (0 : ℝ))).congr fun z _ => by simp [localRec_argSafe, hw]
    have hhg : ∀ w z, z ∈ points (hCap 2) → localRec_Gsafe Ψ e j w (localRec_Fsafe Ψ e j w z) = z := fun w z hz => by
      unfold localRec_Gsafe localRec_Fsafe; split_ifs with hw
      · exact (localRec_F_conformal_of_preconnected Ψ j hw.2.2.2.2.2.2.2.2.2.2.2.1).2.2.2.2.2.2.2.1 z (hV_sub_H hz)
      · exact hfb_gf z
    have hGm : ∀ z, Measurable fun w => localRec_Gsafe Ψ e j w z := fun z =>
      Measurable.ite hB_m (hG_m z) measurable_const
    have hdom : ∀ z, MeasurableSet {w | z ∈ localRec_Fsafe Ψ e j w '' points (hCap 2)} := fun z => by
      have hKs_dyad := isDyadicHitMeasurable_localRec_Ksafe Ψ hΨ_m j
      have hKs_comp := localRec_Ksafe_isCompact Ψ j
      let ζ_z := rotMobiusDiskToH j.D (pythUnit j.u) z
      have hmem_D : MeasurableSet {w | ζ_z ∈ H \ InteractingSLE.fillH (localRec_Ksafe Ψ j w)} := by
        have heq : {w | ζ_z ∈ H \ InteractingSLE.fillH (localRec_Ksafe Ψ j w)} =
            ⋃ n : ℕ, {w | ζ_z ∈ H \ InteractingSLE.fillH (Restart.coverOf n (Restart.dyadicIdx n (localRec_Ksafe Ψ j w)))} := by
          ext w; simp only [mem_setOf_eq, mem_iUnion, ← Restart.dyadicCover_eq_coverOf]
          constructor
          · intro hz
            have hnot : ζ_z ∉ ⋂ n, InteractingSLE.fillH (Restart.dyadicCover n (localRec_Ksafe Ψ j w)) := by
              rw [Restart.iInter_fillH_dyadicCover (hKs_comp w)]; exact hz.2
            obtain ⟨n, hn⟩ := not_forall.1 (fun hall => hnot (mem_iInter.2 hall))
            exact ⟨n, hz.1, hn⟩
          · rintro ⟨n, h1, h2⟩; exact ⟨h1, fun hm => h2 (Restart.fillH_subset_fillH_dyadicCover n hm)⟩
        rw [heq]
        exact MeasurableSet.iUnion fun n =>
          Restart.measurableSet_comp_dyadicIdx hKs_dyad (fun w => (hKs_comp w).isBounded) n
            fun S => ζ_z ∈ H \ InteractingSLE.fillH (Restart.coverOf n S)
      have heq : {w | z ∈ localRec_Fsafe Ψ e j w '' points (hCap 2)} =
          (localRec_Bobs Ψ e j ∩ {w | z ∈ j.D.ball} ∩ {w | ζ_z ∈ H \ InteractingSLE.fillH (localRec_Ksafe Ψ j w)} ∩
            (fun w => localRec_G Ψ j w z) ⁻¹' points (hCap 2)) ∪
          ((localRec_Bobs Ψ e j)ᶜ ∩ {w | z ∈ localRec_Ffb j '' points (hCap 2)}) := by
        ext w
        by_cases hw : w ∈ localRec_Bobs Ψ e j
        · have hfs : localRec_Fsafe Ψ e j w = localRec_F Ψ j w := by
            funext z'
            exact if_pos hw
          have hpre := hw.2.2.2.2.2.2.2.2.2.2.2.1
          have hconf := localRec_F_conformal_of_preconnected Ψ j hpre
          have hKs_eq : localRec_Ksafe Ψ j w = localRec_Kpre Ψ j w := if_pos hpre
          have hqc : (j.q_scale : ℂ) ≠ 0 := by
            have h := j.hq_scale.ne'
            exact_mod_cast h
          have hiff : z ∈ localRec_F Ψ j w '' points (hCap 2) ↔
              (z ∈ j.D.ball ∧ ζ_z ∈ H \ InteractingSLE.fillH (localRec_Ksafe Ψ j w)) ∧
                localRec_G Ψ j w z ∈ points (hCap 2) := by
            constructor
            · rintro ⟨u, hu, hzu⟩
              have hball : localRec_F Ψ j w u ∈ j.D.ball := hconf.2.2.2.2.2.2.1 (hV_sub_H hu)
              have hζ_eq : ζ_z = localRec_ζInv Ψ j w u := by
                show rotMobiusDiskToH j.D (pythUnit j.u) z = localRec_ζInv Ψ j w u
                rw [← hzu]
                exact rotMobiusDiskToH_rotMobiusHToDisk j.hDv (norm_pythUnit j.u)
                  (ne_neg_I_of_mem_H (hconf.2.1 u (hV_sub_H hu)).1.1)
              refine ⟨⟨hzu ▸ hball, ?_⟩, ?_⟩
              · rw [hKs_eq, hζ_eq]
                exact (hconf.2.1 u (hV_sub_H hu)).1
              · rw [← hzu, hconf.2.2.2.2.2.2.2.1 u (hV_sub_H hu)]
                exact hu
            · rintro ⟨⟨hball, hζD⟩, hGu⟩
              refine ⟨localRec_G Ψ j w z, hGu, ?_⟩
              have hGuH : localRec_G Ψ j w z ∈ H := hV_sub_H hGu
              have hζD' : ζ_z ∈ H \ InteractingSLE.fillH (localRec_Kpre Ψ j w) := by rwa [hKs_eq] at hζD
              have hm : localRec_mapK Ψ j w (rotMobiusDiskToH j.D (pythUnit j.u) z) =
                  ConformalImage.mapOut (InteractingSLE.fillH (localRec_Kpre Ψ j w)) ζ_z :=
                localRec_mapK_of_mem Ψ j hpre hζD'
              have hmap_eq : (j.q_scale : ℂ) * localRec_G Ψ j w z + (localRec_xTip Ψ j w : ℂ) =
                  ConformalImage.mapOut (InteractingSLE.fillH (localRec_Kpre Ψ j w)) ζ_z := by
                rw [localRec_G, hm]
                exact scale_unscale hqc
              have hζ_inv_eq : localRec_ζInv Ψ j w (localRec_G Ψ j w z) = ζ_z :=
                (ConformalImage.isMapOut_mapOut hconf.1).1.2.injOn
                  (hconf.2.1 _ hGuH).1 hζD' ((hconf.2.1 _ hGuH).2.trans hmap_eq)
              have hz_ne : z ≠ rotPole j.D (pythUnit j.u) := fun h0 => by
                have h1 : dist z j.D.center < (j.D.rad : ℝ) := Metric.mem_ball.1 hball
                have h2 : dist z j.D.center = (j.D.rad : ℝ) := by
                  rw [h0, dist_eq_norm, rotPole, add_sub_cancel_left, norm_mul, norm_pythUnit j.u, mul_one,
                    ← Complex.ofReal_ratCast, Complex.norm_real, Real.norm_of_nonneg j.hDv.1.le]
                exact h1.ne h2
              show rotMobiusHToDisk j.D (pythUnit j.u) (localRec_ζInv Ψ j w (localRec_G Ψ j w z)) = z
              rw [hζ_inv_eq]
              exact rotMobiusHToDisk_rotMobiusDiskToH j.hDv (norm_pythUnit j.u) hz_ne
          constructor
          · intro h
            have h' : z ∈ localRec_F Ψ j w '' points (hCap 2) := by
              rw [← hfs]
              exact h
            obtain ⟨⟨h1, h2⟩, h3⟩ := hiff.1 h'
            exact Or.inl ⟨⟨⟨hw, h1⟩, h2⟩, h3⟩
          · rintro (⟨⟨⟨_, h1⟩, h2⟩, h3⟩ | ⟨h1, _⟩)
            · show z ∈ localRec_Fsafe Ψ e j w '' points (hCap 2)
              rw [hfs]
              exact hiff.2 ⟨⟨h1, h2⟩, h3⟩
            · exact (h1 hw).elim
        · have hfs : localRec_Fsafe Ψ e j w = localRec_Ffb j := by
            funext z'
            exact if_neg hw
          constructor
          · intro h
            refine Or.inr ⟨hw, ?_⟩
            show z ∈ localRec_Ffb j '' points (hCap 2)
            rw [← hfs]
            exact h
          · rintro (⟨⟨⟨h1, _⟩, _⟩, _⟩ | ⟨_, h1⟩)
            · exact (hw h1).elim
            · show z ∈ localRec_Fsafe Ψ e j w '' points (hCap 2)
              rw [hfs]
              exact h1
      rw [heq]
      exact (((hB_m.inter (MeasurableSet.const _)).inter hmem_D).inter ((hG_m z) (hCap 2).isOpen.measurableSet)).union
        (hB_m.compl.inter (MeasurableSet.const _))
    have hbm : Measurable fun q : Fld p.obsWin × ℂ => -(chi k) * localRec_argSafe Ψ e j q.1 q.2 := by
      refine measurable_const.mul ?_
      have heq : (fun q : Fld p.obsWin × ℂ => localRec_argSafe Ψ e j q.1 q.2) =
          (localRec_Bobs Ψ e j ×ˢ points (hCap 2)).indicator
            (fun q => limUnder atTop fun m => localRec_arg Ψ j q.1 (gridPt m q.2)) := by
        funext ⟨w, z⟩
        by_cases hmem : (w, z) ∈ localRec_Bobs Ψ e j ×ˢ points (hCap 2)
        · rw [indicator_of_mem hmem]
          have hcont := (localRec_F_conformal_of_preconnected Ψ j hmem.1.2.2.2.2.2.2.2.2.2.2.2.1).2.2.2.2.2.2.2.2.2.1
          have hz : z ∈ H := hV_sub_H hmem.2
          have h1 : localRec_argSafe Ψ e j w z = localRec_arg Ψ j w z := if_pos ⟨hmem.1, hmem.2⟩
          exact h1.trans ((hcont.continuousAt (N1_1.isOpen_H.mem_nhds hz)).tendsto.comp
            (tendsto_gridPt z)).limUnder_eq.symm
        · rw [indicator_of_notMem hmem]
          exact if_neg fun h => hmem ⟨h.1, h.2⟩
      rw [heq]
      refine Measurable.indicator ?_ (hB_m.prod (hCap 2).isOpen.measurableSet)
      refine (StronglyMeasurable.limUnder fun m => Measurable.stronglyMeasurable ?_).measurable
      exact measurable_of_countable_range_comp (f := fun q : Fld p.obsWin × ℂ => gridPt m q.2)
        (g := fun a q => localRec_arg Ψ j q.1 a) ((measurable_gridPt m).comp measurable_snd)
        ((countable_range_gridPt m).mono (by rintro _ ⟨q, rfl⟩; exact mem_range_self _))
        (fun a _ => (harg_m a).comp measurable_fst)
    have hpa := N4_6FieldRandom.measurable_pullAdd_family hhd hhi hhm hhb hhg hdom hGm hbm
    have hsh : Measurable (fun w : Fld p.obsWin => shift w (g.β * chi k)) :=
      LQGMetric.measurable_distOn_iff.2 fun φ =>
        (LQGMetric.measurable_distOn_iff.1 measurable_id φ).add measurable_const
    have hcf : (fun w : Fld p.obsWin => coordField (hCap 2) (localRec_Fsafe Ψ e j w)
          (localRec_argSafe Ψ e j w) (chi k) (shift w (g.β * chi k))) =
        (fun q : Fld p.obsWin × Fld p.obsWin => pullAdd (hCap 2) (localRec_Fsafe Ψ e j q.1)
          (fun z => -(chi k) * localRec_argSafe Ψ e j q.1 z) q.2) ∘
          fun w => (w, shift w (g.β * chi k)) := by
      funext w
      rfl
    rw [hcf]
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
    have hzH : z ∈ H := (mem_points_hCap.1 hz).1
    rw [localRec_Fext, if_pos hzH]
    exact j.hD_sub (Metric.ball_subset_closedBall (hconf.2.2.2.2.2.2.1 hzH))
  have hinc : (localRec_Robs Ψ j w).incoming ∈ unitInterval :=
    ⟨j.hq_inc.1.le.trans hw.1.le, hw.2.1.le⟩
  have hfin : (localRec_Robs Ψ j w).finish ∈ unitInterval :=
    ⟨hinc.1.trans hw.2.2.2.2.2.2.1.le, hw.2.2.2.2.2.2.2.1.le⟩
  refine ⟨hmaps, hinc, hfin, Prod.ext ?_ ?_⟩
  · -- Component 1: `localRec_segCurve Ψ e j w = (localRec_Robs Ψ j w).segment b`!
    let V := (localRec_Robs Ψ j w).chart
    let b := boundaryPassage k g.β (Ψ w).2
    obtain ⟨_, _, _, hb_ga, hinc_oo, ⟨x, y, hreal, _⟩, hVH, _, _, hb_in, hb_fin⟩ := hval
    obtain ⟨hVr, hVc, hVi, _, _, _, _, _, _, _, _⟩ := hreal
    -- On `V.f '' closure (halfDisk 2)`, `localRec_invExt Ψ j w` equals `V.inv` and is continuous!
    have hK_comp : IsCompact (closure (halfDisk 2)) :=
      (Metric.isBounded_ball.subset inter_subset_right).isCompact_closure
    haveI : CompactSpace (closure (halfDisk 2)) := isCompact_iff_compactSpace.1 hK_comp
    have hVc' : ContinuousOn V.f (closure (halfDisk 2)) := hVc
    have hVi' : InjOn V.f (closure (halfDisk 2)) := hVi
    have hVF : ∀ z ∈ H, V.f z = localRec_F Ψ j w z := fun z hz => if_pos hz
    let ef : closure (halfDisk 2) ≃ V.f '' closure (halfDisk 2) :=
      Equiv.ofBijective (fun z : closure (halfDisk 2) =>
        (⟨V.f z.1, ⟨z.1, z.2, rfl⟩⟩ : V.f '' closure (halfDisk 2)))
        ⟨fun z₁ z₂ h => Subtype.ext (hVi' z₁.2 z₂.2 (congrArg Subtype.val h)),
          fun ⟨_, z, hz, hzy⟩ => ⟨⟨z, hz⟩, Subtype.ext hzy⟩⟩
    have hef : Continuous ef :=
      Continuous.subtype_mk (continuousOn_iff_continuous_domRestrict.1 hVc') _
    let eV : closure (halfDisk 2) ≃ₜ V.f '' closure (halfDisk 2) := hef.homeoOfEquivCompactToT2
    have hsymm : ∀ z (hz : z ∈ closure (halfDisk 2)), (eV.symm ⟨V.f z, ⟨z, hz, rfl⟩⟩).1 = z := fun z hz =>
      congrArg Subtype.val (eV.symm_apply_apply ⟨z, hz⟩)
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
        obtain ⟨z₀, hz₀_hd, hz₀_ball⟩ := Metric.mem_closure_iff.1 hu (δ / 2) (by positivity)
        obtain ⟨ε, hε, hε_sub⟩ := Metric.isOpen_iff.1 (N26_2.isOpen_halfDisk 2) z₀ hz₀_hd
        obtain ⟨idx, hidx⟩ := dense_range_denseHPt z₀ hz₀_hd.1 (min (δ / 2) ε) (lt_min (by positivity) hε)
        have hidx_dist : dist (denseHPt idx) z₀ < min (δ / 2) ε := by rwa [dist_eq_norm]
        have hidx_hd : denseHPt idx ∈ halfDisk 2 := hε_sub (hidx_dist.trans_le (min_le_right _ _))
        have hidx_u : dist (denseHPt idx) u < δ := by
          have h1 := hidx_dist.trans_le (min_le_left _ _)
          have h2 := dist_triangle (denseHPt idx) z₀ u
          rw [dist_comm z₀ u] at h2
          linarith
        refine ⟨idx, hidx_hd, ?_⟩
        rw [← dist_eq_norm, ← hVF _ hidx_hd.1]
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
        show dist (V.f (denseHPt (Nat.find (hex_m m)))) (V.f u) < ε
        rw [hVF _ hhd.1, dist_eq_norm]
        exact (Nat.find_spec (hex_m m)).2.trans (by
          have h1 : 1 / ε < (m : ℝ) + 1 := hM.trans_le (by exact_mod_cast (hm.trans (Nat.le_succ m)))
          exact (div_lt_iff₀ (by positivity : (0 : ℝ) < (m : ℝ) + 1)).2 ((div_lt_iff₀ hε).1 h1 |>.trans_eq (mul_comm _ _)))
      have hlim : Tendsto (fun m : ℕ => (eV.symm ⟨V.f (denseHPt (Nat.find (hex_m m))),
          ⟨denseHPt (Nat.find (hex_m m)), subset_closure (Nat.find_spec (hex_m m)).1, rfl⟩⟩).1) atTop
          (𝓝 (eV.symm ⟨V.f u, ⟨u, hu, rfl⟩⟩).1) :=
        ((continuous_subtype_val.comp eV.symm.continuous).tendsto _).comp hseq_V
      rw [hsymm u hu] at hlim
      refine hlim.congr fun m => ?_
      rw [dif_pos (hex_m m)]
      exact hsymm _ (subset_closure (Nat.find_spec (hex_m m)).1)
    -- On `t ∈ unitInterval`, `b.pos (t_rec + t * (t_fin - t_rec)) ∈ V.f '' closure (halfDisk 2)`!
    let τ_fn : ℝ → ℝ := fun t => localRec_tRec Ψ j w + t * (localRec_tFin Ψ j w - localRec_tRec Ψ j w)
    have hτ_mem : ∀ t ∈ unitInterval, b.pos (τ_fn t) ∈ V.f '' closure (halfDisk 2) := fun t ht => by
      have hsub1 : closure H ∩ Metric.ball 0 1 ⊆ closure (halfDisk 2) := fun z hz =>
        closure_H_inter_ball_subset ⟨hz.1, Metric.ball_subset_ball one_le_two hz.2⟩
      have hsub2 : closure H ∩ circle ⊆ closure (halfDisk 2) := fun z hz => by
        have h1 : dist z 0 = 1 := hz.2
        exact closure_H_inter_ball_subset ⟨hz.1, Metric.mem_ball.2 (by rw [h1]; norm_num)⟩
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
        have h0 : b.pos (τ_fn t) = 0 := by
          show value ((Ψ w).2.run (τ_fn t)) = 0
          rw [hp]
          rfl
        have hH : V.f u ∈ H := hVH hu
        rw [heq, h0] at hH
        exact lt_irrefl (0 : ℝ) (by simpa using (show (0 : ℝ) < (0 : ℂ).im from hH))
      have hτ_cont : Continuous τ_fn := by unfold τ_fn; fun_prop
      intro t ht
      have hval_c : ContinuousAt value ((Ψ w).2.run (τ_fn t)) := by
        obtain ⟨z, hz⟩ : ∃ z : ℂ, (Ψ w).2.run (τ_fn t) = pt z := by
          cases h : (Ψ w).2.run (τ_fn t) with
          | none => exact (hne_pole t ht h).elim
          | some z => exact ⟨z, rfl⟩
        rw [hz]; exact SphereRiemann.continuousAt_value z
      have hr : ContinuousAt (fun t => (Ψ w).2.run (τ_fn t)) t :=
        ((N17_2Window.continuous_run (Ψ w).2).comp hτ_cont).continuousAt
      exact (ContinuousAt.comp (f := fun t => (Ψ w).2.run (τ_fn t)) (g := value) hval_c hr).continuousWithinAt
    have hb_sub : Continuous fun u : unitInterval =>
        (⟨b.pos (τ_fn u.1), hτ_mem u.1 u.2⟩ : V.f '' closure (halfDisk 2)) :=
      (continuousOn_iff_continuous_domRestrict.1 hb_cont).subtype_mk _
    let rawSeg : RawCurve := ⟨fun u : unitInterval =>
        pt (eV.symm ⟨b.pos (τ_fn u.1), hτ_mem u.1 u.2⟩).1,
      OnePoint.continuous_coe.comp
        (continuous_subtype_val.comp (eV.symm.continuous.comp hb_sub))⟩
    have hraw : ∀ u : unitInterval, ∀ v (hv : v ∈ closure (halfDisk 2)),
        V.f v = b.pos (τ_fn u.1) → rawSeg u = pt v := fun u v hv heq => by
      have h1 : (⟨b.pos (τ_fn u.1), hτ_mem u.1 u.2⟩ : V.f '' closure (halfDisk 2)) = eV ⟨v, hv⟩ :=
        Subtype.ext heq.symm
      change pt (eV.symm ⟨b.pos (τ_fn u.1), hτ_mem u.1 u.2⟩).1 = pt v
      rw [h1, eV.symm_apply_apply]
    have h1 : localRec_segCurve Ψ e j w = Curve.ofRaw rawSeg := by
      unfold localRec_segCurve
      rw [if_pos hw, ← decodeCurve_eq rawSeg]
      congr 1
      funext n
      obtain ⟨v, hv, heq⟩ := hτ_mem (decodeTime n).1 (decodeTime n).2
      rw [hraw (decodeTime n) v hv heq]
      change pt (localRec_invExt Ψ j w (b.pos (τ_fn (decodeTime n).1))) = pt v
      rw [← heq, (hinv_eq v hv).1]
    have h2 : (localRec_Robs Ψ j w).segment b = Curve.ofRaw rawSeg := by
      unfold RecordCap.segment
      refine N1_2.ofFun_eq_ofRaw fun u => ?_
      obtain ⟨v, hv, heq⟩ := hτ_mem u.1 u.2
      rw [hraw u v hv heq]
      change pt v = pt (V.inv (b.pos (τ_fn u.1)))
      rw [← heq, (hinv_eq v hv).2]
    exact h1.trans h2.symm
  · -- Component 2: `coordField` agrees identically on `points (hCap 2)`!
    unfold coordField
    refine N4_6FieldRead.pullAdd_congr_on (shift w (g.β * chi k)) (fun z hz => ?_) (fun z hz => ?_)
    · have hzH : z ∈ H := (mem_points_hCap.1 hz).1
      show localRec_Fsafe Ψ e j w z = localRec_Fext Ψ j w z
      rw [localRec_Fsafe, localRec_Fext, if_pos hw, if_pos hzH]
    · simp [localRec_argSafe, hw, hz, localRec_Robs]

end ConcreteLocalRec

end IGBlueprint.Lib.N27_4
