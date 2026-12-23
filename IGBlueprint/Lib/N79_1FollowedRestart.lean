import IGBlueprint.Lib.N79_1FollowedTransfer
import IGBlueprint.Lib.N79_1GivenNull
import IGBlueprint.Lib.N1_1Prefix
import IGBlueprint.Lib.N17_2Window
import IGBlueprint.Lib.N79_1RayMember
import IGBlueprint.Lib.N21_1PartsDefs
import IGBlueprint.Lib.N21_1PairValidity
import IGBlueprint.Lib.N24_1DiskSurvival
import IGBlueprint.Lib.N24_2FinInit
import IGBlueprint.Lib.N20_1LevelStop
import IGBlueprint.Lib.N21_2FinDisk
import IGBlueprint.Lib.N22_1FinRsQ
import IGBlueprint.Lib.N23_1AccessAtCut
import IGBlueprint.Lib.N25_6WindowReadMeas
import IGBlueprint.Lib.N25_1LocalExits
import IGBlueprint.Lib.N26_3FinStop
import IGBlueprint.Lib.N40_2CorGen
import IGBlueprint.Lib.N30_2Trace

/-!
# Following the rays after the first time of a given gap

If the radial line of every coupling started at a gap `x` follows the rays of dense families, then the line of any
coupling follows them after its first time of gap `x`, at the points which are not on the line at that time.

The restart clause of node 21.1 gives the conditional law of the rest of the line and of the field read in the disk of
the restart. The set of the data of the old line at which the clause fails is Borel; its image in a Polish reading of
the record and of the rest is analytic, so `N79_1GivenNull.ae_of_given_analytic` applies, and the failure is excluded
in each fiber by `N79_1FollowedTransfer.clause_of_rest`.
-/

set_option autoImplicit false

open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Real Classical
open LQGMetric InteractingSLE.GFF

namespace IGBlueprint.Lib.N79_1FollowedRestart

open IGBlueprint IGBlueprint.Lib N79_1 N79_1RadialRay N79_1FollowedTransfer N23_1 N23_1Fin RadSew
open IGBlueprint.Lib.CurveBorel IGBlueprint.Lib.CurveMeas

attribute [local instance] CurveBorel.sphMetric

attribute [-instance] IGBlueprint.curveTopology

noncomputable section

local instance : BorelSpace Sph := ⟨rfl⟩

/-- continuous paths -/
abbrev Path := C(ℝ≥0, ℝ)

/-- a radial line with a given driver and one force point, which lives for ever -/
def radOf (p : Path × Path) : Radial := ⟨fun t => p.1 t, fun i t => if i = 0 then p.2 t else 0, ⊤⟩

theorem radOf_mem (p : Path × Path) : radOf p ∈ IGBlueprint.Lib.N21_3.Cset := by
  refine ⟨p.1.continuous, fun i => ?_⟩
  change Continuous fun t => if i = 0 then p.2 t else 0
  split_ifs
  · exact p.2.continuous
  · exact continuous_const

theorem measurable_radOf : Measurable radOf := by
  refine measurable_comap_iff.2 ?_
  have e : (fun r : Radial => (r.W, r.V, r.life, decide (Continuous r.W ∧ ∀ i, Continuous (r.V i)))) ∘ radOf =
      fun p : Path × Path => ((fun t => p.1 t), (fun i t => if i = 0 then p.2 t else 0), (⊤ : ℝ≥0∞), true) := by
    funext p
    have h : Continuous (radOf p).W ∧ ∀ i, Continuous ((radOf p).V i) := radOf_mem p
    simp only [Function.comp_apply, decide_eq_true h]
    rfl
  rw [e]
  refine (Measurable.of_eval fun t => (ContinuousMap.measurable_eval t).comp measurable_fst).prodMk
    ((Measurable.of_eval fun i => Measurable.of_eval fun t => ?_).prodMk measurable_const)
  split_ifs
  · exact (ContinuousMap.measurable_eval t).comp measurable_snd
  · exact measurable_const

/-- the certificate of 21.1 for one force point reads the driver, the first force point and the life -/
theorem validity_congr (r r' : Radial) (hW : r.W = r'.W) (hV : r.V 0 = r'.V 0) (hl : r.life = r'.life) :
    N21_1Pair.radialValidityEvent 1 r ↔ N21_1Pair.radialValidityEvent 1 r' := by
  unfold N21_1Pair.radialValidityEvent N21_1Pair.wordWindowEvent N21_1Pair.decodeRadial N21_1Pair.encodeRadial
    Radial.rest
  simp only [Fin.forall_fin_one, Fin.val_zero]
  rw [hW, hV, hl]

/-- the pairs of paths with the certificate -/
def goodPaths : Set (Path × Path) := {p | N21_1Pair.radialValidityEvent 1 (radOf p)}

theorem measurableSet_goodPaths : MeasurableSet goodPaths :=
  measurableSet_setOf.2 ((N21_1Pair.measurable_radialValidityEvent 1).comp measurable_radOf)

theorem allGen_good (p : goodPaths) : AllGen (fun t => p.1.1 t) :=
  N40_2Cor.allGen_of_event (r := radOf p.1) rfl (radOf_mem p.1) p.2

theorem continuous_tip_good (p : goodPaths) : Continuous (radialTip fun t => p.1.1 t) :=
  (allGen_good p).tip0

/-- an interior point near the driving point -/
def inner (n : ℕ) (θ : ℝ) : ℂ := ((1 - 1 / ((n : ℝ) + 2) : ℝ) : ℂ) * cis θ

theorem inner_mem (n : ℕ) (θ : ℝ) : inner n θ ∈ D := by
  have h2 : (0 : ℝ) < (n : ℝ) + 2 := by positivity
  have h3 : 1 / ((n : ℝ) + 2) ≤ 1 := by rw [div_le_one h2]; linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  have h4 : 0 < 1 / ((n : ℝ) + 2) := by positivity
  change inner n θ ∈ Metric.ball (0 : ℂ) 1
  rw [mem_ball_zero_iff, inner, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith),
    show ‖cis θ‖ = 1 by unfold cis; exact Complex.norm_exp_ofReal_mul_I θ]
  linarith

theorem tendsto_inner (θ : ℝ) : Tendsto (fun n => inner n θ) atTop (𝓝[closure D] (cis θ)) := by
  refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun n => subset_closure (inner_mem n θ)⟩
  have h1 : Tendsto (fun n : ℕ => (1 - 1 / ((n : ℝ) + 2) : ℝ)) atTop (𝓝 (1 - 0)) := by
    refine tendsto_const_nhds.sub ?_
    have h := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1)
    refine h.congr fun n => ?_
    simp only [Function.comp_apply, Nat.cast_add, Nat.cast_one]
    ring_nf
  rw [sub_zero] at h1
  have h2 := ((Complex.continuous_ofReal.tendsto _).comp h1).mul_const (cis θ)
  rw [Complex.ofReal_one, one_mul] at h2
  exact h2

theorem cis_mem_closure (θ : ℝ) : cis θ ∈ closure D := by
  have h := (tendsto_inner θ).mono_right nhdsWithin_le_nhds
  exact mem_closure_of_tendsto h (Eventually.of_forall fun n => inner_mem n θ)

theorem measurable_inner_eval (n : ℕ) : Measurable fun x : ℝ≥0 × Path => inner n (x.2 x.1) := by
  have h : Continuous fun x : ℝ≥0 × Path => inner n (x.2 x.1) := by
    have he : Continuous fun x : ℝ≥0 × Path => x.2 x.1 := continuous_snd.eval continuous_fst
    unfold inner cis
    fun_prop
  exact h.measurable

/-- the tip is a measurable function of the time and of the paths with the certificate -/
theorem measurable_tip_good : Measurable fun x : ℝ≥0 × goodPaths => radialTip (fun t => x.2.1.1 t) x.1 := by
  have hz : ∀ n, Measurable fun x : ℝ≥0 × goodPaths => inner n (x.2.1.1 x.1) := fun n =>
    (measurable_inner_eval n).comp (measurable_fst.prodMk
      ((measurable_fst.comp measurable_subtype_coe).comp measurable_snd))
  refine measurable_of_tendsto_metrizable (f := fun n (x : ℝ≥0 × goodPaths) =>
    N21_2Fin.invRead ((x.1, radOf x.2.1), inner n (x.2.1.1 x.1))) (fun n => ?_) ?_
  · exact N21_2Fin.measurable_invRead.comp ((measurable_fst.prodMk
      (measurable_radOf.comp (measurable_subtype_coe.comp measurable_snd))).prodMk (hz n))
  · refine tendsto_pi_nhds.2 fun x => ?_
    have hg := (allGen_good x.2).gen0 x.1
    have h := (hg.1 (cis (x.2.1.1 x.1)) (cis_mem_closure _)).tendsto.comp (tendsto_inner (x.2.1.1 x.1))
    refine h.congr fun n => ?_
    simp only [Function.comp_apply, N21_2Fin.invRead]
    rw [ite_eq_left (inner_mem n _), N21_2Fin.radC_of_mem (radOf_mem x.2.1)]
    rfl

/-- the lifted tip at a fixed time is a measurable function of the paths with the certificate -/
theorem measurable_coverTip_good (a : ℝ≥0) :
    Measurable fun p : goodPaths => (radialCoverTip (fun t => p.1.1 t) a).re := by
  have e : ∀ p : goodPaths, (radialCoverTip (fun t => p.1.1 t) a).re =
      p.1.1 a + (radialCoverLog (fun t => p.1.1 t) a (cis (p.1.1 a))).im := by
    intro p
    unfold radialCoverTip radialCoverInv
    rw [show Complex.exp (Complex.I * ((p.1.1 a : ℝ) : ℂ)) = cis (p.1.1 a) by unfold cis; rw [mul_comm]]
    simp
  simp only [e]
  have hp : Measurable fun p : goodPaths => p.1.1 := measurable_fst.comp measurable_subtype_coe
  refine ((ContinuousMap.measurable_eval a).comp hp).add ?_
  refine measurable_of_tendsto_metrizable (f := fun n (p : goodPaths) =>
    N21_2Fin.corrC 1 0 0 (a, radOf p.1) (inner n (p.1.1 a))) (fun n => ?_) ?_
  · have h : Measurable (Function.uncurry fun (z : D) (ω : ℝ≥0 × Radial) => N21_2Fin.corrC 1 0 0 ω z.1) :=
      measurable_uncurry_of_continuous_of_measurable
        (u := fun (z : D) (ω : ℝ≥0 × Radial) => N21_2Fin.corrC 1 0 0 ω z.1)
        (fun ω => (N21_2Fin.contOn_corrC 1 0 0 ω).restrict) fun z => N21_2Fin.measurable_corrC 1 0 0 z.2
    have hin : Measurable fun p : goodPaths => (⟨inner n (p.1.1 a), inner_mem n _⟩ : D) :=
      ((measurable_inner_eval n).comp
        ((measurable_const : Measurable fun _ : goodPaths => a).prodMk hp)).subtype_mk
    exact (h.comp (hin.prodMk ((measurable_const : Measurable fun _ : goodPaths => a).prodMk
      (measurable_radOf.comp measurable_subtype_coe))) :)
  · refine tendsto_pi_nhds.2 fun p => ?_
    have hA := allGen_good p
    have hcov := radialCoverLog_spec hA.cont (hA.gen0 a)
    have h := (hcov.1 (cis (p.1.1 a)) (cis_mem_closure _)).tendsto.comp (tendsto_inner (p.1.1 a))
    refine ((Complex.continuous_im.tendsto _).comp h).congr fun n => ?_
    simp only [Function.comp_apply, N21_2Fin.corrC, N21_2Fin.radC_of_mem (radOf_mem p.1)]
    rw [coverLog_eq_logRatio hA a (inner_mem n _)]
    simp [radOf, Radial.inv]

/-- the ray from a point of the disk field is a measurable function of the field -/
theorem measurable_ray {k : ℝ} (hk : flowing k) (hpg : PlaneGraph (.flow k 0 0)) (s β : ℝ) (c z : ℂ) {δ η ε : ℝ}
    (hz : z ∈ Metric.ball c δ) (h1 : δ < η) (h2 : η < ε) (hD : Metric.ball c ε ⊆ D)
    (hβ : ∀ u ∈ Metric.ball c ε, 0 < (u * Complex.exp (-((β : ℝ) : ℂ) * Complex.I)).re) :
    Measurable fun φ : Fld dWin =>
      ray k s β (win (Metric.ball c δ)) (win (Metric.ball c η)) (win (Metric.ball c ε)) z φ := by
  obtain ⟨F, hF, -, hae⟩ := ray_member_of_planeGraph k hk hpg c z hz h1 h2
  have hex : ∃ F : Fld (around (win (Metric.ball c η)) z) → Curve, Measurable F ∧
      ∀ᵐ x ∂exitJoint (.flow k 0 0) (fun _ => 0) (around (win (Metric.ball c δ)) z)
        (around (win (Metric.ball c ε)) z),
        F (restrictField (around (win (Metric.ball c η)) z) x.2) = x.1.exitPath (around (win (Metric.ball c δ)) z) :=
    ⟨F, hF, hae⟩
  have hm := (Classical.epsilon_spec hex).1
  have hη : Metric.ball c η ⊆ Metric.ball c ε := Metric.ball_subset_ball h2.le
  have hmaps : MapsTo (fun w : ℂ => w + z) (points (around (win (Metric.ball c η)) z))
      (points (win (Metric.ball c η))) := by
    intro w hw
    rw [around_disc, points_disc] at hw
    rw [points_disc]
    rw [Metric.mem_ball, dist_eq_norm] at hw ⊢
    rwa [sub_sub_eq_add_sub] at hw
  have hb : ContinuousOn (fun ζ => s * argAt β ζ) (points (win (Metric.ball c η))) := by
    rw [points_disc]
    refine continuousOn_const.mul fun u hu => ContinuousAt.continuousWithinAt ?_
    unfold argAt
    refine continuousAt_const.add ?_
    exact ContinuousAt.comp (f := fun u : ℂ => u * Complex.exp (-(β : ℂ) * Complex.I))
      (Complex.continuousAt_arg (Or.inl (hβ u (hη hu)))) (by fun_prop)
  have hp : Measurable (pullAdd (win (Metric.ball c η)) id (fun ζ => s * argAt β ζ) :
      Fld dWin → Fld (win (Metric.ball c η))) := by
    refine N25_6.measurable_pullAdd_window differentiableOn_id (injOn_id _) ?_ hb
    rw [points_disc, N21_1Pair.points_diskWin]
    exact hη.trans hD
  unfold ray
  exact (N26_3Fin.measurable_mapCurve (N30_2Trace.continuous_translate z)).comp
    (hm.comp ((N25_1.measurable_moveField z 0 hmaps).comp hp))

/-- the first time at which the gap of a pair of paths is `b`, capped at `T` -/
def tauOf (b : ℝ) (T : ℝ≥0) (p : Path × Path) : ℝ≥0 := N20_1.levelStop b 0 T (radOf p)

theorem levelStop_eq_tauOf {b : ℝ} {T : ℝ≥0} (r : Radial) (p : Path × Path) (hW : r.W = p.1) (hV : r.V 0 = p.2) :
    N20_1.levelStop b 0 T r = tauOf b T p := by
  have h : r.oneGap = (radOf p).oneGap := by
    funext t
    simp [Radial.oneGap, radOf, hW, hV]
  unfold tauOf N20_1.levelStop
  rw [h]

theorem measurable_tauOf (b : ℝ) (T : ℝ≥0) : Measurable (tauOf b T) := by
  refine measurable_of_Iic fun t => ?_
  by_cases ht : T ≤ t
  · have e : tauOf b T ⁻¹' Iic t = univ :=
      eq_univ_of_forall fun p => (N20_1.levelStop_le b 0 T (radOf p)).trans ht
    rw [e]
    exact MeasurableSet.univ
  · have hc : ∀ p : Path × Path, Continuous (radOf p).oneGap := fun p => by
      change Continuous fun t => (radOf p).V 0 t - (radOf p).W t
      exact ((radOf_mem p).2 0).sub (radOf_mem p).1
    have e : tauOf b T ⁻¹' Iic t =
        Prod.snd '' {x : Icc (0 : ℝ≥0) t × (Path × Path) | x.2.2 x.1.1 - x.2.1 x.1.1 = b} := by
      ext p
      change N20_1.levelStop b 0 T (radOf p) ≤ t ↔ _
      rw [N20_1.levelStop_le_iff (hc p) (not_le.1 ht)]
      constructor
      · rintro ⟨u, hu, h⟩
        exact ⟨(⟨u, hu⟩, p), h, rfl⟩
      · rintro ⟨⟨u, q⟩, h, rfl⟩
        exact ⟨u.1, u.2, h⟩
    rw [e]
    refine IsClosed.measurableSet (isClosedMap_snd_of_compactSpace _ (isClosed_eq ?_ continuous_const))
    have h1 : Continuous fun x : Icc (0 : ℝ≥0) t × (Path × Path) => x.2.2 x.1.1 :=
      (continuous_snd.comp continuous_snd).eval (continuous_subtype_val.comp continuous_fst)
    have h2 : Continuous fun x : Icc (0 : ℝ≥0) t × (Path × Path) => x.2.1 x.1.1 :=
      (continuous_fst.comp continuous_snd).eval (continuous_subtype_val.comp continuous_fst)
    exact h1.sub h2

/-- the path of the tip over the window `[a,b]` -/
def winC (a b : ℝ) (p : goodPaths) : C(unitInterval, Sph) :=
  ⟨fun u => pt (radialTip (fun t => p.1.1 t) (a + (b - a) * (u : ℝ)).toNNReal),
    OnePoint.continuous_coe.comp ((continuous_tip_good p).comp (continuous_real_toNNReal.comp (by fun_prop)))⟩

/-- the tip over the window `[a,b]`, as a curve -/
def windowCurve (W : Angle) (a b : ℝ) : Curve :=
  Curve.ofFun fun u => pt (radialTip W (a + (b - a) * u).toNNReal)

theorem windowCurve_eq (a b : ℝ) (p : goodPaths) :
    windowCurve (fun t => p.1.1 t) a b = Curve.ofRaw (winC a b p) := by
  unfold windowCurve Curve.ofFun
  congr 1
  have hex : ∃ g : RawCurve, ∀ u : unitInterval,
      g u = pt (radialTip (fun t => p.1.1 t) (a + (b - a) * (u : ℝ)).toNNReal) :=
    ⟨winC a b p, fun _ => rfl⟩
  exact ContinuousMap.ext fun u => Classical.epsilon_spec hex u

theorem measurable_windowCurve (a b : ℝ) : Measurable fun p : goodPaths => windowCurve (fun t => p.1.1 t) a b := by
  simp only [windowCurve_eq]
  have h : ∀ u : unitInterval, Measurable fun p : goodPaths => (winC a b p) u := by
    intro u
    have h1 : Measurable fun p : goodPaths =>
        radialTip (fun t => p.1.1 t) (a + (b - a) * (u : ℝ)).toNNReal :=
      (measurable_tip_good.comp ((measurable_const :
        Measurable fun _ : goodPaths => (a + (b - a) * (u : ℝ)).toNNReal).prodMk measurable_id) :)
    have h2 : Measurable (pt : ℂ → Sph) := OnePoint.continuous_coe.measurable
    exact (h2.comp h1 :)
  have h3 : Measurable fun p : goodPaths => winC a b p := ContinuousMap.measurable_iff_eval.2 h
  exact (CurveBorel.continuous_ofRaw.measurable.comp h3 :)

/-- the conditions on the discs which do not involve the line -/
def ItemConst (Ω : Set ℂ) (z c : ℂ) (δ η ε β : ℚ) : Prop :=
  (δ : ℝ) < η ∧ (η : ℝ) < ε ∧ Metric.ball c ε ⊆ Ω ∧ z ∈ Metric.ball c δ ∧
    ∀ ζ ∈ Metric.ball c ε, 0 < (ζ * Complex.exp (-(((β : ℝ)) : ℂ) * Complex.I)).re

/-- the clause of following at one time, with rational data only -/
def ClauseQ (k s : ℝ) (Ω : Set ℂ) (Z : ℕ → ℂ) (W : Angle) (φ : Fld dWin) (t : ℝ≥0) : Prop :=
  ∀ m : ℕ, ∃ (n : ℕ) (cx cy δ η ε β a b : ℚ),
    ItemConst Ω (Z n) ((cx : ℂ) + (cy : ℂ) * Complex.I) δ η ε β ∧ 0 < (a : ℝ) ∧ (a : ℝ) < t ∧ (t : ℝ) < b ∧
      (t : ℝ) - 1 / ((m : ℝ) + 1) < a ∧ (b : ℝ) < t + 1 / ((m : ℝ) + 1) ∧
      dist ((cx : ℂ) + (cy : ℂ) * Complex.I) (radialTip W t) + (ε : ℝ) < 1 / ((m : ℝ) + 1) ∧
      |(β : ℝ) - (radialCoverTip W (a : ℝ).toNNReal).re| < 1 / ((m : ℝ) + 1) ∧
      (windowCurve W a b).subarc (ray k s β (win (Metric.ball ((cx : ℂ) + (cy : ℂ) * Complex.I) δ))
        (win (Metric.ball ((cx : ℂ) + (cy : ℂ) * Complex.I) η))
        (win (Metric.ball ((cx : ℂ) + (cy : ℂ) * Complex.I) ε)) (Z n) φ)

theorem clause_of_clauseQ {k s : ℝ} {Ω : Set ℂ} {Z : ℕ → ℂ} {W : Angle} {φ : Fld dWin} {t : ℝ≥0}
    (h : ClauseQ k s Ω Z W φ t) : Clause k s Ω Z W φ t := by
  intro N hN e he
  obtain ⟨r0, hr0, hb⟩ := Metric.mem_nhds_iff.1 hN
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt (lt_min hr0 he)
  have hmr : 1 / ((m : ℝ) + 1) < r0 := hm.trans_le (min_le_left _ _)
  have hme : 1 / ((m : ℝ) + 1) < e := hm.trans_le (min_le_right _ _)
  obtain ⟨n, cx, cy, δ, η, ε, β, a, b, ⟨h1, h2, h3, h4, h5⟩, ha0, hat, htb, hta, hbt, hd, hβ, hsub⟩ := h m
  refine ⟨n, (cx : ℂ) + (cy : ℂ) * Complex.I, δ, η, ε, β, a, b, ⟨cx, cy, rfl⟩, by exact_mod_cast h1,
    by exact_mod_cast h2, subset_inter (fun z hz => hb ?_) h3, h4, ha0, hat, htb, by linarith, by linarith,
    hβ.trans hme, h5, hsub⟩
  rw [Metric.mem_ball] at hz ⊢
  calc dist z (radialTip W t)
      ≤ dist z ((cx : ℂ) + (cy : ℂ) * Complex.I) + dist ((cx : ℂ) + (cy : ℂ) * Complex.I) (radialTip W t) :=
        dist_triangle _ _ _
    _ < r0 := by linarith

theorem clauseQ_of_clause {k s : ℝ} {Ω : Set ℂ} {Z : ℕ → ℂ} {W : Angle} (hA : AllGen W) {φ : Fld dWin} {t : ℝ≥0}
    (h : Clause k s Ω Z W φ t) : ClauseQ k s Ω Z W φ t := by
  intro m
  set r : ℝ := 1 / ((m : ℝ) + 1) with hr
  have hr0 : 0 < r := by positivity
  obtain ⟨n, c, δ, η, ε, β, a, b, ⟨cx, cy, rfl⟩, hδη, hηε, hball, hZ, ha0, hat, htb, hta, hbt, hβ, hh, hsub⟩ :=
    h (Metric.ball (radialTip W t) (r / 4)) (Metric.ball_mem_nhds _ (by positivity)) r hr0
  set c : ℂ := (cx : ℂ) + (cy : ℂ) * Complex.I with hc
  have hδη' : (δ : ℝ) < η := by exact_mod_cast hδη
  have hηε' : (η : ℝ) < ε := by exact_mod_cast hηε
  have hδ0 : (0 : ℝ) < δ := lt_of_le_of_lt dist_nonneg (Metric.mem_ball.1 hZ)
  have hε0 : (0 : ℝ) < ε := by linarith
  have hcb : dist c (radialTip W t) < r / 4 :=
    Metric.mem_ball.1 (hball (Metric.mem_ball_self hε0)).1
  have hεr : (ε : ℝ) < r / 3 := by
    have hmem : ∀ x : ℝ, |x| < (ε : ℝ) → dist (c + (x : ℂ)) (radialTip W t) < r / 4 := by
      intro x hx
      refine Metric.mem_ball.1 (hball (Metric.mem_ball.2 ?_)).1
      rwa [dist_eq_norm, add_sub_cancel_left, Complex.norm_real, Real.norm_eq_abs]
    have h1 := hmem (3 / 4 * ε) (by rw [abs_of_pos (by positivity)]; linarith)
    have h2 := hmem (-(3 / 4 * ε)) (by rw [abs_neg, abs_of_pos (by positivity)]; linarith)
    have h3 : dist (c + ((3 / 4 * ε : ℝ) : ℂ)) (c + ((-(3 / 4 * ε) : ℝ) : ℂ)) = 3 / 2 * ε := by
      rw [dist_add_left, Complex.isometry_ofReal.dist_eq, Real.dist_eq,
        abs_of_pos (by linarith)]
      ring
    have h4 := dist_triangle_right (c + ((3 / 4 * ε : ℝ) : ℂ)) (c + ((-(3 / 4 * ε) : ℝ) : ℂ)) (radialTip W t)
    linarith
  -- rational ends
  have hcov : Continuous fun x : ℝ => |(β : ℝ) - (radialCoverTip W x.toNNReal).re| :=
    (continuous_const.sub (Complex.continuous_re.comp
      ((continuous_coverTip hA).comp continuous_real_toNNReal))).abs
  have hopen : IsOpen {x : ℝ | |(β : ℝ) - (radialCoverTip W x.toNNReal).re| < r} :=
    isOpen_lt hcov continuous_const
  obtain ⟨d, hd, hdb⟩ := Metric.isOpen_iff.1 hopen a hβ
  obtain ⟨a', ha'1, ha'2⟩ := exists_rat_btwn (show a < min (t : ℝ) (a + d) from
    lt_min hat (by linarith))
  obtain ⟨b', hb'1, hb'2⟩ := exists_rat_btwn (show (t : ℝ) < b from htb)
  have ha't : (a' : ℝ) < t := ha'2.trans_le (min_le_left _ _)
  have ha'd : (a' : ℝ) < a + d := ha'2.trans_le (min_le_right _ _)
  have hβ' : |(β : ℝ) - (radialCoverTip W (a' : ℝ).toNNReal).re| < r := hdb (by
    rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (by linarith)]
    linarith)
  have hab : a < b := hat.trans htb
  have hsub' : (windowCurve W a' b').subarc (windowCurve W a b) := by
    set F : ℝ → Sph := fun u => pt (radialTip W (a + (b - a) * u).toNNReal) with hF
    have hFc : ContinuousOn F unitInterval :=
      (OnePoint.continuous_coe.comp (hA.tip0.comp (continuous_real_toNNReal.comp (by fun_prop)))).continuousOn
    have hba : 0 < b - a := by linarith
    have h1 := N79_1SubarcKit.ofFun_window_subarc hFc (α := (a' - a) / (b - a)) (β := (b' - a) / (b - a))
      (div_nonneg (by linarith) hba.le) (div_le_div_of_nonneg_right (by linarith) hba.le)
      (by rw [div_le_one hba]; linarith)
    have e : (fun u => F ((a' - a) / (b - a) + ((b' - a) / (b - a) - (a' - a) / (b - a)) * u)) =
        fun u => pt (radialTip W ((a' : ℝ) + ((b' : ℝ) - a') * u).toNNReal) := by
      funext u
      simp only [hF]
      congr 3
      field_simp
      ring
    rw [e] at h1
    exact h1
  refine ⟨n, cx, cy, δ, η, ε, β, a', b', ⟨hδη', hηε', fun z hz => (hball hz).2, hZ, hh⟩, by linarith, ha't, hb'1,
    by linarith, by linarith, by rw [← hc]; linarith, hβ', ?_⟩
  obtain ⟨p, hp, p', hp', e⟩ := hsub
  rw [show windowCurve W a b = _ from e.symm] at hsub'
  have h3 := N79_1SubarcKit.subarc_of_subarc_window (N17_2Window.continuous_run _).continuousOn hp.1 hp'.1 hp'.2 hsub'
  refine Eq.mp (congrArg _ ?_) h3
  refine Eq.trans ?_ (N1_1.part_zero_one _)
  unfold Curve.part
  simp [hc]

theorem measurable_prop_subarc {α : Type*} [MeasurableSpace α] {f g : α → Curve} (hf : Measurable f)
    (hg : Measurable g) : Measurable fun x => (f x).subarc (g x) :=
  measurableSet_setOf.1 (N79_1SubarcKit.measurableSet_subarc.preimage (hf.prodMk hg))

theorem measurable_prop_lt {α : Type*} [MeasurableSpace α] {f g : α → ℝ} (hf : Measurable f)
    (hg : Measurable g) : Measurable fun x => f x < g x :=
  measurableSet_setOf.1 (measurableSet_lt hf hg)

attribute [local irreducible] windowCurve ray radialCoverTip radialTip

set_option maxHeartbeats 1000000 in
/-- the set of the data at which the countable clause holds is Borel -/
theorem measurable_clauseQ {k : ℝ} (hk : flowing k) (hpg : PlaneGraph (.flow k 0 0)) (s : ℝ) {Ω : Set ℂ}
    (hΩD : Ω ⊆ D) (Z : ℕ → ℂ) :
    Measurable fun x : ℝ≥0 × goodPaths × Fld dWin =>
      ClauseQ k s Ω Z (fun u => x.2.1.1.1 u) x.2.2 x.1 := by
  unfold ClauseQ
  refine Measurable.forall fun m => Measurable.exists fun n => Measurable.exists fun cx =>
    Measurable.exists fun cy => Measurable.exists fun δ => Measurable.exists fun η =>
    Measurable.exists fun ε => Measurable.exists fun β => Measurable.exists fun a =>
    Measurable.exists fun b => ?_
  by_cases hI : ItemConst Ω (Z n) ((cx : ℂ) + (cy : ℂ) * Complex.I) δ η ε β
  swap
  · simp only [hI, false_and]
    exact measurable_const
  simp only [hI, true_and]
  have ht : Measurable fun x : ℝ≥0 × goodPaths × Fld dWin => (x.1 : ℝ) :=
    measurable_coe_nnreal_real.comp measurable_fst
  have hw : Measurable fun x : ℝ≥0 × goodPaths × Fld dWin => x.2.1 := measurable_fst.comp measurable_snd
  have htip : Measurable fun x : ℝ≥0 × goodPaths × Fld dWin => radialTip (fun u => x.2.1.1.1 u) x.1 :=
    measurable_tip_good.comp (measurable_fst.prodMk hw)
  have hcov : Measurable fun x : ℝ≥0 × goodPaths × Fld dWin =>
      (radialCoverTip (fun u => x.2.1.1.1 u) (a : ℝ).toNNReal).re := (measurable_coverTip_good _).comp hw
  obtain ⟨h1, h2, h3, h4, h5⟩ := hI
  have hray : Measurable fun x : ℝ≥0 × goodPaths × Fld dWin =>
      ray k s β (win (Metric.ball ((cx : ℂ) + (cy : ℂ) * Complex.I) δ))
        (win (Metric.ball ((cx : ℂ) + (cy : ℂ) * Complex.I) η))
        (win (Metric.ball ((cx : ℂ) + (cy : ℂ) * Complex.I) ε)) (Z n) x.2.2 :=
    (measurable_ray hk hpg s β _ (Z n) h4 h1 h2 (h3.trans hΩD) h5).comp (measurable_snd.comp measurable_snd)
  have hc : ∀ r : ℝ, Measurable fun _ : ℝ≥0 × goodPaths × Fld dWin => r := fun _ => measurable_const
  have c1 := measurable_prop_lt (hc (a : ℝ)) ht
  have c2 := measurable_prop_lt ht (hc (b : ℝ))
  have c3 := measurable_prop_lt (ht.sub_const (1 / ((m : ℝ) + 1))) (hc (a : ℝ))
  have c4 := measurable_prop_lt (hc (b : ℝ)) (ht.add_const (1 / ((m : ℝ) + 1)))
  have hdist : Measurable fun x : ℝ≥0 × goodPaths × Fld dWin =>
      dist ((cx : ℂ) + (cy : ℂ) * Complex.I) (radialTip (fun u => x.2.1.1.1 u) x.1) + (ε : ℝ) :=
    ((measurable_const : Measurable fun _ : ℝ≥0 × goodPaths × Fld dWin =>
      (cx : ℂ) + (cy : ℂ) * Complex.I).dist htip).add_const _
  have c5 := measurable_prop_lt hdist (hc (1 / ((m : ℝ) + 1)))
  have habs : Measurable fun x : ℝ≥0 × goodPaths × Fld dWin =>
      |(β : ℝ) - (radialCoverTip (fun u => x.2.1.1.1 u) (a : ℝ).toNNReal).re| :=
    continuous_abs.measurable.comp ((hc (β : ℝ)).sub hcov)
  have c6 := measurable_prop_lt habs (hc (1 / ((m : ℝ) + 1)))
  have c7 := measurable_prop_subarc (((measurable_windowCurve (a : ℝ) b).comp hw :)) hray
  exact measurable_const.and (c1.and (c2.and (c3.and (c4.and (c5.and (c6.and c7))))))


/-- the one force point words whose gap is `x` -/
def gapWords (x ρ : ℝ) : Set CircleWord := {a | a.data = [(a.w + x - 2 * π, ρ, 1)]}

theorem measurableSet_gapWords (x ρ : ℝ) : MeasurableSet (gapWords x ρ) := by
  have h1 : Measurable fun a : CircleWord => (a.w, a.data) := comap_measurable _
  have h2 : Measurable fun l : List (ℝ × ℝ × ℤ) => fun i : ℕ => l[i]? := comap_measurable _
  have hf : ∀ i : ℕ, Measurable fun a : CircleWord => a.data[i]? := fun i =>
    ((measurable_pi_apply i).comp (h2.comp (measurable_snd.comp h1)) :)
  have hget : Measurable fun o : Option (ℝ × ℝ × ℤ) => o.getD (0, 0, 0) := by
    intro B hB
    have e : (fun o : Option (ℝ × ℝ × ℤ) => o.getD (0, 0, 0)) ⁻¹' B =
        some '' B ∪ (if (0, 0, 0) ∈ B then {none} else ∅) := by
      ext o
      rcases o with _ | y
      · split_ifs with h <;> simp [h]
      · split_ifs with h <;> simp
    rw [e]
    refine MeasurableSet.union ?_ ?_
    · exact MeasurableSpace.measurableSet_generateFrom (mem_insert_of_mem _ ⟨B, hB, rfl⟩)
    · split_ifs
      · exact MeasurableSpace.measurableSet_generateFrom (mem_insert _ _)
      · exact MeasurableSet.empty
  have hnone : MeasurableSet ({none} : Set (Option (ℝ × ℝ × ℤ))) :=
    MeasurableSpace.measurableSet_generateFrom (mem_insert _ _)
  have h0 : Measurable fun a : CircleWord => (a.data[0]?).getD (0, 0, 0) := hget.comp (hf 0)
  have hw : Measurable fun a : CircleWord => a.w := measurable_fst.comp h1
  have e : gapWords x ρ = (fun a : CircleWord => a.data[1]?) ⁻¹' {none} ∩
      (fun a : CircleWord => a.data[0]?) ⁻¹' {none}ᶜ ∩
      {a | ((a.data[0]?).getD (0, 0, 0)).1 = a.w + x - 2 * π} ∩
      {a | ((a.data[0]?).getD (0, 0, 0)).2.1 = ρ} ∩ {a | ((a.data[0]?).getD (0, 0, 0)).2.2 = 1} := by
    ext a
    simp only [gapWords, mem_ofPred_eq, mem_inter_iff, mem_preimage, mem_singleton_iff, mem_compl_iff]
    rcases a with ⟨w, _ | ⟨d, _ | ⟨d', l⟩⟩⟩
    · simp
    · obtain ⟨d1, d2, d3⟩ := d
      simp [and_assoc]
    · simp
  rw [e]
  refine ((((hf 1) hnone).inter ((hf 0) hnone.compl)).inter ?_).inter ?_ |>.inter ?_
  · exact measurableSet_eq_fun (measurable_fst.comp h0) ((hw.add_const x).sub_const _)
  · exact measurableSet_eq_fun (measurable_fst.comp (measurable_snd.comp h0)) measurable_const
  · exact (measurable_snd.comp (measurable_snd.comp h0)) (measurableSet_singleton (1 : ℤ))

theorem ordered_reciprocal_gap {x ρ : ℝ} (hx : x ∈ Ioo 0 (2 * π)) (w : ℝ) :
    (CircleWord.reciprocal w (w + x - 2 * π) ρ).ordered := by
  have h : ∀ i : (CircleWord.reciprocal w (w + x - 2 * π) ρ).Idx,
      (CircleWord.reciprocal w (w + x - 2 * π) ρ).gap i = x := by
    intro i
    have hi : i = ⟨0, Nat.one_pos⟩ := Fin.ext (by have := i.2; simp [CircleWord.reciprocal] at this; omega)
    subst hi
    change w + x - 2 * π + 2 * π * ((1 : ℤ) : ℝ) - w = x
    push_cast
    ring
  refine ⟨fun i j _ => le_of_eq (by rw [h i, h j]), fun i => ?_⟩
  rw [h i]
  exact ⟨hx.1.le, hx.2.le⟩

theorem legal_reciprocal {w v ρ : ℝ} (hρ : -2 < ρ) (ho : (CircleWord.reciprocal w v ρ).ordered) :
    (CircleWord.reciprocal w v ρ).legal := by
  refine ⟨ho, fun y _ => ?_⟩
  have h : ∀ P : (CircleWord.reciprocal w v ρ).Idx → Prop, ∀ [DecidablePred P],
      -2 < ∑ i, if P i then (CircleWord.reciprocal w v ρ).ρ i else 0 := by
    intro P _
    have e : ∑ i, (if P i then (CircleWord.reciprocal w v ρ).ρ i else 0) =
        if P ⟨0, Nat.one_pos⟩ then ρ else 0 := by
      change ∑ i : Fin 1, _ = _
      rw [Fin.sum_univ_one]
      rfl
    rw [e]
    split_ifs
    · exact hρ
    · norm_num
  exact ⟨h _, h _⟩

/-- **Following the rays after the first time of gap `x`.** -/
theorem ae_follows_after {q C ρ : ℝ} (hq : flowing q) (hpg : PlaneGraph (.flow q 0 0)) (hρ : -2 < ρ)
    {L : CircleWord → Measure DiskPair} (hL : N21_1Parts.DiskKernelsBody q 0 C L) {x : ℝ}
    (hx : x ∈ Ioo 0 (2 * π)) {Ω : Set ℂ} (hΩ : IsOpen Ω) (hΩD : Ω ⊆ D \ {0}) (Z : ℕ → ℂ) (T : ℝ≥0)
    (hG : ∀ w' : ℝ, ∀ Ω' : Set ℂ, IsOpen Ω' → Ω' ⊆ D \ {0} → ∀ Z' : ℕ → ℂ, Ω' ⊆ closure (range Z' ∩ Ω') →
      ∀ᵐ y ∂L (CircleWord.reciprocal w' (w' + x - 2 * π) ρ), ∀ t : ℝ≥0, 0 < t → radialTip y.1.W t ∈ Ω' →
        Clause q ((CircleWord.reciprocal w' (w' + x - 2 * π) ρ).strength q) Ω' Z' y.1.W y.2 t)
    (hZ : Ω ⊆ closure (range Z ∩ Ω)) (w v : ℝ) (ho : (CircleWord.reciprocal w v ρ).ordered) :
    ∀ᵐ y ∂L (CircleWord.reciprocal w v ρ), ∀ t : ℝ≥0,
      y.1.oneGap (N20_1.levelStop (x - 2 * π) 0 T y.1) = x - 2 * π →
      N20_1.levelStop (x - 2 * π) 0 T y.1 < t → radialTip y.1.W t ∈ Ω →
      radialTip y.1.W t ∉ y.1.trace (N20_1.levelStop (x - 2 * π) 0 T y.1) →
      Clause q ((CircleWord.reciprocal w v ρ).strength q) Ω Z y.1.W y.2 t := by
  set a : CircleWord := CircleWord.reciprocal w v ρ with ha
  set σ : ℝ := a.strength q with hσ
  set b : ℝ := x - 2 * π with hb
  set τ : Radial → ℝ≥0 := N20_1.levelStop b 0 T with hτ
  have hprob : IsProbabilityMeasure (L a) := hL.1.2 a ho
  have hkern := hL.2 a ho
  dsimp only at hkern
  obtain ⟨hcoup, -, M, -, hstop⟩ := hkern
  have hΩD' : Ω ⊆ D := hΩD.trans diff_subset
  -- the line
  have hnk : ¬a.killed := by
    have hg : ∀ y : ℝ, -2 < a.atGap y := by
      intro y
      have e : a.atGap y = if a.gap ⟨0, Nat.one_pos⟩ = y then ρ else 0 := by
        change ∑ i : Fin 1, (if a.gap i = y then a.ρ i else 0) = _
        rw [Fin.sum_univ_one]
        rfl
      rw [e]
      split_ifs
      · exact hρ
      · norm_num
    exact fun h => h.elim (fun h => (hg _).not_ge h) (fun h => (hg _).not_ge h)
  have hline : ∀ᵐ r ∂radial q (0 / Real.sqrt q) a, N21_1Pair.radialValidityEvent 1 r ∧
      (Continuous r.W ∧ ∀ i, Continuous (r.V i)) ∧ r.life = ⊤ := by
    filter_upwards [N21_1Pair.ae_radialValidityEvent (μ := 0 / Real.sqrt q) hq.1 ho,
      N21_1Pair.ae_radial_live_cuts (μ := 0 / Real.sqrt q) hq.1 ho hnk,
      N24_1.ae_life_eq_top_of_legal (μ := 0 / Real.sqrt q) hq.1 (legal_reciprocal hρ ho)] with r h1 h2 h3
    exact ⟨h1, h2.1, h3⟩
  have hcontg : ∀ᵐ r ∂radial q (0 / Real.sqrt q) a, Continuous r.oneGap :=
    hline.mono fun r h => (h.2.1.2 0).sub h.2.1.1
  have hfst : (L a).map Prod.fst = radial q (0 / Real.sqrt q) a := hcoup.1
  have hy : ∀ᵐ y ∂L a, N21_1Pair.radialValidityEvent 1 y.1 ∧
      (Continuous y.1.W ∧ ∀ i, Continuous (y.1.V i)) ∧ y.1.life = ⊤ := by
    rw [← hfst] at hline
    exact ae_of_ae_map measurable_fst.aemeasurable hline
  have hrec := N20_1.recordStop_levelStop hcontg b (bot_le : (0 : ℝ≥0) ≤ T)
  obtain ⟨-, -, hGiven⟩ := hstop τ hrec
  have hres : (L a).restrict {y : DiskPair | (τ y.1 : ℝ≥0∞) < y.1.life} = L a :=
    Measure.restrict_eq_self_of_ae_mem (hy.mono fun y h => by
      change (τ y.1 : ℝ≥0∞) < y.1.life
      rw [h.2.2]
      exact ENNReal.coe_lt_top)
  rw [hres] at hGiven
  -- the failure, on the side of the old line
  obtain ⟨tF, hbF, hpF⟩ := (inferInstance : StandardBorelSpace (Fld dWin)).polish
  letI := tF
  haveI := hbF
  haveI := hpF
  haveI := measurableSet_goodPaths.standardBorel
  let tau : ℝ≥0 × goodPaths × Fld dWin → ℝ≥0 := fun X => tauOf b T X.2.1.1
  let tip : ℝ≥0 × goodPaths × Fld dWin → ℝ≥0 → ℂ := fun X u => radialTip (fun t => X.2.1.1.1 t) u
  let S : Set (ℝ≥0 × goodPaths × Fld dWin) := {X |
    X.2.1.1.2 (tau X) - X.2.1.1.1 (tau X) = b ∧ tau X < X.1 ∧ tip X X.1 ∈ Ω ∧
      (∃ k : ℕ, ∀ j : ℚ, 1 / ((k : ℝ) + 1) ≤ dist (tip X X.1) (tip X (min (j : ℝ).toNNReal (tau X)))) ∧
      ¬ClauseQ q σ Ω Z (fun t => X.2.1.1.1 t) X.2.2 X.1}
  have hw : Measurable fun X : ℝ≥0 × goodPaths × Fld dWin => X.2.1 := measurable_fst.comp measurable_snd
  have hpath : Measurable fun X : ℝ≥0 × goodPaths × Fld dWin => X.2.1.1 := measurable_subtype_coe.comp hw
  have htau : Measurable tau := (measurable_tauOf b T).comp hpath
  have heval : Measurable fun z : ℝ≥0 × Path => z.2 z.1 :=
    (continuous_snd.eval continuous_fst : Continuous fun z : ℝ≥0 × Path => z.2 z.1).measurable
  have htipm : ∀ u : ℝ≥0 × goodPaths × Fld dWin → ℝ≥0, Measurable u → Measurable fun X => tip X (u X) :=
    fun u hu => (measurable_tip_good.comp (hu.prodMk hw) :)
  have hS : MeasurableSet S := by
    refine measurableSet_setOf.2 (Measurable.and ?_ (Measurable.and ?_ (Measurable.and ?_ (Measurable.and ?_ ?_))))
    · refine measurableSet_setOf.1 (measurableSet_eq_fun (Measurable.sub ?_ ?_) measurable_const)
      · exact (heval.comp (htau.prodMk (measurable_snd.comp hpath)) :)
      · exact (heval.comp (htau.prodMk (measurable_fst.comp hpath)) :)
    · exact measurableSet_setOf.1 (measurableSet_lt htau measurable_fst)
    · exact measurableSet_setOf.1 (hΩ.measurableSet.preimage (htipm _ measurable_fst))
    · refine Measurable.exists fun k => Measurable.forall fun j => ?_
      exact measurableSet_setOf.1 (measurableSet_le measurable_const
        ((htipm _ measurable_fst).dist (htipm _ (measurable_const.min htau))))
    · exact (measurable_clauseQ hq hpg σ hΩD' Z).not
  let Φ : ℝ≥0 × goodPaths × Fld dWin → ℝ≥0 × (ℚ → ℝ) × (ℚ → ℝ) × Fld dWin × Bool := fun X =>
    (tau X, fun j => X.2.1.1.1 (min (tau X) (j : ℝ).toNNReal), fun j => X.2.1.1.1 (tau X + (j : ℝ).toNNReal),
      (radOf X.2.1.1).rechart σ (chi q) 0 (tau X) X.2.2, true)
  have hΦ : Measurable Φ := by
    refine htau.prodMk ((Measurable.of_eval fun j => ?_).prodMk ((Measurable.of_eval fun j => ?_).prodMk
      (Measurable.prodMk ?_ measurable_const)))
    · exact (heval.comp ((htau.min measurable_const).prodMk (measurable_fst.comp hpath)) :)
    · exact (heval.comp ((htau.add_const _).prodMk (measurable_fst.comp hpath)) :)
    · have h := (N21_2Fin.measurable_rechart σ (chi q) 0).comp
        ((measurable_snd.comp measurable_snd : Measurable fun X : ℝ≥0 × goodPaths × Fld dWin => X.2.2).prodMk
          (htau.prodMk (measurable_radOf.comp hpath)))
      convert h using 1
      funext X
      simp only [Function.comp_apply, N21_2Fin.radC_of_mem (radOf_mem _)]
  have hA : AnalyticSet (Φ '' S) := hS.analyticSet_image hΦ
  -- the reading of the record and of the rest
  let c : (ℝ≥0 × ((ℝ≥0 → ℝ) × (ℕ → ℝ≥0 → ℝ) × ℝ≥0∞) × CircleWord) × (Radial × Fld dWin) →
      ℝ≥0 × (ℚ → ℝ) × (ℚ → ℝ) × Fld dWin × Bool := fun z =>
    (z.1.1, fun j => z.1.2.1.1 (j : ℝ).toNNReal, fun j => z.2.1.W (j : ℝ).toNNReal, z.2.2,
      decide (z.1.2.2 ∈ gapWords x ρ))
  have hc : Measurable c := by
    refine (measurable_fst.comp measurable_fst).prodMk ((Measurable.of_eval fun j => ?_).prodMk
      ((Measurable.of_eval fun j => ?_).prodMk ((measurable_snd.comp measurable_snd).prodMk ?_)))
    · have h1 : Measurable fun z : (ℝ≥0 × ((ℝ≥0 → ℝ) × (ℕ → ℝ≥0 → ℝ) × ℝ≥0∞) × CircleWord) ×
          (Radial × Fld dWin) => z.1.2.1.1 :=
        measurable_fst.comp (measurable_fst.comp (measurable_snd.comp measurable_fst))
      exact (measurable_pi_apply (j : ℝ).toNNReal).comp h1
    · have h1 : Measurable fun z : (ℝ≥0 × ((ℝ≥0 → ℝ) × (ℕ → ℝ≥0 → ℝ) × ℝ≥0∞) × CircleWord) ×
          (Radial × Fld dWin) => z.2.1 := measurable_fst.comp measurable_snd
      exact (N21_2Fin.measurable_radW (j : ℝ).toNNReal).comp h1
    · refine measurable_to_countable' fun d => ?_
      have hm : Measurable fun z : (ℝ≥0 × ((ℝ≥0 → ℝ) × (ℕ → ℝ≥0 → ℝ) × ℝ≥0∞) × CircleWord) ×
          (Radial × Fld dWin) => z.1.2.2 := measurable_snd.comp (measurable_snd.comp measurable_fst)
      have hs := hm (measurableSet_gapWords x ρ)
      cases d
      · have e : (fun z : (ℝ≥0 × ((ℝ≥0 → ℝ) × (ℕ → ℝ≥0 → ℝ) × ℝ≥0∞) × CircleWord) × (Radial × Fld dWin) =>
            decide (z.1.2.2 ∈ gapWords x ρ)) ⁻¹' {false} = ((fun z => z.1.2.2) ⁻¹' gapWords x ρ)ᶜ := by
          ext z
          simp
        rw [e]
        exact hs.compl
      · have e : (fun z : (ℝ≥0 × ((ℝ≥0 → ℝ) × (ℕ → ℝ≥0 → ℝ) × ℝ≥0∞) × CircleWord) × (Radial × Fld dWin) =>
            decide (z.1.2.2 ∈ gapWords x ρ)) ⁻¹' {true} = (fun z => z.1.2.2) ⁻¹' gapWords x ρ := by
          ext z
          simp
        rw [e]
        exact hs
  have : Nonempty (Radial × Fld dWin) := ⟨(radOf (0, 0), 0)⟩
  -- the fibers
  have hfib : ∀ z : ℝ≥0 × ((ℝ≥0 → ℝ) × (ℕ → ℝ≥0 → ℝ) × ℝ≥0∞) × CircleWord,
      ∀ᵐ y' ∂L z.2.2, c (z, y') ∉ Φ '' S := by
    intro z
    by_cases hz : z.2.2 ∈ gapWords x ρ
    swap
    · refine Eventually.of_forall fun y' => ?_
      rintro ⟨X, -, hX⟩
      have h := congrArg (fun p => p.2.2.2.2) hX
      simp only [Φ, c, hz, decide_false] at h
      exact Bool.noConfusion h
    by_cases hex : ∃ X ∈ S, tau X = z.1 ∧
        (fun j : ℚ => X.2.1.1.1 (min (tau X) (j : ℝ).toNNReal)) = fun j : ℚ => z.2.1.1 (j : ℝ).toNNReal
    swap
    · refine Eventually.of_forall fun y' => ?_
      rintro ⟨X, hXS, hX⟩
      exact hex ⟨X, hXS, congrArg (fun p => p.1) hX, congrArg (fun p => p.2.1) hX⟩
    obtain ⟨X0, -, hτ0, hpast0⟩ := hex
    set τ0 : ℝ≥0 := z.1 with hτ0def
    set W0 : Angle := fun t => X0.2.1.1.1 t with hW0
    have hA0 : AllGen W0 := allGen_good X0.2.1
    have hW0c : ContinuousOn (fun r : ℝ => W0 r.toNNReal) (Icc 0 (τ0 : ℝ)) :=
      (hA0.cont.comp continuous_real_toNNReal).continuousOn
    have hg0 : diskGenerated W0 τ0 := hA0.gen0 τ0
    set w' : ℝ := z.2.2.w with hw'
    set a' : CircleWord := CircleWord.reciprocal w' (w' + x - 2 * π) ρ with ha'
    have hza : z.2.2 = a' := by
      have h : z.2.2.data = [(z.2.2.w + x - 2 * π, ρ, 1)] := hz
      rw [ha', hw']
      unfold CircleWord.reciprocal
      rw [← h]
    have ho' : a'.ordered := ordered_reciprocal_gap hx w'
    set F : ℂ → ℂ := radialInv W0 τ0 with hF
    set G : ℂ → ℂ := radialMap W0 τ0 with hGdef
    set U : Set ℂ := radialDomain W0 τ0 with hU
    have hFb : BijOn F D U := hg0.2.2.1
    have hFG : InvOn G F D U := hg0.2.2.2.1
    have hUc : U = connectedComponentIn (D \ radialTip W0 '' Icc 0 τ0) 0 := hg0.2.2.2.2.2
    have hUD : U ⊆ D := by
      intro y hy
      rw [hUc] at hy
      exact (connectedComponentIn_subset _ _ hy).1
    have hUo : IsOpen U := RadGen.isOpen_radialDomain hW0c
    have hGF : ∀ u ∈ D, G (F u) = u := fun u hu => hFG.1 hu
    have hFG' : ∀ y ∈ U, F (G y) = y := fun y hy => hFG.2 hy
    have hGU : ∀ y ∈ U, G y ∈ D := by
      intro y hy
      obtain ⟨u, hu, rfl⟩ := hFb.surjOn hy
      rwa [hGF u hu]
    have hGd : ContinuousOn G U := fun y hy =>
      (N21_1Pair.radialMap_deriv_inverse hW0c hy).differentiableAt.continuousAt.continuousWithinAt
    have hF0 : F 0 = 0 := radialInv_zero hW0c
    set Ω' : Set ℂ := G '' (Ω ∩ U) with hΩ'
    have hΩ'o : IsOpen Ω' := by
      have e : Ω' = D ∩ F ⁻¹' (Ω ∩ U) := by
        ext y
        constructor
        · rintro ⟨u, hu, rfl⟩
          exact ⟨hGU u hu.2, by rw [mem_preimage, hFG' u hu.2]; exact hu⟩
        · rintro ⟨h1, h2⟩
          exact ⟨F y, h2, hGF y h1⟩
      rw [e]
      exact (hg0.1.mono subset_closure).isOpen_inter_preimage Metric.isOpen_ball (hΩ.inter hUo)
    have hΩ'D : Ω' ⊆ D \ {0} := by
      rintro y ⟨u, hu, rfl⟩
      refine ⟨hGU u hu.2, fun h => (hΩD hu.1).2 ?_⟩
      rw [mem_singleton_iff] at h ⊢
      rw [← hFG' u hu.2, h, hF0]
    set Z' : ℕ → ℂ := fun n => if Z n ∈ U then G (Z n) else 0 with hZ'
    have hZ'd : Ω' ⊆ closure (range Z' ∩ Ω') := by
      rintro y ⟨u, hu, rfl⟩
      have hu' : u ∈ closure (range Z ∩ Ω ∩ U) := by
        have h := mem_closure_iff.2 fun V hV huV => by
          obtain ⟨p, hp, hpZ⟩ := mem_closure_iff.1 (hZ hu.1) (V ∩ U) (hV.inter hUo) ⟨huV, hu.2⟩
          exact (⟨p, hp.1, hpZ, hp.2⟩ : (V ∩ (range Z ∩ Ω ∩ U)).Nonempty)
        exact h
      have h1 : ContinuousWithinAt G (range Z ∩ Ω ∩ U) u := (hGd u hu.2).mono inter_subset_right
      refine closure_mono ?_ (h1.mem_closure_image hu')
      rintro _ ⟨p, ⟨⟨⟨n, rfl⟩, hpΩ⟩, hpU⟩, rfl⟩
      exact ⟨⟨n, ite_eq_left hpU⟩, ⟨Z n, ⟨hpΩ, hpU⟩, rfl⟩⟩
    have h1 := hG w' Ω' hΩ'o hΩ'D Z' hZ'd
    have hkern' := hL.2 a' ho'
    dsimp only at hkern'
    have hcoup' := hkern'.1
    have h2 : ∀ᵐ y' ∂L a', Charts q σ G (fun u => -(logDeriv D F (-(τ0 : ℝ)) (G u)).im) Z y'.2 := by
      have h := ae_charts hq hpg σ G (fun u => -(logDeriv D F (-(τ0 : ℝ)) (G u)).im) Z (a'.harmonic q C)
        (by rw [N21_1Pair.points_diskWin]; exact N24_2Fin.harmonic_word a' q C)
      have hsnd : (L a').map Prod.snd = gffLaw dWin (a'.harmonic q C) := hcoup'.2
      rw [← hsnd] at h
      exact ae_of_ae_map measurable_snd.aemeasurable h
    have h3 : ∀ᵐ y' ∂L a', Continuous y'.1.W := by
      have hnk' : ¬a'.killed := by
        have hg : ∀ y : ℝ, -2 < a'.atGap y := by
          intro y
          have e : a'.atGap y = if a'.gap ⟨0, Nat.one_pos⟩ = y then ρ else 0 := by
            change ∑ i : Fin 1, (if a'.gap i = y then a'.ρ i else 0) = _
            rw [Fin.sum_univ_one]
            rfl
          rw [e]
          split_ifs
          · exact hρ
          · norm_num
        exact fun h => h.elim (fun h => (hg _).not_ge h) (fun h => (hg _).not_ge h)
      have h := N21_1Pair.ae_radial_live_cuts (μ := 0 / Real.sqrt q) hq.1 ho' hnk'
      have hfst' : (L a').map Prod.fst = radial q (0 / Real.sqrt q) a' := hcoup'.1
      rw [← hfst'] at h
      exact (ae_of_ae_map measurable_fst.aemeasurable h).mono fun y h => h.1.1
    rw [hza]
    filter_upwards [h1, h2, h3] with y' hy1 hy2 hy3
    rintro ⟨X, ⟨-, hτt, hmem, ⟨k, hk⟩, hnot⟩, hX⟩
    have e1 : tau X = τ0 := congrArg (fun p => p.1) hX
    have e2 : (fun j : ℚ => X.2.1.1.1 (min (tau X) (j : ℝ).toNNReal)) = fun j : ℚ => z.2.1.1 (j : ℝ).toNNReal :=
      congrArg (fun p => p.2.1) hX
    have e3 : (fun j : ℚ => X.2.1.1.1 (tau X + (j : ℝ).toNNReal)) = fun j : ℚ => y'.1.W (j : ℝ).toNNReal :=
      congrArg (fun p => p.2.2.1) hX
    have e4 : (radOf X.2.1.1).rechart σ (chi q) 0 (tau X) X.2.2 = y'.2 := congrArg (fun p => p.2.2.2.1) hX
    set W : Angle := fun t => X.2.1.1.1 t with hW
    have hAW : AllGen W := allGen_good X.2.1
    have hdense : DenseRange fun j : ℚ => (j : ℝ).toNNReal :=
      (Function.Surjective.denseRange fun u : ℝ≥0 => ⟨(u : ℝ), Real.toNNReal_coe⟩).comp
        Rat.denseRange_cast continuous_real_toNNReal
    have hpre : EqOn W W0 (Iic τ0) := by
      have h : (fun u => W (min τ0 u)) = fun u => W0 (min τ0 u) := by
        refine hdense.equalizer (hAW.cont.comp (continuous_const.min continuous_id))
          (hA0.cont.comp (continuous_const.min continuous_id)) (funext fun j => ?_)
        have h5 := congrFun e2 j
        have h6 := congrFun hpast0 j
        rw [e1] at h5
        rw [hτ0] at h6
        exact h5.trans h6.symm
      intro u hu
      have h5 := congrFun h u
      rwa [min_eq_right (show u ≤ τ0 from hu)] at h5
    have hshift : y'.1.W = shiftW W τ0 := by
      refine hdense.equalizer hy3 (continuous_shiftW hAW.cont τ0) (funext fun j => ?_)
      have h5 := congrFun e3 j
      rw [e1] at h5
      exact h5.symm
    have hGW : radialMap W τ0 = G := radialMap_eq_of_prefix hpre
    have hFW : radialInv W τ0 = F := radialInv_eq_of_prefix hpre
    have hUW : radialDomain W τ0 = U := radialDomain_eq_of_prefix hpre
    have hτt' : τ0 < X.1 := e1 ▸ hτt
    have hyn : radialTip W X.1 ∉ radialTip W '' Icc 0 τ0 := by
      rintro ⟨u, hu, h⟩
      have hcl : IsClosed {s : ℝ≥0 | 1 / ((k : ℝ) + 1) ≤ dist (radialTip W X.1) (radialTip W (min s τ0))} :=
        isClosed_le continuous_const
          (continuous_const.dist (hAW.tip0.comp (continuous_id.min continuous_const)))
      have hsub : range (fun j : ℚ => (j : ℝ).toNNReal) ⊆
          {s : ℝ≥0 | 1 / ((k : ℝ) + 1) ≤ dist (radialTip W X.1) (radialTip W (min s τ0))} := by
        rintro _ ⟨j, rfl⟩
        have h5 := hk j
        rw [e1] at h5
        exact h5
      have h6 := hcl.closure_subset_iff.2 hsub (hdense u)
      rw [mem_ofPred_eq, min_eq_left hu.2, h, dist_self] at h6
      exact absurd h6 (not_le.2 (by positivity))
    have hφ' : y'.2 = pullAdd dWin (radialInv W τ0)
        (fun u => σ * (logRatio D (radialInv W τ0) (-(τ0 : ℝ)) u).im -
          chi q * (logDeriv D (radialInv W τ0) (-(τ0 : ℝ)) u).im) X.2.2 := by
      rw [← e4, e1]
      unfold Radial.rechart
      congr 1
      funext u
      simp only [zero_mul, add_zero]
      rfl
    have hcl : Clause q σ Ω Z W X.2.2 X.1 := by
      refine clause_of_rest hAW hτt' hΩ hΩD Z X.2.2 y'.2 hφ' hmem hyn ?_ ?_
      · rw [hGW, hFW]
        exact hy2
      · rw [hGW, hUW]
        intro htip
        have h5 := hy1 (X.1 - τ0) (tsub_pos_of_lt hτt') (hshift ▸ htip)
        rw [hshift] at h5
        have es : a'.strength q = σ := rfl
        rw [es] at h5
        exact h5
    exact hnot (clauseQ_of_clause hAW hcl)
  have hmain := N79_1GivenNull.ae_of_given_analytic hGiven hc hA (Eventually.of_forall hfib)
  filter_upwards [hmain, hy] with y hny hyy t hgap hlt hmem hnot
  have hgood : ((⟨y.1.W, hyy.2.1.1⟩ : Path), (⟨y.1.V 0, hyy.2.1.2 0⟩ : Path)) ∈ goodPaths := by
    change N21_1Pair.radialValidityEvent 1 (radOf _)
    exact (validity_congr (radOf (⟨y.1.W, hyy.2.1.1⟩, ⟨y.1.V 0, hyy.2.1.2 0⟩)) y.1 rfl rfl hyy.2.2.symm).2 hyy.1
  set p : goodPaths := ⟨_, hgood⟩ with hp
  have hτp : tauOf b T p.1 = τ y.1 := (levelStop_eq_tauOf y.1 p.1 rfl rfl).symm
  by_contra hncl
  refine hny ⟨(t, p, y.2), ?_, ?_⟩
  · refine ⟨?_, ?_, hmem, ?_, ?_⟩
    · change y.1.V 0 (tauOf b T p.1) - y.1.W (tauOf b T p.1) = b
      rw [hτp]
      exact hgap
    · change tauOf b T p.1 < t
      rw [hτp]
      exact hlt
    · have hcomp : IsCompact (radialTip y.1.W '' Icc 0 (τ y.1)) :=
        isCompact_Icc.image (allGen_good p).tip0
      obtain ⟨d, hd, hball⟩ := Metric.isOpen_iff.1 hcomp.isClosed.isOpen_compl _ hnot
      obtain ⟨k, hk⟩ := exists_nat_one_div_lt hd
      refine ⟨k, fun j => ?_⟩
      change _ ≤ dist (radialTip y.1.W t) (radialTip y.1.W (min (j : ℝ).toNNReal (tauOf b T p.1)))
      rw [hτp]
      refine hk.le.trans (not_lt.1 fun h => ?_)
      exact hball (Metric.mem_ball'.2 h) ⟨_, ⟨bot_le, min_le_right _ _⟩, rfl⟩
    · exact fun h => hncl (clause_of_clauseQ h)
  · change Φ (t, p, y.2) = c (y.1.record a (τ y.1), (y.1.rest (τ y.1), y.1.rechart σ (chi q) 0 (τ y.1) y.2))
    have hW : (radOf p.1).rechart σ (chi q) 0 (τ y.1) y.2 = y.1.rechart σ (chi q) 0 (τ y.1) y.2 := rfl
    have hgw : y.1.atCut a (τ y.1) ∈ gapWords x ρ := by
      have h : y.1.V 0 (τ y.1) = y.1.W (τ y.1) + x - 2 * π := by
        have h' : y.1.V 0 (τ y.1) - y.1.W (τ y.1) = b := hgap
        rw [hb] at h'
        linarith
      change List.ofFn (fun i : Fin 1 => (y.1.V i.val (τ y.1), a.ρ i, a.turns i)) =
        [(y.1.W (τ y.1) + x - 2 * π, ρ, 1)]
      rw [List.ofFn_succ, List.ofFn_zero, ← h]
      rfl
    have htX : tau (t, p, y.2) = τ y.1 := hτp
    simp only [Φ, c, htX, Radial.record, hgw, decide_true]
    rfl


end

end IGBlueprint.Lib.N79_1FollowedRestart
