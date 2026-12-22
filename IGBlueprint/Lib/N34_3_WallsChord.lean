import IGBlueprint.Lib.N34_3_FullChart
import IGBlueprint.Lib.N34_3_ChordRead
import IGBlueprint.Lib.N34_3_RayOne
import IGBlueprint.Lib.N34_3_SepRays
import IGBlueprint.Lib.N22_1PrefixRead
import IGBlueprint.Lib.N22_1ExitMeas
import IGBlueprint.Lib.N34_3_WideOrder
import IGBlueprint.Lib.N27_4LocalRecMeas
import IGBlueprint.Lib.N27_1StopAgree
import IGBlueprint.Lib.N26_1GeometricRead
import IGBlueprint.Lib.CurveBorel
import IGBlueprint.Lib.N29_11LiftRules

/-! Node 34.3, noise step 3: the two walls are read measurably from the grounded
first ray and the chord. The chord runs along the log path of the second ray with
a changed clock; exit paths do not see the clock, so the second ray is recovered
from them, and its turn from one value of the log path. The Section 29 statement
used here is a hypothesis in its frozen type. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N34_3

variable {Ω : Type} [MeasurableSpace Ω]

private theorem sph_squeeze_continuous : Continuous IGBlueprint.squeeze := by
  unfold IGBlueprint.squeeze
  exact (continuous_const.mul Real.continuous_arctan).div_const _

private theorem sph_squeeze_injective : Function.Injective IGBlueprint.squeeze := by
  intro a b h
  unfold IGBlueprint.squeeze at h
  have h' := (div_left_inj' Real.pi_ne_zero).1 h
  exact Real.arctan_injective (mul_left_cancel₀ two_ne_zero h')

private theorem sph_abs_squeeze_lt (x : ℝ) : |IGBlueprint.squeeze x| < 1 := by
  unfold IGBlueprint.squeeze
  rw [abs_div, abs_of_pos Real.pi_pos, div_lt_one Real.pi_pos, abs_mul, abs_two]
  have h := abs_lt.2 ⟨Real.neg_pi_div_two_lt_arctan x, Real.arctan_lt_pi_div_two x⟩
  linarith

private theorem sph_packed_injective : Function.Injective packed := by
  intro a b h
  have h' := OnePoint.coe_injective h
  have hre : IGBlueprint.squeeze a.re = IGBlueprint.squeeze b.re := by
    simpa using congrArg Complex.re h'
  have him : (1 - |IGBlueprint.squeeze a.re|) * IGBlueprint.squeeze a.im = (1 - |IGBlueprint.squeeze b.re|) * IGBlueprint.squeeze b.im := by
    have := congrArg Complex.im h'
    simpa using this
  rw [hre] at him
  have h1 : (1 - |IGBlueprint.squeeze b.re|) ≠ 0 := (sub_pos.2 (sph_abs_squeeze_lt _)).ne'
  exact Complex.ext (sph_squeeze_injective hre) (sph_squeeze_injective (mul_left_cancel₀ h1 him))

private theorem sph_packed_continuous : Continuous packed := by
  unfold packed
  refine N1_1.continuous_pt.comp ?_
  have h1 : Continuous fun z : ℂ => IGBlueprint.squeeze z.re := sph_squeeze_continuous.comp Complex.continuous_re
  have h2 : Continuous fun z : ℂ => IGBlueprint.squeeze z.im := sph_squeeze_continuous.comp Complex.continuous_im
  exact (Complex.continuous_ofReal.comp h1).add
    ((Complex.continuous_ofReal.comp ((continuous_const.sub h1.abs).mul h2)).mul continuous_const)

private theorem sph_unpack_packed (y : ℂ) : unpack (packed y) = y :=
  sph_packed_injective (Classical.epsilon_spec (p := fun z => packed z = packed y) ⟨y, rfl⟩)

private theorem measurable_sphUnpack : Measurable unpack := by
  haveI := CurveBorel.sph_secondCountable
  haveI : BorelSpace Sph := ⟨rfl⟩
  have he : MeasurableEmbedding packed := sph_packed_continuous.measurableEmbedding sph_packed_injective
  have h : unpack = Function.extend packed id (fun _ => Classical.epsilon fun _ : ℂ => False) := by
    funext x
    by_cases hx : ∃ z, packed z = x
    · obtain ⟨z, rfl⟩ := hx
      rw [sph_packed_injective.extend_apply, sph_unpack_packed]
      rfl
    · rw [Function.extend_apply' _ _ _ hx]
      unfold unpack
      congr 1
      funext z
      exact propext ⟨fun h => hx ⟨z, h⟩, False.elim⟩
  rw [h]
  exact he.measurable_extend measurable_id measurable_const

/-- The walls are a measurable function of the grounded first ray and the chord. -/
theorem walls_of_chord (k : ℝ) (P : Measure Ω) (z : ℂ) (h : Ω → PlaneField) (L R : Ω → Ray)
    (H : Ω → PlaneField) (γ : Ω → Fin 2 → Ray) (S : Sample k P z h L R H γ)
    (h29_7 : ∀ {Ω : Type} [MeasurableSpace Ω] (p : Seed) (P : Measure Ω)
      (θ : Fin 2 → ℝ) (h : Ω → PlaneField) (γ : Ω → Fin 2 → Ray),
      p.good → p.q < 4 → conicPair p P θ h γ →
      θ 1 - θ 0 ∈ Ioo 0 (p.r/p.σ) →
      let X := fun x => γ x 0
      let A := fun x => (X x).ground
      Recovers P (Ray.geometry ⊤ 0 ∘ X) A ∧
      (∀ᵐ x ∂P, absoluteBanks p (θ 0) (θ 1) (A x) ((X x).companion (γ x 1))) ∧
      Conditional P A (fun x => (X x).groundField p (h x)) (LensFields p (θ 0) (θ 1))) :
    ∃ δ : Ray × Curve → Walls, Measurable δ ∧
      ∀ᵐ x ∂P, wallData L R x = δ (rayA γ x, chordT k γ x) := by
  classical
  have hfull := full_gap k P z h L R H γ S h29_7
  obtain ⟨G, hGm, hGc, hGae⟩ := full_chart k P z h L R H γ S h29_7
  obtain ⟨hk, hu, -, -, -, hconic, haeS, -⟩ := S
  obtain ⟨hflow, -, -, -, -, -, -⟩ := Parameters k hk hu
  have hgood : (fp k).good := PlaneTurn.flow_good hflow
  have hq : (fp k).q < 4 := by change k < 4; linarith
  have hav : avoid (fp k).q ≤ (fp k).ρ := by
    obtain ⟨-, -, -, -, -, -, -⟩ := Parameters k hk hu
    have hm2 : (-2 : ℝ) < -k/2 := (Parameters k hk hu).2.2.2.2.2.1
    show avoid k ≤ 2-k+fullTurn*0/lam k
    rw [mul_zero, zero_div, add_zero]
    unfold avoid
    linarith
  obtain ⟨-, F, hFm, hF⟩ := recover_ray 1 hgood hq hconic
  obtain ⟨Gs, Λ, -, hΛ, hG1, hGae'⟩ := exists_reader_all hgood hq hav
  have hQ : ∀ᵐ e ∂(fp k).rayLaw, N29_1.LogProps e ∧ Function.Injective e.η ∧
      ∀ i : ℤ, (e.addIndex i).sequence ∈ Gs := by
    filter_upwards [N29_1.ae_logProps hgood hq,
      N29_1.ae_injective_rayLaw_of_avoid hgood hq hav, hGae'] with e a b c using ⟨a, b, c⟩
  have h1 := ae_sample hgood (hconic.2.2.2.1 1) hQ
  -- the chart along the chord
  letI := CurveBorel.sphMetric
  haveI := CurveBorel.sph_secondCountable
  haveI : BorelSpace Sph := ⟨rfl⟩
  have hpole : (pole : Sph) ∈ closure half := N4_5.pole_mem_closure_half
  let pr : Sph → closure half := fun v =>
    if hv : v ∈ closure half then ⟨v, hv⟩ else ⟨pole, hpole⟩
  have hpr : Measurable pr :=
    Measurable.dite (s := closure half) (f := fun v => v) (g := fun _ => ⟨pole, hpole⟩)
      measurable_id measurable_const isClosed_closure.measurableSet
  have hJ : Measurable (Function.uncurry fun (v : closure half) (a : Ray) => G a v) :=
    (stronglyMeasurable_uncurry_of_continuous_of_stronglyMeasurable
      (u := fun (v : closure half) (a : Ray) => G a v)
      (fun a => (hGc a).restrict) (fun v => (hGm v v.2).stronglyMeasurable)).measurable
  let E : Ray × Curve → ℚ → ℂ := fun y t =>
    unpack (G y.1 (pr (y.2.run (sig t))))
  have hE : ∀ t, Measurable fun y => E y t := fun t => by
    have hrun : Measurable fun y : Ray × Curve => y.2.run (sig t) :=
      N27_4.measurable_curve_run_uncurry.comp (measurable_const.prodMk measurable_snd)
    exact measurable_sphUnpack.comp
      (hJ.comp ((hpr.comp hrun).prodMk measurable_fst))
  -- the second log path with the clock of the chord, and its exponential
  obtain ⟨ext, hext, hext'⟩ := N29_7.Recover.exists_continuous_ext ℂ
  let EE : Ray × Curve → C(ℝ, ℂ) := fun y => ext (E y)
  have hEE : Measurable EE := hext.comp (measurable_pi_iff.2 hE)
  let W : Ray × Curve → PlaneRay := fun y =>
    ⟨fun _ => 0, fun _ => 0, fun t => Complex.exp (EE y t)⟩
  have hWc : ∀ y, Continuous (W y).η := fun y => Complex.continuous_exp.comp (EE y).continuous
  have hWm : Measurable W := by
    refine N29_2Seq.measurable_planeRay_of (f := W) (fun _ => measurable_const)
      (fun _ => measurable_const)
      (fun t => Complex.measurable_exp.comp ((continuous_eval_const t).measurable.comp hEE)) ?_ ?_
    · have : (fun y => decide (Continuous (W y).U ∧ Continuous (W y).η)) = fun _ => true :=
        funext fun y => decide_eq_true ⟨continuous_const, hWc y⟩
      rw [this]
      exact measurable_const
    · have : (fun y => decide (Continuous (W y).X)) = fun _ => true :=
        funext fun y => decide_eq_true (show Continuous fun _ : ℝ => (0:ℝ) from continuous_const)
      rw [this]
      exact measurable_const
  have hWg : ∀ y, W y ∈ N24_5.Good := fun y => ⟨continuous_const, hWc y, continuous_const⟩
  let tm : Ray × Curve → ℕ → ℝ := fun y n => (W y).exitTime (exhauster ⊤ n)
  have htm : ∀ n, Measurable fun y => tm y n := fun n =>
    (N29_2Seq.measurable_exitTime (exhauster ⊤ n)).comp (hWm.subtype_mk (h := hWg))
  let Z : Ray × Curve → OpenPath := fun y n => N22_1.prefixRead (tm y n, W y)
  have hZ : Measurable Z := measurable_pi_iff.2 fun n =>
    N22_1.measurable_prefixRead.comp ((htm n).prodMk hWm)
  let b0 : Ray × Curve → Ray := fun y => F (Z y)
  have hb0 : Measurable b0 := hFm.comp hZ
  -- the turn of the second ray
  let Φ : ℤ → Ray × Curve → Prop := fun m y => ∃ N : ℕ, ∀ j : ℕ, ∃ q : ℚ,
    |(q:ℝ)| ≤ N ∧ ‖deck m (Λ q (b0 y)) - E y 0‖ < 1/((j:ℝ)+1)
  have hΦ : ∀ m, MeasurableSet {y | Φ m y} := fun m => by
    simp only [Φ, setOf_exists, setOf_forall]
    refine MeasurableSet.iUnion fun N => MeasurableSet.iInter fun j =>
      MeasurableSet.iUnion fun q => ?_
    by_cases hqN : |(q:ℝ)| ≤ N
    · simp only [hqN, true_and]
      have hd : Measurable fun y => deck m (Λ q (b0 y)) :=
        ((hΛ q).comp hb0).add measurable_const
      exact measurableSet_lt (hd.sub (hE 0)).norm measurable_const
    · simp only [hqN, false_and, setOf_false, MeasurableSet.empty]
  set en := Denumerable.eqv ℤ with hen
  let Pn : Ray × Curve → ℕ → Prop := fun y n =>
    Φ (en.symm n) y ∨ (¬ ∃ m, Φ m y)
  have hPn : ∀ y, ∃ n, Pn y n := fun y => by
    by_cases hm : ∃ m, Φ m y
    · obtain ⟨m, hm⟩ := hm
      exact ⟨en m, Or.inl (by rw [en.symm_apply_apply]; exact hm)⟩
    · exact ⟨0, Or.inr hm⟩
  have hPm : ∀ n, MeasurableSet {y | Pn y n} := fun n => by
    refine (hΦ (en.symm n)).union ?_
    have : {y | ¬ ∃ m, Φ m y} = (⋃ m, {y | Φ m y})ᶜ := by
      ext y
      simp
    change MeasurableSet {y | ¬ ∃ m, Φ m y}
    rw [this]
    exact (MeasurableSet.iUnion hΦ).compl
  let mm : Ray × Curve → ℤ := fun y => en.symm (Nat.find (hPn y))
  have hmm : Measurable mm :=
    (measurable_from_top (f := fun n => en.symm n)).comp (measurable_find hPn hPm)
  have hadd : ∀ (a : Ray × Curve → Ray) (i : Ray × Curve → ℤ), Measurable a → Measurable i →
      Measurable fun y => (a y).addIndex (i y) := fun a i ha hi =>
    measurable_pi_iff.2 fun n =>
      N26_1.measurable_addIndex.comp (((measurable_pi_apply n).comp ha).prodMk hi)
  refine ⟨fun y => (y.1, ((b0 y).addIndex (mm y)).addIndex (-1)),
    measurable_fst.prodMk (hadd _ _ (hadd _ _ hb0 hmm) measurable_const), ?_⟩
  filter_upwards [hfull, hGae, h1, hF, haeS] with x hx hGx h1x hFx haex
  obtain ⟨hconn, hmem, hprop, hends, hex⟩ := hx
  obtain ⟨e, ⟨hlog, hinj, hGs⟩, i, hseq⟩ := h1x
  have he : N29_1.TipProps e := hlog.toTipProps
  set a := rayA γ x with ha
  set b := rayB γ x with hb
  set T := chordT k γ x with hT
  set f := fullLens k a with hf
  have hf0 : f.based (fp k) (π/2) a ∧ f.scaled := Classical.epsilon_spec hex
  have hdom : points f.dom = gapOf (fp k) (π/2) a := by
    obtain ⟨w, hw, ew⟩ := hf0.1.1.2.1
    rw [ew]
    exact Subset.antisymm (connectedComponentIn_subset _ _)
      (hconn.isPreconnected.subset_connectedComponentIn hw Subset.rfl)
  obtain ⟨τ, hτc, hτm, hτs, hτ⟩ := chord_read (fp k) (3*π/2) f hf0.1.1.1 (hends f hf0.1).1
    (hends f hf0.1).2 b (hprop _) (fun t => hdom ▸ hmem t) (G a) hGx
  -- the rays over one tip
  have hturn : ∀ i j : ℤ, Ray.addIndex (e.addIndex i).sequence j =
      (e.addIndex (i+j)).sequence := fun i j => by
    rw [PlaneTurn.sequence_addIndex, PlaneTurn.addIndex_addIndex]
  have hray : ∀ (c : Ray) (i j : ℤ), Ray.addIndex (Ray.addIndex c i) j = Ray.addIndex c (i+j) :=
    fun c i j => funext fun n => PlaneTurn.addIndex_addIndex _ _ _
  set g0 := (γ x 0).groundIndex with hg0
  set g1 := (γ x 1).groundIndex with hg1
  have hbe : b = (e.addIndex (i+g0)).sequence := by
    show Ray.addIndex (γ x 1) g0 = _
    rw [hseq, hturn]
  have hce : (γ x 1).ground = (e.addIndex (i+g1)).sequence := by
    show Ray.addIndex (γ x 1) g1 = _
    rw [hseq, hturn]
  have hlp : ∀ (j : ℤ) t, Ray.logPath ⊤ (e.addIndex j).sequence t = deck j (e.tipLog t) :=
    fun j t => N29_1.logPath_sequence he j t
  have hexp : ∀ t, Complex.exp (Ray.logPath ⊤ b t) = e.η t := fun t => by
    rw [hbe, hlp, N29_11.exp_deck, N29_1.exp_tipLog (hlog.tip t) (hlog.ne t)]
  have hbc : Continuous fun t => Ray.logPath ⊤ b t := by
    have h2 := (hprop (3*π/2)).cont
    have h3 : (sheets (fp k) (3*π/2) b 0).pos = fun t => Ray.logPath ⊤ b t := funext fun t => by
      rw [sheets_pos]
      simp [deck]
    rwa [h3] at h2
  -- what the reader sees
  have hEq : ∀ q : ℚ, E (a, T) q = Ray.logPath ⊤ b (τ q) := fun q => by
    have h2 := hτ q
    have h3 : (pr (T.run (sig q)) : Sph) = T.run (sig q) := by
      have h4 : T.run (sig q) ∈ closure half := h2.1
      simp only [pr, dif_pos h4]
    show unpack (G a (pr (T.run (sig q)))) = _
    rw [h3]
    exact h2.2
  have hEEeq : ∀ t, EE (a, T) t = Ray.logPath ⊤ b (τ t) := fun t => by
    have h2 : EE (a, T) = ⟨fun t => Ray.logPath ⊤ b (τ t), hbc.comp hτc⟩ := by
      refine Eq.trans (congrArg ext (funext fun q => ?_)) (hext' _)
      exact hEq q
    rw [h2]
    rfl
  have hWη : ∀ t, (W (a, T)).η t = e.η (τ t) := fun t => by
    show Complex.exp (EE (a, T) t) = _
    rw [hEEeq, hexp]
  have hreg : W (a, T) ∈ N22_1.PrefixRegular := by
    refine N22_1.prefixRegular_of_cont ⟨⟨continuous_const, hWc _⟩, continuous_const⟩ ?_
    have h2 : Tendsto τ atBot atBot := (hτm.orderIsoOfSurjective τ hτs).tendsto_atBot
    exact (he.zero.comp h2).congr fun t => (hWη t).symm
  have htr : translate 0 = (id : SphereMap) := funext fun v => by
    induction v using OnePoint.rec with
    | infty => rfl
    | coe w =>
      show pt (w + 0) = pt w
      rw [add_zero]
  have hZeq : Z (a, T) = Ray.geometry ⊤ 0 (γ x 1) := funext fun n => by
    have h2 : Z (a, T) n = e.exitPath (exhauster ⊤ n) := by
      show N22_1.prefixRead (tm (a, T) n, W (a, T)) = _
      rw [N22_1.prefixRead_eq hreg]
      exact exitPath_clock hτc hτm hτs hWη he _ (N29_1.zero_mem_exhauster n)
        (N29_1.isBounded_exhauster n)
    have h3 : Ray.geometry ⊤ 0 (γ x 1) n = ((γ x 1 n).exitPath (exhauster ⊤ n)).map (translate 0) := by
      show (Ray.code (around ⊤ 0) (γ x 1) n).map (translate 0) = _
      rw [show around ⊤ 0 = ⊤ from if_pos rfl]
      rfl
    have h4 : γ x 1 n = (e.addIndex i).exitRay (exhauster ⊤ n) := by
      rw [hseq]
      rfl
    have h5 : ((e.addIndex i).exitRay (exhauster ⊤ n)).exitPath (exhauster ⊤ n) =
        e.exitPath (exhauster ⊤ n) := by
      have hei := N29_1.tipProps_addIndex he i
      unfold PlaneRay.exitPath PlaneRay.exitRay
      rw [N29_1.exitTime_absolute hei (N29_1.zero_mem_exhauster n)
        (N29_1.isBounded_exhauster n), N27_1.StopAgree.prefixTo_absolute le_rfl]
      rfl
    rw [h2, h3, h4, h5, htr, N1_1.map_id]
  have hb0eq : b0 (a, T) = (γ x 1).ground := by
    show F (Z (a, T)) = _
    rw [hZeq]
    exact hFx
  have hΛeq : ∀ q : ℚ, Λ q (b0 (a, T)) = Ray.logPath ⊤ (γ x 1).ground q := fun q => by
    rw [hb0eq]
    refine (hG1 _ ?_).2 q
    rw [hce]
    exact hGs _
  have hshift : ∀ (m : ℤ) s, deck m (Ray.logPath ⊤ (γ x 1).ground s) =
      Ray.logPath ⊤ b s + fullTurn * ((m - (g0 - g1) : ℤ) : ℝ) * Complex.I := fun m s => by
    rw [hce, hbe, hlp, hlp]
    unfold deck
    push_cast
    ring
  have hw0 : E (a, T) 0 = Ray.logPath ⊤ b (τ 0) := by
    rw [hEq 0, Rat.cast_zero]
  have hΦ0 : Φ (g0 - g1) (a, T) := by
    refine ⟨⌈|τ 0|⌉₊ + 1, fun j => ?_⟩
    have hj : (0:ℝ) < 1/((j:ℝ)+1) := by positivity
    have h2 : ∀ᶠ s in 𝓝 (τ 0), ‖Ray.logPath ⊤ b s - Ray.logPath ⊤ b (τ 0)‖ < 1/((j:ℝ)+1) ∧
        |s - τ 0| < 1 := by
      refine Filter.Eventually.and ?_ ?_
      · have := Metric.tendsto_nhds.1 (hbc.tendsto (τ 0)) _ hj
        simpa only [dist_eq_norm] using this
      · have := Metric.ball_mem_nhds (τ 0) one_pos
        filter_upwards [this] with s hs
        rwa [Metric.mem_ball, Real.dist_eq] at hs
    obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 h2
    obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show τ 0 < τ 0 + δ by linarith)
    have h3 := hball (y := (q:ℝ)) (by
      rw [Real.dist_eq, abs_of_pos (by linarith)]
      linarith)
    refine ⟨q, ?_, ?_⟩
    · have h4 := abs_sub_abs_le_abs_sub (q:ℝ) (τ 0)
      have h5 := Nat.le_ceil |τ 0|
      push_cast
      linarith [h3.2]
    · rw [hΛeq, hw0, hshift]
      simpa using h3.1
  have hΦ1 : ∀ m, Φ m (a, T) → m = g0 - g1 := by
    rintro m ⟨N, hN⟩
    set φ : ℝ → ℝ := fun s => ‖Ray.logPath ⊤ b s + fullTurn * ((m - (g0 - g1) : ℤ) : ℝ) * Complex.I -
      Ray.logPath ⊤ b (τ 0)‖ with hφ
    have hφc : Continuous φ := ((hbc.add continuous_const).sub continuous_const).norm
    have hne : (Icc (-(N:ℝ)) N).Nonempty := ⟨0, by simp⟩
    obtain ⟨s, -, hs⟩ := isCompact_Icc.exists_isMinOn hne hφc.continuousOn
    have h0 : φ s ≤ 0 := by
      by_contra hc
      rw [not_le] at hc
      obtain ⟨j, hj⟩ := exists_nat_one_div_lt hc
      obtain ⟨q, hqN, hq'⟩ := hN j
      rw [hΛeq, hw0, hshift] at hq'
      have h2 : φ s ≤ φ q := hs (abs_le.1 hqN)
      exact absurd (lt_of_le_of_lt h2 (lt_trans hq' hj)) (lt_irrefl _)
    have h1 : Ray.logPath ⊤ b s + fullTurn * ((m - (g0 - g1) : ℤ) : ℝ) * Complex.I =
        Ray.logPath ⊤ b (τ 0) := sub_eq_zero.1 (norm_le_zero_iff.1 h0)
    have h2 : s = τ 0 := by
      apply hinj
      rw [← hexp, ← hexp, ← h1]
      have h3 := N29_11.exp_deck (m - (g0 - g1)) (Ray.logPath ⊤ b s)
      unfold deck at h3
      exact h3.symm
    rw [h2] at h1
    have h3 : (fullTurn:ℂ) * (((m - (g0 - g1) : ℤ) : ℝ) : ℂ) * Complex.I = 0 := by
      simpa using h1
    have h4 : (fullTurn:ℂ) ≠ 0 := by
      have : fullTurn ≠ 0 := by
        unfold fullTurn
        positivity
      exact_mod_cast this
    have h5 : (((m - (g0 - g1) : ℤ) : ℝ) : ℂ) = 0 :=
      (mul_eq_zero.1 ((mul_eq_zero.1 h3).resolve_right Complex.I_ne_zero)).resolve_left h4
    have h6 : m - (g0 - g1) = 0 := by exact_mod_cast h5
    omega
  have hmmeq : mm (a, T) = g0 - g1 := by
    have h2 := Nat.find_spec (hPn (a, T))
    rcases h2 with h2 | h2
    · exact hΦ1 _ h2
    · exact absurd ⟨_, hΦ0⟩ h2
  -- assemble
  have hfinal : ((b0 (a, T)).addIndex (mm (a, T))).addIndex (-1) = (L x).companion (R x) := by
    have h2 : (b0 (a, T)).addIndex (mm (a, T)) = b := by
      rw [hb0eq, hmmeq, hce, hbe, hturn]
      congr 2
      ring
    rw [h2]
    have h3 : b = ((L x).companion (R x)).addIndex 1 := haex.2.1
    rw [h3, hray]
    refine funext fun n => ?_
    show ((L x).companion (R x) n).addIndex (1 + -1) = _
    rw [add_neg_cancel]
    unfold PlaneRay.addIndex
    simp
  show ((L x).ground, (L x).companion (R x)) = _
  rw [← hfinal]
  exact Prod.ext haex.1.symm rfl

end IGBlueprint.Lib.N34_3

end
