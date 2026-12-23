import IGBlueprint.S77OrderedData
import IGBlueprint.Lib.CurveBorel
import IGBlueprint.Lib.CurveMeasCore
import IGBlueprint.Lib.N17_2Window
import IGBlueprint.Lib.N31_6
import IGBlueprint.Lib.N36_3NullAnalytic
import IGBlueprint.Lib.N27_1PrefixState
import IGBlueprint.Lib.N27_4LocalRecMeas
import IGBlueprint.Lib.N1_1LiftMeas
import IGBlueprint.Lib.N27_5BankOpen
import IGBlueprint.Lib.N77_5RayCode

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
attribute [-instance] IGBlueprint.curveTopology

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

#print axioms IGBlueprint.Lib.N77_5RayMeas.aemeasurable_capMap
#print axioms IGBlueprint.Lib.N77_5RayMeas.turnsMap_eq
