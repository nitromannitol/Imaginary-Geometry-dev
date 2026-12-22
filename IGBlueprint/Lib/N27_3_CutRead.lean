import IGBlueprint.Lib.N25_6CurveRead

/-! A cap read along a family of openings which differ by a rotation of the disk, measurable
jointly in the rotation and the radial process. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory Metric ProbabilityTheory
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_3

open IGBlueprint IGBlueprint.Lib CurveBorel N25_6
open InteractingSLE.Sec2.Assembly (dyad flr tendsto_dyad_flr dyad_flr_le)

attribute [local instance] sphMetric sph_secondCountable
local instance : BorelSpace Sph := ⟨rfl⟩

/-- A family of paths with measurable point readouts has a measurable curve which is the curve of
the path wherever the path is continuous. -/
theorem exists_measurable_curve {Ω : Type} [MeasurableSpace Ω] (f : Ω → ℝ → Sph)
    (hm : ∀ u : unitInterval, Measurable fun x => f x u) :
    ∃ G : Ω → Curve, Measurable G ∧
      ∀ x, Continuous (fun u : unitInterval => f x u) → G x = Curve.ofFun (f x) := by
  letI : CompleteSpace Sph := inferInstance
  letI : StandardBorelSpace RawCurve := inferInstance
  obtain ⟨D, hD, hDense⟩ := TopologicalSpace.exists_countable_dense unitInterval
  letI : Countable D := hD.to_subtype
  let E (p : RawCurve) : D → Sph := fun x => p x.1
  have hE : Measurable E := measurable_pi_iff.2 fun x => (continuous_eval_const x.1).measurable
  have hEi : Function.Injective E := by
    intro a b hab
    apply ContinuousMap.ext
    intro u
    have hclosed : IsClosed {v | a v = b v} := isClosed_eq a.continuous b.continuous
    have hsub : D ⊆ {v | a v = b v} := fun v hv => congrFun hab ⟨v, hv⟩
    exact closure_minimal hsub hclosed (hDense u)
  have e : MeasurableEmbedding E := hE.measurableEmbedding hEi
  let F (x : Ω) : D → Sph := fun u => f x (u.1 : unitInterval)
  have hF : Measurable F := measurable_pi_iff.2 fun u => hm u.1
  have hS : MeasurableSet (F ⁻¹' range E) := hF e.measurableSet_range
  let R (x : Ω) : RawCurve := if h : Continuous (fun u : unitInterval => f x u)
      then ⟨fun u => f x u, h⟩ else ⟨fun _ => pole, continuous_const⟩
  -- the measurable version of the continuous extension
  obtain ⟨g, hg, hgE⟩ := e.exists_measurable_extend (measurable_id (α := RawCurve))
    (fun _ => ⟨ContinuousMap.const _ pole⟩)
  refine ⟨fun x => Curve.ofRaw (g (F x)), continuous_ofRaw.measurable.comp (hg.comp hF), ?_⟩
  intro x hx
  have h1 : F x = E (R x) := by
    funext u
    simp [F, E, R, hx]
  have h2 : g (F x) = R x := by
    rw [h1]
    exact congrFun hgE (R x)
  change Curve.ofRaw (g (F x)) = _
  rw [h2]
  exact (N17_2Chart.ofFun_eq (p := R x) (fun u => by simp [R, hx])).symm

/-- The rotated avoidance certificate. -/
def rotCert (B : Set ℂ) (t : ℝ≥0) (z : ℂ × Radial) : Prop :=
  ∃ n : ℕ, ∀ m k, dyad m k ≤ t →
    (1 : ℝ≥0∞) / (n + 1) ≤ Metric.infEDist (z.1 * N20_1T.tipM (dyad m k) z.2.W) B

theorem measurableSet_rotCert (B : Set ℂ) (t : ℝ≥0) :
    MeasurableSet {z : ℂ × Radial | rotCert B t z} := by
  unfold rotCert
  simp only [Set.setOf_exists, Set.setOf_forall]
  refine MeasurableSet.iUnion fun n => MeasurableSet.iInter fun m =>
    MeasurableSet.iInter fun k => MeasurableSet.iInter fun _ => ?_
  exact measurableSet_le measurable_const (Metric.continuous_infEDist.measurable.comp
    (measurable_fst.mul (((N20_1T.measurable_tipM _).comp N20_1T.measurable_W).comp
      measurable_snd)))

/-- The rotated first-hit time. -/
def rotClock (B : Set ℂ) (z : ℂ × Radial) : ℝ≥0 :=
  (⨅ i : ℕ × ℕ, if rotCert B (dyad i.1 i.2) z then (⊤ : ℝ≥0∞)
    else (dyad i.1 i.2 : ℝ≥0∞)).toNNReal

theorem measurable_rotClock (B : Set ℂ) : Measurable (rotClock B) :=
  (Measurable.iInf fun i => Measurable.ite (measurableSet_rotCert B _) measurable_const
    measurable_const).ennreal_toNNReal

/-- The tip at a time read through dyadic approximations. -/
def rotTip (B : Set ℂ) (u : ℝ) (z : ℂ × Radial) : ℂ :=
  limUnder atTop fun n =>
    N20_1T.tipM (dyad n (flr n (((rotClock B z : ℝ) * u).toNNReal))) z.2.W

theorem measurable_rotTip (B : Set ℂ) (u : ℝ) : Measurable (rotTip B u) := by
  let t (z : ℂ × Radial) : ℝ≥0 := ((rotClock B z : ℝ) * u).toNNReal
  have ht : Measurable t :=
    ((NNReal.continuous_coe.measurable.comp (measurable_rotClock B)).mul_const u).real_toNNReal
  have hv (n : ℕ) : Measurable fun z : ℂ × Radial =>
      N20_1T.tipM (dyad n (flr n (t z))) z.2.W := by
    have hi : Measurable (fun z => flr n (t z)) := by
      unfold flr
      exact Nat.measurable_floor.comp (ht.mul_const _)
    intro S hS
    have he : (fun z : ℂ × Radial => N20_1T.tipM (dyad n (flr n (t z))) z.2.W) ⁻¹' S =
        ⋃ k : ℕ, {z | flr n (t z) = k} ∩
          (fun z : ℂ × Radial => N20_1T.tipM (dyad n k) z.2.W) ⁻¹' S := by
      ext z
      simp
    rw [he]
    exact MeasurableSet.iUnion fun k => (hi (measurableSet_singleton k)).inter
      ((((N20_1T.measurable_tipM _).comp N20_1T.measurable_W).comp measurable_snd) hS)
  exact (StronglyMeasurable.limUnder (l := atTop) fun n => (hv n).stronglyMeasurable).measurable

/-- The measurable curve read of the rotated opening family based at `o0`. -/
theorem exists_rot_toEdge (o0 : Opening) (N : Nest) :
    ∃ G : ℂ × Radial → Curve, Measurable G ∧
      ∀ (o : Opening) (c : ℂ), o.usable N → ‖c‖ = 1 → o0.z = o.z →
        o0.poleImage = c * o.poleImage → ∀ r : Radial,
        (Continuous r.tip ∧ (∀ s, N20_1T.tipM s r.W = r.tip s) ∧ (∀ t, r.tip t ∈ closure D) ∧
          r.tip 0 = o.f 0 ∧ ∃ t, r.tip t ∉ o.f '' closure (points N.inner.inside)) →
        G (c, r) = o.toEdge N r := by
  let B := o0.f '' (pt ⁻¹' N.inner.edge.trace)
  have hinv : Measurable o0.inv := by
    unfold Opening.inv
    exact ((measurable_id.mul measurable_const).sub measurable_const).div
      (measurable_id.sub measurable_const)
  let path (z : ℂ × Radial) (u : ℝ) : Sph := pt (o0.inv (z.1 * rotTip B u z))
  have hpath (u : unitInterval) : Measurable fun z => path z u :=
    OnePoint.continuous_coe.measurable.comp
      (hinv.comp (measurable_fst.mul (measurable_rotTip B u)))
  obtain ⟨G, hG, hGeq⟩ := exists_measurable_curve path hpath
  refine ⟨G, hG, fun o c hu hc hzz hP r hr => ?_⟩
  obtain ⟨hrc, hrt, hrD, hr0, hEsc⟩ := hr
  have hz : 0 < o.z.im := by linarith [hu.1.2.1, hu.1.2.2.1]
  have hc0 : c ≠ 0 := by
    rw [← norm_ne_zero_iff, hc]
    exact one_ne_zero
  have hf (z : ℂ) : o0.f z = c * o.f z := by
    unfold Opening.f
    rw [hP, hzz]
    ring
  have hinvc (v : ℂ) : o0.inv (c * v) = o.inv v := by
    unfold Opening.inv
    rw [hP, hzz]
    rw [show c * v * star o.z - c * o.poleImage * o.z
        = c * (v * star o.z - o.poleImage * o.z) by ring,
      show c * v - c * o.poleImage = c * (v - o.poleImage) by ring,
      mul_div_mul_left _ _ hc0]
  have hiso : Isometry (fun v : ℂ => c * v) := Isometry.of_dist_eq fun a b => by
    rw [dist_eq_norm, dist_eq_norm, ← mul_sub, norm_mul, hc, one_mul]
  have hB : B = (fun v => c * v) '' (o.f '' (pt ⁻¹' N.inner.edge.trace)) := by
    rw [image_image]
    exact image_congr fun z _ => hf z
  have hcert (t : ℝ≥0) : rotCert B t (c, r) ↔
      avoidsCert (o.f '' (pt ⁻¹' N.inner.edge.trace)) t r := by
    unfold rotCert avoidsCert
    have he (v : ℂ) : Metric.infEDist (c * v) B =
        Metric.infEDist v (o.f '' (pt ⁻¹' N.inner.edge.trace)) := by
      rw [hB]
      exact Metric.infEDist_image hiso
    simp only [he]
  have hclock : rotClock B (c, r) = o.exitClock N r := by
    rw [← edgeClockM_eq_of_escape o N hu hrc hrt hrD hr0 hEsc]
    unfold rotClock edgeClockM closedHitM
    simp only [hcert]
  have htip (u : ℝ) : rotTip B u (c, r) = r.tip (((o.exitClock N r : ℝ) * u).toNNReal) := by
    unfold rotTip
    rw [hclock]
    refine Tendsto.limUnder_eq ?_
    simp only [hrt]
    exact (hrc.tendsto _).comp (tendsto_dyad_flr _)
  have hp : path (c, r) = fun t =>
      pt (o.inv (r.tip (((o.exitClock N r : ℝ) * t).toNNReal))) := by
    funext t
    change pt (o0.inv (c * rotTip B t (c, r))) = _
    rw [htip, hinvc]
  have hcont : Continuous (fun u : unitInterval => path (c, r) u) := by
    obtain ⟨-, -, -, hstay⟩ := opening_first_hit_of_escape o N hu.2.1 hz hu.2.2 r
      hrc hrD hr0 hEsc
    have htime : Continuous (fun u : unitInterval => ((o.exitClock N r : ℝ) * u).toNNReal) := by
      fun_prop
    have h1 := hrc.comp htime
    have hpole (u : unitInterval) :
        r.tip (((o.exitClock N r : ℝ) * u).toNNReal) ≠ o.poleImage := by
      have huT : ((o.exitClock N r : ℝ) * u).toNNReal ≤ o.exitClock N r := by
        apply Real.toNNReal_le_iff_le_coe.2
        exact mul_le_of_le_one_right (by positivity) u.2.2
      obtain ⟨hv, hv'⟩ := hstay _ huT
      have hq := ((opening_closed_specs o hz).2.2.1 _ (cap_closure_Hbar hu.2.1.1 hv)).1
      rwa [hv'] at hq
    rw [hp]
    apply OnePoint.continuous_coe.comp
    unfold Opening.inv
    exact ((h1.mul continuous_const).sub continuous_const).div (h1.sub continuous_const)
      (fun u => sub_ne_zero.2 (hpole u))
  rw [hGeq (c, r) hcont, hp]
  rfl

/-- A property read in every disintegration fiber over a set of histories holds for the joint
sample over that set. No measurability of the set of histories is used. -/
theorem ae_of_fiber_zero {X H Y : Type} [MeasurableSpace X] [MeasurableSpace H]
    [MeasurableSpace Y] {P : Measure X} {A : X → H} {R : X → Y} {K : Kernel H Y}
    [IsMarkovKernel K] [SigmaFinite (P.map A)] (hK : Given P A R K)
    {E : Set (H × Y)} (hE : MeasurableSet E) {S : H → Prop}
    (hS : ∀ᵐ x ∂P, S (A x) → K (A x) (Prod.mk (A x) ⁻¹' E) = 0) :
    ∀ᵐ x ∂P, S (A x) → (A x, R x) ∉ E := by
  let A' := hK.1.mk A
  let R' := hK.2.1.mk R
  have hA' : P.map A' = P.map A := Measure.map_congr hK.1.ae_eq_mk.symm
  letI : SigmaFinite (P.map A') := hA'.symm ▸ inferInstance
  have hK' : Given P A' R' K := RMk.given_congr hK hK.1.ae_eq_mk hK.2.1.ae_eq_mk
  have hAm : Measurable A' := hK.1.measurable_mk
  have hRm : Measurable R' := hK.2.1.measurable_mk
  let Z : Set H := {h | K h (Prod.mk h ⁻¹' E) = 0}
  have hZ : MeasurableSet Z :=
    Kernel.measurable_kernel_prodMk_left hE (measurableSet_singleton 0)
  let T (n : ℕ) : Set H := spanningSets (P.map A') n ∩ Z
  have hT (n : ℕ) : MeasurableSet (T n) := (measurableSet_spanningSets _ n).inter hZ
  have hzero (n : ℕ) : P {x | A' x ∈ T n ∧ (A' x, R' x) ∈ E} = 0 := by
    have hfin : P (A' ⁻¹' T n) ≠ ∞ := by
      rw [← Measure.map_apply hAm (hT n)]
      exact (lt_of_le_of_lt (measure_mono inter_subset_left)
        (measure_spanningSets_lt_top (P.map A') n)).ne
    let μ1 := (P.restrict (A' ⁻¹' T n)).map fun x => (A' x, R' x)
    let μ2 := ((P.map A').restrict (T n)) ⊗ₘ K
    haveI : IsFiniteMeasure (P.restrict (A' ⁻¹' T n)) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact hfin.lt_top⟩
    haveI : IsFiniteMeasure ((P.map A').restrict (T n)) :=
      ⟨by rw [Measure.restrict_apply_univ, Measure.map_apply hAm (hT n)]; exact hfin.lt_top⟩
    have heq : μ1 = μ2 := by
      refine Measure.ext_prod fun {a b} ha hb => ?_
      have h1 : μ1 (a ×ˢ b) = P {x | A' x ∈ a ∩ T n ∧ R' x ∈ b} := by
        change (P.restrict (A' ⁻¹' T n)).map (fun x => (A' x, R' x)) (a ×ˢ b) = _
        rw [Measure.map_apply (hAm.prodMk hRm) (ha.prod hb),
          Measure.restrict_apply ((ha.prod hb).preimage (hAm.prodMk hRm))]
        congr 1
        ext x
        simp only [mem_inter_iff, mem_preimage, mem_prod, mem_setOf_eq]
        tauto
      rw [h1, hK'.2.2.2.2 _ _ (ha.inter (hT n)) hb]
      change _ = (((P.map A').restrict (T n)) ⊗ₘ K) (a ×ˢ b)
      rw [Measure.compProd_apply_prod ha hb, Measure.restrict_restrict ha,
        setLIntegral_map (ha.inter (hT n)) (K.measurable_coe hb) hAm]
    have h2 : μ2 E = 0 := by
      change (((P.map A').restrict (T n)) ⊗ₘ K) E = 0
      rw [Measure.compProd_apply hE]
      refine lintegral_eq_zero_of_ae_eq_zero ?_
      filter_upwards [ae_restrict_mem (hT n)] with h hh
      exact hh.2
    rw [← heq] at h2
    change (P.restrict (A' ⁻¹' T n)).map (fun x => (A' x, R' x)) E = 0 at h2
    rw [Measure.map_apply (hAm.prodMk hRm) hE,
      Measure.restrict_apply (hE.preimage (hAm.prodMk hRm))] at h2
    refine measure_mono_null (fun x hx => ?_) h2
    exact ⟨hx.2, hx.1⟩
  have hAll : ∀ᵐ x ∂P, A' x ∈ Z → (A' x, R' x) ∉ E := by
    rw [ae_iff]
    refine measure_mono_null (fun x hx => ?_) (measure_iUnion_null hzero)
    simp only [Classical.not_imp, not_not, mem_setOf_eq] at hx
    obtain ⟨n, hn⟩ : ∃ n, A' x ∈ spanningSets (P.map A') n := by
      have := mem_univ (A' x)
      rw [← iUnion_spanningSets (P.map A')] at this
      exact mem_iUnion.1 this
    exact mem_iUnion.2 ⟨n, ⟨hn, hx.1⟩, hx.2⟩
  filter_upwards [hAll, hS, hK.1.ae_eq_mk, hK.2.1.ae_eq_mk] with x hx hs ha hr hSx
  have h0 := hs hSx
  have ha' : A x = A' x := ha
  have hr' : R x = R' x := hr
  rw [ha'] at h0 ⊢
  rw [hr']
  exact hx h0

end IGBlueprint.Lib.N27_3
