import IGBlueprint.Lib.N6_3FinNull
import IGBlueprint.Lib.N25_6FinLate
import IGBlueprint.Lib.N78_TrlFinAux

/-! Node 78.1. Taken over from `proposals/open-pieces/78.1/TrialProofs.lean.txt` of the other group, l. 3131 to 3146, 3148 to 3701, with text and names unchanged,
over the common words `N78_1FinWrd`. The flow rays are regular. -/

section
/-! The one fact of node 43.2 that the flow ray of 78.1 needs, as a named part: the ray for a finite boundary datum exists
and its stopped prefixes have a limit. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology

namespace IGBlueprint.E3

def HalfRayConv : Prop := ∀ (k : ℝ) (b : Steps) (z : ℂ), flowing k → b.valid → z ∈ H →
  HalfVersion k 0 b z (halfRay k 0 b z) ∧
  ∀ᵐ h ∂b.law, directedLimit atTop (Ray.geometry hWin z (halfRay k 0 b z h)) (halfPath k 0 b z h)

end IGBlueprint.E3
end

section
/-! `RayGood` and `RayLands` of 78.1 from `LensMeas` and `HalfRayConv`.

The flow ray from the chart seed `u` is the ray of node 43.2 for the boundary data with one change at the origin, so its
stopped prefixes have a limit (43.2, the part `HalfRayConv`). Its paths are continuous and start at the origin, its exit times increase strictly
and its prefixes stay in the window (the maximal law itself). A point where the ray lands is then the end of the limit.
Everything about the ray is put into one measurable set of rays which does not depend on the seed. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

attribute [-instance] IGBlueprint.curveTopology

namespace IGBlueprint.E3.RayW

open IGBlueprint IGBlueprint.Lib IGBlueprint.E3

attribute [local instance] IGBlueprint.Lib.CurveMeas.sph_borel

/-! ### The law depends on the mean inside the window only -/

theorem prescription_congr {p : Seed} {U V : Window} {m m' : ℂ → ℝ} (h : ∀ z ∈ points U, m z = m' z) :
    ExitPrescription (U := U) p m V = ExitPrescription p m' V := by
  have h1 : ∀ φ : Test U, ∫ z, m z * φ z = ∫ z, m' z * φ z := fun φ => by
    congr 1; funext z
    by_cases hz : z ∈ points U
    · rw [h z hz]
    · rw [image_eq_zero_of_notMem_tsupport fun hm => hz (φ.tsupport_subset hm), mul_zero, mul_zero]
  have h2 : ∀ (e : PlaneRay) (s : ℝ) (ψ : ℂ → ℝ), tsupport ψ ⊆ points U → ψ * (e.mean p s - m) = ψ * (e.mean p s - m') :=
    fun e s ψ hψ => by
      funext z
      show ψ z * (e.mean p s z - m z) = ψ z * (e.mean p s z - m' z)
      by_cases hz : z ∈ points U
      · rw [h z hz]
      · rw [image_eq_zero_of_notMem_tsupport fun hm => hz (hψ hm), zero_mul, zero_mul]
  have h3 : ∀ (e : PlaneRay) (s : ℝ) (M : Fld U), e.grounded p m s M ↔ e.grounded p m' s M := fun e s M => by
    unfold PlaneRay.grounded
    refine and_congr Iff.rfl (forall_congr' fun ψ => forall_congr' fun hψ => forall_congr' fun φ => forall_congr' fun _ => ?_)
    have e1 : e.sourceTerm p s m ψ = e.sourceTerm p s m' ψ := by unfold PlaneRay.sourceTerm; rw [h2 e s ψ hψ.2.2.1]
    have e2 : against (m + ψ * (e.mean p s - m)) φ = against (m' + ψ * (e.mean p s - m')) φ := by
      unfold against
      rw [h2 e s ψ hψ.2.2.1]
      congr 1; funext z
      show (m z + _) * φ z = (m' z + _) * φ z
      by_cases hz : z ∈ points U
      · rw [h z hz]
      · rw [image_eq_zero_of_notMem_tsupport fun hm => hz (φ.tsupport_subset hm), mul_zero, mul_zero]
    rw [e1, e2]
  funext J
  unfold ExitPrescription GFF
  simp only [h1, h3]

theorem maximal_congr {p : Seed} {U : Window} {m m' : ℂ → ℝ} (h : ∀ z ∈ points U, m z = m' z) :
    maximal p U m = maximal p U m' := by
  have h1 : ∀ V, exitJoint p m V U = exitJoint p m' V U := fun V => by
    unfold exitJoint; rw [prescription_congr h]
  have h2 : Maximal p U m (exhauster U) = Maximal p U m' (exhauster U) := by
    funext J; unfold Maximal; simp only [h1]
  unfold maximal; rw [h2]

/-! ### The boundary data -/

def steps (L R : ℝ) : Steps := ⟨fun x => if x < 0 then L else R, {0}⟩

theorem steps_valid (L R : ℝ) : (steps L R).valid := by
  intro y hy
  have h0 : y ≠ 0 := by simpa [steps] using hy
  rcases h0.lt_or_gt with h | h
  · filter_upwards [Iio_mem_nhds h] with z hz
    have hz' : z < 0 := hz
    simp [steps, hz', h]
  · filter_upwards [Ioi_mem_nhds h] with z hz
    have hz' : ¬z < 0 := not_lt.2 (le_of_lt hz)
    simp [steps, hz', not_lt.2 h.le]

theorem lens_harmonicAt (L R : ℝ) {z : ℂ} (hz : 0 < z.im) : InnerProductSpace.HarmonicAt (lensMean L R) z := by
  have h1 : InnerProductSpace.HarmonicAt (fun w => (Complex.log w).im) z :=
    (analyticAt_clog (Or.inr hz.ne')).harmonicAt_im
  have h2 : lensMean L R = (fun _ => R) + ((L - R) / π) • (fun w => (Complex.log w).im) := by
    funext w
    show R + (L - R) * (w.arg / π) = R + ((L - R) / π) * (Complex.log w).im
    rw [Complex.log_im]
    ring
  rw [h2]
  exact (InnerProductSpace.harmonicAt_const R).add (h1.const_smul (c := (L - R) / π))

theorem lens_extension (L R : ℝ) :
    InteractingSLE.IsBoundedHarmonicExtension (steps L R).value ((steps L R).changes : Set ℝ) (lensMean L R) := by
  refine ⟨fun z hz => lens_harmonicAt L R hz, ⟨|R| + |L - R|, fun z _ => ?_⟩, fun x hx => ?_⟩
  · have h1 : |z.arg / π| ≤ 1 := by
      rw [abs_div, abs_of_pos Real.pi_pos, div_le_one Real.pi_pos]
      exact Complex.abs_arg_le_pi z
    calc |lensMean L R z| ≤ |R| + |(L - R) * (z.arg / π)| := abs_add_le _ _
      _ ≤ |R| + |L - R| := by
          rw [abs_mul]
          exact add_le_add le_rfl (mul_le_of_le_one_right (abs_nonneg _) h1)
  · have h0 : x ≠ 0 := by simpa [steps] using hx
    have harg : Tendsto Complex.arg (𝓝[QuantumZipper.H] (x : ℂ)) (𝓝 (if x < 0 then π else 0)) := by
      split_ifs with h
      · refine (Complex.tendsto_arg_nhdsWithin_im_nonneg_of_re_neg_of_im_zero (z := (x : ℂ))
          (by simpa using h) (by simp)).mono_left (nhdsWithin_mono _ fun w hw => ?_)
        exact le_of_lt (show 0 < w.im from hw)
      · have hx0 : 0 < x := lt_of_le_of_ne (not_lt.1 h) (Ne.symm h0)
        have hc : ContinuousAt Complex.arg (x : ℂ) := Complex.continuousAt_arg (Or.inl (by simpa using hx0))
        have he : Complex.arg (x : ℂ) = 0 := Complex.arg_ofReal_of_nonneg hx0.le
        rw [← he]
        exact hc.tendsto.mono_left nhdsWithin_le_nhds
    have hv : (steps L R).value x = R + (L - R) * ((if x < 0 then π else 0) / π) := by
      show (if x < 0 then L else R) = _
      split_ifs
      · rw [div_self Real.pi_ne_zero]; ring
      · rw [zero_div]; ring
    rw [hv]
    exact ((harg.div_const π).const_mul (L - R)).const_add R

theorem steps_mean (L R : ℝ) {z : ℂ} (hz : z ∈ H) : (steps L R).mean z = lensMean L R z :=
  InteractingSLE.PiecewiseConstant.eqOn_of_isBoundedHarmonicExtension (steps L R).changes.finite_toSet
    (lens_extension L R) (N25_6Fin.mean_spec (steps_valid L R)) hz

/-! ### The good rays -/

/-- The exhaustion used for every seed of height one. -/
def win (i : ℕ) : Window := exhauster (around hWin Complex.I) i

def exitT (γ : Ray) (i : ℕ) : ℝ := (N20_0.planeContinuous (γ i)).exitTime (win i)

/-- The `i`-th stopped prefix, before the translation by the seed. -/
def pre (γ : Ray) (i : ℕ) : Curve := N22_1.prefixRead (exitT γ i, γ i)

/-- The closed half plane, seen from a seed of height one. -/
def shifted : Set Sph := translate Complex.I ⁻¹' closure half

/-- What is asked of a ray. -/
def Good : Set Ray :=
  {γ | (∀ i, γ i ∈ N22_1.PrefixRegular) ∧ (∃ c, Tendsto (pre γ) atTop (𝓝 c)) ∧
    (∀ i, (pre γ i).trace ⊆ shifted) ∧ (∀ i, exitT γ i < exitT γ (i+1)) ∧
    ∀ i, (N22_1.prefixRead (exitT γ i, γ (i+1))).finish = (pre γ i).finish}

theorem measurable_exitT (i : ℕ) : Measurable fun γ : Ray => exitT γ i :=
  (N22_1.measurable_exitTime_version (win i)).comp (measurable_pi_apply i)

theorem measurable_read (i k : ℕ) : Measurable fun γ : Ray => N22_1.prefixRead (exitT γ i, γ k) :=
  N22_1.measurable_prefixRead.comp ((measurable_exitT i).prodMk (measurable_pi_apply k))

theorem measurable_pre (i : ℕ) : Measurable fun γ : Ray => pre γ i := measurable_read i i

theorem measurableSet_regular : MeasurableSet {γ : Ray | ∀ i, γ i ∈ N22_1.PrefixRegular} := by
  rw [setOf_forall]
  exact MeasurableSet.iInter fun i => measurable_pi_apply i N22_1.measurableSet_prefixRegular

theorem measurableSet_converges : MeasurableSet {γ : Ray | ∃ c, Tendsto (pre γ) atTop (𝓝 c)} := by
  have _ : TopologicalSpace.MetrizableSpace Sph := by
    let _ := CurveBorel.sphMetric
    infer_instance
  exact StronglyMeasurable.measurableSet_exists_tendsto fun i => (measurable_pre i).stronglyMeasurable

theorem translate_cont' (a : ℂ) : Continuous (translate a) := translate_cont a

theorem isClosed_shifted : IsClosed shifted := isClosed_closure.preimage (translate_cont' _)

theorem measurableSet_inside : MeasurableSet {γ : Ray | ∀ i, (pre γ i).trace ⊆ shifted} := by
  have _ : SecondCountableTopology Sph := CurveBorel.sph_secondCountable
  have _ : TopologicalSpace.MetrizableSpace Sph := by
    let _ := CurveBorel.sphMetric
    infer_instance
  have e : {γ : Ray | ∀ i, (pre γ i).trace ⊆ shifted} = ⋂ i, {γ : Ray | (pre γ i).trace ⊆ shifted} := by
    ext γ; simp
  rw [e]
  exact MeasurableSet.iInter fun i =>
    measurable_pre i (N17_2Chart.isClosed_traceIn isClosed_shifted).measurableSet

theorem measurableSet_increase : MeasurableSet {γ : Ray | ∀ i, exitT γ i < exitT γ (i+1)} := by
  have e : {γ : Ray | ∀ i, exitT γ i < exitT γ (i+1)} = ⋂ i, {γ : Ray | exitT γ i < exitT γ (i+1)} := by
    ext γ; simp
  rw [e]
  exact MeasurableSet.iInter fun i => measurableSet_lt (measurable_exitT i) (measurable_exitT (i+1))

theorem measurableSet_joins : MeasurableSet {γ : Ray |
    ∀ i, (N22_1.prefixRead (exitT γ i, γ (i+1))).finish = (pre γ i).finish} := by
  have _ : SecondCountableTopology Sph := CurveBorel.sph_secondCountable
  have _ : TopologicalSpace.MetrizableSpace Sph := by
    let _ := CurveBorel.sphMetric
    infer_instance
  have e : {γ : Ray | ∀ i, (N22_1.prefixRead (exitT γ i, γ (i+1))).finish = (pre γ i).finish} =
      ⋂ i, {γ : Ray | (N22_1.prefixRead (exitT γ i, γ (i+1))).finish = (pre γ i).finish} := by
    ext γ; simp
  rw [e]
  exact MeasurableSet.iInter fun i => measurableSet_eq_fun
    (N17_2Ends.continuous_finish.measurable.comp (measurable_read i (i+1)))
    (N17_2Ends.continuous_finish.measurable.comp (measurable_pre i))

theorem measurableSet_good : MeasurableSet Good :=
  measurableSet_regular.inter (measurableSet_converges.inter
    (measurableSet_inside.inter (measurableSet_increase.inter measurableSet_joins)))

/-! ### Curves read from a regular ray -/

theorem raw_apply {e : PlaneRay} (he : e ∈ N22_1.PrefixRegular) (s : ℝ) (t : unitInterval) :
    N22_1.rawPrefix (s, e) t = N22_1.prefixFun e s t := by
  unfold N22_1.rawPrefix
  rw [dif_pos he]
  rfl

theorem finish_read {e : PlaneRay} (he : e ∈ N22_1.PrefixRegular) (s : ℝ) :
    (N22_1.prefixRead (s, e)).finish = pt (e.η s) := by
  unfold N22_1.prefixRead
  rw [N4_3Rep.finish_ofRaw, raw_apply he]
  simp [N22_1.prefixFun]

theorem trace_read {e : PlaneRay} (he : e ∈ N22_1.PrefixRegular) (s : ℝ) {K : Set Sph} (h0 : pt 0 ∈ K)
    (h : ∀ t ≤ s, pt (e.η t) ∈ K) : (N22_1.prefixRead (s, e)).trace ⊆ K := by
  unfold N22_1.prefixRead
  rw [N15_3G1Cut.trace_ofRaw]
  rintro _ ⟨t, rfl⟩
  rw [raw_apply he]
  unfold N22_1.prefixFun
  split_ifs with ht
  · exact h0
  · refine h _ ?_
    have := Real.log_nonpos (le_of_lt (not_le.1 ht)) t.2.2
    linarith

theorem translate_pt (a z : ℂ) : translate a (pt z) = pt (z + a) := rfl

theorem exitT_eq {γ : Ray} (hγ : ∀ i, γ i ∈ N22_1.PrefixRegular) (i : ℕ) :
    exitT γ i = (γ i).exitTime (win i) := by
  unfold exitT
  rw [show N20_0.planeContinuous (γ i) = γ i from if_pos (hγ i).1]

theorem win_eq {u : ℂ} (hu : u.im = 1) (i : ℕ) : exhauster (around hWin u) i = win i := by
  unfold win
  rw [around_height hu]

theorem stage_eq (u : ℂ) (γ : Ray) (i : ℕ) : stage win u γ i = (pre γ i).map (translate u) := rfl

theorem back (u : ℂ) (c : Curve) : (c.map (translate u)).map (translate (-u)) = c := by
  have h := N17_2Chart.map_map (c := c) (h := translate u) (g := translate (-u)) (K := univ) (L := univ)
    isCompact_univ isCompact_univ (subset_univ _) (translate_cont' u).continuousOn (mapsTo_univ _ _)
    (translate_cont' (-u)).continuousOn
  have e : translate (-u) ∘ translate u = id := by
    funext w
    induction w using OnePoint.rec with
    | infty => rfl
    | coe z =>
        show pt (z + u + -u) = pt z
        rw [add_neg_cancel_right]
  rw [h, e]
  show Curve.ofFun c.run = c
  exact N1_2.ofFun_run (N4_3Rep.hasRep c)

theorem mapsTo_shift {a : ℂ} (ha : a.im = 0) : MapsTo (translate a) (closure half) (closure half) := by
  refine MapsTo.closure (fun w hw => ?_) (translate_cont' a)
  obtain ⟨z, hz, rfl⟩ := hw
  refine ⟨z + a, ?_, rfl⟩
  show 0 < (z + a).im
  rw [Complex.add_im, ha, add_zero]
  exact hz

theorem shifted_to {u : ℂ} (hu : u.im = 1) : MapsTo (translate u) shifted (closure half) := by
  intro w hw
  have e : translate u w = translate (u - Complex.I) (translate Complex.I w) := by
    induction w using OnePoint.rec with
    | infty => rfl
    | coe z =>
        show pt (z + u) = pt (z + Complex.I + (u - Complex.I))
        congr 1
        ring
  rw [e]
  refine mapsTo_shift ?_ hw
  rw [Complex.sub_im, hu, Complex.I_im, sub_self]

/-! ### What a good ray gives -/

theorem limit_of_good {γ : Ray} (h : γ ∈ Good) {u : ℂ} (hu : u.im = 1) :
    ∃ c, Tendsto (pre γ) atTop (𝓝 c) ∧ Tendsto (stage win u γ) atTop (𝓝 (c.map (translate u))) ∧
      Ray.limitPath hWin u γ = c.map (translate u) := by
  obtain ⟨hreg, ⟨c, hc⟩, -⟩ := h
  have h1 : Tendsto (stage win u γ) atTop (𝓝 (c.map (translate u))) :=
    ((N17_2Chart.continuous_mapCurve (translate_cont' u)).tendsto c).comp hc
  refine ⟨c, hc, h1, ?_⟩
  rw [limitPath_eq (V := win) (win_eq hu) hreg, CurveMeas.limitCurve_eq]
  exact h1.limUnder_eq

theorem trace_of_good {γ : Ray} (h : γ ∈ Good) {u : ℂ} (hu : u.im = 1) :
    (Ray.limitPath hWin u γ).trace ⊆ closure half := by
  obtain ⟨c, hc, -, he⟩ := limit_of_good h hu
  have h1 : c.trace ⊆ shifted :=
    (N17_2Chart.isClosed_traceIn isClosed_shifted).mem_of_tendsto hc (Eventually.of_forall h.2.2.1)
  rw [he, N30_2Trace.trace_map c (translate_cont' u)]
  exact ((shifted_to hu).mono_left h1).image_subset

theorem lands_of_good {γ : Ray} (h : γ ∈ Good) {u : ℂ} (hu : u.im = 1) (y : ℝ)
    (hl : Ray.lands hWin u γ (realPt y)) : (Ray.limitPath hWin u γ).finish = pt y := by
  obtain ⟨c, -, hst, he⟩ := limit_of_good h hu
  obtain ⟨hreg, -, -, hinc, hcons⟩ := h
  have hmono : StrictMono (exitT γ) := strictMono_nat_of_lt_succ hinc
  have hT : ∀ i, Ray.endTime (around hWin u) γ i = exitT γ i := fun i => by
    rw [exitT_eq hreg]
    show (γ i).exitTime (exhauster (around hWin u) i) = _
    rw [win_eq hu]
  have hfin : ∀ i, (stage win u γ i).finish = pt ((γ (i+1)).η (exitT γ i) + u) := by
    intro i
    have h1 : (pre γ i).finish = pt ((γ (i+1)).η (exitT γ i)) := by
      rw [← hcons i, finish_read (hreg _)]
    rw [stage_eq]
    rw [N6_3Fin.map_finish_of (translate_cont' u), h1, translate_pt]
  have hat : ∀ i t, t ∈ Ioc (exitT γ i) (exitT γ (i+1)) →
      Ray.atPoint hWin u γ t = (γ (i+1)).η t + u := by
    intro i t ht
    have hn : sInf {n | t ≤ Ray.endTime (around hWin u) γ n} = i+1 := by
      refine le_antisymm (Nat.sInf_le (by rw [mem_setOf_eq, hT]; exact ht.2)) ?_
      refine le_csInf ⟨i+1, by rw [mem_setOf_eq, hT]; exact ht.2⟩ fun m hm => ?_
      rw [mem_setOf_eq, hT] at hm
      exact hmono.lt_iff_lt.1 (ht.1.trans_le hm)
    show (Ray.atClock (around hWin u) γ t).η t + u = _
    unfold Ray.atClock
    rw [hn]
    show (γ (i+1)).η (min t t) + u = _
    rw [min_self]
  have hlim : Tendsto (fun i => (stage win u γ i).finish) atTop (𝓝 (pt y)) := by
    let _ := CurveBorel.sphMetric
    refine Metric.tendsto_atTop.2 fun ε hε => ?_
    obtain ⟨i0, hi0⟩ := hl (ε/2) (half_pos hε)
    refine ⟨i0, fun i hi => ?_⟩
    have hcont : Continuous fun t => pt ((γ (i+1)).η t + u) :=
      OnePoint.continuous_coe.comp ((hreg (i+1)).1.1.2.add continuous_const)
    have h2 : Tendsto (fun t => dist (pt ((γ (i+1)).η t + u)) (pt y)) (𝓝[>] (exitT γ i))
        (𝓝 (dist (pt ((γ (i+1)).η (exitT γ i) + u)) (pt y))) :=
      ((hcont.dist continuous_const).tendsto _).mono_left nhdsWithin_le_nhds
    have h3 : dist (pt ((γ (i+1)).η (exitT γ i) + u)) (pt y) ≤ ε/2 := by
      refine le_of_tendsto h2 ?_
      filter_upwards [Ioo_mem_nhdsGT (hinc i)] with t ht
      have htc : t ∈ Ioc (exitT γ i) (exitT γ (i+1)) := ⟨ht.1, ht.2.le⟩
      have h4 := hi0 t ⟨i+1, by rw [hT]; exact ht.2.le⟩ (by rw [hT]; exact (hmono.monotone hi).trans_lt ht.1)
      rw [hat i t htc] at h4
      exact (CurveBorel.dist_le_sdist _ _).trans (le_of_lt h4)
    show dist ((stage win u γ i).finish) (pt y) < ε
    rw [hfin]
    exact h3.trans_lt (half_lt_self hε)
  rw [he]
  exact tendsto_nhds_unique ((N17_2Ends.continuous_finish.tendsto _).comp hst) hlim

/-! ### The law of the flow ray gives good rays -/

theorem flow_good (hX : HalfRayConv) {p : PairParameters} (hp : p.good) (L R c : ℝ) {u : ℂ} (huH : u ∈ H) (hu : u.im = 1) :
    IsProbabilityMeasure ((maximal (Seed.flow p.q 0 0) (around hWin u)
        (fun w => lensMean L R (w+u) + c)).map Prod.fst) ∧
      ∀ᵐ γ ∂(maximal (Seed.flow p.q 0 0) (around hWin u) (fun w => lensMean L R (w+u) + c)).map Prod.fst,
        γ ∈ Good := by
  have hk : flowing p.q := ⟨hp.1.1, hp.1.2⟩
  have h22 : N25_6Fin.Frozen22_1 := @IGBlueprint.n22_1
  have hp0 : (Seed.flow p.q 0 0).good := N25_6Fin.good_flow hk
  set b := steps (L+c) (R+c) with hbdef
  have hb : b.valid := steps_valid _ _
  have hmean : ∀ w ∈ points (around hWin u), (fun w => lensMean L R (w+u) + c) w = b.mean (w+u) := by
    intro w hw
    rw [steps_mean _ _ (N25_6Fin.mem_around_hWin.1 hw)]
    unfold lensMean
    ring
  rw [maximal_congr (p := Seed.flow p.q 0 0) hmean]
  set J := maximal (Seed.flow p.q 0 0) (around hWin u) (fun w => b.mean (w+u)) with hJdef
  have hV : properData (around hWin u) (fun w => b.mean (w+u)) := N25_6Fin.proper_steps hb huH
  have hM := N25_6Fin.maximal_spec h22 hp0 hV
  have : IsProbabilityMeasure J := hM.1
  refine ⟨(Measure.isProbabilityMeasure_map_iff measurable_fst.aemeasurable).2 this, ?_⟩
  -- the law itself: continuity, exit times, prefixes
  have hE := N25_6Fin.exhausts_spec h22 hp0 hV
  have hadm : ∀ n, ∀ᵐ y ∂ J, (y.1 n).stoppedAt (exhauster (around hWin u) n) ∧
      (y.1 n).admissibleTo ((y.1 n).exitTime (exhauster (around hWin u) n)) := by
    intro n
    have h1 : ExitPrescription (Seed.flow p.q 0 0) (fun w => b.mean (w+u)) (exhauster (around hWin u) n)
        (exitJoint (Seed.flow p.q 0 0) (fun w => b.mean (w+u)) (exhauster (around hWin u) n) (around hWin u)) :=
      Classical.epsilon_spec ((h22 _ _ _ hp0 hV).1 _ (hE.1 n).1).1.exists
    have h2 := h1.2.1
    rw [← (hM.2.2 n).2] at h2
    filter_upwards [ae_of_ae_map (hM.2.2 n).1 h2] with y hy
    exact ⟨hy.1, hy.2.1⟩
  have hJ : ∀ᵐ y ∂ J, (∀ i, y.1 i ∈ N22_1.PrefixRegular) ∧ (∀ i, (pre y.1 i).trace ⊆ shifted) ∧
      (∀ i, exitT y.1 i < exitT y.1 (i+1)) ∧
      ∀ i, (N22_1.prefixRead (exitT y.1 i, y.1 (i+1))).finish = (pre y.1 i).finish := by
    filter_upwards [ae_all_iff.2 hadm, N25_6Fin.ae_walks h22 hp0 hV] with y hy hw
    have hreg : ∀ i, y.1 i ∈ N22_1.PrefixRegular := fun i =>
      N22_1.prefixRegular_of_cont (N22_1.continuous_stopped_plane (hy i).1 (hy i).2) (hy i).2.1.1
    have hT : ∀ i, exitT y.1 i = Ray.endTime (around hWin u) y.1 i := fun i => by
      rw [exitT_eq hreg]
      show _ = (y.1 i).exitTime (exhauster (around hWin u) i)
      rw [win_eq hu]
    refine ⟨hreg, fun i => ?_, fun i => ?_, fun i => ?_⟩
    · refine trace_read (hreg i) _ ?_ fun t ht => ?_
      · show translate Complex.I (pt 0) ∈ closure half
        rw [translate_pt, zero_add]
        exact subset_closure ⟨Complex.I, show 0 < Complex.I.im by simp, rfl⟩
      · rw [hT i] at ht
        have h1 := N25_6Fin.mem_around_hWin.1 (hw.inside i t ht)
        show translate Complex.I (pt ((y.1 i).η t)) ∈ closure half
        rw [translate_pt]
        refine subset_closure ⟨(y.1 i).η t + Complex.I, ?_, rfl⟩
        have h2 : 0 < ((y.1 i).η t + u).im := h1
        show 0 < ((y.1 i).η t + Complex.I).im
        rw [Complex.add_im, Complex.I_im]
        rwa [Complex.add_im, hu] at h2
    · rw [hT i, hT (i+1)]
      exact hw.strict i
    · unfold pre
      rw [finish_read (hreg _), finish_read (hreg _), hT i]
      have h1 := (hw.past (Nat.le_succ i)).2 (mem_Iic.2 le_rfl)
      rw [← h1]
  have hJ' : ∀ᵐ γ ∂ J.map Prod.fst, (∀ i, γ i ∈ N22_1.PrefixRegular) ∧ (∀ i, (pre γ i).trace ⊆ shifted) ∧
      (∀ i, exitT γ i < exitT γ (i+1)) ∧
      ∀ i, (N22_1.prefixRead (exitT γ i, γ (i+1))).finish = (pre γ i).finish := by
    refine (ae_map_iff measurable_fst.aemeasurable ?_).2 hJ
    exact measurableSet_regular.inter (measurableSet_inside.inter (measurableSet_increase.inter measurableSet_joins))
  -- the limit: node 43.2
  obtain ⟨hHV, hclosed⟩ := hX p.q b u hk hb huH
  obtain ⟨-, hsample⟩ := hHV
  obtain ⟨-, -, hlaw⟩ := hsample
  rw [if_neg (show (Background.proper hWin b.mean).U ≠ ⊤ from N25_6Fin.hWin_ne_top)] at hlaw
  set F := halfRay p.q 0 b u with hFdef
  have hmap : b.law.map F = J.map Prod.fst := by
    have e : (fun w => (Background.proper hWin b.mean).m (w+u) + 0 * (Seed.flow p.q 0 0).σ) =
        fun w => b.mean (w+u) := by
      funext w
      rw [zero_mul, add_zero]
      rfl
    have h1 := hlaw.2
    have h2 := hlaw.1
    rw [e] at h1
    have h3 : b.law.map F = (b.law.map (fun x => (F x, moveField (around hWin u) u
        (0 * (Seed.flow p.q 0 0).σ) (id x)))).map Prod.fst :=
      (AEMeasurable.map_map_of_aemeasurable measurable_fst.aemeasurable h2).symm
    rw [h3]
    exact congrArg (Measure.map Prod.fst) h1
  have hFm : AEMeasurable F b.law := by
    have h2 := hlaw.1
    exact measurable_fst.comp_aemeasurable h2
  have hreg : ∀ᵐ h ∂b.law, ∀ i, F h i ∈ N22_1.PrefixRegular := by
    have h1 : ∀ᵐ γ ∂b.law.map F, ∀ i, γ i ∈ N22_1.PrefixRegular := by
      rw [hmap]
      exact hJ'.mono fun _ h => h.1
    exact ae_of_ae_map hFm h1
  have hconv : ∀ᵐ γ ∂ J.map Prod.fst, ∃ c, Tendsto (pre γ) atTop (𝓝 c) := by
    rw [← hmap]
    refine (ae_map_iff hFm measurableSet_converges).2 ?_
    filter_upwards [hreg, hclosed] with h hr hc
    have h1 : Tendsto (Ray.geometry hWin u (F h)) atTop (𝓝 (halfPath p.q 0 b u h)) :=
      (CurveMeas.directedLimit_iff _ _).1 hc
    have h2 : Ray.geometry hWin u (F h) = stage win u (F h) := by
      funext i
      have h3 : N20_0.planeContinuous (F h i) = F h i := if_pos (hr i).1
      show ((F h i).exitPath (exhauster (around hWin u) i)).map (translate u) = _
      unfold stage PlaneRay.exitPath
      rw [win_eq hu, h3, N22_1.prefixRead_eq (hr i)]
    rw [h2] at h1
    refine ⟨(halfPath p.q 0 b u h).map (translate (-u)), ?_⟩
    have h4 := ((N17_2Chart.continuous_mapCurve (translate_cont' (-u))).tendsto _).comp h1
    refine h4.congr fun i => ?_
    show (stage win u (F h) i).map (translate (-u)) = pre (F h) i
    rw [stage_eq, back]
  filter_upwards [hJ', hconv] with γ h1 h2
  exact ⟨h1.1, h2, h1.2.1, h1.2.2.1, h1.2.2.2⟩

/-! ### Through the kernel -/

theorem seed_mem {e : Exp} {x : DirectedPair} {j : Bool} (h : ∃ l, lensProp e x j l) : chartSeed e x j ∈ H := by
  have hl : lensProp e x j (lensOf e x j) := Classical.epsilon_spec h
  obtain ⟨-, ⟨u0, hu0, -, he0⟩, -⟩ := hl
  exact (Classical.epsilon_spec (p := fun u => u ∈ H ∧ (lensOf e x j).liftMap u = e.logSeed j)
    ⟨u0, hu0, he0⟩).1

theorem ae_good (hL : LensMeas) (hX : HalfRayConv) (p : PairParameters) (P : Measure DirectedPair) (e : Exp)
    (κ : Kernel DirectedPair (Ray × Ray)) (s : Setting p P e κ) (j : Bool) :
    ∀ᵐ q ∂(P ⊗ₘ κ), (∃ l, lensProp e q.1 j l) → rayOf q.2 j ∈ Good := by
  have : IsProbabilityMeasure P := s.resampling.1
  have : IsMarkovKernel κ := s.markov
  set A := {x : DirectedPair | ∃ l, lensProp e x j l} with hAdef
  have hAn : NullMeasurableSet A P := hL p P s.good s.resampling e j
  set A' := toMeasurable P A with hA'def
  have hA'm : MeasurableSet A' := measurableSet_toMeasurable _ _
  have hAA' : A' =ᵐ[P] A := hAn.toMeasurable_ae_eq
  have hTm : MeasurableSet {q : DirectedPair × (Ray × Ray) | q.1 ∈ A' → rayOf q.2 j ∈ Good} := by
    have e1 : {q : DirectedPair × (Ray × Ray) | q.1 ∈ A' → rayOf q.2 j ∈ Good} =
        (Prod.fst ⁻¹' A')ᶜ ∪ (fun q => rayOf q.2 j) ⁻¹' Good := by
      ext q
      exact imp_iff_not_or
    rw [e1]
    exact (measurable_fst hA'm).compl.union (measurable_rayOf j measurableSet_good)
  have h : ∀ᵐ q ∂(P ⊗ₘ κ), q.1 ∈ A' → rayOf q.2 j ∈ Good := by
    rw [Measure.ae_compProd_iff hTm]
    filter_upwards [s.law, hAA'.mem_iff] with x hx hxA
    by_cases h : x ∈ A'
    swap
    · exact ae_of_all _ fun _ h' => absurd h' h
    have hA : ∃ l, lensProp e x j l := hxA.1 h
    have hfl := flow_good hX s.good (bankL p (e.side j)) (bankR p (e.side j))
      (rayAngle p (e.side j) j * (Seed.flow p.q 0 0).σ) (seed_mem hA) (seed_height hA)
    have hlaw : auxLaw p e x j = flowRayLaw p e x j := by
      unfold auxLaw
      rw [if_pos ⟨hA, hfl.1⟩]
    have hprob : ∀ i, IsProbabilityMeasure (auxLaw p e x i) := by
      intro i
      unfold auxLaw
      split_ifs with hh
      · exact hh.2
      · infer_instance
    have := hprob false
    have := hprob true
    have h1 : ∀ᵐ γ ∂auxLaw p e x j, γ ∈ Good := by
      rw [hlaw]
      exact hfl.2
    have h2 : ∀ᵐ γ ∂κ x, rayOf γ j ∈ Good := by
      rw [hx]
      cases j
      · exact Measure.quasiMeasurePreserving_fst.ae h1
      · exact Measure.quasiMeasurePreserving_snd.ae h1
    exact h2.mono fun _ h3 _ => h3
  exact h.mono fun q hq hl => hq (subset_toMeasurable P A hl)

theorem rayGood_of (hL : LensMeas) (hX : HalfRayConv) : RayGood := by
  intro p P e κ s j
  filter_upwards [ae_good hL hX p P e κ s j] with q hq hl
  have h := hq hl
  exact ⟨fun i => ⟨(h.1 i).1, by
    have h1 := (h.1 i).2
    rw [Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
    obtain ⟨N, hN⟩ := h1 k
    have h2 : ∀ t ≤ -((N : ℝ)), ‖(rayOf q.2 j i).η t‖ ≤ 1/((k:ℝ)+1) := by
      have hc : Continuous (rayOf q.2 j i).η := (h.1 i).1.1.2
      have hcl : IsClosed {t : ℝ | ‖(rayOf q.2 j i).η t‖ ≤ 1/((k:ℝ)+1)} := isClosed_le hc.norm continuous_const
      intro t ht
      have h3 : Iio (-((N : ℝ))) ⊆ closure (Iio (-((N : ℝ))) ∩ range ((↑) : ℚ → ℝ)) :=
        Rat.denseRange_cast.open_subset_closure_inter isOpen_Iio
      have h4 : Iic (-((N : ℝ))) ⊆ {t : ℝ | ‖(rayOf q.2 j i).η t‖ ≤ 1/((k:ℝ)+1)} := by
        rw [← closure_Iio]
        refine closure_minimal (h3.trans (closure_minimal ?_ hcl)) hcl
        rintro _ ⟨hr, r, rfl⟩
        exact hN r (le_of_lt hr)
      exact h4 ht
    filter_upwards [eventually_le_atBot (-((N : ℝ)))] with t ht
    rw [dist_zero_right]
    exact (h2 t ht).trans_lt hk⟩, trace_of_good h (seed_height hl)⟩

theorem rayLands_of (hL : LensMeas) (hX : HalfRayConv) : RayLands := by
  intro p P e κ s j
  filter_upwards [ae_good hL hX p P e κ s j] with q hq hl y hy
  exact lands_of_good (hq hl) (seed_height hl) y hy


end IGBlueprint.E3.RayW
end
