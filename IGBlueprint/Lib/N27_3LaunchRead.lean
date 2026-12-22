import IGBlueprint.Lib.N27_3SlitChartDefs
import IGBlueprint.Lib.N27_3_SlitNest
import IGBlueprint.Lib.N27_4LocalRecMeas
import IGBlueprint.Lib.N27_5TravelRuns
import IGBlueprint.Lib.N29_2AnalyticReadCore
import IGBlueprint.Lib.N27_1ArgGrid
import IGBlueprint.Lib.N4_6FieldCode
import IGBlueprint.Lib.N15_3Sole
import IGBlueprint.Lib.N27_3ArmNest
import IGBlueprint.Lib.N27_3_ChartSide
import IGBlueprint.Lib.N27_3_OrientPrefix
import IGBlueprint.Lib.N8_2ArcCompose
import IGBlueprint.Lib.N24_3MarkedChartRead

/-! Piece of `slitTransfer` of node 27.3: the local reading of a launch is a measurable function of
the parameter on which its chart depends. The argument lift, the embedding on the closed cap, its
inverse and the hitting time of the inner edge are all read by countable limits. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped ENNReal Real Classical

namespace IGBlueprint.Lib.N27_3

open IGBlueprint IGBlueprint.Lib

namespace LaunchRead

/-- Increment of a continuous argument of `g` along the path `γ`, read from grid sums. -/
def turn (g : ℂ → ℂ) (γ : ℝ → ℂ) : ℝ :=
  limUnder atTop (fun m => N27_1.gridArg (fun t => g (γ t.re) / g (γ 0)) 1 m)

theorem turn_eq {S : Set ℂ} {g : ℂ → ℂ} {a : ℂ → ℝ} (ha : ContinuousOn a S)
    (hg : ∀ z ∈ S, ArgOf (a z) (g z)) {γ : ℝ → ℂ} (hγ : ContinuousOn γ (Icc 0 1))
    (hm : MapsTo γ (Icc 0 1) S) : turn g γ = a (γ 1) - a (γ 0) := by
  have h0S : γ 0 ∈ S := hm (left_mem_Icc.2 zero_le_one)
  set L : ℝ → ℝ := fun τ => a (γ τ) with hL
  have hLc : ContinuousOn L (Icc 0 1) := ha.comp hγ hm
  have key : ∀ τ ∈ Icc (0 : ℝ) 1,
      (Complex.arg (g (γ τ) / g (γ 0)) : AddCircle (2 * π)) = ((L τ - L 0 : ℝ) : AddCircle (2 * π)) := by
    intro τ hτ
    have h1 := hg _ (hm hτ)
    have h2 := hg _ h0S
    have h3 : ArgOf (L τ - L 0) (g (γ τ) / g (γ 0)) := N27_3.argOf_div h1 h2
    have h4 : ArgOf (Complex.arg (g (γ τ) / g (γ 0))) (g (γ τ) / g (γ 0)) :=
      N27_3.argOf_argument h3.1
    have h5 := N27_1.coe_eq_of_argOf h4 h3
    rwa [AddCircle.coe_sub, sub_eq_zero] at h5
  have h : ∀ᶠ m in atTop,
      N27_1.gridArg (fun t => g (γ t.re) / g (γ 0)) 1 m = a (γ 1) - a (γ 0) := by
    filter_upwards [N21_3.eventually_sum_rep_eq (r := 2 * π) zero_le_one hLc,
      eventually_gt_atTop 0] with m hm' hm0
    have hmem : ∀ j ≤ m, N21_3.tgrid 0 1 m j ∈ Icc (0 : ℝ) 1 := fun j hj => by
      have hmr : (0 : ℝ) < m := Nat.cast_pos.2 hm0
      have he : N21_3.tgrid 0 1 m j = (j : ℝ) / m := by
        unfold N21_3.tgrid; ring
      rw [he]
      exact ⟨by positivity, (div_le_one hmr).2 (Nat.cast_le.2 hj)⟩
    refine Eq.trans ?_ hm'
    unfold N27_1.gridArg
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [Finset.mem_range] at hi
    congr 1
    simp only [mul_one, Complex.ofReal_re]
    rw [AddCircle.coe_sub, key _ (hmem _ hi), key _ (hmem _ hi.le), ← AddCircle.coe_sub]
    congr 1
    ring
  exact (tendsto_const_nhds.congr' (h.mono fun m hm => hm.symm)).limUnder_eq

theorem measurable_turn {X : Type*} [MeasurableSpace X] {g : X → ℂ → ℂ} {γ : X → ℝ → ℂ}
    (hg : Measurable (Function.uncurry g)) (hγ : Measurable (Function.uncurry γ)) :
    Measurable (fun x => turn (g x) (γ x)) := by
  have hG : Measurable (Function.uncurry fun x (t : ℂ) => g x (γ x t.re) / g x (γ x 0)) := by
    have h1 : Measurable fun p : X × ℂ => γ p.1 p.2.re :=
      hγ.comp (measurable_fst.prodMk (Complex.measurable_re.comp measurable_snd))
    have h0 : Measurable fun p : X × ℂ => γ p.1 0 :=
      hγ.comp (measurable_fst.prodMk measurable_const)
    exact (hg.comp (measurable_fst.prodMk h1)).div (hg.comp (measurable_fst.prodMk h0))
  refine (StronglyMeasurable.limUnder fun m => ?_).measurable
  exact ((N27_1.measurable_gridArg hG m).comp
    (measurable_id.prodMk (measurable_const (a := (1 : ℂ))))).stronglyMeasurable

/-- A continuous argument with limit zero at a boundary point is a measurable function of the
data of the function whose argument it is. -/
theorem exists_argRead {U : Set ℂ} (hU : IsOpen U) (hUc : IsPreconnected U) {x : ℂ}
    (hx : x ∈ closure U) {Ω : Type} [MeasurableSpace Ω] (D : Ω → ℂ → ℂ)
    (hD : Measurable fun p : Ω × ℂ => D p.1 p.2) :
    ∃ a : Ω × ℂ → ℝ, Measurable a ∧ ∀ (h : Ω) (α : ℂ → ℝ), ContinuousOn α U →
      (∀ z ∈ U, ArgOf (α z) (D h z)) → Tendsto α (𝓝[U] x) (𝓝 0) →
      ∀ z ∈ U, a (h, z) = α z := by
  have hne : U.Nonempty := closure_nonempty_iff.1 ⟨x, hx⟩
  obtain ⟨p0, hp0⟩ := hne
  have hpc : IsPathConnected U := hU.isConnected_iff_isPathConnected.1
    ⟨⟨p0, hp0⟩, hUc⟩
  have hz : ∀ m : ℕ, ∃ w ∈ U, dist x w < 1 / ((m : ℝ) + 1) := fun m =>
    Metric.mem_closure_iff.1 hx _ (by positivity)
  choose zm hzmU hzm using hz
  have hpath : ∀ w : ℂ, ∃ γ : ℝ → ℂ, Continuous γ ∧ (w ∈ U →
      MapsTo γ (Icc 0 1) U ∧ γ 0 = p0 ∧ γ 1 = w) := by
    intro w
    by_cases hw : w ∈ U
    · have hj := hpc.joinedIn p0 hp0 w hw
      refine ⟨hj.somePath.extend, hj.somePath.continuous_extend, fun _ => ⟨?_, ?_, ?_⟩⟩
      · intro t ht
        rw [Path.extend_apply _ ht]
        exact hj.somePath_mem _
      · exact hj.somePath.extend_zero
      · exact hj.somePath.extend_one
    · exact ⟨fun _ => p0, continuous_const, fun h => absurd h hw⟩
  choose P hPc hP using hpath
  obtain ⟨e, he⟩ := exists_surjective_nat (ℕ × ℚ)
  set c : ℕ → ℂ := fun n => TopologicalSpace.denseSeq ℂ (e n).1 with hc
  set B : ℕ → Set ℂ := fun n => ball (c n) ((e n).2 : ℝ) with hB
  have hcover : ∀ z ∈ U, ∃ n, z ∈ B n ∧ B n ⊆ U := by
    intro z hzU
    obtain ⟨ε, hε, hsub⟩ := Metric.isOpen_iff.1 hU z hzU
    obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show ε / 4 < ε / 2 by linarith)
    obtain ⟨i, hi⟩ := (TopologicalSpace.denseRange_denseSeq ℂ).exists_dist_lt z
      (show (0 : ℝ) < ε / 4 by positivity)
    obtain ⟨n, hn⟩ := he (i, q)
    have hcn : c n = TopologicalSpace.denseSeq ℂ i := by simp only [hc, hn]
    have hBn : B n = ball (TopologicalSpace.denseSeq ℂ i) (q : ℝ) := by
      simp only [hB, hcn, hn]
    refine ⟨n, ?_, ?_⟩
    · rw [hBn, mem_ball]; exact hi.trans hq1
    · rw [hBn]
      intro w hw
      refine hsub ?_
      rw [mem_ball] at hw ⊢
      calc dist w z ≤ dist w (TopologicalSpace.denseSeq ℂ i)
            + dist (TopologicalSpace.denseSeq ℂ i) z := dist_triangle _ _ _
        _ < q + ε / 4 := add_lt_add hw (by rwa [dist_comm])
        _ < ε := by linarith
  have hex : ∀ z : ℂ, ∃ n, (z ∈ B n ∧ B n ⊆ U) ∨ (z ∉ U ∧ n = 0) := by
    intro z
    by_cases hzU : z ∈ U
    · obtain ⟨n, hn⟩ := hcover z hzU
      exact ⟨n, Or.inl hn⟩
    · exact ⟨0, Or.inr ⟨hzU, rfl⟩⟩
  set j : ℂ → ℕ := fun z => Nat.find (hex z) with hj
  have hjm : Measurable j := by
    refine measurable_find hex fun k => ?_
    have h1 : MeasurableSet {z : ℂ | z ∈ B k ∧ B k ⊆ U} :=
      (measurableSet_ball (x := c k)).inter (MeasurableSet.const (B k ⊆ U))
    have h2 : MeasurableSet {z : ℂ | z ∉ U ∧ k = 0} :=
      hU.measurableSet.compl.inter (MeasurableSet.const (k = 0))
    exact h1.union h2
  set A : ℕ → ℕ → Ω × ℂ → ℝ := fun n m q =>
    turn (D q.1) (P (c n)) + turn (D q.1) (fun t => c n + (t : ℂ) * (q.2 - c n))
      - turn (D q.1) (P (zm m)) with hA
  have hDq : Measurable (Function.uncurry fun q : Ω × ℂ => D q.1) :=
    hD.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)
  have hPm : ∀ w : ℂ, Measurable (Function.uncurry fun _ : Ω × ℂ => P w) := fun w =>
    (hPc w).measurable.comp measurable_snd
  have hAm : ∀ n m, Measurable (A n m) := by
    intro n m
    have hseg : Measurable (Function.uncurry fun (q : Ω × ℂ) (t : ℝ) =>
        c n + (t : ℂ) * (q.2 - c n)) :=
      measurable_const.add ((Complex.measurable_ofReal.comp measurable_snd).mul
        ((measurable_snd.comp measurable_fst).sub measurable_const))
    exact ((measurable_turn hDq (hPm _)).add (measurable_turn hDq hseg)).sub
      (measurable_turn hDq (hPm _))
  refine ⟨fun q => limUnder atTop (fun m => A (j q.2) m q), ?_, ?_⟩
  · refine (StronglyMeasurable.limUnder fun m => ?_).measurable
    have h2 : Measurable fun r : ℕ × (Ω × ℂ) => A r.1 m r.2 :=
      measurable_from_prod_countable_right fun n => hAm n m
    exact (h2.comp ((hjm.comp measurable_snd).prodMk measurable_id)).stronglyMeasurable
  intro h α hα harg hlim z hzU
  have hn : z ∈ B (j z) ∧ B (j z) ⊆ U := by
    rcases Nat.find_spec (hex z) with h | h
    · exact h
    · exact absurd hzU h.1
  set n := j z with hnj
  have hr : (0 : ℝ) < (e n).2 := dist_nonneg.trans_lt (mem_ball.1 hn.1)
  have hcU : c n ∈ U := hn.2 (mem_ball_self hr)
  have hseg : turn (D h) (fun t => c n + (t : ℂ) * (z - c n)) = α z - α (c n) := by
    have h1 := turn_eq (S := U) hα harg (γ := fun t : ℝ => c n + (t : ℂ) * (z - c n))
      (Continuous.continuousOn (by fun_prop)) (fun t ht => hn.2 (by
        have := (convex_ball (c n) ((e n).2 : ℝ)).add_smul_sub_mem (mem_ball_self hr) hn.1 ht
        simpa only [Complex.real_smul] using this))
    simpa using h1
  have hpt : ∀ w ∈ U, turn (D h) (P w) = α w - α p0 := by
    intro w hw
    obtain ⟨hm, h0, h1⟩ := hP w hw
    rw [turn_eq hα harg (hPc w).continuousOn hm, h0, h1]
  have hval : ∀ m, A n m (h, z) = α z - α (zm m) := by
    intro m
    simp only [hA]
    rw [hseg, hpt _ hcU, hpt _ (hzmU m)]
    ring
  have hzt : Tendsto zm atTop (𝓝[U] x) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall hzmU⟩
    refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg)
      (fun m => ?_) tendsto_one_div_add_atTop_nhds_zero_nat)
    rw [dist_comm]; exact (hzm m).le
  have htend : Tendsto (fun m => A n m (h, z)) atTop (𝓝 (α z - 0)) := by
    simp_rw [hval]
    exact tendsto_const_nhds.sub (hlim.comp hzt)
  rw [sub_zero] at htend
  exact htend.limUnder_eq

/-- The values of an embedding on the closed cap, read from its chart inside. -/
theorem exists_embedRead (U : Set ℂ) {Ω : Type} [MeasurableSpace Ω] (F : Ω → ℂ → ℂ)
    (hF : Measurable fun p : Ω × ℂ => F p.1 p.2) :
    ∃ E : ℂ → Ω → Sph, (∀ w, Measurable (E w)) ∧ ∀ (h : Ω) (f : Sph → Sph),
      ContinuousOn f (pt '' closure U) → (∀ w ∈ U, f (pt w) = pt (F h w)) →
      ∀ w ∈ closure U, E w h = f (pt w) := by
  letI : MetricSpace Sph := CurveBorel.sphMetric
  haveI : SecondCountableTopology Sph := CurveBorel.sph_secondCountable
  haveI : BorelSpace Sph := PathMeasurable.sph_borel
  have hu : ∀ (w : ℂ) (n : ℕ), ∃ u : ℂ, w ∈ closure U → u ∈ U ∧ dist w u < 1 / ((n : ℝ) + 1) := by
    intro w n
    by_cases hw : w ∈ closure U
    · obtain ⟨u, hu, hd⟩ := Metric.mem_closure_iff.1 hw (1 / ((n : ℝ) + 1)) (by positivity)
      exact ⟨u, fun _ => ⟨hu, hd⟩⟩
    · exact ⟨w, fun h => absurd h hw⟩
  choose u hu using hu
  have hpt : Continuous (pt : ℂ → Sph) := OnePoint.continuous_coe
  refine ⟨fun w h => limUnder atTop (fun n => pt (F h (u w n))), fun w => ?_, ?_⟩
  · refine (StronglyMeasurable.limUnder fun n => ?_).measurable
    exact (hpt.measurable.comp (hF.comp (measurable_id.prodMk measurable_const))).stronglyMeasurable
  intro h f hf hval w hw
  have h1 : Tendsto (u w) atTop (𝓝 w) := by
    refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg)
      (fun n => ?_) tendsto_one_div_add_atTop_nhds_zero_nat)
    rw [dist_comm]; exact (hu w n hw).2.le
  have h2 : Tendsto (fun n => pt (u w n)) atTop (𝓝[pt '' closure U] (pt w)) :=
    tendsto_nhdsWithin_iff.2 ⟨(hpt.tendsto w).comp h1, Eventually.of_forall fun n =>
      mem_image_of_mem _ (subset_closure (hu w n hw).1)⟩
  have h3 := (hf (pt w) (mem_image_of_mem _ hw)).tendsto.comp h2
  refine (h3.congr fun n => ?_).limUnder_eq
  exact hval _ (hu w n hw).1

/-- The inverse of an embedding of a compact set, read from its values on a dense sequence. -/
theorem exists_invRead {K : Set ℂ} (hK : IsCompact K) (hne : K.Nonempty) {Ω : Type}
    [MeasurableSpace Ω] (E : ℂ → Ω → Sph) (hE : ∀ w, Measurable (E w)) :
    ∃ I : Ω × Sph → ℂ, Measurable I ∧ ∀ (h : Ω) (f : Sph → Sph),
      ContinuousOn f (pt '' K) → InjOn f (pt '' K) → (∀ w ∈ K, E w h = f (pt w)) →
      ∀ w ∈ K, I (h, f (pt w)) = w := by
  letI : MetricSpace Sph := CurveBorel.sphMetric
  haveI : SecondCountableTopology Sph := CurveBorel.sph_secondCountable
  haveI : BorelSpace Sph := PathMeasurable.sph_borel
  haveI : Nonempty K := hne.to_subtype
  set e : ℕ → K := TopologicalSpace.denseSeq K with he
  have hex : ∀ (n : ℕ) (p : Ω × Sph), ∃ i, dist (E (e i) p.1) p.2 < 1 / ((n : ℝ) + 1) ∨
      ((¬ ∃ i', dist (E (e i') p.1) p.2 < 1 / ((n : ℝ) + 1)) ∧ i = 0) := by
    intro n p
    by_cases h : ∃ i', dist (E (e i') p.1) p.2 < 1 / ((n : ℝ) + 1)
    · obtain ⟨i, hi⟩ := h
      exact ⟨i, Or.inl hi⟩
    · exact ⟨0, Or.inr ⟨h, rfl⟩⟩
  set idx : ℕ → Ω × Sph → ℕ := fun n p => Nat.find (hex n p) with hidx
  have hset : ∀ (n i : ℕ), MeasurableSet {p : Ω × Sph | dist (E (e i) p.1) p.2 < 1 / ((n : ℝ) + 1)} :=
    fun n i => measurableSet_lt (((hE _).comp measurable_fst).dist measurable_snd) measurable_const
  have hidxm : ∀ n, Measurable (idx n) := by
    intro n
    refine measurable_find (hex n) fun i => ?_
    have h1 : MeasurableSet {p : Ω × Sph | ∃ i', dist (E (e i') p.1) p.2 < 1 / ((n : ℝ) + 1)} := by
      rw [setOf_exists]
      exact MeasurableSet.iUnion fun i' => hset n i'
    exact (hset n i).union (h1.compl.inter (MeasurableSet.const (i = 0)))
  refine ⟨fun p => limUnder atTop (fun n => (e (idx n p) : ℂ)), ?_, ?_⟩
  · refine (StronglyMeasurable.limUnder fun n => ?_).measurable
    exact ((measurable_from_nat (f := fun i => (e i : ℂ))).comp (hidxm n)).stronglyMeasurable
  intro h f hf hinj hval w hw
  have hpt : Continuous (pt : ℂ → Sph) := OnePoint.continuous_coe
  have hfc : ContinuousOn (fun z => f (pt z)) K :=
    hf.comp hpt.continuousOn (mapsTo_image _ _)
  have hclose : ∀ n, dist (f (pt (e (idx n (h, f (pt w)))))) (f (pt w)) < 1 / ((n : ℝ) + 1) := by
    intro n
    have hε : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    obtain ⟨δ, hδ, hcont⟩ := Metric.continuousWithinAt_iff.1 (hfc w hw) _ hε
    obtain ⟨i, hi⟩ := (TopologicalSpace.denseRange_denseSeq K).exists_dist_lt ⟨w, hw⟩ hδ
    have hex' : ∃ i', dist (E (e i') h) (f (pt w)) < 1 / ((n : ℝ) + 1) := by
      refine ⟨i, ?_⟩
      rw [hval _ (e i).2]
      refine hcont (e i).2 ?_
      rw [dist_comm]
      exact hi
    rcases Nat.find_spec (hex n (h, f (pt w))) with h1 | h1
    · rw [← hval _ (e _).2]; exact h1
    · exact absurd hex' h1.1
  refine (hK.tendsto_nhds_of_unique_mapClusterPt
    (f := fun n => (e (idx n (h, f (pt w))) : ℂ))
    (Eventually.of_forall fun n => (e _).2) fun y hy hcl => ?_).limUnder_eq
  obtain ⟨ψ, hψ, hlim⟩ := TopologicalSpace.FirstCountableTopology.tendsto_subseq hcl
  have h1 : Tendsto (fun n => f (pt (e (idx (ψ n) (h, f (pt w)))))) atTop (𝓝 (f (pt y))) := by
    have h2 : Tendsto (fun n => (e (idx (ψ n) (h, f (pt w))) : ℂ)) atTop (𝓝[K] y) :=
      tendsto_nhdsWithin_iff.2 ⟨hlim, Eventually.of_forall fun n => (e _).2⟩
    exact (hfc y hy).tendsto.comp h2
  have h3 : Tendsto (fun n => f (pt (e (idx n (h, f (pt w)))))) atTop (𝓝 (f (pt w))) :=
    tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg)
      (fun n => (hclose n).le) tendsto_one_div_add_atTop_nhds_zero_nat)
  have h4 := tendsto_nhds_unique h1 (h3.comp hψ.tendsto_atTop)
  exact OnePoint.coe_injective (hinj (mem_image_of_mem _ hy) (mem_image_of_mem _ hw) h4)

attribute [local instance] CurveBorel.sphMetric in
/-- The hitting time of a closed set, read from the distances at rational times. -/
theorem firstTime_eq_iInf (c : Curve) {A : Set Sph}
    (hc : Continuous c.run) (hA : IsClosed A) (hne : A.Nonempty) (d : ℝ → ℝ)
    (hd : ∀ t, d t = infDist (c.run t) A) :
    (⨅ r : ℚ, if 0 ≤ r ∧ r ≤ 1 ∧ (⨅ q : ℚ, d (max 0 (min (q : ℝ) (r : ℝ)))) ≤ 0
      then (r : ℝ) else 1) = c.firstTime A := by
  have hdc : Continuous d := by
    rw [show d = fun t => infDist (c.run t) A from funext hd]
    exact (continuous_infDist_pt A).comp hc
  have hd0 : ∀ t, 0 ≤ d t := fun t => (hd t).symm ▸ infDist_nonneg
  have hmem : ∀ t, d t ≤ 0 → c.run t ∈ A := by
    intro t ht
    refine (hA.mem_iff_infDist_zero hne).2 ?_
    rw [← hd]
    exact le_antisymm ht (hd0 t)
  have hbdd : ∀ r : ℝ, BddBelow (range fun q : ℚ => d (max 0 (min (q : ℝ) r))) :=
    fun r => ⟨0, by rintro _ ⟨q, rfl⟩; exact hd0 _⟩
  have hit : ∀ r : ℚ, 0 ≤ r → ((⨅ q : ℚ, d (max 0 (min (q : ℝ) (r : ℝ)))) ≤ 0 ↔
      ∃ t ∈ Icc (0 : ℝ) r, c.run t ∈ A) := by
    intro r hr
    have hr' : (0 : ℝ) ≤ r := Rat.cast_nonneg.2 hr
    have hclamp : ∀ s : ℝ, max 0 (min s (r : ℝ)) ∈ Icc (0 : ℝ) r := fun s =>
      ⟨le_max_left _ _, max_le hr' (min_le_right _ _)⟩
    constructor
    · intro h
      obtain ⟨t, ht, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.2 hr') hdc.continuousOn
      refine ⟨t, ht, hmem t (le_trans ?_ h)⟩
      exact le_ciInf fun q => hmin (hclamp _)
    · rintro ⟨t, ht, htA⟩
      have htd : d t = 0 := by rw [hd]; exact infDist_zero_of_mem htA
      set g : ℝ → ℝ := fun s => d (max 0 (min s (r : ℝ))) with hg
      have hgc : Continuous g := hdc.comp (by fun_prop)
      have hgt : g t = 0 := by
        simp only [hg, min_eq_left ht.2, max_eq_right ht.1, htd]
      have h1 : IsClosed {s | (⨅ q : ℚ, d (max 0 (min (q : ℝ) (r : ℝ)))) ≤ g s} :=
        isClosed_le continuous_const hgc
      have h2 : ∀ s : ℝ, (⨅ q : ℚ, d (max 0 (min (q : ℝ) (r : ℝ)))) ≤ g s := fun s =>
        Rat.denseRange_cast.induction_on s h1 fun q => ciInf_le (hbdd r) q
      exact (h2 t).trans hgt.le
  set f : ℚ → ℝ := fun r =>
    if 0 ≤ r ∧ r ≤ 1 ∧ (⨅ q : ℚ, d (max 0 (min (q : ℝ) (r : ℝ)))) ≤ 0
      then (r : ℝ) else 1 with hf
  have hf0 : BddBelow (range f) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨r, rfl⟩
    simp only [hf]
    split_ifs with h
    · exact Rat.cast_nonneg.2 h.1
    · exact zero_le_one
  have hf1 : (⨅ r, f r) ≤ 1 := by
    refine (ciInf_le hf0 (-1)).trans (le_of_eq ?_)
    have : ¬ ((0 : ℚ) ≤ -1) := by norm_num
    simp only [hf, this, false_and, if_false]
  have hS0 : BddBelow (insert (1 : ℝ) {t ∈ unitInterval | c.run t ∈ A}) := by
    refine ⟨0, ?_⟩
    rintro t (rfl | ⟨ht, -⟩)
    · exact zero_le_one
    · exact ht.1
  refine le_antisymm ?_ ?_
  · refine le_csInf (insert_nonempty _ _) ?_
    rintro t (rfl | ⟨ht, htA⟩)
    · exact hf1
    refine le_of_forall_gt_imp_ge_of_dense fun s hs => ?_
    by_cases hs1 : 1 < s
    · exact hf1.trans hs1.le
    obtain ⟨r, hr1, hr2⟩ := exists_rat_btwn hs
    have hr0 : (0 : ℚ) ≤ r := by
      exact_mod_cast (ht.1.trans hr1.le)
    have hr1' : r ≤ 1 := by
      exact_mod_cast (hr2.le.trans (not_lt.1 hs1))
    refine (ciInf_le hf0 r).trans ?_
    have h := (hit r hr0).2 ⟨t, ⟨ht.1, hr1.le⟩, htA⟩
    simp only [hf, hr0, hr1', h, and_self, if_true]
    exact hr2.le
  · refine le_ciInf fun r => ?_
    simp only [hf]
    split_ifs with h
    · obtain ⟨t, ht, htA⟩ := (hit r h.1).1 h.2.2
      have hr1 : (r : ℝ) ≤ 1 := by exact_mod_cast h.2.1
      exact (csInf_le hS0 (mem_insert_of_mem _ ⟨⟨ht.1, ht.2.trans hr1⟩, htA⟩)).trans ht.2
    · exact csInf_le hS0 (mem_insert _ _)

/-- The closed outer cap of a launch, in the plane. -/
theorem cap_compact {C : Cap} (hC : C.valid) :
    closure (onSphere C.inside) = pt '' closure (points C.inside) ∧
      IsCompact (closure (points C.inside)) ∧ ((0 : ℝ) : ℂ) ∈ closure (points C.inside) := by
  have h := N5_2.closed_cap_image hC
  refine ⟨h, ?_, N27_3.arm_flat_closure hC ⟨hC.1.le, hC.2.1.le⟩⟩
  have h1 : IsCompact (pt '' closure (points C.inside)) := h ▸ isClosed_closure.isCompact
  exact (OnePoint.isOpenEmbedding_coe (X := ℂ)).isInducing.isCompact_iff.2 h1

theorem cap_preconnected {C : Cap} (hC : C.valid) : IsPreconnected (points C.inside) := by
  have h1 : IsPreconnected (onSphere C.inside) := by
    obtain ⟨y, -, hy⟩ := hC.2.2.2.2.2.1
    rw [hy]
    exact isPreconnected_connectedComponentIn
  exact (OnePoint.isOpenEmbedding_coe (X := ℂ)).isInducing.isPreconnected_image.1 h1

theorem launch_argOf {N : Nest} {B : Launch} (hB : B.valid N) (g : ℂ → ℂ)
    (hchart : ∀ w ∈ points N.outer.inside, localCoord B.embed w = g w) :
    ∀ z ∈ points N.outer.inside, ArgOf (B.arg z) (N29_2.derivativeRead g z) := by
  obtain ⟨-, -, -, -, -, -, hdiff, hlift, -⟩ := hB
  intro z hz
  have hUo : IsOpen (points N.outer.inside) := N.outer.inside.isOpen
  have heq : g =ᶠ[𝓝 z] localCoord B.embed := by
    filter_upwards [hUo.mem_nhds hz] with w hw using (hchart w hw).symm
  have h1 : DifferentiableAt ℂ g z :=
    (hdiff.differentiableAt (hUo.mem_nhds hz)).congr_of_eventuallyEq heq
  rw [N29_2.derivativeRead_eq h1, heq.deriv_eq]
  exact hlift.2 z hz

theorem launch_arg_tendsto {k : ℝ} {N : Nest} (hN : N.valid) {B : Launch}
    (hmatch : baseLaunch.matchesOn N k B) :
    Tendsto B.arg (𝓝[points N.outer.inside] ((0 : ℝ) : ℂ)) (𝓝 0) := by
  have hcap := hN.2.2.1
  obtain ⟨-, -, h0U⟩ := cap_compact hcap
  obtain ⟨-, ⟨v, hv1, hv2⟩, -⟩ := hmatch 0 ⟨hcap.1, hcap.2.1⟩
  haveI : (𝓝[points N.outer.inside] ((0 : ℝ) : ℂ)).NeBot :=
    mem_closure_iff_nhdsWithin_neBot.1 h0U
  have h1 : Tendsto (fun _ : ℂ => (0 : ℝ)) (𝓝[points N.outer.inside] ((0 : ℝ) : ℂ))
      (𝓝 v) := hv1
  have h2 : v = 0 := tendsto_nhds_unique h1 tendsto_const_nhds
  rw [h2] at hv2
  exact hv2

theorem measurable_chartDeriv {Ω : Type} [MeasurableSpace Ω] (φ : Ω → ℂ → ℂ)
    (hφ : Measurable fun p : Ω × ℂ => φ p.1 p.2) :
    Measurable fun p : Ω × ℂ => N29_2.derivativeRead (φ p.1) p.2 :=
  N24_3.measurable_joint_derivativeRead (F := fun p : Ω × ℂ => φ p.1 p.2) hφ

/-- The argument of a launch on the outer cap is a measurable function of the parameter. -/
theorem exists_launchArg {k : ℝ} {N : Nest} (hN : N.valid)
    {Ω : Type} [MeasurableSpace Ω] (φ : Ω → ℂ → ℂ)
    (hφ : Measurable fun p : Ω × ℂ => φ p.1 p.2) :
    ∃ a : Ω × ℂ → ℝ, Measurable a ∧
      ∀ (h : Ω) (B : Launch), B.valid N → baseLaunch.matchesOn N k B →
        (∀ w ∈ points N.outer.inside, localCoord B.embed w = φ h w) →
        ∀ z ∈ points N.outer.inside, a (h, z) = B.arg z := by
  have hcap := hN.2.2.1
  obtain ⟨-, -, h0U⟩ := cap_compact hcap
  obtain ⟨a, ha, haspec⟩ := exists_argRead (N.outer.inside.isOpen) (cap_preconnected hcap) h0U
    (fun h z => N29_2.derivativeRead (φ h) z) (measurable_chartDeriv φ hφ)
  refine ⟨a, ha, fun h B hB hmatch hchart => ?_⟩
  have hB' := id hB
  obtain ⟨-, -, -, -, -, -, -, hlift, -⟩ := hB'
  exact haspec h B.arg hlift.1 (launch_argOf hB (φ h) hchart) (launch_arg_tendsto hN hmatch)

/-- The pulled back field on the middle cap is a measurable function of the parameter. -/
theorem exists_fieldRead {k : ℝ} {N M : Nest} (hN : N.valid) (hM : M.valid)
    {Ω : Type} [MeasurableSpace Ω] (φ : Ω → ℂ → ℂ)
    (hφ : Measurable fun p : Ω × ℂ => φ p.1 p.2) :
    ∃ R : Ω × Fld M.middle.inside → Fld N.middle.inside, Measurable R ∧
      ∀ (h : Ω) (B : Launch), B.valid N → baseLaunch.matchesOn N k B →
        (∀ w ∈ points N.outer.inside, localCoord B.embed w = φ h w) →
        MapsTo (localCoord B.embed) (closure (points N.outer.inside))
          (closure (points M.inner.inside)) →
        ∀ f : Fld M.middle.inside,
          R (h, f) = coordField N.middle.inside (localCoord B.embed) B.arg (chi k) f := by
  obtain ⟨hclos, hKc, h0U⟩ := cap_compact hN.2.2.1
  obtain ⟨a, ha, haspec⟩ := exists_launchArg (k := k) hN φ hφ
  obtain ⟨E, hE, hEspec⟩ := exists_embedRead (points N.outer.inside) φ hφ
  obtain ⟨I, hI, hIspec⟩ := exists_invRead hKc ⟨_, h0U⟩ E hE
  have hGm : ∀ y : ℂ, Measurable fun h => I (h, pt y) := fun y =>
    hI.comp (measurable_id.prodMk measurable_const)
  have hDm : ∀ y : ℂ, MeasurableSet
      {h | y ∈ {y | I (h, pt y) ∈ points N.middle.inside ∧ φ h (I (h, pt y)) = y}} := by
    intro y
    have h1 : MeasurableSet {h | I (h, pt y) ∈ points N.middle.inside} :=
      (hGm y) N.middle.inside.isOpen.measurableSet
    have h2 : MeasurableSet {h | φ h (I (h, pt y)) = y} :=
      measurableSet_eq_fun (hφ.comp (measurable_id.prodMk (hGm y))) measurable_const
    exact h1.inter h2
  have hbm : Measurable fun p : Ω × ℂ => -(chi k) * a (p.1, p.2) := measurable_const.mul ha
  obtain ⟨W, hW, hWspec⟩ := N4_6FieldCode.exists_pullAdd_version
    (U := M.middle.inside) (V := N.middle.inside) (F := φ) (G := fun h y => I (h, pt y))
    (D := fun h => {y | I (h, pt y) ∈ points N.middle.inside ∧ φ h (I (h, pt y)) = y})
    (b := fun h z => -(chi k) * a (h, z)) hDm hGm hbm
  refine ⟨W, hW, ?_⟩
  intro h B hB hmatch hchart hmap f
  have hVU : points N.middle.inside ⊆ points N.outer.inside := N4_1.middle_subset_outer hN
  have hBU : ∀ w ∈ points N.outer.inside, B.embed (pt w) = pt (φ h w) := fun w hw => by
    rw [(N4_1.embed_pt hB hw).1, hchart w hw]
  have hBc : ContinuousOn B.embed (pt '' closure (points N.outer.inside)) := hclos ▸ hB.2.2.1
  have hBi : InjOn B.embed (pt '' closure (points N.outer.inside)) := hclos ▸ hB.2.2.2.1
  have hEB := hEspec h B.embed hBc hBU
  have hIB := hIspec h B.embed hBc hBi hEB
  have hB' := id hB
  obtain ⟨-, -, -, -, -, -, hdiff, hlift, -⟩ := hB'
  have haB : ∀ z ∈ points N.middle.inside, a (h, z) = B.arg z := fun z hz =>
    haspec h B hB hmatch hchart z (hVU hz)
  have hφB : EqOn (φ h) (localCoord B.embed) (points N.middle.inside) := fun z hz =>
    (hchart z (hVU hz)).symm
  have hGinv : ∀ z ∈ points N.middle.inside, I (h, pt (φ h z)) = z := by
    intro z hz
    rw [← hBU z (hVU hz)]
    exact hIB z (subset_closure (hVU hz))
  have hinj : InjOn (φ h) (points N.middle.inside) :=
    ((N4_1.injOn_localCoord hB).mono hVU).congr hφB.symm
  have hmaps : MapsTo (φ h) (points N.middle.inside) (points M.middle.inside) := by
    intro z hz
    rw [hφB hz]
    have h2 := hmap (subset_closure (hVU hz))
    exact mem_middle_of_closure_inner hM
      (map_mem_closure OnePoint.continuous_coe h2 (mapsTo_image _ _))
      (N4_1.embed_pt hB (hVU hz)).2
  have hbc : ContinuousOn (fun z => -(chi k) * a (h, z)) (points N.middle.inside) :=
    ((continuousOn_const (c := -(chi k))).mul (hlift.1.mono hVU)).congr fun z hz => by
      simp only [haB z hz, Pi.mul_apply]
  have hDval : {y | I (h, pt y) ∈ points N.middle.inside ∧ φ h (I (h, pt y)) = y}
      = φ h '' points N.middle.inside := by
    ext y
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨_, h1, h2⟩
    · rintro ⟨z, hz, rfl⟩
      refine ⟨?_, ?_⟩
      · rw [hGinv z hz]; exact hz
      · rw [hGinv z hz]
  have h1 : W (h, f) = pullAdd N.middle.inside (φ h) (fun z => -(chi k) * a (h, z)) f :=
    hWspec h ((hdiff.mono hVU).congr hφB) hinj hmaps hbc hGinv hDval f
  have h2 : pullAdd N.middle.inside (φ h) (fun z => -(chi k) * a (h, z)) f
      = pullAdd N.middle.inside (localCoord B.embed) (fun z => -(chi k) * B.arg z) f :=
    N8_2Arc.pullAdd_congr (f := φ h) (f' := localCoord B.embed)
      (c := fun z => -(chi k) * a (h, z)) (c' := fun z => -(chi k) * B.arg z) hφB
      (fun z hz => congrArg (fun t => -(chi k) * t) (haB z hz)) f
  exact h1.trans h2

/-- The path until the inner edge image, pulled back, is a measurable function of the
parameter and the path. -/
theorem exists_curveRead {N : Nest} (hN : N.valid) {Ω : Type} [MeasurableSpace Ω]
    (φ : Ω → ℂ → ℂ) (hφ : Measurable fun p : Ω × ℂ => φ p.1 p.2) :
    ∃ R : Ω × Curve → Curve, Measurable R ∧
      ∀ (h : Ω) (B : Launch), B.valid N →
        (∀ w ∈ points N.outer.inside, localCoord B.embed w = φ h w) →
        ∀ c : Curve, c.start = pt 0 → c.trace ⊆ closure half → R (h, c) = B.segment N c := by
  letI : MetricSpace Sph := CurveBorel.sphMetric
  haveI : SecondCountableTopology Sph := CurveBorel.sph_secondCountable
  haveI : BorelSpace Sph := PathMeasurable.sph_borel
  have hpt : Continuous (pt : ℂ → Sph) := OnePoint.continuous_coe
  obtain ⟨hclos, hKc, h0U⟩ := cap_compact hN.2.2.1
  obtain ⟨E, hE, hEspec⟩ := exists_embedRead (points N.outer.inside) φ hφ
  obtain ⟨I, hI, hIspec⟩ := exists_invRead hKc ⟨_, h0U⟩ E hE
  set T : Set ℂ := pt ⁻¹' N.inner.edge.trace with hTdef
  have hedge : N.inner.edge.trace ⊆ pt '' closure (points N.outer.inside) := by
    rw [← hclos]
    intro y hy
    have h1 : y ∈ frontier (onSphere N.inner.inside) := by
      rw [N4_1.frontier_of_valid hN.1]
      exact Or.inl hy
    have h2 := frontier_subset_closure h1
    exact closure_mono (hN.2.2.2.1.2.2.1.trans hN.2.2.2.2.2.2.1) h2
  have hTK : T ⊆ closure (points N.outer.inside) := by
    intro w hw
    obtain ⟨z, hz, hzw⟩ := hedge hw
    exact OnePoint.coe_injective hzw ▸ hz
  have hTe : pt '' T = N.inner.edge.trace := by
    refine (image_preimage_subset _ _).antisymm fun y hy => ?_
    obtain ⟨z, -, hzy⟩ := hedge hy
    exact ⟨z, show pt z ∈ N.inner.edge.trace from hzy.symm ▸ hy, hzy⟩
  have hTne : T.Nonempty := by
    have h1 : N.inner.edge.trace.Nonempty := ⟨_, mem_image_of_mem _ unitInterval.zero_mem⟩
    rw [← hTe] at h1
    exact h1.of_image
  haveI : Nonempty T := hTne.to_subtype
  set τs : ℕ → T := TopologicalSpace.denseSeq T with hτs
  set d : Ω × Curve → ℝ → ℝ := fun p t => ⨅ j, dist (p.2.run t) (E (τs j) p.1) with hddef
  have hrun : ∀ {X : Type} [MeasurableSpace X] {t : X → ℝ} {c : X → Curve}, Measurable t →
      Measurable c → Measurable fun x => (c x).run (t x) := fun ht hc =>
    N27_4.measurable_curve_run_uncurry.comp (ht.prodMk hc)
  have hdm : ∀ t : ℝ, Measurable fun p => d p t := fun t =>
    Measurable.iInf fun j => (hrun measurable_const measurable_snd).dist
      ((hE _).comp measurable_fst)
  set τ : Ω × Curve → ℝ := fun p => ⨅ r : ℚ,
    if 0 ≤ r ∧ r ≤ 1 ∧ (⨅ q : ℚ, d p (max 0 (min (q : ℝ) (r : ℝ)))) ≤ 0
      then (r : ℝ) else 1 with hτdef
  have hτm : Measurable τ := by
    refine Measurable.iInf fun r => ?_
    refine Measurable.ite ?_ measurable_const measurable_const
    have h1 : MeasurableSet
        {p : Ω × Curve | (⨅ q : ℚ, d p (max 0 (min (q : ℝ) (r : ℝ)))) ≤ 0} :=
      measurableSet_le (Measurable.iInf fun q => hdm _) measurable_const
    exact (MeasurableSet.const _).inter ((MeasurableSet.const _).inter h1)
  set S : Ω × Curve → Curve := fun p =>
    N27_4.decodeCurve (fun n => pt (I (p.1, p.2.run (τ p * (N27_4.decodeTime n : ℝ))))) with hSdef
  have hSm : Measurable S := by
    refine N27_4.measurable_decodeCurve.comp (measurable_pi_iff.2 fun n => ?_)
    exact hpt.measurable.comp (hI.comp (measurable_fst.prodMk
      (hrun (hτm.mul measurable_const) measurable_snd)))
  refine ⟨S, hSm, ?_⟩
  intro h B hB hchart c hc0 hchalf
  have hBU : ∀ w ∈ points N.outer.inside, B.embed (pt w) = pt (φ h w) := fun w hw => by
    rw [(N4_1.embed_pt hB hw).1, hchart w hw]
  have hBc : ContinuousOn B.embed (pt '' closure (points N.outer.inside)) := hclos ▸ hB.2.2.1
  have hBi : InjOn B.embed (pt '' closure (points N.outer.inside)) := hclos ▸ hB.2.2.2.1
  have hEB := hEspec h B.embed hBc hBU
  have hIB := hIspec h B.embed hBc hBi hEB
  set A : Set Sph := B.embed '' N.inner.edge.trace with hAdef
  have hAT : A = (fun w => B.embed (pt w)) '' T := by
    rw [hAdef, ← hTe, image_image]
  have hAc : IsClosed A := N4_1.isClosed_E hN hB
  have hAne : A.Nonempty := by
    rw [hAT]; exact hTne.image _
  have hd : ∀ t, d (h, c) t = infDist (c.run t) A := by
    intro t
    set g : ℕ → Sph := fun j => B.embed (pt (τs j)) with hg
    have h1 : d (h, c) t = infDist (c.run t) (range g) := by
      rw [infDist_eq_iInf]
      have h2 : d (h, c) t = ⨅ j, dist (c.run t) (g j) :=
        iInf_congr fun j => by
          show dist (c.run t) (E (τs j) h) = dist (c.run t) (g j)
          rw [hEB _ (hTK (τs j).2)]
      rw [h2]
      exact (rangeFactorization_surjective.iInf_comp
        fun y : range g => dist (c.run t) (y : Sph))
    have hsub : range g ⊆ A := by
      rintro _ ⟨j, rfl⟩
      rw [hAT]
      exact ⟨_, (τs j).2, rfl⟩
    have hsup : A ⊆ closure (range g) := by
      rw [hAT]
      have hfc : Continuous fun w : T => B.embed (pt w) := by
        refine continuousOn_univ.1 (hBc.comp (hpt.comp continuous_subtype_val).continuousOn ?_)
        exact fun w _ => mem_image_of_mem _ (hTK w.2)
      rintro _ ⟨w, hw, rfl⟩
      have h2 := (TopologicalSpace.denseRange_denseSeq T).closure_range
      have h3 : (⟨w, hw⟩ : T) ∈ closure (range τs) := by rw [hτs, h2]; trivial
      exact map_mem_closure (f := fun w : T => B.embed (pt w)) hfc h3 (t := range g)
        (by rintro _ ⟨j, rfl⟩; exact ⟨j, rfl⟩)
    rw [h1]
    refine le_antisymm ?_ (infDist_le_infDist_of_subset hsub (range_nonempty _))
    rw [← infDist_closure (s := range g)]
    exact infDist_le_infDist_of_subset hsup hAne
  have hτ : τ (h, c) = c.firstTime A :=
    firstTime_eq_iInf c (N17_2Window.continuous_run c) hAc hAne (d (h, c)) hd
  have hτ0 : 0 ≤ τ (h, c) ∧ τ (h, c) ≤ 1 := by
    rw [hτ]; exact N15_3G1Cut.firstTime_mem c A
  set γ : ℝ → Sph := fun s => c.run (τ (h, c) * s) with hγ
  have hγc : Continuous γ :=
    (N17_2Window.continuous_run c).comp (continuous_const.mul continuous_id)
  have hγI : ∀ s ∈ unitInterval, γ s ∈ B.embed '' (pt '' closure (points N.outer.inside)) := by
    intro s hs
    have h1 : γ s ∈ (c.through A).trace := by
      rw [N15_3Acc.trace_through_eq]
      refine ⟨_, ⟨mul_nonneg hτ0.1 hs.1, ?_⟩, rfl⟩
      rw [← hτ]
      exact mul_le_of_le_one_right hτ0.1 hs.2
    have h2 := N4_1.segment_trace_subset (N := N) hN hB hc0 hchalf h1
    rw [← hclos]
    exact image_mono (closure_mono (hN.2.2.2.1.2.2.1.trans hN.2.2.2.2.2.2.1)) h2
  set g : Sph → Sph := InverseOn B.embed (closure (onSphere N.outer.inside)) with hg
  have hgval : ∀ w ∈ closure (points N.outer.inside), g (B.embed (pt w)) = pt w := by
    intro w hw
    have hw' : pt w ∈ closure (onSphere N.outer.inside) := hclos ▸ mem_image_of_mem _ hw
    have hex : ∃ x, x ∈ closure (onSphere N.outer.inside) ∧ B.embed x = B.embed (pt w) :=
      ⟨_, hw', rfl⟩
    have h1 := Classical.epsilon_spec hex
    exact hB.2.2.2.1 h1.1 hw' h1.2
  have hK' : IsCompact (B.embed '' (pt '' closure (points N.outer.inside))) :=
    (hKc.image hpt).image_of_continuousOn hBc
  have hgc : ContinuousOn g (B.embed '' (pt '' closure (points N.outer.inside))) := by
    refine continuousOn_iff_isClosed.2 fun Z hZ =>
      ⟨B.embed '' (pt '' closure (points N.outer.inside) ∩ Z),
        (((hKc.image hpt).inter_right hZ).image_of_continuousOn
          (hBc.mono inter_subset_left)).isClosed, ?_⟩
    ext y
    constructor
    · rintro ⟨hy, ⟨_, ⟨w, hw, rfl⟩, rfl⟩⟩
      rw [mem_preimage, hgval w hw] at hy
      exact ⟨⟨_, ⟨mem_image_of_mem _ hw, hy⟩, rfl⟩, mem_image_of_mem _ (mem_image_of_mem _ hw)⟩
    · rintro ⟨⟨_, ⟨⟨w, hw, rfl⟩, hZw⟩, rfl⟩, hy⟩
      exact ⟨by rw [mem_preimage, hgval w hw]; exact hZw, hy⟩
  have hgγ : ContinuousOn (g ∘ γ) unitInterval := hgc.comp hγc.continuousOn hγI
  have h1 : c.through A = Curve.ofFun γ := by
    show c.part 0 (c.firstTime A) = Curve.ofFun γ
    unfold Curve.part
    rw [hγ]
    simp only [sub_zero, zero_add, ← hτ]
  have h2 : B.segment N c = Curve.ofFun (g ∘ γ) := by
    show (c.through A).map g = _
    rw [h1]
    exact N27_5.map_ofFun_on hγc.continuousOn hK' hgc hγI
  rw [h2, N1_2.ofFun_eq_ofRaw (q := ⟨fun t => (g ∘ γ) t,
    hgγ.comp_continuous continuous_subtype_val Subtype.prop⟩) (fun _ => rfl),
    ← N27_4.decodeCurve_eq]
  show N27_4.decodeCurve _ = N27_4.decodeCurve _
  congr 1
  funext n
  obtain ⟨_, ⟨w, hw, rfl⟩, hy⟩ := hγI _ (N27_4.decodeTime n).2
  show pt (I (h, γ (N27_4.decodeTime n))) = g (γ (N27_4.decodeTime n))
  rw [← hy, hIB w hw, hgval w hw]

end LaunchRead

open LaunchRead in
theorem launch_read_measurable {k : ℝ} {N M : Nest} (hN : N.valid) (hM : M.valid)
    {Ω : Type} [MeasurableSpace Ω] (φ : Ω → ℂ → ℂ)
    (hφ : Measurable fun p : Ω × ℂ => φ p.1 p.2) :
    ∃ R : Ω × (Curve × Fld M.middle.inside) → Fld N.middle.inside × Curve, Measurable R ∧
      ∀ (h : Ω) (B : Launch), B.valid N → baseLaunch.matchesOn N k B →
        (∀ w ∈ points N.outer.inside, localCoord B.embed w = φ h w) →
        MapsTo (localCoord B.embed) (closure (points N.outer.inside))
          (closure (points M.inner.inside)) →
        ∀ (c : Curve) (f : Fld M.middle.inside), c.start = pt 0 → c.trace ⊆ closure half →
          (c.trace ∩ B.embed '' N.inner.edge.trace).Nonempty →
          R (h, (c, f))
            = (coordField N.middle.inside (localCoord B.embed) B.arg (chi k) f,
                B.segment N c) := by
  obtain ⟨W, hW, hWspec⟩ := exists_fieldRead (k := k) hN hM φ hφ
  obtain ⟨S, hS, hSspec⟩ := exists_curveRead hN φ hφ
  refine ⟨fun q => (W (q.1, q.2.2), S (q.1, q.2.1)),
    (hW.comp (measurable_fst.prodMk (measurable_snd.comp measurable_snd))).prodMk
      (hS.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))), ?_⟩
  intro h B hB hmatch hchart hmap c f hc0 hchalf _
  exact Prod.ext (hWspec h B hB hmatch hchart hmap f) (hSspec h B hB hchart c hc0 hchalf)

end IGBlueprint.Lib.N27_3
