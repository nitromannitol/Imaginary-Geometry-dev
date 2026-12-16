import IGBlueprint.Fields
import IGBlueprint.Laws

/-!
# Node 76.1: deterministic parts of the local quantum measures

* `Vague` is a copy of the body of `vagueLocal` (S76Quantum), so that this file does not import the
  frozen file.
* `vague_unique`: a local vague limit is unique. So the chosen limits `areaLimit` and
  `lengthLimit` are the limits whenever a limit exists.
* `vague_weight`: a continuous multiplier passes to the limit (IG.tex 32735-32737, "any continuous
  addition `v` multiplies the limiting measure by `e^{av}`").
-/

noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped ENNReal NNReal Classical

namespace IGBlueprint.Lib.N76_1

/-- A copy of the body of `vagueLocal`. -/
def Vague {X : Type} [TopologicalSpace X] [MeasurableSpace X]
    (U : Set X) (m : ℝ → Measure X) (μ : Measure X) : Prop :=
  μ Uᶜ = 0 ∧ (∀ B ⊆ U, IsCompact B → μ B < ⊤) ∧
    ∀ f : X → ℝ, Continuous f → HasCompactSupport f → tsupport f ⊆ U →
      Tendsto (fun ε => ∫ x, f x ∂m ε) (𝓝[>] (0 : ℝ)) (𝓝 (∫ x, f x ∂μ))

/-- A copy of the body of `diffuseSupport`. -/
def Diffuse {X : Type} [TopologicalSpace X] [MeasurableSpace X] (U : Set X) (m : Measure X) :
    Prop :=
  (∀ x, m {x} = 0) ∧ ∀ B ⊆ U, IsOpen B → B.Nonempty → 0 < m B

variable {X : Type} [MetricSpace X] [ProperSpace X] [MeasurableSpace X] [BorelSpace X]

/-! ### Tents -/

/-- The tent of a set: `1` on it, `0` at distance `δ`. -/
def tent (K : Set X) (δ : ℝ) (x : X) : ℝ := max 0 (1 - infDist x K / δ)

theorem continuous_tent (K : Set X) (δ : ℝ) : Continuous (tent K δ) :=
  continuous_const.max (continuous_const.sub ((continuous_infDist_pt K).div_const δ))

theorem tent_nonneg (K : Set X) (δ : ℝ) (x : X) : 0 ≤ tent K δ x := le_max_left _ _

theorem tent_le_one (K : Set X) {δ : ℝ} (hδ : 0 < δ) (x : X) : tent K δ x ≤ 1 :=
  max_le zero_le_one (by
    have : 0 ≤ infDist x K / δ := div_nonneg infDist_nonneg hδ.le
    linarith)

theorem tent_of_mem {K : Set X} {δ : ℝ} {x : X} (hx : x ∈ K) : tent K δ x = 1 := by
  simp [tent, infDist_zero_of_mem hx]

theorem tent_eq_zero {K : Set X} {δ : ℝ} (hδ : 0 < δ) {x : X} (hx : δ ≤ infDist x K) :
    tent K δ x = 0 := by
  unfold tent
  rw [max_eq_left]
  have : 1 ≤ infDist x K / δ := (one_le_div hδ).2 hx
  linarith

theorem tsupport_tent {K : Set X} (hK : IsCompact K) (hne : K.Nonempty) {δ : ℝ} (hδ : 0 < δ) :
    tsupport (tent K δ) ⊆ cthickening δ K := by
  have hcl : IsClosed {x : X | infDist x K ≤ δ} :=
    isClosed_le (continuous_infDist_pt K) continuous_const
  refine (closure_minimal (fun x hx => ?_) hcl).trans fun x (hx : infDist x K ≤ δ) => ?_
  · by_contra h
    exact hx (tent_eq_zero hδ (le_of_not_ge h))
  · obtain ⟨y, hy, hxy⟩ := hK.exists_infDist_eq_dist hne x
    exact mem_cthickening_of_dist_le x y δ K hy (hxy ▸ hx)

theorem isCompact_cthickening {K : Set X} (hK : IsCompact K) (δ : ℝ) :
    IsCompact (cthickening δ K) :=
  (hK.isBounded.cthickening).isCompact_closure.of_isClosed_subset isClosed_cthickening
    subset_closure

/-! ### Uniqueness of local vague limits -/

/-- Two measures vanishing off an open `U`, finite on its compacts, with the same integrals of
continuous functions compactly supported in `U`, agree on the compacts of `U`. -/
theorem eq_on_compact {U : Set X} (hU : IsOpen U) {μ ν : Measure X}
    (hμ : ∀ B ⊆ U, IsCompact B → μ B < ⊤) (hν : ∀ B ⊆ U, IsCompact B → ν B < ⊤)
    (hint : ∀ f : X → ℝ, Continuous f → HasCompactSupport f → tsupport f ⊆ U →
      ∫ x, f x ∂μ = ∫ x, f x ∂ν) {K : Set X} (hK : IsCompact K) (hKU : K ⊆ U) :
    μ K = ν K := by
  rcases K.eq_empty_or_nonempty with rfl | hne
  · simp
  obtain ⟨δ, hδ, hδU⟩ := hK.exists_cthickening_subset_open hU hKU
  set L := cthickening δ K with hLdef
  have hL : IsCompact L := isCompact_cthickening hK δ
  set d : ℕ → ℝ := fun n => δ / (n + 1) with hddef
  have hd : ∀ n, 0 < d n := fun n => div_pos hδ (by positivity)
  have hdle : ∀ n, d n ≤ δ := fun n => div_le_self hδ.le (by
    have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    linarith)
  have hsupp : ∀ n, tsupport (tent K (d n)) ⊆ L := fun n =>
    (tsupport_tent hK hne (hd n)).trans (cthickening_mono (hdle n) K)
  have hcs : ∀ n, HasCompactSupport (tent K (d n)) := fun n =>
    hL.of_isClosed_subset (isClosed_tsupport _) (hsupp n)
  have hzero : ∀ n x, x ∉ L → tent K (d n) x = 0 := fun n x hx =>
    image_eq_zero_of_notMem_tsupport (fun h => hx (hsupp n h))
  have hlim : ∀ x, Tendsto (fun n => tent K (d n) x) atTop (𝓝 (K.indicator 1 x)) := by
    intro x
    by_cases hx : x ∈ K
    · simp only [tent_of_mem hx, indicator_of_mem hx, Pi.one_apply]
      exact tendsto_const_nhds
    · rw [indicator_of_notMem hx]
      have hpos : 0 < infDist x K :=
        (infDist_pos_iff_notMem_closure hne).1 (by rwa [hK.isClosed.closure_eq])
      have hdt : Tendsto d atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [(hdt.eventually (gt_mem_nhds hpos))] with n hn
      exact (tent_eq_zero (hd n) hn.le).symm
  have hdom : ∀ n x, ‖tent K (d n) x‖ ≤ L.indicator 1 x := by
    intro n x
    rw [Real.norm_of_nonneg (tent_nonneg _ _ _)]
    by_cases hx : x ∈ L
    · rw [indicator_of_mem hx, Pi.one_apply]
      exact tent_le_one K (hd n) x
    · rw [hzero n x hx, indicator_of_notMem hx]
  have key : ∀ ρ : Measure X, ρ L < ⊤ →
      Tendsto (fun n => ∫ x, tent K (d n) x ∂ρ) atTop (𝓝 (ρ.real K)) := by
    intro ρ hρ
    rw [← integral_indicator_one hK.measurableSet]
    refine tendsto_integral_of_dominated_convergence (L.indicator 1)
      (fun n => (continuous_tent K (d n)).aestronglyMeasurable) ?_
      (fun n => Eventually.of_forall (hdom n)) (Eventually.of_forall hlim)
    exact (integrable_indicator_iff hL.measurableSet).2
      (integrableOn_const (hs := hρ.ne) (C := (1 : ℝ)))
  have h1 := key μ (hμ L hδU hL)
  have h2 := key ν (hν L hδU hL)
  have he : (fun n => ∫ x, tent K (d n) x ∂μ) = fun n => ∫ x, tent K (d n) x ∂ν := by
    funext n
    exact hint _ (continuous_tent K (d n)) (hcs n) ((hsupp n).trans hδU)
  rw [he] at h1
  have hr : μ.real K = ν.real K := tendsto_nhds_unique h1 h2
  have hμK : μ K ≠ ⊤ := (hμ K hKU hK).ne
  have hνK : ν K ≠ ⊤ := (hν K hKU hK).ne
  rw [measureReal_def, measureReal_def] at hr
  exact (ENNReal.toReal_eq_toReal_iff' hμK hνK).1 hr

/-- **A local vague limit is unique.** -/
theorem vague_unique {U : Set X} (hU : IsOpen U) {m : ℝ → Measure X} {μ ν : Measure X}
    (hμ : Vague U m μ) (hν : Vague U m ν) : μ = ν := by
  obtain ⟨hμ0, hμc, hμl⟩ := hμ
  obtain ⟨hν0, hνc, hνl⟩ := hν
  have hint : ∀ f : X → ℝ, Continuous f → HasCompactSupport f → tsupport f ⊆ U →
      ∫ x, f x ∂μ = ∫ x, f x ∂ν := fun f h1 h2 h3 =>
    tendsto_nhds_unique (hμl f h1 h2 h3) (hνl f h1 h2 h3)
  rcases isEmpty_or_nonempty X with hX | hX
  · exact Measure.ext fun s _ => by simp [Set.eq_empty_of_isEmpty s]
  -- an exhaustion of `U` by compacts
  set o : X := Classical.arbitrary X
  set C : ℕ → Set X := fun n => (⋂ y ∈ Uᶜ, {x | 1 / ((n : ℝ) + 1) ≤ dist x y}) ∩
    closedBall o n with hCdef
  have hCU : ∀ n, C n ⊆ U := by
    intro n x hx
    by_contra h
    have := mem_iInter₂.1 hx.1 x h
    simp only [mem_setOf_eq, dist_self] at this
    have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    linarith
  have hCc : ∀ n, IsCompact (C n) := fun n =>
    (isCompact_closedBall _ _).of_isClosed_subset
      ((isClosed_biInter fun y _ => isClosed_le continuous_const
        (continuous_id.dist continuous_const)).inter isClosed_closedBall)
      inter_subset_right
  have hcov : ∀ x ∈ U, ∃ n, x ∈ C n := by
    intro x hx
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hU x hx
    obtain ⟨n, hn⟩ := exists_nat_gt (max (1 / r) (dist x o))
    refine ⟨n, mem_iInter₂.2 fun y hy => ?_, ?_⟩
    · show 1 / ((n : ℝ) + 1) ≤ dist x y
      have hry : r ≤ dist x y := by
        by_contra h
        push Not at h
        exact hy (hball (by rw [mem_ball, dist_comm]; exact h))
      have h1 : 1 / r < (n : ℝ) + 1 := by linarith [le_max_left (1 / r) (dist x o)]
      have h2 : 1 / ((n : ℝ) + 1) < r := by
        rw [div_lt_iff₀ (by positivity)]
        rw [div_lt_iff₀ hr] at h1
        linarith
      linarith
    · rw [mem_closedBall]
      linarith [le_max_right (1 / r) (dist x o)]
  set s : Option ℕ → Set X := fun i => i.elim Uᶜ C with hsdef
  have hs : ⋃ i, s i = univ := by
    refine eq_univ_of_forall fun x => mem_iUnion.2 ?_
    by_cases hx : x ∈ U
    · obtain ⟨n, hn⟩ := hcov x hx
      exact ⟨some n, hn⟩
    · exact ⟨none, hx⟩
  refine (Measure.ext_iff_of_iUnion_eq_univ hs).2 fun i => ?_
  cases i with
  | none =>
    show μ.restrict Uᶜ = ν.restrict Uᶜ
    rw [Measure.restrict_eq_zero.2 hμ0, Measure.restrict_eq_zero.2 hν0]
  | some n =>
    show μ.restrict (C n) = ν.restrict (C n)
    have : IsFiniteMeasure (μ.restrict (C n)) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact hμc _ (hCU n) (hCc n)⟩
    have : IsFiniteMeasure (ν.restrict (C n)) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact hνc _ (hCU n) (hCc n)⟩
    refine Measure.ext fun A hA => Measure.InnerRegularWRT.eq_of_innerRegularWRT_of_forall_eq
      Measure.InnerRegular.innerRegular Measure.InnerRegular.innerRegular (fun K hK => ?_) hA
    rw [Measure.restrict_apply hK.measurableSet, Measure.restrict_apply hK.measurableSet]
    exact eq_on_compact hU hμc hνc hint (hK.inter_right (hCc n).isClosed)
      (inter_subset_right.trans (hCU n))

/-- The chosen limit is the limit, when one exists. -/
theorem epsilon_vague {U : Set X} (hU : IsOpen U) {m : ℝ → Measure X} {μ : Measure X}
    (hμ : Vague U m μ) : Classical.epsilon (Vague U m) = μ :=
  vague_unique hU (Classical.epsilon_spec ⟨μ, hμ⟩) hμ

/-! ### A continuous multiplier passes to the limit -/

/-- A test times a function continuous on `U` is continuous, when the test is supported in `U`. -/
theorem continuous_mul_of_tsupport {U : Set X} (hU : IsOpen U) {f g : X → ℝ} (hf : Continuous f)
    (hg : ContinuousOn g U) (hs : tsupport f ⊆ U) : Continuous fun x => f x * g x := by
  refine continuous_iff_continuousAt.2 fun x => ?_
  by_cases hx : x ∈ tsupport f
  · exact hf.continuousAt.mul (hg.continuousAt (hU.mem_nhds (hs hx)))
  · have hev : (fun y => f y * g y) =ᶠ[𝓝 x] fun _ => 0 := by
      filter_upwards [(isClosed_tsupport f).isOpen_compl.mem_nhds hx] with y hy
      rw [image_eq_zero_of_notMem_tsupport hy, zero_mul]
    exact (continuousAt_congr hev).2 continuousAt_const

theorem integral_weight_exp (ρ : Measure X) (v : X → ℝ) (hv : Measurable v) (f : X → ℝ) :
    ∫ x, f x ∂(weight ρ fun x => Real.exp (v x)) = ∫ x, f x * Real.exp (v x) ∂ρ := by
  unfold weight
  rw [integral_withDensity_eq_integral_toReal_smul₀
    (hv.exp.ennreal_ofReal.aemeasurable)
    (Eventually.of_forall fun x => ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only [ENNReal.toReal_ofReal (Real.exp_pos _).le, smul_eq_mul]
  ring

/-- **A continuous multiplier passes to the local vague limit** (IG.tex 32735-32737). -/
theorem vague_weight {U : Set X} (hU : IsOpen U) {m : ℝ → Measure X} {μ : Measure X}
    (hμ : Vague U m μ) {v : X → ℝ} (hv : Measurable v) (hvc : ContinuousOn v U) :
    Vague U (fun ε => weight (m ε) fun x => Real.exp (v x)) (weight μ fun x => Real.exp (v x)) := by
  obtain ⟨hμ0, hμc, hμl⟩ := hμ
  refine ⟨?_, fun B hB hBc => ?_, fun f hf hcs hs => ?_⟩
  · unfold weight
    exact withDensity_absolutelyContinuous _ _ hμ0
  · unfold weight
    rw [withDensity_apply _ hBc.measurableSet]
    -- `exp v` is bounded on the compact `B`
    obtain ⟨C, hC⟩ := (hBc.exists_bound_of_continuousOn (hvc.mono hB).rexp)
    calc ∫⁻ x in B, ENNReal.ofReal (Real.exp (v x)) ∂μ ≤ ∫⁻ _ in B, ENNReal.ofReal C ∂μ := by
          refine setLIntegral_mono measurable_const fun x hx => ENNReal.ofReal_le_ofReal ?_
          have := hC x hx
          rw [Real.norm_of_nonneg (Real.exp_pos _).le] at this
          exact this
      _ = ENNReal.ofReal C * μ B := setLIntegral_const _ _
      _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top (hμc B hB hBc)
  · have hfc : Continuous fun x => f x * Real.exp (v x) :=
      continuous_mul_of_tsupport hU hf hvc.rexp hs
    have hfs : HasCompactSupport fun x => f x * Real.exp (v x) := hcs.mul_right
    have hft : tsupport (fun x => f x * Real.exp (v x)) ⊆ U :=
      (tsupport_mul_subset_left).trans hs
    simp_rw [integral_weight_exp _ v hv f]
    exact hμl _ hfc hfs hft

/-! ### The chosen limit carries every property of a limit -/

/-- **Picking the limit.** If some local vague limit has a property, the chosen one has it. -/
theorem pick {U : Set X} (hU : IsOpen U) {m : ℝ → Measure X} (P : Measure X → Prop)
    (h : ∃ μ, Vague U m μ ∧ P μ) :
    Vague U m (Classical.epsilon (Vague U m)) ∧ P (Classical.epsilon (Vague U m)) := by
  obtain ⟨μ, hμ, hP⟩ := h
  rw [epsilon_vague hU hμ]
  exact ⟨hμ, hP⟩

/-- A continuous positive multiplier keeps a diffuse measure with full support diffuse with full
support. -/
theorem diffuse_weight {U : Set X} {μ : Measure X} (hμ : Diffuse U μ) {v : X → ℝ}
    (hv : Measurable v) : Diffuse U (weight μ fun x => Real.exp (v x)) := by
  obtain ⟨h0, hpos⟩ := hμ
  refine ⟨fun x => ?_, fun B hB hBo hBn => ?_⟩
  · unfold weight
    exact withDensity_absolutelyContinuous _ _ (h0 x)
  · unfold weight
    rw [withDensity_apply _ hBo.measurableSet]
    have hne : μ.restrict B ≠ 0 := by
      rw [Ne, Measure.restrict_eq_zero]
      exact (hpos B hB hBo hBn).ne'
    rw [pos_iff_ne_zero, Ne, lintegral_eq_zero_iff hv.exp.ennreal_ofReal]
    intro h
    have h1 := ae_iff.1 (show ∀ᵐ x ∂(μ.restrict B),
      ENNReal.ofReal (Real.exp (v x)) = (0 : X → ℝ≥0∞) x from h)
    have h2 : {x | ¬ ENNReal.ofReal (Real.exp (v x)) = (0 : X → ℝ≥0∞) x} = univ :=
      eq_univ_of_forall fun x => by
        simp only [mem_setOf_eq, Pi.zero_apply, ENNReal.ofReal_eq_zero, not_le]
        exact Real.exp_pos _
    rw [h2, Measure.measure_univ_eq_zero] at h1
    exact hne h1

/-! ### Transport of a local vague limit by a chart -/

/-- A test supported in the image of a chart, read through the chart and cut off outside the
domain, is a test supported in the domain. -/
theorem pull_test {V W : Set X} (hV : IsOpen V) {F G : X → X} (hFc : ContinuousOn F V)
    (hGc : ContinuousOn G W) (hFW : MapsTo F V W) (hGV : MapsTo G W V)
    (hGF : ∀ x ∈ V, G (F x) = x) (hFG : ∀ y ∈ W, F (G y) = y)
    {f : X → ℝ} (hf : Continuous f) (hcs : HasCompactSupport f) (hs : tsupport f ⊆ W) :
    let g : X → ℝ := fun x => if x ∈ V then f (F x) else 0
    Continuous g ∧ HasCompactSupport g ∧ tsupport g ⊆ V := by
  intro g
  set T := G '' tsupport f with hTdef
  have hT : IsCompact T := hcs.image_of_continuousOn (hGc.mono hs)
  have hTV : T ⊆ V := by
    rintro _ ⟨y, hy, rfl⟩
    exact hGV (hs hy)
  have hsupp : Function.support g ⊆ T := by
    intro x hx
    rw [Function.mem_support] at hx
    by_cases hxV : x ∈ V
    · simp only [g, if_pos hxV] at hx
      have hFx : F x ∈ tsupport f := subset_tsupport _ hx
      exact ⟨F x, hFx, hGF x hxV⟩
    · simp only [g, if_neg hxV] at hx
      exact absurd rfl hx
  have htsupp : tsupport g ⊆ T := closure_minimal hsupp hT.isClosed
  refine ⟨continuous_iff_continuousAt.2 fun x => ?_, hT.of_isClosed_subset (isClosed_tsupport _)
    htsupp, htsupp.trans hTV⟩
  by_cases hxV : x ∈ V
  · have hev : g =ᶠ[𝓝 x] fun x => f (F x) := by
      filter_upwards [hV.mem_nhds hxV] with y hy
      simp only [g, if_pos hy]
    exact (continuousAt_congr hev).2 (hf.continuousAt.comp (hFc.continuousAt (hV.mem_nhds hxV)))
  · have hxT : x ∉ T := fun h => hxV (hTV h)
    have hev : g =ᶠ[𝓝 x] fun _ => 0 := by
      filter_upwards [hT.isClosed.isOpen_compl.mem_nhds hxT] with y hy
      by_contra h
      exact hy (hsupp h)
    exact (continuousAt_congr hev).2 continuousAt_const

/-- **Transport of a local vague limit by a chart.** -/
theorem vague_map {V W : Set X} (hV : IsOpen V) (hW : IsOpen W) {F G : X → X}
    (hF : Measurable F) (hFc : ContinuousOn F V) (hGc : ContinuousOn G W) (hFW : MapsTo F V W)
    (hGV : MapsTo G W V) (hGF : ∀ x ∈ V, G (F x) = x) (hFG : ∀ y ∈ W, F (G y) = y)
    {m : ℝ → Measure X} (hm : ∀ᶠ ε in 𝓝[>] (0 : ℝ), m ε Vᶜ = 0) {ν : Measure X}
    (hν : Vague V m ν) : Vague W (fun ε => (m ε).map F) (ν.map F) := by
  obtain ⟨hν0, hνc, hνl⟩ := hν
  refine ⟨?_, fun B hB hBc => ?_, fun f hf hcs hs => ?_⟩
  · rw [Measure.map_apply hF hW.measurableSet.compl]
    exact measure_mono_null (fun x hx hxV => hx (hFW hxV)) hν0
  · rw [Measure.map_apply hF hBc.measurableSet]
    have hGB : IsCompact (G '' B) := hBc.image_of_continuousOn (hGc.mono hB)
    have hGBV : G '' B ⊆ V := by
      rintro _ ⟨y, hy, rfl⟩
      exact hGV (hB hy)
    calc ν (F ⁻¹' B) ≤ ν (G '' B ∪ Vᶜ) := measure_mono fun x hx => by
          by_cases hxV : x ∈ V
          · exact Or.inl ⟨F x, hx, hGF x hxV⟩
          · exact Or.inr hxV
      _ ≤ ν (G '' B) + ν Vᶜ := measure_union_le _ _
      _ < ⊤ := by
          rw [hν0, add_zero]
          exact hνc _ hGBV hGB
  · obtain ⟨hgc, hgs, hgt⟩ := pull_test hV hFc hGc hFW hGV hGF hFG hf hcs hs
    set g : X → ℝ := fun x => if x ∈ V then f (F x) else 0 with hgdef
    have hcut : ∀ ρ : Measure X, ρ Vᶜ = 0 → ∫ y, f y ∂(ρ.map F) = ∫ x, g x ∂ρ := by
      intro ρ hρ
      rw [integral_map hF.aemeasurable hf.aestronglyMeasurable]
      refine integral_congr_ae ?_
      filter_upwards [measure_eq_zero_iff_ae_notMem.1 hρ] with x hx
      have hxV : x ∈ V := not_not.1 hx
      simp only [hgdef, if_pos hxV]
    rw [hcut ν hν0]
    refine (hνl g hgc hgs hgt).congr' ?_
    filter_upwards [hm] with ε hε
    exact (hcut _ hε).symm

theorem map_map_id {V : Set X} {F G : X → X} (hF : Measurable F) (hG : Measurable G)
    (hGF : ∀ x ∈ V, G (F x) = x) {ρ : Measure X} (hρ : ρ Vᶜ = 0) : (ρ.map F).map G = ρ := by
  rw [Measure.map_map hG hF]
  have : (G ∘ F) =ᵐ[ρ] id := by
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 hρ] with x hx
    exact hGF x (not_not.1 hx)
  rw [Measure.map_congr this, Measure.map_id]

/-- **The coordinate rule from a comparison of the regularized measures.** Let `m` converge
locally vaguely to `μ` on `U`, and let the regularized measures `m'` of the pulled-back field,
transported by the chart `F : V → W ⊆ U`, differ from `m` weighted by `e^v` by `o(1)` against
every test in `W`. Then `m'` has a local vague limit on `V`, whose transport is `e^v μ` on `W`. -/
theorem coord_rule {U V W : Set X} (hU : IsOpen U) (hV : IsOpen V) (hW : IsOpen W) (hWU : W ⊆ U)
    {F G : X → X} (hF : Measurable F) (hG : Measurable G)
    (hFc : ContinuousOn F V) (hGc : ContinuousOn G W) (hFW : MapsTo F V W)
    (hGV : MapsTo G W V) (hGF : ∀ x ∈ V, G (F x) = x) (hFG : ∀ y ∈ W, F (G y) = y)
    {m m' : ℝ → Measure X} {μ : Measure X} (hμ : Vague U m μ) {v : X → ℝ} (hv : Measurable v)
    (hvc : ContinuousOn v U) (hm' : ∀ᶠ ε in 𝓝[>] (0 : ℝ), m' ε Vᶜ = 0)
    (hcomp : ∀ f : X → ℝ, Continuous f → HasCompactSupport f → tsupport f ⊆ W →
      Tendsto (fun ε => ∫ y, f y ∂((m' ε).map F) - ∫ x, f x * Real.exp (v x) ∂(m ε))
        (𝓝[>] (0 : ℝ)) (𝓝 0)) :
    ∃ ν, Vague V m' ν ∧ ν.map F = (weight μ fun x => Real.exp (v x)).restrict W := by
  set lam := (weight μ fun x => Real.exp (v x)).restrict W with hlam
  obtain ⟨-, hwc, hwl⟩ := vague_weight hU hμ hv hvc
  obtain ⟨-, -, hμl⟩ := hμ
  -- the transported measures converge to `lam` on `W`
  have hW' : Vague W (fun ε => (m' ε).map F) lam := by
    refine ⟨?_, fun B hB hBc => ?_, fun f hf hcs hs => ?_⟩
    · rw [hlam, Measure.restrict_apply hW.measurableSet.compl, compl_inter_self, measure_empty]
    · rw [hlam, Measure.restrict_apply hBc.measurableSet]
      exact (measure_mono inter_subset_left).trans_lt (hwc B (hB.trans hWU) hBc)
    · have hfe : ∫ x, f x ∂lam = ∫ x, f x * Real.exp (v x) ∂μ := by
        rw [hlam, setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx =>
          image_eq_zero_of_notMem_tsupport fun h => hx (hs h), integral_weight_exp _ v hv f]
      rw [hfe]
      have h1 := hμl _ (continuous_mul_of_tsupport hU hf hvc.rexp (hs.trans hWU))
        hcs.mul_right ((tsupport_mul_subset_left).trans (hs.trans hWU))
      have h2 := (hcomp f hf hcs hs).add h1
      simp only [sub_add_cancel, zero_add] at h2
      exact h2
  -- pull back by `G`
  have hmW : ∀ᶠ ε in 𝓝[>] (0 : ℝ), (m' ε).map F Wᶜ = 0 := by
    filter_upwards [hm'] with ε hε
    rw [Measure.map_apply hF hW.measurableSet.compl]
    exact measure_mono_null (fun x hx hxV => hx (hFW hxV)) hε
  have hback := vague_map hW hV hG hGc hFc hGV hFW hFG hGF hmW hW'
  have hlamW : lam Wᶜ = 0 := hW'.1
  refine ⟨lam.map G, ⟨hback.1, hback.2.1, fun f hf hcs hs => ?_⟩, map_map_id hG hF hFG hlamW⟩
  refine (hback.2.2 f hf hcs hs).congr' ?_
  filter_upwards [hm'] with ε hε
  rw [map_map_id hF hG hGF hε]

/-! ### Charts: injective holomorphic maps -/

theorem nhds_le_map {V : Set ℂ} (hV : IsOpen V) {F : ℂ → ℂ} (hd : DifferentiableOn ℂ F V)
    (hi : InjOn F V) {z : ℂ} (hz : z ∈ V) : 𝓝 (F z) ≤ map F (𝓝 z) := by
  rcases (hd.analyticAt (hV.mem_nhds hz)).eventually_constant_or_nhds_le_map_nhds with h | h
  · exfalso
    have h2 : ∀ᶠ w in 𝓝[≠] z, F w = F z ∧ w ∈ V :=
      nhdsWithin_le_nhds (h.and (hV.mem_nhds hz))
    obtain ⟨w, ⟨hw1, hw2⟩, hw3⟩ := (h2.and self_mem_nhdsWithin).exists
    exact hw3 (hi hw2 hz hw1)
  · exact h

/-- **Charts.** An injective holomorphic map on an open set has an open image and a continuous
inverse; both can be taken measurable on all of `ℂ`. -/
theorem chart {V : Set ℂ} (hV : IsOpen V) {F : ℂ → ℂ} (hd : DifferentiableOn ℂ F V)
    (hi : InjOn F V) :
    IsOpen (F '' V) ∧ ∃ F' G : ℂ → ℂ, Measurable F' ∧ Measurable G ∧ EqOn F' F V ∧
      ContinuousOn F' V ∧ ContinuousOn G (F '' V) ∧ MapsTo F' V (F '' V) ∧
      MapsTo G (F '' V) V ∧ (∀ x ∈ V, G (F' x) = x) ∧ (∀ y ∈ F '' V, F' (G y) = y) := by
  have himg : ∀ {N : Set ℂ} {z : ℂ}, z ∈ V → N ∈ 𝓝 z → F '' N ∈ 𝓝 (F z) := fun hz hN =>
    nhds_le_map hV hd hi hz (Filter.mem_map.2 (mem_of_superset hN fun w hw => ⟨w, hw, rfl⟩))
  have hW : IsOpen (F '' V) := isOpen_iff_mem_nhds.2 fun _ ⟨z, hz, e⟩ => e ▸ himg hz (hV.mem_nhds hz)
  set g := Function.invFunOn F V with hgdef
  have hgF : ∀ x ∈ V, g (F x) = x := fun x hx => hi.leftInvOn_invFunOn hx
  have hgc : ContinuousOn g (F '' V) := by
    rintro _ ⟨z, hz, rfl⟩
    rw [ContinuousWithinAt, hgF z hz]
    intro N hN
    have h1 : F '' (N ∩ V) ∈ 𝓝 (F z) := himg hz (inter_mem hN (hV.mem_nhds hz))
    refine Filter.mem_map.2 (mem_nhdsWithin_of_mem_nhds (mem_of_superset h1 ?_))
    rintro _ ⟨w, hw, rfl⟩
    show g (F w) ∈ N
    rw [hgF w hw.2]
    exact hw.1
  set F' := V.piecewise F (fun _ => 0) with hF'def
  set G := (F '' V).piecewise g (fun _ => 0) with hGdef
  have hFe : EqOn F' F V := fun x hx => piecewise_eq_of_mem _ _ _ hx
  have hGe : EqOn G g (F '' V) := fun x hx => piecewise_eq_of_mem _ _ _ hx
  refine ⟨hW, F', G, hd.continuousOn.measurable_piecewise continuousOn_const hV.measurableSet,
    hgc.measurable_piecewise continuousOn_const hW.measurableSet, hFe,
    hd.continuousOn.congr hFe, hgc.congr hGe, fun x hx => ?_, fun y hy => ?_, fun x hx => ?_,
    fun y hy => ?_⟩
  · rw [hFe hx]
    exact mem_image_of_mem F hx
  · obtain ⟨z, hz, rfl⟩ := hy
    rw [hGe (mem_image_of_mem F hz), hgF z hz]
    exact hz
  · rw [hFe hx, hGe (mem_image_of_mem F hx), hgF x hx]
  · obtain ⟨z, hz, rfl⟩ := hy
    rw [hGe (mem_image_of_mem F hz), hgF z hz, hFe hz]

/-- **The coordinate rule for an injective holomorphic chart**, with the hypotheses of node 76.1
(`v` continuous on `U` only), from the comparison of the regularized measures. -/
theorem coord_holo {U V : Set ℂ} (hU : IsOpen U) (hV : IsOpen V) {F : ℂ → ℂ}
    (hd : DifferentiableOn ℂ F V) (hi : InjOn F V) (hFU : F '' V ⊆ U)
    {m m' : ℝ → Measure ℂ} {μ : Measure ℂ} (hμ : Vague U m μ) {v : ℂ → ℝ}
    (hvc : ContinuousOn v U) (hm' : ∀ᶠ ε in 𝓝[>] (0 : ℝ), m' ε Vᶜ = 0)
    (hcomp : ∀ f : ℂ → ℝ, Continuous f → HasCompactSupport f → tsupport f ⊆ F '' V →
      Tendsto (fun ε => ∫ x, f (F x) ∂(m' ε) - ∫ x, f x * Real.exp (v x) ∂(m ε))
        (𝓝[>] (0 : ℝ)) (𝓝 0)) :
    ∃ ν, Vague V m' ν ∧ ν.map F = (weight μ fun x => Real.exp (v x)).restrict (F '' V) := by
  obtain ⟨hW, F', G, hF', hG, hFe, hFc, hGc, hFW, hGV, hGF, hFG⟩ := chart hV hd hi
  set v' := U.piecewise v (fun _ => 0) with hv'def
  have hve : EqOn v' v U := fun x hx => piecewise_eq_of_mem _ _ _ hx
  have hv' : Measurable v' := hvc.measurable_piecewise continuousOn_const hU.measurableSet
  have hμU : ∀ᵐ x ∂μ, x ∈ U := by
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 hμ.1] with x hx
    exact not_not.1 hx
  have hwt : (weight μ fun x => Real.exp (v' x)) = weight μ fun x => Real.exp (v x) := by
    unfold weight
    refine withDensity_congr_ae ?_
    filter_upwards [hμU] with x hx
    rw [hve hx]
  obtain ⟨ν, hν, hνm⟩ := coord_rule hU hV hW hFU hF' hG hFc hGc hFW hGV hGF hFG hμ hv'
    (hvc.congr hve) hm' (fun f hf hcs hs => by
      refine (hcomp f hf hcs hs).congr' ?_
      filter_upwards [hm'] with ε hε
      have h1 : ∫ y, f y ∂((m' ε).map F') = ∫ x, f (F x) ∂(m' ε) := by
        rw [integral_map hF'.aemeasurable hf.aestronglyMeasurable]
        refine integral_congr_ae ?_
        filter_upwards [measure_eq_zero_iff_ae_notMem.1 hε] with x hx
        rw [hFe (not_not.1 hx)]
      have h2 : (fun x => f x * Real.exp (v' x)) = fun x => f x * Real.exp (v x) := by
        funext x
        by_cases hx : x ∈ U
        · rw [hve hx]
        · have : x ∉ tsupport f := fun h => hx (hFU (hs h))
          rw [image_eq_zero_of_notMem_tsupport this, zero_mul, zero_mul]
      rw [h1, h2])
  refine ⟨ν, hν, ?_⟩
  have hνV : F' =ᵐ[ν] F := by
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 hν.1] with x hx
    exact hFe (not_not.1 hx)
  rw [← Measure.map_congr hνV, hνm, hwt]

/-! ### Assembly of node 76.1 from the existence of the limits

Copies of the definitions of `S76Quantum` (same bodies), so that this file does not import it. -/

/-- Copy of `quantumQ`. -/
def qQ (γ : ℝ) := 2/γ+γ/2

/-- Copy of `radialMollifier`. -/
def radialMollifier (z : ℂ) :=
  if ‖z‖ < 1 then Real.exp (-(1-‖z‖^2)⁻¹) else 0

/-- Copy of `circleTest`. -/
def circleTest {U : Window} (z : ℂ) (r : ℝ) (n : ℕ) :=
  let ε : ℝ := (n+1 : ℝ)⁻¹
  let C := ∫ w : ℂ, radialMollifier w
  asTest U fun w => Real.circleAverage
    (fun v => radialMollifier ((w-v)/ε)/(C*ε^2)) z r

/-- Copy of `fieldCircle`. -/
def fieldCircle {U : Window} (h : Fld U) (z : ℂ) (r : ℝ) :=
  limUnder atTop (fun n => h (circleTest (U := U) z r n))

/-- Copy of `localArea`. -/
def localArea {U : Window} (γ : ℝ) (h : Fld U) (ε : ℝ) :=
  weight (volume.restrict {z | Metric.closedBall z ε ⊆ points U})
    (fun z => ε ^ (γ^2/2)*Real.exp (γ*fieldCircle h z ε))

/-- Copy of `localLength`. -/
def localLength (γ : ℝ) (I : Set ℝ) (g : PlaneField) (ε : ℝ) :=
  weight (volume.restrict I)
    (fun x => ε ^ (γ^2/4)*Real.exp (γ*fieldCircle g (x : ℂ) ε/2))

/-- **Node 76.1 from the existence of the limits.** The two hypotheses say only that *some*
local vague limits with the stated properties exist; the conclusion is the frozen statement for
the chosen limits. -/
theorem assemble (γ : ℝ)
    (HA : ∀ U : Window, IsOpen (points U) → Bornology.IsBounded (points U) →
      ∀ᵐ h ∂gffLaw U 0, ∃ μ, Vague (points U) (localArea γ h) μ ∧ Diffuse (points U) μ ∧
        ∀ (V : Window) (F : ℂ → ℂ) (v : ℂ → ℝ),
          DifferentiableOn ℂ F (points V) → InjOn F (points V) →
          F '' points V ⊆ points U → ContinuousOn v (points U) →
          ∃ ν, Vague (points V) (localArea γ (pullAdd V F
            (fun z => v (F z)+qQ γ*Real.log ‖deriv F z‖) h)) ν ∧
            ν.map F = (weight μ (fun z => Real.exp (γ*v z))).restrict (F '' points V))
    (HB : ∀ᵐ h ∂gffLaw dWin 0,
      let g := pullAdd (⊤ : Window) id (fun _ => 0) h
      let G := (Real.sqrt 2)⁻¹ • (g + pullAdd (⊤ : Window) star (fun _ => 0) g)
      ∃ ν, Vague (Ioo (-1 : ℝ) 1) (localLength γ (Ioo (-1 : ℝ) 1) G) ν ∧
        Diffuse (Ioo (-1 : ℝ) 1) ν ∧
        ∀ (J : Set ℝ) (f : ℝ → ℝ) (F : ℂ → ℂ) (W : Window),
          IsOpen J → (∀ t ∈ J, (t : ℂ) ∈ points W ∧ F (t : ℂ) = (f t : ℂ)) →
          DifferentiableOn ℂ F (points W) → InjOn F (points W) →
          f '' J ⊆ Ioo (-1 : ℝ) 1 →
          ∃ ν', Vague J (localLength γ J (pullAdd (⊤ : Window) F
            (fun z => qQ γ*Real.log ‖deriv F z‖) G)) ν' ∧
            ν'.map f = ν.restrict (f '' J)) :
    (∀ U : Window, IsOpen (points U) → Bornology.IsBounded (points U) →
      ∀ᵐ h ∂gffLaw U 0,
        let μ := Classical.epsilon (Vague (points U) (localArea γ h))
        Vague (points U) (localArea γ h) μ ∧ Diffuse (points U) μ ∧
        ∀ (V : Window) (F : ℂ → ℂ) (v : ℂ → ℝ),
          DifferentiableOn ℂ F (points V) → InjOn F (points V) →
          F '' points V ⊆ points U → ContinuousOn v (points U) →
          let g := pullAdd V F
            (fun z => v (F z)+qQ γ*Real.log ‖deriv F z‖) h
          let ν := Classical.epsilon (Vague (points V) (localArea γ g))
          Vague (points V) (localArea γ g) ν ∧ ν.map F = (weight μ (fun z => Real.exp (γ*v z))).restrict
            (F '' points V)) ∧
    (∀ᵐ h ∂gffLaw dWin 0,
      let g := pullAdd (⊤ : Window) id (fun _ => 0) h
      let G := (Real.sqrt 2)⁻¹ •
        (g + pullAdd (⊤ : Window) star (fun _ => 0) g)
      let I := Ioo (-1 : ℝ) 1
      let ν := Classical.epsilon (Vague I (localLength γ I G))
      Vague I (localLength γ I G) ν ∧ Diffuse I ν ∧
        ∀ (J : Set ℝ) (f : ℝ → ℝ) (F : ℂ → ℂ) (W : Window),
          IsOpen J → (∀ t ∈ J, (t : ℂ) ∈ points W ∧ F (t : ℂ) = (f t : ℂ)) →
          DifferentiableOn ℂ F (points W) → InjOn F (points W) →
          f '' J ⊆ I →
          let h' := pullAdd (⊤ : Window) F (fun z => qQ γ*Real.log ‖deriv F z‖) G
          let ν' := Classical.epsilon (Vague J (localLength γ J h'))
          Vague J (localLength γ J h') ν' ∧ ν'.map f = ν.restrict (f '' J)) := by
  refine ⟨fun U hU hb => ?_, ?_⟩
  · filter_upwards [HA U hU hb] with h hh
    obtain ⟨hμ, hD, hco⟩ := pick hU _ hh
    refine ⟨hμ, hD, fun V F v h1 h2 h3 h4 => ?_⟩
    exact pick V.isOpen _ (hco V F v h1 h2 h3 h4)
  · filter_upwards [HB] with h hh
    obtain ⟨hν, hD, hco⟩ := pick isOpen_Ioo _ hh
    refine ⟨hν, hD, fun J f F W h1 h2 h3 h4 h5 => ?_⟩
    exact pick h1 _ (hco J f F W h1 h2 h3 h4 h5)

end IGBlueprint.Lib.N76_1
