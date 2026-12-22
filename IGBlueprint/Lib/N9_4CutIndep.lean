import IGBlueprint.Lib.N9_4Defs

/-! Asymptotic independence from a trivial germ field (node 9.4, the clipped limit). -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N9_4

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}

/-- Backward convergence of conditional expectations when the intersection of the
decreasing fields is trivial. -/
theorem tendsto_condExp_trivial [IsProbabilityMeasure μ] (F : ℕ → MeasurableSpace Ω)
    (hF : ∀ m, F m ≤ mΩ) (hanti : ∀ m n, m ≤ n → F n ≤ F m)
    (htriv : ∀ A, (∀ m, MeasurableSet[F m] A) → μ A = 0 ∨ μ A = 1)
    {Y : Ω → ℝ} (hY : MemLp Y 2 μ) :
    Tendsto (fun m => ∫ x, |(μ[Y | F m]) x - ∫ y, Y y ∂μ| ∂μ) atTop (𝓝 0) := by
  set E : ℕ → Ω → ℝ := fun m => μ[Y | F m] with hE
  have hEL : ∀ m, MemLp (E m) 2 μ := fun m => hY.condExp one_le_two
  set e : ℕ → Lp ℝ 2 μ := fun m => (hEL m).toLp (E m) with he
  have hsq : ∀ f : Ω → ℝ, ∀ hf : MemLp f 2 μ, ‖hf.toLp f‖ ^ 2 = ∫ x, f x ^ 2 ∂μ := by
    intro f hf
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hf.coeFn_toLp] with x hx
    rw [hx]
    simp [pow_two]
  -- Pythagoras for the decreasing family
  have hpy : ∀ m n, m ≤ n → ‖e m - e n‖ ^ 2 = ‖e m‖ ^ 2 - ‖e n‖ ^ 2 := by
    intro m n hmn
    have hd : MemLp (E m - E n) 2 μ := (hEL m).sub (hEL n)
    have h1 : e m - e n = hd.toLp (E m - E n) := (MemLp.toLp_sub (hEL m) (hEL n)).symm
    rw [h1, hsq _ hd, he, hsq _ (hEL m), hsq _ (hEL n)]
    have hcross : ∫ x, E n x * E m x ∂μ = ∫ x, E n x ^ 2 ∂μ := by
      have htow : μ[E m | F n] =ᵐ[μ] E n := condExp_condExp_of_le (hanti m n hmn) (hF m)
      have hint : Integrable (E n * E m) μ := (hEL m).integrable_mul (hEL n) |>.congr
        (Eventually.of_forall fun x => mul_comm _ _)
      have hpull : μ[E n * E m | F n] =ᵐ[μ] E n * μ[E m | F n] :=
        condExp_mul_of_stronglyMeasurable_left stronglyMeasurable_condExp hint
          ((hEL m).integrable one_le_two)
      calc ∫ x, E n x * E m x ∂μ = ∫ x, (μ[E n * E m | F n]) x ∂μ :=
            (integral_condExp (hF n)).symm
        _ = ∫ x, E n x ^ 2 ∂μ := by
            refine integral_congr_ae ?_
            filter_upwards [hpull, htow] with x h1 h2
            rw [h1, Pi.mul_apply, h2, pow_two]
    have i1 : Integrable (fun x => E m x ^ 2) μ := (hEL m).integrable_sq
    have i2 : Integrable (fun x => E n x ^ 2) μ := (hEL n).integrable_sq
    have i3 : Integrable (fun x => E n x * E m x) μ :=
      ((hEL n).integrable_mul (hEL m)).congr (Eventually.of_forall fun x => rfl)
    have : ∫ x, (E m - E n) x ^ 2 ∂μ
        = ∫ x, E m x ^ 2 ∂μ - 2 * ∫ x, E n x * E m x ∂μ + ∫ x, E n x ^ 2 ∂μ := by
      have hpt : (fun x => (E m - E n) x ^ 2)
          = fun x => (E m x ^ 2 - 2 * (E n x * E m x)) + E n x ^ 2 := by
        funext x
        simp only [Pi.sub_apply]
        ring
      have i4 : Integrable (fun x => 2 * (E n x * E m x)) μ := i3.const_mul 2
      rw [hpt, integral_add (f := fun x => E m x ^ 2 - 2 * (E n x * E m x))
        (g := fun x => E n x ^ 2) (i1.sub i4) i2,
        integral_sub (f := fun x => E m x ^ 2) (g := fun x => 2 * (E n x * E m x)) i1 i4,
        integral_const_mul]
    rw [this, hcross]
    ring
  -- hence Cauchy
  have hanti2 : Antitone fun m => ‖e m‖ ^ 2 := by
    intro m n hmn
    have := hpy m n hmn
    nlinarith [sq_nonneg ‖e m - e n‖]
  have hbdd : BddBelow (range fun m => ‖e m‖ ^ 2) :=
    ⟨0, by rintro _ ⟨m, rfl⟩; positivity⟩
  have hlim := tendsto_atTop_ciInf hanti2 hbdd
  have hcau : CauchySeq e := by
    rw [Metric.cauchySeq_iff']
    intro ε hε
    set L := ⨅ m, ‖e m‖ ^ 2
    have : ∀ᶠ m in atTop, ‖e m‖ ^ 2 < L + ε ^ 2 :=
      hlim.eventually_lt_const (lt_add_of_pos_right _ (by positivity))
    obtain ⟨N, hN⟩ := eventually_atTop.1 this
    refine ⟨N, fun n hn => ?_⟩
    rw [dist_comm, dist_eq_norm]
    have h1 := hpy N n hn
    have h2 : L ≤ ‖e n‖ ^ 2 := ciInf_le hbdd n
    have h3 := hN N le_rfl
    exact lt_of_pow_lt_pow_left₀ 2 hε.le (by nlinarith)
  obtain ⟨G, hG⟩ := cauchySeq_tendsto_of_complete hcau
  -- the limit is measurable for every field
  have hmeas : ∀ N, AEStronglyMeasurable[F N] (G : Ω → ℝ) μ := by
    intro N
    have hcl := isClosed_aestronglyMeasurable (F := ℝ) (p := 2) (μ := μ) (hF N)
    refine hcl.mem_of_tendsto hG ?_
    filter_upwards [eventually_ge_atTop N] with m hm
    have h1 : AEStronglyMeasurable[F N] (E m) μ :=
      (stronglyMeasurable_condExp.mono (hanti N m hm)).aestronglyMeasurable
    exact h1.congr (hEL m).coeFn_toLp.symm
  choose g hgm hge using hmeas
  set h : Ω → ℝ := fun x => limsup (fun n => g n x) atTop with hh
  have hhG : h =ᵐ[μ] (G : Ω → ℝ) := by
    have : ∀ᵐ x ∂μ, ∀ n, (G : Ω → ℝ) x = g n x := ae_all_iff.2 hge
    filter_upwards [this] with x hx
    have : (fun n => g n x) = fun _ => (G : Ω → ℝ) x := funext fun n => (hx n).symm
    simp only [hh, this, limsup_const]
  have hhm : ∀ N, Measurable[F N] h := by
    intro N
    have h1 : h = fun x => limsup (fun n => g (n + N) x) atTop := by
      funext x
      exact (limsup_nat_add (fun n => g n x) N).symm
    rw [h1]
    letI := F N
    exact Measurable.limsup fun n => ((hgm (n + N)).mono (hanti N (n + N) (by omega))).measurable
  have hconst : ∃ c : ℝ, h =ᵐ[μ] fun _ => c := by
    refine exists_eventuallyEq_const_of_forall_separating MeasurableSet fun U hU => ?_
    have hA : ∀ m, MeasurableSet[F m] (h ⁻¹' U) := fun m => (hhm m) hU
    have hA0 : MeasurableSet (h ⁻¹' U) := hF 0 _ (hA 0)
    rcases htriv _ hA with h0 | h1
    · right
      exact measure_eq_zero_iff_ae_notMem.1 h0
    · left
      exact mem_ae_iff_prob_eq_one hA0 |>.2 h1
  obtain ⟨c, hc⟩ := hconst
  have hGc : (G : Ω → ℝ) =ᵐ[μ] fun _ => c := hhG.symm.trans hc
  -- L² convergence gives L¹ convergence
  have hbound : ∀ m, ∫ x, |E m x - c| ∂μ ≤ ‖e m - G‖ := by
    intro m
    have h1 : ∫ x, |E m x - c| ∂μ = ∫ x, ‖((e m - G : Lp ℝ 2 μ) : Ω → ℝ) x‖ ∂μ := by
      refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_sub (e m) G, (hEL m).coeFn_toLp, hGc] with x a b d
      rw [a, Pi.sub_apply, b, d, Real.norm_eq_abs]
    rw [h1, integral_norm_eq_lintegral_enorm (Lp.aestronglyMeasurable _),
      ← eLpNorm_one_eq_lintegral_enorm, Lp.norm_def]
    exact ENNReal.toReal_mono (Lp.eLpNorm_ne_top _)
      (eLpNorm_le_eLpNorm_of_exponent_le one_le_two (Lp.aestronglyMeasurable _))
  have h0 : Tendsto (fun m => ∫ x, |E m x - c| ∂μ) atTop (𝓝 0) := by
    refine squeeze_zero (fun m => integral_nonneg fun x => abs_nonneg _) hbound ?_
    exact tendsto_iff_norm_sub_tendsto_zero.1 hG
  have hc' : c = ∫ y, Y y ∂μ := by
    have h1 : Tendsto (fun m => ∫ x, E m x ∂μ) atTop (𝓝 c) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      refine squeeze_zero (fun m => norm_nonneg _) (fun m => ?_) h0
      have : (∫ x, E m x ∂μ) - c = ∫ x, (E m x - c) ∂μ := by
        rw [integral_sub ((hEL m).integrable one_le_two) (integrable_const c)]
        simp
      rw [this]
      exact norm_integral_le_integral_norm _
    have h2 : (fun m => ∫ x, E m x ∂μ) = fun _ => ∫ y, Y y ∂μ :=
      funext fun m => integral_condExp (hF m)
    rw [h2] at h1
    exact (tendsto_nhds_unique tendsto_const_nhds h1).symm
  rw [hc'] at h0
  exact h0

/-- Bounded variables that become local at both ends of the germ are asymptotically
uncorrelated with every bounded variable. -/
theorem cov_tendsto_zero [StandardBorelSpace Ω] [Nonempty Ω] [IsProbabilityMeasure μ]
    {E : Type*} [MeasurableSpace E] [StandardBorelSpace E] (S : ℕ → Ω → E)
    (hS : ∀ m, Measurable (S m))
    (hanti : ∀ m n, m ≤ n →
      MeasurableSpace.comap (S n) inferInstance ≤ MeasurableSpace.comap (S m) inferInstance)
    (htriv : ∀ A, (∀ m, MeasurableSet[MeasurableSpace.comap (S m) inferInstance] A) →
      μ A = 0 ∨ μ A = 1)
    (G : Set Ω) (hGm : MeasurableSet G) (hG : ∀ᵐ x ∂μ, x ∈ G)
    (U : ℕ → Ω → ℝ) (hU : ∀ n, Measurable (U n)) {K : ℝ} (hK : ∀ n x, |U n x| ≤ K)
    (hloc : ∀ m, ∀ x ∈ G, ∀ y ∈ G, S m x = S m y →
      Tendsto (fun n => U n x - U n y) atTop (𝓝 0))
    {Y : Ω → ℝ} (hY : Measurable Y) {C : ℝ} (hC : ∀ x, |Y x| ≤ C) :
    Tendsto (fun n => ∫ x, Y x * U n x ∂μ - (∫ x, Y x ∂μ) * ∫ x, U n x ∂μ)
      atTop (𝓝 0) := by
  have hK0 : 0 ≤ K := (abs_nonneg _).trans (hK 0 (Classical.arbitrary Ω))
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC (Classical.arbitrary Ω))
  set F : ℕ → MeasurableSpace Ω := fun m => MeasurableSpace.comap (S m) inferInstance with hFdef
  have hF : ∀ m, F m ≤ ‹MeasurableSpace Ω› := fun m => (hS m).comap_le
  have hUi : ∀ n, Integrable (U n) μ := fun n =>
    Integrable.of_bound (hU n).aestronglyMeasurable K (Eventually.of_forall fun x => hK n x)
  have hYi : Integrable Y μ :=
    Integrable.of_bound hY.aestronglyMeasurable C (Eventually.of_forall fun x => hC x)
  have hY2 : MemLp Y 2 μ :=
    MemLp.of_bound hY.aestronglyMeasurable C (Eventually.of_forall fun x => hC x)
  -- locality: the conditional fluctuation vanishes
  have hfl : ∀ m, Tendsto (fun n => ∫ x, |U n x - (μ[U n | F m]) x| ∂μ) atTop (𝓝 0) := by
    intro m
    set κ := condDistrib id (S m) μ with hκ
    have hpair : ∀ᵐ x ∂μ, ∀ᵐ y ∂κ (S m x), S m y = S m x ∧ y ∈ G := by
      have hdis : (μ.map (S m)) ⊗ₘ κ = μ.map (fun x => (S m x, x)) :=
        compProd_map_condDistrib (hS m).aemeasurable aemeasurable_id
      have hset : MeasurableSet {p : E × Ω | S m p.2 = p.1 ∧ p.2 ∈ G} :=
        (measurableSet_eq_fun ((hS m).comp measurable_snd) measurable_fst).inter
          (measurable_snd hGm)
      have h1 : ∀ᵐ p ∂(μ.map (S m)) ⊗ₘ κ, S m p.2 = p.1 ∧ p.2 ∈ G := by
        rw [hdis, ae_map_iff (f := fun x => (S m x, x)) ((hS m).prodMk measurable_id).aemeasurable hset]
        filter_upwards [hG] with x hx using ⟨rfl, hx⟩
      have h2 := Measure.ae_ae_of_ae_compProd h1
      exact ae_of_ae_map (hS m).aemeasurable h2
    have hce : ∀ n, μ[U n | F m] =ᵐ[μ] fun x => ∫ y, U n y ∂κ (S m x) := fun n =>
      condExp_ae_eq_integral_condDistrib_id (hS m) (hUi n)
    set D : ℕ → Ω → ℝ := fun n x => ∫ y, |U n x - U n y| ∂κ (S m x) with hD
    have hDm : ∀ n, StronglyMeasurable (D n) := by
      intro n
      have h1 : StronglyMeasurable fun p : Ω × Ω => |U n p.1 - U n p.2| :=
        (((hU n).comp measurable_fst).sub ((hU n).comp measurable_snd)).abs.stronglyMeasurable
      exact h1.integral_kernel_prod_right' (κ := κ.comap (S m) (hS m))
    have hdiff : ∀ n x y, |U n x - U n y| ≤ K + K := fun n x y =>
      (abs_sub _ _).trans (add_le_add (hK n x) (hK n y))
    have hDb : ∀ n x, ‖D n x‖ ≤ K + K := by
      intro n x
      refine (norm_integral_le_of_norm_le_const (C := K + K) ?_).trans ?_
      · exact Eventually.of_forall fun y => by
          rw [Real.norm_eq_abs, abs_abs]; exact hdiff n x y
      · simp
    have hD0 : ∀ᵐ x ∂μ, Tendsto (fun n => D n x) atTop (𝓝 0) := by
      filter_upwards [hpair, hG] with x hx hxG
      have h1 : Tendsto (fun n => ∫ y, |U n x - U n y| ∂κ (S m x)) atTop
          (𝓝 (∫ _, (0 : ℝ) ∂κ (S m x))) := by
        refine tendsto_integral_of_dominated_convergence (fun _ => K + K) (fun n => ?_)
          (integrable_const _) (fun n => ?_) ?_
        · exact (measurable_const.sub (hU n)).abs.aestronglyMeasurable
        · exact Eventually.of_forall fun y => by
            rw [Real.norm_eq_abs, abs_abs]; exact hdiff n x y
        · filter_upwards [hx] with y hy
          simpa using (hloc m x hxG y hy.2 hy.1.symm).abs
      simpa using h1
    have hDint : Tendsto (fun n => ∫ x, D n x ∂μ) atTop (𝓝 0) := by
      have := tendsto_integral_of_dominated_convergence (μ := μ) (F := D) (f := fun _ => (0 : ℝ))
        (fun _ => K + K) (fun n => (hDm n).aestronglyMeasurable) (integrable_const _)
        (fun n => Eventually.of_forall (hDb n)) hD0
      simpa using this
    refine squeeze_zero (fun n => integral_nonneg fun x => abs_nonneg _) (fun n => ?_) hDint
    refine integral_mono_ae ((hUi n).sub integrable_condExp).abs
      (Integrable.of_bound (hDm n).aestronglyMeasurable _ (Eventually.of_forall (hDb n))) ?_
    filter_upwards [hce n] with x hx
    rw [hx]
    have h1 : U n x - ∫ y, U n y ∂κ (S m x) = ∫ y, (U n x - U n y) ∂κ (S m x) := by
      rw [integral_sub (integrable_const _)
        (Integrable.of_bound (hU n).aestronglyMeasurable K (Eventually.of_forall (hK n)))]
      simp
    rw [h1]
    exact norm_integral_le_integral_norm (μ := κ (S m x)) fun y => U n x - U n y
  have hger : Tendsto (fun m => ∫ x, |(μ[Y | F m]) x - ∫ y, Y y ∂μ| ∂μ) atTop (𝓝 0) :=
    tendsto_condExp_trivial F hF hanti htriv hY2
  set c : ℝ := ∫ y, Y y ∂μ with hc
  -- the covariance bound
  have hest : ∀ m n, |∫ x, Y x * U n x ∂μ - c * ∫ x, U n x ∂μ|
      ≤ C * ∫ x, |U n x - (μ[U n | F m]) x| ∂μ + K * ∫ x, |(μ[Y | F m]) x - c| ∂μ := by
    intro m n
    set V := μ[U n | F m] with hV
    set Z := μ[Y | F m] with hZ
    have hVb : ∀ᵐ x ∂μ, |V x| ≤ K := by
      have := ae_bdd_condExp_of_ae_bdd (μ := μ) (m := F m) (R := K.toNNReal) (f := U n)
        (Eventually.of_forall fun x => by rw [Real.coe_toNNReal K hK0]; exact hK n x)
      filter_upwards [this] with x hx
      rwa [Real.coe_toNNReal K hK0] at hx
    have hZb : ∀ᵐ x ∂μ, |Z x| ≤ C := by
      have := ae_bdd_condExp_of_ae_bdd (μ := μ) (m := F m) (R := C.toNNReal) (f := Y)
        (Eventually.of_forall fun x => by rw [Real.coe_toNNReal C hC0]; exact hC x)
      filter_upwards [this] with x hx
      rwa [Real.coe_toNNReal C hC0] at hx
    have hYm : AEStronglyMeasurable Y μ := hY.aestronglyMeasurable
    have hUm : AEStronglyMeasurable (U n) μ := (hU n).aestronglyMeasurable
    have hVm : AEStronglyMeasurable V μ := integrable_condExp.aestronglyMeasurable
    have hZm : AEStronglyMeasurable Z μ := integrable_condExp.aestronglyMeasurable
    have hYb' : ∀ᵐ x ∂μ, ‖Y x‖ ≤ C := Eventually.of_forall hC
    have hUb' : ∀ᵐ x ∂μ, ‖U n x‖ ≤ K := Eventually.of_forall (hK n)
    have iYU : Integrable (fun x => Y x * U n x) μ := (hUi n).bdd_mul hYm hYb'
    have iYV : Integrable (fun x => Y x * V x) μ := integrable_condExp.bdd_mul hYm hYb'
    have iZU : Integrable (fun x => Z x * U n x) μ := (hUi n).bdd_mul hZm hZb
    -- self-adjointness
    have hsa : ∫ x, Y x * V x ∂μ = ∫ x, Z x * U n x ∂μ := by
      have h1 : μ[Y * V | F m] =ᵐ[μ] Z * V :=
        condExp_mul_of_stronglyMeasurable_right stronglyMeasurable_condExp iYV hYi
      have h2 : μ[Z * U n | F m] =ᵐ[μ] Z * V :=
        condExp_mul_of_stronglyMeasurable_left stronglyMeasurable_condExp iZU (hUi n)
      calc ∫ x, Y x * V x ∂μ = ∫ x, (μ[Y * V | F m]) x ∂μ := (integral_condExp (hF m)).symm
        _ = ∫ x, (μ[Z * U n | F m]) x ∂μ := integral_congr_ae (h1.trans h2.symm)
        _ = ∫ x, Z x * U n x ∂μ := integral_condExp (hF m)
    have hsplit : ∫ x, Y x * U n x ∂μ - c * ∫ x, U n x ∂μ
        = (∫ x, Y x * (U n x - V x) ∂μ) + ∫ x, (Z x - c) * U n x ∂μ := by
      have e1 : ∫ x, Y x * (U n x - V x) ∂μ
          = ∫ x, Y x * U n x ∂μ - ∫ x, Y x * V x ∂μ := by
        rw [← integral_sub iYU iYV]
        exact integral_congr_ae (Eventually.of_forall fun x => mul_sub _ _ _)
      have e2 : ∫ x, (Z x - c) * U n x ∂μ
          = ∫ x, Z x * U n x ∂μ - c * ∫ x, U n x ∂μ := by
        rw [← integral_const_mul, ← integral_sub iZU ((hUi n).const_mul c)]
        exact integral_congr_ae (Eventually.of_forall fun x => sub_mul _ _ _)
      rw [e1, e2, hsa]
      ring
    have i1 : Integrable (fun x => |U n x - V x|) μ := ((hUi n).sub integrable_condExp).abs
    have i2 : Integrable (fun x => |Z x - c|) μ :=
      (integrable_condExp.sub (integrable_const c)).abs
    have b1 : |∫ x, Y x * (U n x - V x) ∂μ| ≤ C * ∫ x, |U n x - V x| ∂μ := by
      rw [← integral_const_mul]
      refine norm_integral_le_of_norm_le (μ := μ) (f := fun x => Y x * (U n x - V x))
        (i1.const_mul C) (Eventually.of_forall fun x => ?_)
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul_of_nonneg_right (hC x) (abs_nonneg _)
    have b2 : |∫ x, (Z x - c) * U n x ∂μ| ≤ K * ∫ x, |Z x - c| ∂μ := by
      rw [← integral_const_mul]
      refine norm_integral_le_of_norm_le (μ := μ) (f := fun x => (Z x - c) * U n x)
        (i2.const_mul K) (Eventually.of_forall fun x => ?_)
      rw [Real.norm_eq_abs, abs_mul, mul_comm K]
      exact mul_le_mul_of_nonneg_left (hK n x) (abs_nonneg _)
    rw [hsplit]
    exact (abs_add_le _ _).trans (add_le_add b1 b2)
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨m, hm⟩ := (hger.const_mul K |>.eventually_lt_const
    (show K * 0 < ε / 2 by rw [mul_zero]; positivity)).exists
  obtain ⟨N, hN⟩ := eventually_atTop.1 ((hfl m).const_mul C |>.eventually_lt_const
    (show C * 0 < ε / 2 by rw [mul_zero]; positivity))
  refine ⟨N, fun n hn => ?_⟩
  rw [Real.dist_eq, sub_zero]
  exact lt_of_le_of_lt (hest m n) (by linarith [hN n hn])

end IGBlueprint.Lib.N9_4
