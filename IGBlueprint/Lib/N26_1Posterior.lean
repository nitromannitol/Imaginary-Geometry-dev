import IGBlueprint.Capacity
import IGBlueprint.Lib.N26_1Capacity
import IGBlueprint.Lib.N26_1GeometricRead
import IGBlueprint.Lib.N26_1ShiftInvariance
import IGBlueprint.Lib.RMkGiven

/-!
# Node 26.1, Stage 4: Discrete Gaussian Bank Posterior (`BankPosterior`)

Derives Clause 1 of `IGBlueprint.n26_1` from Stages 1–3:
* `geometricExit_addIndex_inv`: under `J' = J`, any `GeometricExit V J τ` is `addIndex (-1)`-invariant
  `J`-a.e.
* `bankLaw_of_recurrence`: pure algebraic/discrete-Gaussian lemma turning the exact one-step
  recurrence `μ {k - 1} = μ {k} * exp (r * B_k - r^2 * c / 2)` and `M_{k - 1} = M_k - r • u`
  into `BankLaw r m g K (μ.map (fun k => (k, M_fn k)))`.
* `bankPosterior_of_exitUnique`: complete proof of Clause 1 of `n26_1` under `ExitUniquePremise`.
-/

set_option autoImplicit false
set_option maxHeartbeats 2400000
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory Complex
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N26_1

open IGBlueprint IGBlueprint.Lib N20_0 N21_2 N21_3 N22_1 N25_2 N30_1PrefixParts LQGMetric InteractingSLE.GFF

theorem measurableSet_fld_eq {α : Type*} [MeasurableSpace α] {U : Window} {f g : α → Fld U}
    (hf : Measurable f) (hg : Measurable g) : MeasurableSet {x | f x = g x} := by
  have h : {x | f x = g x} = ⋂ c : CoordJ, {x | f x (comb U c) = g x (comb U c)} := by
    ext x
    simp only [mem_setOf_eq, mem_iInter]
    exact ⟨fun h c => by rw [h], fun h => injective_pairJ U (funext h)⟩
  rw [h]
  exact MeasurableSet.iInter fun c =>
    measurableSet_eq_fun ((measurable_distOn_apply _).comp hf) ((measurable_distOn_apply _).comp hg)

/-! ### `addIndex (-1)` invariance of `GeometricExit` and index decrement -/

theorem unmarked_addIndex (e : PlaneRay) (j : ℤ) (s : ℝ) :
    (e.addIndex j).unmarked s = e.unmarked s := by
  funext u
  simp only [PlaneRay.unmarked, PlaneRay.addIndex, cis_add_int_fullTurn]

theorem index_addIndex (e : PlaneRay) (j : ℤ) (s : ℝ) :
    (e.addIndex j).index s = e.index s + j := by
  have h1 := N22_1.index_spec (e.addIndex j) s
  have h2 := N22_1.index_spec e s
  have hft : fracTurn ((e.addIndex j).U s) = fracTurn (e.U s) := by
    unfold fracTurn PlaneRay.addIndex
    rw [cis_add_int_fullTurn]
  change e.U s + (j : ℝ) * fullTurn - fracTurn ((e.addIndex j).U s) = ((e.addIndex j).index s : ℝ) * fullTurn at h1
  rw [hft] at h1
  have hpi : fullTurn ≠ 0 := by unfold fullTurn; positivity
  have hcast : (((e.addIndex j).index s : ℤ) : ℝ) = ((e.index s + j : ℤ) : ℝ) := by
    apply mul_right_cancel₀ hpi
    push_cast
    linarith
  exact_mod_cast hcast

theorem prefixTo_addIndex (e : PlaneRay) (j : ℤ) (s : ℝ) :
    (e.addIndex j).prefixTo s = e.prefixTo s := rfl

/-- Under `shift_tilt_eq`, any `GeometricExit V J τ` is `addIndex (-1)`-invariant `J`-a.e. -/
theorem geometricExit_addIndex_inv {p : Seed} {U V : Window} {m g : ℂ → ℝ}
    {J : Measure (ExitPair U)}
    (hShift : ((J.withDensity (fun x => ENNReal.ofReal (plateDensity m g p.r x.2))).map
      (shiftEquiv p U g)) = J)
    {τ : PlaneRay → ℝ} (hτ : GeometricExit V J τ) :
    ∀ᵐ x ∂J, τ (x.1.addIndex (-1)) = τ x.1 := by
  let J_tilt := J.withDensity (fun x => ENNReal.ofReal (plateDensity m g p.r x.2))
  have hAC_jt : J ≪ J_tilt :=
    withDensity_absolutelyContinuous'
      (ENNReal.measurable_ofReal.comp ((measurable_plateDensity m g p.r).comp measurable_snd)).aemeasurable
      (ae_of_all _ fun x => (ENNReal.ofReal_pos.2 (plateDensity_pos m g p.r x.2)).ne')
  have hq : ∀ q : ℚ, ∀ᵐ x ∂J, τ (x.1.addIndex (-1)) ≤ (q : ℝ) ↔ τ x.1 ≤ (q : ℝ) := by
    intro q
    obtain ⟨B, hB, hBE⟩ := hτ.1.2 (q : ℝ)
    obtain ⟨C, hC, rfl⟩ := MeasurableSpace.measurableSet_comap.1 hB
    have h1 : ∀ᵐ x ∂J, τ x.1 ≤ (q : ℝ) ↔ x.1.unmarked (q : ℝ) ∈ C :=
      ae_of_ae_map measurable_fst.aemeasurable hBE
    have h2 : ∀ᵐ x ∂J_tilt, τ (shiftEquiv p U g x).1 ≤ (q : ℝ) ↔
        (shiftEquiv p U g x).1.unmarked (q : ℝ) ∈ C :=
      ae_of_ae_map (shiftEquiv p U g).measurable.aemeasurable (hShift.symm ▸ h1)
    filter_upwards [h1, hAC_jt.ae_le h2] with x hx1 hx2
    change τ (x.1.addIndex (-1)) ≤ (q : ℝ) ↔ (x.1.addIndex (-1)).unmarked (q : ℝ) ∈ C at hx2
    rw [unmarked_addIndex] at hx2
    exact hx2.trans hx1.symm
  filter_upwards [ae_all_iff.2 hq] with x hx
  apply le_antisymm
  · by_contra! hlt
    obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn hlt
    exact (not_le_of_gt hq2) ((hx q).2 hq1.le)
  · by_contra! hlt
    obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn hlt
    exact (not_le_of_gt hq2) ((hx q).1 hq1.le)

/-! ### Pure discrete Gaussian recurrence → `BankLaw` -/

theorem bankLaw_of_recurrence {U : Window} {r c : ℝ} {m g : ℂ → ℝ} {K : Set ℂ}
    (hr : 0 < r) (hc : 0 < c) (hQ : plateQ U K g = c) (hCap : capacity U K = c)
    (hu_eval : plateU U K g (asTest U (negLap g)) = c)
    {μ : Measure ℤ} [IsProbabilityMeasure μ]
    {M_fn : ℤ → Fld U}
    (hrec : ∀ k : ℤ, μ {k - 1} = μ {k} *
      ENNReal.ofReal (Real.exp (r * plateB m g (M_fn k) - r ^ 2 * c / 2)))
    (hshift : ∀ k : ℤ, 0 < μ {k} → M_fn (k - 1) = M_fn k - r • plateU U K g) :
    BankLaw r m g K (μ.map (fun k => (k, M_fn k))) := by
  let u := plateU U K g
  -- Step 1: Every integer `k : ℤ` has strictly positive mass `0 < μ {k}`.
  have hpos_exists : ∃ k₀ : ℤ, 0 < μ {k₀} := by
    by_contra! hall
    have hzero : ∀ k : ℤ, μ {k} = 0 := fun k => le_antisymm (hall k) zero_le
    have hsum : μ univ = 0 := by
      have huniv : (univ : Set ℤ) = ⋃ k : ℤ, {k} := by ext k; simp
      rw [huniv, measure_iUnion (fun i j hij => disjoint_singleton.2 hij) (fun _ => measurableSet_singleton _)]
      simp [hzero]
    rw [measure_univ] at hsum
    exact one_ne_zero hsum
  have hpos_iff : ∀ k : ℤ, 0 < μ {k - 1} ↔ 0 < μ {k} := by
    intro k
    rw [hrec k]
    have hexp_pos : 0 < ENNReal.ofReal (Real.exp (r * plateB m g (M_fn k) - r ^ 2 * c / 2)) :=
      ENNReal.ofReal_pos.2 (Real.exp_pos _)
    exact ⟨fun h => pos_iff_ne_zero.2 fun h0 => by simp [h0] at h,
      fun h => ENNReal.mul_pos h.ne' hexp_pos.ne'⟩
  have hpos_all : ∀ k : ℤ, 0 < μ {k} := by
    obtain ⟨k₀, hk₀⟩ := hpos_exists
    have hdown : ∀ n : ℕ, 0 < μ {k₀ - (n : ℤ)} := by
      intro n; induction n with
      | zero => simpa using hk₀
      | succ n ih =>
        have : k₀ - ((n + 1 : ℕ) : ℤ) = (k₀ - (n : ℤ)) - 1 := by push_cast; ring
        rw [this]; exact (hpos_iff _).2 ih
    have hup : ∀ n : ℕ, 0 < μ {k₀ + (n : ℤ)} := by
      intro n; induction n with
      | zero => simpa using hk₀
      | succ n ih =>
        have : (k₀ + ((n + 1 : ℕ) : ℤ)) - 1 = k₀ + (n : ℤ) := by push_cast; ring
        exact (hpos_iff _).1 (by rwa [this])
    intro k
    rcases le_total k₀ k with hle | hle
    · obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.2 hle)
      have hk : k = k₀ + (n : ℤ) := by linarith
      rw [hk]; exact hup n
    · obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.2 hle)
      have hk : k = k₀ - (n : ℤ) := by linarith
      rw [hk]; exact hdown n
  -- Step 2: `M_fn (k + 1) = M_fn k + r • u` for all `k : ℤ`.
  have hM_step : ∀ k : ℤ, M_fn (k + 1) = M_fn k + r • u := fun k => by
    have h := hshift (k + 1) (hpos_all (k + 1))
    simp only [add_sub_cancel_right] at h
    rw [h, sub_add_cancel]
  -- Step 3: Check `BankLaw r m g K (μ.map (fun k => (k, M_fn k)))`.
  refine ⟨by rw [hCap]; exact hc, by rw [hQ, hCap], fun i => ?_⟩
  let M₀ : Fld U := M_fn i
  let B₀ : ℝ := plateB m g M₀
  have hM_lin : ∀ j : ℤ, M_fn (i + j) = M₀ + (r * (j : ℝ)) • u := by
    have hpos_j : ∀ n : ℕ, M_fn (i + (n : ℤ)) = M₀ + (r * (n : ℝ)) • u := by
      intro n; induction n with
      | zero => simp [M₀]
      | succ n ih =>
        rw [show i + ((n + 1 : ℕ) : ℤ) = (i + (n : ℤ)) + 1 by push_cast; ring, hM_step, ih]
        rw [add_assoc, ← add_smul]
        congr 2; push_cast; ring
    have hneg_j : ∀ n : ℕ, M_fn (i - (n : ℤ)) = M₀ + (r * (-(n : ℝ))) • u := by
      intro n; induction n with
      | zero => simp [M₀]
      | succ n ih =>
        rw [show i - ((n + 1 : ℕ) : ℤ) = (i - (n : ℤ)) - 1 by push_cast; ring,
          hshift _ (hpos_all _), ih]
        have hsub : M₀ + (r * -(n : ℝ)) • u - r • u = M₀ + (r * -((n + 1 : ℕ) : ℝ)) • u := by
          rw [add_sub_assoc, ← sub_smul]; congr 2; push_cast; ring
        exact hsub
    intro j
    rcases le_total 0 j with hj | hj
    · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hj
      simpa using hpos_j n
    · obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (neg_nonneg.2 hj)
      have hj' : j = -(n : ℤ) := by linarith
      rw [hj', show i + -(n : ℤ) = i - (n : ℤ) by ring]
      simpa using hneg_j n
  have hB_lin : ∀ j : ℤ, plateB m g (M_fn (i + j)) = B₀ + r * c * (j : ℝ) := by
    intro j
    unfold plateB B₀
    rw [hM_lin j]
    change (M₀ + (r * (j : ℝ)) • u - regular U m) (asTest U (negLap g)) =
      (M₀ - regular U m) (asTest U (negLap g)) + r * c * (j : ℝ)
    have h1 : M₀ + (r * (j : ℝ)) • u - regular U m = (M₀ - regular U m) + (r * (j : ℝ)) • u := by abel
    rw [h1, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul, hu_eval]
    ring
  -- Forward and backward mass ratio for `discreteGaussian r B₀ c`.
  have hμ_ratio : ∀ j : ℤ,
      μ {i + j} = μ {i} * ENNReal.ofReal (discreteGaussian r B₀ c j) := by
    have hup : ∀ n : ℕ, μ {i + (n : ℤ)} = μ {i} * ENNReal.ofReal (discreteGaussian r B₀ c (n : ℤ)) := by
      intro n; induction n with
      | zero => simp [discreteGaussian]
      | succ n ih =>
        have hr1 := hrec (i + ((n + 1 : ℕ) : ℤ))
        have hsub1 : i + ((n + 1 : ℕ) : ℤ) - 1 = i + (n : ℤ) := by push_cast; ring
        rw [hsub1, ih, hB_lin ((n + 1 : ℕ) : ℤ)] at hr1
        set e_step := Real.exp (r * (B₀ + r * c * (((n + 1 : ℕ) : ℤ) : ℝ)) - r ^ 2 * c / 2)
        have he_pos : 0 < e_step := Real.exp_pos _
        have hmul := congrArg (· * (ENNReal.ofReal e_step)⁻¹) hr1
        rw [mul_assoc (μ {i + ((n + 1 : ℕ) : ℤ)}),
          ENNReal.mul_inv_cancel (ENNReal.ofReal_pos.2 he_pos).ne' ENNReal.ofReal_ne_top,
          mul_one] at hmul
        have hinv_e : (ENNReal.ofReal e_step)⁻¹ = ENNReal.ofReal e_step⁻¹ := by
          exact (ENNReal.ofReal_inv_of_pos he_pos).symm
        rw [← hmul, mul_assoc, hinv_e, ← ENNReal.ofReal_mul (by unfold discreteGaussian; positivity)]
        congr 2
        unfold discreteGaussian e_step
        rw [← Real.exp_neg, ← Real.exp_add]
        congr 1; push_cast; ring
    have hdown : ∀ n : ℕ, μ {i - (n : ℤ)} = μ {i} * ENNReal.ofReal (discreteGaussian r B₀ c (-(n : ℤ))) := by
      intro n; induction n with
      | zero => simp [discreteGaussian]
      | succ n ih =>
        have hr1 := hrec (i - (n : ℤ))
        have hsub1 : i - (n : ℤ) - 1 = i - ((n + 1 : ℕ) : ℤ) := by push_cast; ring
        rw [hsub1, ih, show i - (n : ℤ) = i + (-(n : ℤ)) by ring, hB_lin (-(n : ℤ))] at hr1
        rw [hr1, mul_assoc, ← ENNReal.ofReal_mul (by unfold discreteGaussian; positivity)]
        congr 2
        unfold discreteGaussian
        rw [← Real.exp_add]
        congr 1; push_cast; ring
    intro j
    rcases le_total 0 j with hj | hj
    · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hj
      exact hup n
    · obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (neg_nonneg.2 hj)
      have hj' : j = -(n : ℤ) := by linarith
      rw [hj', show i + -(n : ℤ) = i - (n : ℤ) by ring]
      exact hdown n
  -- Verify `μ.map (· - i) = discreteLaw r B₀ c`.
  have hmeas_M : Measurable (fun k : ℤ => (k, M_fn k)) :=
    measurable_id.prodMk (measurable_of_countable _)
  have hlaw_shift : (μ.map (fun k => (k, M_fn k))).map (fun y => y.1 - i) = discreteLaw r B₀ c := by
    rw [Measure.map_map (f := fun k : ℤ => (k, M_fn k)) (g := fun y : ℤ × Fld U => y.1 - i)
      (measurable_fst.sub_const i) hmeas_M]
    change μ.map (fun k : ℤ => k - i) = normalize (weight Measure.count (discreteGaussian r B₀ c))
    let w := weight (Measure.count : Measure ℤ) (discreteGaussian r B₀ c)
    have hw_sing : ∀ j : ℤ, w {j} = ENNReal.ofReal (discreteGaussian r B₀ c j) := fun j => by
      unfold w weight
      rw [withDensity_apply _ (measurableSet_singleton j), lintegral_singleton]
      simp
    have hsum_eq : μ {i} * w univ = 1 := by
      have huniv : (univ : Set ℤ) = ⋃ j : ℤ, {i + j} := by
        ext k; simp only [mem_univ, mem_iUnion, mem_singleton_iff, true_iff]; exact ⟨k - i, by ring⟩
      have huniv' : (univ : Set ℤ) = ⋃ j : ℤ, {j} := by ext j; simp
      have h1 : (1 : ℝ≥0∞) = ∑' j : ℤ, μ {i + j} := by
        rw [← measure_univ (μ := μ), huniv,
          measure_iUnion (fun a b hab => disjoint_singleton.2 (fun h => hab (by linarith)))
            (fun _ => measurableSet_singleton _)]
      have h2 : w univ = ∑' j : ℤ, ENNReal.ofReal (discreteGaussian r B₀ c j) := by
        rw [huniv', measure_iUnion (fun a b hab => disjoint_singleton.2 hab) (fun _ => measurableSet_singleton _)]
        exact tsum_congr hw_sing
      rw [h2, ← ENNReal.tsum_mul_left]
      exact (tsum_congr fun j => (hμ_ratio j).symm).trans h1.symm
    have hμi_ne_top : μ {i} ≠ ∞ := measure_ne_top μ _
    have hμi_ne_zero : μ {i} ≠ 0 := (hpos_all i).ne'
    have hw_inv : (w univ)⁻¹ = μ {i} := by
      have hw_ne_zero : w univ ≠ 0 := fun h0 => by rw [h0, mul_zero] at hsum_eq; exact zero_ne_one hsum_eq
      have hw_ne_top : w univ ≠ ∞ := fun htop => by
        rw [htop, ENNReal.mul_top hμi_ne_zero] at hsum_eq; exact ENNReal.top_ne_one hsum_eq
      calc (w univ)⁻¹ = (μ {i} * w univ) * (w univ)⁻¹ := by rw [hsum_eq, one_mul]
        _ = μ {i} := by rw [mul_assoc, ENNReal.mul_inv_cancel hw_ne_zero hw_ne_top, mul_one]
    apply Measure.ext_of_singleton
    intro j
    rw [Measure.map_apply (show Measurable (fun k : ℤ => k - i) from measurable_of_countable _)
      (measurableSet_singleton j)]
    have hpre : (fun k : ℤ => k - i) ⁻¹' {j} = {i + j} := by ext k; simp; omega
    rw [hpre, hμ_ratio j]
    unfold normalize
    rw [Measure.smul_apply, smul_eq_mul, hw_sing j, hw_inv]
  refine ⟨M₀, ?_, ?_, ?_⟩
  · refine (ae_map_iff hmeas_M.aemeasurable ?_).2 ?_
    · exact measurableSet_fld_eq measurable_snd
        ((measurable_of_countable (fun k : ℤ => M₀ + (r * ((k - i : ℤ) : ℝ)) • u)).comp measurable_fst)
    · refine ae_of_all _ fun k => ?_
      change M_fn k = M₀ + (r * ((k - i : ℤ) : ℝ)) • u
      have := hM_lin (k - i)
      rwa [add_sub_cancel] at this
  · intro j
    have hpre : (fun k : ℤ => (k, M_fn k)) ⁻¹' {y : ℤ × Fld U | y.1 = j} = {j} := by ext k; simp
    rw [Measure.map_apply hmeas_M (measurableSet_eq_fun measurable_fst measurable_const), hpre]
    exact hpos_all j
  · rw [hCap]
    exact ⟨(measurable_fst.sub measurable_const).aemeasurable, hlaw_shift⟩

/-! ### Clause 1 of `IGBlueprint.n26_1`: `BankPosterior J τ (period k) m g` -/

/-- **Main Stage 4 theorem (Clause 1 of `IGBlueprint.n26_1` under `ExitUniquePremise`).** -/
theorem bankPosterior_of_seed {p : Seed} (hp : p.good) (hr_pos : 0 < p.r) {U V O : Window} {m g : ℂ → ℝ}
    (hu : properData U m) (hV : exitWindow V U) (hO : exitWindow O U)
    (hVO : insideCompactly V O) (hg : plateau (closure (points O)) U g 1)
    (hUniq : ExitUniquePremise p U m)
    {τ : PlaneRay → ℝ} (hτ : GeometricExit V (exitJoint p m V U) τ) :
    BankPosterior (exitJoint p m V U) τ p.r m g := by
  let J := exitJoint p m V U
  have hJ : ExitPrescription p m V J := exitJoint_spec_of_premise hUniq hV
  haveI := hJ.1.1
  have hPass : ∀ᵐ x ∂J, x.1.passiveTo (x.1.exitTime V) :=
    exitJoint_passive_ae hp hu hV hO hVO hUniq
  have hτ_exit : exitStop V J τ := geometricExit_to_exitStop hτ
  have hShift : ((J.withDensity (fun x => ENNReal.ofReal (plateDensity m g p.r x.2))).map
      (shiftEquiv p U g)) = J := shift_tilt_eq hp hu hV hVO hg hUniq
  have hτ_inv : ∀ᵐ x ∂J, τ (x.1.addIndex (-1)) = τ x.1 :=
    geometricExit_addIndex_inv hShift hτ
  -- Obtain `M₀` from `ExitPrescription` and rewrite `readSigma` to `(Z, N)`.
  let Z : ExitPair U → Curve := fun x => x.1.prefixTo (τ x.1)
  let N : ExitPair U → ℤ := fun x => x.1.index (τ x.1)
  let H : ExitPair U → ℝ × PlaneRay := fun x => (τ x.1, x.1.absolute (τ x.1))
  obtain ⟨M₀, hM₀_gnd, hM₀_gg⟩ := hJ.2.2 τ hτ_exit
  have hSigma_eq : readSigma J (fun x => (Z x, N x)) = readSigma J H :=
    readSigma_prefix_index_eq hJ hPass hτ_exit
  have hcJ := exit_continuous hJ
  have hτ_aem : AEMeasurable (fun x : ExitPair U => τ x.1) J :=
    hτ_exit.1.1.comp_measurable measurable_fst
  have hZ_aem : AEMeasurable Z J := (recovers_noLift_of_prefix hJ hPass hτ_exit).1
  have hN_aem : AEMeasurable N J := aemeasurable_index measurable_fst hcJ hτ_aem
  have hZN_aem : AEMeasurable (fun x => (Z x, N x)) J := hZ_aem.prodMk hN_aem
  -- Factor `M₀` as a Borel function `m_fn (Z x, N x)`.
  have hM₀_known_ZN : ∀ B : Set (Fld U), MeasurableSet B →
      Known J (readSigma J (fun x => (Z x, N x))) (M₀ ⁻¹' B) :=
    fun B hB => hSigma_eq ▸ hM₀_gg.2.1 B hB
  obtain ⟨m_fn, hm_fn_m, hM₀_eq⟩ := factor_known hZN_aem hM₀_gg.1 hM₀_known_ZN
  let M : ExitPair U → Fld U := fun x => m_fn (Z x, N x)
  have hM_eq_M₀ : M =ᵐ[J] M₀ := hM₀_eq.symm
  -- Trace properties `J`-a.e.
  have hTrace : ∀ᵐ x ∂J, (Z x).finiteTrace = x.1.trace (τ x.1) ∧
      IsClosed (x.1.trace (τ x.1)) ∧
      x.1.trace (τ x.1) ⊆ closure (points O) ∧
      x.1.trace (τ x.1) ⊆ points U ∧
      plateau (x.1.trace (τ x.1)) U g 1 ∧
      0 < capacity U (x.1.trace (τ x.1)) ∧
      plateQ U (x.1.trace (τ x.1)) g = capacity U (x.1.trace (τ x.1)) ∧
      plateU U (x.1.trace (τ x.1)) g (asTest U (negLap g)) = capacity U (x.1.trace (τ x.1)) := by
    filter_upwards [hJ.2.1, hτ_exit.2] with x hx hle
    have hgeo := N30_1PastGeometry.geometricTo_mono hx.2.1.1 hle
    have hcl := isClosed_trace x.1 _ hgeo.1 hgeo.2.2.1
    have hsubV : x.1.trace (τ x.1) ⊆ closure (points V) := by
      rintro z (rfl | ⟨u, hu, rfl⟩)
      · exact subset_closure hV.1
      · by_cases hlt : u < x.1.exitTime V
        · exact subset_closure (hx.1.2.1 u hlt)
        · have heq : u = x.1.exitTime V := le_antisymm (hu.trans hle) (le_of_not_gt hlt)
          subst heq
          have hlim : Tendsto x.1.η (𝓝[<] (x.1.exitTime V)) (𝓝 (x.1.η (x.1.exitTime V))) :=
            (hx.2.1.1.2.2.1 (x.1.exitTime V) (Set.mem_Iic.2 le_rfl)).mono_left (nhdsWithin_mono _ Iio_subset_Iic_self)
          exact mem_closure_of_tendsto hlim
            (eventually_nhdsWithin_of_forall fun u hu => hx.1.2.1 u hu)
    have hsubO : x.1.trace (τ x.1) ⊆ closure (points O) := hsubV.trans (hVO.2.trans subset_closure)
    have hsubU : x.1.trace (τ x.1) ⊆ points U := hsubV.trans hV.2.2.2
    have hplat : plateau (x.1.trace (τ x.1)) U g 1 :=
      ⟨hg.1, hg.2.1, hg.2.2.1, by obtain ⟨W₀, hW₀, hOW₀, hone⟩ := hg.2.2.2; exact ⟨W₀, hW₀, hsubO.trans hOW₀, hone⟩⟩
    have hpos := capacity_pos_of_geometricTo hu.1 hu.2.2.1 hgeo ⟨g, hplat⟩
    have hQ := plateQ_eq_capacity hu.1 hcl hplat
    have hU := (plateU_negLap_eq_plateQ hu.1 hcl hplat).trans hQ
    exact ⟨prefixTo_finiteTrace_eq hgeo, hcl, hsubO, hsubU, hplat, hpos, hQ, hU⟩
  -- Part 1 of `BankPosterior`: `GreenGiven J (readSigma J (Z, N)) Prod.snd M (U \ Z.finiteTrace)`.
  have hGG_M : GreenGiven J (readSigma J (fun x => (Z x, N x))) Prod.snd M
      (fun x => points U \ (Z x).finiteTrace) := by
    refine ⟨hm_fn_m.comp_aemeasurable hZN_aem, fun B hB => ?_, fun φ => ?_⟩
    · obtain ⟨E, hE, hEB⟩ := hM₀_known_ZN B hB
      refine ⟨E, hE, ?_⟩
      filter_upwards [hEB, hM_eq_M₀] with x h1 h2
      change M x ∈ B ↔ x ∈ E
      rw [h2]; exact h1
    · rw [hSigma_eq]
      refine (hM₀_gg.2.2 φ).trans ?_
      filter_upwards [hM_eq_M₀, hTrace] with x hMx hTr
      rw [hMx, hTr.1]
  -- Part 2 of `BankPosterior`: Disintegrate `(Z, N)` and derive the exact shift-tilt recurrence.
  let Zm : ExitPair U → Curve := hZ_aem.mk Z
  let Nm : ExitPair U → ℤ := hN_aem.mk N
  have hZm_m : Measurable Zm := hZ_aem.measurable_mk
  have hNm_m : Measurable Nm := hN_aem.measurable_mk
  have hZ_ae : Z =ᵐ[J] Zm := hZ_aem.ae_eq_mk
  have hN_ae : N =ᵐ[J] Nm := hN_aem.ae_eq_mk
  let ZNm : ExitPair U → Curve × ℤ := fun x => (Zm x, Nm x)
  have hZNm_m : Measurable ZNm := hZm_m.prodMk hNm_m
  have hZN_ae : (fun x => (Z x, N x)) =ᵐ[J] ZNm := by
    filter_upwards [hZ_ae, hN_ae] with x h1 h2; exact Prod.ext h1 h2
  let K_ZN : Kernel (Curve × ℤ) (Fld U) := condDistrib Prod.snd ZNm J
  have hGG_ZNm : GreenGiven J (readSigma J ZNm) Prod.snd M (fun x => points U \ (Z x).finiteTrace) := by
    rwa [← readSigma_congr hZN_ae]
  have hA_open : ∀ᵐ x ∂J, IsOpen (points U \ (Z x).finiteTrace) ∧
      points U \ (Z x).finiteTrace ⊆ points U := by
    filter_upwards [hTrace] with x hx
    rw [hx.1]; exact ⟨U.isOpen.sdiff hx.2.1, sdiff_subset⟩
  have hCond_ZN := greenGiven_condDistrib_full hu.1.2 measurable_snd.aemeasurable hZNm_m hA_open hGG_ZNm
  -- Show `m_fn (Z x, N x - 1) = m_fn (Z x, N x) - p.r • plateU U (Z x).finiteTrace g` for `J`-a.e. `x`!
  let J_tilt := J.withDensity (fun x => ENNReal.ofReal (plateDensity m g p.r x.2))
  have hAC_tj : J_tilt ≪ J := withDensity_absolutelyContinuous _ _
  have hAC_jt : J ≪ J_tilt :=
    withDensity_absolutelyContinuous'
      (ENNReal.measurable_ofReal.comp ((measurable_plateDensity m g p.r).comp measurable_snd)).aemeasurable
      (ae_of_all _ fun x => (ENNReal.ofReal_pos.2 (plateDensity_pos m g p.r x.2)).ne')
  haveI hProb_Jtilt : IsProbabilityMeasure J_tilt :=
    (Measure.isProbabilityMeasure_map_iff (shiftEquiv p U g).measurable.aemeasurable).1 (hShift.symm ▸ hJ.1.1)
  have hShift_ZN : ∀ᵐ x ∂J_tilt, Z (shiftEquiv p U g x) = Z x ∧ N (shiftEquiv p U g x) = N x - 1 := by
    filter_upwards [hAC_tj.ae_le hτ_inv] with x hti
    refine ⟨?_, ?_⟩
    · change (x.1.addIndex (-1)).prefixTo (τ (x.1.addIndex (-1))) = x.1.prefixTo (τ x.1)
      rw [hti, prefixTo_addIndex]
    · change (x.1.addIndex (-1)).index (τ (x.1.addIndex (-1))) = x.1.index (τ x.1) - 1
      rw [hti, index_addIndex]; omega
  -- Step 2: Derive the `shiftEquiv`-transport of `K_ZN` and the exact discrete recurrence for `ν_N := condDistrib Nm Zm J`.
  have hloc_g : LocallyIntegrableOn g (points U) :=
    hg.1.continuous.locallyIntegrable.locallyIntegrableOn _
  let sh : Curve × ℤ ≃ᵐ Curve × ℤ :=
    { toFun := fun z => (z.1, z.2 - 1)
      invFun := fun z => (z.1, z.2 + 1)
      left_inv := fun z => Prod.ext rfl (sub_add_cancel _ _)
      right_inv := fun z => Prod.ext rfl (add_sub_cancel_right _ _)
      measurable_toFun := measurable_fst.prodMk (measurable_snd.sub measurable_const)
      measurable_invFun := measurable_fst.prodMk (measurable_snd.add measurable_const) }
  have hZNm_sh : ∀ᵐ x ∂J_tilt, ZNm (shiftEquiv p U g x) = sh (ZNm x) := by
    have h1 : ∀ᵐ x ∂J_tilt, Z (shiftEquiv p U g x) = Zm (shiftEquiv p U g x) ∧
        N (shiftEquiv p U g x) = Nm (shiftEquiv p U g x) :=
      ae_of_ae_map (shiftEquiv p U g).measurable.aemeasurable (hShift.symm ▸ hZ_ae.and hN_ae)
    filter_upwards [hShift_ZN, h1, hAC_tj.ae_le hZ_ae, hAC_tj.ae_le hN_ae] with x hsh h1 hZ0 hN0
    exact Prod.ext (h1.1.symm.trans (hsh.1.trans hZ0)) (h1.2.symm.trans (hsh.2.trans (by rw [hN0]; rfl)))
  have hDens_m : Measurable (fun h : Fld U => ENNReal.ofReal (plateDensity m g p.r h)) :=
    ENNReal.measurable_ofReal.comp (measurable_plateDensity m g p.r)
  let L_raw : Curve × ℤ → Measure (Fld U) :=
    fun z => (K_ZN z).withDensity (fun h => ENNReal.ofReal (plateDensity m g p.r h))
  let W_kern : Curve × ℤ → ℝ≥0∞ := fun z => L_raw z univ
  have hW_meas : Measurable W_kern := by
    have heq : W_kern = fun z => ∫⁻ h, ENNReal.ofReal (plateDensity m g p.r h) ∂K_ZN z := by
      funext z; unfold W_kern L_raw; rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    rw [heq]
    exact (hDens_m.comp measurable_snd).lintegral_kernel_prod_right'
  let L_sh : Curve × ℤ → Measure (Fld U) :=
    fun z => (normalize (L_raw z)).map (fun h => h - regular U (p.r • g))
  have hL_sh_meas : ∀ B : Set (Fld U), MeasurableSet B → Measurable (fun z => L_sh z B) := by
    intro B hB
    have hraw : ∀ C : Set (Fld U), MeasurableSet C → Measurable (fun z => L_raw z C) := fun C hC => by
      have heq : (fun z => L_raw z C) = fun z =>
          ∫⁻ h, C.indicator (fun h => ENNReal.ofReal (plateDensity m g p.r h)) h ∂K_ZN z := by
        funext z; unfold L_raw; rw [withDensity_apply _ hC, lintegral_indicator hC]
      rw [heq]
      exact ((hDens_m.indicator hC).comp measurable_snd).lintegral_kernel_prod_right'
    have heq : (fun z => L_sh z B) = fun z => (W_kern z)⁻¹ * L_raw z ((fun h => h - regular U (p.r • g)) ⁻¹' B) := by
      funext z
      unfold L_sh normalize W_kern
      rw [Measure.map_apply (measurable_sub_fld _) hB, Measure.smul_apply, smul_eq_mul]
    rw [heq]
    exact hW_meas.inv.mul (hraw _ (measurable_sub_fld _ hB))
  -- Exact evaluation of `L_raw (ZNm x)`, `W_kern (ZNm x)`, and `L_sh (ZNm x)` for `J`-a.e. `x`.
  have hL_eval : ∀ᵐ x ∂J,
      W_kern (ZNm x) = ENNReal.ofReal (Real.exp (p.r * plateB m g (m_fn (ZNm x)) -
        p.r ^ 2 * capacity U (Zm x).finiteTrace / 2)) ∧
      W_kern (ZNm x) ≠ 0 ∧ W_kern (ZNm x) ≠ ∞ ∧
      ∃ ν : Measure (Fld U), IsProbabilityMeasure ν ∧
        IsZBGFFExtOn (win (points U \ (Zm x).finiteTrace)) U id ν ∧
        L_sh (ZNm x) = ν.map (fun h => h + (m_fn (ZNm x) - p.r • plateU U (Zm x).finiteTrace g)) := by
    filter_upwards [hCond_ZN, hTrace, hZ_ae, hN_ae] with x ⟨ν, hν, hZν, hKeq⟩ hTr hZ0 hN0
    letI := hν
    let K_tr := (Z x).finiteTrace
    have hKcl : IsClosed K_tr := by
      change IsClosed (Z x).finiteTrace
      rw [hTr.1]; exact hTr.2.1
    let A : Window := win (points U \ K_tr)
    have hA_pts : points A = points U \ K_tr := (U.isOpen.sdiff hKcl).interior_eq
    have hAU : A ≤ U := fun z hz => by
      have h' : z ∈ points A := hz
      rw [hA_pts] at h'
      exact h'.1
    have hplat : plateau K_tr U g 1 := by
      change plateau (Z x).finiteTrace U g 1
      rw [hTr.1]; exact hTr.2.2.2.2.1
    have hQ : plateQ U K_tr g = capacity U K_tr := by
      change plateQ U (Z x).finiteTrace g = capacity U (Z x).finiteTrace
      rw [hTr.1]; exact hTr.2.2.2.2.2.2.1
    have htilt := cond_zb_tilt_measure (m := m) hu.1 hAU hKcl hA_pts hplat p.r hZν (M x)
    have hLraw_eq : L_raw (ZNm x) =
        ENNReal.ofReal (Real.exp (p.r * plateB m g (M x) - p.r ^ 2 * capacity U K_tr / 2)) •
        ν.map (fun h => h + (M x + p.r • plateProj U K_tr g)) := by
      dsimp only [L_raw]
      rw [hKeq, htilt, hQ]
    set c_e : ℝ := Real.exp (p.r * plateB m g (M x) - p.r ^ 2 * capacity U K_tr / 2)
    have hce_pos : 0 < c_e := Real.exp_pos _
    have hW_eq : W_kern (ZNm x) = ENNReal.ofReal c_e := by
      dsimp only [W_kern]
      rw [hLraw_eq, Measure.smul_apply, smul_eq_mul,
        Measure.map_apply (measurable_add_fld _) MeasurableSet.univ, preimage_univ, measure_univ, mul_one]
    have hM_znm : M x = m_fn (ZNm x) := by
      dsimp only [M, ZNm]; rw [hZ0, hN0]
    have hK_zm : K_tr = (Zm x).finiteTrace := by dsimp only [K_tr]; rw [hZ0]
    refine ⟨by rw [hW_eq, ← hM_znm, ← hK_zm],
      by rw [hW_eq]; exact (ENNReal.ofReal_pos.2 hce_pos).ne',
      by rw [hW_eq]; exact ENNReal.ofReal_ne_top,
      ν, hν, by rwa [← hK_zm], ?_⟩
    unfold L_sh normalize
    rw [show L_raw (ZNm x) univ = W_kern (ZNm x) from rfl, hW_eq, hLraw_eq, smul_smul,
      ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.2 hce_pos).ne' ENNReal.ofReal_ne_top, one_smul,
      Measure.map_map (measurable_sub_fld _) (measurable_add_fld _)]
    congr 1; funext h
    simp only [Function.comp_apply]
    rw [hM_znm, hK_zm, regular_smul hloc_g p.r]
    unfold plateU
    rw [smul_sub]
    abel
  -- Show `K_ZN (sh (ZNm x)) = L_sh (ZNm x)` for `J`-a.e. `x` by checking rectangles under `J' = J`.
  have hK_sh_eq : ∀ᵐ x ∂J, K_ZN (sh (ZNm x)) = L_sh (ZNm x) := by
    have hGiven_ZN : Given J ZNm Prod.snd K_ZN :=
      given_condDistrib hZNm_m.aemeasurable measurable_snd.aemeasurable
    have hcomp := compProd_map_condDistrib hZNm_m.aemeasurable measurable_snd.aemeasurable (μ := J)
    have hrect_B : ∀ B : Set (Fld U), MeasurableSet B →
        ∀ᵐ x ∂J, K_ZN (sh (ZNm x)) B = L_sh (ZNm x) B := by
      intro B hB
      have hset : ∀ S : Set (Curve × ℤ), MeasurableSet S →
          ∫⁻ z in S, K_ZN (sh z) B ∂(J_tilt.map ZNm) = ∫⁻ z in S, L_sh z B ∂(J_tilt.map ZNm) := by
        intro S hS
        -- LHS = `∫⁻ x in ZNm ⁻¹' S, K_ZN (sh (ZNm x)) B ∂J_tilt`
        --     = `∫⁻ y in ZNm ⁻¹' (sh.symm ⁻¹' S), K_ZN (ZNm y) B ∂J` (since `J' = J` and `ZNm ∘ shiftEquiv = sh ∘ ZNm`)
        --     = `J {y | ZNm y ∈ sh.symm ⁻¹' S ∧ y.2 ∈ B}`
        --     = `J_tilt {x | ZNm x ∈ S ∧ x.2 - regular U (p.r • g) ∈ B}`
        --     = `∫⁻ x in ZNm ⁻¹' S, L_raw (ZNm x) ((· - regular U (p.r • g)) ⁻¹' B) ∂J`
        --     = `∫⁻ x in ZNm ⁻¹' S, W_kern (ZNm x) * L_sh (ZNm x) B ∂J`
        --     = `∫⁻ x in ZNm ⁻¹' S, L_sh (ZNm x) B ∂J_tilt` = RHS!
        rw [show (∫⁻ z in S, K_ZN (sh z) B ∂J_tilt.map ZNm) =
              ∫⁻ x in ZNm ⁻¹' S, K_ZN (sh (ZNm x)) B ∂J_tilt from
            setLIntegral_map (f := fun z => K_ZN (sh z) B) hS
              ((Kernel.measurable_coe K_ZN hB).comp sh.measurable) hZNm_m,
          show (∫⁻ z in S, L_sh z B ∂J_tilt.map ZNm) = ∫⁻ x in ZNm ⁻¹' S, L_sh (ZNm x) B ∂J_tilt from
            setLIntegral_map (f := fun z => L_sh z B) hS (hL_sh_meas B hB) hZNm_m]
        let S' : Set (Curve × ℤ) := sh.symm ⁻¹' S
        have hS' : MeasurableSet S' := sh.symm.measurable hS
        have hLHS1 : ∫⁻ x in ZNm ⁻¹' S, K_ZN (sh (ZNm x)) B ∂J_tilt =
            ∫⁻ y in ZNm ⁻¹' S', K_ZN (ZNm y) B ∂J := by
          rw [← hShift]
          rw [show (∫⁻ y in ZNm ⁻¹' S', K_ZN (ZNm y) B ∂(J_tilt.map (shiftEquiv p U g))) =
              ∫⁻ x in (shiftEquiv p U g) ⁻¹' (ZNm ⁻¹' S'), K_ZN (ZNm (shiftEquiv p U g x)) B ∂J_tilt from
            setLIntegral_map (f := fun y => K_ZN (ZNm y) B) (hZNm_m hS')
              ((Kernel.measurable_coe K_ZN hB).comp hZNm_m) (shiftEquiv p U g).measurable]
          have hpre_ae : ((shiftEquiv p U g) ⁻¹' (ZNm ⁻¹' S') : Set (ExitPair U)) =ᵐ[J_tilt] ZNm ⁻¹' S := by
            filter_upwards [hZNm_sh] with x hx
            exact propext (show ZNm (shiftEquiv p U g x) ∈ S' ↔ ZNm x ∈ S by rw [hx]; simp [S'])
          rw [setLIntegral_congr hpre_ae]
          refine setLIntegral_congr_fun_ae (hZNm_m hS) ?_
          filter_upwards [hZNm_sh] with x hx _
          rw [hx]
        have hLHS2 : ∫⁻ y in ZNm ⁻¹' S', K_ZN (ZNm y) B ∂J =
            J_tilt {x | ZNm x ∈ S ∧ x.2 ∈ (fun h => h - regular U (p.r • g)) ⁻¹' B} := by
          rw [← hGiven_ZN.2.2.2.2 S' B hS' hB, ← hShift]
          have hcongr : ({y : ExitPair U | ZNm y ∈ S' ∧ y.2 ∈ B} : Set (ExitPair U)) =ᵐ[J_tilt.map (shiftEquiv p U g)]
              (shiftEquiv p U g).symm ⁻¹' {x : ExitPair U | ZNm x ∈ S ∧ x.2 ∈ (fun h => h - regular U (p.r • g)) ⁻¹' B} := by
            refine ae_map_equiv (shiftEquiv p U g) ?_
            filter_upwards [hZNm_sh] with x hx
            simp only [mem_setOf_eq, mem_preimage, (shiftEquiv p U g).symm_apply_apply]
            have hmem : ZNm (shiftEquiv p U g x) ∈ S' ↔ ZNm x ∈ S := by rw [hx]; simp [S']
            exact propext (and_congr hmem Iff.rfl)
          rw [measure_congr hcongr, Measure.map_apply (shiftEquiv p U g).measurable
            ((shiftEquiv p U g).symm.measurable
              (show MeasurableSet {x : ExitPair U | ZNm x ∈ S ∧ x.2 ∈ (fun h => h - regular U (p.r • g)) ⁻¹' B} from
                (hZNm_m hS).inter (measurable_snd (measurable_sub_fld _ hB))))]
          have hpre : (shiftEquiv p U g) ⁻¹' ((shiftEquiv p U g).symm ⁻¹'
              {x : ExitPair U | ZNm x ∈ S ∧ x.2 ∈ (fun h => h - regular U (p.r • g)) ⁻¹' B}) =
              {x : ExitPair U | ZNm x ∈ S ∧ x.2 ∈ (fun h => h - regular U (p.r • g)) ⁻¹' B} := by ext x; simp
          rw [hpre]
        let B' := (fun h : Fld U => h - regular U (p.r • g)) ⁻¹' B
        have hB' : MeasurableSet B' := measurable_sub_fld _ hB
        have hLHS3 : J_tilt {x | ZNm x ∈ S ∧ x.2 ∈ B'} =
            ∫⁻ x in ZNm ⁻¹' S, L_raw (ZNm x) B' ∂J := by
          have hset : {x : ExitPair U | ZNm x ∈ S ∧ x.2 ∈ B'} = (ZNm ⁻¹' S) ∩ (Prod.snd ⁻¹' B') := rfl
          rw [hset, show J_tilt = J.withDensity (fun x => ENNReal.ofReal (plateDensity m g p.r x.2)) from rfl,
            withDensity_apply _ ((hZNm_m hS).inter (measurable_snd hB')),
            ← lintegral_indicator ((hZNm_m hS).inter (measurable_snd hB'))]
          have hind : ((ZNm ⁻¹' S) ∩ (Prod.snd ⁻¹' B')).indicator
              (fun x : ExitPair U => ENNReal.ofReal (plateDensity m g p.r x.2)) =
              (fun x => (S ×ˢ (univ : Set (Fld U))).indicator
                (fun y : (Curve × ℤ) × Fld U => B'.indicator (fun h => ENNReal.ofReal (plateDensity m g p.r h)) y.2)
                (ZNm x, x.2)) := by
            funext x; by_cases hx : ZNm x ∈ S <;> by_cases hb : x.2 ∈ B' <;> simp [hx, hb]
          rw [hind]
          rw [show (∫⁻ x : ExitPair U, (S ×ˢ (univ : Set (Fld U))).indicator
                (fun y : (Curve × ℤ) × Fld U =>
                  B'.indicator (fun h => ENNReal.ofReal (plateDensity m g p.r h)) y.2) (ZNm x, x.2) ∂J) =
              ∫⁻ y, (S ×ˢ (univ : Set (Fld U))).indicator
                (fun y : (Curve × ℤ) × Fld U =>
                  B'.indicator (fun h => ENNReal.ofReal (plateDensity m g p.r h)) y.2) y
                ∂(J.map (fun x => (ZNm x, x.2))) from
            (lintegral_map (((hDens_m.indicator hB').comp measurable_snd).indicator
              (hS.prod MeasurableSet.univ)) (hZNm_m.prodMk measurable_snd)).symm,
            ← hcomp, lintegral_indicator (hS.prod MeasurableSet.univ)]
          rw [Measure.setLIntegral_compProd (f := fun y : (Curve × ℤ) × Fld U =>
              B'.indicator (fun h => ENNReal.ofReal (plateDensity m g p.r h)) y.2)
            ((hDens_m.indicator hB').comp measurable_snd) hS MeasurableSet.univ]
          simp only [Measure.restrict_univ]
          have h2 : ∫⁻ z in S, ∫⁻ h, B'.indicator (fun h => ENNReal.ofReal (plateDensity m g p.r h)) h ∂K_ZN z ∂(J.map ZNm) =
              ∫⁻ z in S, L_raw z B' ∂(J.map ZNm) := by
            refine setLIntegral_congr_fun hS fun z _ => ?_
            unfold L_raw; rw [withDensity_apply _ hB', lintegral_indicator hB']
          rw [h2]
          have hraw_m : Measurable (fun z => L_raw z B') := by
            have heq : (fun z => L_raw z B') = fun z =>
                ∫⁻ h, B'.indicator (fun h => ENNReal.ofReal (plateDensity m g p.r h)) h ∂K_ZN z := by
              funext z; unfold L_raw; rw [withDensity_apply _ hB', lintegral_indicator hB']
            rw [heq]
            exact Measurable.lintegral_kernel_prod_right' (κ := K_ZN)
              (f := fun q => B'.indicator (fun h => ENNReal.ofReal (plateDensity m g p.r h)) q.2)
              ((hDens_m.indicator hB').comp measurable_snd)
          exact setLIntegral_map (f := fun z => L_raw z B') hS hraw_m hZNm_m
        have hRHS1 : ∫⁻ x in ZNm ⁻¹' S, L_sh (ZNm x) B ∂J_tilt =
            ∫⁻ x in ZNm ⁻¹' S, L_raw (ZNm x) B' ∂J := by
          rw [show (∫⁻ x in ZNm ⁻¹' S, L_sh (ZNm x) B ∂J_tilt) =
              ∫⁻ x in ZNm ⁻¹' S, ENNReal.ofReal (plateDensity m g p.r x.2) * L_sh (ZNm x) B ∂J from
            setLIntegral_withDensity_eq_setLIntegral_mul _
              (hDens_m.comp measurable_snd) ((hL_sh_meas B hB).comp hZNm_m) (hZNm_m hS)]
          have h1 : ∫⁻ x in ZNm ⁻¹' S, ENNReal.ofReal (plateDensity m g p.r x.2) * L_sh (ZNm x) B ∂J =
              ∫⁻ y in S ×ˢ (univ : Set (Fld U)), ENNReal.ofReal (plateDensity m g p.r y.2) * L_sh y.1 B
                ∂(J.map (fun x => (ZNm x, x.2))) := by
            have hpre' : (fun x : ExitPair U => (ZNm x, x.2)) ⁻¹' (S ×ˢ (univ : Set (Fld U))) =
                ZNm ⁻¹' S := by ext x; simp
            refine Eq.symm ((setLIntegral_map (f := fun y : (Curve × ℤ) × Fld U =>
                ENNReal.ofReal (plateDensity m g p.r y.2) * L_sh y.1 B) (hS.prod MeasurableSet.univ)
              ((hDens_m.comp measurable_snd).mul ((hL_sh_meas B hB).comp measurable_fst))
              (hZNm_m.prodMk measurable_snd)).trans ?_)
            rw [hpre'] <;> rfl
          rw [h1, ← hcomp]
          rw [Measure.setLIntegral_compProd (f := fun y : (Curve × ℤ) × Fld U =>
              ENNReal.ofReal (plateDensity m g p.r y.2) * L_sh y.1 B)
            ((hDens_m.comp measurable_snd).mul ((hL_sh_meas B hB).comp measurable_fst)) hS MeasurableSet.univ]
          simp only [Measure.restrict_univ]
          have h2 : ∫⁻ z in S, ∫⁻ h, ENNReal.ofReal (plateDensity m g p.r h) * L_sh z B ∂K_ZN z ∂(J.map ZNm) =
              ∫⁻ z in S, W_kern z * L_sh z B ∂(J.map ZNm) := by
            refine setLIntegral_congr_fun hS fun z _ => ?_
            rw [lintegral_mul_const _ hDens_m]
            congr 1; unfold W_kern L_raw; rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
          rw [h2]
          rw [show (∫⁻ z in S, W_kern z * L_sh z B ∂J.map ZNm) =
              ∫⁻ x in ZNm ⁻¹' S, W_kern (ZNm x) * L_sh (ZNm x) B ∂J from
            setLIntegral_map (f := fun z => W_kern z * L_sh z B) hS
              (hW_meas.mul (hL_sh_meas B hB)) hZNm_m]
          refine setLIntegral_congr_fun_ae (hZNm_m hS) ?_
          filter_upwards [hL_eval] with x hx _
          unfold L_sh normalize
          rw [Measure.map_apply (measurable_sub_fld _) hB, Measure.smul_apply, smul_eq_mul,
            show L_raw (ZNm x) univ = W_kern (ZNm x) from rfl, ← mul_assoc,
            ENNReal.mul_inv_cancel hx.2.1 hx.2.2.1, one_mul]
        rw [hLHS1, hLHS2, hLHS3, hRHS1]
      have hae_map := ae_eq_of_forall_setLIntegral_eq_of_sigmaFinite
        ((Kernel.measurable_coe K_ZN hB).comp sh.measurable) (hL_sh_meas B hB)
        (fun S hS _ => hset S hS)
      exact hAC_jt.ae_le (ae_of_ae_map hZNm_m.aemeasurable hae_map)
    have hchar : ∀ c : CoordJ, ∀ᵐ x ∂J,
        (∫ T, cis (T (comb U c)) ∂K_ZN (sh (ZNm x))) = ∫ T, cis (T (comb U c)) ∂L_sh (ZNm x) := by
      intro c
      have hq : ∀ q : ℚ, ∀ᵐ x ∂J,
          K_ZN (sh (ZNm x)) ((fun T : Fld U => T (comb U c)) ⁻¹' Iic (q : ℝ)) =
            L_sh (ZNm x) ((fun T : Fld U => T (comb U c)) ⁻¹' Iic (q : ℝ)) :=
        fun q => hrect_B _ (measurableSet_Iic.preimage (measurable_distOn_apply (comb U c)))
      filter_upwards [ae_all_iff.2 hq, hL_eval] with x hx ⟨_, _, _, ν, hν, _, hLeq⟩
      letI := hν
      haveI : IsProbabilityMeasure (L_sh (ZNm x)) := hLeq ▸ inferInstance
      have hmap_eq : (K_ZN (sh (ZNm x))).map (fun T : Fld U => T (comb U c)) =
          (L_sh (ZNm x)).map (fun T : Fld U => T (comb U c)) := by
        refine ext_of_generate_finite (⋃ q : ℚ, {Iic (q : ℝ)})
          (BorelSpace.measurable_eq.trans Real.borel_eq_generateFrom_Iic_rat)
          Real.isPiSystem_Iic_rat (fun s hs => ?_) ?_
        · obtain ⟨q, hq'⟩ := mem_iUnion.1 hs
          rw [mem_singleton_iff] at hq'
          subst hq'
          rw [Measure.map_apply (measurable_distOn_apply (comb U c)) measurableSet_Iic,
            Measure.map_apply (measurable_distOn_apply (comb U c)) measurableSet_Iic]
          exact hx q
        · rw [Measure.map_apply (measurable_distOn_apply (comb U c)) MeasurableSet.univ,
            Measure.map_apply (measurable_distOn_apply (comb U c)) MeasurableSet.univ,
            preimage_univ, measure_univ, measure_univ]
      rw [← integral_map (measurable_distOn_apply _).aemeasurable N21_2.continuous_cis.aestronglyMeasurable,
        ← integral_map (measurable_distOn_apply _).aemeasurable N21_2.continuous_cis.aestronglyMeasurable,
        hmap_eq]
    filter_upwards [ae_all_iff.2 hchar, hL_eval] with x hx ⟨_, _, _, ν, hν, _, hLeq⟩
    letI := hν
    haveI : IsProbabilityMeasure (L_sh (ZNm x)) := hLeq ▸ inferInstance
    exact fld_measure_eq_of_comb_char hx
  -- Read off `m_fn (Zm x, Nm x - 1) = m_fn (Zm x, Nm x) - p.r • plateU U (Zm x).finiteTrace g` `J`-a.e.!
  have hMean_shift : ∀ᵐ x ∂J,
      m_fn (Zm x, Nm x - 1) = m_fn (Zm x, Nm x) - p.r • plateU U (Zm x).finiteTrace g := by
    -- Pull `hCond_ZN` back along `shiftEquiv p U g` so `K_ZN (sh (ZNm x))` has mean `m_fn (sh (ZNm x))`.
    have hCond_sh : ∀ᵐ x ∂J, ∃ ν' : Measure (Fld U), IsProbabilityMeasure ν' ∧
        IsZBGFFExtOn (win (points U \ (Zm x).finiteTrace)) U id ν' ∧
        K_ZN (sh (ZNm x)) = ν'.map (fun h => h + m_fn (sh (ZNm x))) := by
      have h1 : ∀ᵐ y ∂J, ∃ ν' : Measure (Fld U), IsProbabilityMeasure ν' ∧
          IsZBGFFExtOn (win (points U \ (Zm y).finiteTrace)) U id ν' ∧
          K_ZN (ZNm y) = ν'.map (fun h => h + m_fn (ZNm y)) := by
        filter_upwards [hCond_ZN, hZ_ae, hN_ae] with y ⟨ν', hν', hZ', hKeq⟩ hZ0 hN0
        refine ⟨ν', hν', by rwa [← hZ0], ?_⟩
        rw [hKeq]; congr 2; funext h; dsimp only [M, ZNm]; rw [hZ0, hN0]
      have h2 := ae_of_ae_map (shiftEquiv p U g).measurable.aemeasurable (hShift.symm ▸ h1)
      filter_upwards [hAC_jt.ae_le h2, hAC_jt.ae_le hZNm_sh] with x ⟨ν', hν', hZ', hKeq⟩ hsh
      have hZm_eq : Zm (shiftEquiv p U g x) = Zm x := congrArg Prod.fst hsh
      rw [hsh] at hKeq
      rw [hZm_eq] at hZ'
      exact ⟨ν', hν', hZ', hKeq⟩
    filter_upwards [hK_sh_eq, hL_eval, hCond_sh] with x hKeq ⟨_, _, _, ν, hν, hZν, hLeq⟩ ⟨ν', hν', hZν', hKeq'⟩
    letI := hν
    letI := hν'
    apply injective_pairJ U
    funext c
    change m_fn (Zm x, Nm x - 1) (comb U c) =
      (m_fn (Zm x, Nm x) - p.r • plateU U (Zm x).finiteTrace g) (comb U c)
    have hmean1 : ∫ h, h (comb U c) ∂K_ZN (sh (ZNm x)) = m_fn (sh (ZNm x)) (comb U c) := by
      rw [hKeq', integral_map (measurable_add_fld _).aemeasurable (measurable_distOn_apply _).aestronglyMeasurable]
      have hint : Integrable (fun h : Fld U => h (comb U c)) ν' :=
        (hZν'.gaussian.hasGaussianLaw_eval (comb U c)).integrable
      simp_rw [ContinuousLinearMap.add_apply]
      have hc0 : ∫ h : Fld U, h (comb U c) ∂ν' = 0 := hZν'.centered _
      rw [integral_add hint (integrable_const _), hc0, zero_add,
        integral_const, probReal_univ, one_smul]
    have hmean2 : ∫ h, h (comb U c) ∂L_sh (ZNm x) =
        (m_fn (ZNm x) - p.r • plateU U (Zm x).finiteTrace g) (comb U c) := by
      rw [hLeq, integral_map (measurable_add_fld _).aemeasurable (measurable_distOn_apply _).aestronglyMeasurable]
      have hint : Integrable (fun h : Fld U => h (comb U c)) ν :=
        (hZν.gaussian.hasGaussianLaw_eval (comb U c)).integrable
      simp_rw [ContinuousLinearMap.add_apply]
      have hc0 : ∫ h : Fld U, h (comb U c) ∂ν = 0 := hZν.centered _
      rw [integral_add hint (integrable_const _), hc0, zero_add,
        integral_const, probReal_univ, one_smul]
    change (m_fn (sh (ZNm x))) (comb U c) = _
    rw [← hmean1, hKeq, hmean2]
  -- Step 3: Disintegrate `(Zm, Nm)` via `ν_N := condDistrib Nm Zm J` and prove `ν_N z {k - 1} = ν_N z {k} * W_kern (z, k)`.
  let ν_N : Kernel Curve ℤ := condDistrib Nm Zm J
  have hGiven_N : Given J Zm Nm ν_N := given_condDistrib hZm_m.aemeasurable hNm_m.aemeasurable
  have hcomp_N := compProd_map_condDistrib hZm_m.aemeasurable hNm_m.aemeasurable (μ := J)
  have hRec_W : ∀ k : ℤ, ∀ᵐ z ∂J.map Zm, ν_N z {k - 1} = ν_N z {k} * W_kern (z, k) := by
    intro k
    refine ae_eq_of_forall_setLIntegral_eq_of_sigmaFinite
      (Kernel.measurable_coe ν_N (measurableSet_singleton (k - 1)))
      ((Kernel.measurable_coe ν_N (measurableSet_singleton k)).mul (hW_meas.comp (measurable_id.prodMk measurable_const)))
      (fun S hS _ => ?_)
    -- LHS = `J {y | Zm y ∈ S ∧ Nm y = k - 1}`
    have hLHS : ∫⁻ z in S, ν_N z {k - 1} ∂(J.map Zm) = J {y | Zm y ∈ S ∧ Nm y = k - 1} := by
      rw [setLIntegral_map hS (Kernel.measurable_coe ν_N (measurableSet_singleton (k - 1))) hZm_m,
        ← hGiven_N.2.2.2.2 S {k - 1} hS (measurableSet_singleton _)]
      rfl
    -- Rewrite LHS using `J = J_tilt.map (shiftEquiv p U g)`.
    have hLHS_tilt : J {y | Zm y ∈ S ∧ Nm y = k - 1} = J_tilt {x | Zm x ∈ S ∧ Nm x = k} := by
      rw [← hShift]
      have hcongr : ({y : ExitPair U | Zm y ∈ S ∧ Nm y = k - 1} : Set (ExitPair U)) =ᵐ[J_tilt.map (shiftEquiv p U g)]
          (shiftEquiv p U g).symm ⁻¹' {x : ExitPair U | Zm x ∈ S ∧ Nm x = k} := by
        refine ae_map_equiv (shiftEquiv p U g) ?_
        filter_upwards [hZNm_sh] with x hx
        simp only [mem_setOf_eq, mem_preimage, (shiftEquiv p U g).symm_apply_apply]
        have h1 : Zm (shiftEquiv p U g x) = Zm x := congrArg Prod.fst hx
        have h2 : Nm (shiftEquiv p U g x) = Nm x - 1 := congrArg Prod.snd hx
        rw [h1, h2]
        exact propext ⟨fun ⟨ha, hb⟩ => ⟨ha, by omega⟩, fun ⟨ha, hb⟩ => ⟨ha, by omega⟩⟩
      rw [measure_congr hcongr, Measure.map_apply (shiftEquiv p U g).measurable
        ((shiftEquiv p U g).symm.measurable
          (show MeasurableSet {x : ExitPair U | Zm x ∈ S ∧ Nm x = k} from
            (hZm_m hS).inter (hNm_m (measurableSet_singleton k))))]
      have hpre : (shiftEquiv p U g) ⁻¹' ((shiftEquiv p U g).symm ⁻¹' {x : ExitPair U | Zm x ∈ S ∧ Nm x = k}) =
          {x : ExitPair U | Zm x ∈ S ∧ Nm x = k} := by ext x; simp
      rw [hpre]
    -- Disintegrate `J_tilt {x | Zm x ∈ S ∧ Nm x = k}` over `ZNm`, then over `Zm`.
    have hcomp_ZN := compProd_map_condDistrib hZNm_m.aemeasurable measurable_snd.aemeasurable (μ := J)
    have hRHS1 : J_tilt {x | Zm x ∈ S ∧ Nm x = k} =
        ∫⁻ x in {x | Zm x ∈ S ∧ Nm x = k}, W_kern (ZNm x) ∂J := by
      let E : Set (Curve × ℤ) := S ×ˢ {k}
      have hE : MeasurableSet E := hS.prod (measurableSet_singleton k)
      have hpreE : ZNm ⁻¹' E = {x : ExitPair U | Zm x ∈ S ∧ Nm x = k} := rfl
      rw [← hpreE, show J_tilt = J.withDensity (fun x => ENNReal.ofReal (plateDensity m g p.r x.2)) from rfl,
        withDensity_apply _ (hZNm_m hE)]
      have h1 : ∫⁻ x in ZNm ⁻¹' E, ENNReal.ofReal (plateDensity m g p.r x.2) ∂J =
          ∫⁻ y in E ×ˢ (univ : Set (Fld U)), ENNReal.ofReal (plateDensity m g p.r y.2)
            ∂(J.map (fun x => (ZNm x, x.2))) := by
        have hpre' : (fun x : ExitPair U => (ZNm x, x.2)) ⁻¹' (E ×ˢ (univ : Set (Fld U))) =
            ZNm ⁻¹' E := by ext x; simp
        refine Eq.symm ((setLIntegral_map (f := fun y : (Curve × ℤ) × Fld U =>
            ENNReal.ofReal (plateDensity m g p.r y.2)) (hE.prod MeasurableSet.univ)
          (hDens_m.comp measurable_snd) (hZNm_m.prodMk measurable_snd)).trans ?_)
        rw [hpre'] <;> rfl
      rw [h1, ← hcomp_ZN]
      rw [Measure.setLIntegral_compProd (f := fun y : (Curve × ℤ) × Fld U =>
        ENNReal.ofReal (plateDensity m g p.r y.2)) (hDens_m.comp measurable_snd) hE MeasurableSet.univ]
      simp only [Measure.restrict_univ]
      have h2 : ∫⁻ z in E, ∫⁻ h, ENNReal.ofReal (plateDensity m g p.r h) ∂K_ZN z ∂(J.map ZNm) =
          ∫⁻ z in E, W_kern z ∂(J.map ZNm) := by
        refine setLIntegral_congr_fun hE fun z _ => ?_
        unfold W_kern L_raw; rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
      rw [h2]
      exact setLIntegral_map hE hW_meas hZNm_m
    have hRHS2 : ∫⁻ x in {x | Zm x ∈ S ∧ Nm x = k}, W_kern (ZNm x) ∂J =
        ∫⁻ z in S, ν_N z {k} * W_kern (z, k) ∂(J.map Zm) := by
      have h1 : ∫⁻ x in {x | Zm x ∈ S ∧ Nm x = k}, W_kern (ZNm x) ∂J =
          ∫⁻ y in S ×ˢ {k}, W_kern y ∂(J.map ZNm) := by
        rw [setLIntegral_map (hS.prod (measurableSet_singleton k)) hW_meas hZNm_m]; rfl
      rw [h1, ← hcomp_N, Measure.setLIntegral_compProd (f := W_kern) hW_meas hS (measurableSet_singleton k)]
      refine setLIntegral_congr_fun hS fun z _ => ?_
      rw [lintegral_singleton, mul_comm]
    rw [hLHS, hLHS_tilt, hRHS1, hRHS2]
  -- Step 4: Assemble `ν z := (ν_N z).map (fun k => (k, m_fn (z, k)))` and verify `BankLaw` a.e.!
  let ν_post : Curve → Measure (ℤ × Fld U) := fun z => (ν_N z).map (fun k => (k, m_fn (z, k)))
  have hGiven_post : Given J Z (fun x => (N x, M x)) ν_post := by
    have hmk : ∀ z : Curve, Measurable (fun k : ℤ => (k, m_fn (z, k))) := fun z =>
      measurable_id.prodMk (hm_fn_m.comp (measurable_const.prodMk measurable_id))
    have hν_m : Measurable ν_post := by
      apply Measure.measurable_of_measurable_coe
      intro C hC
      have heq : (fun z => ν_post z C) = fun z => ∫⁻ k, C.indicator (fun _ => 1) (k, m_fn (z, k)) ∂ν_N z := by
        funext z
        rw [show ν_post z = (ν_N z).map (fun k => (k, m_fn (z, k))) from rfl,
          Measure.map_apply (hmk z) hC, ← lintegral_indicator_one ((hmk z) hC)]
        rfl
      rw [heq]
      exact (((measurable_const.indicator hC).comp (measurable_snd.prodMk
          (hm_fn_m.comp (measurable_fst.prodMk measurable_snd))))).lintegral_kernel_prod_right'
    have hGiven_m : Given J Zm (fun x => (Nm x, m_fn (Zm x, Nm x))) ν_post := by
      refine ⟨hZm_m.aemeasurable, (hNm_m.prodMk (hm_fn_m.comp hZNm_m)).aemeasurable,
        hν_m.aemeasurable, ae_of_all _ fun z => (Measure.isProbabilityMeasure_map_iff (hmk z).aemeasurable).2 inferInstance,
        fun S B hS hB => ?_⟩
      let E : Set (Curve × ℤ) := {y | y.1 ∈ S ∧ (y.2, m_fn y) ∈ B}
      have hE : MeasurableSet E := (hS.preimage measurable_fst).inter
        ((measurable_snd.prodMk hm_fn_m) hB)
      have h1 : J {x | Zm x ∈ S ∧ (Nm x, m_fn (Zm x, Nm x)) ∈ B} = (J.map ZNm) E := by
        rw [Measure.map_apply hZNm_m hE]; rfl
      rw [h1, ← hcomp_N, Measure.compProd_apply hE]
      rw [show (∫⁻ x in Zm ⁻¹' S, (ν_post (Zm x)) B ∂J) = ∫⁻ z in S, ν_post z B ∂(J.map Zm) from
        (setLIntegral_map (f := fun z => ν_post z B) hS ((Measure.measurable_coe hB).comp hν_m) hZm_m).symm]
      rw [← lintegral_indicator hS]
      refine lintegral_congr fun z => ?_
      by_cases hz : z ∈ S
      · rw [indicator_of_mem hz]
        have hsec : Prod.mk z ⁻¹' E = (fun k : ℤ => (k, m_fn (z, k))) ⁻¹' B := by
          ext k; simp [E, hz]
        rw [hsec, Measure.map_apply (hmk z) hB]
      · rw [indicator_of_notMem hz]
        have hsec : Prod.mk z ⁻¹' E = ∅ := by ext k; simp [E, hz]
        rw [hsec, measure_empty]
    have hNM_ae : (fun x : ExitPair U => (N x, M x)) =ᵐ[J] fun x => (Nm x, m_fn (Zm x, Nm x)) := by
      filter_upwards [hZ_ae, hN_ae] with x h1 h2
      dsimp only [M]; rw [h1, h2]
    exact RMk.given_congr hGiven_m hZ_ae.symm hNM_ae.symm
  -- Step 4: Transfer `GoodCurve O`, `W_kern` formula, and `m_fn` shift to `J.map Zm` via Borel sets!
  have hGood_J : ∀ᵐ x ∂J, Zm x ∈ GoodCurve O := by
    filter_upwards [hJ.2.1, hτ_exit.2, hTrace, hZ_ae] with x hx hle hTr hZ0
    have hgeo := N30_1PastGeometry.geometricTo_mono hx.2.1.1 hle
    rw [← hZ0]
    have hraw := prefixTo_eq_ofRaw_of_geometricTo hgeo
    have hmc : matchCost (Z x).rep (prefixRaw x.1.η 0 (τ x.1) hgeo.2.2.1 hgeo.1) = 0 := by
      have : Curve.ofRaw (Z x).rep = Curve.ofRaw (prefixRaw x.1.η 0 (τ x.1) hgeo.2.2.1 hgeo.1) := by
        rw [N17_2Chart.ofRaw_rep, ← hraw]
      rw [← CurveBorel.dist_ofRaw, this, dist_self]
    have hstart : (Z x).rep 0 = pt 0 := by
      -- Matching cost zero preserves endpoint `0`: `e 0 = 0` for every `e : I ≃o I`.
      have h0 : ∀ k : ℕ, ∃ e : unitInterval ≃o unitInterval,
          CurveBorel.mc (Z x).rep (prefixRaw x.1.η 0 (τ x.1) hgeo.2.2.1 hgeo.1) e < 1 / ((k : ℝ) + 1) :=
        fun k => CurveBorel.exists_mc_lt (by rw [hmc]; positivity)
      letI : MetricSpace Sph := CurveBorel.sphMetric
      have hdist0 : dist ((Z x).rep 0) (pt 0) = 0 := by
        refine le_antisymm ?_ dist_nonneg
        refine le_of_forall_pos_le_add fun ε hε => ?_
        obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
        obtain ⟨e, he⟩ := h0 k
        have hle1 := (CurveBorel.dist_le_sdist _ _).trans
          ((CurveBorel.le_mc _ _ e 0).trans he.le)
        rw [N1_2.orderIso_zero e] at hle1
        have hp0 : prefixRaw x.1.η 0 (τ x.1) hgeo.2.2.1 hgeo.1 0 = pt 0 := by
          simp [prefixRaw, prefixParam]
        rw [hp0] at hle1
        linarith
      exact dist_eq_zero.1 hdist0
    have hsub : (Z x).trace ⊆ pt '' closure (points O) := by
      have hZx : Z x = x.1.prefixTo (τ x.1) := rfl
      rw [hZx, hraw, N15_3G1Cut.trace_ofRaw, range_prefixRaw]
      exact image_mono hTr.2.2.1
    have hnontriv : ∃ q : ℚ, ∃ hq : (q : ℝ) ∈ unitInterval, (Z x).rep ⟨q, hq⟩ ≠ pt 0 := by
      -- Since `x.1.trace (τ x.1)` contains a nonzero point `w` (by `capacity_le_log_radius`),
      -- `(Z x).rep` cannot be identically `pt 0`; by continuity it is nonzero at some rational `q ∈ [0, 1]`.
      have hnot_sub : ¬ x.1.trace (τ x.1) ⊆ Metric.closedBall (0 : ℂ) (Real.exp (τ x.1 - 1)) := by
        intro hs
        have hcap := N22_1.capacity_le_log_radius (Real.exp_pos _) hs (hgeo.2.2.2 (τ x.1) le_rfl).2.1.1
        rw [Real.log_exp] at hcap; linarith
      obtain ⟨w, hw_mem, hw_far⟩ := Set.not_subset.1 hnot_sub
      have hw_ne : w ≠ 0 := by
        intro h0; subst h0; simp [Metric.mem_closedBall] at hw_far
        linarith [Real.exp_pos (τ x.1 - 1)]
      have htr : (Z x).trace = range (Z x).rep :=
        (congrArg Curve.trace (N17_2Chart.ofRaw_rep (Z x))).symm.trans (N15_3G1Cut.trace_ofRaw _)
      have hw' : w ∈ (Z x).finiteTrace := by rw [hTr.1]; exact hw_mem
      obtain ⟨u, hu⟩ : pt w ∈ range (Z x).rep := by rw [← htr]; exact hw'
      have hune : (Z x).rep u ≠ pt 0 := fun h0 => hw_ne (OnePoint.coe_injective (hu.symm.trans h0))
      have hopen : IsOpen ((Z x).rep ⁻¹' {pt 0}ᶜ) :=
        isOpen_compl_singleton.preimage (Z x).rep.continuous
      obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hopen u hune
      have hlt : max 0 ((u : ℝ) - ε / 2) < min 1 ((u : ℝ) + ε / 2) := by
        simp only [lt_min_iff, max_lt_iff]
        exact ⟨⟨zero_lt_one, by linarith [u.2.2]⟩, ⟨by linarith [u.2.1], by linarith⟩⟩
      obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn hlt
      have hqI : (q : ℝ) ∈ unitInterval :=
        ⟨(le_max_left 0 _).trans hq1.le, hq2.le.trans (min_le_left 1 _)⟩
      refine ⟨q, hqI, hball ?_⟩
      change |(q : ℝ) - (u : ℝ)| < ε
      rw [abs_lt]
      have h1 := (le_max_right 0 ((u : ℝ) - ε / 2)).trans_lt hq1
      have h2 := hq2.trans_le (min_le_right 1 ((u : ℝ) + ε / 2))
      constructor <;> linarith
    exact ⟨hstart, hsub, hnontriv⟩
  have hGood_zm : ∀ᵐ z ∂J.map Zm, z ∈ GoodCurve O :=
    (ae_map_iff hZm_m.aemeasurable (measurableSet_goodCurve hO.2.2.1)).2 hGood_J
  -- Measurable version of `plateU` on `GoodCurve O`:
  obtain ⟨F_plateU, hF_plateU_m, hF_plateU_eq⟩ := measurable_plateU_curve_on hu.1 hg
  -- Define the Borel set `E_good ⊆ Curve × ℤ` encoding the exact weight & mean-shift formulas!
  let E_good : Set (Curve × ℤ) :=
    {y | W_kern y = ENNReal.ofReal (Real.exp (p.r * plateB m g (m_fn y) -
        p.r ^ 2 * plateQ U y.1.finiteTrace g / 2)) ∧
      m_fn (y.1, y.2 - 1) = m_fn y - p.r • F_plateU y.1}
  have hE_good_m : MeasurableSet E_good := by
    have hB_m : Measurable (fun y : Curve × ℤ => plateB m g (m_fn y)) :=
      (measurable_distOn_apply (asTest U (negLap g))).comp ((measurable_sub_fld _).comp hm_fn_m)
    have hQ_m : Measurable (fun y : Curve × ℤ => plateQ U y.1.finiteTrace g) :=
      (measurable_plateQ_curve hu.1 hg).comp measurable_fst
    have hRHS_W_m : Measurable (fun y : Curve × ℤ => ENNReal.ofReal (Real.exp
        (p.r * plateB m g (m_fn y) - p.r ^ 2 * plateQ U y.1.finiteTrace g / 2))) :=
      ENNReal.measurable_ofReal.comp (Real.continuous_exp.measurable.comp
        ((hB_m.const_mul p.r).sub ((hQ_m.const_mul (p.r ^ 2)).div_const 2)))
    have hLHS_M_m : Measurable (fun y : Curve × ℤ => m_fn (y.1, y.2 - 1)) :=
      hm_fn_m.comp (measurable_fst.prodMk (measurable_snd.sub measurable_const))
    have hRHS_M_m : Measurable (fun y : Curve × ℤ => m_fn y - p.r • F_plateU y.1) :=
      measurable_distOn_iff.2 fun φ => ((measurable_distOn_apply φ).comp hm_fn_m).sub
        (((measurable_distOn_apply φ).comp (hF_plateU_m.comp measurable_fst)).const_mul p.r)
    exact (measurableSet_eq_fun hW_meas hRHS_W_m).inter (measurableSet_fld_eq hLHS_M_m hRHS_M_m)
  have hE_good_J : ∀ᵐ x ∂J, ZNm x ∈ E_good := by
    filter_upwards [hL_eval, hMean_shift, hGood_J] with x hL hMs hG
    have hprops := goodCurve_capacity_props hu.1 hu.2.2.1 hg hG
    refine ⟨?_, ?_⟩
    · rw [hL.1, hprops.2.2.2.1]
    · rw [hF_plateU_eq (Zm x) hprops.1]
      exact hMs
  have hE_good_comp : ∀ᵐ z ∂J.map Zm, ∀ᵐ k ∂ν_N z, (z, k) ∈ E_good := by
    have h1 : ∀ᵐ y ∂(J.map Zm) ⊗ₘ ν_N, y ∈ E_good := by
      rw [hcomp_N]
      exact (ae_map_iff hZNm_m.aemeasurable hE_good_m).2 hE_good_J
    exact (Measure.ae_compProd_iff hE_good_m).1 h1
  -- Assemble `BankPosterior J τ (period k) m g`!
  refine ⟨M, hGG_M, ν_post, hGiven_post, ?_⟩
  have hmap_Z_eq : J.map Z = J.map Zm := Measure.map_congr hZ_ae
  rw [hmap_Z_eq]
  filter_upwards [hGood_zm, ae_all_iff.2 hRec_W, hE_good_comp] with z hGz hrec_z hEz
  have hprops := goodCurve_capacity_props hu.1 hu.2.2.1 hg hGz
  have hEz_pos : ∀ k : ℤ, 0 < ν_N z {k} → (z, k) ∈ E_good := by
    intro k hk_pos
    by_contra hnot
    have hsub : ({k} : Set ℤ) ⊆ {j : ℤ | (z, j) ∉ E_good} := by
      rintro j rfl; exact hnot
    have hzero : ν_N z {k} = 0 := measure_mono_null hsub (ae_iff.1 hEz)
    exact hk_pos.ne' hzero
  refine bankLaw_of_recurrence hr_pos hprops.2.2.1 hprops.2.2.2.1 rfl hprops.2.2.2.2 ?_ ?_
  · intro j
    rw [hrec_z j]
    rcases (zero_le : 0 ≤ ν_N z {j}).eq_or_lt with h0 | hpos
    · rw [← h0, zero_mul, zero_mul]
    · have hE := (hEz_pos j hpos).1
      rw [hE, hprops.2.2.2.1]
  · intro j hpos
    have hE := (hEz_pos j hpos).2
    rwa [hF_plateU_eq z hprops.1] at hE

theorem bankPosterior_of_exitUnique {k : ℝ} (hk : flowing k) {U V O : Window} {m g : ℂ → ℝ}
    (hu : properData U m) (hV : exitWindow V U) (hO : exitWindow O U)
    (hVO : insideCompactly V O) (hg : plateau (closure (points O)) U g 1)
    (hUniq : ExitUniquePremise (Seed.flow k 0 0) U m)
    {τ : PlaneRay → ℝ} (hτ : GeometricExit V (exitJoint (Seed.flow k 0 0) m V U) τ) :
    BankPosterior (exitJoint (Seed.flow k 0 0) m V U) τ (period k) m g := by
  rw [← flow_seed_r hk]
  exact bankPosterior_of_seed (flow_seed_good hk) (flow_seed_r_pos hk) hu hV hO hVO hg hUniq hτ

end IGBlueprint.Lib.N26_1