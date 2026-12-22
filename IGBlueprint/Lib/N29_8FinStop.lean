import IGBlueprint.Lib.N29_8FinObs

/-!
# Node 29.8: identities pass from rational ray times to clock times

`pass`: an identity of integrals over the events known at a rational time, on which the path is inside and
has not met a closed set, holds over the events known at a random clock time. The times used are the first
eligible rational times of finite grids.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N29_8Fin
open IGBlueprint IGBlueprint.Lib

variable {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω} {J : ℚ → MeasurableSpace Ω}
  {I : Ω → Set ℝ} {Z : Ω → ℝ → ℂ}

/-- An enumeration of the rational numbers. -/
def ratSeq : ℕ → ℚ := (exists_surjective_nat ℚ).choose
theorem ratSeq_surj : Function.Surjective ratSeq := (exists_surjective_nat ℚ).choose_spec

/-- The finite grids. -/
def grd (n : ℕ) : Finset ℚ := (Finset.range n).image ratSeq

theorem grd_mem (q : ℚ) : ∃ N, ∀ n ≥ N, q ∈ grd n := by
  obtain ⟨k, hk⟩ := ratSeq_surj q
  exact ⟨k + 1, fun n hn => Finset.mem_image.2 ⟨k, Finset.mem_range.2 (by omega), hk⟩⟩

/-- Rational times after the clock time `T` at which the path is inside. -/
def elig (I : Ω → Set ℝ) (Z : Ω → ℝ → ℂ) (T : Ω → ℝ≥0) (q : ℚ) : Set Ω :=
  pastT I Z T q ∩ {ω | ({ω | (q : ℝ) ∈ I ω}.indicator fun ω => Z ω q) ω ∈ H}

/-- `q` is the first eligible time of the grid. -/
def sel (I : Ω → Set ℝ) (Z : Ω → ℝ → ℂ) (T : Ω → ℝ≥0) (n : ℕ) (q : ℚ) : Set Ω :=
  elig I Z T q \ ⋃ q' ∈ (grd n).filter (· < q), elig I Z T q'

omit mΩ in
theorem elig_iff {T : Ω → ℝ≥0} {q : ℚ} {ω : Ω} :
    ω ∈ elig I Z T q ↔ (q : ℝ) ∈ I ω ∧ (T ω : ℝ) < ck (I ω) (Z ω) q ∧ Z ω q ∈ H := by
  unfold elig pastT
  simp only [mem_inter_iff, mem_ofPred_eq, and_assoc]
  refine and_congr_right fun h => and_congr_right fun _ => ?_
  rw [indicator_of_mem (show ω ∈ {ω | (q : ℝ) ∈ I ω} from h)]

/-- For large grids the first eligible time exists and is close to `T`. -/
theorem sel_ev (h : Obs P J I Z) (T : Ω → ℝ≥0) (ω : Ω) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∃ q ∈ grd n, ω ∈ sel I Z T n q ∧ ck (I ω) (Z ω) q < T ω + ε := by
  classical
  obtain ⟨q₀, h1, h2, h3, h4⟩ := ex_elig (h.run ω) (T ω) hε
  obtain ⟨N, hN⟩ := grd_mem q₀
  have he : ω ∈ elig I Z T q₀ := elig_iff.2 ⟨h1, h2, h4⟩
  filter_upwards [eventually_ge_atTop N] with n hn
  have hne : ((grd n).filter fun q => ω ∈ elig I Z T q).Nonempty :=
    ⟨q₀, by rw [Finset.mem_filter]; exact ⟨hN n hn, he⟩⟩
  obtain ⟨hq1, hq2⟩ := Finset.mem_filter.1 (Finset.min'_mem _ hne)
  have hq3 := Finset.min'_le ((grd n).filter fun q => ω ∈ elig I Z T q) q₀ (Finset.mem_filter.2 ⟨hN n hn, he⟩)
  refine ⟨_, hq1, ⟨hq2, fun hc => ?_⟩, ?_⟩
  · simp only [mem_iUnion] at hc
    obtain ⟨q', hq', hq''⟩ := hc
    obtain ⟨h5, h6⟩ := Finset.mem_filter.1 hq'
    exact absurd h6 (not_lt.2 (Finset.min'_le ((grd n).filter fun q => ω ∈ elig I Z T q) q' (Finset.mem_filter.2 ⟨h5, hq''⟩)))
  · exact ((ck_mono (h.run ω)).monotoneOn (elig_iff.1 hq2).1 h1 (by exact_mod_cast hq3)).trans_lt h3

omit mΩ in
theorem sel_unique {T : Ω → ℝ≥0} {n : ℕ} {q q' : ℚ} (hq : q ∈ grd n) (hq' : q' ∈ grd n) {ω : Ω}
    (h : ω ∈ sel I Z T n q) (h' : ω ∈ sel I Z T n q') : q = q' := by
  have key : ∀ {a b : ℚ}, a ∈ grd n → ω ∈ sel I Z T n a → ω ∈ sel I Z T n b → ¬ a < b := by
    intro a b ha h1 h2 hab
    exact h2.2 (mem_iUnion₂.2 ⟨a, Finset.mem_filter.2 ⟨ha, hab⟩, h1.1⟩)
  exact le_antisymm (not_lt.1 (key hq' h' h)) (not_lt.1 (key hq h h'))

/-- A random clock time whose comparison with the rational times is known. -/
def Stp (J : ℚ → MeasurableSpace Ω) (I : Ω → Set ℝ) (Z : Ω → ℝ → ℂ) (T : Ω → ℝ≥0) : Prop :=
  ∀ t, MeasurableSet[J t] (pastT I Z T t)

theorem elig_meas (h : Obs P J I Z) {T : Ω → ℝ≥0} (hT : Stp J I Z T) (q : ℚ) :
    MeasurableSet[J q] (elig I Z T q) :=
  @MeasurableSet.inter _ (J q) _ _ (hT q) (h.pos q QuantumZipper.isOpen_H.measurableSet)

theorem sel_meas (h : Obs P J I Z) {T : Ω → ℝ≥0} (hT : Stp J I Z T) (n : ℕ) (q : ℚ) :
    MeasurableSet[J q] (sel I Z T n q) := by
  refine @MeasurableSet.diff _ (J q) _ _ (elig_meas h hT q) ?_
  refine @Finset.measurableSet_biUnion _ _ (J q) _ _ fun q' hq' => ?_
  exact h.mono (Finset.mem_filter.1 hq').2.le _ (elig_meas h hT q')

/-- **Identities pass to clock times.** -/
theorem pass (h : Obs P J I Z) [IsFiniteMeasure P] {T : Ω → ℝ≥0} (hT : Stp J I Z T) {S : Set Ω}
    (hS : ∀ t, MeasurableSet[J t] (S ∩ pastT I Z T t)) {A : Ω → ℝ≥0 → Prop}
    (hA : ∀ t : ℚ, MeasurableSet[J t] {ω | (t : ℝ) ∈ I ω ∧ A ω (ck (I ω) (Z ω) t).toNNReal})
    {Y : Ω → ℂ} {R : Ω → ℝ≥0 → ℂ} {K : ℝ} (hYm : AEStronglyMeasurable Y P) (hYb : ∀ ω, ‖Y ω‖ ≤ K)
    (hRm : ∀ t : ℚ, AEStronglyMeasurable (fun ω => R ω (ck (I ω) (Z ω) t).toNNReal)
      (P.restrict {ω | (t : ℝ) ∈ I ω ∧ Z ω t ∈ H ∧ A ω (ck (I ω) (Z ω) t).toNNReal}))
    (hRb : ∀ ω s, A ω s → ‖R ω s‖ ≤ K)
    (hAc : ∀ ω ∈ S, ∀ᶠ s in 𝓝[>] T ω, A ω s)
    (hRc : ∀ ω ∈ S, Tendsto (R ω) (𝓝[>] T ω) (𝓝 (R ω (T ω))))
    (hid : ∀ (t : ℚ) (D : Set Ω), MeasurableSet[J t] D →
      (∀ ω ∈ D, (t : ℝ) ∈ I ω ∧ Z ω t ∈ H ∧ A ω (ck (I ω) (Z ω) t).toNNReal) →
        ∫ ω in D, Y ω ∂P = ∫ ω in D, R ω (ck (I ω) (Z ω) t).toNNReal ∂P) :
    ∫ ω in S, Y ω ∂P = ∫ ω in S, R ω (T ω) ∂P := by
  classical
  have hSm : MeasurableSet S := mem_of_past h hS
  set D : ℕ → ℚ → Set Ω := fun n q => (S ∩ pastT I Z T q) ∩ sel I Z T n q ∩
    {ω | (q : ℝ) ∈ I ω ∧ A ω (ck (I ω) (Z ω) q).toNNReal} with hD
  have hDm : ∀ n q, MeasurableSet[J q] (D n q) := fun n q =>
    @MeasurableSet.inter _ (J q) _ _ (@MeasurableSet.inter _ (J q) _ _ (hS q) (sel_meas h hT n q)) (hA q)
  have hDg : ∀ n q, ∀ ω ∈ D n q, (q : ℝ) ∈ I ω ∧ Z ω q ∈ H ∧ A ω (ck (I ω) (Z ω) q).toNNReal := fun n q ω hω =>
    ⟨hω.2.1, (elig_iff.1 hω.1.2.1).2.2, hω.2.2⟩
  have hDm' : ∀ n q, MeasurableSet (D n q) := fun n q => h.le q _ (hDm n q)
  -- the two sums
  set f : ℕ → Ω → ℂ := fun n ω => ∑ q ∈ grd n, (D n q).indicator Y ω with hf
  set g : ℕ → Ω → ℂ := fun n ω => ∑ q ∈ grd n, (D n q).indicator (fun ω => R ω (ck (I ω) (Z ω) q).toNNReal) ω with hg
  have hYi : Integrable Y P := Integrable.of_bound hYm K (ae_of_all _ hYb)
  have hRi : ∀ n q, Integrable ((D n q).indicator fun ω => R ω (ck (I ω) (Z ω) q).toNNReal) P := fun n q => by
    rw [integrable_indicator_iff (hDm' n q)]
    refine Integrable.of_bound ((hRm q).mono_measure (Measure.restrict_mono (hDg n q) le_rfl)) K ?_
    exact (ae_restrict_iff' (hDm' n q)).2 (ae_of_all _ fun ω hω => hRb _ _ (hDg n q ω hω).2.2)
  have heq : ∀ n, ∫ ω, f n ω ∂P = ∫ ω, g n ω ∂P := fun n => by
    rw [hf, hg]
    simp only []
    rw [integral_finsetSum _ fun q _ => hYi.indicator (hDm' n q), integral_finsetSum _ fun q _ => hRi n q]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [integral_indicator (hDm' n q), integral_indicator (hDm' n q)]
    exact hid q _ (hDm n q) (hDg n q)
  -- only one term
  have hone : ∀ n ω (F : ℚ → Ω → ℂ) (q : ℚ), q ∈ grd n → ω ∈ sel I Z T n q →
      ∑ q' ∈ grd n, (D n q').indicator (F q') ω = (D n q).indicator (F q) ω := fun n ω F q hq hω => by
    refine Finset.sum_eq_single q (fun q' hq' hne => ?_) fun hc => absurd hq hc
    exact indicator_of_notMem (fun hc => hne (sel_unique hq' hq hc.1.2 hω)) _
  have hzero : ∀ n ω (F : ℚ → Ω → ℂ), (∀ q ∈ grd n, ω ∉ sel I Z T n q) →
      ∑ q' ∈ grd n, (D n q').indicator (F q') ω = 0 := fun n ω F hn =>
    Finset.sum_eq_zero fun q' hq' => indicator_of_notMem (fun hc => hn q' hq' hc.1.2) _
  have hK : ∀ ω : Ω, 0 ≤ K := fun ω => (norm_nonneg _).trans (hYb ω)
  have hfb : ∀ n ω, ‖f n ω‖ ≤ K := fun n ω => by
    by_cases hn : ∃ q ∈ grd n, ω ∈ sel I Z T n q
    · obtain ⟨q, hq, hω⟩ := hn
      rw [hf]; simp only []
      rw [hone n ω (fun _ => Y) q hq hω]
      exact (norm_indicator_le_norm_self _ _).trans (hYb ω)
    · push Not at hn
      rw [hf]; simp only []
      rw [hzero n ω (fun _ => Y) hn, norm_zero]; exact hK ω
  have hgb : ∀ n ω, ‖g n ω‖ ≤ K := fun n ω => by
    by_cases hn : ∃ q ∈ grd n, ω ∈ sel I Z T n q
    · obtain ⟨q, hq, hω⟩ := hn
      rw [hg]; simp only []
      rw [hone n ω (fun q ω => R ω (ck (I ω) (Z ω) q).toNNReal) q hq hω]
      by_cases hd : ω ∈ D n q
      · rw [indicator_of_mem hd]; exact hRb _ _ (hDg n q ω hd).2.2
      · rw [indicator_of_notMem hd, norm_zero]; exact hK ω
    · push Not at hn
      rw [hg]; simp only []
      rw [hzero n ω (fun q ω => R ω (ck (I ω) (Z ω) q).toNNReal) hn, norm_zero]; exact hK ω
  -- the pointwise limits
  have hlim : ∀ ω, Tendsto (fun n => f n ω) atTop (𝓝 (S.indicator Y ω)) ∧
      Tendsto (fun n => g n ω) atTop (𝓝 (S.indicator (fun ω => R ω (T ω)) ω)) := fun ω => by
    by_cases hω : ω ∈ S
    swap
    · have h1 : ∀ n q, ω ∉ D n q := fun n q hc => hω hc.1.1.1
      rw [indicator_of_notMem hω, indicator_of_notMem hω]
      constructor
      · refine tendsto_const_nhds.congr fun n => ?_
        exact (Finset.sum_eq_zero fun q _ => indicator_of_notMem (h1 n q) _).symm
      · refine tendsto_const_nhds.congr fun n => ?_
        exact (Finset.sum_eq_zero fun q _ => indicator_of_notMem (h1 n q) _).symm
    rw [indicator_of_mem hω, indicator_of_mem hω]
    -- a neighbourhood of `T`
    have key : ∀ V ∈ 𝓝[>] T ω, ∀ᶠ n in atTop, ∃ q ∈ grd n, ω ∈ sel I Z T n q ∧ (ck (I ω) (Z ω) q).toNNReal ∈ V := by
      intro V hV
      obtain ⟨v, hv, hsub⟩ := (mem_nhdsGT_iff_exists_Ioo_subset' (lt_add_one (T ω))).1 hV
      have hv' : (0 : ℝ) < v - T ω := sub_pos.2 (by exact_mod_cast hv)
      filter_upwards [sel_ev h T ω hv'] with n hn
      obtain ⟨q, hq, hs, hc⟩ := hn
      have h1 := (elig_iff.1 hs.1).2.1
      refine ⟨q, hq, hs, hsub ⟨?_, ?_⟩⟩
      · rw [← NNReal.coe_lt_coe, Real.coe_toNNReal _ ((T ω).coe_nonneg.trans h1.le)]; exact h1
      · rw [← NNReal.coe_lt_coe, Real.coe_toNNReal _ ((T ω).coe_nonneg.trans h1.le)]; linarith
    have hin : ∀ {n q}, ω ∈ sel I Z T n q → A ω (ck (I ω) (Z ω) q).toNNReal → ω ∈ D n q := fun {n q} hs ha =>
      ⟨⟨⟨hω, hs.1.1⟩, hs⟩, hs.1.1.1, ha⟩
    constructor
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [key _ (hAc ω hω)] with n hn
      obtain ⟨q, hq, hs, ha⟩ := hn
      rw [hf]; simp only []
      rw [hone n ω (fun _ => Y) q hq hs, indicator_of_mem (hin hs ha)]
    · refine tendsto_def.2 fun V hV => ?_
      have h1 := (hRc ω hω).eventually hV
      filter_upwards [key _ ((hAc ω hω).and h1)] with n hn
      obtain ⟨q, hq, hs, ha, hV'⟩ := hn
      rw [mem_preimage, hg]; simp only []
      rw [hone n ω (fun q ω => R ω (ck (I ω) (Z ω) q).toNNReal) q hq hs, indicator_of_mem (hin hs ha)]
      exact hV'
  have L1 := tendsto_integral_of_dominated_convergence (μ := P) (fun _ => K)
    (fun n => (integrable_finsetSum _ fun q _ => hYi.indicator (hDm' n q)).aestronglyMeasurable)
    (integrable_const K) (fun n => ae_of_all _ (hfb n)) (ae_of_all _ fun ω => (hlim ω).1)
  have L2 := tendsto_integral_of_dominated_convergence (μ := P) (fun _ => K)
    (fun n => (integrable_finsetSum _ fun q _ => hRi n q).aestronglyMeasurable)
    (integrable_const K) (fun n => ae_of_all _ (hgb n)) (ae_of_all _ fun ω => (hlim ω).2)
  have := tendsto_nhds_unique (L1.congr heq) L2
  rwa [integral_indicator hSm, integral_indicator hSm] at this

end IGBlueprint.Lib.N29_8Fin
