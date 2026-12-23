import IGBlueprint.Lib.N21_1DiskGaussCov
import LQGMetric.Field.StandardBorelRange

/-!
# Node 21.1, Fact 2: distributions with a uniform local bound

* `polar n k`: distributions of order `k` with constant `k` on the `n`th compact set.
  These sets are Borel, closed under midpoints, increasing in `k`, and cover everything.
* `exists_continuous_path`: a family of distributions on a dense set of times, which is uniformly in
  a polar set for each compact set, and whose values on the generating tests extend
  continuously to all times, extends to a path of distributions which is continuous on every test.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory TopologicalSpace
open scoped NNReal ENNReal Distributions

namespace IGBlueprint.Lib.N21_1MeanPath

open LQGMetric
open IGBlueprint.Lib.N21_1Pair

/-- The norm of order `k` on tests supported in the `n`th compact set. -/
abbrev sn (n k : ℕ) := ContDiffMapSupportedIn.supSeminorm ℝ ℂ ℝ ⊤ (exhaustK dWin n) k

theorem continuous_sn (n k : ℕ) : Continuous (sn n k) :=
  (ContDiffMapSupportedIn.withSeminorms' ℝ ℂ ℝ ⊤ (exhaustK dWin n)).continuous_seminorm k

/-- Distributions of order `k` with constant `k` on the `n`th compact set. -/
def polar (n k : ℕ) : Set DiskField := {h | ∀ ψ, |h (iotaK dWin n ψ)| ≤ k * sn n k ψ}

theorem polar_mono (n : ℕ) : Monotone (polar n) := by
  intro i j hij h hh ψ
  refine (hh ψ).trans ?_
  have h1 : sn n i ψ ≤ sn n j ψ := supSeminorm_mono _ hij ψ
  exact mul_le_mul (by exact_mod_cast hij) h1 (apply_nonneg _ _) (Nat.cast_nonneg _)

theorem polar_midpoint {n k : ℕ} {g h : DiskField} (hg : g ∈ polar n k) (hh : h ∈ polar n k) :
    (1/2 : ℝ) • (g + h) ∈ polar n k := by
  intro ψ
  change |(1/2 : ℝ) * (g (iotaK dWin n ψ) + h (iotaK dWin n ψ))| ≤ _
  have h1 := abs_add_le (g (iotaK dWin n ψ)) (h (iotaK dWin n ψ))
  rw [abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 1/2)]
  linarith [hg ψ, hh ψ]

theorem exists_mem_polar (n : ℕ) (h : DiskField) : ∃ k, h ∈ polar n k := by
  let L : 𝓓^{⊤}_{exhaustK dWin n}(ℂ, ℝ) →L[ℝ] ℝ := (h : DiskTest →L[ℝ] ℝ).comp (iotaK dWin n)
  let q : Seminorm ℝ 𝓓^{⊤}_{exhaustK dWin n}(ℂ, ℝ) := (normSeminorm ℝ ℝ).comp L.toLinearMap
  have hq : Continuous q := continuous_norm.comp L.continuous
  obtain ⟨s, C, -, hC⟩ := Seminorm.bound_of_continuous
    (ContDiffMapSupportedIn.withSeminorms' ℝ ℂ ℝ ⊤ (exhaustK dWin n)) q hq
  refine ⟨max (s.sup id) ⌈(C : ℝ)⌉₊, fun ψ => ?_⟩
  have h2 : q ψ ≤ C * (s.sup (ContDiffMapSupportedIn.supSeminorm ℝ ℂ ℝ ⊤ (exhaustK dWin n))) ψ :=
    hC ψ
  have h3 : (s.sup (ContDiffMapSupportedIn.supSeminorm ℝ ℂ ℝ ⊤ (exhaustK dWin n))) ψ ≤
      sn n (max (s.sup id) ⌈(C : ℝ)⌉₊) ψ :=
    (Finset.sup_le fun i hi => supSeminorm_mono _
      ((Finset.le_sup (f := id) hi).trans (le_max_left _ _))) ψ
  have h4 : (C : ℝ) ≤ (max (s.sup id) ⌈(C : ℝ)⌉₊ : ℕ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast le_max_right _ _)
  exact h2.trans (mul_le_mul h4 h3 (apply_nonneg _ _) (Nat.cast_nonneg _))

theorem measurableSet_polar (n k : ℕ) : MeasurableSet (polar n k) := by
  have he : polar n k = ⋂ j : ℕ, {h : DiskField |
      |h (iotaK dWin n (denseSeqK dWin n j))| ≤ k * sn n k (denseSeqK dWin n j)} := by
    ext h
    simp only [mem_iInter]
    refine ⟨fun hh j => hh _, fun hh ψ => ?_⟩
    have hcl : IsClosed {χ : 𝓓^{⊤}_{exhaustK dWin n}(ℂ, ℝ) |
        |h (iotaK dWin n χ)| ≤ k * sn n k χ} :=
      isClosed_le ((map_continuous h).comp (iotaK dWin n).continuous).abs
        (continuous_const.mul (continuous_sn n k))
    have hr : range (denseSeqK dWin n) ⊆ {χ : 𝓓^{⊤}_{exhaustK dWin n}(ℂ, ℝ) |
        |h (iotaK dWin n χ)| ≤ k * sn n k χ} := by
      rintro _ ⟨j, rfl⟩
      exact hh j
    exact hcl.closure_subset (closure_mono hr (denseRange_denseSeqK dWin n ψ))
  rw [he]
  refine MeasurableSet.iInter fun j => ?_
  simpa only [Real.norm_eq_abs] using
    measurableSet_le ((measurable_distOn_apply (iotaK dWin n (denseSeqK dWin n j))).norm)
      measurable_const

/-- Every random distribution is in a polar set with probability close to one. -/
theorem tendsto_measure_polar {Ω : Type} [MeasurableSpace Ω] {Q : Measure Ω} [IsFiniteMeasure Q]
    {h : Ω → DiskField} (hh : Measurable h) (n : ℕ) :
    Tendsto (fun k => Q {ω | h ω ∉ polar n k}) atTop (𝓝 0) := by
  have h0 : ⋂ k, {ω | h ω ∉ polar n k} = ∅ := by
    ext ω
    simp only [mem_iInter, mem_ofPred_eq, mem_empty_iff_false, iff_false, not_forall, not_not]
    exact exists_mem_polar n (h ω)
  have ht := tendsto_measure_iInter_atTop (μ := Q) (s := fun k => {ω | h ω ∉ polar n k})
    (fun k => ((hh (measurableSet_polar n k)).compl).nullMeasurableSet)
    (fun i j hij ω hω hi => hω (polar_mono n hij hi)) ⟨0, measure_ne_top _ _⟩
  rwa [h0, measure_empty] at ht

theorem exists_iotaK (φ : DiskTest) : ∃ n ψ, iotaK dWin n ψ = φ := by
  obtain ⟨n, hn⟩ := exists_exhaustK_superset dWin φ.hasCompactSupport.isCompact φ.tsupport_subset
  exact ⟨n, mkT dWin φ hn, by ext; rfl⟩

theorem iotaK_denseSeqK (n j : ℕ) : iotaK dWin n (denseSeqK dWin n j) = diskGen (Nat.pair n j) := by
  unfold diskGen distGen
  rw [Nat.unpair_pair]
  rfl

/-- A linear functional which is bounded by one norm on each compact set is a distribution. -/
theorem exists_field_of_bound (F : DiskTest → ℝ) (hadd : ∀ φ ψ, F (φ + ψ) = F φ + F ψ)
    (hsmul : ∀ (c : ℝ) φ, F (c • φ) = c • F φ)
    (hb : ∀ n, ∃ k : ℕ, ∀ ψ, |F (iotaK dWin n ψ)| ≤ k * sn n k ψ) :
    ∃ h : DiskField, ∀ φ, h φ = F φ := by
  have hc (n : ℕ) : Continuous fun ψ => F (iotaK dWin n ψ) := by
    obtain ⟨k, hk⟩ := hb n
    let f : 𝓓^{⊤}_{exhaustK dWin n}(ℂ, ℝ) →+ ℝ :=
      AddMonoidHom.mk' (fun ψ => F (iotaK dWin n ψ)) fun a b => by rw [map_add, hadd]
    refine continuous_of_continuousAt_zero f ?_
    rw [ContinuousAt, map_zero]
    have h0 : Tendsto (fun ψ => k * sn n k ψ) (𝓝 0) (𝓝 0) := by
      have := ((continuous_sn n k).tendsto 0).const_mul (k : ℝ)
      simpa using this
    exact squeeze_zero_norm (fun ψ => by rw [Real.norm_eq_abs]; exact hk ψ) h0
  refine ⟨TestFunction.mkCLM ℝ F hadd hsmul fun K hK => ?_, fun φ => rfl⟩
  obtain ⟨n, hn⟩ := exists_exhaustK_superset dWin K.isCompact hK
  exact (hc n).comp (continuous_inclK hn)

/-- A family of distributions given at a dense set of times, uniformly bounded in one norm on each
compact set, whose values on the generating tests extend continuously to all times, extends to a
path of distributions which is continuous on every test. -/
theorem exists_continuous_path {T ι : Type} [TopologicalSpace T] {e : ι → T} (he : DenseRange e)
    (Y : ι → DiskField) (v : T → ℕ → ℝ) (hv : ∀ j, Continuous fun t => v t j)
    (hY : ∀ i j, Y i (diskGen j) = v (e i) j) (hp : ∀ n, ∃ k, ∀ i, Y i ∈ polar n k) :
    ∃ H : T → DiskField, (∀ t j, H t (diskGen j) = v t j) ∧ ∀ φ, Continuous fun t => H t φ := by
  have hne (t : T) : (comap e (𝓝 t)).NeBot := comap_neBot fun s hs => by
    obtain ⟨_, hs', i, rfl⟩ := mem_closure_iff_nhds.1 (he t) s hs
    exact ⟨i, hs'⟩
  let U (t : T) : Ultrafilter ι := @Ultrafilter.of ι (comap e (𝓝 t)) (hne t)
  have hU (t : T) : Tendsto e (U t) (𝓝 t) :=
    tendsto_comap.mono_left (@Ultrafilter.of_le ι (comap e (𝓝 t)) (hne t))
  have hlim (t : T) (φ : DiskTest) : ∃ x, Tendsto (fun i => Y i φ) (U t) (𝓝 x) := by
    obtain ⟨n, ψ, rfl⟩ := exists_iotaK φ
    obtain ⟨k, hk⟩ := hp n
    obtain ⟨x, -, hx⟩ := (isCompact_Icc (a := -(k * sn n k ψ)) (b := k * sn n k ψ)).ultrafilter_le_nhds'
      ((U t).map fun i => Y i (iotaK dWin n ψ))
      (Filter.Eventually.of_forall (f := (U t : Filter ι)) fun i => abs_le.1 (hk i ψ))
    exact ⟨x, hx⟩
  choose L hL using hlim
  have hadd (t : T) (φ ψ : DiskTest) : L t (φ + ψ) = L t φ + L t ψ :=
    tendsto_nhds_unique (hL t (φ + ψ)) (by simpa only [map_add] using (hL t φ).add (hL t ψ))
  have hsmul (t : T) (c : ℝ) (φ : DiskTest) : L t (c • φ) = c • L t φ :=
    tendsto_nhds_unique (hL t (c • φ)) (by simpa only [map_smul] using (hL t φ).const_smul c)
  have hb (n : ℕ) : ∃ k : ℕ, ∀ t ψ, |L t (iotaK dWin n ψ)| ≤ k * sn n k ψ := by
    obtain ⟨k, hk⟩ := hp n
    exact ⟨k, fun t ψ => le_of_tendsto (hL t _).abs (Eventually.of_forall fun i => hk i ψ)⟩
  choose H hH using fun t => exists_field_of_bound (L t) (hadd t) (hsmul t)
    fun n => (hb n).imp fun k hk => hk t
  have hgen (t : T) (j : ℕ) : L t (diskGen j) = v t j :=
    tendsto_nhds_unique (hL t _) (by simp only [hY]; exact ((hv j).tendsto t).comp (hU t))
  refine ⟨H, fun t j => (hH t _).trans (hgen t j), fun φ => ?_⟩
  simp only [hH]
  obtain ⟨n, ψ, rfl⟩ := exists_iotaK φ
  obtain ⟨k, hk⟩ := hb n
  obtain ⟨s, hs, hlim⟩ := mem_closure_iff_seq_limit.1 (denseRange_denseSeqK dWin n ψ)
  choose j hj using hs
  have h0 : Tendsto (fun i => k * sn n k (ψ - s i)) atTop (𝓝 0) := by
    have := ((continuous_sn n k).tendsto _).comp (hlim.const_sub ψ)
    simpa using this.const_mul (k : ℝ)
  have hu : TendstoUniformly (fun i t => L t (iotaK dWin n (s i)))
      (fun t => L t (iotaK dWin n ψ)) atTop := by
    rw [Metric.tendstoUniformly_iff]
    intro ε hε
    filter_upwards [h0.eventually (gt_mem_nhds hε)] with i hi t
    refine lt_of_le_of_lt ?_ hi
    have h1 : L t (iotaK dWin n ψ) = L t (iotaK dWin n (ψ - s i)) + L t (iotaK dWin n (s i)) := by
      rw [← hadd, ← map_add, sub_add_cancel]
    rw [Real.dist_eq, h1, add_sub_cancel_right]
    exact hk t _
  refine hu.continuous (Frequently.of_forall fun i => ?_)
  rw [← hj i, iotaK_denseSeqK]
  simpa only [hgen] using hv _

end IGBlueprint.Lib.N21_1MeanPath
