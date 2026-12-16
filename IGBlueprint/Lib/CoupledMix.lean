import IGBlueprint.Lib.CoupledOn
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
import Mathlib.MeasureTheory.Function.Floor

/-!
# Couplings on a closed relation survive mixing

Answer `017-2`, §3: pairs of laws admitting a coupling carried by a closed relation are stable
under mixtures, with no measurable choice of the couplings.

* `coupledOn_of_tendsto`: the property passes to weak limits (Prokhorov compactness of the
  couplings, portmanteau for the open set `Eᶜ`).
* `coupledOn_bind`: mixtures. The mixing kernel is approximated by kernels with countably many
  values (cells where finitely many evaluations agree up to `1/k`), for which
  `coupledOn_bind_of_kernel` applies; these approximations converge weakly.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology ENNReal

namespace IGBlueprint.Lib.CoupledOn

open IGBlueprint

variable {X : Type} [MetricSpace X] [CompleteSpace X] [SecondCountableTopology X]
  [MeasurableSpace X] [BorelSpace X]

theorem tight_of_tendsto {α : ℕ → ProbabilityMeasure X} {μ : ProbabilityMeasure X}
    (hα : Tendsto α atTop (𝓝 μ)) :
    IsTightMeasureSet {((ρ : ProbabilityMeasure X) : Measure X) | ρ ∈ insert μ (range α)} := by
  apply isTightMeasureSet_of_isCompact_closure
  have hc := hα.isCompact_insert_range
  rwa [hc.isClosed.closure_eq]

/-- **Weak limits.** -/
theorem coupledOn_of_tendsto {E : Set (X × X)} (hE : IsClosed E)
    {α β : ℕ → ProbabilityMeasure X} {μ ν : ProbabilityMeasure X}
    (hα : Tendsto α atTop (𝓝 μ)) (hβ : Tendsto β atTop (𝓝 ν))
    (h : ∀ k, CoupledOn E (α k : Measure X) (β k)) : CoupledOn E (μ : Measure X) ν := by
  choose J hJ hJE using h
  have hJp : ∀ k, IsProbabilityMeasure (J k) := fun k => isProb_of_coupling (hJ k)
  let Jp : ℕ → ProbabilityMeasure (X × X) := fun k => ⟨J k, hJp k⟩
  have hfst : ∀ k, (Jp k).map Prod.fst = α k := fun k => Subtype.ext (hJ k).1
  have hsnd : ∀ k, (Jp k).map Prod.snd = β k := fun k => Subtype.ext (hJ k).2
  have tα := tight_of_tendsto hα
  have tβ := tight_of_tendsto hβ
  have tJ : IsTightMeasureSet
      {((ρ : ProbabilityMeasure (X × X)) : Measure (X × X)) | ρ ∈ range Jp} := by
    apply IsTightMeasureSet.prodMk
    · refine tα.subset ?_
      rintro _ ⟨_, ⟨_, ⟨k, rfl⟩, rfl⟩, rfl⟩
      exact ⟨α k, mem_insert_of_mem _ ⟨k, rfl⟩, (hJ k).1.symm⟩
    · refine tβ.subset ?_
      rintro _ ⟨_, ⟨_, ⟨k, rfl⟩, rfl⟩, rfl⟩
      exact ⟨β k, mem_insert_of_mem _ ⟨k, rfl⟩, (hJ k).2.symm⟩
  obtain ⟨L, -, φ, hφ, hL⟩ := (isCompact_closure_of_isTightMeasureSet tJ).tendsto_subseq
    (x := Jp) (fun k => subset_closure ⟨k, rfl⟩)
  have h1 : Tendsto (fun k => (Jp (φ k)).map Prod.fst) atTop (𝓝 (L.map Prod.fst)) :=
    ((ProbabilityMeasure.continuous_map continuous_fst).tendsto L).comp hL
  have h2 : Tendsto (fun k => (Jp (φ k)).map Prod.snd) atTop (𝓝 (L.map Prod.snd)) :=
    ((ProbabilityMeasure.continuous_map continuous_snd).tendsto L).comp hL
  have hm1 : L.map Prod.fst = μ := by
    refine tendsto_nhds_unique h1 ?_
    simp only [hfst]
    exact hα.comp hφ.tendsto_atTop
  have hm2 : L.map Prod.snd = ν := by
    refine tendsto_nhds_unique h2 ?_
    simp only [hsnd]
    exact hβ.comp hφ.tendsto_atTop
  refine ⟨L, ⟨?_, ?_⟩, ?_⟩
  · have e := congrArg (fun ρ : ProbabilityMeasure X => (ρ : Measure X)) hm1
    simpa using e
  · have e := congrArg (fun ρ : ProbabilityMeasure X => (ρ : Measure X)) hm2
    simpa using e
  · have hle := ProbabilityMeasure.le_liminf_measure_open_of_tendsto hL hE.isOpen_compl
    have h0 : ∀ i, (((Jp ∘ φ) i : ProbabilityMeasure (X × X)) : Measure (X × X)) Eᶜ = 0 :=
      fun i => hJE (φ i)
    simp only [h0, liminf_const] at hle
    exact nonpos_iff_eq_zero.mp hle

/-- Equal floors of `k a` and `k b` give `a ≤ b + 1/k`. -/
theorem le_add_of_floor_eq {k : ℕ} (hk : 0 < k) {a b : ℝ} (hb : 0 ≤ b)
    (h : ⌊(k : ℝ) * a⌋₊ = ⌊(k : ℝ) * b⌋₊) : a ≤ b + 1 / k := by
  have hk' : (0 : ℝ) < k := Nat.cast_pos.2 hk
  have h1 := Nat.lt_floor_add_one ((k : ℝ) * a)
  have h2 := Nat.floor_le (mul_nonneg hk'.le hb)
  rw [h] at h1
  have h3 : (k : ℝ) * a < k * (b + 1 / k) := by
    rw [mul_add, mul_one_div_cancel hk'.ne']; linarith
  exact (lt_of_mul_lt_mul_left h3 hk'.le).le

theorem measure_le_add_of_floor_eq {k : ℕ} (hk : 0 < k) {ρ σ : Measure X} [IsFiniteMeasure ρ]
    [IsFiniteMeasure σ] {V : Set X}
    (h : ⌊(k : ℝ) * (ρ V).toReal⌋₊ = ⌊(k : ℝ) * (σ V).toReal⌋₊) :
    ρ V ≤ σ V + ENNReal.ofReal (1 / k) := by
  have hle := le_add_of_floor_eq hk ENNReal.toReal_nonneg h
  rw [← ENNReal.ofReal_toReal (measure_ne_top ρ V), ← ENNReal.ofReal_toReal (measure_ne_top σ V),
    ← ENNReal.ofReal_add ENNReal.toReal_nonneg (by positivity)]
  exact ENNReal.ofReal_le_ofReal hle

/-- A countable family of open sets in which every open set is an increasing union. -/
theorem exists_open_family :
    ∃ V : ℕ → Set X, (∀ j, IsOpen (V j)) ∧ ∀ G : Set X, IsOpen G →
      ∃ s : ℕ → ℕ, Monotone (fun N => V (s N)) ∧ (∀ N, V (s N) ⊆ G) ∧ ⋃ N, V (s N) = G := by
  classical
  obtain ⟨b, hbc, -, hb⟩ := TopologicalSpace.exists_countable_basis X
  obtain ⟨f, hf⟩ := (hbc.insert ∅).exists_eq_range (insert_nonempty _ _)
  have hfo : ∀ i, IsOpen (f i) := by
    intro i
    have hi : f i ∈ insert ∅ b := hf ▸ mem_range_self i
    rcases hi with hi | hi
    · rw [hi]; exact isOpen_empty
    · exact hb.isOpen hi
  let C : Finset ℕ → Set X := fun s => ⋃ i ∈ s, f i
  obtain ⟨V, hV⟩ := (countable_range C).exists_eq_range ⟨C ∅, mem_range_self _⟩
  have hVC : ∀ s, ∃ j, V j = C s := fun s => by
    have : C s ∈ range V := hV ▸ mem_range_self s
    exact this
  refine ⟨V, fun j => ?_, fun G hG => ?_⟩
  · have : V j ∈ range C := hV.symm ▸ mem_range_self j
    obtain ⟨s, hs⟩ := this
    rw [← hs]
    exact isOpen_biUnion fun i _ => hfo i
  · let T : ℕ → Finset ℕ := fun N => (Finset.range N).filter (fun i => f i ⊆ G)
    choose s hs using fun N => hVC (T N)
    refine ⟨s, fun N N' hNN' => ?_, fun N => ?_, ?_⟩
    · show V (s N) ⊆ V (s N')
      rw [hs, hs]
      refine iUnion₂_subset fun i hi => ?_
      have hi' : i ∈ T N' := by
        simp only [Finset.mem_filter, Finset.mem_range, T] at hi ⊢
        exact ⟨lt_of_lt_of_le hi.1 hNN', hi.2⟩
      exact fun x hx => mem_iUnion₂.2 ⟨i, hi', hx⟩
    · rw [hs]
      refine iUnion₂_subset fun i hi => ?_
      simp only [Finset.mem_filter, T] at hi
      exact hi.2
    · refine Subset.antisymm (iUnion_subset fun N => ?_) fun x hx => ?_
      · rw [hs]
        refine iUnion₂_subset fun i hi => ?_
        simp only [Finset.mem_filter, T] at hi
        exact hi.2
      · obtain ⟨U, hU, hxU, hUG⟩ := hb.exists_subset_of_mem_open hx hG
        have hUf : U ∈ range f := hf ▸ mem_insert_of_mem _ hU
        obtain ⟨i, rfl⟩ := hUf
        refine mem_iUnion.2 ⟨i + 1, ?_⟩
        rw [hs]
        refine mem_iUnion₂.2 ⟨i, ?_, hxU⟩
        simp only [Finset.mem_filter, Finset.mem_range, T]
        exact ⟨Nat.lt_succ_self i, hUG⟩

theorem isProb_bind {Λ : Type} [MeasurableSpace Λ] (m : Measure Λ) [IsProbabilityMeasure m]
    (κ : Λ → Measure X) (h : Measurable κ) (hp : ∀ᵐ l ∂m, IsProbabilityMeasure (κ l)) :
    IsProbabilityMeasure (m.bind κ) := by
  constructor
  rw [Measure.bind_apply MeasurableSet.univ h.aemeasurable]
  have e : ∫⁻ l, κ l univ ∂m = ∫⁻ _, (1 : ℝ≥0∞) ∂m :=
    lintegral_congr_ae (hp.mono fun l hl => @measure_univ _ _ (κ l) hl)
  rw [e]
  simp

/-- Kernels agreeing with `κ` on the first `k` sets `V j` up to `1/k` converge weakly after
mixing. -/
theorem tendsto_of_floor {Λ : Type} [MeasurableSpace Λ] (m : Measure Λ) [IsProbabilityMeasure m]
    {V : ℕ → Set X} (hVo : ∀ j, IsOpen (V j))
    (hVG : ∀ G : Set X, IsOpen G →
      ∃ s : ℕ → ℕ, Monotone (fun N => V (s N)) ∧ (∀ N, V (s N) ⊆ G) ∧ ⋃ N, V (s N) = G)
    (κ : Λ → Measure X) (hκ : Measurable κ) (c : ℕ → Λ → Λ) (hc : ∀ k, Measurable (c k))
    (hp : ∀ k, ∀ᵐ l ∂m, IsProbabilityMeasure (κ l) ∧ IsProbabilityMeasure (κ (c k l)) ∧
      ∀ j : Fin k, ⌊(k : ℝ) * (κ (c k l) (V j)).toReal⌋₊ = ⌊(k : ℝ) * (κ l (V j)).toReal⌋₊)
    (α : ℕ → ProbabilityMeasure X) (μ : ProbabilityMeasure X)
    (hα : ∀ k, (α k : Measure X) = m.bind (fun l => κ (c k l)))
    (hμ : (μ : Measure X) = m.bind κ) :
    Tendsto α atTop (𝓝 μ) := by
  have hj : ∀ j, (μ : Measure X) (V j) ≤ atTop.liminf (fun k => (α k : Measure X) (V j)) := by
    intro j
    have hg : Tendsto (fun k : ℕ => ENNReal.ofReal (1 / k)) atTop (𝓝 0) := by
      simpa using ENNReal.tendsto_ofReal tendsto_one_div_atTop_nhds_zero_nat
    rw [← ENNReal.liminf_add_of_right_tendsto_zero hg]
    refine le_liminf_of_le (by isBoundedDefault) ?_
    filter_upwards [eventually_gt_atTop j] with k hk
    have hk0 : 0 < k := by omega
    show (μ : Measure X) (V j) ≤ (α k : Measure X) (V j) + ENNReal.ofReal (1 / k)
    rw [hμ, hα k, Measure.bind_apply (hVo j).measurableSet hκ.aemeasurable,
      Measure.bind_apply (f := fun l => κ (c k l)) (hVo j).measurableSet
        (hκ.comp (hc k)).aemeasurable]
    calc ∫⁻ l, κ l (V j) ∂m ≤ ∫⁻ l, (κ (c k l) (V j) + ENNReal.ofReal (1 / k)) ∂m := by
          refine lintegral_mono_ae ?_
          filter_upwards [hp k] with l hl
          haveI := hl.1
          haveI := hl.2.1
          exact measure_le_add_of_floor_eq hk0 (hl.2.2 ⟨j, hk⟩).symm
      _ = (∫⁻ l, κ (c k l) (V j) ∂m) + ENNReal.ofReal (1 / k) := by
          rw [lintegral_add_right _ measurable_const, lintegral_const, measure_univ, mul_one]
  refine tendsto_of_forall_isOpen_le_liminf' fun G hG => ?_
  obtain ⟨s, hmono, hsub, hU⟩ := hVG G hG
  have e := hmono.measure_iUnion (μ := (μ : Measure X))
  simp only [hU] at e
  rw [e]
  exact iSup_le fun N => (hj (s N)).trans
    (liminf_le_liminf (Eventually.of_forall fun k => measure_mono (hsub N)))

/-- **Mixtures.** No measurable choice of the couplings is needed. -/
theorem coupledOn_bind {Λ : Type} [MeasurableSpace Λ] {E : Set (X × X)} (hE : IsClosed E)
    (m : Measure Λ) [IsProbabilityMeasure m] (κ₁ κ₂ : Λ → Measure X)
    (h₁ : Measurable κ₁) (h₂ : Measurable κ₂)
    (hp : ∀ᵐ l ∂m, IsProbabilityMeasure (κ₁ l) ∧ IsProbabilityMeasure (κ₂ l))
    (hc : ∀ᵐ l ∂m, CoupledOn E (κ₁ l) (κ₂ l)) :
    CoupledOn E (m.bind κ₁) (m.bind κ₂) := by
  classical
  let Good : Λ → Prop := fun l => (IsProbabilityMeasure (κ₁ l) ∧ IsProbabilityMeasure (κ₂ l)) ∧
    CoupledOn E (κ₁ l) (κ₂ l)
  have hG : ∀ᵐ l ∂m, Good l := hp.and hc
  obtain ⟨l₀, -⟩ := hG.exists
  obtain ⟨V, hVo, hVG⟩ := exists_open_family (X := X)
  -- the cell of `l` at level `k`
  let v : (k : ℕ) → Λ → (Fin k → ℕ × ℕ) := fun k l j =>
    (⌊(k : ℝ) * (κ₁ l (V j)).toReal⌋₊, ⌊(k : ℝ) * (κ₂ l (V j)).toReal⌋₊)
  have hv : ∀ k, Measurable (v k) := fun k => measurable_pi_iff.2 fun j =>
    Measurable.prodMk
      (((Measure.measurable_coe (hVo j).measurableSet).comp h₁).ennreal_toReal.const_mul _).nat_floor
      (((Measure.measurable_coe (hVo j).measurableSet).comp h₂).ennreal_toReal.const_mul _).nat_floor
  -- a good representative of each cell
  let sel : (k : ℕ) → (Fin k → ℕ × ℕ) → Λ := fun k w =>
    if h : ∃ l, Good l ∧ v k l = w then h.choose else l₀
  have hsel : ∀ k l, Good l → Good (sel k (v k l)) ∧ v k (sel k (v k l)) = v k l := by
    intro k l hl
    have h : ∃ l', Good l' ∧ v k l' = v k l := ⟨l, hl, rfl⟩
    have e : sel k (v k l) = h.choose := dif_pos h
    rw [e]
    exact h.choose_spec
  let c : ℕ → Λ → Λ := fun k l => sel k (v k l)
  have hc' : ∀ k, Measurable (c k) := fun k => (measurable_of_countable (sel k)).comp (hv k)
  have hcG : ∀ k, ∀ᵐ l ∂m, Good l ∧ Good (c k l) ∧ v k (c k l) = v k l :=
    fun k => hG.mono fun l hl => ⟨hl, hsel k l hl⟩
  -- couplings along the countably valued kernels
  let Jg : Λ → Measure (X × X) := fun l =>
    if h : CoupledOn E (κ₁ l) (κ₂ l) then h.choose else 0
  have hk : ∀ k, CoupledOn E (m.bind fun l => κ₁ (c k l)) (m.bind fun l => κ₂ (c k l)) := by
    intro k
    refine coupledOn_bind_of_kernel hE.measurableSet m _ _ (h₁.comp (hc' k)) (h₂.comp (hc' k))
      (fun l => Jg (c k l)) ((measurable_of_countable (fun w => Jg (sel k w))).comp (hv k)) ?_
    filter_upwards [hcG k] with l hl
    have e : Jg (c k l) = hl.2.1.2.choose := dif_pos hl.2.1.2
    rw [e]
    exact hl.2.1.2.choose_spec
  -- weak convergence
  let α : ℕ → ProbabilityMeasure X := fun k => ⟨m.bind fun l => κ₁ (c k l),
    isProb_bind m _ (h₁.comp (hc' k)) ((hcG k).mono fun l hl => hl.2.1.1.1)⟩
  let β : ℕ → ProbabilityMeasure X := fun k => ⟨m.bind fun l => κ₂ (c k l),
    isProb_bind m _ (h₂.comp (hc' k)) ((hcG k).mono fun l hl => hl.2.1.1.2)⟩
  let μ : ProbabilityMeasure X := ⟨m.bind κ₁, isProb_bind m _ h₁ (hG.mono fun l hl => hl.1.1)⟩
  let ν : ProbabilityMeasure X := ⟨m.bind κ₂, isProb_bind m _ h₂ (hG.mono fun l hl => hl.1.2)⟩
  have hα : Tendsto α atTop (𝓝 μ) :=
    tendsto_of_floor m hVo hVG κ₁ h₁ c hc'
      (fun k => (hcG k).mono fun l hl => ⟨hl.1.1.1, hl.2.1.1.1,
        fun j => congrArg Prod.fst (congrFun hl.2.2 j)⟩) α μ (fun _ => rfl) rfl
  have hβ : Tendsto β atTop (𝓝 ν) :=
    tendsto_of_floor m hVo hVG κ₂ h₂ c hc'
      (fun k => (hcG k).mono fun l hl => ⟨hl.1.1.2, hl.2.1.1.2,
        fun j => congrArg Prod.snd (congrFun hl.2.2 j)⟩) β ν (fun _ => rfl) rfl
  exact coupledOn_of_tendsto hE hα hβ hk

end IGBlueprint.Lib.CoupledOn
