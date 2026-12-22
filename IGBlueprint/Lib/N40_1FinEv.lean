import IGBlueprint.Lib.N40_1FinTrick

/-!
# Node 40.1: from convergence in `L²` to almost sure convergence of functions of the histories
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N40_1Fin

open IGBlueprint IGBlueprint.Lib.N42_1Fin

variable {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

omit [IsProbabilityMeasure P] in
/-- One subsequence along which countably many bounded sequences converge almost surely. -/
theorem exists_common_subseq [IsFiniteMeasure P] {f : ℕ → ℕ → Ω → ℝ} (hm : ∀ i n, AEMeasurable (f i n) P) {C : ℝ}
    (hb : ∀ i n ω, |f i n ω| ≤ C)
    (h : ∀ i, Tendsto (fun n => ∫ ω, f i n ω ^ 2 ∂P) atTop (𝓝 0)) :
    ∃ ns : ℕ → ℕ, StrictMono ns ∧ ∀ᵐ ω ∂P, ∀ i, Tendsto (fun n => f i (ns n) ω) atTop (𝓝 0) := by
  have h1 : ∀ k : ℕ, ∀ᶠ n in atTop, ∀ i ∈ Finset.range (k + 1), ∫ ω, f i n ω ^ 2 ∂P < (1 / 2 : ℝ) ^ k :=
    fun k => (Finset.eventually_all _).2 fun i _ => (h i).eventually (gt_mem_nhds (by positivity))
  obtain ⟨ns, hns, h2⟩ := extraction_forall_of_eventually h1
  refine ⟨ns, hns, ae_all_iff.2 fun i => ?_⟩
  have hi : ∀ n, Integrable (fun ω => f i n ω ^ 2) P := fun n =>
    (integrable_const (C ^ 2)).mono' ((hm i n).pow_const 2).aestronglyMeasurable (ae_of_all _ fun ω => by
      rw [Real.norm_eq_abs, abs_pow]
      exact pow_le_pow_left₀ (abs_nonneg _) (hb i n ω) 2)
  have h3 : ∑' k, ∫⁻ ω, ENNReal.ofReal (f i (ns (k + i)) ω ^ 2) ∂P ≠ ⊤ := by
    have h4 : ∀ k, ∫⁻ ω, ENNReal.ofReal (f i (ns (k + i)) ω ^ 2) ∂P ≤ ENNReal.ofReal ((1 / 2 : ℝ) ^ k) :=
      fun k => by
        rw [← ofReal_integral_eq_lintegral_ofReal (hi _) (ae_of_all _ fun _ => sq_nonneg _)]
        refine ENNReal.ofReal_le_ofReal ((h2 (k + i) i (Finset.mem_range.2 (by omega))).le.trans ?_)
        exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_add_right _ _)
    refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum h4)
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity)
      (summable_geometric_of_lt_one (by norm_num) (by norm_num))]
    exact ENNReal.ofReal_ne_top
  have hm' : ∀ k, AEMeasurable (fun ω => ENNReal.ofReal (f i (ns (k + i)) ω ^ 2)) P := fun k =>
    ENNReal.measurable_ofReal.comp_aemeasurable ((hm i _).pow_const 2)
  rw [← lintegral_tsum hm'] at h3
  filter_upwards [ae_lt_top' (AEMeasurable.tsum hm') h3] with ω hω
  have h5 := ENNReal.tendsto_cofinite_zero_of_tsum_ne_top hω.ne
  rw [Nat.cofinite_eq_atTop] at h5
  have h6 : Tendsto (fun k => f i (ns (k + i)) ω ^ 2) atTop (𝓝 0) := by
    have h7 := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h5
    refine (h7.congr fun k => ?_)
    exact ENNReal.toReal_ofReal (sq_nonneg _)
  have h8 : Tendsto (fun k => f i (ns k) ω ^ 2) atTop (𝓝 0) := (tendsto_add_atTop_iff_nat i).1 h6
  have h9 := h8.sqrt
  rw [Real.sqrt_zero] at h9
  refine squeeze_zero_norm (fun k => ?_) h9
  rw [Real.sqrt_sq_eq_abs, Real.norm_eq_abs]

variable {k δ : ℝ} {ρ : Side → List ℝ} {κ : Ω → ℝ} {x : Ω → Mks} {g : Ω → HField}
  {κn : ℕ → Ω → ℝ} {xn : ℕ → Ω → Mks} {gn : ℕ → Ω → HField} {U : Set ℂ}

/-- **Almost sure convergence of the localized indicators of countably many events.** -/
theorem Dat.events (h : Dat P k δ ρ κ x g κn xn gn) (hk : flowing k) (hδ : |δ| < 2)
    (hU : IsOpen U) (hne : Uᶜ.Nonempty) (t : ℝ≥0) {E : ℕ → Set Hst} (hE : ∀ i, MeasurableSet (E i))
    (hEU : ∀ i, E i ⊆ Avd U) :
    ∃ ns : ℕ → ℕ, StrictMono ns ∧ ∀ᵐ ω ∂P, ∀ i, Tendsto (fun n =>
      κn (ns n) ω * loc k δ ρ U t (E i) (xn (ns n) ω, gn (ns n) ω)) atTop
        (𝓝 (κ ω * loc k δ ρ U t (E i) (x ω, g ω))) := by
  have hb1 : ∀ {r : ℝ}, 0 ≤ r → r ≤ 1 → ∀ i p, |r * loc k δ ρ U t (E i) p| ≤ 1 := fun h0 h1 i p => by
    rw [abs_of_nonneg (mul_nonneg h0 (loc_mem _ _ _).1)]
    exact mul_le_one_of h1 (loc_mem _ _ _).1 (loc_mem _ _ _).2
  obtain ⟨ns, h1, h2⟩ := exists_common_subseq (P := P)
    (f := fun i n ω => κn n ω * loc k δ ρ U t (E i) (xn n ω, gn n ω) - κ ω * loc k δ ρ U t (E i) (x ω, g ω))
    (fun i n => ((h.hn n).mκ.mul ((measurable_loc (hE i)).comp_aemeasurable
      ((h.hn n).mx.prodMk (h.hn n).mg))).sub (h.h0.mκ.mul ((measurable_loc (hE i)).comp_aemeasurable
        (h.h0.mx.prodMk h.h0.mg)))) (C := 2)
    (fun i n ω => by
      have a1 := hb1 ((h.hn n).k0 ω) ((h.hn n).k1 ω) i (xn n ω, gn n ω)
      have a2 := hb1 (h.h0.k0 ω) (h.h0.k1 ω) i (x ω, g ω)
      exact (abs_sub _ _).trans (by linarith)) fun i => h.trick hk hδ hU hne (hE i) (hEU i)
  refine ⟨ns, h1, h2.mono fun ω hω i => ?_⟩
  exact tendsto_sub_nhds_zero_iff.1 (hω i)

theorem loc_pos_iff {t : ℝ≥0} {E : Set Hst} {p : Mks × HField} :
    0 < loc k δ ρ U t E p ↔ 0 < cU U ρ p.1 ∧ str k δ ρ p ∈ Alv t E := by
  unfold loc ia
  by_cases h : str k δ ρ p ∈ Alv t E <;> simp [h]

/-- **Almost sure convergence of countably many functions of the histories.** -/
theorem Dat.funcs (h : Dat P k δ ρ κ x g κn xn gn) (hk : flowing k) (hδ : |δ| < 2)
    (hU : IsOpen U) (hne : Uᶜ.Nonempty) (t : ℝ≥0) {E₀ : Set Hst} (hE : MeasurableSet E₀)
    (hEU : E₀ ⊆ Avd U) {ι : Type} [Countable ι] {F : ι → Hst → ℝ} (hF : ∀ i, Measurable (F i)) :
    ∃ ns : ℕ → ℕ, StrictMono ns ∧ (∀ᵐ ω ∂P, Tendsto (fun n =>
      κn (ns n) ω * loc k δ ρ U t E₀ (xn (ns n) ω, gn (ns n) ω)) atTop
        (𝓝 (κ ω * loc k δ ρ U t E₀ (x ω, g ω)))) ∧
      ∀ᵐ ω ∂P, 0 < κ ω * loc k δ ρ U t E₀ (x ω, g ω) →
        ∀ i, Tendsto (fun n => F i (hist t (str k δ ρ (xn (ns n) ω, gn (ns n) ω)))) atTop
          (𝓝 (F i (hist t (str k δ ρ (x ω, g ω))))) := by
  obtain ⟨e, he⟩ := exists_surjective_nat (Option (ι × ℚ × ℚ))
  let E : Option (ι × ℚ × ℚ) → Set Hst := fun o => match o with
    | none => E₀
    | some (i, a, b) => E₀ ∩ F i ⁻¹' Ioo (a : ℝ) b
  have hEm : ∀ o, MeasurableSet (E o) := fun o => match o with
    | none => hE
    | some (i, a, b) => hE.inter (hF i measurableSet_Ioo)
  have hEs : ∀ o, E o ⊆ Avd U := fun o => match o with
    | none => hEU
    | some (i, a, b) => inter_subset_left.trans hEU
  obtain ⟨ns, h1, h2⟩ := h.events hk hδ hU hne t (E := fun n => E (e n)) (fun n => hEm _) fun n => hEs _
  have h3 : ∀ᵐ ω ∂P, ∀ o, Tendsto (fun n =>
      κn (ns n) ω * loc k δ ρ U t (E o) (xn (ns n) ω, gn (ns n) ω)) atTop
        (𝓝 (κ ω * loc k δ ρ U t (E o) (x ω, g ω))) := h2.mono fun ω hω o => by
    obtain ⟨n, rfl⟩ := he o; exact hω n
  refine ⟨ns, h1, h3.mono fun ω hω => hω none, h3.mono fun ω hω hpos i => ?_⟩
  have hκ : 0 < κ ω := pos_of_mul_pos_left hpos (loc_mem _ _ _).1
  obtain ⟨hc, ha⟩ := loc_pos_iff.1 (pos_of_mul_pos_right hpos (h.h0.k0 ω))
  have key : ∀ a b : ℚ, F i (hist t (str k δ ρ (x ω, g ω))) ∈ Ioo (a : ℝ) b → ∀ᶠ n in atTop,
      F i (hist t (str k δ ρ (xn (ns n) ω, gn (ns n) ω))) ∈ Ioo (a : ℝ) b := fun a b hab => by
    have h4 : 0 < κ ω * loc k δ ρ U t (E (some (i, a, b))) (x ω, g ω) :=
      mul_pos hκ (loc_pos_iff.2 ⟨hc, ha.1, ha.2, hab⟩)
    filter_upwards [(hω (some (i, a, b))).eventually (lt_mem_nhds h4)] with n hn
    exact (loc_pos_iff.1 (pos_of_mul_pos_right hn ((h.hn _).k0 ω))).2.2.2
  refine tendsto_order.2 ⟨fun a ha' => ?_, fun b hb' => ?_⟩
  · obtain ⟨a', h5, h6⟩ := exists_rat_btwn ha'
    obtain ⟨b', h7⟩ := exists_rat_gt (F i (hist t (str k δ ρ (x ω, g ω))))
    exact (key a' b' ⟨h6, h7⟩).mono fun n hn => h5.trans hn.1
  · obtain ⟨b', h5, h6⟩ := exists_rat_btwn hb'
    obtain ⟨a', h7⟩ := exists_rat_lt (F i (hist t (str k δ ρ (x ω, g ω))))
    exact (key a' b' ⟨h7, h5⟩).mono fun n hn => hn.2.trans h6

end IGBlueprint.Lib.N40_1Fin
