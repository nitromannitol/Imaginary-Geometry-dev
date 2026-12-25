import MoT.S03A2B
import MoT.S03A1BDef

/-!
# A2, part C: additions, windows and gluing for one scheme

`Rep S ρ h A m`: the measures `m j` have the densities `S.den h (2^j)` on `A`. `Bd S ρ h A`: the end bands vanish on `A`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real

namespace MoT.S03A2

open MoT.Anc MoT.S03A1A MoT.S03A1B

variable {T : Type} [MetricSpace T] [ProperSpace T] [MeasurableSpace T] [BorelSpace T] [SecondCountableTopology T]
variable (S : Sch T) (ρ : Measure T) [IsFiniteMeasureOnCompacts ρ] [SFinite ρ] {U V : Window}

def Rep (h : Fld U) (A : Set T) (m : ℕ → Measure T) : Prop :=
  ∀ K, IsCompact K → K ⊆ A → ∀ j, (m j).restrict K = (ρ.restrict K).withDensity fun t => ENNReal.ofReal (S.den h (2 ^ j) t)

def Bd (h : Fld U) (A : Set T) : Prop := ∀ (M : ℝ) (K : Set T), IsCompact K → K ⊆ A →
  Tendsto (fun j : ℕ => ((2 : ℝ≥0∞) ^ j)⁻¹ * ∫⁻ s in ends M (2 ^ j), ∫⁻ t in K, ENNReal.ofReal (S.D h s t) ∂ρ) atTop (𝓝 0)

variable {S ρ} {A A' : Set T} {m m' : ℕ → Measure T} {μ : Measure T} {h : Fld U}

theorem two_pow_atTop : Tendsto (fun j : ℕ => 2 ^ j) atTop (atTop : Filter ℕ) := tendsto_pow_atTop_atTop_of_one_lt one_lt_two

theorem Rep.locFin (hA : S.Fits U A) (hm : Rep S ρ h A m) : LocFin A m := fun K hK hKA => by
  filter_upwards [two_pow_atTop.eventually (S.den_bdd h hA hK hKA)] with j ⟨C, hC⟩
  rw [← Measure.restrict_apply_univ, hm K hK hKA j, withDensity_apply _ MeasurableSet.univ, setLIntegral_univ]
  refine (setLIntegral_mono measurable_const fun t ht => ENNReal.ofReal_le_ofReal (hC t ht)).trans_lt ?_
  rw [setLIntegral_const]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hK.measure_lt_top

theorem Rep.weyl (hA : S.Fits U A) {u : ℂ → ℝ} (hu : ContinuousOn u (points U ∪ S.e '' A)) (hm : Rep S ρ h A m)
    (hm' : Rep S ρ (h + regular U u) A m') (H : Vg A m μ) :
    Vg A m' (μ.withDensity fun t => ENNReal.ofReal (Real.exp (S.lam * u (S.e t)))) := by
  refine H.weyl hA.1 (w := fun t => Real.exp (S.lam * u (S.e t))) (ρ := ρ) ?_ (fun t => (Real.exp_pos _).le) (hm.locFin hA) ?_
  · exact Real.continuous_exp.comp_continuousOn (continuousOn_const.mul
      (hu.comp S.cont_e.continuousOn fun t ht => Or.inr (mem_image_of_mem _ ht)))
  · intro K hK hKA ε hε
    filter_upwards [two_pow_atTop.eventually (S.den_add h hA hu hK hKA hε)] with j hj
    exact ⟨_, _, S.meas_den h _, S.meas_den _ _, S.den_nonneg h _, S.den_nonneg _ _, hm K hK hKA j, hm' K hK hKA j, ae_of_all _ hj⟩

/-- The approximants of `h|_V` are those of `h`, on compact sets. -/
theorem Rep.window (hVU : V ≤ U) (hA' : S.Fits V A') (hAA : A' ⊆ A) (hm : Rep S ρ h A m)
    (hm' : Rep S ρ (restrictField V h) A' m') : ∀ K, IsCompact K → K ⊆ A' → ∀ᶠ j in atTop, (m j).restrict K = (m' j).restrict K := by
  intro K hK hKA
  obtain ⟨s₀, hs₀⟩ := eventually_atTop.1 (hA'.2 K hK hKA)
  filter_upwards [(tendsto_natCast_atTop_atTop.comp two_pow_atTop).eventually_ge_atTop s₀] with j hj
  rw [hm K hK (hKA.trans hAA) j, hm' K hK hKA j]
  refine withDensity_congr_ae ((ae_restrict_iff' hK.measurableSet).2 (ae_of_all _ fun t ht => ?_))
  exact congrArg ENNReal.ofReal (S.den_window hVU h fun s hs => hs₀ s (hj.trans hs) t ht).symm

/-! ## End bands -/

theorem ends_large (M s₀ : ℝ) : ∀ᶠ j : ℕ in atTop, ∀ s ∈ ends M (2 ^ j), s₀ ≤ s := by
  have h1 : Tendsto (fun j : ℕ => (2 : ℝ) ^ j) atTop atTop := tendsto_pow_atTop_atTop_of_one_lt one_lt_two
  filter_upwards [h1.eventually_ge_atTop (s₀ + M)] with j hj s hs
  have h2 : (0 : ℝ) < 2 ^ j := by positivity
  rcases hs with hs | hs <;> linarith [hs.1]

theorem measurable_ends (M n : ℝ) : MeasurableSet (ends M n) := measurableSet_Icc.union measurableSet_Icc

theorem meas_band (S : Sch T) (ρ : Measure T) [SFinite ρ] (h : Fld U) (K : Set T) :
    Measurable fun s => ∫⁻ t in K, ENNReal.ofReal (S.D h s t) ∂ρ :=
  Measurable.lintegral_prod_right' (ν := ρ.restrict K) (f := fun p : ℝ × T => ENNReal.ofReal (S.D h p.1 p.2))
    (S.meas_D h).ennreal_ofReal

theorem Bd.add (hA : S.Fits U A) {u : ℂ → ℝ} (hu : ContinuousOn u (points U ∪ S.e '' A)) (H : Bd S ρ h A) :
    Bd S ρ (h + regular U u) A := by
  intro M K hK hKA
  obtain ⟨s₀, hs₀⟩ := eventually_atTop.1 (S.dens_add h hA hu hK hKA one_pos)
  have hw : ContinuousOn (fun t => Real.exp (S.lam * u (S.e t))) K := Real.continuous_exp.comp_continuousOn (continuousOn_const.mul
    (hu.comp S.cont_e.continuousOn fun t ht => Or.inr (mem_image_of_mem _ (hKA ht))))
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hw
  have h0 := ENNReal.Tendsto.const_mul (a := ENNReal.ofReal (C + 1)) (H M K hK hKA) (Or.inr ENNReal.ofReal_ne_top)
  rw [mul_zero] at h0
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h0 (Eventually.of_forall fun _ => zero_le) ?_
  filter_upwards [ends_large M s₀] with j hj
  rw [mul_left_comm]
  refine mul_le_mul_right ?_ _
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine setLIntegral_mono' (measurable_ends _ _) fun s hs => ?_
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine setLIntegral_mono' hK.measurableSet fun t ht => ?_
  have hD := S.D_nonneg h s t
  have h1 := (abs_le.1 (hs₀ s (hj s hs) t ht).2).2
  have h2 := (le_abs_self _).trans (hC t ht)
  have hC0 : 0 ≤ C + 1 := by have := (norm_nonneg _).trans (hC t ht); linarith
  rw [← ENNReal.ofReal_mul hC0]
  refine ENNReal.ofReal_le_ofReal ?_
  have h3 := mul_le_mul_of_nonneg_right h2 hD
  linarith

theorem Bd.window (hVU : V ≤ U) (hA' : S.Fits V A') (hAA : A' ⊆ A) (H : Bd S ρ h A) : Bd S ρ (restrictField V h) A' := by
  intro M K hK hKA
  obtain ⟨s₀, hs₀⟩ := eventually_atTop.1 (hA'.2 K hK hKA)
  refine (H M K hK (hKA.trans hAA)).congr' ?_
  filter_upwards [ends_large M s₀] with j hj
  congr 1
  refine setLIntegral_congr_fun (measurable_ends _ _) fun s hs => setLIntegral_congr_fun hK.measurableSet fun t ht => ?_
  simp only [S.D_window hVU h (hs₀ s (hj s hs) t ht)]

theorem lint_biUnion_le {ν : Measure T} {ι : Type} (t : Finset ι) (L : ι → Set T) (f : T → ℝ≥0∞) :
    ∫⁻ x in ⋃ i ∈ t, L i, f x ∂ν ≤ ∑ i ∈ t, ∫⁻ x in L i, f x ∂ν := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    rw [Finset.set_biUnion_insert, Finset.sum_insert ha]
    exact (lintegral_union_le _ _ _).trans (add_le_add le_rfl ih)

theorem Bd.glue {W : ℕ → Window} {B : ℕ → Set T} (hW : ∀ i, W i ≤ U) (hB : ∀ i, S.Fits (W i) (B i)) (hAB : A ⊆ ⋃ i, B i)
    (H : ∀ i, Bd S ρ (restrictField (W i) h) (B i)) : Bd S ρ h A := by
  intro M K hK hKA
  obtain ⟨t, ht⟩ := hK.elim_finite_subcover B (fun i => (hB i).1) (hKA.trans hAB)
  obtain ⟨L, hL, hLB, rfl⟩ := hK.finite_compact_cover t B (fun i _ => (hB i).1) ht
  have h0 := tendsto_finsetSum t fun i _ => H i M (L i) (hL i) (hLB i)
  rw [Finset.sum_const_zero] at h0
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h0 (Eventually.of_forall fun _ => zero_le) ?_
  have h1 : ∀ i ∈ t, ∀ᶠ j : ℕ in atTop, ∀ s ∈ ends M (2 ^ j), ∀ x ∈ L i, (s, x) ∈ S.ok (W i) := fun i _ => by
    obtain ⟨s₀, hs₀⟩ := eventually_atTop.1 ((hB i).2 (L i) (hL i) (hLB i))
    filter_upwards [ends_large M s₀] with j hj s hs x hx using hs₀ s (hj s hs) x hx
  filter_upwards [(eventually_all_finset t).2 h1] with j hj
  rw [← Finset.mul_sum]
  refine mul_le_mul_right ?_ _
  rw [← lintegral_finsetSum _ fun i _ => meas_band S ρ _ (L i)]
  refine setLIntegral_mono' (measurable_ends _ _) fun s hs => ?_
  refine (lint_biUnion_le t L _).trans (Finset.sum_le_sum fun i hi => ?_)
  refine setLIntegral_mono' (hL i).measurableSet fun x hx => ?_
  rw [S.D_window (hW i) h (hj i hi s hs x hx)]

/-- **Gluing the limits.** -/
theorem Rep.glue (hA : S.Fits U A) (hm : Rep S ρ h A m) {W : ℕ → Window} {B : ℕ → Set T} {n : ℕ → ℕ → Measure T} {ν : ℕ → Measure T}
    (hW : ∀ i, W i ≤ U) (hB : ∀ i, S.Fits (W i) (B i)) (hAB : A ⊆ ⋃ i, B i) (hn : ∀ i, Rep S ρ (restrictField (W i) h) (B i) (n i))
    (H : ∀ i, Vg (B i) (n i) (ν i)) : ∃ μ, Vg A m μ := by
  have ho : ∀ i, IsOpen (B i ∩ A) := fun i => (hB i).1.inter hA.1
  refine ⟨_, Vg.glue (V := fun i => B i ∩ A) (μ := fun i => (ν i).restrict (B i ∩ A)) ho (fun i => inter_subset_right)
    (fun x hx => ?_) (hm.locFin hA) fun i => ?_⟩
  · obtain ⟨i, hi⟩ := mem_iUnion.1 (hAB hx); exact mem_iUnion.2 ⟨i, hi, hx⟩
  · refine ((H i).restrict (ho i) inter_subset_left).congr fun K hK hKB => ?_
    have hF : S.Fits (W i) (B i ∩ A) := ⟨ho i, fun K hK hKB => (hB i).2 K hK (hKB.trans inter_subset_left)⟩
    have hr : Rep S ρ (restrictField (W i) h) (B i ∩ A) (n i) := fun K hK hKB => hn i K hK (hKB.trans inter_subset_left)
    filter_upwards [hm.window (hW i) hF inter_subset_right hr K hK hKB] with j hj using hj.symm

end MoT.S03A2
