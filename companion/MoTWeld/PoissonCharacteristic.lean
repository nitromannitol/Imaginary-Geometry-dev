import MoTWeld.LabelledPoints
import MoT.POIA
import MoT.POIHA

/-!
# The characteristic functional of a Poisson random measure, for the character `cis`

`E cis (∫ f dN) = exp (-∫ (1 - cis f) dM)` for real `f` with `∫ min(1,|f|) dM < ∞` (`charFunctional`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.Weld.Quadrant

variable {Ω S : Type*} [MeasurableSpace Ω] [MeasurableSpace S] {N : Ω → Measure S} {M : Measure S} {P : Measure Ω}

theorem continuous_cis : Continuous cis := by unfold cis; fun_prop

theorem norm_cis (u : ℝ) : ‖cis u‖ = 1 := Complex.norm_exp_ofReal_mul_I u

theorem cis_zero : cis 0 = 1 := by simp [cis]

theorem cis_add (u v : ℝ) : cis (u + v) = cis u * cis v := by
  unfold cis; rw [← Complex.exp_add]; congr 1; push_cast; ring

theorem norm_one_sub_cis (u : ℝ) : ‖1 - cis u‖ ≤ 2 * min 1 |u| := by
  have h1 : ‖1 - cis u‖ ≤ |u| := by
    have := Real.norm_exp_I_mul_ofReal_sub_one_le (x := u)
    rw [norm_sub_rev, cis, mul_comm]
    simpa using this
  have h2 : ‖1 - cis u‖ ≤ 2 := by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_cis, norm_one]; norm_num
  rcases le_total 1 |u| with h | h
  · rw [min_eq_left h]; linarith
  · rw [min_eq_right h]; linarith [abs_nonneg u]

/-- The non-zero values of a simple function. -/
abbrev Vals (g : SimpleFunc S ℝ) : Type := {c : ℝ // c ∈ g.range ∧ c ≠ 0}

instance (g : SimpleFunc S ℝ) : Fintype (Vals g) :=
  Fintype.subtype (g.range.filter (· ≠ 0)) fun c => by simp

theorem integral_simple {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] (g : SimpleFunc S ℝ) (ν : Measure S)
    (F : ℝ → E) (h0 : F 0 = 0) (hν : ν {x | g x ≠ 0} ≠ ⊤) : ∫ x, F (g x) ∂ν = ∑ c : Vals g, ν.real (g ⁻¹' {c.1}) • F c.1 := by
  have e : ∀ x, F (g x) = ∑ c : Vals g, (g ⁻¹' {c.1}).indicator (fun _ => F c.1) x := by
    intro x
    by_cases hx : g x = 0
    · rw [hx, h0]
      refine (Finset.sum_eq_zero fun c _ => indicator_of_notMem ?_ _).symm
      simp only [mem_preimage, mem_singleton_iff, hx]
      exact fun h => c.2.2 h.symm
    · rw [Finset.sum_eq_single (⟨g x, g.mem_range_self x, hx⟩ : Vals g)]
      · rw [indicator_of_mem]; rfl
      · intro c _ hc
        refine indicator_of_notMem ?_ _
        simp only [mem_preimage, mem_singleton_iff]
        exact fun h => hc (Subtype.ext h.symm)
      · simp
  simp_rw [e]
  rw [integral_finsetSum]
  · exact Finset.sum_congr rfl fun c _ => integral_indicator_const _ (g.measurableSet_fiber _)
  · intro c _
    refine (integrable_indicator_iff (g.measurableSet_fiber _)).2 (integrableOn_const (ne_top_of_le_ne_top hν (measure_mono ?_)))
    intro x hx
    simp only [mem_preimage, mem_singleton_iff] at hx
    simpa [hx] using c.2.2

theorem char_simple [SigmaFinite M] (h : MoT.Lev.IsPoisson N M P) (hN : AEMeasurable N P) (g : SimpleFunc S ℝ)
    (hg : M {x | g x ≠ 0} ≠ ⊤) : ∫ ω, cis (∫ x, g x ∂N ω) ∂P = Complex.exp (-∫ x, (1 - cis (g x)) ∂M) := by
  have hP := MoT.POIA.isProbabilityMeasure h
  have hm : MeasurableSet {x | g x ≠ 0} := g.measurable (measurableSet_singleton 0).compl
  have hsub : ∀ c : Vals g, g ⁻¹' {c.1} ⊆ {x | g x ≠ 0} := by
    intro c x hx
    simp only [mem_preimage, mem_singleton_iff] at hx
    simpa [hx] using c.2.2
  have hf : ∀ c : Vals g, M (g ⁻¹' {c.1}) ≠ ⊤ := fun c => ne_top_of_le_ne_top hg (measure_mono (hsub c))
  have hd : Pairwise (Function.onFun Disjoint fun c : Vals g => g ⁻¹' {c.1}) := by
    intro c d hcd
    refine Disjoint.preimage _ (disjoint_singleton.2 fun e => hcd (Subtype.ext e))
  have hl : ∀ c : Vals g, HasLaw (fun ω => (N ω (g ⁻¹' {c.1})).toReal)
      ((poissonMeasure (M (g ⁻¹' {c.1})).toNNReal).map fun k : ℕ => (k : ℝ)) P := by
    intro c
    have h1 := h.law _ (g.measurableSet_fiber c.1) (hf c)
    refine ⟨h1.aemeasurable.ennreal_toReal, ?_⟩
    have h2 : (fun ω => (N ω (g ⁻¹' {c.1})).toReal) = ENNReal.toReal ∘ fun ω => N ω (g ⁻¹' {c.1}) := rfl
    rw [h2, ← AEMeasurable.map_map_of_aemeasurable ENNReal.measurable_toReal.aemeasurable h1.aemeasurable, h1.map_eq,
      Measure.map_map ENNReal.measurable_toReal measurable_from_nat]
    rfl
  have hi : iIndepFun (fun (c : Vals g) ω => (N ω (g ⁻¹' {c.1})).toReal) P := by
    have h1 := MoT.POIA.iIndepFun_restrict h hN (fun c : Vals g => g.measurableSet_fiber c.1) hd
    have h2 := h1.comp (fun _ (ν : Measure S) => (ν univ).toReal) fun _ => (Measure.measurable_coe .univ).ennreal_toReal
    convert h2 using 3 with c ω
    simp
  have key := MoT.POIH.isPC_of_indep hl hi fun c => c.1
  have hae : ∀ᵐ ω ∂P, N ω {x | g x ≠ 0} ≠ ⊤ := by
    filter_upwards [MoT.POIA.ae_natCast h hm hg] with ω ⟨k, hk⟩
    rw [hk]; exact ENNReal.natCast_ne_top k
  have e1 : ∫ ω, cis (∫ x, g x ∂N ω) ∂P = ∫ ω, Complex.exp (∑ c : Vals g, (c.1 * (N ω (g ⁻¹' {c.1})).toReal : ℝ) * Complex.I) ∂P := by
    refine integral_congr_ae ?_
    filter_upwards [hae] with ω hω
    have := integral_simple g (N ω) (fun u => u) rfl hω
    rw [this, cis, ← Finset.sum_mul]
    congr 2
    push_cast
    refine Finset.sum_congr rfl fun c _ => ?_
    simp [Measure.real, mul_comm]
  rw [e1, key, integral_simple g M (fun u => 1 - cis u) (by simp [cis_zero]) hg, ← Finset.sum_neg_distrib]
  congr 1
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Complex.real_smul, cis]
  have : (((M (g ⁻¹' {c.1})).toNNReal : ℝ≥0) : ℂ) = ((M.real (g ⁻¹' {c.1}) : ℝ) : ℂ) := rfl
  rw [this]; ring

theorem ae_integrable [SigmaFinite M] (h : MoT.Lev.IsPoisson N M P) {f : S → ℝ} (hf : Measurable f)
    (hM : ∫⁻ x, ENNReal.ofReal (min 1 |f x|) ∂M ≠ ⊤) : ∀ᵐ ω ∂P, Integrable f (N ω) := by
  have h1 := MoT.POIA.ae_lintegral_lt_top h (f := fun x => ENNReal.ofReal |f x|) (by fun_prop) (fun x => ENNReal.ofReal_ne_top) (by
    refine ne_top_of_le_ne_top hM (lintegral_mono fun x => ?_)
    rw [ENNReal.ofReal_min, ENNReal.ofReal_one]
    exact le_min (MoT.POIA.one_sub_nexp_le_one _) (MoT.POIA.one_sub_nexp_le _))
  filter_upwards [h1] with ω hω
  refine ⟨hf.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_norm]
  simpa using hω

theorem integrable_one_sub_cis {ν : Measure S} {f : S → ℝ} (hf : Measurable f)
    (hM : ∫⁻ x, ENNReal.ofReal (min 1 |f x|) ∂ν ≠ ⊤) : Integrable (fun x => 1 - cis (f x)) ν ∧ Integrable (fun x => 2 * min 1 |f x|) ν := by
  have h1 : Integrable (fun x => 2 * min 1 |f x|) ν := by
    refine Integrable.const_mul ⟨by fun_prop, ?_⟩ 2
    rw [hasFiniteIntegral_iff_ofReal (.of_forall fun x => by positivity)]
    exact hM.lt_top
  exact ⟨h1.mono' (measurable_const.sub (continuous_cis.measurable.comp hf)).aestronglyMeasurable (.of_forall fun x => norm_one_sub_cis _), h1⟩

/-- **The characteristic functional.** -/
theorem charFunctional [SigmaFinite M] (h : MoT.Lev.IsPoisson N M P) (hN : AEMeasurable N P) {f : S → ℝ} (hf : Measurable f)
    (hM : ∫⁻ x, ENNReal.ofReal (min 1 |f x|) ∂M ≠ ⊤) :
    ∫ ω, cis (∫ x, f x ∂N ω) ∂P = Complex.exp (-∫ x, (1 - cis (f x)) ∂M) := by
  have hP := MoT.POIA.isProbabilityMeasure h
  let g : ℕ → SimpleFunc S ℝ := fun n => (SimpleFunc.approxOn f hf univ 0 (mem_univ 0) n).restrict (spanningSets M n)
  have gv : ∀ n x, g n x = (spanningSets M n).indicator (SimpleFunc.approxOn f hf univ 0 (mem_univ 0) n) x := fun n x => by
    rw [SimpleFunc.restrict_apply _ (measurableSet_spanningSets M n)]
  have gb : ∀ n x, |g n x| ≤ 2 * |f x| := by
    intro n x
    rw [gv]
    refine (norm_indicator_le_norm_self (SimpleFunc.approxOn f hf univ 0 (mem_univ 0) n) x).trans ?_
    have := SimpleFunc.norm_approxOn_zero_le hf (mem_univ (0 : ℝ)) x n
    rw [Real.norm_eq_abs (f x)] at this
    linarith
  have gt : ∀ x, Tendsto (fun n => g n x) atTop (𝓝 (f x)) := by
    intro x
    have h1 := SimpleFunc.tendsto_approxOn hf (mem_univ (0 : ℝ)) (x := x) (by simp)
    refine h1.congr' ?_
    obtain ⟨k, hk⟩ := mem_iUnion.1 ((iUnion_spanningSets M).symm ▸ mem_univ x : x ∈ ⋃ i, spanningSets M i)
    filter_upwards [eventually_ge_atTop k] with n hn
    rw [gv, indicator_of_mem (monotone_spanningSets M hn hk)]
  have gf : ∀ n, M {x | g n x ≠ 0} ≠ ⊤ := by
    intro n
    refine ne_top_of_le_ne_top (measure_spanningSets_lt_top M n).ne (measure_mono fun x hx => ?_)
    by_contra hc
    exact hx (by rw [gv, indicator_of_notMem hc])
  have key := fun n => char_simple h hN (g n) (gf n)
  have L : Tendsto (fun n => ∫ ω, cis (∫ x, g n x ∂N ω) ∂P) atTop (𝓝 (∫ ω, cis (∫ x, f x ∂N ω) ∂P)) := by
    refine tendsto_integral_filter_of_norm_le_const ?_ ⟨1, ?_⟩ ?_
    · refine .of_forall fun n => (continuous_cis.measurable.comp_aemeasurable ?_).aestronglyMeasurable
      have : ∀ᵐ ω ∂P, ∫ x, g n x ∂N ω = ∑ c : Vals (g n), (N ω (g n ⁻¹' {c.1})).toReal * c.1 := by
        filter_upwards [MoT.POIA.ae_natCast h ((g n).measurable (measurableSet_singleton 0).compl) (gf n)] with ω ⟨k, hk⟩
        exact integral_simple (g n) (N ω) (fun u => u) rfl (by
          change N ω (g n ⁻¹' {0}ᶜ) ≠ ⊤
          rw [hk]; exact ENNReal.natCast_ne_top k)
      refine AEMeasurable.congr ?_ (this.mono fun ω h => h.symm)
      refine Finset.aemeasurable_fun_sum _ fun c _ => ?_
      exact ((Measure.measurable_coe ((g n).measurableSet_fiber _)).comp_aemeasurable hN).ennreal_toReal.mul_const _
    · exact .of_forall fun n => .of_forall fun ω => (norm_cis _).le
    · filter_upwards [ae_integrable h hf hM] with ω hω
      refine (continuous_cis.tendsto _).comp ?_
      exact tendsto_integral_of_dominated_convergence (fun x => 2 * |f x|) (fun n => (g n).measurable.aestronglyMeasurable)
        (hω.abs.const_mul 2) (fun n => .of_forall fun x => gb n x) (.of_forall gt)
  have R : Tendsto (fun n => Complex.exp (-∫ x, (1 - cis (g n x)) ∂M)) atTop (𝓝 (Complex.exp (-∫ x, (1 - cis (f x)) ∂M))) := by
    refine (Complex.continuous_exp.tendsto _).comp (Tendsto.neg ?_)
    refine tendsto_integral_of_dominated_convergence (fun x => 2 * (2 * min 1 |f x|))
      (fun n => (measurable_const.sub (continuous_cis.measurable.comp (g n).measurable)).aestronglyMeasurable)
      ((integrable_one_sub_cis hf hM).2.const_mul 2) (fun n => .of_forall fun x => (norm_one_sub_cis _).trans ?_)
      (.of_forall fun x => tendsto_const_nhds.sub ((continuous_cis.tendsto _).comp (gt x)))
    have := gb n x
    rcases le_total 1 |f x| with h | h
    · rw [min_eq_left h]; linarith [min_le_left 1 |g n x|]
    · rw [min_eq_right h]; linarith [min_le_right 1 |g n x|]
  exact tendsto_nhds_unique (L.congr key) R

end MoT.Weld.Quadrant
