import MoT.POIA
import MoT.POIH

/-!
# The characteristic functional of a Poisson random measure

`E exp(i ∫ F dN) = exp (-∫ (1 - exp(iF)) dM)` for real measurable `F` with `∫ min(1,|F|) dM < ∞`; almost surely `F` is integrable for `N`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology MoT.Lev
open scoped NNReal ENNReal Real

namespace MoT.Weld.WedgePoisson

variable {Ω S : Type*} [mΩ : MeasurableSpace Ω] [MeasurableSpace S] {N : Ω → Measure S} {M : Measure S} {P : Measure Ω}

/-- `exp (i x)`. -/
def e (x : ℝ) : ℂ := Complex.exp ((x : ℂ) * Complex.I)

theorem continuous_e : Continuous e := by unfold e; fun_prop

theorem norm_e (x : ℝ) : ‖e x‖ = 1 := Complex.norm_exp_ofReal_mul_I x

theorem e_zero : e 0 = 1 := by simp [e]

theorem norm_one_sub_e (x : ℝ) : ‖1 - e x‖ ≤ 2 * min 1 |x| := by
  have h1 : ‖1 - e x‖ ≤ |x| := by
    have := POIH.norm_exp_sub_exp 0 x
    simpa [e] using this
  have h2 : ‖1 - e x‖ ≤ 2 := (norm_sub_le _ _).trans (by rw [norm_e]; norm_num)
  rcases min_cases (1 : ℝ) |x| with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h]
  · linarith
  · linarith [abs_nonneg x]

/-- Simple functions which live on a set of finite intensity. -/
theorem char_simple (h : IsPoisson N M P) (g : SimpleFunc S ℝ) (hg : M (g ⁻¹' {0}ᶜ) ≠ ⊤) :
    ∫ ω, e (∫ x, g x ∂N ω) ∂P = Complex.exp (-∫ x, (1 - e (g x)) ∂M) := by
  classical
  have hP := POIA.isProbabilityMeasure h
  let R : Finset ℝ := g.range.filter (· ≠ 0)
  let ι := {y // y ∈ R}
  let A : ι → Set S := fun y => g ⁻¹' {y.1}
  have hA : ∀ y, MeasurableSet (A y) := fun y => g.measurableSet_fiber _
  have hy : ∀ y : ι, y.1 ≠ 0 := fun y => (Finset.mem_filter.1 y.2).2
  have hfin : ∀ y, M (A y) ≠ ⊤ := fun y => ne_top_of_le_ne_top hg
    (measure_mono fun x hx => by
      have : g x = y.1 := hx
      simp [this, hy y])
  have hd : Pairwise (Function.onFun Disjoint A) := fun y z hyz => by
    refine Set.disjoint_left.2 fun x h1 h2 => hyz (Subtype.ext ?_)
    exact (show g x = y.1 from h1).symm.trans h2
  let X : ι → Ω → ℝ := fun y ω => (N ω (A y)).toReal
  have hX : ∀ y, HasLaw (X y) ((poissonMeasure (M (A y)).toNNReal).map (fun k : ℕ => (k : ℝ))) P := by
    intro y
    have l := h.law (A y) (hA y) (hfin y)
    refine ⟨ENNReal.measurable_toReal.comp_aemeasurable l.aemeasurable, ?_⟩
    have a := AEMeasurable.map_map_of_aemeasurable ENNReal.measurable_toReal.aemeasurable l.aemeasurable
    rw [l.map_eq, Measure.map_map ENNReal.measurable_toReal Measurable.of_discrete] at a
    refine a.symm.trans ?_
    congr 1
  have hi : iIndepFun X P := by
    let q := Fintype.equivFin ι
    have a := h.indep _ (fun i => A (q.symm i)) (fun i => hA _) (fun i => hfin _) fun i k hik => hd fun c => hik (q.symm.injective c)
    have b := (a.precomp q.injective).comp (fun _ => ENNReal.toReal) fun _ => ENNReal.measurable_toReal
    convert b using 2 with y
    funext ω
    simp [X]
  have key := POIH.isPC_of_indep hX hi fun y => y.1
  have fin : ∀ᵐ ω ∂P, ∀ y, N ω (A y) ≠ ⊤ := ae_all_iff.2 fun y => by
    filter_upwards [POIA.ae_natCast h (hA y) (hfin y)] with ω ⟨k, hk⟩
    simp [hk]
  -- the integral of a simple function of `g` which vanishes at zero
  have int : ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] (κ : Measure S) (φ : ℝ → E), φ 0 = 0 →
      (∀ y, κ (A y) ≠ ⊤) → ∫ x, φ (g x) ∂κ = ∑ y : ι, (κ (A y)).toReal • φ y.1 := by
    intro E _ _ _ κ φ h0 hκ
    have e1 : ∀ x, φ (g x) = ∑ y : ι, (A y).indicator (fun _ => φ y.1) x := by
      intro x
      by_cases hx : g x = 0
      · rw [hx, h0]
        refine (Finset.sum_eq_zero fun y _ => ?_).symm
        refine indicator_of_notMem (fun c => hy y ?_) _
        exact (show g x = y.1 from c).symm.trans hx
      · have m : g x ∈ R := Finset.mem_filter.2 ⟨g.mem_range_self x, hx⟩
        rw [Finset.sum_eq_single (⟨g x, m⟩ : ι)]
        · have mx : x ∈ A ⟨g x, m⟩ := rfl
          exact (indicator_of_mem mx fun _ => φ (g x)).symm
        · intro y _ hyx
          exact indicator_of_notMem (fun c => hyx (Subtype.ext (show y.1 = g x from (show g x = y.1 from c).symm))) _
        · exact fun c => absurd (Finset.mem_univ _) c
    simp_rw [e1]
    rw [integral_finsetSum _ fun y _ => (integrable_indicator_iff (hA y)).2 (integrableOn_const (hκ y))]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [integral_indicator (hA y), setIntegral_const]
    rfl
  have e2 : ∀ᵐ ω ∂P, e (∫ x, g x ∂N ω) = Complex.exp (∑ y : ι, ((y.1 * X y ω : ℝ) : ℂ) * Complex.I) := by
    filter_upwards [fin] with ω hω
    rw [int (N ω) (fun y => y) rfl hω, e, Complex.ofReal_sum, Finset.sum_mul]
    congr 1
    refine Finset.sum_congr rfl fun y _ => ?_
    simp only [smul_eq_mul, X]
    rw [mul_comm (N ω (A y)).toReal]
  rw [integral_congr_ae e2, key, int M (fun y => 1 - e y) (by simp [e_zero]) hfin, ← Finset.sum_neg_distrib]
  congr 1
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Complex.real_smul, ← mul_neg, neg_sub]
  rfl

/-- **The characteristic functional.** -/
theorem char_functional [SigmaFinite M] (h : IsPoisson N M P) {F : S → ℝ} (hF : Measurable F)
    (hM : ∫⁻ x, ENNReal.ofReal (min 1 |F x|) ∂M < ⊤) :
    (∀ᵐ ω ∂P, Integrable F (N ω)) ∧ ∫ ω, e (∫ x, F x ∂N ω) ∂P = Complex.exp (-∫ x, (1 - e (F x)) ∂M) := by
  have hP := POIA.isProbabilityMeasure h
  have mabs : Measurable fun x => ENNReal.ofReal |F x| := (continuous_abs.measurable.comp hF).ennreal_ofReal
  have mmin : Measurable fun x => min 1 |F x| := measurable_const.min (continuous_abs.measurable.comp hF)
  -- almost surely `F` is integrable
  have hint : ∀ᵐ ω ∂P, Integrable F (N ω) := by
    have a : ∫⁻ x, (1 - POIA.nexp (ENNReal.ofReal |F x|)) ∂M ≠ ⊤ := by
      refine ne_top_of_le_ne_top hM.ne (lintegral_mono fun x => ?_)
      rw [ENNReal.ofReal_min, ENNReal.ofReal_one]
      exact le_min (POIA.one_sub_nexp_le_one _) (POIA.one_sub_nexp_le _)
    filter_upwards [POIA.ae_lintegral_lt_top h mabs (fun _ => ENNReal.ofReal_ne_top) a] with ω hω
    refine ⟨hF.aestronglyMeasurable, ?_⟩
    simpa [HasFiniteIntegral, Real.enorm_eq_ofReal_abs] using hω
  refine ⟨hint, ?_⟩
  -- approximation
  let B : ℕ → Set S := spanningSets M
  have hB : ∀ n, MeasurableSet (B n) := measurableSet_spanningSets M
  let g : ℕ → SimpleFunc S ℝ := fun n => (SimpleFunc.approxOn F hF univ 0 (mem_univ 0) n).restrict (B n)
  have gval : ∀ n x, g n x = (B n).indicator (SimpleFunc.approxOn F hF univ 0 (mem_univ 0) n) x := fun n x =>
    SimpleFunc.restrict_apply _ (hB n) x
  have gle : ∀ n x, |g n x| ≤ 2 * |F x| := by
    intro n x
    have a := SimpleFunc.norm_approxOn_zero_le hF (mem_univ (0 : ℝ)) x n
    simp only [Real.norm_eq_abs] at a
    rw [gval]
    by_cases hx : x ∈ B n
    · rw [indicator_of_mem hx]; linarith
    · rw [indicator_of_notMem hx]; simp
  have glim : ∀ x, Tendsto (fun n => g n x) atTop (𝓝 (F x)) := by
    intro x
    have a : Tendsto (fun n => SimpleFunc.approxOn F hF univ 0 (mem_univ 0) n x) atTop (𝓝 (F x)) :=
      SimpleFunc.tendsto_approxOn hF (mem_univ 0) (by simp)
    refine a.congr' ?_
    filter_upwards [eventually_mem_spanningSets M x] with n hn
    rw [gval, indicator_of_mem hn]
  have gfin : ∀ n, M (g n ⁻¹' {0}ᶜ) ≠ ⊤ := by
    intro n
    refine ne_top_of_le_ne_top (measure_spanningSets_lt_top M n).ne (measure_mono fun x hx => ?_)
    by_contra c
    exact hx (by rw [mem_singleton_iff, gval, indicator_of_notMem c])
  -- the left sides
  have hbase : Integrable (fun x => min 1 |F x|) M := by
    refine ⟨mmin.aestronglyMeasurable, ?_⟩
    have : ∀ x, ‖min 1 |F x|‖ₑ = ENNReal.ofReal (min 1 |F x|) := fun x =>
      Real.enorm_of_nonneg (le_min zero_le_one (abs_nonneg _))
    simpa [HasFiniteIntegral, this] using hM
  have mint : ∀ {G : S → ℝ}, Measurable G → (∀ᵐ ω ∂P, Integrable G (N ω)) → AEMeasurable (fun ω => ∫ x, G x ∂N ω) P := by
    intro G hG hi
    have a1 := POIA.aemeasurable_lintegral h hG.ennreal_ofReal
    have a2 := POIA.aemeasurable_lintegral h hG.neg.ennreal_ofReal
    refine (a1.ennreal_toReal.sub a2.ennreal_toReal).congr ?_
    filter_upwards [hi] with ω hω
    exact (integral_eq_lintegral_pos_part_sub_lintegral_neg_part hω).symm
  have hintg : ∀ n, ∀ᵐ ω ∂P, Integrable (g n) (N ω) := fun n => by
    filter_upwards [hint] with ω hω
    refine (hω.abs.const_mul 2).mono' (g n).measurable.aestronglyMeasurable (ae_of_all _ fun x => ?_)
    exact gle n x
  have L : Tendsto (fun n => ∫ ω, e (∫ x, g n x ∂N ω) ∂P) atTop (𝓝 (∫ ω, e (∫ x, F x ∂N ω) ∂P)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => 1) (fun n => ?_) (integrable_const _) (fun n => ?_) ?_
    · exact (continuous_e.measurable.comp_aemeasurable (mint (g n).measurable (hintg n))).aestronglyMeasurable
    · exact ae_of_all _ fun ω => (norm_e _).le
    · filter_upwards [hint] with ω hω
      refine (continuous_e.tendsto _).comp ?_
      refine tendsto_integral_of_dominated_convergence (fun x => 2 * |F x|) (fun n => (g n).measurable.aestronglyMeasurable)
        (hω.abs.const_mul 2) (fun n => ae_of_all _ fun x => gle n x) (ae_of_all _ glim)
  have Rr : Tendsto (fun n => ∫ x, (1 - e (g n x)) ∂M) atTop (𝓝 (∫ x, (1 - e (F x)) ∂M)) := by
    refine tendsto_integral_of_dominated_convergence (fun x => 4 * min 1 |F x|) (fun n => ?_) (hbase.const_mul 4) (fun n => ?_) ?_
    · exact ((continuous_const.sub continuous_e).measurable.comp (g n).measurable).aestronglyMeasurable
    · refine ae_of_all _ fun x => (norm_one_sub_e _).trans ?_
      have : min 1 |g n x| ≤ 2 * min 1 |F x| := by
        rcases min_cases (1 : ℝ) |F x| with ⟨c, _⟩ | ⟨c, _⟩ <;> rw [c]
        · linarith [min_le_left (1 : ℝ) |g n x|]
        · exact (min_le_right _ _).trans (gle n x)
      linarith
    · exact ae_of_all _ fun x => ((continuous_const.sub continuous_e).tendsto _).comp (glim x)
  refine tendsto_nhds_unique L ?_
  simp_rw [fun n => char_simple h (g n) (gfin n)]
  exact (Complex.continuous_exp.tendsto _).comp Rr.neg

end MoT.Weld.WedgePoisson
