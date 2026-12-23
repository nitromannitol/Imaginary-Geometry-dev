import IGBlueprint.Lib.N7_1Field
import IGBlueprint.Lib.N5_3GapLawMatch
import IGBlueprint.Lib.N24_4
import IGBlueprint.Lib.N29_2C
import IGBlueprint.Lib.N4_6
import Mathlib.MeasureTheory.Measure.LevyConvergence

/-! The dilation `h ↦ h(4 φ(2 ·))` of the bare word field is mixing, so
dilation invariant events of the bare field have probability zero or one. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory Complex
open scoped NNReal ENNReal Real BoundedContinuousFunction ComplexConjugate RealInnerProductSpace

namespace IGBlueprint.Lib.N36_3
open IGBlueprint

section Gauss
variable {Ω ι κ : Type} [MeasurableSpace Ω] [Fintype ι] [Fintype κ]

/-- Two parts of a Gaussian vector whose cross covariances vanish in the limit
become independent against bounded continuous functions. -/
theorem tendsto_integral_mul_of_gaussian (P : Measure Ω) [IsProbabilityMeasure P]
    (X : Ω → ι → ℝ) (Y : ℕ → Ω → κ → ℝ) (hX : Measurable X) (hY : ∀ n, Measurable (Y n))
    (hg : ∀ n, HasGaussianLaw (fun ω => Sum.elim (X ω) (Y n ω)) P)
    (hlaw : ∀ n, P.map (Y n) = P.map (Y 0))
    (hcov : ∀ i j, Tendsto (fun n => cov[fun ω => X ω i, fun ω => Y n ω j; P]) atTop (𝓝 0))
    (f : (ι → ℝ) →ᵇ ℝ) (g : (κ → ℝ) →ᵇ ℝ) :
    Tendsto (fun n => ∫ ω, f (X ω) * g (Y n ω) ∂P) atTop
      (𝓝 ((∫ ω, f (X ω) ∂P) * ∫ ω, g (Y 0 ω) ∂P)) := by
  classical
  have hXi : ∀ i, MemLp (fun ω => X ω i) 2 P := fun i => by
    have h := (hg 0).map_fun (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ⊕ κ => ℝ) (Sum.inl i))
    exact h.memLp_two
  have hYj : ∀ n j, MemLp (fun ω => Y n ω j) 2 P := fun n j => by
    have h := (hg n).map_fun (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ⊕ κ => ℝ) (Sum.inr j))
    exact h.memLp_two
  let Z : ℕ → Ω → EuclideanSpace ℝ (ι ⊕ κ) := fun n ω => WithLp.toLp 2 (Sum.elim (X ω) (Y n ω))
  let J : (ι → ℝ) × (κ → ℝ) → EuclideanSpace ℝ (ι ⊕ κ) := fun p => WithLp.toLp 2 (Sum.elim p.1 p.2)
  have hJ : Measurable J := by
    refine (WithLp.measurable_toLp 2 _).comp (measurable_pi_iff.2 fun k => ?_)
    cases k with
    | inl i => exact (measurable_pi_apply i).comp measurable_fst
    | inr j => exact (measurable_pi_apply j).comp measurable_snd
  have hZ : ∀ n, Measurable (Z n) := fun n => hJ.comp (hX.prodMk (hY n))
  haveI : IsProbabilityMeasure (P.map X) := (Measure.isProbabilityMeasure_map_iff hX.aemeasurable).2 inferInstance
  haveI : IsProbabilityMeasure (P.map (Y 0)) := (Measure.isProbabilityMeasure_map_iff (hY 0).aemeasurable).2 inferInstance
  let ν : Measure (EuclideanSpace ℝ (ι ⊕ κ)) := ((P.map X).prod (P.map (Y 0))).map J
  haveI : IsProbabilityMeasure ν := (Measure.isProbabilityMeasure_map_iff hJ.aemeasurable).2 inferInstance
  haveI : ∀ n, IsProbabilityMeasure (P.map (Z n)) :=
    fun n => (Measure.isProbabilityMeasure_map_iff (hZ n).aemeasurable).2 inferInstance
  let μn : ℕ → ProbabilityMeasure (EuclideanSpace ℝ (ι ⊕ κ)) := fun n => ⟨P.map (Z n), inferInstance⟩
  have hweak : Tendsto μn atTop (𝓝 ⟨ν, inferInstance⟩) := by
    refine ProbabilityMeasure.tendsto_iff_tendsto_charFun.2 fun t => ?_
    change Tendsto (fun n => charFun (P.map (Z n)) t) atTop (𝓝 (charFun ν t))
    set A : Ω → ℝ := fun ω => ∑ i, t (Sum.inl i) * X ω i with hA
    set B : ℕ → Ω → ℝ := fun n ω => ∑ j, t (Sum.inr j) * Y n ω j with hB
    have hAm : Measurable A := by
      refine Finset.measurable_sum _ fun i _ => measurable_const.mul ((measurable_pi_apply i).comp hX)
    have hBm : ∀ n, Measurable (B n) := fun n =>
      Finset.measurable_sum _ fun j _ => measurable_const.mul ((measurable_pi_apply j).comp (hY n))
    have hA2 : MemLp A 2 P := memLp_finsetSum _ fun i _ => (hXi i).const_mul _
    have hB2 : ∀ n, MemLp (B n) 2 P := fun n => memLp_finsetSum _ fun j _ => (hYj n j).const_mul _
    have hinner : ∀ n ω, ⟪Z n ω, t⟫ = A ω + B n ω := fun n ω => by
      rw [PiLp.inner_apply, Fintype.sum_sum_type]
      simp [Z, A, B]
    let e : ((κ → ℝ)) → ℝ := fun y => ∑ j, t (Sum.inr j) * y j
    have he : Measurable e :=
      Finset.measurable_sum _ fun j _ => measurable_const.mul (measurable_pi_apply j)
    have hBlaw : ∀ n, P.map (B n) = P.map (B 0) := fun n => by
      have h1 : ∀ m, P.map (B m) = (P.map (Y m)).map e := fun m => by
        rw [Measure.map_map he (hY m)]; rfl
      rw [h1, h1 0, hlaw n]
    have hBint : ∀ n, ∫ ω, B n ω ∂P = ∫ ω, B 0 ω ∂P := fun n => by
      have h := congrArg (fun μ : Measure ℝ => ∫ x, x ∂μ) (hBlaw n)
      rw [integral_map (hBm n).aemeasurable (by fun_prop),
        integral_map (hBm 0).aemeasurable (by fun_prop)] at h
      exact h
    have hBvar : ∀ n, Var[B n; P] = Var[B 0; P] := fun n => by
      rw [← variance_id_map (hBm n).aemeasurable, ← variance_id_map (hBm 0).aemeasurable, hBlaw n]
    have hgauss : ∀ W : Ω → ℝ, HasGaussianLaw W P → Measurable W →
        ∫ ω, cexp (W ω * I) ∂P = cexp ((∫ ω, W ω ∂P : ℝ) * I - (Var[W; P] : ℝ) / 2) := by
      intro W hW hWm
      haveI := hW.isGaussian_map
      have h1 : charFun (P.map W) 1 = ∫ ω, cexp (W ω * I) ∂P := by
        rw [charFun_apply_real, integral_map hWm.aemeasurable (by fun_prop)]
        simp
      rw [← h1, IsGaussian.eq_gaussianReal (P.map W), charFun_gaussianReal]
      have hm : ∫ x, id x ∂P.map W = ∫ ω, W ω ∂P :=
        integral_map hWm.aemeasurable aestronglyMeasurable_id
      have hv : Var[id; P.map W] = Var[W; P] := variance_id_map hWm.aemeasurable
      have hv0 : 0 ≤ Var[W; P] := variance_nonneg _ _
      simp only [id] at hm hv
      congr 1
      simp [hm, hv, Real.coe_toNNReal _ hv0]
      all_goals infer_instance
    have hsum : ∀ n, HasGaussianLaw (fun ω => A ω + B n ω) P := fun n => by
      let L : (ι ⊕ κ → ℝ) →L[ℝ] ℝ := ∑ k, t k • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ => ℝ) k
      have h := (hg n).map_fun L
      refine h.congr (Eventually.of_forall fun ω => ?_)
      simp [L, A, B, Fintype.sum_sum_type]
    have hAg : HasGaussianLaw A P := by
      let L : (ι ⊕ κ → ℝ) →L[ℝ] ℝ :=
        ∑ i, t (Sum.inl i) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ => ℝ) (Sum.inl i)
      refine ((hg 0).map_fun L).congr (Eventually.of_forall fun ω => ?_)
      simp [L, A]
    have hBg : HasGaussianLaw (B 0) P := by
      let L : (ι ⊕ κ → ℝ) →L[ℝ] ℝ :=
        ∑ j, t (Sum.inr j) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ => ℝ) (Sum.inr j)
      refine ((hg 0).map_fun L).congr (Eventually.of_forall fun ω => ?_)
      simp [L, B]
    have hcovAB : Tendsto (fun n => cov[A, B n; P]) atTop (𝓝 0) := by
      have h : ∀ n, cov[A, B n; P] = ∑ i, ∑ j, t (Sum.inl i) * (t (Sum.inr j) *
          cov[fun ω => X ω i, fun ω => Y n ω j; P]) := fun n => by
        rw [hA, hB]
        rw [covariance_fun_sum_fun_sum (fun i => (hXi i).const_mul _) (fun j => (hYj n j).const_mul _)]
        simp only [covariance_const_mul_left, covariance_const_mul_right]
        exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
      simp_rw [h]
      have : Tendsto (fun n => ∑ i, ∑ j, t (Sum.inl i) * (t (Sum.inr j) *
          cov[fun ω => X ω i, fun ω => Y n ω j; P])) atTop
          (𝓝 (∑ i : ι, ∑ j : κ, t (Sum.inl i) * (t (Sum.inr j) * 0))) :=
        tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ =>
          ((hcov i j).const_mul _).const_mul _
      simpa using this
    have hn : ∀ n, charFun (P.map (Z n)) t =
        cexp ((((∫ ω, A ω ∂P) + ∫ ω, B 0 ω ∂P : ℝ) : ℂ) * I -
          ((Var[A; P] + 2 * cov[A, B n; P] + Var[B 0; P] : ℝ) : ℂ) / 2) := by
      intro n
      rw [charFun_apply, integral_map (hZ n).aemeasurable (by fun_prop)]
      simp_rw [hinner]
      rw [hgauss _ (hsum n) (hAm.add (hBm n))]
      have h1 : ∫ ω, A ω + B n ω ∂P = (∫ ω, A ω ∂P) + ∫ ω, B 0 ω ∂P := by
        rw [integral_add (hA2.integrable one_le_two) ((hB2 n).integrable one_le_two), hBint n]
      have h2 : Var[fun ω => A ω + B n ω; P] = Var[A; P] + 2 * cov[A, B n; P] + Var[B 0; P] := by
        rw [variance_fun_add hA2 (hB2 n), hBvar n]
      rw [h1, h2]
    have hν : charFun ν t =
        cexp ((((∫ ω, A ω ∂P) + ∫ ω, B 0 ω ∂P : ℝ) : ℂ) * I -
          ((Var[A; P] + Var[B 0; P] : ℝ) : ℂ) / 2) := by
      let a : (ι → ℝ) → ℝ := fun x => ∑ i, t (Sum.inl i) * x i
      have ha : Measurable a :=
        Finset.measurable_sum _ fun i _ => measurable_const.mul (measurable_pi_apply i)
      have hJin : ∀ p : (ι → ℝ) × (κ → ℝ),
          cexp (⟪J p, t⟫ * I) = cexp (a p.1 * I) * cexp (e p.2 * I) := fun p => by
        have : ⟪J p, t⟫ = a p.1 + e p.2 := by
          rw [PiLp.inner_apply, Fintype.sum_sum_type]
          simp [J, a, e]
        rw [this, ← Complex.exp_add]
        push_cast
        ring_nf
      rw [charFun_apply, integral_map hJ.aemeasurable (by fun_prop)]
      simp_rw [hJin]
      rw [integral_prod_mul (fun x => cexp (a x * I)) (fun y => cexp (e y * I)),
        integral_map hX.aemeasurable (by fun_prop), integral_map (hY 0).aemeasurable (by fun_prop)]
      change (∫ ω, cexp (A ω * I) ∂P) * (∫ ω, cexp (B 0 ω * I) ∂P) = _
      rw [hgauss A hAg hAm, hgauss (B 0) hBg (hBm 0), ← Complex.exp_add]
      congr 1
      push_cast
      ring
    rw [hν]
    simp_rw [hn]
    have h0 : Tendsto (fun n => Var[A; P] + 2 * cov[A, B n; P] + Var[B 0; P]) atTop
        (𝓝 (Var[A; P] + Var[B 0; P])) := by
      have := ((hcovAB.const_mul 2).const_add (Var[A; P])).add_const (Var[B 0; P])
      simpa using this
    exact (Complex.continuous_exp.tendsto _).comp
      (tendsto_const_nhds.sub (((Complex.continuous_ofReal.tendsto _).comp h0).div_const 2))
  have hF : Continuous fun z : EuclideanSpace ℝ (ι ⊕ κ) =>
      f (fun i => z (Sum.inl i)) * g (fun j => z (Sum.inr j)) := by
    refine (f.continuous.comp ?_).mul (g.continuous.comp ?_) <;>
      exact continuous_pi fun _ => PiLp.continuous_apply 2 _ _
  let F : EuclideanSpace ℝ (ι ⊕ κ) →ᵇ ℝ := BoundedContinuousFunction.ofNormedAddCommGroup _ hF
    (‖f‖ * ‖g‖) fun z => by
      rw [norm_mul]
      exact mul_le_mul (f.norm_coe_le_norm _) (g.norm_coe_le_norm _) (norm_nonneg _) (norm_nonneg _)
  have h := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1 hweak F
  have h1 : ∀ n, ∫ z, F z ∂(μn n : Measure _) = ∫ ω, f (X ω) * g (Y n ω) ∂P := fun n =>
    integral_map (hZ n).aemeasurable F.continuous.aestronglyMeasurable
  have h2 : ∫ z, F z ∂ν = (∫ ω, f (X ω) ∂P) * ∫ ω, g (Y 0 ω) ∂P := by
    rw [show ν = ((P.map X).prod (P.map (Y 0))).map J from rfl,
      integral_map hJ.aemeasurable F.continuous.aestronglyMeasurable]
    change (∫ p, f p.1 * g p.2 ∂(P.map X).prod (P.map (Y 0))) = _
    rw [integral_prod_mul (fun x => f x) (fun y => g y),
      integral_map hX.aemeasurable f.continuous.aestronglyMeasurable,
      integral_map (hY 0).aemeasurable g.continuous.aestronglyMeasurable]
  simp_rw [h1] at h
  change Tendsto _ atTop (𝓝 (∫ z, F z ∂ν)) at h
  rwa [h2] at h

/-- A measurable event is approximated in `L¹` by a continuous function with values in `[0,1]`. -/
theorem exists_unit_continuous_approx {α : Type} [MeasurableSpace α] [TopologicalSpace α]
    [TopologicalSpace.PseudoMetrizableSpace α] [BorelSpace α] (μ : Measure α) [IsFiniteMeasure μ]
    {S : Set α} (hS : MeasurableSet S) {ε : ℝ} (hε : 0 < ε) :
    ∃ f : α →ᵇ ℝ, (∀ x, f x ∈ Icc (0 : ℝ) 1) ∧ ∫ x, |S.indicator (fun _ => (1 : ℝ)) x - f x| ∂μ ≤ ε := by
  have hi : Integrable (S.indicator fun _ => (1 : ℝ)) μ := (integrable_const 1).indicator hS
  obtain ⟨g, hg, hgi⟩ := hi.exists_boundedContinuous_integral_sub_le hε
  have hc : Continuous fun x => max 0 (min 1 (g x)) :=
    continuous_const.max (continuous_const.min g.continuous)
  have h01 : ∀ x, max 0 (min 1 (g x)) ∈ Icc (0 : ℝ) 1 := fun x =>
    ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  refine ⟨BoundedContinuousFunction.ofNormedAddCommGroup _ hc 1 fun x => by
    rw [Real.norm_eq_abs, abs_of_nonneg (h01 x).1]; exact (h01 x).2, h01, le_trans ?_ hg⟩
  have hfi : Integrable (fun x => max 0 (min 1 (g x))) μ :=
    Integrable.of_bound hc.aestronglyMeasurable 1 (Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs, abs_of_nonneg (h01 x).1]; exact (h01 x).2)
  refine integral_mono (hi.sub hfi).abs (hi.sub hgi).norm fun x => ?_
  change |S.indicator (fun _ => (1 : ℝ)) x - max 0 (min 1 (g x))| ≤
    ‖S.indicator (fun _ => (1 : ℝ)) x - g x‖
  have h : S.indicator (fun _ => (1 : ℝ)) x = 0 ∨ S.indicator (fun _ => (1 : ℝ)) x = 1 := by
    by_cases hx : x ∈ S
    · exact Or.inr (indicator_of_mem hx _)
    · exact Or.inl (indicator_of_notMem hx _)
  rw [Real.norm_eq_abs]
  rcases h with h | h <;> rw [h]
  · rw [zero_sub, zero_sub, abs_neg, abs_neg, abs_of_nonneg (h01 x).1]
    exact max_le (abs_nonneg _) ((min_le_right _ _).trans (le_abs_self _))
  · rw [abs_of_nonneg (by linarith [(h01 x).2])]
    have h1 : min 1 (g x) ≤ max 0 (min 1 (g x)) := le_max_right _ _
    rcases le_total (g x) 1 with hg1 | hg1
    · rw [min_eq_right hg1] at h1 ⊢
      rw [abs_of_nonneg (by linarith : (0 : ℝ) ≤ 1 - g x)]
      linarith
    · rw [min_eq_left hg1, max_eq_right zero_le_one, sub_self]
      exact abs_nonneg _

/-- Mixing of two parts of a Gaussian vector for all measurable events. -/
theorem tendsto_joint_of_gaussian (P : Measure Ω) [IsProbabilityMeasure P]
    (X : Ω → ι → ℝ) (Y : ℕ → Ω → κ → ℝ) (hX : Measurable X) (hY : ∀ n, Measurable (Y n))
    (hg : ∀ n, HasGaussianLaw (fun ω => Sum.elim (X ω) (Y n ω)) P)
    (hlaw : ∀ n, P.map (Y n) = P.map (Y 0))
    (hcov : ∀ i j, Tendsto (fun n => cov[fun ω => X ω i, fun ω => Y n ω j; P]) atTop (𝓝 0))
    {S : Set (ι → ℝ)} (hS : MeasurableSet S) {T : Set (κ → ℝ)} (hT : MeasurableSet T) :
    Tendsto (fun n => P.real (X ⁻¹' S ∩ (Y n) ⁻¹' T)) atTop
      (𝓝 (P.real (X ⁻¹' S) * P.real ((Y 0) ⁻¹' T))) := by
  refine Metric.tendsto_atTop.2 fun ε hε => ?_
  haveI : IsProbabilityMeasure (P.map X) := (Measure.isProbabilityMeasure_map_iff hX.aemeasurable).2 inferInstance
  haveI : IsProbabilityMeasure (P.map (Y 0)) := (Measure.isProbabilityMeasure_map_iff (hY 0).aemeasurable).2 inferInstance
  obtain ⟨f, hf01, hf⟩ := exists_unit_continuous_approx (P.map X) hS (show 0 < ε / 8 by linarith)
  obtain ⟨g, hg01, hg'⟩ := exists_unit_continuous_approx (P.map (Y 0)) hT (show 0 < ε / 8 by linarith)
  set iS : (ι → ℝ) → ℝ := S.indicator fun _ => 1 with hiS
  set iT : (κ → ℝ) → ℝ := T.indicator fun _ => 1 with hiT
  have hiSm : Measurable iS := measurable_const.indicator hS
  have hiTm : Measurable iT := measurable_const.indicator hT
  have h01S : ∀ x, iS x ∈ Icc (0 : ℝ) 1 := fun x => by
    by_cases hx : x ∈ S <;> simp [hiS, hx]
  have h01T : ∀ x, iT x ∈ Icc (0 : ℝ) 1 := fun x => by
    by_cases hx : x ∈ T <;> simp [hiT, hx]
  have bnd : ∀ {φ : Ω → ℝ}, Measurable φ → (∀ ω, |φ ω| ≤ 2) → Integrable φ P := fun hm hb =>
    Integrable.of_bound hm.aestronglyMeasurable 2 (Eventually.of_forall fun ω => by
      rw [Real.norm_eq_abs]; exact hb ω)
  have abs01 : ∀ {a b : ℝ}, a ∈ Icc (0 : ℝ) 1 → b ∈ Icc (0 : ℝ) 1 → |a - b| ≤ 2 := by
    intro a b ha hb
    rw [abs_le]
    exact ⟨by linarith [ha.1, hb.2], by linarith [ha.2, hb.1]⟩
  have b1 : ∀ {a : ℝ}, a ∈ Icc (0 : ℝ) 1 → |a| ≤ 2 := fun ha => by
    rw [abs_of_nonneg ha.1]; linarith [ha.2]
  have hfX : Measurable fun ω => f (X ω) := f.continuous.measurable.comp hX
  have hgY : ∀ n, Measurable fun ω => g (Y n ω) := fun n => g.continuous.measurable.comp (hY n)
  have hSX : Measurable fun ω => iS (X ω) := hiSm.comp hX
  have hTY : ∀ n, Measurable fun ω => iT (Y n ω) := fun n => hiTm.comp (hY n)
  have eS : ∫ ω, |iS (X ω) - f (X ω)| ∂P ≤ ε / 8 := by
    have hm : AEStronglyMeasurable (fun x => |iS x - f x|) (P.map X) :=
      (hiSm.sub f.continuous.measurable).norm.aestronglyMeasurable
    have h := hf
    rwa [integral_map hX.aemeasurable hm] at h
  have eT : ∀ n, ∫ ω, |iT (Y n ω) - g (Y n ω)| ∂P ≤ ε / 8 := fun n => by
    have hm : AEStronglyMeasurable (fun y => |iT y - g y|) (P.map (Y 0)) :=
      (hiTm.sub g.continuous.measurable).norm.aestronglyMeasurable
    have h := hg'
    rw [← hlaw n] at h hm
    rwa [integral_map (hY n).aemeasurable hm] at h
  have hdS : Integrable (fun ω => |iS (X ω) - f (X ω)|) P :=
    bnd (hSX.sub hfX).norm fun ω => by
      rw [abs_abs]; exact abs01 (h01S _) (hf01 _)
  have hdT : ∀ n, Integrable (fun ω => |iT (Y n ω) - g (Y n ω)|) P := fun n =>
    bnd ((hTY n).sub (hgY n)).norm fun ω => by
      rw [abs_abs]; exact abs01 (h01T _) (hg01 _)
  have hreal : ∀ (A : Set Ω), MeasurableSet A → P.real A = ∫ ω, A.indicator (fun _ => (1 : ℝ)) ω ∂P :=
    fun A hA => by rw [integral_indicator_const _ hA, smul_eq_mul, mul_one]
  have hjoint : ∀ n, |P.real (X ⁻¹' S ∩ (Y n) ⁻¹' T) - ∫ ω, f (X ω) * g (Y n ω) ∂P| ≤ ε / 4 := by
    intro n
    have hind : ∀ ω, (X ⁻¹' S ∩ (Y n) ⁻¹' T).indicator (fun _ => (1 : ℝ)) ω =
        iS (X ω) * iT (Y n ω) := fun ω => by
      by_cases h1 : X ω ∈ S <;> by_cases h2 : Y n ω ∈ T <;> simp [hiS, hiT, h1, h2]
    rw [hreal _ ((hX hS).inter (hY n hT))]
    simp_rw [hind]
    have i1 : Integrable (fun ω => iS (X ω) * iT (Y n ω)) P := bnd (hSX.mul (hTY n)) fun ω =>
      b1 ⟨mul_nonneg (h01S _).1 (h01T _).1, mul_le_one₀ (h01S _).2 (h01T _).1 (h01T _).2⟩
    have i2 : Integrable (fun ω => f (X ω) * g (Y n ω)) P := bnd (hfX.mul (hgY n)) fun ω =>
      b1 ⟨mul_nonneg (hf01 _).1 (hg01 _).1, mul_le_one₀ (hf01 _).2 (hg01 _).1 (hg01 _).2⟩
    rw [← integral_sub i1 i2]
    refine le_trans (abs_integral_le_integral_abs) ?_
    have h : ∫ ω, |iS (X ω) * iT (Y n ω) - f (X ω) * g (Y n ω)| ∂P ≤
        ∫ ω, (|iS (X ω) - f (X ω)| + |iT (Y n ω) - g (Y n ω)|) ∂P := by
      refine integral_mono (i1.sub i2).abs (hdS.add (hdT n)) fun ω => ?_
      change |iS (X ω) * iT (Y n ω) - f (X ω) * g (Y n ω)| ≤ _
      have e : iS (X ω) * iT (Y n ω) - f (X ω) * g (Y n ω) =
          (iS (X ω) - f (X ω)) * iT (Y n ω) + f (X ω) * (iT (Y n ω) - g (Y n ω)) := by ring
      rw [e]
      refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [abs_mul, abs_of_nonneg (h01T _).1]
        exact mul_le_of_le_one_right (abs_nonneg _) (h01T _).2
      · rw [abs_mul, abs_of_nonneg (hf01 _).1]
        exact mul_le_of_le_one_left (abs_nonneg _) (hf01 _).2
    rw [integral_add hdS (hdT n)] at h
    linarith [eT n]
  have hXS : |P.real (X ⁻¹' S) - ∫ ω, f (X ω) ∂P| ≤ ε / 8 := by
    have i1 : Integrable (fun ω => iS (X ω)) P := bnd hSX fun ω => b1 (h01S _)
    have i2 : Integrable (fun ω => f (X ω)) P := bnd hfX fun ω => b1 (hf01 _)
    rw [hreal _ (hX hS), show (fun ω => (X ⁻¹' S).indicator (fun _ => (1 : ℝ)) ω) =
      fun ω => iS (X ω) from rfl, ← integral_sub i1 i2]
    exact abs_integral_le_integral_abs.trans eS
  have hYT : |P.real ((Y 0) ⁻¹' T) - ∫ ω, g (Y 0 ω) ∂P| ≤ ε / 8 := by
    have i1 : Integrable (fun ω => iT (Y 0 ω)) P := bnd (hTY 0) fun ω => b1 (h01T _)
    have i2 : Integrable (fun ω => g (Y 0 ω)) P := bnd (hgY 0) fun ω => b1 (hg01 _)
    rw [hreal _ (hY 0 hT), show (fun ω => ((Y 0) ⁻¹' T).indicator (fun _ => (1 : ℝ)) ω) =
      fun ω => iT (Y 0 ω) from rfl, ← integral_sub i1 i2]
    exact abs_integral_le_integral_abs.trans (eT 0)
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1
    (tendsto_integral_mul_of_gaussian P X Y hX hY hg hlaw hcov f g) (ε / 4) (by linarith)
  refine ⟨N, fun n hn => ?_⟩
  have hf1 : ∫ ω, f (X ω) ∂P ∈ Icc (0 : ℝ) 1 := by
    refine ⟨integral_nonneg fun ω => (hf01 _).1, ?_⟩
    have := integral_mono (μ := P) (bnd hfX fun ω => b1 (hf01 _)) (integrable_const 1)
      fun ω => (hf01 (X ω)).2
    simpa using this
  have hpS : P.real ((Y 0) ⁻¹' T) ∈ Icc (0 : ℝ) 1 := ⟨measureReal_nonneg, measureReal_le_one⟩
  have hprod : |(∫ ω, f (X ω) ∂P) * (∫ ω, g (Y 0 ω) ∂P) -
      P.real (X ⁻¹' S) * P.real ((Y 0) ⁻¹' T)| ≤ ε / 4 := by
    have e : (∫ ω, f (X ω) ∂P) * (∫ ω, g (Y 0 ω) ∂P) - P.real (X ⁻¹' S) * P.real ((Y 0) ⁻¹' T) =
        (∫ ω, f (X ω) ∂P) * ((∫ ω, g (Y 0 ω) ∂P) - P.real ((Y 0) ⁻¹' T)) +
          ((∫ ω, f (X ω) ∂P) - P.real (X ⁻¹' S)) * P.real ((Y 0) ⁻¹' T) := by ring
    rw [e]
    refine (abs_add_le _ _).trans ?_
    have h1 : |(∫ ω, f (X ω) ∂P) * ((∫ ω, g (Y 0 ω) ∂P) - P.real ((Y 0) ⁻¹' T))| ≤ ε / 8 := by
      rw [abs_mul, abs_of_nonneg hf1.1, abs_sub_comm]
      exact (mul_le_of_le_one_left (abs_nonneg _) hf1.2).trans hYT
    have h2 : |((∫ ω, f (X ω) ∂P) - P.real (X ⁻¹' S)) * P.real ((Y 0) ⁻¹' T)| ≤ ε / 8 := by
      rw [abs_mul, abs_of_nonneg hpS.1, abs_sub_comm]
      exact (mul_le_of_le_one_right (abs_nonneg _) hpS.2).trans hXS
    linarith
  have h3 := hN n hn
  have h4 := hjoint n
  rw [Real.dist_eq] at h3 ⊢
  have h5 := abs_sub_le (P.real (X ⁻¹' S ∩ (Y n) ⁻¹' T)) (∫ ω, f (X ω) * g (Y n ω) ∂P)
    (P.real (X ⁻¹' S) * P.real ((Y 0) ⁻¹' T))
  have h6 := abs_sub_le (∫ ω, f (X ω) * g (Y n ω) ∂P) ((∫ ω, f (X ω) ∂P) * ∫ ω, g (Y 0 ω) ∂P)
    (P.real (X ⁻¹' S) * P.real ((Y 0) ⁻¹' T))
  linarith

end Gauss
end IGBlueprint.Lib.N36_3
