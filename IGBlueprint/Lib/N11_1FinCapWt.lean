import IGBlueprint.Lib.N2_2Law
import Mathlib.Probability.Independence.Basic
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Function.LpSpace.Complete

/-! # Node 11.1, `CapDensity`: a density which depends on one part only

In two experiments a pair `(A, B)` is observed. If in both experiments `A` is the sum of a variable with a
fixed Gaussian law, independent of `B`, and of a fixed function of `B`, then the two laws of `(A, B)` differ
by the density of the laws of `B` (`weight_of_split`). The function is a limit of measurable functions. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology Set Complex
open scoped ENNReal

namespace IGBlueprint.Lib.N11_1FinCap

/-- A family of real functions which generates the sigma-field and is closed under combinations. -/
structure Reads {X I : Type} [m : MeasurableSpace X] (a : I → X → ℝ) : Prop where
  gen : m = MeasurableSpace.comap (fun x i => a i x) MeasurableSpace.pi
  lin : ∀ (J : Finset I) (u : I → ℝ), ∃ c, ∀ x, ∑ i ∈ J, u i * a i x = a c x

variable {X Y I₁ I₂ Ω : Type} [mX : MeasurableSpace X] [mY : MeasurableSpace Y] [MeasurableSpace Ω]
  {a : I₁ → X → ℝ} {b : I₂ → Y → ℝ}

theorem Reads.meas (h : Reads a) (i : I₁) : Measurable (a i) := by
  have : Measurable fun x i => a i x := by
    rw [measurable_iff_comap_le]
    exact h.gen.ge
  exact (measurable_pi_apply i).comp this

theorem Reads.exists_zero (h : Reads a) : ∃ c, ∀ x, a c x = 0 := by
  obtain ⟨c, hc⟩ := h.lin ∅ 0
  exact ⟨c, fun x => by rw [← hc x]; simp⟩

/-- Laws of pairs are determined by the characteristic functions. -/
theorem pair_ext (ha : Reads a) (hb : Reads b) {μ ν : Measure (X × Y)} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν]
    (h : ∀ i j, ∫ p, cexp (I * ((a i p.1 + b j p.2 : ℝ) : ℂ)) ∂μ =
      ∫ p, cexp (I * ((a i p.1 + b j p.2 : ℝ) : ℂ)) ∂ν) : μ = ν := by
  classical
  set f : X × Y → I₁ ⊕ I₂ → ℝ := fun p => Sum.elim (fun i => a i p.1) fun j => b j p.2 with hf
  have hfm : Measurable f := measurable_pi_iff.2 fun s => by
    rcases s with i | j
    · exact (ha.meas i).comp measurable_fst
    · exact (hb.meas j).comp measurable_snd
  have h1 : μ.map f = ν.map f := by
    refine N2_2Law.map_eq_of_cf hfm hfm fun J u => ?_
    obtain ⟨c₁, h1⟩ := ha.lin (J.toLeft) fun i => u (Sum.inl i)
    obtain ⟨c₂, h2⟩ := hb.lin (J.toRight) fun i => u (Sum.inr i)
    have e : ∀ p : X × Y, ∑ i ∈ J, u i * f p i = a c₁ p.1 + b c₂ p.2 := fun p => by
      rw [← h1, ← h2]
      conv_lhs => rw [← Finset.toLeft_disjSum_toRight (u := J)]
      rw [Finset.sum_disjSum]
      rfl
    simp_rw [e]
    exact h c₁ c₂
  have hgen : (Prod.instMeasurableSpace : MeasurableSpace (X × Y)) ≤
      MeasurableSpace.comap f MeasurableSpace.pi := by
    have h3 : Measurable[MeasurableSpace.comap f MeasurableSpace.pi] f := comap_measurable f
    refine sup_le ?_ ?_
    · rw [show mX = MeasurableSpace.comap (fun x i => a i x) MeasurableSpace.pi from ha.gen,
        MeasurableSpace.comap_comp]
      refine Measurable.comap_le ?_
      exact (measurable_pi_iff.2 fun i => measurable_pi_apply (Sum.inl i)).comp h3
    · rw [show mY = MeasurableSpace.comap (fun x i => b i x) MeasurableSpace.pi from hb.gen,
        MeasurableSpace.comap_comp]
      refine Measurable.comap_le ?_
      exact (measurable_pi_iff.2 fun i => measurable_pi_apply (Sum.inr i)).comp h3
  ext s hs
  obtain ⟨B, hB, rfl⟩ := hgen s hs
  rw [← Measure.map_apply hfm hB, ← Measure.map_apply hfm hB, h1]

theorem reads_id : Reads (fun (s : ℝ) (x : ℝ) => s * x) where
  gen := by
    refine le_antisymm ?_ (measurable_iff_comap_le.1 (measurable_pi_iff.2 fun s => by fun_prop))
    have h3 : Measurable[MeasurableSpace.comap (fun x s : ℝ => s * x) MeasurableSpace.pi]
        fun x s : ℝ => s * x := comap_measurable _
    have h4 := (measurable_pi_apply (1 : ℝ)).comp h3
    have h5 : ((fun f : ℝ → ℝ => f 1) ∘ fun x s : ℝ => s * x) = id := by funext x; simp
    rw [h5] at h4
    intro s hs
    exact h4 hs
  lin := fun J u => ⟨∑ i ∈ J, u i * i, fun x => by rw [Finset.sum_mul]; simp_rw [mul_assoc]⟩

theorem norm_cexp_real (x : ℝ) : ‖cexp (I * (x : ℂ))‖ = 1 := by
  rw [mul_comm]; exact norm_exp_ofReal_mul_I x

/-- A limit of variables whose joint characteristic function with `B` splits is independent of `B`. -/
theorem split_int (hb : Reads b) {μ : Measure Ω} [IsProbabilityMeasure μ] {B : Ω → Y} (hB : Measurable B)
    {W : ℕ → Ω → ℝ} (hW : ∀ m, Measurable (W m)) {Z : Ω → ℝ} (hZ : Measurable Z)
    (hl : ∀ᵐ ω ∂μ, Tendsto (fun m => W m ω) atTop (𝓝 (Z ω))) {q : ℝ}
    (h : ∀ (s : ℝ) (c : I₂), Tendsto (fun m => ∫ ω, cexp (I * ((s * W m ω + b c (B ω) : ℝ) : ℂ)) ∂μ) atTop
      (𝓝 (cexp (-(s ^ 2 * q / 2 : ℝ)) * ∫ ω, cexp (I * ((b c (B ω) : ℝ) : ℂ)) ∂μ))) {g : Y → ℂ}
    (hg : Measurable g) :
    ∫ ω, cexp (I * (Z ω : ℂ)) * g (B ω) ∂μ = cexp (-(q / 2 : ℝ)) * ∫ ω, g (B ω) ∂μ := by
  have hbm := hb.meas
  have h1 : ∀ (s : ℝ) (c : I₂), ∫ ω, cexp (I * ((s * Z ω + b c (B ω) : ℝ) : ℂ)) ∂μ =
      cexp (-(s ^ 2 * q / 2 : ℝ)) * ∫ ω, cexp (I * ((b c (B ω) : ℝ) : ℂ)) ∂μ := fun s c => by
    refine tendsto_nhds_unique ?_ (h s c)
    refine tendsto_integral_of_dominated_convergence (fun _ => 1) (fun m => ?_) (integrable_const _)
      (fun m => Eventually.of_forall fun ω => (norm_cexp_real _).le) ?_
    · have := ((hW m).const_mul s).add ((hbm c).comp hB)
      exact (by fun_prop : Continuous fun x : ℝ => cexp (I * (x : ℂ))).measurable.comp this
        |>.aestronglyMeasurable
    · filter_upwards [hl] with ω hω
      exact ((by fun_prop : Continuous fun x : ℝ => cexp (I * ((s * x + b c (B ω) : ℝ) : ℂ))).tendsto
        _).comp hω
  have hZm : IsProbabilityMeasure (μ.map Z) := (Measure.isProbabilityMeasure_map_iff hZ.aemeasurable).2 inferInstance
  have hBm : IsProbabilityMeasure (μ.map B) := (Measure.isProbabilityMeasure_map_iff hB.aemeasurable).2 inferInstance
  have hP : IsProbabilityMeasure (μ.map fun ω => (Z ω, B ω)) :=
    (Measure.isProbabilityMeasure_map_iff (hZ.prodMk hB).aemeasurable).2 inferInstance
  obtain ⟨c₀, hc₀⟩ := hb.exists_zero
  have hZc : ∀ s : ℝ, ∫ x, cexp (I * ((s * x : ℝ) : ℂ)) ∂μ.map Z = cexp (-(s ^ 2 * q / 2 : ℝ)) := fun s => by
    rw [integral_map hZ.aemeasurable (by fun_prop)]
    have := h1 s c₀
    simp only [hc₀, add_zero, ofReal_zero, mul_zero, Complex.exp_zero, integral_const, probReal_univ,
      one_smul, mul_one] at this
    exact this
  have h2 : μ.map (fun ω => (Z ω, B ω)) = (μ.map Z).prod (μ.map B) := by
    refine pair_ext reads_id hb fun s c => ?_
    have hm : Measurable fun p : ℝ × Y => cexp (I * ((s * p.1 + b c p.2 : ℝ) : ℂ)) :=
      (by fun_prop : Continuous fun x : ℝ => cexp (I * (x : ℂ))).measurable.comp
        ((measurable_fst.const_mul s).add ((hbm c).comp measurable_snd))
    rw [integral_map (hZ.prodMk hB).aemeasurable hm.aestronglyMeasurable, h1]
    have e : ∀ p : ℝ × Y, cexp (I * ((s * p.1 + b c p.2 : ℝ) : ℂ)) =
        cexp (I * ((s * p.1 : ℝ) : ℂ)) * cexp (I * ((b c p.2 : ℝ) : ℂ)) := fun p => by
      rw [← Complex.exp_add]; push_cast; ring_nf
    simp_rw [e]
    rw [integral_prod_mul (fun x : ℝ => cexp (I * ((s * x : ℝ) : ℂ)))
      (fun y : Y => cexp (I * ((b c y : ℝ) : ℂ))), hZc, integral_map hB.aemeasurable]
    exact ((by fun_prop : Continuous fun x : ℝ => cexp (I * (x : ℂ))).measurable.comp
      (hbm c)).aestronglyMeasurable
  have hm : Measurable fun p : ℝ × Y => cexp (I * (p.1 : ℂ)) * g p.2 :=
    ((by fun_prop : Continuous fun x : ℝ => cexp (I * (x : ℂ))).measurable.comp measurable_fst).mul
      (hg.comp measurable_snd)
  have e1 := integral_map (μ := μ) (hZ.prodMk hB).aemeasurable hm.aestronglyMeasurable
  have e2 := hZc 1
  simp only [one_mul, one_pow] at e2
  rw [← integral_map hB.aemeasurable hg.aestronglyMeasurable, ← e2,
    ← integral_prod_mul (fun x : ℝ => cexp (I * (x : ℂ))) g, ← h2, e1]

/-- **A density of one part.** -/
theorem weight_of_split {Ω₀ Ω₁ : Type} [MeasurableSpace Ω₀] [MeasurableSpace Ω₁] {μ₀ : Measure Ω₀}
    {μ₁ : Measure Ω₁} [IsProbabilityMeasure μ₀] [IsProbabilityMeasure μ₁] (ha : Reads a) (hb : Reads b)
    {A₀ : Ω₀ → X} {A₁ : Ω₁ → X} {B₀ : Ω₀ → Y} {B₁ : Ω₁ → Y} (hA₀ : Measurable A₀) (hA₁ : Measurable A₁)
    (hB₀ : Measurable B₀) (hB₁ : Measurable B₁) {D : Y → ℝ≥0∞} (hD : Measurable D) (hD' : ∀ y, D y ≠ ⊤)
    (hBD : μ₁.map B₁ = (μ₀.map B₀).withDensity D)
    (h : ∀ i, ∃ (q : ℝ) (G : ℕ → Y → ℝ) (W₀ : ℕ → Ω₀ → ℝ) (W₁ : ℕ → Ω₁ → ℝ) (Z₀ : Ω₀ → ℝ) (Z₁ : Ω₁ → ℝ),
      (∀ m, Measurable (G m)) ∧ (∀ m, Measurable (W₀ m)) ∧ (∀ m, Measurable (W₁ m)) ∧
      Measurable Z₀ ∧ Measurable Z₁ ∧
      (∀ᵐ ω ∂μ₀, Tendsto (fun m => W₀ m ω) atTop (𝓝 (Z₀ ω))) ∧
      (∀ᵐ ω ∂μ₁, Tendsto (fun m => W₁ m ω) atTop (𝓝 (Z₁ ω))) ∧
      (∀ ω, Tendsto (fun m => a i (A₀ ω) - W₀ m ω - G m (B₀ ω)) atTop (𝓝 0)) ∧
      (∀ ω, Tendsto (fun m => a i (A₁ ω) - W₁ m ω - G m (B₁ ω)) atTop (𝓝 0)) ∧
      (∀ (s : ℝ) (c : I₂), Tendsto (fun m => ∫ ω, cexp (I * ((s * W₀ m ω + b c (B₀ ω) : ℝ) : ℂ)) ∂μ₀) atTop
        (𝓝 (cexp (-(s ^ 2 * q / 2 : ℝ)) * ∫ ω, cexp (I * ((b c (B₀ ω) : ℝ) : ℂ)) ∂μ₀))) ∧
      ∀ (s : ℝ) (c : I₂), Tendsto (fun m => ∫ ω, cexp (I * ((s * W₁ m ω + b c (B₁ ω) : ℝ) : ℂ)) ∂μ₁) atTop
        (𝓝 (cexp (-(s ^ 2 * q / 2 : ℝ)) * ∫ ω, cexp (I * ((b c (B₁ ω) : ℝ) : ℂ)) ∂μ₁))) :
    μ₁.map (fun ω => (A₁ ω, B₁ ω)) = (μ₀.map fun ω => (A₀ ω, B₀ ω)).withDensity fun p => D p.2 := by
  have hcm : Measurable fun x : ℝ => cexp (I * (x : ℂ)) :=
    (by fun_prop : Continuous fun x : ℝ => cexp (I * (x : ℂ))).measurable
  -- the characteristic function against a function of `B`
  have key : ∀ i, ∃ (q : ℝ) (L : Y → ℝ), Measurable L ∧
      (∀ g : Y → ℂ, Measurable g → ∫ ω, cexp (I * (a i (A₀ ω) : ℂ)) * g (B₀ ω) ∂μ₀ =
        cexp (-(q / 2 : ℝ)) * ∫ ω, cexp (I * (L (B₀ ω) : ℂ)) * g (B₀ ω) ∂μ₀) ∧
      ∀ g : Y → ℂ, Measurable g → ∫ ω, cexp (I * (a i (A₁ ω) : ℂ)) * g (B₁ ω) ∂μ₁ =
        cexp (-(q / 2 : ℝ)) * ∫ ω, cexp (I * (L (B₁ ω) : ℂ)) * g (B₁ ω) ∂μ₁ := fun i => by
    obtain ⟨q, G, W₀, W₁, Z₀, Z₁, hG, m₀, m₁, hZ₀, hZ₁, l₀, l₁, r₀, r₁, c₀, c₁⟩ := h i
    have hL : Measurable fun y => limsup (fun m => G m y) atTop := Measurable.limsup hG
    refine ⟨q, _, hL, fun g hg => ?_, fun g hg => ?_⟩
    · refine Eq.trans ?_ (split_int hb hB₀ m₀ hZ₀ l₀ c₀ ((hcm.comp hL).mul hg))
      refine integral_congr_ae ?_
      filter_upwards [l₀] with ω hω
      have h1 : Tendsto (fun m => G m (B₀ ω)) atTop (𝓝 (a i (A₀ ω) - Z₀ ω - 0)) :=
        ((tendsto_const_nhds.sub hω).sub (r₀ ω)).congr fun m => by ring
      simp only [Pi.mul_apply, Function.comp_apply]
      rw [h1.limsup_eq, ← mul_assoc, ← Complex.exp_add]
      congr 2
      push_cast
      ring
    · refine Eq.trans ?_ (split_int hb hB₁ m₁ hZ₁ l₁ c₁ ((hcm.comp hL).mul hg))
      refine integral_congr_ae ?_
      filter_upwards [l₁] with ω hω
      have h1 : Tendsto (fun m => G m (B₁ ω)) atTop (𝓝 (a i (A₁ ω) - Z₁ ω - 0)) :=
        ((tendsto_const_nhds.sub hω).sub (r₁ ω)).congr fun m => by ring
      simp only [Pi.mul_apply, Function.comp_apply]
      rw [h1.limsup_eq, ← mul_assoc, ← Complex.exp_add]
      congr 2
      push_cast
      ring
  have hAB₀ : Measurable fun ω => (A₀ ω, B₀ ω) := hA₀.prodMk hB₀
  have hAB₁ : Measurable fun ω => (A₁ ω, B₁ ω) := hA₁.prodMk hB₁
  have hp1 : IsProbabilityMeasure (μ₁.map fun ω => (A₁ ω, B₁ ω)) :=
    (Measure.isProbabilityMeasure_map_iff hAB₁.aemeasurable).2 inferInstance
  have hD2 : Measurable fun p : X × Y => D p.2 := hD.comp measurable_snd
  have hp0 : IsProbabilityMeasure ((μ₀.map fun ω => (A₀ ω, B₀ ω)).withDensity fun p => D p.2) := by
    refine ⟨?_⟩
    have h1 : (μ₁.map B₁) univ = 1 := by rw [Measure.map_apply hB₁ MeasurableSet.univ]; simp
    rw [hBD, withDensity_apply _ MeasurableSet.univ, setLIntegral_univ, lintegral_map hD hB₀] at h1
    rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ,
      lintegral_map hD2 hAB₀]
    exact h1
  refine pair_ext ha hb fun i c => ?_
  obtain ⟨q, L, hL, k₀, k₁⟩ := key i
  have hbc : Measurable fun y => cexp (I * (b c y : ℂ)) := hcm.comp (hb.meas c)
  have hm : Measurable fun p : X × Y => cexp (I * ((a i p.1 + b c p.2 : ℝ) : ℂ)) :=
    hcm.comp (((ha.meas i).comp measurable_fst).add ((hb.meas c).comp measurable_snd))
  have e : ∀ x y, cexp (I * ((a i x + b c y : ℝ) : ℂ)) = cexp (I * (a i x : ℂ)) * cexp (I * (b c y : ℂ)) :=
    fun x y => by rw [← Complex.exp_add]; push_cast; ring_nf
  rw [integral_map hAB₁.aemeasurable hm.aestronglyMeasurable]
  have hDr : Measurable fun y => ((D y).toReal : ℂ) := Complex.measurable_ofReal.comp hD.ennreal_toReal
  have e3 : ∫ p, cexp (I * ((a i p.1 + b c p.2 : ℝ) : ℂ)) ∂((μ₀.map fun ω => (A₀ ω, B₀ ω)).withDensity
      fun p => D p.2) = ∫ ω, cexp (I * (a i (A₀ ω) : ℂ)) *
        (((D (B₀ ω)).toReal : ℂ) * cexp (I * (b c (B₀ ω) : ℂ))) ∂μ₀ := by
    rw [integral_withDensity_eq_integral_toReal_smul hD2
      (Eventually.of_forall fun p => (hD' _).lt_top), integral_map hAB₀.aemeasurable]
    · refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
      simp only [e, real_smul]
      ring
    · exact (hD2.ennreal_toReal.smul hm).aestronglyMeasurable
  have hg : Measurable fun y => ((D y).toReal : ℂ) * cexp (I * (b c y : ℂ)) := hDr.mul hbc
  rw [e3, k₀ _ hg]
  simp_rw [e]
  rw [k₁ _ hbc]
  congr 1
  have hLm : Measurable fun y => cexp (I * (L y : ℂ)) * cexp (I * (b c y : ℂ)) := (hcm.comp hL).mul hbc
  rw [← integral_map (f := fun y => cexp (I * (L y : ℂ)) * cexp (I * (b c y : ℂ))) hB₁.aemeasurable
    hLm.aestronglyMeasurable, hBD, integral_withDensity_eq_integral_toReal_smul hD
      (Eventually.of_forall fun p => (hD' _).lt_top), integral_map hB₀.aemeasurable]
  · refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
    simp only [real_smul]
    ring
  · exact (hD.ennreal_toReal.smul hLm).aestronglyMeasurable

end IGBlueprint.Lib.N11_1FinCap
