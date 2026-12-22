import Mathlib

/-!
# Node 9.4: weak convergence and measures carried by a good set

`weak_good`: laws which converge against bounded Lipschitz tests and are carried by a set `G` converge
against bounded tests which are continuous on `G`. `aem_of_weak`: a family of laws which is continuous on
`G` in this sense is a.e. measurable.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N9_4Fin

section Good

variable {X : Type*} [PseudoMetricSpace X]

/-- Bounded Lipschitz tests. -/
def LipT (f : X → ℝ) : Prop := (∃ K, LipschitzWith K f) ∧ ∃ C, ∀ x, |f x| ≤ C

/-- The largest `j`-Lipschitz function below `f` on `G`, cut at `C`. -/
def lowL (G : Set X) (C : ℝ) (f : X → ℝ) (j : ℕ) (x : X) : ℝ := ⨅ y : G, min C (f y + j * dist x y)

variable {G : Set X} {C : ℝ} {f : X → ℝ}

theorem lowL_bdd (hC : 0 ≤ C) (h0 : ∀ y ∈ G, 0 ≤ f y) (j : ℕ) (x : X) :
    BddBelow (range fun y : G => min C (f y + j * dist x y)) :=
  ⟨0, by rintro _ ⟨y, rfl⟩; exact le_min hC (add_nonneg (h0 y y.2) (by positivity))⟩

theorem lowL_nonneg (hC : 0 ≤ C) (h0 : ∀ y ∈ G, 0 ≤ f y) (j : ℕ) (x : X) : 0 ≤ lowL G C f j x :=
  Real.iInf_nonneg fun y => le_min hC (add_nonneg (h0 y y.2) (by positivity))

theorem lowL_le [Nonempty G] (hC : 0 ≤ C) (h0 : ∀ y ∈ G, 0 ≤ f y) (j : ℕ) (x : X) : lowL G C f j x ≤ C :=
  (ciInf_le (lowL_bdd hC h0 j x) (Classical.arbitrary G)).trans (min_le_left _ _)

theorem lowL_le_f (hC : 0 ≤ C) (h0 : ∀ y ∈ G, 0 ≤ f y) (j : ℕ) {x : X} (hx : x ∈ G) :
    lowL G C f j x ≤ f x :=
  (ciInf_le (lowL_bdd hC h0 j x) ⟨x, hx⟩).trans ((min_le_right _ _).trans (by simp))

theorem lowL_lip [Nonempty G] (hC : 0 ≤ C) (h0 : ∀ y ∈ G, 0 ≤ f y) (j : ℕ) :
    LipschitzWith j (lowL G C f j) := by
  refine LipschitzWith.of_le_add_mul _ fun x x' => ?_
  rw [NNReal.coe_natCast, lowL, lowL, ← sub_le_iff_le_add]
  refine le_ciInf fun y => ?_
  rw [sub_le_iff_le_add]
  refine (ciInf_le (lowL_bdd hC h0 j x) y).trans ?_
  have h1 : dist x y ≤ dist x x' + dist x' y := dist_triangle _ _ _
  have h2 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  have h3 := mul_le_mul_of_nonneg_left h1 h2
  have h4 : 0 ≤ (j : ℝ) * dist x x' := by positivity
  rcases min_cases C (f y + j * dist x' y) with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h]
  · exact (min_le_left _ _).trans (by linarith)
  · exact (min_le_right _ _).trans (by linarith)

theorem lowL_tendsto (hC : 0 ≤ C) (h0 : ∀ y ∈ G, 0 ≤ f y) (h1 : ∀ y ∈ G, f y ≤ C)
    (hf : ContinuousOn f G) {x : X} (hx : x ∈ G) :
    Tendsto (fun j => lowL G C f j x) atTop (𝓝 (f x)) := by
  have : Nonempty G := ⟨⟨x, hx⟩⟩
  refine tendsto_order.2 ⟨fun a ha => ?_, fun a ha => .of_forall fun j => (lowL_le_f hC h0 j hx).trans_lt ha⟩
  obtain ⟨b, hab, hb⟩ := exists_between ha
  obtain ⟨δ, hδ, h2⟩ := Metric.continuousOn_iff.1 hf x hx (f x - b) (by linarith)
  obtain ⟨N, hN⟩ := exists_nat_gt (C / δ)
  filter_upwards [eventually_ge_atTop N] with j hj
  refine hab.trans_le (le_ciInf fun y => le_min (hb.le.trans (h1 x hx)) ?_)
  rcases lt_or_ge (dist (y : X) x) δ with h | h
  · have h3 := h2 y y.2 h
    rw [Real.dist_eq] at h3
    have h4 := (abs_lt.1 h3).1
    have : 0 ≤ (j : ℝ) * dist x y := by positivity
    linarith
  · rw [dist_comm] at h
    have h3 : C < N * δ := (div_lt_iff₀ hδ).1 hN
    have h4 : (N : ℝ) * δ ≤ j * dist x y :=
      mul_le_mul (by exact_mod_cast hj) h hδ.le (Nat.cast_nonneg _)
    linarith [h0 y y.2, h1 x hx]

variable [MeasurableSpace X] [BorelSpace X]

theorem good_low {ν : ℕ → Measure X} {ν' : Measure X} [∀ n, IsProbabilityMeasure (ν n)]
    [IsProbabilityMeasure ν']
    (h : ∀ g : X → ℝ, LipT g → Tendsto (fun n => ∫ x, g x ∂ν n) atTop (𝓝 (∫ x, g x ∂ν')))
    (hG : ∀ n, ∀ᵐ x ∂ν n, x ∈ G) (hG' : ∀ᵐ x ∂ν', x ∈ G) (hf : ContinuousOn f G) (hC : 0 ≤ C)
    (h0 : ∀ y ∈ G, 0 ≤ f y) (h1 : ∀ y ∈ G, f y ≤ C) {a : ℝ} (ha : a < ∫ x, f x ∂ν') :
    ∀ᶠ n in atTop, a < ∫ x, f x ∂ν n := by
  obtain ⟨x₀, hx₀⟩ := hG'.exists
  have : Nonempty G := ⟨⟨x₀, hx₀⟩⟩
  have hb : ∀ j x, ‖lowL G C f j x‖ ≤ C := fun j x => by
    rw [Real.norm_eq_abs, abs_of_nonneg (lowL_nonneg hC h0 j x)]; exact lowL_le hC h0 j x
  have hm : ∀ {ρ : Measure X}, (∀ᵐ x ∂ρ, x ∈ G) → AEStronglyMeasurable f ρ := fun {ρ} hρ =>
    (aemeasurable_of_tendsto_metrizable_ae atTop
      (fun j => (lowL_lip hC h0 j).continuous.measurable.aemeasurable)
      (hρ.mono fun x hx => lowL_tendsto hC h0 h1 hf hx)).aestronglyMeasurable
  have h2 : Tendsto (fun j => ∫ x, lowL G C f j x ∂ν') atTop (𝓝 (∫ x, f x ∂ν')) :=
    tendsto_integral_of_dominated_convergence (fun _ => C)
      (fun j => (lowL_lip hC h0 j).continuous.measurable.aestronglyMeasurable) (integrable_const C)
      (fun j => .of_forall (hb j)) (hG'.mono fun x hx => lowL_tendsto hC h0 h1 hf hx)
  obtain ⟨j, hj⟩ := (h2.eventually (lt_mem_nhds ha)).exists
  have h3 := h (lowL G C f j) ⟨⟨_, lowL_lip hC h0 j⟩, C, fun x => hb j x⟩
  filter_upwards [h3.eventually (lt_mem_nhds hj)] with n hn
  refine hn.trans_le (integral_mono_ae ?_ ?_ ((hG n).mono fun x hx => lowL_le_f hC h0 j hx))
  · exact Integrable.of_bound (lowL_lip hC h0 j).continuous.measurable.aestronglyMeasurable C
      (.of_forall (hb j))
  · exact Integrable.of_bound (hm (hG n)) C ((hG n).mono fun x hx => by
      rw [Real.norm_eq_abs, abs_of_nonneg (h0 x hx)]; exact h1 x hx)

/-- A bounded function continuous on a set of full measure is integrable. -/
theorem good_int {ν : Measure X} [IsProbabilityMeasure ν] (hG : ∀ᵐ x ∂ν, x ∈ G) (hf : ContinuousOn f G)
    (hC : ∀ x ∈ G, |f x| ≤ C) : Integrable f ν := by
  obtain ⟨x₀, hx₀⟩ := hG.exists
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC x₀ hx₀)
  have h0 : ∀ y ∈ G, 0 ≤ (fun x => f x + C) y := fun y hy => by
    have := (abs_le.1 (hC y hy)).1; show 0 ≤ f y + C; linarith
  have h1 : ∀ y ∈ G, (fun x => f x + C) y ≤ C + C := fun y hy => by
    have := (abs_le.1 (hC y hy)).2; show f y + C ≤ C + C; linarith
  have : Nonempty G := ⟨⟨x₀, hx₀⟩⟩
  have h2 : AEMeasurable (fun x => f x + C) ν := aemeasurable_of_tendsto_metrizable_ae atTop
    (fun j => (lowL_lip (add_nonneg hC0 hC0) h0 j).continuous.measurable.aemeasurable)
    (hG.mono fun x hx => lowL_tendsto (add_nonneg hC0 hC0) h0 h1 (hf.add continuousOn_const) hx)
  have h3 : AEMeasurable f ν := (h2.sub_const C).congr (.of_forall fun x => by simp)
  exact Integrable.of_bound h3.aestronglyMeasurable C (hG.mono fun x hx => hC x hx)

theorem weak_good {ν : ℕ → Measure X} {ν' : Measure X} [∀ n, IsProbabilityMeasure (ν n)]
    [IsProbabilityMeasure ν']
    (h : ∀ g : X → ℝ, LipT g → Tendsto (fun n => ∫ x, g x ∂ν n) atTop (𝓝 (∫ x, g x ∂ν')))
    (hG : ∀ n, ∀ᵐ x ∂ν n, x ∈ G) (hG' : ∀ᵐ x ∂ν', x ∈ G) (hf : ContinuousOn f G)
    (hC : ∀ x ∈ G, |f x| ≤ C) : Tendsto (fun n => ∫ x, f x ∂ν n) atTop (𝓝 (∫ x, f x ∂ν')) := by
  obtain ⟨x₀, hx₀⟩ := hG'.exists
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC x₀ hx₀)
  have key : ∀ f : X → ℝ, ContinuousOn f G → (∀ x ∈ G, |f x| ≤ C) → ∀ a < ∫ x, f x ∂ν',
      ∀ᶠ n in atTop, a < ∫ x, f x ∂ν n := by
    intro f hf hC a ha
    have e : ∀ (ρ : Measure X) [IsProbabilityMeasure ρ], (∀ᵐ x ∂ρ, x ∈ G) →
        ∫ x, (f x + C) ∂ρ = ∫ x, f x ∂ρ + C := fun ρ _ hρ => by
      rw [integral_add (good_int hρ hf hC) (integrable_const C)]; simp
    have h1 := good_low (f := fun x => f x + C) (C := C + C) (a := a + C) h hG hG'
      (hf.add continuousOn_const) (add_nonneg hC0 hC0)
      (fun y hy => by have := (abs_le.1 (hC y hy)).1; show 0 ≤ f y + C; linarith)
      (fun y hy => by have := (abs_le.1 (hC y hy)).2; show f y + C ≤ C + C; linarith)
      (by rw [e ν' hG']; linarith)
    filter_upwards [h1] with n hn
    rw [e (ν n) (hG n)] at hn
    linarith
  refine tendsto_order.2 ⟨key f hf hC, fun a ha => ?_⟩
  have h2 := key (fun x => -f x) hf.neg (fun x hx => by rw [abs_neg]; exact hC x hx) (-a)
    (by rw [integral_neg]; linarith)
  filter_upwards [h2] with n hn
  rw [integral_neg] at hn
  linarith

end Good

/-- **Measurability from continuity on a set of full measure.** -/
theorem aem_of_weak {X Y : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [BorelSpace X]
    [PseudoMetricSpace Y] [MeasurableSpace Y] [BorelSpace Y] [Nonempty Y] {G : Set X} {κ : X → Measure Y}
    (hp : ∀ x ∈ G, IsProbabilityMeasure (κ x))
    (hc : ∀ (x : ℕ → X) (a : X), (∀ n, x n ∈ G) → a ∈ G → Tendsto x atTop (𝓝 a) → ∀ g : Y → ℝ, LipT g →
      Tendsto (fun n => ∫ y, g y ∂κ (x n)) atTop (𝓝 (∫ y, g y ∂κ a)))
    {μ : Measure X} (hG : ∀ᵐ x ∂μ, x ∈ G) : AEMeasurable κ μ := by
  classical
  set A := (toMeasurable μ Gᶜ)ᶜ with hA
  have hAm : MeasurableSet A := (measurableSet_toMeasurable _ _).compl
  have hAG : A ⊆ G := by
    rw [hA, compl_subset_comm]; exact subset_toMeasurable _ _
  have hAae : ∀ᵐ x ∂μ, x ∈ A := by
    rw [ae_iff]
    have : {x | x ∉ A} = toMeasurable μ Gᶜ := by ext x; simp [hA]
    rw [this, measure_toMeasurable]
    exact ae_iff.1 hG
  obtain ⟨y₀⟩ := ‹Nonempty Y›
  set κ' : X → Measure Y := fun x => if x ∈ A then κ x else Measure.dirac y₀ with hκ'
  have hpr : ∀ x, IsProbabilityMeasure (κ' x) := fun x => by
    show IsProbabilityMeasure (if x ∈ A then κ x else Measure.dirac y₀)
    split_ifs with hx
    · exact hp x (hAG hx)
    · infer_instance
  refine ⟨κ', ?_, hAae.mono fun x hx => (by show κ x = if x ∈ A then κ x else _; rw [ite_eq_left hx])⟩
  -- means of Lipschitz tests are measurable
  have hint : ∀ g : Y → ℝ, LipT g → Measurable fun x => ∫ y, g y ∂κ' x := by
    intro g hg
    have h1 : Measurable fun x : A => ∫ y, g y ∂κ x := by
      refine Continuous.measurable (continuous_iff_seqContinuous.2 fun u a hu => ?_)
      exact hc (fun n => u n) a (fun n => hAG (u n).2) (hAG a.2)
        ((continuous_subtype_val.tendsto a).comp hu) g hg
    refine measurable_of_restrict_of_restrict_compl hAm ?_ ?_
    · have e : A.domRestrict (fun x => ∫ y, g y ∂κ' x) = fun x : A => ∫ y, g y ∂κ x := funext fun x => by
        show ∫ y, g y ∂(if (x : X) ∈ A then κ x else _) = _
        rw [ite_eq_left x.2]
      rw [e]; exact h1
    · have e : Aᶜ.domRestrict (fun x => ∫ y, g y ∂κ' x) = fun _ => g y₀ := funext fun x => by
        show ∫ y, g y ∂(if (x : X) ∈ A then κ x else _) = _
        rw [ite_eq_right x.2, integral_dirac' _ _ hg.1.choose_spec.continuous.stronglyMeasurable]
      rw [e]; exact measurable_const
  refine Measurable.measure_of_isPiSystem_of_isProbabilityMeasure (S := {s | IsClosed s})
    ((BorelSpace.measurable_eq (α := Y)).trans borel_eq_generateFrom_isClosed) isPiSystem_isClosed
    fun F hF => ?_
  have hδ : ∀ n : ℕ, (0 : ℝ) < 1 / ((n : ℝ) + 1) := fun n => by positivity
  have h1 : ∀ n, LipT fun y => ((thickenedIndicator (hδ n) F y : ℝ≥0) : ℝ) := fun n =>
    ⟨⟨_, lipschitzWith_thickenedIndicator (hδ n) F⟩, 1, fun y => by
      rw [abs_of_nonneg (NNReal.coe_nonneg _)]
      exact_mod_cast thickenedIndicator_le_one (hδ n) F y⟩
  have h2 : ∀ n x, ∫⁻ y, (thickenedIndicator (hδ n) F y : ℝ≥0∞) ∂κ' x =
      ENNReal.ofReal (∫ y, ((thickenedIndicator (hδ n) F y : ℝ≥0) : ℝ) ∂κ' x) := fun n x => by
    obtain ⟨⟨K, hK⟩, C, hC⟩ := h1 n
    rw [ofReal_integral_eq_lintegral_ofReal
      (Integrable.of_bound hK.continuous.measurable.aestronglyMeasurable C (.of_forall hC))
      (.of_forall fun y => NNReal.coe_nonneg _)]
    exact lintegral_congr fun y => by rw [ENNReal.ofReal_coe_nnreal]
  refine measurable_of_tendsto_metrizable (f := fun n x => ∫⁻ y, (thickenedIndicator (hδ n) F y : ℝ≥0∞) ∂κ' x)
    (fun n => ?_) (tendsto_pi_nhds.2 fun x =>
      tendsto_lintegral_thickenedIndicator_of_isClosed (κ' x) hF hδ tendsto_one_div_add_atTop_nhds_zero_nat)
  simp only [h2]
  exact ENNReal.measurable_ofReal.comp (hint _ (h1 n))

end IGBlueprint.Lib.N9_4Fin
