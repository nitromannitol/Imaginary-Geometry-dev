import IGBlueprint.Lib.N27_5Cnl
import IGBlueprint.Lib.N29_12FinAnal

/-!
# Node 28.2: "a path follows an arc" is an analytic condition

`Hlp`: the path `g` joins the arc of `f` at a time in `(r, u)` and follows it until `v`, read at rational times.
`null_hlp`: the pairs of paths for which this is possible form a null measurable set. `ae_joint`: an event which
holds in almost every fibre of a joint law holds almost surely, if it is null measurable.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric

namespace IGBlueprint.Lib.N27_5Cnl

/-- **From the fibres to the joint law.** The condition on the first variable needs no measurability. -/
theorem ae_joint {Ω S : Type} [MeasurableSpace Ω] [MeasurableSpace S] {P : Measure Ω} [IsProbabilityMeasure P]
    {κ : Kernel Ω S} [IsMarkovKernel κ] {A : Set Ω} {E : Set (Ω × S)} (hE : NullMeasurableSet E (P ⊗ₘ κ))
    (h : ∀ᵐ x ∂P, x ∈ A → ∀ᵐ e ∂κ x, (x, e) ∈ E) : ∀ᵐ y ∂P ⊗ₘ κ, y.1 ∈ A → y ∈ E := by
  obtain ⟨E', h1, h2, h3⟩ := hE.exists_measurable_subset_ae_eq
  have h4 : ∀ᵐ y ∂P ⊗ₘ κ, y ∈ E → y ∈ E' := h3.mono fun y hy hyE => (iff_of_eq hy).2 hyE
  have h5 := Measure.ae_ae_of_ae_compProd h4
  set A' : Set Ω := {x | κ x (Prod.mk x ⁻¹' E'ᶜ) = 0} with hA'
  have hA'm : MeasurableSet A' :=
    Kernel.measurable_kernel_prodMk_left h2.compl (measurableSet_singleton 0)
  have h6 : ∀ᵐ x ∂P, x ∈ A → x ∈ A' := by
    filter_upwards [h, h5] with x hx hx' hxA
    have h9 : ∀ᵐ e ∂κ x, (x, e) ∈ E' := by
      filter_upwards [hx hxA, hx'] with e he he' using he' he
    exact ae_iff.1 h9
  have h7 : ∀ᵐ y ∂P ⊗ₘ κ, y.1 ∈ A' → y ∈ E' := by
    have hm : MeasurableSet {y : Ω × S | y.1 ∈ A' → y ∈ E'} := by
      have : {y : Ω × S | y.1 ∈ A' → y ∈ E'} = (Prod.fst ⁻¹' A')ᶜ ∪ E' := by ext y; simp [imp_iff_not_or]
      rw [this]; exact (measurable_fst hA'm).compl.union h2
    refine (Measure.ae_compProd_iff hm).2 (ae_of_all _ fun x => ?_)
    by_cases hx : x ∈ A'
    · exact (ae_iff.2 (show κ x {e | ¬ (x, e) ∈ E'} = 0 from hx)).mono fun e he _ => he
    · exact ae_of_all _ fun e he => absurd he hx
  have h8 : (P ⊗ₘ κ).map Prod.fst = P := Measure.fst_compProd P κ
  rw [← h8] at h6
  filter_upwards [ae_of_ae_map measurable_fst.aemeasurable h6, h7] with y a1 a2 hy using h1 (a2 (a1 hy))

/-- **The path `g` joins the arc of `f` at `s` and follows it until `v`**, read at rational times. -/
structure Hlp (r₀ r u v : ℝ) (K : Set ℂ) (f g : ℝ → ℂ) (τ s : ℝ) (σ : ℝ → ℝ) : Prop where
  lo : r < s
  hi : s < u
  mono : ∀ p q : ℚ, p < q → σ p < σ q
  life : σ v ≤ τ
  fol : ∀ x : ℚ, s < x → (x : ℝ) < v → g (σ x) = f x
  near : ∀ x : ℚ, (x : ℝ) < σ s → g x ∈ K
  off : ∀ p q : ℚ, (q : ℝ) < σ s → ∃ m : ℕ, ∀ x y : ℚ, p < x → x < q → r₀ < y → (y : ℝ) < v →
    1 / ((m : ℝ) + 1) ≤ dist (g x) (f y)
  fresh : ∀ q : ℚ, (q : ℝ) < σ s → ∃ m : ℕ, ∀ x : ℚ, x < q → 1 / ((m : ℝ) + 1) ≤ dist (g x) (g (σ s))

/-- The pairs of paths, and the end of the second one, for which a following arc exists. -/
def hlpSet (r₀ r u v : ℝ) (K : Set ℂ) : Set (C(ℝ, ℂ) × C(ℝ, ℂ) × ℝ) :=
  {y | ∃ w : ℝ × C(ℝ, ℝ), Hlp r₀ r u v K y.1 y.2.1 y.2.2 w.1 w.2}

theorem polish_cc : PolishSpace C(ℝ, ℂ) := LQGMetric.polishSpace_continuousMap _ _
theorem polish_cr : PolishSpace C(ℝ, ℝ) := LQGMetric.polishSpace_continuousMap _ _

abbrev HZ := (C(ℝ, ℂ) × C(ℝ, ℂ) × ℝ) × (ℝ × C(ℝ, ℝ))

theorem measurableSet_hlp (r₀ r u v : ℝ) {K : Set ℂ} (hK : IsClosed K) :
    MeasurableSet {y : HZ | Hlp r₀ r u v K y.1.1 y.1.2.1 y.1.2.2 y.2.1 y.2.2} := by
  have := polish_cc
  have := polish_cr
  have ms : Measurable fun y : HZ => y.2.1 := by fun_prop
  have mτ : Measurable fun y : HZ => y.1.2.2 := by fun_prop
  have mσ : ∀ x : ℝ, Measurable fun y : HZ => y.2.2 x := fun x =>
    (show Continuous fun y : HZ => y.2.2 x by fun_prop).measurable
  have mσs : Measurable fun y : HZ => y.2.2 y.2.1 :=
    (show Continuous fun y : HZ => y.2.2 y.2.1 by fun_prop).measurable
  have mf : ∀ x : ℝ, Measurable fun y : HZ => y.1.1 x := fun x =>
    (show Continuous fun y : HZ => y.1.1 x by fun_prop).measurable
  have mg : ∀ x : ℝ, Measurable fun y : HZ => y.1.2.1 x := fun x =>
    (show Continuous fun y : HZ => y.1.2.1 x by fun_prop).measurable
  have mgσ : ∀ x : ℝ, Measurable fun y : HZ => y.1.2.1 (y.2.2 x) := fun x =>
    (show Continuous fun y : HZ => y.1.2.1 (y.2.2 x) by fun_prop).measurable
  have mgs : Measurable fun y : HZ => y.1.2.1 (y.2.2 y.2.1) :=
    (show Continuous fun y : HZ => y.1.2.1 (y.2.2 y.2.1) by fun_prop).measurable
  have c1 : Measurable fun y : HZ => r < y.2.1 := measurableSet_setOfPred.1 (measurableSet_lt measurable_const ms)
  have c2 : Measurable fun y : HZ => y.2.1 < u := measurableSet_setOfPred.1 (measurableSet_lt ms measurable_const)
  have c3 : Measurable fun y : HZ => ∀ p q : ℚ, p < q → y.2.2 p < y.2.2 q :=
    Measurable.forall fun p => Measurable.forall fun q =>
      measurable_const.imp (measurableSet_setOfPred.1 (measurableSet_lt (mσ p) (mσ q)))
  have c4 : Measurable fun y : HZ => y.2.2 v ≤ y.1.2.2 := measurableSet_setOfPred.1 (measurableSet_le (mσ v) mτ)
  have c5 : Measurable fun y : HZ => ∀ x : ℚ, y.2.1 < x → (x : ℝ) < v → y.1.2.1 (y.2.2 x) = y.1.1 x :=
    Measurable.forall fun x => (measurableSet_setOfPred.1 (measurableSet_lt ms measurable_const)).imp
      (measurable_const.imp (measurableSet_setOfPred.1 (measurableSet_eq_fun (mgσ x) (mf x))))
  have c6 : Measurable fun y : HZ => ∀ x : ℚ, (x : ℝ) < y.2.2 y.2.1 → y.1.2.1 x ∈ K :=
    Measurable.forall fun x => (measurableSet_setOfPred.1 (measurableSet_lt measurable_const mσs)).imp
      (measurableSet_setOfPred.1 (mg x hK.measurableSet))
  have c7 : Measurable fun y : HZ => ∀ p q : ℚ, (q : ℝ) < y.2.2 y.2.1 → ∃ m : ℕ, ∀ x y' : ℚ, p < x → x < q →
      r₀ < y' → (y' : ℝ) < v → 1 / ((m : ℝ) + 1) ≤ dist (y.1.2.1 x) (y.1.1 y') :=
    Measurable.forall fun p => Measurable.forall fun q =>
      (measurableSet_setOfPred.1 (measurableSet_lt measurable_const mσs)).imp (Measurable.exists fun m =>
        Measurable.forall fun x => Measurable.forall fun y' => measurable_const.imp (measurable_const.imp
          (measurable_const.imp (measurable_const.imp
            (measurableSet_setOfPred.1 (measurableSet_le measurable_const ((mg x).dist (mf y'))))))))
  have c8 : Measurable fun y : HZ => ∀ q : ℚ, (q : ℝ) < y.2.2 y.2.1 → ∃ m : ℕ, ∀ x : ℚ, x < q →
      1 / ((m : ℝ) + 1) ≤ dist (y.1.2.1 x) (y.1.2.1 (y.2.2 y.2.1)) :=
    Measurable.forall fun q => (measurableSet_setOfPred.1 (measurableSet_lt measurable_const mσs)).imp
      (Measurable.exists fun m => Measurable.forall fun x => measurable_const.imp
        (measurableSet_setOfPred.1 (measurableSet_le measurable_const ((mg x).dist mgs))))
  have h := measurableSet_setOfPred.2 (c1.and (c2.and (c3.and (c4.and (c5.and (c6.and (c7.and c8)))))))
  convert h using 1
  ext y
  exact ⟨fun ⟨a1, a2, a3, a4, a5, a6, a7, a8⟩ => ⟨a1, a2, a3, a4, a5, a6, a7, a8⟩,
    fun ⟨a1, a2, a3, a4, a5, a6, a7, a8⟩ => ⟨a1, a2, a3, a4, a5, a6, a7, a8⟩⟩

/-- **The condition is null measurable for every finite law.** -/
theorem null_hlp (r₀ r u v : ℝ) {K : Set ℂ} (hK : IsClosed K) (μ : Measure (C(ℝ, ℂ) × C(ℝ, ℂ) × ℝ))
    [IsFiniteMeasure μ] : NullMeasurableSet (hlpSet r₀ r u v K) μ := by
  have := polish_cc
  have := polish_cr
  exact InteractingSLE.analyticSet_nullMeasurableSet
    (N29_12Fin.analytic_proj (measurableSet_hlp r₀ r u v hK).analyticSet) μ

/-- The preimage under a reading which is measurable up to a null set. -/
theorem null_preimage {W Y : Type} [MeasurableSpace W] [MeasurableSpace Y] {Q : Measure W} [IsFiniteMeasure Q]
    {Φ : W → Y} (hΦ : AEMeasurable Φ Q) {E : Set Y}
    (hE : ∀ (μ : Measure Y) [IsFiniteMeasure μ], NullMeasurableSet E μ) : NullMeasurableSet (Φ ⁻¹' E) Q := by
  have h1 : NullMeasurableSet (hΦ.mk Φ ⁻¹' E) Q :=
    (hE (Q.map (hΦ.mk Φ))).preimage ⟨hΦ.measurable_mk, Measure.AbsolutelyContinuous.rfl⟩
  refine h1.congr ?_
  filter_upwards [hΦ.ae_eq_mk] with w hw
  exact congrArg (· ∈ E) hw.symm

end IGBlueprint.Lib.N27_5Cnl
