import IGBlueprint.Lib.N21_3FinComp
import IGBlueprint.Lib.N24_4Determine
import Mathlib.Analysis.Fourier.AddCircleMulti

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory Complex
open scoped Real ComplexConjugate BoundedContinuousFunction

/-! # Node 21.3: products of phase characters are total

Finite measures on circle paths are determined by the finite products of characters. -/

namespace IGBlueprint.Lib.N21_3Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N21_3 IGBlueprint.Lib.N21_2Fin
open IGBlueprint.Lib.N24_4 (determines)

/-- Circle paths. -/
abbrev CPath := ℝ → UnitAddCircle

/-- A finite product of characters. -/
def trig (S : Finset ℝ) (k : ℝ → ℤ) (y : CPath) : ℂ := ∏ t ∈ S, fourier (k t) (y t)

/-- All finite products of characters. -/
def trigs : Set (CPath → ℂ) := {u | ∃ S k, u = trig S k}

theorem measurable_trig (S : Finset ℝ) (k : ℝ → ℤ) : Measurable (trig S k) :=
  Finset.measurable_prod S fun t _ =>
    ((fourier (T := (1 : ℝ)) (k t)).continuous.measurable).comp (measurable_pi_apply t)

theorem norm_trig (S : Finset ℝ) (k : ℝ → ℤ) (y : CPath) : ‖trig S k y‖ = 1 := by
  unfold trig
  rw [norm_prod]
  exact Finset.prod_eq_one fun t _ => by rw [fourier_apply]; exact Circle.norm_coe _

theorem conj_trig (S : Finset ℝ) (k : ℝ → ℤ) (y : CPath) :
    conj (trig S k y) = trig S (-k) y := by
  unfold trig
  rw [map_prod]
  exact Finset.prod_congr rfl fun t _ => by rw [Pi.neg_apply, fourier_neg]

theorem ext_torus {d : Type*} [Fintype d] {μ ν : Measure (UnitAddTorus d)} [IsFiniteMeasure μ]
    [IsFiniteMeasure ν] (h : ∀ n : d → ℤ, ∫ x, UnitAddTorus.mFourier n x ∂μ =
      ∫ x, UnitAddTorus.mFourier n x ∂ν) : μ = ν := by
  have key : ∀ g : C(UnitAddTorus d, ℂ), ∫ x, g x ∂μ = ∫ x, g x ∂ν := by
    have hint : ∀ (κ : Measure (UnitAddTorus d)) [IsFiniteMeasure κ] (g : C(UnitAddTorus d, ℂ)),
        Integrable g κ := fun κ _ g =>
      Integrable.of_bound g.continuous.measurable.aestronglyMeasurable ‖g‖
        (.of_forall fun x => g.norm_coe_le_norm x)
    have hcont : ∀ (κ : Measure (UnitAddTorus d)) [IsFiniteMeasure κ],
        Continuous fun g : C(UnitAddTorus d, ℂ) => ∫ x, g x ∂κ := fun κ _ => by
      refine (LipschitzWith.of_dist_le_mul (K := (κ.real univ).toNNReal) fun g h => ?_).continuous
      rw [dist_eq_norm, dist_eq_norm, ← integral_sub (hint κ g) (hint κ h),
        Real.coe_toNNReal _ measureReal_nonneg, mul_comm]
      exact norm_integral_le_of_norm_le_const (.of_forall fun x => (g - h).norm_coe_le_norm x)
    let V : Submodule ℂ C(UnitAddTorus d, ℂ) :=
      { carrier := {g | ∫ x, g x ∂μ = ∫ x, g x ∂ν}
        add_mem' := fun {a b} ha hb => by
          show ∫ x, (a x + b x) ∂μ = ∫ x, (a x + b x) ∂ν
          rw [integral_add (hint μ a) (hint μ b), integral_add (hint ν a) (hint ν b),
            show ∫ x, a x ∂μ = _ from ha, show ∫ x, b x ∂μ = _ from hb]
        zero_mem' := by simp
        smul_mem' := fun c a ha => by
          show ∫ x, c • a x ∂μ = ∫ x, c • a x ∂ν
          rw [integral_smul, integral_smul, show ∫ x, a x ∂μ = _ from ha] }
    have hV : IsClosed (V : Set C(UnitAddTorus d, ℂ)) := isClosed_eq (hcont μ) (hcont ν)
    have h1 : Submodule.span ℂ (range (UnitAddTorus.mFourier (d := d))) ≤ V :=
      Submodule.span_le.2 (by rintro _ ⟨n, rfl⟩; exact h n)
    have h2 := Submodule.topologicalClosure_minimal _ h1 hV
    rw [UnitAddTorus.span_mFourier_closure_eq_top] at h2
    exact fun g => h2 (Submodule.mem_top (x := g))
  refine ext_of_forall_integral_eq_of_IsFiniteMeasure fun f => ?_
  have h1 := key ⟨fun x => (f x : ℂ), Complex.continuous_ofReal.comp f.continuous⟩
  simp only [ContinuousMap.coe_mk] at h1
  rw [integral_complex_ofReal, integral_complex_ofReal] at h1
  exact_mod_cast h1

theorem determines_trigs : determines trigs := by
  intro μ ν _ _ h
  have hP : ∀ I : Finset ℝ, μ.map I.restrict = ν.map I.restrict := fun I => by
    have hm : Measurable (fun y : CPath => I.restrict y) := Finset.measurable_restrict I
    refine ext_torus (d := I) fun n => ?_
    classical
    have e : ∀ κ : Measure CPath, ∫ x, UnitAddTorus.mFourier n x ∂κ.map I.restrict =
        ∫ y, trig I (fun t => if ht : t ∈ I then n ⟨t, ht⟩ else 0) y ∂κ := fun κ => by
      rw [integral_map hm.aemeasurable
        (UnitAddTorus.mFourier n).continuous.measurable.aestronglyMeasurable]
      refine integral_congr_ae (.of_forall fun y => ?_)
      show ∏ i : I, fourier (n i) (y i) = _
      unfold trig
      rw [← Finset.prod_coe_sort I]
      exact Finset.prod_congr rfl fun i _ => by simp
    rw [e, e]
    exact h _ ⟨I, _, rfl⟩
  exact IsProjectiveLimit.unique (P := fun I : Finset ℝ => ν.map I.restrict) hP fun I => rfl

/-- **Weighted integrals over events of the circle path.** Two integrable weights with the same
integrals against all products of characters have the same integrals over all events. -/
theorem total_real {Ω Ω' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω'] {P : Measure Ω}
    {P' : Measure Ω'} {Φ : Ω → CPath} {Φ' : Ω' → CPath} (hΦ : Measurable Φ) (hΦ' : Measurable Φ')
    {w : Ω → ℝ} {w' : Ω' → ℝ} (hw : Integrable w P) (hw' : Integrable w' P')
    (h : ∀ u ∈ trigs, ∫ x, u (Φ x) * (w x : ℂ) ∂P = ∫ x, u (Φ' x) * (w' x : ℂ) ∂P') {A : Set CPath}
    (hA : MeasurableSet A) : ∫ x in Φ ⁻¹' A, w x ∂P = ∫ x in Φ' ⁻¹' A, w' x ∂P' := by
  let μ₁ := P.withDensity fun x => ENNReal.ofReal (w x + |w x|)
  let ν₁ := P.withDensity fun x => ENNReal.ofReal |w x|
  let μ₂ := P'.withDensity fun x => ENNReal.ofReal (w' x + |w' x|)
  let ν₂ := P'.withDensity fun x => ENNReal.ofReal |w' x|
  have : IsFiniteMeasure μ₁ := isFiniteMeasure_withDensity_ofReal (hw.add hw.abs).2
  have : IsFiniteMeasure ν₁ := isFiniteMeasure_withDensity_ofReal hw.abs.2
  have : IsFiniteMeasure μ₂ := isFiniteMeasure_withDensity_ofReal (hw'.add hw'.abs).2
  have : IsFiniteMeasure ν₂ := isFiniteMeasure_withDensity_ofReal hw'.abs.2
  have key : ∀ g : CPath → ℂ, Measurable g → (∀ y, ‖g y‖ ≤ 1) →
      (∫ y, g y ∂(μ₁.map Φ + ν₂.map Φ')) - ∫ y, g y ∂(ν₁.map Φ + μ₂.map Φ') =
        (∫ x, g (Φ x) * (w x : ℂ) ∂P) - ∫ x, g (Φ' x) * (w' x : ℂ) ∂P' := by
    intro g hg hb
    have hgi : ∀ (κ : Measure CPath) [IsFiniteMeasure κ], Integrable g κ := fun κ _ =>
      Integrable.of_bound hg.aestronglyMeasurable 1 (.of_forall hb)
    have h0 : ∀ a : ℝ, 0 ≤ a + |a| := fun a => by linarith [neg_le_abs a]
    rw [integral_add_measure (hgi _) (hgi _), integral_add_measure (hgi _) (hgi _),
      integral_map hΦ.aemeasurable hg.aestronglyMeasurable,
      integral_map hΦ.aemeasurable hg.aestronglyMeasurable,
      integral_map hΦ'.aemeasurable hg.aestronglyMeasurable,
      integral_map hΦ'.aemeasurable hg.aestronglyMeasurable]
    unfold μ₁ ν₁ μ₂ ν₂
    rw [N24_4.weighted_integral (w := fun x => w x + |w x|) (hw.add hw.abs) (fun x => h0 (w x)),
      N24_4.weighted_integral (w := fun x => w' x + |w' x|) (hw'.add hw'.abs) (fun x => h0 (w' x)),
      N24_4.weighted_integral (w := fun x => |w x|) hw.abs (fun _ => abs_nonneg _),
      N24_4.weighted_integral (w := fun x => |w' x|) hw'.abs (fun _ => abs_nonneg _)]
    have a1 : ∫ x, (g (Φ x) * (w x : ℂ) + g (Φ x) * ((|w x| : ℝ) : ℂ)) ∂P =
        (∫ x, g (Φ x) * (w x : ℂ) ∂P) + ∫ x, g (Φ x) * ((|w x| : ℝ) : ℂ) ∂P :=
      integral_add (hw.ofReal (𝕜 := ℂ) |>.bdd_mul (hg.comp hΦ).aestronglyMeasurable
        (.of_forall fun x => hb _))
        (hw.abs.ofReal (𝕜 := ℂ) |>.bdd_mul (hg.comp hΦ).aestronglyMeasurable
          (.of_forall fun x => hb _))
    have a2 : ∫ x, (g (Φ' x) * (w' x : ℂ) + g (Φ' x) * ((|w' x| : ℝ) : ℂ)) ∂P' =
        (∫ x, g (Φ' x) * (w' x : ℂ) ∂P') + ∫ x, g (Φ' x) * ((|w' x| : ℝ) : ℂ) ∂P' :=
      integral_add (hw'.ofReal (𝕜 := ℂ) |>.bdd_mul (hg.comp hΦ').aestronglyMeasurable
        (.of_forall fun x => hb _))
        (hw'.abs.ofReal (𝕜 := ℂ) |>.bdd_mul (hg.comp hΦ').aestronglyMeasurable
          (.of_forall fun x => hb _))
    simp only [Complex.ofReal_add, mul_add]
    rw [a1, a2]
    ring
  have hM : μ₁.map Φ + ν₂.map Φ' = ν₁.map Φ + μ₂.map Φ' := determines_trigs _ _ fun u hu => by
    obtain ⟨S, k, rfl⟩ := hu
    have h1 := key (trig S k) (measurable_trig S k) fun y => (norm_trig S k y).le
    rw [h _ ⟨S, k, rfl⟩, sub_self] at h1
    exact sub_eq_zero.1 h1
  have h2 := key (A.indicator fun _ => 1) (measurable_const.indicator hA) fun y =>
    (norm_indicator_le_norm_self _ _).trans (by simp)
  rw [hM, sub_self] at h2
  have h3 : ∀ {Ω₁ : Type} [MeasurableSpace Ω₁] {κ : Measure Ω₁} {Ψ : Ω₁ → CPath}
      (_ : Measurable Ψ) (v : Ω₁ → ℝ),
      ∫ x, (A.indicator (fun _ => (1 : ℂ)) (Ψ x)) * (v x : ℂ) ∂κ = ((∫ x in Ψ ⁻¹' A, v x ∂κ : ℝ) : ℂ) := by
    intro Ω₁ _ κ Ψ hΨ v
    rw [← integral_complex_ofReal, ← integral_indicator (hΨ hA)]
    refine integral_congr_ae (.of_forall fun x => ?_)
    by_cases hx : Ψ x ∈ A
    · simp [indicator, hx]
    · simp [indicator, hx]
  rw [h3 hΦ, h3 hΦ'] at h2
  exact_mod_cast (sub_eq_zero.1 h2.symm)

theorem total_re {Ω Ω' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω'] {P : Measure Ω}
    {P' : Measure Ω'} {Φ : Ω → CPath} {Φ' : Ω' → CPath} (hΦ : Measurable Φ) (hΦ' : Measurable Φ')
    {w : Ω → ℂ} {w' : Ω' → ℂ} (hw : Integrable w P) (hw' : Integrable w' P')
    (h : ∀ u ∈ trigs, ∫ x, u (Φ x) * w x ∂P = ∫ x, u (Φ' x) * w' x ∂P') {A : Set CPath}
    (hA : MeasurableSet A) : ∫ x in Φ ⁻¹' A, (w x).re ∂P = ∫ x in Φ' ⁻¹' A, (w' x).re ∂P' := by
  refine total_real hΦ hΦ' hw.re hw'.re ?_ hA
  rintro _ ⟨S, k, rfl⟩
  have key : ∀ {Ω₁ : Type} [MeasurableSpace Ω₁] {κ : Measure Ω₁} {Ψ : Ω₁ → CPath}
      (_ : Measurable Ψ) {v : Ω₁ → ℂ} (_ : Integrable v κ),
      ∫ x, trig S k (Ψ x) * ((v x).re : ℂ) ∂κ = ((∫ x, trig S k (Ψ x) * v x ∂κ) +
        conj (∫ x, trig S (-k) (Ψ x) * v x ∂κ)) / 2 := by
    intro Ω₁ _ κ Ψ hΨ v hv
    have hi : ∀ k', Integrable (fun x => trig S k' (Ψ x) * v x) κ := fun k' =>
      hv.bdd_mul ((measurable_trig S k').comp hΨ).aestronglyMeasurable
        (.of_forall fun x => (norm_trig S k' _).le)
    have hc : Integrable (fun x => conj (trig S (-k) (Ψ x) * v x)) κ :=
      (Complex.conjCLE.toContinuousLinearMap.integrable_comp (hi (-k)))
    rw [← integral_conj, ← integral_add (hi k) hc, ← integral_div]
    refine integral_congr_ae (.of_forall fun x => ?_)
    simp only [map_mul, conj_trig, neg_neg]
    have h2 := Complex.add_conj (v x)
    push_cast at h2
    linear_combination (-(trig S k (Ψ x)) / 2) * h2
  have k1 := key hΦ hw
  have k2 := key hΦ' hw'
  rw [h _ ⟨S, k, rfl⟩, h _ ⟨S, -k, rfl⟩] at k1
  exact k1.trans k2.symm

theorem total_complex {Ω Ω' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω'] {P : Measure Ω}
    {P' : Measure Ω'} {Φ : Ω → CPath} {Φ' : Ω' → CPath} (hΦ : Measurable Φ) (hΦ' : Measurable Φ')
    {w : Ω → ℂ} {w' : Ω' → ℂ} (hw : Integrable w P) (hw' : Integrable w' P')
    (h : ∀ u ∈ trigs, ∫ x, u (Φ x) * w x ∂P = ∫ x, u (Φ' x) * w' x ∂P') {A : Set CPath}
    (hA : MeasurableSet A) : ∫ x in Φ ⁻¹' A, w x ∂P = ∫ x in Φ' ⁻¹' A, w' x ∂P' := by
  have h1 := total_re hΦ hΦ' hw hw' h hA
  have h2 := total_re hΦ hΦ' (hw.const_mul (-I)) (hw'.const_mul (-I)) (fun u hu => by
    have h3 := congrArg (fun z => -I * z) (h u hu)
    simp only [← integral_const_mul] at h3
    refine Eq.trans (integral_congr_ae (.of_forall fun x => ?_))
      (h3.trans (integral_congr_ae (.of_forall fun x => ?_))) <;> (beta_reduce; ring)) hA
  simp only [neg_mul, Complex.neg_re, Complex.I_mul_re, neg_neg] at h2
  refine Complex.ext ?_ ?_
  · have a := integral_re (𝕜 := ℂ) (hw.restrict (s := Φ ⁻¹' A))
    have b := integral_re (𝕜 := ℂ) (hw'.restrict (s := Φ' ⁻¹' A))
    exact a.symm.trans (h1.trans b)
  · have a := integral_im (𝕜 := ℂ) (hw.restrict (s := Φ ⁻¹' A))
    have b := integral_im (𝕜 := ℂ) (hw'.restrict (s := Φ' ⁻¹' A))
    exact a.symm.trans (h2.trans b)

end IGBlueprint.Lib.N21_3Fin
