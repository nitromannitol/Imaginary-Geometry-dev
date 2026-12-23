import IGBlueprint.Lib.N48_2FinPrjDns
import IGBlueprint.Lib.N48_2FinPrjSlk
import IGBlueprint.Lib.N48_2FinRex

/-!
# Node 48.2, step 14: from the plane field to the fibres of a record

`ker_int`, `ker_zero`: integrals of a function of a record and a variable in the fibres of the record. `fib_ae`: in almost every fibre of a record
which is read from the rays and the field off the domain, the identity of `cross` holds for the countable family of tests.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology TopologicalSpace
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N48_2Fin.Prj
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N25_1Fin IGBlueprint.Lib.N25_3Fin IGBlueprint.Lib.N32_3FinSp LQGMetric
open IGBlueprint.Lib.N32_3Fin (Parts Seen Ker)
open IGBlueprint.Lib.N4_7Inv (fam)

section Kernel
variable {Ω R T : Type} [MeasurableSpace Ω] [MeasurableSpace R] [MeasurableSpace T] {P : Measure Ω} [IsFiniteMeasure P] {r : Ω → R} {F : Ω → T}
  {K : Kernel R T} [IsMarkovKernel K]

theorem pair_map (hG : Given P r F K) : P.map (fun ω => (r ω, F ω)) = P.map r ⊗ₘ K := by
  have cl := N7_3Fin.cl_of_given hG (K := K) (ae_of_all _ fun _ => rfl)
  refine Measure.ext_of_lintegral _ fun f hf => ?_
  rw [lintegral_map' hf.aemeasurable (hG.1.prodMk hG.2.1), Measure.lintegral_compProd hf, lintegral_map' hf.lintegral_kernel_prod_right'.aemeasurable hG.1]
  exact cl.test f hf

variable {f : R × T → ℂ} (hf : Measurable f) {c : ℝ} (hc : ∀ x, ‖f x‖ ≤ c)
include hf hc

/-- An integral over an event of the record. -/
theorem ker_set (hG : Given P r F K) {C : Set R} (hC : MeasurableSet C) :
    ∫ ω in r ⁻¹' C, f (r ω, F ω) ∂P = ∫ x in C, ∫ t, f (x, t) ∂K x ∂P.map r := by
  have h1 : ∫ ω in r ⁻¹' C, f (r ω, F ω) ∂P = ∫ z in C ×ˢ univ, f z ∂(P.map r) ⊗ₘ K := by
    rw [← pair_map hG, setIntegral_map (hC.prod MeasurableSet.univ) hf.aestronglyMeasurable (hG.1.prodMk hG.2.1)]
    refine setIntegral_congr_set (Eventually.of_forall fun x => ?_)
    apply propext
    show r x ∈ C ↔ (r x, F x) ∈ C ×ˢ univ
    simp
  rw [h1, Measure.setIntegral_compProd hC MeasurableSet.univ
    (Integrable.of_bound hf.aestronglyMeasurable c (ae_of_all _ fun z => hc _)).integrableOn]
  simp only [Measure.restrict_univ]

theorem ker_int (hG : Given P r F K) : ∫ ω, f (r ω, F ω) ∂P = ∫ ω, ∫ t, f (r ω, t) ∂K (r ω) ∂P := by
  have h1 := ker_set hf hc hG MeasurableSet.univ
  rw [preimage_univ, Measure.restrict_univ, Measure.restrict_univ] at h1
  rw [h1, integral_map hG.1 (hf.stronglyMeasurable.integral_kernel_prod_right' (κ := K)).aestronglyMeasurable]

/-- **A function with zero integrals over the events of the record** has zero integrals in the fibres. -/
theorem ker_zero (hG : Given P r F K) (h : ∀ C, MeasurableSet C → ∫ ω in r ⁻¹' C, f (r ω, F ω) ∂P = 0) :
    ∀ᵐ ω ∂P, ∫ t, f (r ω, t) ∂K (r ω) = 0 := by
  have hm : StronglyMeasurable fun x => ∫ t, f (x, t) ∂K x := hf.stronglyMeasurable.integral_kernel_prod_right' (κ := K)
  have hi : Integrable (fun x => ∫ t, f (x, t) ∂K x) (P.map r) := Integrable.of_bound hm.aestronglyMeasurable c (ae_of_all _ fun x => by
    refine (norm_integral_le_of_norm_le_const (ae_of_all _ fun t => hc _)).trans ?_
    simp)
  exact ae_of_ae_map hG.1 (hi.ae_eq_zero_of_forall_setIntegral_eq_zero fun C hC _ => by rw [← ker_set hf hc hG hC]; exact h C hC)

end Kernel

theorem known_inter {Ω : Type} {G : MeasurableSpace Ω} [MeasurableSpace Ω] {P : Measure Ω} {S T : Set Ω} (h : Known P G S) (h' : Known P G T) :
    Known P G (S ∩ T) := by
  obtain ⟨C, hC, h1⟩ := h
  obtain ⟨D, hD, h2⟩ := h'
  exact ⟨C ∩ D, @MeasurableSet.inter _ G _ _ hC hD, by filter_upwards [h1, h2] with x a b using and_congr a b⟩

variable {Ω X Y : Type} [MeasurableSpace Ω] [MeasurableSpace X] [MeasurableSpace Y] {P : Measure Ω} [IsProbabilityMeasure P]
  {Q : Ω → X} {H₀ M : Ω → PlaneField} {O D : Ω → Window}

/-- The weighted difference as a function of the domain, the mean and the field. -/
def Dg (χ ψ : PlaneTest) (z : (Y × Window × PlaneField) × PlaneField) : ℂ :=
  wt {V : Window | tsupport (χ : ℂ → ℝ) ⊆ points V} z.1.2.1 * Df z.1.2.1 z.1.2.2 z.2 χ ψ

theorem wt_meas {A : Type} [MeasurableSpace A] {S : Set A} (hS : MeasurableSet S) : Measurable (wt S) :=
  Complex.measurable_ofReal.comp ((measurable_const (a := (1 : ℝ))).indicator hS)

theorem dg_meas (χ ψ : PlaneTest) : Measurable (Dg (Y := Y) χ ψ) := by
  have m1 : Measurable fun z : (Y × Window × PlaneField) × PlaneField => z.1.2.1 := measurable_fst.comp (measurable_snd.comp measurable_fst)
  have m2 : Measurable fun z : (Y × Window × PlaneField) × PlaneField => z.1.2.2 := measurable_snd.comp (measurable_snd.comp measurable_fst)
  have hq : ∀ φ : PlaneTest, Measurable fun z : (Y × Window × PlaneField) × PlaneField => ev (qf z.1.2.1 φ) := fun φ =>
    continuous_ev.measurable.comp ((N25_4Fin.measurable_gc φ).comp m1)
  exact ((wt_meas (N2_3.measurableSet_subset_window χ.hasCompactSupport.isCompact)).comp m1).mul
    (((hq ψ).mul ((meas_cis_apply _).comp measurable_snd)).sub ((((meas_cis_apply χ).comp m2).mul (hq _)).mul ((meas_cis_apply ψ).comp measurable_snd)))

theorem df_le (V : Window) (m T : PlaneField) (χ ψ : PlaneTest) : ‖Df V m T χ ψ‖ ≤ 2 := by
  refine (norm_sub_le _ _).trans ?_
  rw [norm_mul, norm_mul, norm_mul, norm_cis, norm_cis, norm_cis]
  linarith [norm_ev (qf V ψ), norm_ev (qf V (χ + ψ))]

omit [MeasurableSpace Y] in
theorem dg_le (χ ψ : PlaneTest) (z : (Y × Window × PlaneField) × PlaneField) : ‖Dg χ ψ z‖ ≤ 2 := by
  unfold Dg
  rw [norm_mul]
  calc _ ≤ 1 * 2 := mul_le_mul (norm_wt _ _) (df_le _ _ _ _ _) (norm_nonneg _) zero_le_one
    _ = 2 := one_mul 2

/-- **The identities in the fibres of a coarse record.** -/
theorem fib_ae (hH : AEMeasurable H₀ P) (hD : Recovers P Q D) (hK : Ker P Q H₀ M O)
    (hs : ∀ᵐ x ∂P, D x ≤ O x ∧ ∀ p ∈ points (O x), p ∈ closure (points (D x)) → p ∈ points (D x))
    {S : Set Ω} (hS : Known P (readSigma P (Rest Q D H₀)) S) {r₀ : Ω → Y}
    (hr : Recovers (P.restrict S) (Rest Q D H₀) fun x => (r₀ x, D x, M x)) {K : Kernel (Y × Window × PlaneField) PlaneField} [IsMarkovKernel K]
    (hG : Given (P.restrict S) (fun x => (r₀ x, D x, M x)) H₀ K) :
    ∀ᵐ x ∂P.restrict S, ∀ i j, tsupport (fam i : ℂ → ℝ) ⊆ points (D x) → ∫ T, Df (D x) (M x) T (fam i) (fam j) ∂K (r₀ x, D x, M x) = 0 := by
  have hA := rest_read hD
  have hZ : AEMeasurable (Rest Q D H₀) P := seen_aem hA hH
  rw [ae_all_iff]; intro i
  rw [ae_all_iff]; intro j
  obtain ⟨-, a, ha, hae⟩ := hr
  have key := ker_zero (dg_meas (Y := Y) (fam i) (fam j)) (dg_le _ _) hG fun C hC => by
    have h1 : (fun x => (r₀ x, D x, M x)) ⁻¹' C =ᵐ[P.restrict S] Rest Q D H₀ ⁻¹' (a ⁻¹' C) := by
      filter_upwards [hae] with x hx
      refine propext ?_
      show (r₀ x, D x, M x) ∈ C ↔ a (Rest Q D H₀ x) ∈ C
      rw [hx]
    rw [setIntegral_congr_set h1, Measure.restrict_restrict₀ ((hZ.mono_measure Measure.restrict_le_self).nullMeasurableSet_preimage (ha hC))]
    exact cross_ev hH hA hD hK (hs.mono fun x hx => sides_cls hx.1 hx.2) (fam i) (fam j) (known_inter (known_fun hZ (ha hC)) hS)
  filter_upwards [key] with x hx hx'
  have e : ∀ T, Dg (fam i) (fam j) ((r₀ x, D x, M x), T) = Df (D x) (M x) T (fam i) (fam j) := fun T => by
    show wt _ (D x) * _ = _
    rw [wt_mem (show D x ∈ {V : Window | tsupport (fam i : ℂ → ℝ) ⊆ points V} from hx'), one_mul]
  simpa only [e] using hx

end IGBlueprint.Lib.N48_2Fin.Prj
