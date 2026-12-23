import IGBlueprint.Lib.N11_1FinGauB

/-! # Node 11.3: contiguity of Gaussian vectors, part A

`Ctg c P Q`: the measure `Q A` is small when `P A` is small, with a bound that depends on `c` only. `ctg_pi`: two product
laws of unit Gaussians. `diag_ctg`: two mixtures of such laws, as in `N11_1FinAff.diag_af`. -/

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N11_3Fin

open IGBlueprint.Lib.N11_1FinAff

variable {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]

/-- The bound of `Q` by `P` with the constant `c`. -/
def Ctg (c : ℝ) (P Q : Measure X) : Prop := ∀ L K : ℝ, 0 < L → 0 < K → ∀ A, MeasurableSet A →
  Q A ≤ ENNReal.ofReal (c / L) + ENNReal.ofReal (Real.exp L / K) + ENNReal.ofReal K * P A

theorem Ctg.map {c : ℝ} {P Q : Measure X} (h : Ctg c P Q) {T : X → Y} (hT : Measurable T) :
    Ctg c (P.map T) (Q.map T) := fun L K hL hK A hA => by
  rw [Measure.map_apply hT hA, Measure.map_apply hT hA]
  exact h L K hL hK _ (hT hA)

theorem Ctg.mono {c c' : ℝ} {P Q : Measure X} (h : Ctg c P Q) (hc : c ≤ c') : Ctg c' P Q := fun L K hL hK A hA => by
  refine (h L K hL hK A hA).trans ?_
  gcongr

/-- `Q` has a density with a bounded square with respect to `P`. -/
def Sq (E : ℝ≥0∞) (P Q : Measure X) : Prop := ∃ l : X → ℝ≥0∞, Measurable l ∧ Q = P.withDensity l ∧ ∫⁻ x, l x ^ 2 ∂P ≤ E

theorem Sq.bound {E : ℝ≥0∞} {P Q : Measure X} (h : Sq E P Q) {K : ℝ} (hK : 0 < K) {A : Set X} (hA : MeasurableSet A) :
    Q A ≤ E / ENNReal.ofReal K + ENNReal.ofReal K * P A := by
  obtain ⟨l, hl, rfl, hE⟩ := h
  have hK0 : ENNReal.ofReal K ≠ 0 := (ENNReal.ofReal_pos.2 hK).ne'
  rw [withDensity_apply _ hA]
  calc ∫⁻ x in A, l x ∂P ≤ ∫⁻ x in A, (l x ^ 2 / ENNReal.ofReal K + ENNReal.ofReal K) ∂P := by
        refine lintegral_mono fun x => ?_
        rcases le_total (l x) (ENNReal.ofReal K) with h | h
        · exact h.trans le_add_self
        · refine le_trans ?_ le_self_add
          rw [ENNReal.le_div_iff_mul_le (Or.inl hK0) (Or.inl ENNReal.ofReal_ne_top), sq]
          exact mul_le_mul_right h _
    _ = (∫⁻ x in A, l x ^ 2 ∂P) / ENNReal.ofReal K + ENNReal.ofReal K * P A := by
        rw [lintegral_add_right _ measurable_const, setLIntegral_const]
        simp only [div_eq_mul_inv]
        rw [lintegral_mul_const _ (hl.pow_const 2)]
    _ ≤ _ := by
        gcongr
        exact (setLIntegral_le_lintegral _ _).trans hE

theorem Sq.refl (P : Measure X) [IsProbabilityMeasure P] : Sq 1 P P :=
  ⟨fun _ => 1, measurable_const, by rw [show (fun _ : X => (1 : ℝ≥0∞)) = 1 from rfl, withDensity_one], by simp⟩

theorem Sq.map {E : ℝ≥0∞} {P Q : Measure X} (h : Sq E P Q) (e : X ≃ᵐ Y) : Sq E (P.map e) (Q.map e) := by
  obtain ⟨l, hl, rfl, hE⟩ := h
  refine ⟨l ∘ e.symm, hl.comp e.symm.measurable, ?_, ?_⟩
  · ext A hA
    rw [Measure.map_apply e.measurable hA, withDensity_apply _ (e.measurable hA), withDensity_apply _ hA,
      setLIntegral_map hA (hl.comp e.symm.measurable) e.measurable]
    simp
  · rw [lintegral_map ((hl.comp e.symm.measurable).pow_const 2) e.measurable]
    simpa using hE

theorem Sq.prod {E E' : ℝ≥0∞} {P Q : Measure X} {P' Q' : Measure Y} [IsFiniteMeasure P] [IsFiniteMeasure P']
    [IsFiniteMeasure Q'] (h : Sq E P Q) (h' : Sq E' P' Q') : Sq (E * E') (P.prod P') (Q.prod Q') := by
  obtain ⟨l, hl, rfl, hE⟩ := h
  obtain ⟨l', hl', rfl, hE'⟩ := h'
  refine ⟨fun z => l z.1 * l' z.2, by fun_prop, prod_withDensity hl hl', ?_⟩
  simp only [mul_pow]
  rw [lintegral_prod_mul (hl.pow_const 2).aemeasurable (hl'.pow_const 2).aemeasurable]
  exact mul_le_mul' hE hE'

theorem sq_gaussian (a b : ℝ) : Sq (ENNReal.ofReal (Real.exp ((a - b) ^ 2))) (gaussianReal a 1) (gaussianReal b 1) := by
  have hd : ∀ a : ℝ, gaussianReal a 1 = volume.withDensity (gaussianPDF a 1) := fun a =>
    gaussianReal_of_var_ne_zero _ one_ne_zero
  have hp : ∀ a x : ℝ, 0 < gaussianPDFReal a 1 x := fun a x => gaussianPDFReal_pos _ _ _ one_ne_zero
  have hm : ∀ a : ℝ, Measurable (gaussianPDF a 1) := fun a => measurable_gaussianPDF a 1
  set l : ℝ → ℝ≥0∞ := fun x => ENNReal.ofReal (gaussianPDFReal b 1 x / gaussianPDFReal a 1 x) with hl
  have hlm : Measurable l := ((measurable_gaussianPDFReal b 1).div (measurable_gaussianPDFReal a 1)).ennreal_ofReal
  refine ⟨l, hlm, ?_, ?_⟩
  · rw [hd a, hd b, ← withDensity_mul _ (hm a) hlm]
    congr 1
    funext x
    rw [Pi.mul_apply, gaussianPDF, gaussianPDF, hl, ← ENNReal.ofReal_mul (hp a x).le]
    congr 1
    have h1 := (hp a x).ne'
    field_simp
  · rw [hd a, lintegral_withDensity_eq_lintegral_mul _ (hm a) (hlm.pow_const 2)]
    have e : ∀ x, (gaussianPDF a 1 * fun x => l x ^ 2) x =
        ENNReal.ofReal (Real.exp ((a - b) ^ 2)) * gaussianPDF (2 * b - a) 1 x := fun x => by
      rw [Pi.mul_apply, gaussianPDF, gaussianPDF, hl, ← ENNReal.ofReal_pow (div_nonneg (hp b x).le (hp a x).le),
        ← ENNReal.ofReal_mul (hp a x).le, ← ENNReal.ofReal_mul (Real.exp_nonneg _)]
      congr 1
      have h1 := (hp a x).ne'
      rw [div_pow, mul_div_assoc', div_eq_iff (pow_ne_zero 2 h1), sq (gaussianPDFReal a 1 x), ← mul_assoc,
        mul_comm (gaussianPDFReal a 1 x) (_ ^ 2)]
      congr 1
      rw [mul_comm (Real.exp _ * _)]
      simp only [gaussianPDFReal]
      rw [mul_pow, ← Real.exp_nat_mul]
      rw [show ∀ c u v w : ℝ, c * Real.exp u * (Real.exp v * (c * Real.exp w)) = c ^ 2 * Real.exp (u + v + w) by
        intro c u v w; rw [Real.exp_add, Real.exp_add]; ring]
      congr 2
      push_cast
      ring
    simp only [e]
    rw [lintegral_const_mul _ (hm _), lintegral_gaussianPDF_eq_one _ one_ne_zero, mul_one]

/-- Two product laws of unit or degenerate Gaussians. -/
theorem sq_pi {n : ℕ} (a b : Fin n → ℝ) (s : Fin n → ℝ≥0) (hs : ∀ i, s i = 1 ∨ s i = 0 ∧ a i = b i) :
    Sq (ENNReal.ofReal (Real.exp (∑ i, (a i - b i) ^ 2))) (Measure.pi fun i => gaussianReal (a i) (s i))
      (Measure.pi fun i => gaussianReal (b i) (s i)) := by
  induction n with
  | zero =>
    have h : (Measure.pi fun i : Fin 0 => gaussianReal (a i) (s i)) =
        Measure.pi fun i => gaussianReal (b i) (s i) := by
      congr 1; ext i; exact i.elim0
    rw [h]
    simpa using Sq.refl (Measure.pi fun i : Fin 0 => gaussianReal (b i) (s i))
  | succ n ih =>
    have ha := (measurePreserving_piFinSuccAbove (fun i => gaussianReal (a i) (s i)) 0).symm
    have hb := (measurePreserving_piFinSuccAbove (fun i => gaussianReal (b i) (s i)) 0).symm
    rw [← ha.map_eq, ← hb.map_eq]
    have h0 : Sq (ENNReal.ofReal (Real.exp ((a 0 - b 0) ^ 2))) (gaussianReal (a 0) (s 0)) (gaussianReal (b 0) (s 0)) := by
      rcases hs 0 with h | ⟨h, h'⟩
      · rw [h]; exact sq_gaussian _ _
      · rw [h']; simpa using Sq.refl (gaussianReal (b 0) (s 0))
    have h1 := ih (fun i => a i.succ) (fun i => b i.succ) (fun i => s i.succ) (fun i => hs i.succ)
    have h2 := (h0.prod h1).map (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0).symm
    rw [← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add] at h2
    rw [Fin.sum_univ_succ]
    exact h2

end IGBlueprint.Lib.N11_3Fin
