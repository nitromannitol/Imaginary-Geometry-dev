import IGBlueprint.Lib.N22_1ChgRec
import IGBlueprint.Lib.N21_3Chart
import IGBlueprint.Lib.N21_3CenterLift

/-!
# Node 22.1, uniqueness: a probability measure from a coupling with the flat field

For a cut `S` the weight of the field `fin S` turns the infinite measure `Q` into a probability
measure `P` with the same null sets (`exists_prob`). `Fil P S` is the completed filtration of the
stopped records after the cut. Under `P` the conditional characters of the field given the record at
the times after `S` are those of `Q` (`cond_char`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology TopologicalSpace
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N22_1Chg

open IGBlueprint LQGMetric IGBlueprint.Lib.N21_3 IGBlueprint.Lib.N21_3Fin IGBlueprint.Lib.N22_1Fin

variable {V : Window} {p : Seed} {Q : Measure (RayPath × Fld ⊤)}

/-- the record as an observation -/
def recQ (V : Window) (t : ℝ) (y : RayPath × Fld ⊤) : ℝ × PlaneRay := recP V t y.1

theorem measurable_recQ (V : Window) (t : ℝ) : Measurable (recQ V t) :=
  (measurable_recP V t).comp measurable_fst

/-- **A probability measure with the same null sets**, with a density which is a function of the
record at the cut. -/
theorem exists_prob {S : ℝ} (h : FinAt V Q S) (hQ : Q ≠ 0) :
    ∃ (P : Measure (RayPath × Fld ⊤)) (d : ℝ × PlaneRay → ℂ), IsProbabilityMeasure P ∧ Q ≪ P ∧
      P ≪ Q ∧ Measurable d ∧ (∃ C, ∀ r, ‖d r‖ ≤ C) ∧ Integrable (fun y => d (recQ V S y)) Q ∧
      ∀ f : RayPath × Fld ⊤ → ℂ, ∫ y, f y ∂P = ∫ y, d (recQ V S y) * f y ∂Q := by
  obtain ⟨w, hw, hw1, hfin⟩ := h
  have hwm : Measurable fun y => w (recQ V S y) := hw.comp (measurable_recQ V S)
  set c := ∫⁻ y, w (recQ V S y) ∂Q with hc
  have hc0 : c ≠ 0 := fun h0 => by
    have h1 := (lintegral_eq_zero_iff hwm).1 h0
    refine hQ (ae_eq_bot.1 (Filter.eventually_false_iff_eq_bot.1 ?_))
    filter_upwards [h1] with y hy
    exact (hw1 _).1.ne' hy
  have hct : c ≠ ⊤ := hfin.ne
  have hci : c⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.2 hc0
  let D : ℝ × PlaneRay → ℝ≥0∞ := fun r => c⁻¹ * w r
  have hD : Measurable D := hw.const_mul _
  have hDm : Measurable fun y => D (recQ V S y) := hD.comp (measurable_recQ V S)
  have hDt : ∀ r, D r ≤ c⁻¹ := fun r => mul_le_of_le_one_right zero_le (hw1 r).2
  have hDl : ∀ r, D r < ⊤ := fun r => (hDt r).trans_lt hci.lt_top
  have hDn : ∀ r, ‖(((D r).toReal : ℝ) : ℂ)‖ = (D r).toReal := fun r => by
    rw [Complex.norm_real, Real.norm_of_nonneg ENNReal.toReal_nonneg]
  have hmass : ∫⁻ y, D (recQ V S y) ∂Q = 1 := by
    show ∫⁻ y, c⁻¹ * w (recQ V S y) ∂Q = 1
    rw [lintegral_const_mul _ hwm]
    exact ENNReal.inv_mul_cancel hc0 hct
  have hdm : Measurable fun r => (((D r).toReal : ℝ) : ℂ) :=
    Complex.measurable_ofReal.comp hD.ennreal_toReal
  refine ⟨Q.withDensity fun y => D (recQ V S y), fun r => (((D r).toReal : ℝ) : ℂ), ⟨?_⟩, ?_,
    withDensity_absolutelyContinuous _ _, hdm, ⟨c⁻¹.toReal, fun r => ?_⟩, ?_, fun f => ?_⟩
  · rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, hmass]
  · refine withDensity_absolutelyContinuous' hDm.aemeasurable (Eventually.of_forall fun y => ?_)
    exact mul_ne_zero (ENNReal.inv_ne_zero.2 hct) (hw1 _).1.ne'
  · rw [hDn]
    exact ENNReal.toReal_mono hci (hDt r)
  · refine ⟨(hdm.comp (measurable_recQ V S)).aestronglyMeasurable, ?_⟩
    have e : ∀ y, ‖(((D (recQ V S y)).toReal : ℝ) : ℂ)‖ₑ = D (recQ V S y) := fun y => by
      rw [← ofReal_norm, hDn, ENNReal.ofReal_toReal (hDl _).ne]
    show ∫⁻ y, ‖(((D (recQ V S y)).toReal : ℝ) : ℂ)‖ₑ ∂Q < ⊤
    simp only [e, hmass]
    exact ENNReal.one_lt_top
  · rw [integral_withDensity_eq_integral_toReal_smul hDm (Eventually.of_forall fun y => hDl _)]
    exact integral_congr_ae (Eventually.of_forall fun y => Complex.real_smul)

/-- The completed filtration of the stopped records after the cut `S`. -/
def Fil (V : Window) (P : Measure (RayPath × Fld ⊤)) (S : ℝ) :
    Filtration ℝ≥0 (inferInstance : MeasurableSpace (RayPath × Fld ⊤)) where
  seq t := readSigma P (recQ V (S + t))
  mono' s t hst := N21_3.readSigma_mono P (by
    have e : recQ V (S + (s : ℝ)) = recBack (S + s) ∘ recQ V (S + t) := funext fun y =>
      (recBack_eq V (by gcongr) y.1).symm
    rw [e]
    exact observed_comp_le (measurable_recBack _))
  le' t := N21_3.readSigma_le P _

theorem fil_apply (P : Measure (RayPath × Fld ⊤)) (S : ℝ) (t : ℝ≥0) :
    Fil V P S t = readSigma P (recQ V (S + t)) := rfl

theorem fil_null (P : Measure (RayPath × Fld ⊤)) (S : ℝ) (t : ℝ≥0) (N : Set (RayPath × Fld ⊤))
    (hN : MeasurableSet N) (h0 : P N = 0) : MeasurableSet[Fil V P S t] N :=
  mem_readSigma.2 ⟨hN, ∅, MeasurableSet.empty, by
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 h0] with x hx
    simp [hx]⟩

/-- Reading a function which is almost surely a function of the record. -/
theorem fil_meas {P : Measure (RayPath × Fld ⊤)} {S : ℝ} {t : ℝ≥0} {E : Type} [MeasurableSpace E]
    {f : RayPath × Fld ⊤ → E} (hf : Measurable f) {g : ℝ × PlaneRay → E} (hg : Measurable g)
    (h : ∀ᵐ y ∂P, f y = g (recQ V (S + t) y)) : Measurable[Fil V P S t] f := fun B hB =>
  mem_readSigma.2 ⟨hf hB, g ⁻¹' B, hg hB, by
    filter_upwards [h] with y hy
    rw [mem_preimage, hy, mem_preimage]⟩

section Char

variable {Mh : ℝ → TestC → ℝ × PlaneRay → ℝ} (h : PlaneChar p V Q Mh)
  {P : Measure (RayPath × Fld ⊤)} [IsProbabilityMeasure P] {S : ℝ} {d : ℝ × PlaneRay → ℂ}
  (hPQ : P ≪ Q) (hdm : Measurable d) (hdb : ∃ C, ∀ r, ‖d r‖ ≤ C)
  (hdi : Integrable (fun y => d (recQ V S y)) Q)
  (hd : ∀ f : RayPath × Fld ⊤ → ℂ, ∫ y, f y ∂P = ∫ y, d (recQ V S y) * f y ∂Q)
include h hPQ hdm hdb hdi hd

/-- **The conditional characters of the field given the stopped record.** -/
theorem cond_char (t : ℝ≥0) (φ : TestC) :
    P[fun y : RayPath × Fld ⊤ => cis (y.2 φ) | Fil V P S t] =ᵐ[P] fun y =>
      charGaussian (Mh (S + t) φ (recP V (S + t) y.1)) (greenCov (outP V (S + t) y.1) φ φ) := by
  have hle := (Fil V P S).le t
  have hSt : S ≤ S + (t : ℝ) := le_add_of_nonneg_right t.coe_nonneg
  have hadm : ∀ᵐ y ∂P, Adm p V (rayDecode y.1) := hPQ.ae_le h.adm
  have hcis : Measurable fun y : RayPath × Fld ⊤ => cis (y.2 φ) :=
    N21_3.continuous_cis.measurable.comp ((measurable_distOn_apply _).comp measurable_snd)
  let g : ℝ × PlaneRay → ℂ := fun r => charGaussian (Mh (S + t) φ r) (gread φ r)
  have hcg : Continuous fun x : ℝ × ℝ => charGaussian x.1 x.2 := by
    unfold charGaussian; fun_prop
  have hg : Measurable g := hcg.measurable.comp ((h.meas (S + t) φ).prodMk (measurable_gread φ))
  have heq : ∀ᵐ y ∂P, charGaussian (Mh (S + t) φ (recP V (S + t) y.1))
      (greenCov (outP V (S + t) y.1) φ φ) = g (recQ V (S + t) y) := by
    filter_upwards [hadm] with y hy
    show _ = charGaussian _ (gread φ (recP V (S + t) y.1))
    rw [gread_eq hy]; rfl
  have hgm : Measurable fun y => g (recQ V (S + t) y) := hg.comp (measurable_recQ V _)
  have hgi : Integrable (fun y => g (recQ V (S + t) y)) P := by
    refine Integrable.of_bound hgm.aestronglyMeasurable 1 ?_
    filter_upwards [hadm, heq] with y hy he
    rw [← he]
    exact norm_charGaussian_le (green_nonneg hy _ _)
  have hfi : Integrable (fun y : RayPath × Fld ⊤ => cis (y.2 φ)) P :=
    Integrable.of_bound hcis.aestronglyMeasurable 1
      (Eventually.of_forall fun y => (N22_1Fin.norm_cis _).le)
  refine EventuallyEq.trans (ae_eq_condExp_of_forall_setIntegral_eq hle hfi
    (fun _ _ _ => hgi.integrableOn) (fun A hA _ => ?_) ?_).symm (heq.mono fun _ h => h.symm)
  · obtain ⟨hAm, C, hC, hAC⟩ := mem_readSigma.1 hA
    -- the weight on the record
    let v : ℝ × PlaneRay → ℂ := C.indicator fun r => d (recBack S r)
    have hvm : Measurable v := (hdm.comp (measurable_recBack S)).indicator hC
    have hvb : ∃ K, ∀ r, ‖v r‖ ≤ K := by
      obtain ⟨K, hK⟩ := hdb
      exact ⟨K, fun r => (norm_indicator_le_norm_self _ _).trans (hK _)⟩
    have hvi : Integrable (fun y => v (recP V (S + t) y.1)) Q := by
      refine hdi.mono (hvm.comp (measurable_recQ V (S + t))).aestronglyMeasurable
        (Eventually.of_forall fun y => ?_)
      refine (norm_indicator_le_norm_self _ _).trans (le_of_eq ?_)
      show ‖d (recBack S (recP V (S + t) y.1))‖ = _
      rw [recBack_eq V hSt]; rfl
    have hint : ∀ f : RayPath × Fld ⊤ → ℂ,
        ∫ y in A, f y ∂P = ∫ y, v (recP V (S + t) y.1) * f y ∂Q := fun f => by
      have h1 : A =ᵐ[P] recQ V (S + t) ⁻¹' C := by
        filter_upwards [hAC] with y hy using propext hy
      rw [setIntegral_congr_set h1, ← integral_indicator (measurable_recQ V _ hC), hd]
      refine integral_congr_ae (Eventually.of_forall fun y => ?_)
      show d (recQ V S y) * _ = _
      by_cases hy : recP V (S + t) y.1 ∈ C
      · rw [indicator_of_mem (show y ∈ recQ V (S + t) ⁻¹' C from hy)]
        show _ = C.indicator _ _ * _
        rw [indicator_of_mem hy, recBack_eq V hSt]; rfl
      · rw [indicator_of_notMem (show y ∉ recQ V (S + t) ⁻¹' C from hy)]
        show _ = C.indicator _ _ * _
        rw [indicator_of_notMem hy, mul_zero, zero_mul]
    rw [hint, hint, h.char (S + t) φ v hvm hvb hvi]
    refine integral_congr_ae ?_
    filter_upwards [h.adm] with y hy
    show _ * charGaussian _ (gread φ (recP V (S + t) y.1)) = _
    rw [gread_eq hy]; rfl
  · exact (Measurable.stronglyMeasurable (fil_meas hgm hg
      (Eventually.of_forall fun _ => rfl))).aestronglyMeasurable

end Char

end IGBlueprint.Lib.N22_1Chg
