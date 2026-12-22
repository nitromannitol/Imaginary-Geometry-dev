import IGBlueprint.Lib.N22_1FinFlat
import IGBlueprint.Lib.N26_1FinField
import IGBlueprint.Lib.N21_2FinMod

/-!
# Node 22.1, finite weights: the entropy bound for one Cameron--Martin shift

`shift_bound`: for the zero-boundary field `z` on `W`, a smooth compactly supported `f` and a
function `β` with values in `[0,1]`,
`l E β(z + f) ≤ E(f)/2 + (exp l - 1) E β(z)` for every real `l`.
The density `Y = exp X` of the shifted law satisfies `l b Y ≤ X Y - Y + exp (l b)`, and the mean of
`X Y` is half the energy of `f`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology TopologicalSpace
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N22_1Weight

open IGBlueprint LQGMetric LQGMetric.MarkovZB LQGMetric.MarkovHarm IGBlueprint.Lib.N22_1Fin

variable {U W : Window} {m : ℂ → ℝ}

theorem gff_map_adm (hU : ZBAdmissible U) (hm : LocallyIntegrableOn m (points U)) {Ω : Type}
    [MeasurableSpace Ω] {P : Measure Ω} {h : Ω → Fld U} (hG : GFF P h m) :
    P.map h = gffLaw U m := by
  have h1 := N25_2.gff_gffLaw hU hm
  have hP := hG.1
  have := N25_2.isProbabilityMeasure_gffLaw hU hm
  have : IsProbabilityMeasure (P.map h) :=
    (Measure.isProbabilityMeasure_map_iff hG.2.1.aemeasurable).2 inferInstance
  refine N21_2Fin.finite_law_fld fun φ => ?_
  rw [integral_map hG.2.1.aemeasurable
    (N21_2Fin.measurable_cis_pair φ).aestronglyMeasurable, N26_1Fin.gff_char hU hG φ]
  exact (N26_1Fin.gff_char hU h1 φ).symm

/-- the elementary inequality of the entropy bound -/
theorem young {l b x : ℝ} (h0 : 0 ≤ b) (h1 : b ≤ 1) :
    l * (b * Real.exp x) ≤ x * Real.exp x - Real.exp x + (1 + (Real.exp l - 1) * b) := by
  have h2 : Real.exp (l * b) ≤ 1 + (Real.exp l - 1) * b := by
    have h := convexOn_exp.2 (mem_univ 0) (mem_univ l) (sub_nonneg.2 h1) h0 (by ring)
    simp only [smul_eq_mul, mul_zero, zero_add, Real.exp_zero, mul_one] at h
    rw [mul_comm l b]; linarith
  have h3 := Real.add_one_le_exp (l * b - x)
  have h4 := mul_le_mul_of_nonneg_right h3 (Real.exp_pos x).le
  rw [← Real.exp_add, sub_add_cancel] at h4
  nlinarith

theorem shift_bound (hW : ZBAdmissible W) (f : zsSub (W : Set ℂ)) {β : Fld W → ℝ}
    (hβ : Measurable β) (h0 : ∀ z, 0 ≤ β z) (h1 : ∀ z, β z ≤ 1) (l : ℝ) :
    l * ∫ z, β (z + regular W f.1) ∂gffLaw W (fun _ => 0) ≤
      energy (points W) f.1 / 2 +
        (Real.exp l - 1) * ∫ z, β z ∂gffLaw W (fun _ => 0) := by
  have hml : LocallyIntegrableOn (fun _ : ℂ => (0 : ℝ)) (points W) := locallyIntegrableOn_zero
  have hG := N25_2.gff_gffLaw hW hml
  have hP := hG.1
  set P := gffLaw W fun _ => 0 with hPdef
  have htilt := N26_1Fin.gff_tilt hW hml hG f 1
  have hprob := N26_1Fin.isProb_dens hW hml hG f 1
  have hlaw := gff_map_adm hW hml htilt
  set X : Fld W → ℝ := fun z => z (cmTestOn f) - energy (points W) f.1 / 2 with hX
  have hXm : Measurable X := (measurable_distOn_apply _).sub_const _
  have hD : ∀ z : Fld W, N26_1Fin.dens (fun _ => 0) f 1 (id z) = Real.exp (X z) := fun z => by
    unfold N26_1Fin.dens
    simp only [zero_mul, integral_zero, mul_zero, neg_zero, zero_sub, one_pow, one_mul, id, hX]
    congr 1
  simp only [hD] at htilt hprob hlaw
  set Q := P.withDensity fun z => ENNReal.ofReal (Real.exp (X z)) with hQ
  have hEm : Measurable fun z => Real.exp (X z) := Real.measurable_exp.comp hXm
  -- integrals against the tilted law
  have key : ∀ g : Fld W → ℝ, ∫ z, g z ∂Q = ∫ z, g z * Real.exp (X z) ∂P := fun g => by
    have e : Q = P.withDensity fun z => ((Real.exp (X z)).toNNReal : ℝ≥0∞) := rfl
    rw [e, integral_withDensity_eq_integral_smul hEm.real_toNNReal]
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    show (Real.exp (X z)).toNNReal • g z = _
    rw [NNReal.smul_def, Real.coe_toNNReal _ (Real.exp_pos _).le, smul_eq_mul, mul_comm]
  have keyi : ∀ g : Fld W → ℝ, Integrable g Q → Integrable (fun z => g z * Real.exp (X z)) P :=
    fun g hg => by
      have e : Q = P.withDensity fun z => ((Real.exp (X z)).toNNReal : ℝ≥0∞) := rfl
      rw [e, integrable_withDensity_iff_integrable_smul hEm.real_toNNReal] at hg
      refine hg.congr (Eventually.of_forall fun z => ?_)
      show (Real.exp (X z)).toNNReal • g z = _
      rw [NNReal.smul_def, Real.coe_toNNReal _ (Real.exp_pos _).le, smul_eq_mul, mul_comm]
  -- the shifted mean
  have e1 : ∫ z, β (z + regular W f.1) ∂P = ∫ z, β z * Real.exp (X z) ∂P := by
    rw [← key]
    have hs : Measurable fun z : Fld W => z + regular W f.1 := N25_2.measurable_add_fld _
    have hs' : Measurable fun z : Fld W => id z + (-1 : ℝ) • regular W f.1 :=
      N25_2.measurable_add_fld _
    have h2 : ∫ z, β (z + regular W f.1) ∂P =
        ∫ z, β (z + regular W f.1) ∂Q.map fun z => id z + (-1 : ℝ) • regular W f.1 := by
      rw [hlaw]
    rw [h2, integral_map (f := fun z => β (z + regular W f.1)) hs'.aemeasurable
      (hβ.comp hs).aestronglyMeasurable]
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    show β (z + (-1 : ℝ) • regular W f.1 + regular W f.1) = β z
    rw [neg_one_smul, neg_add_cancel_right]
  -- the entropy
  have hXe : ∀ z : Fld W, X z = (id z + (-1 : ℝ) • regular W f.1) (cmTestOn f) +
      energy (points W) f.1 / 2 := fun z => by
    show z _ - _ = z _ + (-1 : ℝ) * regular W f.1 (cmTestOn f) + _
    rw [N26_1Fin.regular_zs f.2.1.continuous, ← N26_1Fin.energy_eq_int hW f]
    ring
  have hXi : Integrable X Q := by
    have := (N26_1Fin.gff_integrable htilt (cmTestOn f)).add
      (integrable_const (energy (points W) f.1 / 2))
    exact this.congr (Eventually.of_forall fun z => (hXe z).symm)
  have e2 : ∫ z, X z * Real.exp (X z) ∂P = energy (points W) f.1 / 2 := by
    rw [← key]
    have h3 := htilt.2.2.centered (cmTestOn f)
    simp only [zero_mul, integral_zero, sub_zero] at h3
    rw [integral_congr_ae (Eventually.of_forall hXe),
      integral_add (N26_1Fin.gff_integrable htilt _) (integrable_const _), h3, integral_const]
    simp
  have e3 : ∫ z, Real.exp (X z) ∂P = 1 := by
    have := key fun _ => 1
    simp only [one_mul, integral_const, probReal_univ, smul_eq_mul, mul_one] at this
    exact this.symm
  have iβ : Integrable β P := Integrable.of_bound hβ.aestronglyMeasurable 1
    (Eventually.of_forall fun z => by rw [Real.norm_of_nonneg (h0 z)]; exact h1 z)
  have iβQ : Integrable β Q := Integrable.of_bound hβ.aestronglyMeasurable 1
    (Eventually.of_forall fun z => by rw [Real.norm_of_nonneg (h0 z)]; exact h1 z)
  have i1 := keyi β iβQ
  have i2 := keyi X hXi
  have i3 : Integrable (fun z => Real.exp (X z)) P := by
    simpa using keyi (fun _ => 1) (integrable_const _)
  have i4 : Integrable (fun z => 1 + (Real.exp l - 1) * β z) P :=
    (integrable_const _).add (iβ.const_mul _)
  have h5 := integral_mono (i1.const_mul l) ((i2.sub i3).add i4) fun z =>
    young (x := X z) (h0 z) (h1 z)
  rw [integral_const_mul] at h5
  have e4 : ∫ z, ((fun z => X z * Real.exp (X z)) - fun z => Real.exp (X z)) z +
      (1 + (Real.exp l - 1) * β z) ∂P =
      energy (points W) f.1 / 2 - 1 + (1 + (Real.exp l - 1) * ∫ z, β z ∂P) := by
    rw [integral_add (i2.sub i3) i4, integral_add (integrable_const _) (iβ.const_mul _),
      integral_const_mul]
    have : ∫ z, ((fun z => X z * Real.exp (X z)) - fun z => Real.exp (X z)) z ∂P =
        energy (points W) f.1 / 2 - 1 := by
      rw [← e2, ← e3]
      exact integral_sub i2 i3
    rw [this]
    simp
  rw [e1]
  refine h5.trans ((le_of_eq e4).trans (le_of_eq ?_))
  ring

end IGBlueprint.Lib.N22_1Weight
