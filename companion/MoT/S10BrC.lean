import MoT.S10BrB
import MoT.S10BrA

/-!
# S10, bridge, part C: the energies of the smooth averages converge

`tendsto_cov`, by dominated convergence with the bound of part B.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open QuantumZipper (IsAdmissibleH Hbar neumannH kernelCov)
open QuantumZipper.TReg (psi1 cpl measurable_cpl)
open scoped NNReal ENNReal Real ComplexConjugate

namespace MoT.S10

local notation "β" => QuantumZipper.TReg.beta

/-- `((t,s),(u,u')) ↦ ((t,u),(s,u'))` preserves the product measures. -/
theorem mp_comm {A B C D : Type*} [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace C]
    [MeasurableSpace D] (a : Measure A) (b : Measure B) (c : Measure C) (d : Measure D)
    [SFinite a] [SFinite b] [SFinite c] [SFinite d] :
    MeasurePreserving (fun x : (A × B) × (C × D) => ((x.1.1, x.2.1), (x.1.2, x.2.2)))
      ((a.prod b).prod (c.prod d)) ((a.prod c).prod (b.prod d)) := by
  have h1 := measurePreserving_prodAssoc a b (c.prod d)
  have h2 := (MeasurePreserving.id a).prod (measurePreserving_prodAssoc b c d).symm
  have h3 := (MeasurePreserving.id a).prod
    ((Measure.measurePreserving_swap (μ := b) (ν := c)).prod (MeasurePreserving.id d))
  have h4 := (MeasurePreserving.id a).prod (measurePreserving_prodAssoc c b d)
  have h5 := (measurePreserving_prodAssoc a c (b.prod d)).symm
  exact h5.comp (h4.comp (h3.comp (h2.comp h1)))

variable {μ ν : Measure ℂ}

theorem measurable_avKint (p : ℝ × ℝ) : Measurable fun x : (ℂ × ℂ) × (ℂ × ℂ) =>
    neumannH (cpl p.1 (x.1.1, x.2.1)) (cpl p.2 (x.1.2, x.2.2)) := by
  have h1 : Measurable fun x : (ℂ × ℂ) × (ℂ × ℂ) => (x.1.1, x.2.1) := by fun_prop
  have h2 : Measurable fun x : (ℂ × ℂ) × (ℂ × ℂ) => (x.1.2, x.2.2) := by fun_prop
  have h3 := (measurable_cpl p.1).comp h1
  have h4 := (measurable_cpl p.2).comp h2
  have h5 := QuantumZipper.measurable_neumannH.comp (h3.prodMk h4)
  exact h5

theorem cov_eq_avK (hμ : IsAdmissibleH μ) (hν : IsAdmissibleH ν) {p : ℝ × ℝ} (hp1 : 0 ≤ p.1)
    (hp2 : 0 ≤ p.2) :
    kernelCov neumannH (mol μ p.1) (mol ν p.2) = ∫ x, avK p x ∂(μ.prod ν) := by
  have := hμ.1; have := hν.1
  have a1 := adm_mol hμ hp1
  have a2 := adm_mol hν hp2
  have hi := QuantumZipper.integrable_neumannH_prod a1 a2
  have hmp : MeasurePreserving (fun x : (ℂ × ℂ) × (ℂ × ℂ) =>
      (cpl p.1 (x.1.1, x.2.1), cpl p.2 (x.1.2, x.2.2))) ((μ.prod ν).prod (Measure.prod β β))
      ((mol μ p.1).prod (mol ν p.2)) := by
    have h1 : MeasurePreserving (cpl p.1) (μ.prod β) (mol μ p.1) := ⟨measurable_cpl _, rfl⟩
    have h2 : MeasurePreserving (cpl p.2) (ν.prod β) (mol ν p.2) := ⟨measurable_cpl _, rfl⟩
    exact (h1.prod h2).comp (mp_comm μ ν β β)
  unfold kernelCov
  rw [← integral_prod _ hi, ← hmp.map_eq, integral_map hmp.measurable.aemeasurable
    QuantumZipper.measurable_neumannH.aestronglyMeasurable]
  have hi' := hmp.integrable_comp_of_integrable hi
  exact integral_prod _ hi'

/-- The two shifted points are different for almost all bumps. -/
theorem ae_cpl_ne {p : ℝ × ℝ} (hp1 : 0 ≤ p.1) (hp2 : 0 ≤ p.2) {x : ℂ × ℂ} (hx : x.1 ≠ x.2) :
    ∀ᵐ q ∂(Measure.prod β β), cpl p.1 (x.1, q.1) ≠ cpl p.2 (x.2, q.2) := by
  have hm : MeasurableSet {q : ℂ × ℂ | cpl p.1 (x.1, q.1) ≠ cpl p.2 (x.2, q.2)} :=
    (measurableSet_eq_fun ((measurable_cpl p.1).comp (measurable_const.prodMk measurable_fst))
      ((measurable_cpl p.2).comp (measurable_const.prodMk measurable_snd))).compl
  have key : ∀ {ε : ℝ}, 0 < ε → ∀ a b : ℂ, ∀ᵐ u ∂β, cpl ε (a, u) ≠ b := by
    intro ε hε a b
    have h0 : (ε : ℂ) ≠ 0 := by exact_mod_cast hε.ne'
    filter_upwards [beta_ne ((b - a) / ε - Complex.I)] with u hu h
    apply hu
    rw [← h]; simp only [cpl]; field_simp; ring
  rcases hp1.lt_or_eq with h | h
  · refine (Measure.ae_prod_iff_ae_ae (μ := β) (ν := β) hm).2 ?_
    refine (Measure.ae_ae_comm (μ := β) (ν := β)
      (p := fun u u' => cpl p.1 (x.1, u) ≠ cpl p.2 (x.2, u')) hm).2 ?_
    exact Eventually.of_forall fun u' => key h _ _
  · refine (Measure.ae_prod_iff_ae_ae (μ := β) (ν := β) hm).2 (Eventually.of_forall fun u => ?_)
    rcases hp2.lt_or_eq with h' | h'
    · filter_upwards [key h' x.2 (cpl p.1 (x.1, u))] with u' hu' using hu'.symm
    · refine Eventually.of_forall fun u' => ?_
      simpa [cpl, ← h, ← h'] using hx

theorem ofReal_max0 (a : ℝ) : ENNReal.ofReal (max 0 a) = ENNReal.ofReal a := by
  rcases le_total 0 a with h | h
  · rw [max_eq_right h]
  · rw [max_eq_left h, ENNReal.ofReal_zero, ENNReal.ofReal_of_nonpos h]

/-- The dominating function. -/
def dom (R : ℝ) (C : ℝ≥0∞) (x : ℂ × ℂ) : ℝ≥0∞ :=
  ENNReal.ofReal (2 * Real.log (max (2 * R) 1)) +
    2 * (lm (x.1 - x.2) + ENNReal.ofReal (Real.log 6) + C)

theorem lint_avK_le {C : ℝ≥0∞} (hC : ∀ c : ℂ, ∫⁻ u, lm (c + u) ∂β ≤ C) {R : ℝ} {p : ℝ × ℝ}
    (hp1 : p.1 ∈ Icc 0 1) (hp2 : p.2 ∈ Icc 0 1) {x : ℂ × ℂ} (hx : x.1 ≠ x.2)
    (h1 : 0 ≤ x.1.im ∧ ‖x.1‖ ≤ R) (h2 : 0 ≤ x.2.im ∧ ‖x.2‖ ≤ R) :
    ∫⁻ q, ENNReal.ofReal ‖neumannH (cpl p.1 (x.1, q.1)) (cpl p.2 (x.2, q.2))‖ ∂(Measure.prod β β) ≤
      dom (R + 2) C x := by
  have hae : ∀ᵐ q ∂(Measure.prod β β), ‖q.1‖ ≤ 1 / 2 ∧ ‖q.2‖ ≤ 1 / 2 :=
    (Measure.quasiMeasurePreserving_fst.ae beta_ae).and (Measure.quasiMeasurePreserving_snd.ae beta_ae)
  have hin : ∀ {ε : ℝ}, ε ∈ Icc (0 : ℝ) 1 → ∀ {z u : ℂ}, (0 ≤ z.im ∧ ‖z‖ ≤ R) → ‖u‖ ≤ 1 / 2 →
      0 ≤ (cpl ε (z, u)).im ∧ ‖cpl ε (z, u)‖ ≤ R + 2 := by
    intro ε hε z u hz hu
    have hu' : |u.im| ≤ 1 / 2 := (Complex.abs_im_le_norm _).trans hu
    constructor
    · have : (cpl ε (z, u)).im = z.im + ε * (1 + u.im) := by simp [cpl]
      rw [this]; nlinarith [(abs_le.1 hu').1, hz.1, hε.1]
    · have := norm_off_le hε.1 hu
      have h3 : ‖cpl ε (z, u)‖ ≤ ‖z‖ + ‖(ε : ℂ) * (Complex.I + u)‖ := norm_add_le _ _
      linarith [hz.2, hε.2]
  have hm : Measurable fun q : ℂ × ℂ => lm (cpl p.1 (x.1, q.1) - cpl p.2 (x.2, q.2)) :=
    measurable_lm.comp (((measurable_cpl p.1).comp (measurable_const.prodMk measurable_fst)).sub
      ((measurable_cpl p.2).comp (measurable_const.prodMk measurable_snd)))
  have hle : ∀ᵐ q ∂(Measure.prod β β),
      ENNReal.ofReal ‖neumannH (cpl p.1 (x.1, q.1)) (cpl p.2 (x.2, q.2))‖ ≤
        ENNReal.ofReal (2 * Real.log (max (2 * (R + 2)) 1)) +
          2 * lm (cpl p.1 (x.1, q.1) - cpl p.2 (x.2, q.2)) := by
    filter_upwards [hae, ae_cpl_ne hp1.1 hp2.1 hx] with q hq hne
    refine (ENNReal.ofReal_le_ofReal
      (abs_neu_le (hin hp1 h1 hq.1) (hin hp2 h2 hq.2) hne)).trans ?_
    refine ENNReal.ofReal_add_le.trans ?_
    rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2) (q := max 0 _), ofReal_max0]
    simp [lm]
  refine (lintegral_mono_ae hle).trans ?_
  rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
    lintegral_const_mul _ hm]
  unfold dom
  gcongr
  exact pot_two hC hp1.1 hp2.1 hx

theorem dom_lt {C : ℝ≥0∞} (hC : C < ⊤) (R : ℝ) (x : ℂ × ℂ) : dom R C x < ⊤ := by
  unfold dom lm
  refine ENNReal.add_lt_top.2 ⟨ENNReal.ofReal_lt_top, ENNReal.mul_lt_top (by norm_num) ?_⟩
  exact ENNReal.add_lt_top.2 ⟨ENNReal.add_lt_top.2 ⟨ENNReal.ofReal_lt_top, ENNReal.ofReal_lt_top⟩, hC⟩

theorem measurable_dom (R : ℝ) (C : ℝ≥0∞) : Measurable (dom R C) := by
  unfold dom
  have h : Measurable fun x : ℂ × ℂ => lm (x.1 - x.2) :=
    measurable_lm.comp (measurable_fst.sub measurable_snd)
  exact measurable_const.add (((h.add_const _).add_const _).const_mul _)

theorem lintegral_dom_lt (hμ : IsAdmissibleH μ) (hν : IsAdmissibleH ν) {C : ℝ≥0∞} (hC : C < ⊤) (R : ℝ) :
    ∫⁻ x, dom R C x ∂(μ.prod ν) < ⊤ := by
  have := hμ.1; have := hν.1
  obtain ⟨-, -, C', hC', hb⟩ := hμ
  have h : Measurable fun x : ℂ × ℂ => lm (x.1 - x.2) :=
    measurable_lm.comp (measurable_fst.sub measurable_snd)
  unfold dom
  rw [lintegral_add_left measurable_const, lintegral_const_mul _ ((h.add_const _).add_const _),
    lintegral_add_right _ measurable_const, lintegral_add_right _ measurable_const]
  simp only [lintegral_const]
  have h1 : ∫⁻ x, lm (x.1 - x.2) ∂(μ.prod ν) < ⊤ := by
    rw [lintegral_prod_symm _ h.aemeasurable]
    calc _ ≤ ∫⁻ _, C' ∂ν := lintegral_mono fun y => hb y
      _ < ⊤ := by rw [lintegral_const]; exact ENNReal.mul_lt_top hC' (measure_lt_top _ _)
  have hu := measure_lt_top (μ.prod ν) univ
  refine ENNReal.add_lt_top.2 ⟨ENNReal.mul_lt_top ENNReal.ofReal_lt_top hu,
    ENNReal.mul_lt_top (by norm_num) (ENNReal.add_lt_top.2 ⟨ENNReal.add_lt_top.2 ⟨h1,
      ENNReal.mul_lt_top ENNReal.ofReal_lt_top hu⟩, ENNReal.mul_lt_top hC hu⟩)⟩

end MoT.S10
