import IGBlueprint.Lib.N12_2FinMea
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Node 12.2: the entropy

`Ent.main`: `∫ g ∘ σ dα ≤ ∫ log (dα/dq) dα + log q(e^g)`.
`nullStep`: the step `NullStep`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N12_2Fin

variable {Z E : Type} [MeasurableSpace Z] [MeasurableSpace E]

/-! ### The entropy inequality -/

namespace Ent

variable {α q : Measure Z} {σ : Z → Z} {r : Z → E} {w : Z → ℕ} {C c : ℝ}

/-- The logarithm of the density. -/
def ell (α q : Measure Z) (z : Z) : ℝ := Real.log (α.rnDeriv q z).toReal

theorem measurable_ell : Measurable (ell α q) := (Measure.measurable_rnDeriv _ _).ennreal_toReal.log

variable (h : Ent α q σ r w C c)
include h

theorem fin : IsFiniteMeasure q := ⟨h.mass.trans_lt ENNReal.ofReal_lt_top⟩

theorem ac : α ≪ q := (Measure.absolutelyContinuous_of_le h.dom).trans (withDensity_absolutelyContinuous _ _)

theorem dens : q.withDensity (α.rnDeriv q) = α := by
  have := h.fin; have := h.prob
  exact Measure.withDensity_rnDeriv_eq α q h.ac

theorem ne : q ≠ 0 := fun h0 => by
  have := h.prob
  have h1 := h.ac
  rw [h0, Measure.absolutelyContinuous_zero_iff] at h1
  exact IsProbabilityMeasure.ne_zero α h1

theorem rn_le (_hC : 0 < C) : ∀ᵐ z ∂q, α.rnDeriv q z ≤ ENNReal.ofReal (C * Real.exp (w z)) := by
  have := h.fin; have := h.prob
  have mw : Measurable fun z => ENNReal.ofReal (C * Real.exp (w z)) := by
    have := h.mw
    have h2 : Measurable fun n : ℕ => ENNReal.ofReal (C * Real.exp (n : ℝ)) := measurable_of_countable _
    exact h2.comp this
  refine ae_le_of_forall_setLIntegral_le_of_sigmaFinite (Measure.measurable_rnDeriv _ _) fun s hs _ => ?_
  rw [← withDensity_apply _ hs, h.dens, ← withDensity_apply _ hs]
  exact h.dom s

theorem rn_pos : ∀ᵐ z ∂α, 0 < (α.rnDeriv q z).toReal := by
  have := h.fin; have := h.prob
  filter_upwards [Measure.rnDeriv_pos h.ac, h.ac.ae_le (Measure.rnDeriv_lt_top α q)] with z h1 h2
  exact ENNReal.toReal_pos h1.ne' h2.ne

theorem ell_le (hC : 0 < C) : ∀ᵐ z ∂α, ell α q z ≤ Real.log C + w z := by
  filter_upwards [h.rn_pos, h.ac.ae_le (h.rn_le hC)] with z h1 h2
  have h3 := ENNReal.toReal_mono ENNReal.ofReal_ne_top h2
  rw [ENNReal.toReal_ofReal (by positivity)] at h3
  have := Real.log_le_log h1 h3
  rwa [Real.log_mul hC.ne' (Real.exp_pos _).ne', Real.log_exp] at this

/-- The tail of the index. -/
theorem w_tail (_hC : 0 < C) (hc : 0 < c) (M : ℕ) :
    ∫⁻ z, ((w z - M : ℕ) : ℝ≥0∞) ∂α ≤ ENNReal.ofReal (C * Real.exp (-c * M) / (1 - Real.exp (-c))) := by
  have h1 : ∀ z, ((w z - M : ℕ) : ℝ≥0∞) = ∑' n : ℕ, {z | n + M + 1 ≤ w z}.indicator 1 z := fun z => by
    rw [tsum_eq_sum (s := Finset.range (w z - M))]
    · rw [Finset.sum_congr rfl (g := fun _ => (1 : ℝ≥0∞))]
      · simp
      · intro n hn
        have := Finset.mem_range.1 hn
        have h2 : z ∈ {z | n + M + 1 ≤ w z} := show n + M + 1 ≤ w z by omega
        exact indicator_of_mem h2 _
    · intro n hn
      have : ¬ n < w z - M := fun h => hn (Finset.mem_range.2 h)
      have h2 : z ∉ {z | n + M + 1 ≤ w z} := show ¬ n + M + 1 ≤ w z by omega
      exact indicator_of_notMem h2 _
  have ms : ∀ n : ℕ, MeasurableSet {z | n + M + 1 ≤ w z} := fun n => h.mw (measurableSet_Ici (a := n + M + 1))
  simp only [h1]
  rw [lintegral_tsum fun n => (measurable_one.indicator (ms n)).aemeasurable]
  simp only [lintegral_indicator_one (ms _)]
  have he : Real.exp (-c) < 1 := exp_small (by linarith)
  have hs := (hasSum_geometric_of_lt_one (Real.exp_pos (-c)).le he).mul_left (C * Real.exp (-c * M))
  rw [div_eq_mul_inv, ← hs.tsum_eq, ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity) hs.summable]
  refine ENNReal.tsum_le_tsum fun n => (h.tail _).trans (ENNReal.ofReal_le_ofReal ?_)
  rw [mul_assoc, ← Real.exp_nat_mul, ← Real.exp_add]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) _hC.le
  push_cast; nlinarith

theorem w_int (hC : 0 < C) (hc : 0 < c) : Integrable (fun z => (w z : ℝ)) α := by
  have mw : Measurable fun z => (w z : ℝ) := (measurable_of_countable (fun n : ℕ => (n : ℝ))).comp h.mw
  refine ⟨mw.aestronglyMeasurable, ?_⟩
  have h1 := h.w_tail hC hc 0
  rw [hasFiniteIntegral_iff_ofReal (.of_forall fun z => Nat.cast_nonneg _)]
  simp only [Nat.sub_zero] at h1
  simp only [ENNReal.ofReal_natCast]
  exact h1.trans_lt ENNReal.ofReal_lt_top

/-- The negative tail of the logarithm. -/
theorem inv_int : ∫⁻ z, ENNReal.ofReal (Real.exp (-ell α q z)) ∂α ≤ ENNReal.ofReal C := by
  have := h.fin; have := h.prob
  have h1 : ∀ᵐ z ∂α, ENNReal.ofReal (Real.exp (-ell α q z)) = (α.rnDeriv q z)⁻¹ := by
    filter_upwards [h.rn_pos] with z hz
    rw [ell, Real.exp_neg, Real.exp_log hz, ENNReal.ofReal_inv_of_pos hz, ENNReal.ofReal_toReal]
    intro h2; rw [h2] at hz; simp at hz
  rw [lintegral_congr_ae h1]
  have e : ∫⁻ z, (α.rnDeriv q z)⁻¹ ∂α = ∫⁻ z, α.rnDeriv q z * (α.rnDeriv q z)⁻¹ ∂q := by
    calc _ = ∫⁻ z, (α.rnDeriv q z)⁻¹ ∂(q.withDensity (α.rnDeriv q)) := by rw [h.dens]
      _ = _ := lintegral_withDensity_eq_lintegral_mul _ (Measure.measurable_rnDeriv _ _) (Measure.measurable_rnDeriv _ _).inv
  rw [e]
  refine le_trans (lintegral_mono fun z => ?_) (le_of_eq_of_le (lintegral_one) h.mass)
  exact ENNReal.mul_inv_le_one _

theorem ell_int (hC : 0 < C) (hc : 0 < c) : Integrable (ell α q) α := by
  have := h.prob
  have me : Measurable (ell α q) := measurable_ell
  have h1 : Integrable (fun z => Real.exp (-ell α q z)) α := by
    refine ⟨me.neg.exp.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (.of_forall fun z => (Real.exp_pos _).le)]
    exact h.inv_int.trans_lt ENNReal.ofReal_lt_top
  have h2 : Integrable (fun z => |Real.log C| + w z + Real.exp (-ell α q z)) α :=
    ((integrable_const _).add (h.w_int hC hc)).add h1
  refine h2.mono' me.aestronglyMeasurable ?_
  filter_upwards [h.ell_le hC] with z hz
  have a1 := le_abs_self (Real.log C)
  have a2 := Real.add_one_le_exp (-ell α q z)
  have a3 := Real.exp_pos (-ell α q z)
  have a4 : (0 : ℝ) ≤ w z := Nat.cast_nonneg _
  have a5 := abs_nonneg (Real.log C)
  rw [Real.norm_eq_abs, abs_le]; constructor <;> linarith

/-- Change of the density under the exchange. -/
theorem key {f : E → ℝ≥0∞} {Γ : Measure Z} (hΓ : Γ.map σ = Γ) (hf : Measurable f) (hq : q = Γ.withDensity (f ∘ r))
    {G : Z → ℝ≥0∞} (hG : Measurable G) :
    ∫⁻ z, G (σ z) * f (r (σ z)) * (α.rnDeriv q z * f (r z))⁻¹ ∂α ≤ ∫⁻ z, G z ∂q := by
  have mfr : Measurable (f ∘ r) := hf.comp h.mr
  have mρ : Measurable (α.rnDeriv q) := Measure.measurable_rnDeriv _ _
  have m1 : Measurable fun z => G (σ z) * f (r (σ z)) := (hG.comp h.mσ).mul (mfr.comp h.mσ)
  have m2 : Measurable fun z => G (σ z) * f (r (σ z)) * (α.rnDeriv q z * f (r z))⁻¹ := m1.mul (mρ.mul mfr).inv
  have e1 : ∫⁻ z, G (σ z) * f (r (σ z)) * (α.rnDeriv q z * f (r z))⁻¹ ∂α =
      ∫⁻ z, f (r z) * (α.rnDeriv q z * (G (σ z) * f (r (σ z)) * (α.rnDeriv q z * f (r z))⁻¹)) ∂Γ := by
    calc _ = ∫⁻ z, G (σ z) * f (r (σ z)) * (α.rnDeriv q z * f (r z))⁻¹ ∂(q.withDensity (α.rnDeriv q)) := by rw [h.dens]
      _ = ∫⁻ z, α.rnDeriv q z * (G (σ z) * f (r (σ z)) * (α.rnDeriv q z * f (r z))⁻¹) ∂q :=
        lintegral_withDensity_eq_lintegral_mul _ mρ m2
      _ = ∫⁻ z, α.rnDeriv q z * (G (σ z) * f (r (σ z)) * (α.rnDeriv q z * f (r z))⁻¹) ∂(Γ.withDensity (f ∘ r)) :=
        congrArg (fun μ : Measure Z => ∫⁻ z, α.rnDeriv q z * (G (σ z) * f (r (σ z)) * (α.rnDeriv q z * f (r z))⁻¹) ∂μ) hq
      _ = _ := lintegral_withDensity_eq_lintegral_mul _ mfr (mρ.mul m2)
  rw [e1]
  calc _ ≤ ∫⁻ z, G (σ z) * f (r (σ z)) ∂Γ := lintegral_mono fun z => by
        show f (r z) * (α.rnDeriv q z * (G (σ z) * f (r (σ z)) * (α.rnDeriv q z * f (r z))⁻¹)) ≤ _
        calc _ = G (σ z) * f (r (σ z)) * ((α.rnDeriv q z * f (r z)) * (α.rnDeriv q z * f (r z))⁻¹) := by ring
          _ ≤ G (σ z) * f (r (σ z)) * 1 := by gcongr; exact ENNReal.mul_inv_le_one _
          _ = _ := mul_one _
    _ = ∫⁻ z, G z * f (r z) ∂(Γ.map σ) := (lintegral_map (hG.mul mfr) h.mσ).symm
    _ = ∫⁻ z, f (r z) * G z ∂Γ := by rw [hΓ]; exact lintegral_congr fun z => mul_comm _ _
    _ = ∫⁻ z, G z ∂q := by rw [hq]; exact (lintegral_withDensity_eq_lintegral_mul _ mfr hG).symm

/-- **The entropy inequality.** -/
theorem main (hC : 0 < C) (hc : 0 < c) {g : Z → ℝ} (hg : Measurable g) {B : ℝ} (hB : ∀ z, |g z| ≤ B) :
    ∫ z, g (σ z) ∂α ≤ ∫ z, ell α q z ∂α + Real.log (∫ z, Real.exp (g z) ∂q) := by
  have := h.fin; have := h.prob
  obtain ⟨Γ, f, hΓ, hf, hq⟩ := h.sym
  have ig : Integrable (fun z => Real.exp (g z)) q :=
    Integrable.of_bound hg.exp.aestronglyMeasurable (Real.exp B) (.of_forall fun z => by
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]; exact Real.exp_le_exp.2 ((le_abs_self _).trans (hB z)))
  set K := ∫ z, Real.exp (g z) ∂q with hK
  have hK0 : 0 < K := by
    have hne := h.ne
    rw [hK, integral_pos_iff_support_of_nonneg (fun z => (Real.exp_pos _).le) ig]
    have : Function.support (fun z => Real.exp (g z)) = univ := eq_univ_of_forall fun z => (Real.exp_pos _).ne'
    rw [this]; exact (Measure.measure_univ_ne_zero.2 hne).bot_lt
  have mfr : Measurable (f ∘ r) := hf.comp h.mr
  have f1 : ∀ᵐ z ∂α, f (r z) ≠ 0 ∧ f (r z) ≠ ⊤ := by
    refine h.ac.ae_le ?_
    have a1 : ∀ᵐ z ∂q, f (r z) ≠ 0 := by
      rw [hq, ae_withDensity_iff mfr]; exact .of_forall fun z hz => hz
    have a2 : ∀ᵐ z ∂Γ, f (r z) < ⊤ := by
      refine ae_lt_top mfr ?_
      have := measure_ne_top q univ
      rw [hq, withDensity_apply _ .univ, Measure.restrict_univ] at this
      exact this
    have a3 : ∀ᵐ z ∂q, f (r z) < ⊤ := by
      rw [hq]; exact (withDensity_absolutelyContinuous _ _).ae_le a2
    filter_upwards [a1, a3] with z b1 b2 using ⟨b1, b2.ne⟩
  have f2 : ∀ᵐ z ∂α, f (r (σ z)) ≠ 0 ∧ f (r (σ z)) ≠ ⊤ := by
    have mS : MeasurableSet {e : E | f e ≠ 0 ∧ f e ≠ ⊤} :=
      (hf (measurableSet_singleton 0).compl).inter (hf (measurableSet_singleton ⊤).compl)
    have a1 : ∀ᵐ e ∂α.map r, f e ≠ 0 ∧ f e ≠ ⊤ := (ae_map_iff h.mr.aemeasurable mS).2 f1
    rw [h.law] at a1
    exact (ae_map_iff (h.mr.comp h.mσ).aemeasurable mS).1 a1
  set φ : E → ℝ := fun e => Real.log (f e).toReal
  have mφ : Measurable φ := hf.ennreal_toReal.log
  have me : Measurable (ell α q) := measurable_ell
  set T : Z → ℝ := fun z => g (σ z) + (φ (r (σ z)) - φ (r z)) - ell α q z with hT
  have mT : Measurable T := ((hg.comp h.mσ).add (((mφ.comp h.mr).comp h.mσ).sub (mφ.comp h.mr))).sub me
  have t1 : ∫⁻ z, ENNReal.ofReal (Real.exp (T z)) ∂α ≤ ENNReal.ofReal K := by
    have a1 := h.key hΓ hf hq (G := fun z => ENNReal.ofReal (Real.exp (g z))) hg.exp.ennreal_ofReal
    rw [← ofReal_integral_eq_lintegral_ofReal ig (.of_forall fun z => (Real.exp_pos _).le)] at a1
    refine le_trans (le_of_eq (lintegral_congr_ae ?_)) a1
    filter_upwards [f1, f2, h.rn_pos] with z b1 b2 b3
    have c1 : 0 < (f (r z)).toReal := ENNReal.toReal_pos b1.1 b1.2
    have c2 : 0 < (f (r (σ z))).toReal := ENNReal.toReal_pos b2.1 b2.2
    have b4 : α.rnDeriv q z ≠ ⊤ := fun h2 => by rw [h2] at b3; simp at b3
    have e1 : Real.exp (T z) = Real.exp (g (σ z)) * (f (r (σ z))).toReal * ((α.rnDeriv q z).toReal * (f (r z)).toReal)⁻¹ := by
      rw [hT]
      simp only [φ, ell]
      rw [Real.exp_sub, Real.exp_add, Real.exp_sub, Real.exp_log c1, Real.exp_log c2, Real.exp_log b3]
      field_simp
    rw [e1, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (Real.exp_pos _).le, ENNReal.ofReal_toReal b2.2,
      ENNReal.ofReal_inv_of_pos (by positivity), ENNReal.ofReal_mul b3.le, ENNReal.ofReal_toReal b4, ENNReal.ofReal_toReal b1.2]
  set W : Z → ℝ := fun z => Real.exp (T z) / K
  have iE : Integrable (fun z => Real.exp (T z)) α := by
    refine ⟨mT.exp.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (.of_forall fun z => (Real.exp_pos _).le)]
    exact t1.trans_lt ENNReal.ofReal_lt_top
  have iW : Integrable W α := iE.div_const K
  have hW : ∫ z, W z ∂α ≤ 1 := by
    rw [integral_div, div_le_one hK0]
    rw [← ofReal_integral_eq_lintegral_ofReal iE (.of_forall fun z => (Real.exp_pos _).le)] at t1
    exact (ENNReal.ofReal_le_ofReal_iff hK0.le).1 t1
  have iℓ := h.ell_int hC hc
  have igσ : Integrable (fun z => g (σ z)) α :=
    Integrable.of_bound (hg.comp h.mσ).aestronglyMeasurable B (.of_forall fun z => hB _)
  have hfin := mean_nonneg (H := fun z => (Real.log K - 1) + W z - g (σ z) + ell α q z) ((mφ.comp h.mr).comp h.mσ)
    (mφ.comp h.mr) (by
      rw [← Measure.map_map mφ h.mr, h.law, Measure.map_map mφ (h.mr.comp h.mσ)]; rfl)
    ((((integrable_const _).add iW).sub igσ).add iℓ) (.of_forall fun z => by
      have a1 : T z - Real.log K + 1 ≤ W z := by
        have := Real.add_one_le_exp (T z - Real.log K)
        rwa [Real.exp_sub, Real.exp_log hK0] at this
      show φ (r (σ z)) - φ (r z) ≤ _
      have a2 : T z = g (σ z) + (φ (r (σ z)) - φ (r z)) - ell α q z := rfl
      linarith)
  have e2 : ∫ z, ((Real.log K - 1) + W z - g (σ z) + ell α q z) ∂α =
      (Real.log K - 1) + ∫ z, W z ∂α - ∫ z, g (σ z) ∂α + ∫ z, ell α q z ∂α := by
    have j1 : Integrable (fun z => (Real.log K - 1) + W z) α := (integrable_const _).add iW
    have j2 : Integrable (fun z => (Real.log K - 1) + W z - g (σ z)) α := j1.sub igσ
    rw [integral_add j2 iℓ, integral_sub j1 igσ, integral_add (integrable_const _) iW]
    simp
  rw [e2] at hfin
  linarith

/-- The mean of the logarithm. -/
theorem ell_mean (hC : 0 < C) (hc : 0 < c) :
    ∫ z, ell α q z ∂α ≤ |Real.log C| + C / (1 - Real.exp (-c)) := by
  have := h.prob
  have h1 := h.w_int hC hc
  have he : Real.exp (-c) < 1 := exp_small (by linarith)
  have h2 : ∫ z, (w z : ℝ) ∂α ≤ C / (1 - Real.exp (-c)) := by
    have h3 := h.w_tail hC hc 0
    simp only [Nat.sub_zero, Nat.cast_zero, mul_zero, Real.exp_zero, mul_one] at h3
    simp only [← ENNReal.ofReal_natCast] at h3
    rw [← ofReal_integral_eq_lintegral_ofReal h1 (.of_forall fun z => Nat.cast_nonneg _)] at h3
    exact (ENNReal.ofReal_le_ofReal_iff (div_nonneg hC.le (by linarith))).1 h3
  have h3 : ∫ z, ell α q z ∂α ≤ ∫ z, (|Real.log C| + (w z : ℝ)) ∂α := by
    refine integral_mono_ae (h.ell_int hC hc) ((integrable_const _).add h1) ?_
    filter_upwards [h.ell_le hC] with z hz
    have := le_abs_self (Real.log C)
    show ell α q z ≤ |Real.log C| + (w z : ℝ)
    linarith
  rw [integral_add (integrable_const _) h1] at h3
  simp only [integral_const, probReal_univ, one_smul] at h3
  linarith

end Ent

/-- **Sets which are small for `q` are small for the exchanged law.** -/
theorem nullStep : NullStep := by
  intro C c hC hc η hη
  set C₁ := |Real.log C| + C / (1 - Real.exp (-c)) + Real.log (C + 1)
  have he : Real.exp (-c) < 1 := exp_small (by linarith)
  have hC₁ : 0 ≤ C₁ := by
    have a1 : 0 ≤ C / (1 - Real.exp (-c)) := div_nonneg hC.le (by linarith)
    have a2 : 0 ≤ Real.log (C + 1) := Real.log_nonneg (by linarith)
    have a3 := abs_nonneg (Real.log C)
    positivity
  set t := C₁ / η + 1
  have ht : 0 < t := by positivity
  refine ⟨Real.exp (-t), Real.exp_pos _, ?_⟩
  intro Z E _ _ α q σ r w h B hB hqB
  have := h.fin; have := h.prob
  set g : Z → ℝ := B.indicator fun _ => t
  have mg : Measurable g := measurable_const.indicator hB
  have h1 := h.main hC hc mg (B := t) fun z => by
    by_cases hz : z ∈ B
    · simp [g, hz, abs_of_pos ht]
    · simp [g, hz, ht.le]
  have e1 : ∫ z, g (σ z) ∂α = t * α.real (σ ⁻¹' B) := by
    have : (fun z => g (σ z)) = (σ ⁻¹' B).indicator fun _ => t := rfl
    rw [this, integral_indicator_const _ (h.mσ hB), smul_eq_mul, mul_comm]
  have e2 : ∫ z, Real.exp (g z) ∂q ≤ C + 1 := by
    have a1 : ∀ z, Real.exp (g z) ≤ 1 + B.indicator (fun _ => Real.exp t) z := fun z => by
      by_cases hz : z ∈ B
      · simp [g, hz]
      · simp [g, hz]
    have i2 : Integrable (B.indicator fun _ => Real.exp t) q := (integrable_const _).indicator hB
    have a2 := integral_mono_of_nonneg (μ := q) (.of_forall fun z => (Real.exp_pos (g z)).le) ((integrable_const 1).add i2)
      (.of_forall a1)
    refine a2.trans ?_
    show ∫ z, (1 + B.indicator (fun _ => Real.exp t) z) ∂q ≤ _
    rw [integral_add (integrable_const _) i2, integral_indicator_const _ hB, integral_const, smul_eq_mul, smul_eq_mul, mul_one]
    have b1 : q.real univ ≤ C := ENNReal.toReal_le_of_le_ofReal hC.le h.mass
    have b2 : q.real B ≤ Real.exp (-t) := ENNReal.toReal_le_of_le_ofReal (Real.exp_pos _).le hqB
    have b3 : q.real B * Real.exp t ≤ 1 := by
      calc _ ≤ Real.exp (-t) * Real.exp t := mul_le_mul_of_nonneg_right b2 (Real.exp_pos _).le
        _ = 1 := by rw [← Real.exp_add]; simp
    linarith
  have e3 : Real.log (∫ z, Real.exp (g z) ∂q) ≤ Real.log (C + 1) := by
    rcases eq_or_lt_of_le (integral_nonneg fun z => (Real.exp_pos (g z)).le : 0 ≤ ∫ z, Real.exp (g z) ∂q) with h0 | h0
    · rw [← h0, Real.log_zero]; exact Real.log_nonneg (by linarith)
    · exact Real.log_le_log h0 e2
  have h2 := h.ell_mean hC hc
  have h3 : t * α.real (σ ⁻¹' B) ≤ C₁ := by rw [← e1]; linarith
  have h4 : α.real (σ ⁻¹' B) ≤ η := by
    by_contra hn
    push Not at hn
    have : C₁ < t * η := by
      show C₁ < (C₁ / η + 1) * η
      rw [add_mul, div_mul_cancel₀ _ hη.ne']; linarith
    nlinarith [mul_lt_mul_of_pos_left hn ht]
  rw [← ofReal_measureReal (measure_ne_top _ _)]
  exact ENNReal.ofReal_le_ofReal h4

end IGBlueprint.Lib.N12_2Fin
