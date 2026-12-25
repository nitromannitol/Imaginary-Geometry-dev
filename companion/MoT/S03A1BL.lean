import MoT.S03A1BK
import MoT.S03A1BD
import MoT.S03A1BH
import MoT.S03A1BI

/-!
# A1b, part L: the comparison in mean of two averages at the same scale
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint LQGMetric
open QuantumZipper.CameronMartin
open scoped NNReal ENNReal Real

namespace MoT.S03A1B

open MoT.Anc MoT.S03F1

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X] [Nontrivial X] [MeasurableSpace X] [BorelSpace X]
  {ν : Measure X} [ν.IsAddHaarMeasure]
  {U : Window} {g : ℂ → ℂ → ℝ} {σ Λ s₀ B s lam : ℝ}
  {ι : X → ℂ} {K : Set X} {φ ψ a b χ : ℂ → ℝ} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {h : Ω → Fld U}

/-- At each scale there is a ring which fits. -/
def RingEx (σ : ℝ) (U : Window) (ι : X → ℂ) (K : Set X) (s₀ B : ℝ) : Prop :=
  ∀ s ≥ s₀, ∃ χ, Adm U ι K s₀ χ ∧ Prof B χ ∧ Ring σ χ s

theorem Geo.nd_int (G : Geo σ U g ι K Λ s₀) (H : IsGauss U (lk σ g) P h) (hm : Measurable h) (hφ : Adm U ι K s₀ φ) (pφ : Dns φ)
    (hs : s₀ ≤ s) : Integrable (fun p : Ω × X => nd lam σ ι K φ (h p.1) s p.2) (P.prod (ν.restrict K)) := by
  have := H.prob
  have hmm := nd_meas (lam := lam) (σ := σ) hφ G.iso.continuous G.comp.measurableSet hs hm
  refine ⟨hmm.aestronglyMeasurable, ?_⟩
  unfold HasFiniteIntegral
  rw [lintegral_prod_symm _ hmm.enorm.aemeasurable]
  refine (setLIntegral_mono' G.comp.measurableSet fun t ht => G.mean H hm hφ pφ ht hs).trans_lt ?_
  rw [setLIntegral_const]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top G.comp.measure_lt_top

/-- `ρ` cut to `K`. -/
def rK (lam : ℝ) (g : ℂ → ℂ → ℝ) (ι : X → ℂ) (K : Set X) (t : X) : ℝ := Real.exp (lam ^ 2 / 2 * Rk g ι K t)

theorem rK_eq {t : X} (ht : t ∈ K) : rK lam g ι K t = rh lam g ι t := by unfold rK rh Rk; rw [indicator_of_mem ht]

/-- The error from the function `g`. -/
def er (lam σ : ℝ) (g : ℂ → ℂ → ℝ) (ι : X → ℂ) (K : Set X) (φ : ℂ → ℝ) (P : Measure Ω) (h : Ω → Fld U) (s : ℝ) (ω : Ω) (t : X) : ℝ :=
  nd lam σ ι K φ (h ω) s t - rK lam g ι K t * wick (Yp lam h) P (tst U ι K φ s t) ω

theorem Geo.er_le (G : Geo σ U g ι K Λ s₀) (H : IsGauss U (lk σ g) P h) (hm : Measurable h) (hφ : Adm U ι K s₀ φ) (pφ : Dns φ)
    (hs : s₀ ≤ s) (hmw : Measurable fun p : Ω × X => wick (Yp lam h) P (tst U ι K φ s p.2) p.1) :
    (Measurable fun p : Ω × X => er lam σ g ι K φ P h s p.1 p.2) ∧
    ∫⁻ ω, ∫⁻ t in K, ‖er lam σ g ι K φ P h s ω t‖ₑ ∂ν ∂P ≤ ENNReal.ofReal (cD lam Λ * Real.exp (-s)) * ν K := by
  have := H.prob
  have hmm := nd_meas (lam := lam) (σ := σ) hφ G.iso.continuous G.comp.measurableSet hs hm
  have hr : Measurable fun p : Ω × X => rK lam g ι K p.2 := ((G.Rm.const_mul _).exp).comp measurable_snd
  have hme : Measurable fun p : Ω × X => er lam σ g ι K φ P h s p.1 p.2 := hmm.sub (hr.mul hmw)
  refine ⟨hme, ?_⟩
  rw [lintegral_lintegral_swap (f := fun ω t => ‖er lam σ g ι K φ P h s ω t‖ₑ) hme.enorm.aemeasurable]
  refine (setLIntegral_mono' G.comp.measurableSet (g := fun _ => ENNReal.ofReal (cD lam Λ * Real.exp (-s))) fun t ht => ?_).trans
    (le_of_eq (setLIntegral_const _ _))
  have e : ∀ ω, ‖er lam σ g ι K φ P h s ω t‖ₑ = ‖ra lam σ U g ι K φ s t - rh lam g ι t‖ₑ * ‖wick (Yp lam h) P (tst U ι K φ s t) ω‖ₑ :=
    fun ω => by unfold er; rw [nd_eq G.cts H, rK_eq ht, ← sub_mul, enorm_mul]
  simp only [e]
  have hw : Measurable fun ω => ‖wick (Yp lam h) P (tst U ι K φ s t) ω‖ₑ := (hmw.comp measurable_prodMk_right).enorm
  rw [lintegral_const_mul _ hw, lint_wick G.cts H hm, mul_one, ← ofReal_norm]
  exact ENNReal.ofReal_le_ofReal (G.close hφ pφ ht hs)

theorem star_one (hlam : lam ≠ 0) (hσ : 0 ≤ σ) (hd2 : Module.finrank ℝ X ≤ 2) (hb : lam ^ 2 * (1 + σ) < 2 * Module.finrank ℝ X) :
    ∃ r > 0, ∀ (U : Window) (g : ℂ → ℂ → ℝ) (ι : X → ℂ) (K : Set X) (Λ s₀ B : ℝ), Geo σ U g ι K Λ s₀ → RingEx σ U ι K s₀ B →
      ∃ C, 0 ≤ C ∧ ∀ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (h : Ω → Fld U), IsGauss U (lk σ g) P h → Measurable h →
        ∀ a b, Adm U ι K s₀ a → Adm U ι K s₀ b → Prof B a → Prof B b → (∀ z, a z ≠ 0 → ‖z‖ ≤ 3) → (∀ z, b z ≠ 0 → ‖z‖ ≤ 3) →
        ∀ s ≥ s₀, ∀ f : X → ℝ, Measurable f → (∀ t, |f t| ≤ 1) →
          ∫⁻ ω, ‖∫ t in K, f t * (nd lam σ ι K a (h ω) s t - nd lam σ ι K b (h ω) s t) ∂ν‖ₑ ∂P ≤ ENNReal.ofReal (C * Real.exp (-(r * s))) := by
  have hd1 : (1 : ℝ) ≤ Module.finrank ℝ X := by exact_mod_cast (Module.finrank_pos : 0 < Module.finrank ℝ X)
  have hβ : 0 < lam ^ 2 * (1 + σ) := by positivity
  obtain ⟨η, hη, hηd, r, hr, hcmp⟩ := compare hβ hd1 (by exact_mod_cast hd2) hb
  refine ⟨min r 1, by positivity, fun U g ι K Λ s₀ B G hR => ?_⟩
  obtain ⟨M, hM0, hM1, hM2⟩ := int_qd (ν := ν) G.iso G.comp hη hηd
  rcases le_or_gt 0 B with hB | hB
  swap
  · refine ⟨0, le_rfl, fun Ω _ P h H hm a b ha hb' pa pb => ?_⟩
    exact absurd ((integral_nonneg fun w => mul_nonneg (abs_nonneg _) (pa.nonneg w)).trans (pa.pot 0 (by simp))) (not_le.2 hB)
  have hΛ := G.Λ0
  obtain ⟨C₁, hC₁, hc⟩ := hcmp (cF lam B Λ) M (by unfold cF; positivity) hM0
  set ρ := Real.exp (lam ^ 2 / 2 * Λ) with hρ
  have hρ0 : 0 < ρ := Real.exp_pos _
  refine ⟨ρ * C₁ + (cD lam Λ * M + cD lam Λ * M), by have := cD_nonneg (lam := lam) hΛ; positivity,
    fun Ω _ P h H hm a b ha hb' pa pb ha3 hb3 s hs f hf hf1 => ?_⟩
  have := H.prob
  obtain ⟨χ, hχ, pχ, hRχ⟩ := hR s hs
  have F := G.fam (lam := lam) H hm ha hb' hχ pa pb pχ ha3 hb3 hRχ hs
  have hs0 : 0 < s := by linarith [G.s1]
  have hKm := G.comp.measurableSet
  have hνK : ν K < ⊤ := G.comp.measure_lt_top
  -- the weight
  set f' : X → ℝ := fun t => f t * rK lam g ι K t * ρ⁻¹ with hf'
  have mrK : Measurable (rK lam g ι K) := (G.Rm.const_mul _).exp
  have rKle : ∀ t, |rK lam g ι K t| ≤ ρ := fun t => by
    unfold rK
    rw [abs_of_pos (Real.exp_pos _)]
    refine Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left ?_ (by positivity))
    by_cases ht : t ∈ K
    · unfold Rk; rw [indicator_of_mem ht]; exact (abs_le.1 (G.Rle t ht t ht)).2
    · unfold Rk; rw [indicator_of_notMem ht]; exact hΛ
  have hf'1 : ∀ t, |f' t| ≤ 1 := fun t => by
    rw [hf', abs_mul, abs_mul, abs_of_pos (inv_pos.2 hρ0)]
    calc |f t| * |rK lam g ι K t| * ρ⁻¹ ≤ 1 * ρ * ρ⁻¹ :=
          mul_le_mul_of_nonneg_right (mul_le_mul (hf1 t) (rKle t) (abs_nonneg _) zero_le_one) (inv_nonneg.2 hρ0.le)
      _ = 1 := by rw [one_mul, mul_inv_cancel₀ hρ0.ne']
  have hqm : Measurable (Function.uncurry (qd ι s)) := by
    have h1 : Continuous fun p : X × X => ‖ι p.1 - ι p.2‖ :=
      ((G.iso.continuous.comp continuous_fst).sub (G.iso.continuous.comp continuous_snd)).norm
    exact measurable_const.min (measurable_const.max (Real.measurable_log.comp h1.measurable).neg)
  have hc1 := hc Ω (Test U) X _ _ P (Yp lam h) _ _ _ K s (qd ι s) ν inferInstance f' F hKm hM1 (fun t => measure_singleton t)
    measurableSet_diagonal ((hf.mul mrK).mul_const _) hf'1 hqm (hM2 s)
  obtain ⟨mea, ea⟩ := G.er_le (ν := ν) (lam := lam) H hm ha pa.toDns hs F.mwa
  obtain ⟨meb, eb⟩ := G.er_le (ν := ν) (lam := lam) H hm hb' pb.toDns hs F.mwb
  have iwa := (int_wick F hνK F.mwa).prod_right_ae
  have iwb := (int_wick F hνK F.mwb).prod_right_ae
  have ina := (G.nd_int (ν := ν) (lam := lam) H hm ha pa.toDns hs).prod_right_ae
  have inb := (G.nd_int (ν := ν) (lam := lam) H hm hb' pb.toDns hs).prod_right_ae
  have hpt : ∀ᵐ ω ∂P, ‖∫ t in K, f t * (nd lam σ ι K a (h ω) s t - nd lam σ ι K b (h ω) s t) ∂ν‖ₑ ≤
      ENNReal.ofReal ρ * ‖∫ t in K, f' t * (wick (Yp lam h) P (tst U ι K a s t) ω - wick (Yp lam h) P (tst U ι K b s t) ω) ∂ν‖ₑ +
        (∫⁻ t in K, ‖er lam σ g ι K a P h s ω t‖ₑ ∂ν + ∫⁻ t in K, ‖er lam σ g ι K b P h s ω t‖ₑ ∂ν) := by
    filter_upwards [iwa, iwb, ina, inb] with ω wa wb na nb
    have bd : ∀ {F : X → ℝ}, Integrable F (ν.restrict K) → ∀ {w : X → ℝ}, Measurable w → ∀ {A : ℝ}, (∀ t, |w t| ≤ A) →
        Integrable (fun t => w t * F t) (ν.restrict K) := fun hF w hw A hA =>
      hF.bdd_mul hw.aestronglyMeasurable (ae_of_all _ fun t => by rw [Real.norm_eq_abs]; exact hA t)
    have ea' : Integrable (fun t => er lam σ g ι K a P h s ω t) (ν.restrict K) := na.sub (bd wa mrK rKle)
    have eb' : Integrable (fun t => er lam σ g ι K b P h s ω t) (ν.restrict K) := nb.sub (bd wb mrK rKle)
    have i1 := bd ea' hf hf1
    have i2 := bd eb' hf hf1
    have i3 := (bd (wa.sub wb) ((hf.mul mrK).mul_const ρ⁻¹) hf'1).const_mul ρ
    have e : ∫ t in K, f t * (nd lam σ ι K a (h ω) s t - nd lam σ ι K b (h ω) s t) ∂ν =
        ρ * ∫ t in K, f' t * (wick (Yp lam h) P (tst U ι K a s t) ω - wick (Yp lam h) P (tst U ι K b s t) ω) ∂ν +
          ((∫ t in K, f t * er lam σ g ι K a P h s ω t ∂ν) - ∫ t in K, f t * er lam σ g ι K b P h s ω t ∂ν) := by
      rw [← integral_const_mul, ← integral_sub i1 i2]
      refine Eq.trans (integral_congr_ae (ae_of_all _ fun t => ?_)) (integral_add i3 (i1.sub i2))
      simp only [hf', er]
      field_simp; ring
    have n1 : ∀ {F : X → ℝ}, ‖∫ t in K, f t * F t ∂ν‖ₑ ≤ ∫⁻ t in K, ‖F t‖ₑ ∂ν := fun {F} => by
      refine (enorm_integral_le_lintegral_enorm _).trans (lintegral_mono fun t => ?_)
      rw [enorm_mul]
      refine mul_le_of_le_one_left zero_le ?_
      rw [← ofReal_norm, ← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (hf1 t)
    rw [e]
    refine (enorm_add_le _ _).trans (add_le_add (le_of_eq ?_) (enorm_sub_le.trans (add_le_add n1 n1)))
    rw [enorm_mul, ← ofReal_norm ρ, Real.norm_of_nonneg hρ0.le]
  refine (lintegral_mono_ae hpt).trans ?_
  have mA : Measurable fun ω => ∫⁻ t in K, ‖er lam σ g ι K a P h s ω t‖ₑ ∂ν := mea.enorm.lintegral_prod_right'
  have mB : Measurable fun ω => ∫⁻ t in K, ‖er lam σ g ι K b P h s ω t‖ₑ ∂ν := meb.enorm.lintegral_prod_right'
  have mAB : Measurable fun ω => ∫⁻ t in K, ‖er lam σ g ι K a P h s ω t‖ₑ ∂ν + ∫⁻ t in K, ‖er lam σ g ι K b P h s ω t‖ₑ ∂ν := mA.add mB
  rw [lintegral_add_right _ mAB, lintegral_add_left mA, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  have hD := cD_nonneg (lam := lam) hΛ
  have he := Real.exp_pos (-s)
  have e1 : Real.exp (-(r * s)) ≤ Real.exp (-(min r 1 * s)) :=
    Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_right (min_le_left _ _) hs0.le))
  have e2 : Real.exp (-s) ≤ Real.exp (-(min r 1 * s)) := by
    refine Real.exp_le_exp.2 (neg_le_neg ?_)
    have := mul_le_mul_of_nonneg_right (min_le_right r 1) hs0.le; linarith
  have e3 : ENNReal.ofReal (cD lam Λ * Real.exp (-s)) * ν K ≤ ENNReal.ofReal (cD lam Λ * M * Real.exp (-(min r 1 * s))) := by
    refine (mul_le_mul_right hM1 _).trans ?_
    rw [← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have := mul_le_mul_of_nonneg_left e2 (mul_nonneg hD hM0); linarith
  refine (add_le_add (mul_le_mul_right hc1 _) (add_le_add (ea.trans e3) (eb.trans e3))).trans ?_
  rw [← ENNReal.ofReal_mul hρ0.le, ← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have := mul_le_mul_of_nonneg_left e1 (mul_nonneg hρ0.le hC₁)
  linarith

end MoT.S03A1B
