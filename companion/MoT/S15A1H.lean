import MoT.S15A1G

/-!
# 15.A1, part H: the occupation formula

`occ_A`: for a past event the two sides, as measures of the set of positions, agree on all half-lines `(-∞, q)`, so they agree (`occ_φ`). `occ`: then the two sides, as measures
of the past, agree.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S15A1

open MoT.S15A22 MoT.Sk15 MoT.S08A MoT.Anc

variable {γ W : ℝ} {v : ℝ≥0} {a : Stage} {ℓ : Stage → ℝ≥0 → ℝ≥0} {q β : ℝ}

/-! ## Borel versions -/

/-- `x_s`, read from the driver. -/
def xs (β : ℝ) (s : ℝ≥0) (a : Stage) : ℝ := (tr (drv a) (Tv β s (drv a))).re

theorem measurable_xs (β : ℝ) : Measurable fun p : Stage × ℝ≥0 => xs β p.2 p.1 := by
  have h1 : Measurable (Function.uncurry fun (t : ℝ≥0) (w : Dr) => tr w t) :=
    measurable_uncurry_of_continuous_of_measurable (fun w => Lib.StageLaw.continuous_creg _) measurable_tr
  have h2 : Measurable fun p : Stage × ℝ≥0 => drv p.1 := measurable_drv.comp measurable_fst
  have h3 : Measurable fun p : Stage × ℝ≥0 => Tv β p.2 (drv p.1) :=
    Measurable.comp (g := fun p : ℝ≥0 × Dr => Tv β p.1 p.2) (f := fun p : Stage × ℝ≥0 => (p.2, drv p.1)) (measurable_Tv2 β) (measurable_snd.prodMk h2)
  exact Complex.measurable_re.comp (Measurable.comp (g := Function.uncurry fun (t : ℝ≥0) (w : Dr) => tr w t)
    (f := fun p : Stage × ℝ≥0 => (Tv β p.2 (drv p.1), drv p.1)) h1 (h3.prodMk h2))

theorem xs_eq (h : Gd β ℓ a) (s : ℝ≥0) : xs β s a = cX ℓ a s := by rw [xs, tr_drv h.chord, Tv_cT h]; rfl

/-- The density with its cut at `x_v`, as a Borel function. -/
def dn (γ W : ℝ) (v : ℝ≥0) (p : Stage × ℝ) : ℝ≥0∞ :=
  if xs (bet γ W) v p.1 < p.2 then ENNReal.ofReal (Cst γ W) * martE (γ ^ 2) (W - 2) p.2 (drv p.1) (Tv (bet γ W) v (drv p.1)) else 0

theorem measurable_dn (γ W : ℝ) (v : ℝ≥0) : Measurable (dn γ W v) := by
  have h1 : Measurable fun p : Stage × ℝ => xs (bet γ W) v p.1 :=
    Measurable.comp (g := fun p : Stage × ℝ≥0 => xs (bet γ W) p.2 p.1) (f := fun p : Stage × ℝ => (p.1, v)) (measurable_xs _) (measurable_fst.prodMk measurable_const)
  have h2 : Measurable fun p : Stage × ℝ => drv p.1 := measurable_drv.comp measurable_fst
  exact Measurable.ite (measurableSet_lt h1 measurable_snd) ((measurable_martE measurable_snd h2 ((measurable_Tv _ v).comp h2)).const_mul _) measurable_const

theorem Cst_nonneg (hγ : 0 < γ) (hW : 0 < W) (hW' : W < γ ^ 2 / 2) : 0 ≤ Cst γ W :=
  mul_nonneg (mul_nonneg zero_le_two (bet_mem hγ hW hW').1.le) ENNReal.toReal_nonneg

theorem dn_eq (hγ : 0 < γ) (hW : 0 < W) (hW' : W < γ ^ 2 / 2) (h : Gd (bet γ W) ℓ a) (x : ℝ) :
    dn γ W v (a, x) = (Ioi (cX ℓ a v)).indicator (fun x => ENNReal.ofReal (den γ W ℓ a v x)) x := by
  unfold dn
  rw [xs_eq h, Tv_cT h]
  by_cases hx : cX ℓ a v < x
  · rw [ite_eq_left hx, indicator_of_mem (show x ∈ Ioi _ from hx), ← density_eq (sq_pos hγ) (Cst_nonneg hγ hW hW') h hx, den, sub_add_cancel]
  · rw [ite_eq_right hx, indicator_of_notMem (show x ∉ Ioi _ from hx)]

/-! ## The two sides -/

/-- The occupation after `v`. -/
def H1 (β : ℝ) (v : ℝ≥0) (φ : ℝ → ℝ≥0∞) (a : Stage) : ℝ≥0∞ := ∫⁻ s in Ioi v, φ (xs β s a) ∂Lev.leb

/-- The integral of the density. -/
def H2 (γ W : ℝ) (v : ℝ≥0) (φ : ℝ → ℝ≥0∞) (a : Stage) : ℝ≥0∞ := ∫⁻ x, dn γ W v (a, x) * φ x

theorem measurable_H1 (β : ℝ) (v : ℝ≥0) {φ : ℝ → ℝ≥0∞} (hφ : Measurable φ) : Measurable (H1 β v φ) := by
  have := sfin
  exact (hφ.comp (measurable_xs β)).lintegral_prod_right'

theorem measurable_mulφ (γ W : ℝ) (v : ℝ≥0) {φ : ℝ → ℝ≥0∞} (hφ : Measurable φ) : Measurable fun p : Stage × ℝ => dn γ W v p * φ p.2 :=
  (measurable_dn γ W v).mul (hφ.comp measurable_snd)

theorem measurable_H2 (γ W : ℝ) (v : ℝ≥0) {φ : ℝ → ℝ≥0∞} (hφ : Measurable φ) : Measurable (H2 γ W v φ) :=
  (measurable_mulφ γ W v hφ).lintegral_prod_right'

theorem H1_Iio (h : Gd β ℓ a) (hq : 0 < q) :
    H1 β v ((Iio q).indicator 1) a = SS β (gp q (drv a) (cT ℓ a v)) (aft (cT ℓ a v) (drv a)) := by
  rw [← labels h hq v]
  exact lintegral_congr fun s => by rw [xs_eq h]

theorem H2_Iio (hγ : γ ∈ Ioo 0 2) (hW : 0 < W) (hW' : W < γ ^ 2 / 2) (h : Gd (bet γ W) ℓ a) (hq : 0 < q) :
    H2 γ W v ((Iio q).indicator 1) a = mm γ W (gp q (drv a) (cT ℓ a v)) := by
  rw [← dens hγ hW hW' h hq, ← lintegral_indicator (measurableSet_Ioi.inter measurableSet_Iio)]
  refine lintegral_congr fun x => ?_
  rw [dn_eq hγ.1 hW hW' h]
  by_cases h1 : x ∈ Ioi (cX ℓ a v) <;> by_cases h2 : x ∈ Iio q <;> simp [indicator, mem_inter_iff, h1, h2]

theorem H_neg (hγ : γ ∈ Ioo 0 2) (hW : 0 < W) (hW' : W < γ ^ 2 / 2) (h : Gd (bet γ W) ℓ a) (hq : q ≤ 0) :
    H1 (bet γ W) v ((Iio q).indicator 1) a = 0 ∧ H2 γ W v ((Iio q).indicator 1) a = 0 := by
  constructor
  · refine (lintegral_congr fun s => ?_).trans lintegral_zero
    rw [xs_eq h]
    rw [indicator_of_notMem (show cX ℓ a s ∉ Iio q from fun h1 => (lt_of_lt_of_le h1 hq).not_ge (cX_nonneg h s))]
  · refine (lintegral_congr fun x => ?_).trans lintegral_zero
    rw [dn_eq hγ.1 hW hW' h]
    by_cases h1 : cX ℓ a v < x
    · rw [indicator_of_notMem (s := Iio q) (fun h2 : x < q => ((cX_nonneg h v).trans_lt h1).not_ge (h2.le.trans hq)), mul_zero]
    · rw [indicator_of_notMem (show x ∉ Ioi _ from h1), zero_mul]

/-! ## Fixed past event -/

theorem ind_mul {E : Type*} [MeasurableSpace E] {P : Measure Stage} {g : Stage → E} (hg : Measurable g) {A : Set E} (hA : MeasurableSet A) (f : Stage → ℝ≥0∞) :
    ∫⁻ a, A.indicator 1 (g a) * f a ∂P = ∫⁻ a in g ⁻¹' A, f a ∂P := by
  rw [← lintegral_indicator (hg hA)]
  refine lintegral_congr fun a => ?_
  by_cases h : g a ∈ A
  · rw [indicator_of_mem h, indicator_of_mem (show a ∈ g ⁻¹' A from h), Pi.one_apply, one_mul]
  · rw [indicator_of_notMem h, indicator_of_notMem (show a ∉ g ⁻¹' A from h), zero_mul]

/-- **The formula for a past event and all positions.** `B` is the past event. -/
theorem occ_φ (hγ : γ ∈ Ioo 0 2) (hW : 0 < W) (hW' : W < γ ^ 2 / 2) (hℓ : ContactClock γ W ℓ) (B : Set Stage)
    (hB : ∀ q : ℝ, 0 < q → ∫⁻ a in B, SS (bet γ W) (gp q (drv a) (cT ℓ a v)) (aft (cT ℓ a v) (drv a)) ∂fwdLaw γ W =
      ∫⁻ a in B, mm γ W (gp q (drv a) (cT ℓ a v)) ∂fwdLaw γ W) {φ : ℝ → ℝ≥0∞} (hφ : Measurable φ) :
    ∫⁻ a in B, H1 (bet γ W) v φ a ∂fwdLaw γ W = ∫⁻ a in B, H2 γ W v φ a ∂fwdLaw γ W := by
  have := prob_fwd hγ.1 W
  have := sfin
  set P := (fwdLaw γ W).restrict B with hP
  have hG : ∀ᵐ a ∂P, Gd (bet γ W) ℓ a := ae_restrict_of_ae (ae_gd hγ hW hℓ)
  set K1 : Measure ℝ := (P.prod (Lev.leb.restrict (Ioi v))).map fun p => xs (bet γ W) p.2 p.1 with hK1
  set K2 : Measure ℝ := ((P.prod volume).withDensity (dn γ W v)).map Prod.snd with hK2
  have e1 : ∀ {φ : ℝ → ℝ≥0∞}, Measurable φ → ∫⁻ x, φ x ∂K1 = ∫⁻ a, H1 (bet γ W) v φ a ∂P := fun {φ} h => by
    rw [hK1, lintegral_map h (measurable_xs _)]
    exact lintegral_prod (fun p : Stage × ℝ≥0 => φ (xs (bet γ W) p.2 p.1)) (h.comp (measurable_xs _)).aemeasurable
  have e2 : ∀ {φ : ℝ → ℝ≥0∞}, Measurable φ → ∫⁻ x, φ x ∂K2 = ∫⁻ a, H2 γ W v φ a ∂P := fun {φ} h => by
    rw [hK2, lintegral_map h measurable_snd]
    refine (lintegral_withDensity_eq_lintegral_mul _ (measurable_dn γ W v) (g := fun p : Stage × ℝ => φ p.2) (h.comp measurable_snd)).trans ?_
    exact lintegral_prod (fun p : Stage × ℝ => dn γ W v p * φ p.2) (measurable_mulφ γ W v h).aemeasurable
  have hI : ∀ q : ℝ, Measurable ((Iio q).indicator (1 : ℝ → ℝ≥0∞)) := fun q => measurable_one.indicator measurableSet_Iio
  have k1 : ∀ q, K1 (Iio q) = ∫⁻ a, H1 (bet γ W) v ((Iio q).indicator 1) a ∂P := fun q => by
    rw [← lintegral_indicator_one measurableSet_Iio, e1 (hI q)]
  have k2 : ∀ q, K2 (Iio q) = ∫⁻ a, H2 γ W v ((Iio q).indicator 1) a ∂P := fun q => by
    rw [← lintegral_indicator_one measurableSet_Iio, e2 (hI q)]
  have k3 : ∀ q, 0 < q → K1 (Iio q) = ∫⁻ a, mm γ W (gp q (drv a) (cT ℓ a v)) ∂P := fun q hq => by
    rw [k1, ← hB q hq]
    exact lintegral_congr_ae (hG.mono fun a h => H1_Iio h hq)
  have hEq : ∀ q, K1 (Iio q) = K2 (Iio q) := fun q => by
    rcases le_or_gt q 0 with hq | hq
    · rw [k1, k2, lintegral_congr_ae (hG.mono fun a h => (H_neg hγ hW hW' h hq).1), lintegral_congr_ae (hG.mono fun a h => (H_neg hγ hW hW' h hq).2)]
    · rw [k3 q hq, k2]
      exact (lintegral_congr_ae (hG.mono fun a h => H2_Iio hγ hW hW' h hq)).symm
  have hfin : ∀ n : ℕ, K1 (Iio (n : ℝ)) ≠ ⊤ := fun n => by
    have hq : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    refine ne_top_of_le_ne_top ?_ (measure_mono (Iio_subset_Iio (le_add_of_nonneg_right zero_le_one)))
    rw [k3 _ hq]
    refine ne_top_of_le_ne_top (b := ∫⁻ _, ENNReal.ofReal (((n : ℝ) + 1) ^ (2 * bet γ W)) * mm γ W 1 ∂P) ?_ (lintegral_mono fun a => ?_)
    · rw [lintegral_const]
      exact ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (mm_lt hγ hW hW').ne) (measure_ne_top _ _)
    · have h0 := gp_nonneg hq.le (drv a) (cT ℓ a v)
      show mm γ W _ ≤ _
      rw [mm_pow hγ.1 hW hW' h0]
      exact mul_le_mul_left (ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow h0 (gp_le_self hq.le _ _) (by linarith [(bet_mem hγ.1 hW hW').1]))) _
  have hK : K1 = K2 := by
    refine Measure.ext_of_generateFrom_of_iUnion (range Iio) (fun n : ℕ => Iio (n : ℝ)) (borel_eq_generateFrom_Iio ℝ ▸ BorelSpace.measurable_eq) isPiSystem_Iio ?_
      (fun n => mem_range_self _) hfin ?_
    · exact iUnion_eq_univ_iff.2 fun x => exists_nat_gt x
    · rintro _ ⟨q, rfl⟩; exact hEq q
  rw [← e1 hφ, ← e2 hφ, hK]

/-- **The occupation formula.** -/
theorem occ (hγ : γ ∈ Ioo 0 2) (hW : 0 < W) (hW' : W < γ ^ 2 / 2) (hℓ : ContactClock γ W ℓ) (v : ℝ≥0) {G : ℝ≥0 × Stage → ℝ≥0∞} (hG : Measurable G)
    {φ : ℝ → ℝ≥0∞} (hφ : Measurable φ) :
    ∫⁻ a, G (cT ℓ a v, stopStage a (cT ℓ a v)) * ∫⁻ s in Ioi v, φ (cX ℓ a s) ∂Lev.leb ∂fwdLaw γ W =
      ∫⁻ a, G (cT ℓ a v, stopStage a (cT ℓ a v)) * (∫⁻ x in Ioi (cX ℓ a v), φ x * ENNReal.ofReal (den γ W ℓ a v x)) ∂fwdLaw γ W := by
  obtain ⟨Q, hQ, hQe, hA⟩ := past_mean hγ hW hW' hℓ v
  have hQd : Measurable fun a => Q (drv a) := hQ.comp measurable_drv
  have m1 := measurable_H1 (bet γ W) v hφ
  have m2 := measurable_H2 γ W v hφ
  have hE : ((fwdLaw γ W).withDensity (H1 (bet γ W) v φ)).map (fun a => Q (drv a)) = ((fwdLaw γ W).withDensity (H2 γ W v φ)).map fun a => Q (drv a) := by
    ext A hAm
    rw [Measure.map_apply hQd hAm, Measure.map_apply hQd hAm, withDensity_apply _ (hQd hAm), withDensity_apply _ (hQd hAm)]
    refine occ_φ hγ hW hW' hℓ _ (fun q hq => ?_) hφ
    rw [← ind_mul hQd hAm, ← ind_mul hQd hAm]
    exact hA A hAm q hq
  have h := congrArg (fun μ => ∫⁻ y, G y ∂μ) hE
  have h1 := lintegral_withDensity_eq_lintegral_mul (fwdLaw γ W) m1 (g := fun a => G (Q (drv a))) (hG.comp hQd)
  have h2 := lintegral_withDensity_eq_lintegral_mul (fwdLaw γ W) m2 (g := fun a => G (Q (drv a))) (hG.comp hQd)
  have h := ((lintegral_map hG hQd).symm.trans h).trans (lintegral_map hG hQd)
  rw [h1, h2] at h
  refine Eq.trans (lintegral_congr_ae ?_) (h.trans (lintegral_congr_ae ?_))
  · filter_upwards [hQe, ae_gd hγ hW hℓ] with a h1 h2
    show _ = H1 (bet γ W) v φ a * G (Q (drv a))
    rw [h1, mul_comm, H1]
    simp only [xs_eq h2]
  · filter_upwards [hQe, ae_gd hγ hW hℓ] with a h1 h2
    show H2 γ W v φ a * G (Q (drv a)) = _
    rw [h1, mul_comm, H2, ← lintegral_indicator measurableSet_Ioi]
    congr 1
    refine lintegral_congr fun x => ?_
    rw [dn_eq hγ.1 hW hW' h2]
    by_cases h3 : x ∈ Ioi (cX ℓ a v)
    · rw [indicator_of_mem h3, indicator_of_mem h3, mul_comm]
    · rw [indicator_of_notMem h3, indicator_of_notMem h3, zero_mul]

end MoT.S15A1
