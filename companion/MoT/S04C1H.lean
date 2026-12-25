import MoT.S04C1B
import MoT.S04C1F
import MoT.S04C1G

/-!
# 4.C1b, part H: from the sample to the bead measure and to the law with maximum zero
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S04C1

open MoT.S06O2 MoT.SRO3 MoT.Anc

variable {γ c : ℝ}

/-! ## Transfer -/

theorem aem_zero (γ c : ℝ) : AEMeasurable (fun p : TwoSided × HField => beadOf γ c 2 (p, 0)) (fieldSample hWin latH) :=
  aemeasurable_radField (X := fun p : TwoSided × HField => fun x => 0 + hat 2 c p.1 x) γ
    (measurable_const.add ((measurable_hat 2 c).comp (measurable_fst.fst.prodMk measurable_snd))) measurable_snd
    ((ae_good_sample latH).mono fun _ h => good_max zero_le_two c 0 h)

/-- A size: Borel, multiplied by `e^{λm}` when the maximum moves from `0` to `m`, on one event for all `m`; positive and finite. -/
structure Size (γ c lam : ℝ) (D : HField → ℝ≥0∞) : Prop where
  meas : Measurable D
  scale : ∀ᵐ p ∂fieldSample hWin latH, ∀ m, D (beadOf γ c 2 (p, m)) = ENNReal.ofReal (Real.exp (lam * m)) * D (beadOf γ c 2 (p, 0))
  pos : ∀ᵐ p ∂fieldSample hWin latH, 0 < D (beadOf γ c 2 (p, 0))

variable {lam : ℝ} {D : HField → ℝ≥0∞}

theorem Size.lint (H : Size γ c lam D) (q : ℝ) : ∫⁻ h, D h ^ q ∂maxZero γ c = ∫⁻ p, D (beadOf γ c 2 (p, 0)) ^ q ∂fieldSample hWin latH :=
  lintegral_map' (H.meas.pow_const q).aemeasurable (aem_zero γ c)

theorem Size.aem (H : Size γ c lam D) : AEMeasurable (fun p : TwoSided × HField => D (beadOf γ c 2 (p, 0))) (fieldSample hWin latH) :=
  H.meas.comp_aemeasurable (aem_zero γ c)

theorem Size.tail (H : Size γ c lam D) (hc : 0 < c) (hl : 0 < lam) {z : ℝ} (hz : 0 < z) :
    beadMeasure γ c {h | ENNReal.ofReal z < D h} = (∫⁻ h, D h ^ (c / lam) ∂maxZero γ c) * ENNReal.ofReal (z ^ (-(c / lam))) := by
  rw [H.lint, ← tail_max H.aem hc hl hz, beadMeasure,
    Measure.map_apply_of_aemeasurable (aemeasurable_beadOf latH γ zero_le_two c) (measurableSet_lt measurable_const H.meas)]
  refine measure_congr ?_
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae H.scale] with p hp
  refine propext ?_
  show _ < D (beadOf γ c 2 (p.1, p.2)) ↔ _ < _ * D (beadOf γ c 2 (p.1, 0))
  rw [hp]

theorem Size.lint_pos (H : Size γ c lam D) (q : ℝ) (hq : 0 < q) : 0 < ∫⁻ h, D h ^ q ∂maxZero γ c := by
  rw [H.lint, pos_iff_ne_zero, Ne, lintegral_eq_zero_iff' (H.aem.pow_const q)]
  intro h
  obtain ⟨p, h1, h2⟩ := (h.and H.pos).exists
  exact (ENNReal.rpow_pos_of_nonneg h2 hq.le).ne' h1

theorem Size.fin (H : Size γ c lam D) {q : ℝ} (hq : 0 < q) (h : ∫⁻ h, D h ^ q ∂maxZero γ c < ⊤) :
    ∀ᵐ p ∂fieldSample hWin latH, D (beadOf γ c 2 (p, 0)) < ⊤ := by
  rw [H.lint] at h
  filter_upwards [ae_lt_top' (H.aem.pow_const q) h.ne] with p hp
  exact (ENNReal.rpow_lt_top_iff_of_pos hq).1 hp

theorem Size.ae (H : Size γ c lam D) {q : ℝ} (hq : 0 < q) (h : ∫⁻ h, D h ^ q ∂maxZero γ c < ⊤) :
    (∀ᵐ h ∂beadMeasure γ c, 0 < D h ∧ D h < ⊤) ∧ ∀ᵐ h ∂maxZero γ c, 0 < D h ∧ D h < ⊤ := by
  have hS : MeasurableSet {h : HField | 0 < D h ∧ D h < ⊤} :=
    (measurableSet_lt measurable_const H.meas).inter (measurableSet_lt H.meas measurable_const)
  constructor
  · rw [beadMeasure, ae_map_iff (aemeasurable_beadOf latH γ zero_le_two c) hS]
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae (H.scale.and (H.pos.and (H.fin hq h)))] with p hp
    obtain ⟨h1, h2, h3⟩ := hp
    show 0 < D (beadOf γ c 2 (p.1, p.2)) ∧ D (beadOf γ c 2 (p.1, p.2)) < ⊤
    rw [h1]
    exact ⟨ENNReal.mul_pos (ENNReal.ofReal_pos.2 (Real.exp_pos _)).ne' h2.ne', ENNReal.mul_lt_top ENNReal.ofReal_lt_top h3⟩
  · rw [maxZero, ae_map_iff (aem_zero γ c) hS]
    exact H.pos.and (H.fin hq h)

/-! ## Area and lengths are sizes -/

theorem sample_ae (hγ : γ ∈ Ioo 0 2) : ∀ᵐ p ∂fieldSample hWin latH, GoodTwo p.1 ∧ Base γ p.2 :=
  (ae_good_sample latH).and (Measure.quasiMeasurePreserving_snd.ae (base_ae hγ))

theorem area_zero {p : TwoSided × HField} (h : GoodTwo p.1 ∧ Base γ p.2) :
    qArea γ (beadOf γ c 2 (p, 0)) univ = ∫⁻ z, wt c γ p.1 z ∂qArea γ (latField γ p.2) := by
  rw [area_bead c 0 h.1 h.2, mul_zero, Real.exp_zero, ENNReal.ofReal_one, one_mul]

theorem bank_zero {p : TwoSided × HField} (h : GoodTwo p.1 ∧ Base γ p.2) (s : Side) :
    bankTotal γ (beadOf γ c 2 (p, 0)) s = ∫⁻ x, wt c (γ / 2) p.1 x ∂(qLen γ (latField γ p.2)).restrict s.ray := by
  rw [bank_bead c 0 h.1 h.2, mul_zero, Real.exp_zero, ENNReal.ofReal_one, one_mul]

theorem size_area (hγ : γ ∈ Ioo 0 2) (c : ℝ) : Size γ c γ fun h => qArea γ h univ where
  meas := measurable_area γ
  scale := (sample_ae hγ).mono fun p h m => by rw [area_zero h]; exact area_bead c m h.1 h.2
  pos := (sample_ae hγ).mono fun p h => by
    rw [area_zero h]
    exact wt_pos c γ measurable_norm fun h0 => h.2.area_pos.ne' (by rw [h0]; rfl)

theorem size_bank (hγ : γ ∈ Ioo 0 2) (c : ℝ) (s : Side) : Size γ c (γ / 2) fun h => bankTotal γ h s where
  meas := measurable_bank γ s
  scale := (sample_ae hγ).mono fun p h m => by rw [bank_zero h]; exact bank_bead c m h.1 h.2 s
  pos := (sample_ae hγ).mono fun p h => by
    rw [bank_zero h]
    exact wt_pos c (γ / 2) measurable_norm fun h0 => (h.2.edge_pos s).ne' (Measure.restrict_eq_zero.1 h0)

theorem size_per (hγ : γ ∈ Ioo 0 2) (c : ℝ) : Size γ c (γ / 2) fun h => bankTotal γ h .left + bankTotal γ h .right where
  meas := (measurable_bank γ _).add (measurable_bank γ _)
  scale := ((size_bank hγ c .left).scale.and (size_bank hγ c .right).scale).mono fun p h m => by rw [h.1, h.2, mul_add]
  pos := (size_bank hγ c .left).pos.mono fun p h => h.trans_le le_self_add

theorem area_fin (hγ : γ ∈ Ioo 0 2) (hc : 0 < c) {q : ℝ} (hq : q ∈ Ioo (0 : ℝ) (min 1 (2 / γ ^ 2))) :
    ∫⁻ h, qArea γ h univ ^ q ∂maxZero γ c < ⊤ := by
  rw [(size_area hγ c).lint]
  refine lt_of_le_of_lt (le_of_eq (lintegral_congr_ae ?_)) (area_moment hγ hc hq.1 hq.2)
  exact (sample_ae hγ).mono fun p h => by simp only [area_zero h]

theorem bank_fin (hγ : γ ∈ Ioo 0 2) (hc : 0 < c) {q : ℝ} (hq : q ∈ Ioc (0 : ℝ) 1) (s : Side) : ∫⁻ h, bankTotal γ h s ^ q ∂maxZero γ c < ⊤ := by
  rw [(size_bank hγ c s).lint]
  refine lt_of_le_of_lt (le_of_eq (lintegral_congr_ae ?_)) (bank_moment hγ hc hq.1 hq.2 s)
  exact (sample_ae hγ).mono fun p h => by simp only [bank_zero h]

theorem per_fin (hγ : γ ∈ Ioo 0 2) (hc : 0 < c) {q : ℝ} (hq : q ∈ Ioc (0 : ℝ) 1) :
    ∫⁻ h, (bankTotal γ h .left + bankTotal γ h .right) ^ q ∂maxZero γ c < ⊤ := by
  refine (lintegral_mono fun h => add_rpow_le (bankTotal γ h .left) (bankTotal γ h .right) hq.1).trans_lt ?_
  have h2 : (2 : ℝ≥0∞) ^ q < ⊤ := ENNReal.rpow_lt_top_of_nonneg hq.1.le ENNReal.ofNat_ne_top
  rw [lintegral_const_mul' _ _ h2.ne, lintegral_add_left ((measurable_bank γ _).pow_const q)]
  exact ENNReal.mul_lt_top h2 (ENNReal.add_lt_top.2 ⟨bank_fin hγ hc hq _, bank_fin hγ hc hq _⟩)

/-- "The two bank constants coincide by symmetry." -/
theorem bank_symm (γ c q : ℝ) : ∫⁻ h, bankTotal γ h .right ^ q ∂maxZero γ c = ∫⁻ h, bankTotal γ h .left ^ q ∂maxZero γ c := by
  have hf := S03F3.symm_half.2.1
  have hF : ∀ s, Measurable fun h : HField => bankTotal γ h s ^ q := fun s => (measurable_bank γ s).pow_const q
  have hP : (fieldSample hWin latH).map (Prod.map id Anc.flipFld) = fieldSample hWin latH := by
    have h1 := Measure.map_prod_map twoSided (gaussField hWin latH) measurable_id measurable_flip
    rw [Measure.map_id, show (gaussField hWin latH).map Anc.flipFld = _ from hf.2] at h1
    exact h1.symm
  have hm : Measurable (Prod.map id Anc.flipFld : TwoSided × HField → TwoSided × HField) := measurable_id.prodMap measurable_flip
  unfold maxZero
  rw [lintegral_map' (hF _).aemeasurable (aem_zero γ c), lintegral_map' (hF _).aemeasurable (aem_zero γ c)]
  conv_lhs => rw [← hP]
  rw [lintegral_map' (by rw [hP]; exact (hF _).comp_aemeasurable (aem_zero γ c)) hm.aemeasurable]
  refine lintegral_congr_ae ((ae_good_sample latH).mono fun p hp => ?_)
  have e : beadOf γ c 2 (Prod.map id Anc.flipFld p, 0) = Anc.flipFld (beadOf γ c 2 (p, 0)) := (flip_rad (good_max zero_le_two c 0 hp) p.2).symm
  simp only [e, bank_flip]

end MoT.S04C1
