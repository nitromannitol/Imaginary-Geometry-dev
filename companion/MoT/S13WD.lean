import MoT.S13WA
import MoT.S13WC
import MoT.Anc13Test
import MoT.S05M4

/-!
# 13.W, part D: almost sure convergence on the common sample space, along fast sequences of weights
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S13W

open MoT.Anc S04L4

variable {γ : ℝ}

/-- The wedge field of weight `W` on the common sample space. -/
def fieldAt' (γ W : ℝ) (p : TwoSided × HField) : HField := radField γ (firstHit 2 (wedgeDrift γ W) p.1) p.2

theorem aemeasurable_fieldAt (γ W : ℝ) : AEMeasurable (fieldAt' γ W) (fieldSample hWin latH) := (firstHit_law γ Lat.strip _).1

/-- The chart in which the length is one, if there is exactly one place at which it is one. -/
theorem unitChart_eq {f : C(ℝ, ℝ)} (hf : Tme f) (Y : HField) {a : ℝ} (ha : 0 < a) (h1 : bankLen γ (radField γ f Y) .left (Ioc 0 a) = 1)
    (h2 : ∀ r, 0 < r → bankLen γ (radField γ f Y) .left (Ioc 0 r) = 1 → r = a) :
    unitChart γ (.len .left) (radField γ f Y) = radField γ (shR (Real.log a, 0, f)) (dil hWin (Real.log a) Y) := by
  have hS : {r : ℝ | 0 < r ∧ ENNReal.ofReal r < ⊤ ∧ (Gauge.len .left).size γ univ (radField γ f Y) r = 1} = {a} := by
    ext r
    simp only [size_len_univ, mem_ofPred_eq, mem_singleton_iff]
    exact ⟨fun h => h2 r h.1 h.2.2, fun h => h ▸ ⟨ha, ENNReal.ofReal_lt_top, h1⟩⟩
  have e : scaleOf ((Gauge.len .left).size γ univ (radField γ f Y)) ⊤ 1 = a := by
    unfold scaleOf; rw [hS]; simp
  have s0 : ∀ h : HField, shift h 0 = h := fun h => Lib.N25_2.fld_ext fun φ => by rw [shift_apply]; ring
  have h3 := chart_eq γ (conf_dil Lat.strip (Real.log a)) hf 0 (hf.shR _ 0) Y
  rw [neg_zero, s0, Real.exp_log ha] at h3
  unfold unitChart rescale
  rw [e, s0]; exact h3

/-- What is used of the length of the wedge of weight `W`: exactly one place at which the left length is one (5.M4). -/
theorem ae_place (hγ : γ ∈ Ioo 0 2) {W : ℝ} (hW : γ ^ 2 / 2 ≤ W) : ∀ᵐ p ∂fieldSample hWin latH,
    ∃ a : ℝ, 0 < a ∧ bankLen γ (fieldAt' γ W p) .left (Ioc 0 a) = 1 ∧
      ∀ r, 0 < r → bankLen γ (fieldAt' γ W p) .left (Ioc 0 r) = 1 → r = a := by
  have h := ae_of_ae_map (aemeasurable_fieldAt γ W) (S05M4.thick_gauge hγ W (.len .left) hW).2
  filter_upwards [h] with p hp
  obtain ⟨a, ⟨h1, h2⟩, h3⟩ := hp.1 1 one_pos
  simp only [size_len_univ, ENNReal.ofReal_one] at h2 h3
  exact ⟨a, h1, h2, fun r hr hr' => h3 r ⟨hr, hr'⟩⟩

theorem ae_weyl (hγ : γ ∈ Ioo 0 2) : ∀ᵐ p ∂fieldSample hWin latH, S03A2.EdgeWeyl γ {0}ᶜ p.2 :=
  Measure.quasiMeasurePreserving_snd.ae (S03A2.edge_class hγ hWin {0}ᶜ _ flat0 S03S2.edge_latH)

/-- **Almost sure convergence**, for weights `W k` which tend to `k/2` so fast that the drift times the number `N k` of bands tends to zero, the
means of the tails being summable. -/
theorem ae_tendsto (hγ : γ ∈ Ioo 0 2) {W : ℕ → ℝ} (hW : ∀ k, γ ^ 2 / 2 ≤ W k) {N : ℕ → ℕ} (hN : ∀ k, k ≤ N k)
    (hd : ∀ k, wedgeDrift γ (W k) * (N k : ℝ) ≤ 1 / ((k : ℝ) + 1)) (hd' : ∀ k, wedgeDrift γ (W k) ≤ 1 / ((k : ℝ) + 1))
    (hT : ∑' k, ∫⁻ p, tailSum γ (wedgeDrift γ (W k)) (N k) p ∂fieldSample hWin latH ≠ ⊤) :
    ∀ᵐ p ∂fieldSample hWin latH, ∀ φ : HTest,
      Tendsto (fun k => unitChart γ (.len .left) (fieldAt' γ (W k) p) φ) atTop
        (𝓝 (unitChart γ (.len .left) (fieldAt' γ (γ ^ 2 / 2) p) φ)) := by
  have hγ0 := hγ.1
  have hz : wedgeDrift γ (γ ^ 2 / 2) = 0 := by unfold wedgeDrift; simp
  have hdn : ∀ k, 0 ≤ wedgeDrift γ (W k) := fun k => div_nonneg (sub_nonneg.2 (hW k)) hγ0.le
  have hone : Tendsto (fun k : ℕ => 1 / ((k : ℝ) + 1)) atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hTs : ∀ᵐ p ∂fieldSample hWin latH, Tendsto (fun k => tailSum γ (wedgeDrift γ (W k)) (N k) p) atTop (𝓝 0) := by
    rw [← lintegral_tsum fun k => (measurable_tailSum γ _ _).aemeasurable] at hT
    exact (ae_lt_top (Measurable.tsum fun k => measurable_tailSum γ _ _) hT).mono fun p hp =>
      ENNReal.tendsto_atTop_zero_of_tsum_ne_top hp.ne
  filter_upwards [hTs, ae_weyl hγ, ae_all_iff.2 fun k => ae_place hγ (hW k), ae_place hγ (le_refl (γ ^ 2 / 2)),
    ae_all_iff.2 fun k => ae_sample (U := hWin) (G := latH) (S04B1.ae_zero 2 (wedgeDrift γ (W k))),
    ae_sample (U := hWin) (G := latH) (S04B1.ae_zero 2 0),
    ae_all_iff.2 fun k => ae_sample (U := hWin) (G := latH) (ae_tme_hp zero_le_two (wedgeDrift γ (W k))),
    ae_sample (U := hWin) (G := latH) (ae_tme_hp zero_le_two 0)] with p h1 h2 h3 h4 h5 h6 h7 h8 φ
  set d : ℕ → ℝ := fun k => wedgeDrift γ (W k)
  set X : ℕ → C(ℝ, ℝ) := fun k => two (hp 2 (d k) p.1)
  set X₀ : C(ℝ, ℝ) := two (hp 2 0 p.1)
  have e : ∀ k, fieldAt' γ (W k) p = radField γ (X k) p.2 := fun k => by unfold fieldAt'; rw [firstHit_eq (h5 k)]
  have e0 : fieldAt' γ (γ ^ 2 / 2) p = radField γ X₀ p.2 := by unfold fieldAt'; rw [hz, firstHit_eq h6]
  simp only [e] at h3 ⊢
  rw [e0] at h4 ⊢
  choose a ha ha1 ha2 using h3
  obtain ⟨a₀, h0, h01, h02⟩ := h4
  have hX : ∀ k x, |X k x - X₀ x| ≤ d k * |x| := fun k x => by
    have := abs_hp_sub zero_le_two (d k) p.1 x
    rwa [abs_of_nonneg (hdn k)] at this
  have hdt : Tendsto d atTop (𝓝 0) := squeeze_zero hdn hd' hone
  have hdN : Tendsto (fun k => γ / 2 * (d k * N k)) atTop (𝓝 0) := by
    have := (squeeze_zero (fun k => mul_nonneg (hdn k) (Nat.cast_nonneg _)) hd hone).const_mul (γ / 2)
    rwa [mul_zero] at this
  -- the difference of the two paths between `e^{-N}` and `e^N`
  have hlog : ∀ k r x, r ≤ Real.exp (N k) → x ∈ Ioc (Real.exp (-(N k : ℝ))) r → |X k (Real.log x) - X₀ (Real.log x)| ≤ d k * N k := fun k r x hr hx => by
    have hx0 : 0 < x := (Real.exp_pos _).trans hx.1
    refine (hX k _).trans (mul_le_mul_of_nonneg_left (abs_le.2 ⟨((Real.lt_log_iff_exp_lt hx0).2 hx.1).le, ?_⟩) (hdn k))
    exact (Real.log_le_iff_le_exp hx0).2 (hx.2.trans hr)
  have hw := fun f => bank_weyl h2 .left f
  have hl : 0 ≤ γ / 2 := by linarith
  have ha' : Tendsto a atTop (𝓝 a₀) := by
    refine tendsto_root (m := fun k => bankLen γ (radField γ (X k) p.2) .left) (m₀ := bankLen γ (radField γ X₀ p.2) .left)
      (fun k => ⟨ha k, ha1 k⟩) ⟨h0, h01⟩ h02 (tendsto_atTop_mono hN tendsto_id) h1 hdN (fun k => ?_) (fun k r hr => ?_) fun k r hr => ?_
    · exact tail_le (h5 k).1 (N k) (hw _)
    · simp only [hw]
      refine (band_le hl measurableSet_Ioc fun x hx => ?_).trans
        (mul_le_mul_right (measure_mono (Ioc_subset_Ioc_left (Real.exp_pos _).le)) _)
      linarith [(abs_le.1 (hlog k r x hr hx)).2]
    · simp only [hw]
      have h9 := band_le (μ := bankLen γ (latField γ p.2) .left) (f := X₀) (g := X k) (e := d k * N k) hl
        (measurableSet_Ioc (a := Real.exp (-(N k : ℝ))) (b := r)) fun x hx => by linarith [(abs_le.1 (hlog k r x hr hx)).1]
      refine (mul_le_mul_right h9 _).trans ?_
      rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, neg_add_cancel, Real.exp_zero, ENNReal.ofReal_one, one_mul]
      exact measure_mono (Ioc_subset_Ioc_left (Real.exp_pos _).le)
  rw [unitChart_eq h8 p.2 h0 h01 h02]
  refine (tendsto_field γ hX hdt (((Real.continuousAt_log h0.ne').tendsto).comp ha') h7 h8 p.2 φ).congr fun k => ?_
  exact (congrArg (fun h : HField => h φ) (unitChart_eq (h7 k) p.2 (ha k) (ha1 k) (ha2 k))).symm

end MoT.S13W
