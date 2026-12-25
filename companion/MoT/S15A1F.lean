import MoT.S15A1E

/-!
# 15.A1, part F: the mean time to a given point

`SS β q w`: the Lebesgue measure of the labels `s` with `x_s < q`; `mm q` its mean. `mm_pow`: `mm q = q^{2β} mm 1`; `mm_lt`, `mm_pos`: `0 < mm 1 < ∞`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S15A1

open MoT.S15A22 MoT.Sk15 MoT.S08A MoT.Anc

variable {w : Dr} {γ W : ℝ} {T t s v r c : ℝ≥0} {a : Stage} {ℓ : Stage → ℝ≥0 → ℝ≥0} {q : ℝ}

/-! ## Lebesgue measure on the labels -/

theorem sfin : SFinite Lev.leb := by unfold Lev.leb; infer_instance

theorem leb_int {f : ℝ≥0 → ℝ≥0∞} (hf : Measurable f) : ∫⁻ s, f s ∂Lev.leb = ∫⁻ r in Ici (0 : ℝ), f r.toNNReal :=
  lintegral_map hf measurable_real_toNNReal

theorem leb_scale {f : ℝ≥0 → ℝ≥0∞} (hf : Measurable f) (hc : 0 < c) : ∫⁻ s, f (c * s) ∂Lev.leb = (c : ℝ≥0∞)⁻¹ * ∫⁻ s, f s ∂Lev.leb := by
  have hc' : (0 : ℝ) < c := NNReal.coe_pos.2 hc
  set g : ℝ → ℝ≥0∞ := (Ici (0 : ℝ)).indicator fun r => f r.toNNReal with hg
  have hgm : Measurable g := (hf.comp measurable_real_toNNReal).indicator measurableSet_Ici
  rw [leb_int hf, leb_int (f := fun s => f (c * s)) (hf.comp (measurable_const_mul c)), ← lintegral_indicator measurableSet_Ici, ← lintegral_indicator measurableSet_Ici]
  have h1 : ∫⁻ r, g (c * r) = ∫⁻ r, g r ∂(volume.map fun r : ℝ => c * r) := (lintegral_map hgm (measurable_const_mul _)).symm
  rw [Real.map_volume_mul_left hc'.ne', lintegral_smul_measure, abs_of_pos (inv_pos.2 hc'), smul_eq_mul,
    ENNReal.ofReal_inv_of_pos hc', ENNReal.ofReal_coe_nnreal] at h1
  rw [← h1]
  refine lintegral_congr fun r => ?_
  simp only [hg, indicator, mem_Ici, mul_nonneg_iff_of_pos_left hc']
  split_ifs with h
  · rw [Real.toNNReal_mul c.coe_nonneg, Real.toNNReal_coe]
  · rfl

theorem leb_shift {f : ℝ≥0 → ℝ≥0∞} (hf : Measurable f) (v : ℝ≥0) : ∫⁻ s in Ioi v, f s ∂Lev.leb = ∫⁻ r, f (v + r) ∂Lev.leb := by
  set g : ℝ → ℝ≥0∞ := (Ioi (v : ℝ)).indicator fun r => f r.toNNReal with hg
  rw [← lintegral_indicator measurableSet_Ioi, leb_int (hf.indicator measurableSet_Ioi), leb_int (f := fun s => f (v + s)) (hf.comp (measurable_const_add v)),
    ← restrict_Ioi_eq_restrict_Ici, ← lintegral_indicator measurableSet_Ioi, ← lintegral_indicator measurableSet_Ioi]
  have h1 : ∫⁻ r, g (v + r) = ∫⁻ r, g r := lintegral_add_left_eq_self g (v : ℝ)
  have h2 : ∀ r, (Ioi (0 : ℝ)).indicator (fun r => (Ioi v).indicator f r.toNNReal) r = g r := fun r => by
    simp only [hg, indicator, mem_Ioi]
    by_cases h : (v : ℝ) < r
    · have h0 : 0 < r := v.coe_nonneg.trans_lt h
      simp only [h0, h, Real.lt_toNNReal_iff_coe_lt, ite_true]
    · simp only [Real.lt_toNNReal_iff_coe_lt, h, ite_false, ite_self]
  rw [lintegral_congr h2, ← h1]
  refine lintegral_congr fun r => ?_
  simp only [hg, indicator, mem_Ioi, lt_add_iff_pos_right]
  split_ifs with h
  · rw [Real.toNNReal_add v.coe_nonneg h.le, Real.toNNReal_coe]
  · rfl

theorem leb_Iic (s : ℝ≥0) : Lev.leb (Iic s) = s := by
  rw [Lev.leb, Measure.map_apply measurable_real_toNNReal measurableSet_Iic, Measure.restrict_apply (measurable_real_toNNReal measurableSet_Iic)]
  have e : Real.toNNReal ⁻¹' Iic s ∩ Ici 0 = Icc (0 : ℝ) s := by
    ext r; simp only [mem_inter_iff, mem_preimage, mem_Iic, mem_Ici, mem_Icc, Real.toNNReal_le_iff_le_coe, and_comm]
  rw [e, Real.volume_Icc, sub_zero, ENNReal.ofReal_coe_nnreal]

/-! ## The mean -/

/-- The labels `s` with `x_s < q`. -/
def SS (β q : ℝ) (w : Dr) : ℝ≥0∞ := Lev.leb {s | gp q w (Tv β s w) ≠ 0}

theorem measurable_SS (β : ℝ) : Measurable fun p : ℝ × Dr => SS β p.1 p.2 := by
  have := sfin
  have h : MeasurableSet {p : (ℝ × Dr) × ℝ≥0 | gp p.1.1 p.1.2 (Tv β p.2 p.1.2) ≠ 0} :=
    (measurable_fst.fst.prodMk (measurable_snd.prodMk measurable_fst.snd)) (measurableSet_live β)
  exact measurable_measure_prodMk_left h

/-- The mean of `SS`. -/
def mm (γ W q : ℝ) : ℝ≥0∞ := ∫⁻ w, SS (bet γ W) q w ∂mu γ W

theorem measurable_Fq (hγ : 0 < γ) (q : ℝ) : Measurable (Fq γ W q) := by
  have := prob_mu hγ W
  exact measurable_measure_prodMk_left ((measurable_const.prodMk measurable_id) (measurableSet_live (bet γ W)) :
    MeasurableSet {p : ℝ≥0 × Dr | gp q p.2 (Tv (bet γ W) p.1 p.2) ≠ 0})

theorem mm_eq (hγ : 0 < γ) (q : ℝ) : mm γ W q = ∫⁻ s, Fq γ W q s ∂Lev.leb := by
  have := prob_mu hγ W
  have := sfin
  have h : MeasurableSet {p : ℝ≥0 × Dr | gp q p.2 (Tv (bet γ W) p.1 p.2) ≠ 0} := (measurable_const.prodMk measurable_id) (measurableSet_live (bet γ W))
  exact (Measure.prod_apply_symm h).symm.trans (Measure.prod_apply h)

/-- **Scaling of the mean.** -/
theorem mm_pow (hγ : 0 < γ) (hW : 0 < W) (hW' : W < γ ^ 2 / 2) (hq : 0 ≤ q) : mm γ W q = ENNReal.ofReal (q ^ (2 * bet γ W)) * mm γ W 1 := by
  have hb := (bet_mem hγ hW hW').1
  rcases hq.eq_or_lt with rfl | hq
  · rw [Real.zero_rpow (by positivity), ENNReal.ofReal_zero, zero_mul, mm]
    have : ∀ w, SS (bet γ W) 0 w = 0 := fun w => by
      have e : {s | gp 0 w (Tv (bet γ W) s w) ≠ 0} = ∅ := eq_empty_of_forall_notMem fun s h => h (sub_self _)
      rw [SS, e, measure_empty]
    simp only [this, lintegral_zero]
  · lift q to ℝ≥0 using hq.le
    have hq : 0 < q := NNReal.coe_pos.1 hq
    have hp : 0 < q ^ (2 * bet γ W) := NNReal.rpow_pos hq
    have h1 : mm γ W 1 = ((q ^ (2 * bet γ W) : ℝ≥0) : ℝ≥0∞)⁻¹ * mm γ W q := by
      rw [mm_eq hγ, mm_eq hγ, ← leb_scale (measurable_Fq hγ _) hp]
      refine lintegral_congr fun s => ?_
      rw [Fq_scale hγ hW hW' hq, mul_one]
    rw [h1, ← NNReal.coe_rpow, ENNReal.ofReal_coe_nnreal, ← mul_assoc, ENNReal.mul_inv_cancel (ENNReal.coe_ne_zero.2 hp.ne') ENNReal.coe_ne_top, one_mul]

/-! ## The mean is finite and positive -/

theorem meas_ex {p : ℕ → Dr → Prop} (h : ∀ n, MeasurableSet {w | p n w}) : MeasurableSet {w | ∃ n, p n w} := by
  rw [ofPred_exists]; exact MeasurableSet.iUnion h

theorem ae_point (hγ : γ ∈ Ioo 0 2) (hW : 0 < W) (hW' : W < γ ^ 2 / 2) :
    ∀ᵐ w ∂mu γ W, (∃ n : ℕ, gp (1 / ((n : ℝ) + 1)) w (Tv (bet γ W) 1 w) = 0) ∧ ∃ n : ℕ, gp ((n : ℝ) + 1) w (Tv (bet γ W) 1 w) ≠ 0 := by
  obtain ⟨ℓ, hℓ⟩ := ex_clock hγ hW hW'
  refine (ae_map_iff measurable_drv.aemeasurable ?_).2 ?_
  · refine MeasurableSet.inter ?_ ?_
    · exact meas_ex (p := fun n w => gp (1 / ((n : ℝ) + 1)) w (Tv (bet γ W) 1 w) = 0) fun n =>
        measurable_gp measurable_const measurable_id (measurable_Tv _ 1) (measurableSet_singleton 0)
    · exact meas_ex (p := fun n w => gp ((n : ℝ) + 1) w (Tv (bet γ W) 1 w) ≠ 0) fun n => measurableSet_live1 _ _ 1
  · filter_upwards [ae_gd hγ hW hℓ] with a h
    have h1 : 0 < cX ℓ a 1 := (cX_nonneg h 0).trans_lt (cX_lt h one_pos)
    rw [Tv_cT h]
    constructor
    · obtain ⟨n, hn⟩ := exists_nat_one_div_lt h1
      exact ⟨n, gp_cT_dead h (by positivity) hn.le⟩
    · obtain ⟨n, hn⟩ := exists_nat_gt (cX ℓ a 1)
      exact ⟨n, gp_cT_live h (hn.trans (lt_add_one _))⟩

/-- The scaling read at the label `1`. -/
theorem Fq_one (hγ : 0 < γ) (hW : 0 < W) (hW' : W < γ ^ 2 / 2) (hc : 0 < c) : Fq γ W c 1 = Fq γ W 1 ((c⁻¹) ^ (2 * bet γ W)) := by
  rw [Fq_scale hγ hW hW' (inv_pos.2 hc) c 1, mul_one, ← NNReal.coe_mul, inv_mul_cancel₀ hc.ne', NNReal.coe_one]

theorem exists_half (hγ : γ ∈ Ioo 0 2) (hW : 0 < W) (hW' : W < γ ^ 2 / 2) : ∃ s, Fq γ W 1 s ≤ 1 / 2 := by
  have := prob_mu hγ.1 W
  set E : ℕ → Set Dr := fun n => {w | gp (1 / ((n : ℝ) + 1)) w (Tv (bet γ W) 1 w) ≠ 0} with hE
  have hanti : Antitone E := fun m n hmn w (h : gp _ w _ ≠ 0) h0 => h <| by
    have h1 : 1 / ((n : ℝ) + 1) ≤ 1 / ((m : ℝ) + 1) := one_div_le_one_div_of_le (by positivity) (by gcongr)
    exact le_antisymm ((gp_mono h1 _ _).trans h0.le) (gp_nonneg (by positivity) _ _)
  have h1 := tendsto_measure_iInter_atTop (μ := mu γ W) (s := E) (fun n => (measurableSet_live1 _ _ 1).nullMeasurableSet) hanti ⟨0, measure_ne_top _ _⟩
  have h0 : mu γ W (⋂ n, E n) = 0 := by
    refine measure_eq_zero_iff_ae_notMem.2 ?_
    filter_upwards [ae_point hγ hW hW'] with w ⟨⟨n, hn⟩, _⟩ h
    exact mem_iInter.1 h n hn
  rw [h0] at h1
  obtain ⟨n, hn⟩ := (h1.eventually_lt_const (show (0 : ℝ≥0∞) < 1 / 2 by simp)).exists
  have hc : (0 : ℝ≥0) < 1 / ((n : ℝ≥0) + 1) := by positivity
  refine ⟨_, (Fq_one hγ.1 hW hW' hc).symm.le.trans (le_trans (le_of_eq ?_) hn.le)⟩
  show Fq γ W _ 1 = Fq γ W _ 1
  congr 1

theorem mm_lt (hγ : γ ∈ Ioo 0 2) (hW : 0 < W) (hW' : W < γ ^ 2 / 2) : mm γ W 1 < ⊤ := by
  have := prob_mu hγ.1 W
  obtain ⟨s₀, hs⟩ := exists_half hγ hW hW'
  set f := Fq γ W 1 with hf
  have hfm : Measurable f := measurable_Fq hγ.1 1
  have f1 : ∀ s, f s ≤ 1 := fun s => prob_le_one
  have hI : ∀ N : ℕ, ∫⁻ s, (Iic (N : ℝ≥0)).indicator f s ∂Lev.leb ≤ 2 * s₀ := fun N => by
    set I := ∫⁻ s, (Iic (N : ℝ≥0)).indicator f s ∂Lev.leb with hIdef
    have hm : Measurable ((Iic (N : ℝ≥0)).indicator f) := hfm.indicator measurableSet_Iic
    have hfin : I ≠ ⊤ := by
      refine ne_top_of_le_ne_top (b := Lev.leb (Iic (N : ℝ≥0))) (by rw [leb_Iic]; exact ENNReal.coe_ne_top) ?_
      rw [hIdef, ← lintegral_indicator_one measurableSet_Iic]
      exact lintegral_mono fun s => indicator_le_indicator (f1 s)
    have h1 : I = ∫⁻ s in Iic s₀, (Iic (N : ℝ≥0)).indicator f s ∂Lev.leb + ∫⁻ s in Ioi s₀, (Iic (N : ℝ≥0)).indicator f s ∂Lev.leb := by
      rw [← compl_Iic, lintegral_add_compl _ measurableSet_Iic]
    have h2 : ∫⁻ s in Iic s₀, (Iic (N : ℝ≥0)).indicator f s ∂Lev.leb ≤ s₀ := by
      refine (lintegral_mono (g := fun _ => 1) fun s => (indicator_le_self _ _ s).trans (f1 s)).trans ?_
      rw [lintegral_one, Measure.restrict_apply_univ, leb_Iic]
    have h3 : ∫⁻ s in Ioi s₀, (Iic (N : ℝ≥0)).indicator f s ∂Lev.leb ≤ 1 / 2 * I := by
      rw [leb_shift hm, hIdef, ← lintegral_const_mul _ hm]
      refine lintegral_mono fun r => ?_
      show (Iic (N : ℝ≥0)).indicator f (s₀ + r) ≤ 1 / 2 * (Iic (N : ℝ≥0)).indicator f r
      by_cases h : s₀ + r ≤ N
      · rw [indicator_of_mem (show s₀ + r ∈ Iic (N : ℝ≥0) from h), indicator_of_mem (show r ∈ Iic (N : ℝ≥0) from le_add_self.trans h)]
        exact (Fq_add hγ.1 hW hW' s₀ r).trans (mul_le_mul_left hs _)
      · rw [indicator_of_notMem (show s₀ + r ∉ Iic (N : ℝ≥0) from h)]; exact zero_le
    have h4 : I ≤ s₀ + 1 / 2 * I := h1.le.trans (add_le_add h2 h3)
    have h5 : I = 1 / 2 * I + 1 / 2 * I := by rw [← add_mul, ENNReal.add_halves, one_mul]
    have h6 : 1 / 2 * I ≤ s₀ := by
      have hne : 1 / 2 * I ≠ ⊤ := ENNReal.mul_ne_top (by simp) hfin
      refine (ENNReal.add_le_add_iff_right hne).1 ?_
      rw [← h5]; exact h4
    calc I = 1 / 2 * I + 1 / 2 * I := h5
      _ ≤ s₀ + s₀ := add_le_add h6 h6
      _ = 2 * s₀ := (two_mul _).symm
  have hsup : ∀ s, f s = ⨆ N : ℕ, (Iic (N : ℝ≥0)).indicator f s := fun s => by
    obtain ⟨N, hN⟩ := exists_nat_ge s
    refine le_antisymm (le_iSup_of_le N ?_) (iSup_le fun N => indicator_le_self _ _ s)
    rw [indicator_of_mem (show s ∈ Iic (N : ℝ≥0) from hN)]
  rw [mm_eq hγ.1, ← hf, lintegral_congr hsup, lintegral_iSup (fun N => hfm.indicator measurableSet_Iic)
    fun M N h s => indicator_le_indicator_of_subset (Iic_subset_Iic.2 (Nat.cast_le.2 h)) (fun _ => zero_le) s]
  exact (iSup_le hI).trans_lt (ENNReal.mul_lt_top (by simp) ENNReal.coe_lt_top)

theorem mm_pos (hγ : γ ∈ Ioo 0 2) (hW : 0 < W) (hW' : W < γ ^ 2 / 2) : 0 < mm γ W 1 := by
  have := prob_mu hγ.1 W
  refine pos_iff_ne_zero.2 fun h => ?_
  rw [mm_eq hγ.1, lintegral_eq_zero_iff (measurable_Fq hγ.1 1)] at h
  have h1 : ∀ s, 0 < s → Fq γ W 1 s = 0 := fun s hs => by
    by_contra hne
    have h2 : Lev.leb (Iic s) = 0 := measure_mono_null (fun t (ht : t ≤ s) (h3 : Fq γ W 1 t = 0) => hne
      (le_antisymm ((Fq_anti hγ.1 hW hW' zero_le_one ht).trans h3.le) zero_le)) h
    rw [leb_Iic] at h2
    exact hs.ne' (ENNReal.coe_eq_zero.1 h2)
  have h2 : ∀ n : ℕ, ∀ᵐ w ∂mu γ W, gp ((n : ℝ) + 1) w (Tv (bet γ W) 1 w) = 0 := fun n => by
    have hc : (0 : ℝ≥0) < (n : ℝ≥0) + 1 := by positivity
    have h3 := (Fq_one hγ.1 hW hW' hc).trans (h1 _ (NNReal.rpow_pos (inv_pos.2 hc)))
    have h4 := measure_eq_zero_iff_ae_notMem.1 h3
    filter_upwards [h4] with w h5
    have h6 := not_not.1 h5
    push_cast at h6; exact h6
  obtain ⟨w, h3, -, n, hn⟩ := ((ae_all_iff.2 h2).and (ae_point hγ hW hW')).exists
  exact hn (h3 n)

end MoT.S15A1
