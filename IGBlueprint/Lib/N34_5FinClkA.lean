import IGBlueprint.Lib.N34_5FinDefs
import IGBlueprint.Lib.N74_1Sph

/-!
# Node 34.5, step `ClockStep`: the clock

`ar c t`: the spherical area of the past at the time `t`. For a contour parametrized by area it is continuous, strictly increasing,
positive, and tends to zero at `-∞`. Hence `clk c` is a strictly increasing open embedding and `unclk c` inverts it.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal Real

namespace IGBlueprint.Lib.N34_5Fin

open IGBlueprint

/-- The spherical density. -/
def den (z : ℂ) : ℝ := ((1+‖z‖^2)^2)⁻¹

theorem den_pos (z : ℂ) : 0 < den z := by unfold den; positivity

theorem den_le (z : ℂ) : den z ≤ 1 := by
  unfold den
  refine inv_le_one_of_one_le₀ (one_le_pow₀ ?_)
  nlinarith [sq_nonneg ‖z‖]

theorem den_int : Integrable den := by
  have hc : Continuous den := by
    unfold den
    refine Continuous.inv₀ (by fun_prop) fun z => ?_
    positivity
  refine ⟨hc.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun z => (den_pos z).le)]
  refine lt_of_le_of_lt (le_of_eq ?_) _root_.IGBlueprint.Lib.N74_1Sph.Msph_lt_top
  unfold _root_.IGBlueprint.Lib.N74_1Sph.Msph den
  simp only [one_div]

variable {c : Contour}

/-- The spherical area of the past. -/
def ar (c : Contour) (t : ℝ) : ℝ := ∫ z in c.η '' Iic t, den z

theorem clk_eq (c : Contour) (t : ℝ) : clk c t = Real.log (ar c t) := rfl

theorem meas_past (hc : Continuous c.η) (t : ℝ) : MeasurableSet (c.η '' Iic t) := by
  have h : c.η '' Iic t = ⋃ n : ℕ, c.η '' Icc (t - n) t := by
    rw [← image_iUnion]
    congr 1
    ext s
    simp only [mem_iUnion, mem_Icc, mem_Iic, exists_and_right]
    refine ⟨fun h => ⟨?_, h⟩, fun h => h.2⟩
    obtain ⟨n, hn⟩ := exists_nat_ge (t - s)
    exact ⟨n, by linarith⟩
  rw [h]
  exact MeasurableSet.iUnion fun n => (isCompact_Icc.image hc).isClosed.measurableSet

theorem ar_sub (hc : Continuous c.η) {s t : ℝ} (h : s ≤ t) :
    ar c t - ar c s = ∫ z in c.η '' Iic t \ c.η '' Iic s, den z :=
  (setIntegral_sdiff (meas_past hc s) den_int.integrableOn (image_mono (Iic_subset_Iic.2 h))).symm

theorem past_far (h : c.atArea) (t : ℝ) (K : Set ℂ) (hK : IsCompact K) : ∃ s < t, Disjoint (c.η '' Iic s) K := by
  have h1 : (pt '' K)ᶜ ∈ 𝓝 pole := (hK.image OnePoint.continuous_coe).isClosed.isOpen_compl.mem_nhds (by
    rintro ⟨z, -, hz⟩
    exact OnePoint.coe_ne_infty z hz)
  obtain ⟨s, hs⟩ := eventually_atBot.1 (h.1.2.1.eventually h1)
  refine ⟨min s (t - 1), by linarith [min_le_right s (t - 1)], disjoint_left.2 ?_⟩
  rintro _ ⟨r, hr, rfl⟩ h2
  exact hs r (le_trans hr (min_le_left _ _)) (mem_image_of_mem pt h2)

/-- The new area has positive measure. -/
theorem new_pos (h : c.atArea) {s t : ℝ} (hst : s < t) : 0 < volume (c.η '' Iic t \ c.η '' Iic s) := by
  obtain ⟨r, hr, hd⟩ := past_far h s (c.η '' Icc s t) (isCompact_Icc.image h.1.1)
  have h1 : c.η '' Icc r t ⊆ c.η '' Icc r s ∪ (c.η '' Iic t \ c.η '' Iic s) := by
    rintro _ ⟨x, hx, rfl⟩
    rcases le_total x s with h2 | h2
    · exact Or.inl ⟨x, ⟨hx.1, h2⟩, rfl⟩
    by_cases h3 : c.η x ∈ c.η '' Iic s
    · obtain ⟨y, hy, hxy⟩ := h3
      refine Or.inl ⟨y, ⟨?_, hy⟩, hxy⟩
      by_contra h4
      exact disjoint_left.1 hd ⟨y, (not_le.1 h4).le, hxy⟩ ⟨x, ⟨h2, hx.2⟩, rfl⟩
    · exact Or.inr ⟨⟨x, hx.2, rfl⟩, h3⟩
  have h2 := (measure_mono h1).trans (measure_union_le (μ := volume) _ _)
  have e1 : volume (c.η '' Icc r t) = _ := h.2.2 r t (by linarith)
  have e2 : volume (c.η '' Icc r s) = _ := h.2.2 r s hr.le
  rw [e1, e2] at h2
  refine pos_iff_ne_zero.2 fun h0 => ?_
  rw [h0, add_zero, ENNReal.ofReal_le_ofReal_iff (by linarith)] at h2
  linarith

theorem ar_mono (h : c.atArea) : StrictMono (ar c) := fun s t hst => by
  have h1 := ar_sub h.1.1 hst.le
  have h2 : 0 < ∫ z in c.η '' Iic t \ c.η '' Iic s, den z := by
    rw [setIntegral_pos_iff_support_of_nonneg_ae (ae_of_all _ fun z => (den_pos z).le) den_int.integrableOn]
    rw [show Function.support den = univ from eq_univ_of_forall fun z => (den_pos z).ne', univ_inter]
    exact new_pos h hst
  linarith

theorem ar_pos (h : c.atArea) (t : ℝ) : 0 < ar c t :=
  lt_of_le_of_lt (setIntegral_nonneg (meas_past h.1.1 _) fun z _ => (den_pos z).le) (ar_mono h (sub_one_lt t))

theorem ar_cont (h : c.atArea) : Continuous (ar c) := by
  have key : ∀ s t, s ≤ t → ar c t - ar c s ≤ t - s := fun s t hst => by
    have h0 : c.η '' Iic t \ c.η '' Iic s ⊆ c.η '' Icc s t := by
      rintro _ ⟨⟨x, hx, rfl⟩, h2⟩
      refine ⟨x, ⟨?_, hx⟩, rfl⟩
      by_contra h3
      exact h2 ⟨x, (not_le.1 h3).le, rfl⟩
    have hv : volume (c.η '' Icc s t) = _ := h.2.2 s t hst
    rw [ar_sub h.1.1 hst]
    refine (setIntegral_mono_set den_int.integrableOn (ae_of_all _ fun z => (den_pos z).le) h0.eventuallyLE).trans ?_
    have h1 : ∫ z in c.η '' Icc s t, den z ≤ ∫ _z in c.η '' Icc s t, (1 : ℝ) :=
      integral_mono den_int.integrableOn (integrableOn_const (by rw [hv]; exact ENNReal.ofReal_ne_top)) den_le
    refine h1.trans (le_of_eq ?_)
    rw [setIntegral_const, Measure.real, hv, ENNReal.toReal_ofReal (by linarith), smul_eq_mul, mul_one]
  refine LipschitzWith.continuous (K := 1) (LipschitzWith.of_dist_le_mul fun s t => ?_)
  rw [NNReal.coe_one, one_mul, Real.dist_eq, Real.dist_eq]
  rcases le_total s t with h1 | h1
  · rw [abs_sub_comm, abs_sub_comm s, abs_of_nonneg (by linarith [(ar_mono h).monotone h1]), abs_of_nonneg (by linarith)]
    exact key s t h1
  · rw [abs_of_nonneg (by linarith [(ar_mono h).monotone h1]), abs_of_nonneg (by linarith)]
    exact key t s h1

theorem ar_bot (h : c.atArea) : Tendsto (ar c) atBot (𝓝 0) := by
  have h1 : Tendsto (fun n : ℕ => ∫ z in c.η '' Iic (-(n : ℝ)), den z) atTop
      (𝓝 (∫ z in ⋂ n : ℕ, c.η '' Iic (-(n : ℝ)), den z)) :=
    tendsto_setIntegral_of_antitone (fun n => meas_past h.1.1 _)
      (fun m n hmn => image_mono (Iic_subset_Iic.2 (neg_le_neg (Nat.cast_le.2 hmn)))) ⟨0, den_int.integrableOn⟩
  have h2 : ⋂ n : ℕ, c.η '' Iic (-(n : ℝ)) = ∅ := by
    refine eq_empty_of_forall_notMem fun z hz => ?_
    obtain ⟨s, -, hs⟩ := past_far h 0 {z} isCompact_singleton
    obtain ⟨n, hn⟩ := exists_nat_ge (-s)
    exact disjoint_left.1 hs (image_mono (Iic_subset_Iic.2 (by linarith)) (mem_iInter.1 hz n)) rfl
  rw [h2, setIntegral_empty] at h1
  refine tendsto_order.2 ⟨fun a ha => .of_forall fun t => ha.trans (ar_pos h t), fun a ha => ?_⟩
  obtain ⟨n, hn⟩ := ((tendsto_order.1 h1).2 a ha).exists
  exact eventually_atBot.2 ⟨-(n : ℝ), fun t ht => lt_of_le_of_lt ((ar_mono h).monotone ht) hn⟩

theorem clk_mono (h : c.atArea) : StrictMono (clk c) := fun _ _ hst => Real.log_lt_log (ar_pos h _) (ar_mono h hst)

theorem clk_cont (h : c.atArea) : Continuous (clk c) := (ar_cont h).log fun t => (ar_pos h t).ne'

theorem clk_bot (h : c.atArea) : Tendsto (clk c) atBot atBot :=
  Real.tendsto_log_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.2 ⟨ar_bot h, .of_forall fun t => ar_pos h t⟩)

theorem unclk_clk (h : c.atArea) (t : ℝ) : unclk c (clk c t) = t := by
  unfold unclk
  rw [show {s | clk c t ≤ clk c s} = Ici t from ext fun s => (clk_mono h).le_iff_le, csInf_Ici]

/-- The clock is onto below each of its values. -/
theorem clk_surj (h : c.atArea) {r t : ℝ} (hr : r ≤ clk c t) : ∃ s ≤ t, clk c s = r := by
  obtain ⟨a, ha⟩ := eventually_atBot.1 ((clk_bot h).eventually (eventually_le_atBot r))
  have h1 := ha (min a t) (min_le_left _ _)
  obtain ⟨s, hs, h2⟩ := intermediate_value_Icc (min_le_right a t) (clk_cont h).continuousOn ⟨h1, hr⟩
  exact ⟨s, hs.2, h2⟩

theorem clk_open (h : c.atArea) : IsOpenEmbedding (clk c) := by
  refine .of_continuous_injective_isOpenMap (clk_cont h) (clk_mono h).injective fun S hS => ?_
  refine isOpen_iff_mem_nhds.2 ?_
  rintro _ ⟨t, ht, rfl⟩
  obtain ⟨ε, hε, h1⟩ := Metric.isOpen_iff.1 hS t ht
  have h2 : Ioo (clk c (t - ε)) (clk c (t + ε)) ⊆ clk c '' S :=
    (intermediate_value_Ioo (by linarith) (clk_cont h).continuousOn).trans
      (image_mono ((Real.ball_eq_Ioo t ε).symm.subset.trans h1))
  exact mem_of_superset (Ioo_mem_nhds (clk_mono h (by linarith)) (clk_mono h (by linarith))) h2

theorem unclk_cont (h : c.atArea) (t : ℝ) : ContinuousAt (unclk c) (clk c t) := by
  refine (clk_open h).continuousAt_iff.1 ?_
  exact continuousAt_id.congr (.of_forall fun s => (unclk_clk h s).symm)

end IGBlueprint.Lib.N34_5Fin
