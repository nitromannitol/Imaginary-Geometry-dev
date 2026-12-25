import MoT.Sk04Def

/-!
# 4.L5, part B: a measure on the half-line with finite mass near zero, no atoms, full support and infinite total mass grows as asked
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S04L5

open Sk04

/-- What has to be shown for the image of the area under `|z|`, and for the length of a bank. -/
structure Rad (m : Measure ℝ) : Prop where
  neg : m (Iic 0) = 0
  atom : ∀ x, m {x} = 0
  pos : ∀ a b : ℝ, 0 < a → a < b → 0 < m (Ioo a b)
  fin : ∀ n : ℕ, m (Ioc 0 (Real.exp n)) < ⊤
  top : m univ = ⊤

variable {m : Measure ℝ}

theorem Rad.fin' (H : Rad m) (x : ℝ) : m (Ioc 0 x) < ⊤ := by
  obtain ⟨n, hn⟩ := exists_nat_ge x
  exact (measure_mono (Ioc_subset_Ioc_right (hn.trans (by linarith [Real.add_one_le_exp (n : ℝ)])))).trans_lt (H.fin n)

/-- Near each point the mass is a continuous function. -/
theorem Rad.rep (H : Rad m) (N : ℝ) : ∃ F : ℝ → ℝ, Continuous F ∧ F 0 = 0 ∧ ∀ x, 0 ≤ x → x ≤ N → m (Ioc 0 x) = ENNReal.ofReal (F x) := by
  set μ := m.restrict (Ioc 0 N) with hμ
  have h1 : IsFiniteMeasure μ := ⟨by rw [hμ, Measure.restrict_apply_univ]; exact H.fin' N⟩
  have h3 : NullSingletonClass μ := ⟨fun x => le_antisymm ((Measure.restrict_apply_le _ _).trans (H.atom x).le) bot_le⟩
  refine ⟨fun x => ∫ _ in (0 : ℝ)..x, (1 : ℝ) ∂μ, intervalIntegral.continuous_primitive (fun a b => intervalIntegrable_const) 0,
    intervalIntegral.integral_same, fun x h0 hx => ?_⟩
  show _ = ENNReal.ofReal (∫ _ in (0 : ℝ)..x, (1 : ℝ) ∂μ)
  rw [intervalIntegral.integral_of_le h0]
  simp only [integral_const, smul_eq_mul, mul_one, Measure.real, Measure.restrict_apply_univ]
  rw [ENNReal.ofReal_toReal (measure_ne_top μ _), hμ, Measure.restrict_apply measurableSet_Ioc,
    inter_eq_left.2 (Ioc_subset_Ioc_right hx)]

theorem Rad.grows (H : Rad m) : Grows fun x => m (Ioc 0 x) where
  fin := H.fin'
  cont := by
    intro x hx
    obtain ⟨F, hF, -, h⟩ := H.rep (x + 1)
    have hc : ContinuousAt (fun y => ENNReal.ofReal (F y)) x := (ENNReal.continuous_ofReal.comp hF).continuousAt
    refine (hc.congr ?_).continuousWithinAt
    have hx' : (0 : ℝ) < x := hx
    filter_upwards [Ioo_mem_nhds hx' (lt_add_one x)] with y hy
    exact (h y hy.1.le hy.2.le).symm
  mono := by
    intro x hx y _ hxy
    show m (Ioc 0 x) < m (Ioc 0 y)
    have hx' : (0 : ℝ) < x := hx
    rw [← Ioc_union_Ioc_eq_Ioc hx'.le hxy.le, measure_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc]
    exact ENNReal.lt_add_right (H.fin' x).ne ((H.pos x y hx' hxy).trans_le (measure_mono Ioo_subset_Ioc_self)).ne'
  zero := by
    obtain ⟨F, hF, h0, h⟩ := H.rep 1
    have hc : Tendsto (fun y => ENNReal.ofReal (F y)) (𝓝[>] 0) (𝓝 0) := by
      have := (ENNReal.continuous_ofReal.comp hF).tendsto 0
      simp only [Function.comp_def, h0, ENNReal.ofReal_zero] at this
      exact this.mono_left nhdsWithin_le_nhds
    refine hc.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with y hy
    exact (h y hy.1.le hy.2.le).symm
  top := by
    have hm : Monotone fun x : ℝ => Ioc 0 x := fun x y h => Ioc_subset_Ioc_right h
    have h1 := tendsto_measure_iUnion_atTop (μ := m) hm
    have h2 : (⋃ x : ℝ, Ioc 0 x) = Ioi 0 := by
      ext y; simp only [mem_iUnion, mem_Ioc, mem_Ioi]
      exact ⟨fun ⟨_, h, _⟩ => h, fun h => ⟨y, h, le_rfl⟩⟩
    have h3 : m (Ioi 0) = ⊤ := by
      refine top_unique ?_
      rw [← H.top, ← Iic_union_Ioi (a := (0 : ℝ))]
      exact (measure_union_le _ _).trans (by rw [H.neg, zero_add])
    rwa [h2, h3] at h1

theorem Rad.grows_ball {μ : Measure ℂ} (H : Rad (μ.map fun z => ‖z‖)) : Grows fun x => μ (Metric.ball 0 x) := by
  have e : (fun x => μ (Metric.ball 0 x)) = fun x => μ.map (fun z => ‖z‖) (Ioc 0 x) := by
    funext x
    have h1 : μ (Metric.ball 0 x) = μ.map (fun z => ‖z‖) (Iio x) := by
      rw [Measure.map_apply measurable_norm measurableSet_Iio]
      congr 1; ext z; simp
    rw [h1]
    rcases le_or_gt x 0 with hx | hx
    · rw [Ioc_eq_empty (not_lt.2 hx), measure_empty]
      exact measure_mono_null (fun y (hy : y < x) => hy.le.trans hx) H.neg
    · refine le_antisymm ?_ ?_
      · refine (measure_mono (fun y (hy : y < x) => ?_)).trans ((measure_union_le (Iic 0) (Ioc 0 x)).trans (by rw [H.neg, zero_add]))
        rcases le_or_gt y 0 with h | h
        · exact Or.inl h
        · exact Or.inr ⟨h, hy.le⟩
      · refine (measure_mono (fun y (hy : y ∈ Ioc 0 x) => ?_)).trans ((measure_union_le (Iio x) {x}).trans (by rw [H.atom, add_zero]))
        rcases hy.2.lt_or_eq with h | h
        · exact Or.inl h
        · exact Or.inr h
  rw [e]; exact H.grows

end MoT.S04L5
