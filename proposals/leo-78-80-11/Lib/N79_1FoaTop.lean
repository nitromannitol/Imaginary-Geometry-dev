import IGBlueprint.Lib.N79_1FoaTxt
import IGBlueprint.Lib.N79_1FogGap
import IGBlueprint.Lib.N79_1Fol
import IGBlueprint.Lib.N79_1FokMon
import IGBlueprint.Lib.RadTransfer

/-!
# Node 79.1, second line: `ForePathStep` from its parts

`flow_glue`: solutions of the angle equation up to every time give one for all times. `middle`: the mark between the two outer ones, from `N79_1Fol.exists_between`.
`marked_of`: the driver with its three marks is `Marked` for the word `fore`; the weights are above the threshold in every order of merging.
`forePathStep_of`: the assembly.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N79_1Foa

open IGBlueprint IGBlueprint.Lib.N79_1Fog IGBlueprint.Lib.N79_1F
open IGBlueprint.Lib.N79_1Fom (Flow)

variable {W V V' V₀ V₁ V₂ : Angle} {x x' : ℝ} {T : ℝ≥0}

/-- The angle equation has one solution. -/
theorem flow_unique (hW : Continuous W) (hV : Flow W V x T) (hV' : Flow W V' x T) : ∀ t ≤ T, V t = V' t := fun t ht => by
  have h := N79_1Fok.gap_mono hW hV hV' (zero_le (a := t)) ht
  rw [N79_1Fok.flow_zero hV, N79_1Fok.flow_zero hV', sub_self, abs_zero] at h
  linarith [abs_nonpos_iff.1 h]

/-- `Flow` reads the mark only up to `T`. -/
theorem flow_congr (hV : Flow W V x T) (hc : Continuous V') (h : ∀ t ≤ T, V' t = V t) : Flow W V' x T := by
  refine ⟨hc, fun t ht => ?_⟩
  obtain ⟨h1, h2, h3⟩ := hV.2 t ht
  have e : ∀ u ≤ t, V' u - W u = V u - W u := fun u hu => by rw [h u (hu.trans ht)]
  refine ⟨by rw [e t le_rfl]; exact h1, N21_1Pair.noCollisionTime_congr_on (fun u hu => (e u hu).symm) h2, ?_⟩
  rw [h t ht, h3]
  unfold cotInt
  congr 1
  refine intervalIntegral.integral_congr fun r hr => ?_
  rw [uIcc_of_le t.coe_nonneg] at hr
  show Real.cot ((V r.toNNReal - W r.toNNReal) / 2) = Real.cot ((V' r.toNNReal - W r.toNNReal) / 2)
  rw [e _ (Real.toNNReal_le_iff_le_coe.2 hr.2)]

theorem flow_glue (hW : Continuous W) (h : ∀ T, ∃ V, Flow W V x T) : ∃ V, ∀ T, Flow W V x T := by
  choose U hU using h
  have key : ∀ T t : ℝ≥0, t ≤ T → U (t + 1) t = U T t := fun T t ht => by
    rcases le_total (t + 1) T with h1 | h1
    · exact flow_unique hW (hU _) (N79_1Fok.flow_mono (hU T) h1) t le_self_add
    · exact flow_unique hW (N79_1Fok.flow_mono (hU _) h1) (hU T) t ht
  have hc : Continuous fun t => U (t + 1) t := by
    refine continuous_iff_continuousAt.2 fun t => ((hU (t + 1)).1.continuousAt).congr ?_
    filter_upwards [Iio_mem_nhds (show t < t + 1 from lt_add_of_pos_right t one_pos)] with u hu
    exact (key (t + 1) u (le_of_lt hu)).symm
  exact ⟨_, fun T => flow_congr (hU T) hc fun t ht => key T t ht⟩

theorem flow_le (hW : Continuous W) (hV : ∀ T, Flow W V x T) (hV' : ∀ T, Flow W V' x' T) (h : x ≤ x') (t : ℝ≥0) : V t ≤ V' t := by
  have h1 := N79_1Fol.line_le t.coe_nonneg (N79_1Fol.line_of_flow hW (hV t)) (N79_1Fol.line_of_flow hW (hV' t)) h t ⟨t.coe_nonneg, le_rfl⟩
  simpa using h1

/-- **The mark between the two outer ones.** -/
theorem middle (hW : Continuous W) (h0 : ∀ T, Flow W V₀ (W 0) T) (h2 : ∀ T, Flow W V₂ (W 0 + 2 * π) T) (hx : x - W 0 ∈ Ioo 0 (2 * π)) :
    ∃ V, ∀ T, Flow W V x T := by
  refine flow_glue hW fun T => ?_
  have l0 := N79_1Fol.line_of_flow hW (h0 T)
  have l2 := N79_1Fol.line_of_flow hW (h2 T)
  have hT : (0:ℝ) ≤ T := T.coe_nonneg
  obtain ⟨y, hi, he, hb⟩ := N79_1Fol.exists_between (x := x) hT (hW.comp continuous_real_toNNReal) l0 l2 ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hyc : ContinuousOn y (Icc 0 T) := by
    have h1 := intervalIntegral.continuousOn_primitive_interval' hi left_mem_uIcc
    rw [uIcc_of_le hT] at h1
    exact (continuousOn_const.add h1).congr he
  set V' : Angle := fun t => y (min (t:ℝ) T) with hV'
  have hVc : Continuous V' := hyc.comp_continuous (by fun_prop) fun t => ⟨le_min t.2 hT, min_le_right _ _⟩
  have hVy : ∀ r ∈ Icc (0:ℝ) T, V' r.toNNReal = y r := fun r hr => by
    simp only [hV']; rw [Real.coe_toNNReal _ hr.1, min_eq_left hr.2]
  have hbd : ∀ t ≤ T, V₀ t ≤ V' t ∧ V' t ≤ V₂ t := fun t ht => by
    have h1 := hb t ⟨t.2, ht⟩
    rw [← hVy t ⟨t.2, ht⟩, Real.toNNReal_coe] at h1
    exact h1
  refine ⟨V', hVc, fun t ht => ⟨⟨?_, ?_⟩, ?_, ?_⟩⟩
  all_goals have ht0 : (0:ℝ) ≤ (t:ℝ) := t.coe_nonneg
  · linarith [((h0 T).2 t ht).1.1, (hbd t ht).1]
  · linarith [((h2 T).2 t ht).1.2, (hbd t ht).2]
  · obtain ⟨a1, b1, -⟩ := ((h0 T).2 t ht).2.1
    obtain ⟨a2, -, c2⟩ := ((h2 T).2 t ht).2.1
    have hgc : Continuous fun u : ℝ => V' u.toNNReal - W u.toNNReal := (hVc.sub hW).comp continuous_real_toNNReal
    have hle : ∀ᵐ u ∂volume.restrict (Icc 0 (t:ℝ)), (V₀ u.toNNReal - W u.toNNReal ∈ Ioo 0 (2*π) ∧ V₂ u.toNNReal - W u.toNNReal ∈ Ioo 0 (2*π)) ∧
        V₀ u.toNNReal ≤ V' u.toNNReal ∧ V' u.toNNReal ≤ V₂ u.toNNReal := by
      filter_upwards [a1, a2, ae_restrict_mem measurableSet_Icc] with u h3 h4 hu
      exact ⟨⟨h3, h4⟩, hbd _ ((Real.toNNReal_le_iff_le_coe.2 hu.2).trans ht)⟩
    have hsub : uIoc 0 (t:ℝ) ⊆ Icc 0 (t:ℝ) := by rw [uIoc_of_le ht0]; exact Ioc_subset_Icc_self
    refine ⟨?_, b1.mono_fun (hgc.measurable.inv.aestronglyMeasurable) ?_, c2.mono_fun ((continuous_const.sub hgc).measurable.inv.aestronglyMeasurable) ?_⟩
    · filter_upwards [hle] with u h5
      exact ⟨by linarith [h5.1.1.1, h5.2.1], by linarith [h5.1.2.2, h5.2.2]⟩
    · filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub hle] with u h5
      have h6 := h5.1.1.1
      have h7 := h5.2.1
      rw [Real.norm_of_nonneg (inv_nonneg.2 (by linarith)), Real.norm_of_nonneg (inv_nonneg.2 h6.le)]
      exact inv_anti₀ h6 (by linarith)
    · filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub hle] with u h5
      have h6 := h5.1.2.2
      have h7 := h5.2.2
      rw [Real.norm_of_nonneg (inv_nonneg.2 (by linarith)), Real.norm_of_nonneg (inv_nonneg.2 (by linarith))]
      exact inv_anti₀ (by linarith) (by linarith)
  · have h1 := he t ⟨t.2, ht⟩
    rw [← hVy t ⟨t.2, ht⟩, Real.toNNReal_coe] at h1
    rw [h1]
    unfold cotInt
    congr 1
    refine intervalIntegral.integral_congr fun r hr => ?_
    rw [uIcc_of_le ht0] at hr
    show _ = Real.cot ((V' r.toNNReal - W r.toNNReal) / 2)
    rw [hVy r ⟨hr.1, hr.2.trans ht⟩]
    rfl

/-- The path with the driver `W` and the marks. -/
def mk (W V₀ V₁ V₂ : Angle) : Radial :=
  ⟨W, fun i => match i with | 0 => V₀ | 1 => V₁ | 2 => fun t => V₂ t - 2 * π | _ => fun _ => 0, ⊤⟩

/-- **The driver with its three marks is `Marked`.** -/
theorem marked_of {p : PairParameters} (hp : p.good) {v g : ℝ} (hg : g ∈ Ioo 0 (2 * π)) (hW : Continuous W) (hv : W 0 = v)
    (h0 : ∀ T, Flow W V₀ v T) (h1 : ∀ T, Flow W V₁ (v + g) T) (h2 : ∀ T, Flow W V₂ (v + 2 * π) T) : Marked (mk W V₀ V₁ V₂) (fore p v g) := by
  have hR := right_gt hp
  have hL := left_gt hp
  have o1 := flow_le hW h0 h1 (by linarith [hg.1])
  have o2 := flow_le hW h1 h2 (by linarith [hg.2])
  set r := mk W V₀ V₁ V₂ with hr
  set a := fore p v g with ha
  have ga : ∀ t, r.gap a (0 : Fin 3) t = V₀ t - W t := fun t => by
    change V₀ t + 2 * π * ((0 : ℤ) : ℝ) - W t = _; push_cast; ring
  have gb : ∀ t, r.gap a (1 : Fin 3) t = V₁ t - W t := fun t => by
    change V₁ t + 2 * π * ((0 : ℤ) : ℝ) - W t = _; push_cast; ring
  have gc : ∀ t, r.gap a (2 : Fin 3) t = V₂ t - W t := fun t => by
    change V₂ t - 2 * π + 2 * π * ((1 : ℤ) : ℝ) - W t = _; push_cast; ring
  have hord : ∀ t, (r.atCut a t).ordered := fun t => by
    have hm : ∀ i : Fin 3, r.gap a i t ∈ Icc 0 (2 * π) := fun i => by
      fin_cases i
      · change r.gap a (0 : Fin 3) t ∈ _; rw [ga]; exact ((h0 t).2 t le_rfl).1
      · change r.gap a (1 : Fin 3) t ∈ _; rw [gb]; exact ((h1 t).2 t le_rfl).1
      · change r.gap a (2 : Fin 3) t ∈ _; rw [gc]; exact ((h2 t).2 t le_rfl).1
    have hmo : Monotone fun i : Fin 3 => r.gap a i t := by
      refine Fin.monotone_iff_le_succ.2 fun i => ?_
      fin_cases i
      · change r.gap a (0 : Fin 3) t ≤ r.gap a (1 : Fin 3) t; rw [ga, gb]; linarith [o1 t]
      · change r.gap a (1 : Fin 3) t ≤ r.gap a (2 : Fin 3) t; rw [gb, gc]; linarith [o2 t]
    have he : ∀ i : Fin 3, (r.atCut a t).gap i = r.gap a i t := fun i => by
      fin_cases i <;> rfl
    exact ⟨fun i j hij => by rw [he i, he j]; exact hmo hij, fun i => by rw [he i]; exact hm i⟩
  have hkill : ∀ t, ¬ (r.atCut a t).killed := fun t => by
    have h : ∀ z, (r.atCut a t).atGap z = (if V₀ t - W t = z then p.right else 0) + (if V₁ t - W t = z then 2 else 0) + (if V₂ t - W t = z then p.left else 0) := fun z => by
      refine (Fin.sum_univ_three (fun i : Fin 3 => if r.gap a i t = z then a.ρ i else 0)).trans ?_
      rw [ga, gb, gc]; rfl
    have p1 := o1 t
    have p2 := o2 t
    have q0 := ((h0 t).2 t le_rfl).1
    have q2 := ((h2 t).2 t le_rfl).1
    rintro (h9 | h9) <;> rw [h] at h9 <;> split_ifs at h9 <;> first | linarith | (exfalso; apply_fun id at *; grind)
  refine ⟨⟨hW, fun i => ?_, fun i hi => ?_, fun t ht => absurd ht (by simp [hr, mk])⟩, rfl, hv, fun t => ⟨hord t, hkill t, fun i => ?_⟩⟩
  · match i with
    | 0 => exact (h0 0).1
    | 1 => exact (h1 0).1
    | 2 => exact (h2 0).1.sub continuous_const
    | _ + 3 => exact continuous_const
  · match i, hi with
    | n + 3, _ => rfl
    | 0, h => exact absurd h (by simp [ha, fore, forceWord])
    | 1, h => exact absurd h (by simp [ha, fore, forceWord])
    | 2, h => exact absurd h (by simp [ha, fore, forceWord])
  · have e0 : r.gap a (0 : Fin 3) = fun t => V₀ t - W t := funext ga
    have e1 : r.gap a (1 : Fin 3) = fun t => V₁ t - W t := funext gb
    have e2 : r.gap a (2 : Fin 3) = fun t => V₂ t - W t := funext gc
    change Fin 3 at i
    fin_cases i
    · change noCollisionTime (r.gap a (0 : Fin 3)) t ∧ V₀ t = v + cotInt (r.gap a (0 : Fin 3)) t
      rw [e0]; exact ((h0 t).2 t le_rfl).2
    · change noCollisionTime (r.gap a (1 : Fin 3)) t ∧ V₁ t = v + g + cotInt (r.gap a (1 : Fin 3)) t
      rw [e1]; exact ((h1 t).2 t le_rfl).2
    · change noCollisionTime (r.gap a (2 : Fin 3)) t ∧ V₂ t - 2 * π = v + cotInt (r.gap a (2 : Fin 3)) t
      rw [e2]
      obtain ⟨u1, u2⟩ := ((h2 t).2 t le_rfl).2
      exact ⟨u1, by linarith⟩

/-- **`ForePathStep`** from the open parts. -/
theorem forePathStep_of (g1 : GeoStep) (g2 : DriveStep) (g3 : ThinStep) (g4 : EdgeStep) (g5 : FlowMeasStep) : ForePathStep := by
  intro p hp v
  have i0 : IsProbabilityMeasure (wpField (ps p).r) := (Classical.epsilon_spec
    (N21_2.existsUnique_isWPField_seed (ps_good hp)).exists : IsWPField (wpField (ps p).r)).1
  obtain ⟨c, hcm, hc⟩ := g1 p hp v
  obtain ⟨W, hWm, hW⟩ := g2 (wpField (ps p).r) v c hcm (hc.mono fun _ h => h.2.1)
  have hE : ∀ᵐ k ∂wpField (ps p).r, (∃ V, ∀ T, Flow (W k) V v T) ∧ ∃ V, ∀ T, Flow (W k) V (v + 2 * π) T := by
    filter_upwards [hc, hW, g3 p hp v] with k a1 a2 a3
    have := g4 (W k) a2.cont a2.gen a2.tip fun s => a3 (c k) (W k) a1.2.1 a1.2.2 a2 s
    rwa [a2.start] at this
  have hM : ∀ᵐ k ∂wpField (ps p).r, ∃ V, ∀ T, Flow (W k) V (v + gap p k) T := by
    filter_upwards [hc, hW, hE] with k a1 a2 a3
    obtain ⟨⟨V₀, b0⟩, V₂, b2⟩ := a3
    exact middle a2.cont (by rw [a2.start]; exact b0) (by rw [a2.start]; exact b2) (by rw [a2.start, add_sub_cancel_left]; exact a1.1)
  obtain ⟨V₀, m0, f0⟩ := g5 _ W (fun _ => v) hWm measurable_const (by filter_upwards [hW, hE] with k a1 a2 using ⟨a1.cont, a2.1⟩)
  obtain ⟨V₁, m1, f1⟩ := g5 _ W (fun k => v + gap p k) hWm ((measurable_gap hp).const_add v) (by filter_upwards [hW, hM] with k a1 a2 using ⟨a1.cont, a2⟩)
  obtain ⟨V₂, m2, f2⟩ := g5 _ W (fun _ => v + 2 * π) hWm measurable_const (by filter_upwards [hW, hE] with k a1 a2 using ⟨a1.cont, a2.2⟩)
  have hall : ∀ᵐ k ∂wpField (ps p).r, Carries p v k (mk (W k) (V₀ k) (V₁ k) (V₂ k)) := by
    filter_upwards [hc, hW, f0, f1, f2] with k a1 a2 b0 b1 b2
    refine ⟨a1.1, marked_of hp a1.1 a2.cont a2.start b0 b1 b2, a2.gen, ?_⟩
    obtain ⟨T, t1, t2, t3⟩ := a1.2.2
    obtain ⟨σ, s1, s2, s3, s4⟩ := a2.eq
    have hσ : ∀ t : ℝ≥0, 0 < t → 0 < σ t := fun t ht => s3 ▸ s2 ht
    refine ⟨fun t => T (σ t), t1.comp s1.continuousOn fun t ht => hσ t ht, fun t ht u hu h => t2 (hσ t ht) (hσ u hu) (s2 h), fun t ht hD => ?_⟩
    have e : radialTip (W k) t = c k (σ t) := s4 t
    change radialTip (W k) t ∈ D \ {0} at hD
    change chart p v k (radialTip (W k) t) = _
    rw [e] at hD ⊢
    exact t3 _ (hσ t ht) hD
  -- a measurable set of full measure on which the path is continuous
  set N : Set (Smp p) := toMeasurable (wpField (ps p).r) {k | ¬ Carries p v k (mk (W k) (V₀ k) (V₁ k) (V₂ k))} with hN
  have hNm : MeasurableSet N := measurableSet_toMeasurable _ _
  have hN0 : wpField (ps p).r N = 0 := by rw [hN, measure_toMeasurable]; exact hall
  have hNs : ∀ k ∉ N, Carries p v k (mk (W k) (V₀ k) (V₁ k) (V₂ k)) := fun k hk => by_contra fun h => hk (subset_toMeasurable _ _ h)
  set o : Radial := ⟨fun _ => 0, fun _ _ => 0, ⊤⟩ with ho
  set Y : Smp p → Radial := fun k => if k ∈ N then o else mk (W k) (V₀ k) (V₁ k) (V₂ k) with hY
  refine ⟨Y, ?_, ?_⟩
  · have hcon : ∀ k, Continuous (Y k).W ∧ ∀ i, Continuous ((Y k).V i) := fun k => by
      by_cases hk : k ∈ N
      · simp only [hY, ite_eq_left hk]; exact ⟨continuous_const, fun _ => continuous_const⟩
      · simp only [hY, ite_eq_right hk]; exact ⟨(hNs k hk).marked.1.1, (hNs k hk).marked.1.2.1⟩
    have hWY : Measurable fun k => (Y k).W := Measurable.of_eval fun t => by
      have : (fun k => (Y k).W t) = fun k => if k ∈ N then 0 else W k t := funext fun k => by
        by_cases hk : k ∈ N <;> simp [hY, hk, ho, mk]
      rw [this]; exact Measurable.ite hNm measurable_const (hWm t)
    have hVY : Measurable fun k => (Y k).V := Measurable.of_eval fun i => Measurable.of_eval fun t => by
      have : (fun k => (Y k).V i t) = fun k => if k ∈ N then 0 else (mk (W k) (V₀ k) (V₁ k) (V₂ k)).V i t := funext fun k => by
        by_cases hk : k ∈ N <;> simp [hY, hk, ho]
      rw [this]
      refine Measurable.ite hNm measurable_const ?_
      match i with
      | 0 => exact m0 t
      | 1 => exact m1 t
      | 2 => exact (m2 t).sub_const _
      | _ + 3 => exact measurable_const
    have hlY : ∀ k, (Y k).life = ⊤ := fun k => by by_cases hk : k ∈ N <;> simp [hY, hk, ho, mk]
    refine measurable_comap_iff.2 (hWY.prodMk (hVY.prodMk (Measurable.prodMk ?_ ?_)))
    · simp only [hlY]; exact measurable_const
    · have : (fun k => decide (Continuous (Y k).W ∧ ∀ i, Continuous ((Y k).V i))) = fun _ => true := funext fun k => by simpa using hcon k
      rw [this]; exact measurable_const
  · filter_upwards [(measure_eq_zero_iff_ae_notMem.1 hN0)] with k hk
    simp only [hY, ite_eq_right hk]
    exact hNs k hk

end IGBlueprint.Lib.N79_1Foa
