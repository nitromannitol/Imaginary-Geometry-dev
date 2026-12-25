import MoT.S03A5D

/-!
# A5, part J: no atoms

A moment of some order `q > 1` has an exponent larger than the dimension. The Vitali covering lemma gives disjoint small balls whose
enlargements cover all small balls of the dense family, and the volume bounds their number.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open MoT.S03A2 (Vg)
open scoped NNReal ENNReal Real

namespace MoT.S03A5

variable {Ω X : Type} [MeasurableSpace Ω] {P : Measure Ω} [MetricSpace X] [ProperSpace X] [MeasurableSpace X] [BorelSpace X]
  {dens : Ω → ℝ → X → ℝ} {A : Set X} {ν : Measure X} [IsLocallyFiniteMeasure ν] {R : X → ℝ} {b d : ℝ}

theorem expo_gt (hb : 0 ≤ b) (hbd : b < 2 * d) : ∃ q ∈ Ioo 1 (qmax b d), d < expo b d q := by
  have h1 : 0 < min 1 ((2 * d - b) / (b + 1)) := lt_min one_pos (div_pos (by linarith) (by linarith))
  set e := min 1 ((2 * d - b) / (b + 1)) with he
  have h2 : e * (b + 1) ≤ 2 * d - b := (le_div_iff₀ (by linarith)).1 (min_le_right _ _)
  refine ⟨1 + e / 2, ⟨by linarith, by unfold qmax; linarith⟩, ?_⟩
  have h3 : expo b d (1 + e / 2) - d = e / 2 * (d - b / 2 * (1 + e / 2)) := by unfold expo; ring
  have h4 : 0 < d - b / 2 * (1 + e / 2) := by nlinarith
  have := mul_pos (half_pos h1) h4
  linarith

theorem Kit.thin (H : Kit P dens A ν R b d) (hdm : ∀ ω t, Measurable fun s => dens ω s t) (hd0 : ∀ ω s t, 0 ≤ dens ω s t)
    {c₁ : ℝ} (hc₁ : 0 < c₁) (hlow : ∀ x, ∀ r > 0, ENNReal.ofReal (c₁ * r ^ d) ≤ ν (Metric.closedBall x r))
    {M : Ω → Measure X} (hM : Lim P dens A ν M) (hMm : AEMeasurable M P) (c : ℕ → X) : ∀ᵐ ω ∂P, Thin A c (M ω) := by
  have hP := H.prob
  have hd := H.d0
  obtain ⟨q, hq, hqd⟩ := expo_gt H.b0 H.sub
  have hq0 : 0 < q := by linarith [hq.1]
  set a := expo b d q - d with ha
  have ha0 : 0 < a := by linarith
  refine ae_all_iff.2 fun n => ae_all_iff.2 fun k => ?_
  obtain ⟨hK, hKA⟩ := inn_compact (A := A) (c 0) n
  set K := closure (Thin.inn A (c 0) n) with hKd
  obtain ⟨C, r₀, hC, hr₀, hB⟩ := H.balls hdm hd0 ⟨hq0, hq.2⟩ hKA hK
  have hK1 : IsCompact (Metric.cthickening 1 K) := hK.cthickening
  set V := ν (Metric.cthickening 1 K) with hV
  have hVt : V ≠ ⊤ := hK1.measure_lt_top.ne
  set η : ℝ := 1 / ((k : ℝ) + 1) with hη
  have hη0 : 0 < η := by positivity
  -- the bound at one scale
  set D : ℝ := C * 6 ^ expo b d q / (η ^ q * c₁) with hD
  have hD0 : 0 ≤ D := by positivity
  have one : ∀ δ : ℝ, 0 < δ → δ ≤ 1 → 6 * δ < r₀ →
      P {ω | ∃ i, c i ∈ Thin.inn A (c 0) n ∧ ENNReal.ofReal η < M ω (Metric.closedBall (c i) δ)} ≤ ENNReal.ofReal (D * δ ^ a) * V := by
    intro δ hδ hδ1 hδr
    obtain ⟨u, hut, hdis, hcov⟩ := Vitali.exists_disjoint_subfamily_covering_enlargement_closedBall
      {i : ℕ | c i ∈ Thin.inn A (c 0) n} c (fun _ => δ) δ (fun _ _ => le_rfl) 5 (by norm_num)
    have hsub : {ω | ∃ i, c i ∈ Thin.inn A (c 0) n ∧ ENNReal.ofReal η < M ω (Metric.closedBall (c i) δ)} ⊆
        ⋃ i : u, {ω | ENNReal.ofReal (η ^ q) ≤ M ω (Metric.ball (c i) (6 * δ)) ^ q} := by
      rintro ω ⟨i, hi, hω⟩
      obtain ⟨j, hj, hij⟩ := hcov i hi
      refine mem_iUnion.2 ⟨⟨j, hj⟩, ?_⟩
      show ENNReal.ofReal (η ^ q) ≤ M ω (Metric.ball (c j) (6 * δ)) ^ q
      rw [← ENNReal.ofReal_rpow_of_pos hη0]
      refine ENNReal.rpow_le_rpow (hω.le.trans (measure_mono (hij.trans ?_))) hq0.le
      exact Metric.closedBall_subset_ball (by linarith)
    have hone : ∀ i : u, P {ω | ENNReal.ofReal (η ^ q) ≤ M ω (Metric.ball (c i) (6 * δ)) ^ q} ≤
        ENNReal.ofReal (D * δ ^ a) * ν (Metric.closedBall (c i) δ) := by
      intro i
      obtain ⟨-, -, b2⟩ := hB (c i) (subset_closure (hut i.2)) (6 * δ) ⟨by positivity, hδr⟩
      have hme : AEMeasurable (fun ω => M ω (Metric.ball (c i) (6 * δ)) ^ q) P :=
        ((Measure.measurable_coe Metric.isOpen_ball.measurableSet).comp_aemeasurable hMm).pow_const q
      have m1 := mul_meas_ge_le_lintegral₀ hme (ENNReal.ofReal (η ^ q))
      have hηq : 0 < η ^ q := by positivity
      have m2 : P {ω | ENNReal.ofReal (η ^ q) ≤ M ω (Metric.ball (c i) (6 * δ)) ^ q} ≤
          ENNReal.ofReal (C * (6 * δ) ^ expo b d q) / ENNReal.ofReal (η ^ q) := by
        rw [ENNReal.le_div_iff_mul_le (Or.inl (by simpa using hηq)) (Or.inl ENNReal.ofReal_ne_top), mul_comm]
        exact m1.trans (b2 M hM)
      refine m2.trans ?_
      rw [← ENNReal.ofReal_div_of_pos hηq]
      refine le_trans (le_of_eq ?_) (mul_le_mul_right (hlow (c i) δ hδ) _)
      rw [← ENNReal.ofReal_mul (by positivity)]
      congr 1
      rw [hD, Real.mul_rpow (by norm_num) hδ.le, ha, Real.rpow_sub hδ]
      field_simp
    calc _ ≤ ∑' i : u, P {ω | ENNReal.ofReal (η ^ q) ≤ M ω (Metric.ball (c i) (6 * δ)) ^ q} :=
          (measure_mono hsub).trans (measure_iUnion_le _)
      _ ≤ ∑' i : u, ENNReal.ofReal (D * δ ^ a) * ν (Metric.closedBall (c i) δ) := ENNReal.tsum_le_tsum hone
      _ = ENNReal.ofReal (D * δ ^ a) * ∑' i : u, ν (Metric.closedBall (c i) δ) := ENNReal.tsum_mul_left
      _ ≤ _ := by
          refine mul_le_mul_right ((tsum_meas_le_meas_iUnion_of_disjoint ν (As := fun i : u => Metric.closedBall (c i) δ) (fun _ => Metric.isClosed_closedBall.measurableSet)
            fun i j hij => hdis i.2 j.2 fun h : (i : ℕ) = j => hij (Subtype.ext h)).trans (measure_mono (iUnion_subset fun i => ?_))) _
          exact (Metric.closedBall_subset_closedBall hδ1).trans (Metric.closedBall_subset_cthickening (show c i ∈ K from subset_closure (hut i.2)) 1)
  -- the scales tend to zero
  have hδl : Tendsto (fun j : ℕ => 1 / ((j : ℝ) + 1)) atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hlim : Tendsto (fun j : ℕ => ENNReal.ofReal (D * (1 / ((j : ℝ) + 1)) ^ a) * V) atTop (𝓝 0) := by
    have e1 : Tendsto (fun j : ℕ => D * (1 / ((j : ℝ) + 1)) ^ a) atTop (𝓝 (D * 0)) := by
      have := (hδl.rpow_const (p := a) (Or.inr ha0.le)).const_mul D
      rwa [Real.zero_rpow ha0.ne'] at this
    have e2 := ENNReal.Tendsto.mul_const (b := V) ((ENNReal.continuous_ofReal.tendsto _).comp e1) (Or.inr hVt)
    simpa using e2
  have hz : P {ω | ¬ ∃ j : ℕ, ∀ i, c i ∈ Thin.inn A (c 0) n → M ω (Metric.closedBall (c i) (1 / ((j : ℝ) + 1))) ≤ ENNReal.ofReal η} = 0 := by
    refine le_antisymm (ge_of_tendsto hlim ?_) bot_le
    filter_upwards [hδl.eventually (gt_mem_nhds (show 0 < r₀ / 6 by positivity))] with j hj
    refine le_trans (measure_mono fun ω hω => ?_) (one (1 / ((j : ℝ) + 1)) (by positivity)
      ((div_le_one (by positivity)).2 (by linarith [(Nat.cast_nonneg j : (0 : ℝ) ≤ j)])) (by linarith))
    have h1 : ¬ ∀ i, c i ∈ Thin.inn A (c 0) n → M ω (Metric.closedBall (c i) (1 / ((j : ℝ) + 1))) ≤ ENNReal.ofReal η :=
      fun h => hω ⟨j, h⟩
    push Not at h1
    exact h1
  exact hz

end MoT.S03A5
