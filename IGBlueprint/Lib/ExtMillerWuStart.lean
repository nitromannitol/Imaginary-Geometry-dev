import IGBlueprint.Lib.ExtMillerWuFollow
import IGBlueprint.Lib.ExtMillerWuImg

/-!
# Miller–Wu, intersection dimension: a good restart has positive probability
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology ProbabilityTheory
open InteractingSLE InteractingSLE.MartChar.RealFlow
open QuantumZipper.RS (CPath canonBM)
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.ExtMillerWu

variable {κ ρ : ℝ} {nL : ℕ} {xL ρL : Fin nL → ℝ} {Ω : Type*} [mΩ : MeasurableSpace Ω]
  {P : Measure Ω} {𝓖 : Filtration ℝ≥0 mΩ} {W V : ℝ≥0 → Ω → ℝ} {VL : Fin nL → ℝ≥0 → Ω → ℝ}
  {B : ℝ≥0 → Ω → ℝ}

/-- The restart is at a zero of the right gap, with room on the left, before `x₀` is swallowed. -/
def StE (W V : ℝ≥0 → Ω → ℝ) (VL : Fin nL → ℝ≥0 → Ω → ℝ) (ε R : ℝ≥0) (δ₀ m a₁ x₀ x₁ : ℝ) : Set Ω :=
  ({ω | V (zt W V ε R ω) ω = W (zt W V ε R ω) ω} ∩ RegM W V ε R δ₀ x₀) ∩
    ({ω | regFlow (wr W ω) δ₀ x₁ (zt W V ε R ω) ≤ a₁} ∩
      {ω | ∀ i, m ≤ W (zt W V ε R ω) ω - VL i (zt W V ε R ω) ω})

theorem Lf.meas_zero (h : Lf κ ρ xL ρL P 𝓖 W V VL B) (ε R : ℝ≥0) :
    MeasurableSet[(h.zt_st ε R).measurableSpace] {ω | V (zt W V ε R ω) ω = W (zt W V ε R ω) ω} := by
  have m := ((meas_at (adapted_of_top (h.ev.2.2.2.1 0)) h.Vc (h.zt_st ε R)).sub
    (meas_at (adapted_of_top h.ev.2.1) h.Wc (h.zt_st ε R))) (measurableSet_singleton (0 : ℝ))
  convert m using 1
  ext ω
  simp [sub_eq_zero]

theorem Lf.meas_StE (h : Lf κ ρ xL ρL P 𝓖 W V VL B) (ε R : ℝ≥0) {δ₀ : ℝ} (hδ : 0 < δ₀) (m a₁ x₀ x₁ : ℝ) :
    MeasurableSet[(h.zt_st ε R).measurableSpace] (StE W V VL ε R δ₀ m a₁ x₀ x₁) := by
  refine ((h.meas_zero ε R).inter (h.meas_RegM ε R hδ x₀)).inter
    (((h.meas_pos ε R hδ x₁) measurableSet_Iic).inter ?_)
  have e : {ω | ∀ i, m ≤ W (zt W V ε R ω) ω - VL i (zt W V ε R ω) ω} =
      ⋂ i, (fun ω => W (zt W V ε R ω) ω - VL i (zt W V ε R ω) ω) ⁻¹' Ici m := by
    ext ω; simp
  rw [e]
  exact MeasurableSet.iInter fun i => ((meas_at (adapted_of_top h.ev.2.1) h.Wc (h.zt_st ε R)).sub
    (meas_at (adapted_of_top (h.ev.2.2.1 i)) (h.Lc i) (h.zt_st ε R))) measurableSet_Ici

/-- At a positive zero of the right gap there is room on the left. -/
theorem left_room {w v : ℝ≥0 → ℝ} {vL : Fin nL → ℝ≥0 → ℝ} {b : ℝ≥0 → ℝ} (hx : ∀ i, xL i ≤ 0)
    (hp : IsIntegratedSLEPath κ xL (fun _ : Fin 1 => (0 : ℝ)) ρL (fun _ : Fin 1 => ρ) w vL
      (fun _ t => v t) b ⊤) {s : ℝ≥0} (hs : 0 < s) (hz : v s = w s) (i : Fin nL) : vL i s < w s := by
  obtain ⟨-, -, -, -, -, -, -, hLle, hRle, -, -, hint, -, hLeq, hReq, -, hnull, -⟩ := hp
  have h1 : vL i s ≤ 0 := by
    rw [hLeq s ENNReal.coe_lt_top i]
    have : ∫ r in (0 : ℝ)..s, 2 / (vL i r.toNNReal - w r.toNNReal) ≤ 0 := by
      rw [← neg_nonneg, ← intervalIntegral.integral_neg]
      refine intervalIntegral.integral_nonneg s.coe_nonneg fun r _ => neg_nonneg.2 ?_
      exact div_nonpos_of_nonneg_of_nonpos zero_le_two
        (sub_nonpos.2 (hLle r.toNNReal ENNReal.coe_lt_top i))
    linarith [hx i]
  have h2 : 0 < v s := by
    have h3 := hReq s ENNReal.coe_lt_top 0
    simp only [zero_add] at h3
    rw [h3]
    have hs' : (0 : ℝ) < s := NNReal.coe_pos.2 hs
    have hi : IntervalIntegrable (fun r : ℝ => 2 / (v r.toNNReal - w r.toNNReal)) volume 0 s := by
      refine ((hint s ENNReal.coe_lt_top 0).const_mul (-2)).congr fun r _ => ?_
      show -2 * (w r.toNNReal - v r.toNNReal)⁻¹ = _
      rw [← neg_sub (v r.toNNReal), inv_neg, div_eq_mul_inv]; ring
    refine lt_of_le_of_ne (intervalIntegral.integral_nonneg hs'.le fun r _ =>
      div_nonneg zero_le_two (sub_nonneg.2 (hRle r.toNNReal ENNReal.coe_lt_top 0))) fun h0 => ?_
    have h4 := (intervalIntegral.integral_eq_zero_iff_of_le_of_nonneg_ae hs'.le
      (ae_of_all _ fun r => div_nonneg zero_le_two
        (sub_nonneg.2 (hRle r.toNNReal ENNReal.coe_lt_top 0))) hi).1 h0.symm
    have h5 : ∀ᵐ r ∂(volume : Measure ℝ), ¬ (0 ≤ r ∧ (r.toNNReal : ℝ≥0∞) < ⊤ ∧
        w r.toNNReal = v r.toNNReal) := measure_eq_zero_iff_ae_notMem.1 (hnull 0)
    have h6 : ∀ᵐ r ∂(volume.restrict (Ioc 0 (s : ℝ))), False := by
      filter_upwards [h4, ae_restrict_of_ae h5, ae_restrict_mem measurableSet_Ioc] with r h7 h8 h9
      have h10 : 2 / (v r.toNNReal - w r.toNNReal) = 0 := h7
      rcases div_eq_zero_iff.1 h10 with h11 | h11
      · norm_num at h11
      · exact h8 ⟨h9.1.le, ENNReal.coe_lt_top, (sub_eq_zero.1 h11).symm⟩
    have h7 : volume (Ioc (0 : ℝ) s) = 0 := by
      have := (ae_iff.1 h6)
      simpa using this
    rw [Real.volume_Ioc, sub_zero, ENNReal.ofReal_eq_zero] at h7
    exact absurd h7 (not_le.2 hs')
  linarith

theorem Lf.exists_start (h : Lf κ ρ xL ρL P 𝓖 W V VL B)
    (hea : ∀ᵐ ω ∂P, ∀ δ : ℝ, 0 < δ → ∃ t : ℝ≥0, 0 < t ∧ (t : ℝ) < δ ∧ V t ω = W t ω)
    {x₀ x₁ : ℝ} (hx : 0 < x₀) (h01 : x₀ ≤ x₁) :
    ∃ (ε R : ℝ≥0) (δ₀ m a₁ : ℝ), 0 < δ₀ ∧ 0 < m ∧ 0 < a₁ ∧ P (StE W V VL ε R δ₀ m a₁ x₀ x₁) ≠ 0 := by
  by_contra hcon
  push Not at hcon
  have hPp : IsProbabilityMeasure P := h.ev.1.isProbabilityMeasure'
  have hnull : ∀ᵐ ω ∂P, ∀ (p : ℕ) (n : ℕ), ω ∉ StE W V VL (1 / ((p : ℝ≥0) + 1)) 1 (1 / ((n : ℝ) + 1))
      (1 / ((n : ℝ) + 1)) ((n : ℝ) + 1) x₀ x₁ := by
    refine ae_all_iff.2 fun p => ae_all_iff.2 fun n => measure_eq_zero_iff_ae_notMem.1
      (hcon _ _ _ _ _ (by positivity) (by positivity) (by positivity))
  have : ∀ᵐ ω ∂P, False := by
    filter_upwards [hnull, hea, h.ev.2.2.2.2, h.w0] with ω h1 h2 hp hw0
    -- the point `x₀` is alive for a while
    have hwc := h.wrc ω
    have hw0' : wr W ω 0 = 0 := by simp [wr, hw0]
    obtain ⟨t₀, ht₀, hal⟩ : ∃ t₀ : ℝ, 0 < t₀ ∧ Alive (wr W ω) x₀ t₀ := by
      have : ∀ᶠ s in 𝓝 (0 : ℝ), wr W ω s < x₀ :=
        (hwc.tendsto 0).eventually_lt_const (by rw [hw0']; exact hx)
      obtain ⟨t₀, ht₀, hb⟩ := Metric.eventually_nhds_iff.1 this
      refine ⟨t₀ / 2, by positivity, alive_of_forall_lt hwc (by positivity) fun s hs => hb ?_⟩
      rw [Real.dist_eq, sub_zero, abs_of_nonneg hs.1]
      linarith [hs.2]
    obtain ⟨s, hs0, hst, hz⟩ := h2 (min t₀ 1) (lt_min ht₀ one_pos)
    obtain ⟨n₀, hn₀⟩ := exists_nat_one_div_lt (NNReal.coe_pos.2 hs0)
    set p : ℝ≥0 := 1 / ((n₀ : ℝ≥0) + 1) with hpd
    have hp0 : 0 < p := by positivity
    have hps : p < s := by
      rw [← NNReal.coe_lt_coe, hpd]; push_cast; exact hn₀
    set σ := zt W V p 1 ω with hσ
    have hσs : σ ≤ s := h.zt_le hps.le hz
    have hs1 : s ≤ p + 1 := by
      have : (s : ℝ) ≤ 1 := hst.le.trans (min_le_right _ _)
      exact (NNReal.coe_le_coe.1 (by simpa using this)).trans le_add_self
    have hσz : V σ ω = W σ ω := h.zt_zero hps.le hs1 hz
    have hσ0 : 0 < σ := hp0.trans_le (le_zt W V _ _ ω)
    have hσt : (σ : ℝ) ≤ t₀ := (NNReal.coe_le_coe.2 hσs).trans (hst.le.trans (min_le_left _ _))
    obtain ⟨η, hη, hreg⟩ := exists_reg hwc (hal.mono hσt) σ.coe_nonneg
    have hroom := fun i => left_room h.xn hp hσ0 hσz i
    obtain ⟨m, hm, hmi⟩ : ∃ m : ℝ, 0 < m ∧ ∀ i, m ≤ W σ ω - VL i σ ω := by
      rcases isEmpty_or_nonempty (Fin nL) with he | hne
      · exact ⟨1, one_pos, fun i => he.elim i⟩
      · obtain ⟨i₀, hi₀⟩ := Finite.exists_min fun i => W σ ω - VL i σ ω
        exact ⟨_, sub_pos.2 (hroom i₀), hi₀⟩
    set C := cflow (wr W ω) x₁ σ with hC
    obtain ⟨n₁, hn₁⟩ := exists_nat_one_div_lt (lt_min hη hm)
    obtain ⟨n₂, hn₂⟩ := exists_nat_ge C
    set n := max n₁ n₂
    have hδ : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    have hδ' : 1 / ((n : ℝ) + 1) ≤ 1 / ((n₁ : ℝ) + 1) := Nat.one_div_le_one_div (le_max_left _ _)
    have hδη : 1 / ((n : ℝ) + 1) < η := hδ'.trans_lt (hn₁.trans_le (min_le_left _ _))
    have hδm : 1 / ((n : ℝ) + 1) < m := hδ'.trans_lt (hn₁.trans_le (min_le_right _ _))
    have hreg' := hreg.of_le hwc hη hδ hδη.le
    have hσm : (σ : ℝ) ∈ Icc (0 : ℝ) σ := ⟨σ.coe_nonneg, le_rfl⟩
    refine h1 n₀ n ⟨⟨hσz, h.mem_of_reg hδ hw0 fun r hr => ?_⟩, ?_, fun i => hδm.le.trans (hmi i)⟩
    · rw [← cflow_eq_regFlow hwc hδ hreg' hr, cflow_eq_regFlow hwc hη hreg hr]
      exact hδη.trans_le (hreg r hr)
    · show regFlow (wr W ω) (1 / ((n : ℝ) + 1)) x₁ σ ≤ (n : ℝ) + 1
      rw [← cflow_eq_regFlow hwc hδ (hreg'.up hwc hδ h01) hσm]
      have : (n₂ : ℝ) ≤ n := Nat.cast_le.2 (le_max_right _ _)
      linarith
  obtain ⟨_, h'⟩ := this.exists
  exact h'

end IGBlueprint.Lib.ExtMillerWu
