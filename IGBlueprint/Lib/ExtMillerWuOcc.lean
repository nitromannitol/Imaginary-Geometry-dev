import IGBlueprint.Lib.ExtMillerWuEqv
import IGBlueprint.Lib.ExtMillerWuWien
import IGBlueprint.Lib.ExtBeffaraIndep
import InteractingSLE.Spec.Supplement.AbsMergeFixed

/-!
# Miller–Wu, intersection dimension: windows occur along the driver with positive probability
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Topology
open QuantumZipper QuantumZipper.RS InteractingSLE InteractingSLE.Dimension
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.ExtMillerWu

/-- The driver after time `q`. -/
def drA (w : ℝ≥0 → ℝ) (q : ℝ≥0) (t : ℝ) : ℝ := w (q + t.toNNReal) - w q

theorem drA_cont {w : ℝ≥0 → ℝ} (hw : Continuous w) (q : ℝ≥0) : Continuous (drA w q) :=
  (hw.comp (continuous_const.add continuous_real_toNNReal)).sub continuous_const

theorem drA_zero (w : ℝ≥0 → ℝ) (q : ℝ≥0) : drA w q 0 = 0 := by simp [drA]

/-- The canonical process, started at zero. -/
def cB (t : ℝ≥0) (f : CPath) : ℝ := f.1 t - f.1 0

theorem gb_cB {μ : Measure CPath} (hμ : IsBrownianReal canonBM μ) : Gb μ cB := by
  have h0 : ∀ᵐ f ∂μ, canonBM 0 f = 0 := hμ.toIsPreBrownianReal.eval_zero_ae_eq_zero
  refine ⟨hμ.toIsPreBrownianReal.congr fun t => h0.mono fun f hf => ?_, fun f => f.2.sub continuous_const,
    fun t => (measurable_canonBM t).sub (measurable_canonBM 0), fun f => sub_self _⟩
  show f.1 t = f.1 t - f.1 0
  have : f.1 0 = 0 := hf
  rw [this, sub_zero]

section
variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ} {ζ : Ω → ℝ≥0∞}

/-- The process killed at the lifetime. -/
def kl (ζ : Ω → ℝ≥0∞) (X : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) : Ω → ℝ := {ω | (t : ℝ≥0∞) < ζ ω}.indicator (X t)

theorem kl_of {X : ℝ≥0 → Ω → ℝ} {t : ℝ≥0} {ω : Ω} (h : (t : ℝ≥0∞) < ζ ω) : kl ζ X t ω = X t ω :=
  indicator_of_mem (s := {ω | (t : ℝ≥0∞) < ζ ω}) h _

theorem meas_kl {X : ℝ≥0 → Ω → ℝ} (h : AdaptedBefore 𝓕 ζ X) (t : ℝ≥0) : Measurable[𝓕 t] (kl ζ X t) := by
  intro A hA
  have h1 : MeasurableSet[𝓕 t] {ω | (t : ℝ≥0∞) < ζ ω} := by simpa using h t univ MeasurableSet.univ
  have e : kl ζ X t ⁻¹' A = {ω | (t : ℝ≥0∞) < ζ ω ∧ X t ω ∈ A} ∪ ({ω | (t : ℝ≥0∞) < ζ ω}ᶜ ∩ {_ω | (0 : ℝ) ∈ A}) := by
    ext ω
    by_cases hω : (t : ℝ≥0∞) < ζ ω <;> simp [kl, indicator, hω]
  rw [e]
  exact (h t A hA).union (h1.compl.inter (MeasurableSet.const _))

variable {κ r : ℝ} {nL nR : ℕ} {xL : Fin nL → ℝ} {xR : Fin nR → ℝ} {ρL : Fin nL → ℝ} {ρR : Fin nR → ℝ}
  {W : ℝ≥0 → Ω → ℝ} {VL : Fin nL → ℝ≥0 → Ω → ℝ} {VR : Fin nR → ℝ≥0 → Ω → ℝ} {B : ℝ≥0 → Ω → ℝ}

theorem win_occurs [IsProbabilityMeasure P] (hκ : 0 < κ) (hκ4 : κ < 4) (hr0 : 0 ≤ r) (hr : r < 1 / 2)
    (hag : gg κ r < rsLam κ r) {α η : ℝ} (hα : 0 ≤ α) (hη : 0 ≤ η) (hs : rsLam κ r - gg κ r + α + η < 1)
    (hF : IsOrderedForceWord xL xR) (hE : IsIntegratedSLEEvolution κ xL xR ρL ρR P 𝓕 W VL VR B ζ)
    (hζ : ∀ᵐ ω ∂P, ζ ω = ⊤) :
    ∃ (T : ℝ≥0) (c₀ L₀ b R : ℝ), 0 < T ∧ 0 < c₀ ∧ 0 < L₀ ∧ 0 < b ∧
      ¬ ∀ᵐ ω ∂P, ¬ ∃ s : ℝ≥0, 0 < s ∧ ∃ᶠ n : ℕ in atTop,
        Win (fun z => fwdMapInv (drA (W · ω) 1) (s ^ 2 * T) (s * z) / s) α η
          (rsLam κ r) 4 5 c₀ L₀ b R (1 / ((n : ℝ) + 1)) := by
  -- a positive gap at time one
  have hgap : ∀ᵐ ω ∂P, ∃ n : ℕ, GapsGE (2 / ((n : ℝ) + 1)) (kl ζ W 1 ω) (fun i => kl ζ (VL i) 1 ω) fun i => kl ζ (VR i) 1 ω := by
    filter_upwards [Theorem14.AbsMerge.ae_forall_ne_of_isIntegratedSLEEvolution hκ hF hE one_pos, hζ] with ω h1 h2
    have h3 : ((1 : ℝ≥0) : ℝ≥0∞) < ζ ω := by rw [h2]; exact ENNReal.coe_lt_top
    obtain ⟨g1, g2⟩ := h1 h3
    have h0 : Tendsto (fun n : ℕ => 2 / ((n : ℝ) + 1)) atTop (𝓝 0) := by
      have := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul 2
      simpa [div_eq_mul_inv] using this
    have e : ∀ X : ℝ≥0 → Ω → ℝ, kl ζ X 1 ω = X 1 ω := fun X => kl_of h3
    simp only [GapsGE, e]
    exact (((Filter.eventually_all.2 fun i => h0.eventually (ge_mem_nhds (abs_pos.2 (sub_ne_zero.2 (g1 i))))).and
      (Filter.eventually_all.2 fun i => h0.eventually (ge_mem_nhds (abs_pos.2 (sub_ne_zero.2 (g2 i))))))).exists
  set E : ℕ → Set Ω := fun n => {ω | GapsGE (2 / ((n : ℝ) + 1)) (kl ζ W 1 ω) (fun i => kl ζ (VL i) 1 ω)
    fun i => kl ζ (VR i) 1 ω} with hEd
  have hEm : ∀ n, MeasurableSet[𝓕 1] (E n) := fun n => by
    have hd : ∀ X, AdaptedBefore 𝓕 ζ X → MeasurableSet[𝓕 1] {ω | 2 / ((n : ℝ) + 1) ≤ |kl ζ W 1 ω - kl ζ X 1 ω|} :=
      fun X hX => (continuous_abs.measurable.comp ((meas_kl hE.2.1 1).sub (meas_kl hX 1))) measurableSet_Ici
    have e : E n = (⋂ i, {ω | 2 / ((n : ℝ) + 1) ≤ |kl ζ W 1 ω - kl ζ (VL i) 1 ω|}) ∩
        ⋂ i, {ω | 2 / ((n : ℝ) + 1) ≤ |kl ζ W 1 ω - kl ζ (VR i) 1 ω|} := by
      ext ω; simp [hEd, GapsGE]
    rw [e]
    exact (MeasurableSet.iInter fun i => hd _ (hE.2.2.1 i)).inter (MeasurableSet.iInter fun i => hd _ (hE.2.2.2.1 i))
  obtain ⟨n, hn⟩ : ∃ n, P (E n) ≠ 0 := by
    by_contra hc
    push Not at hc
    have h1 : ∀ᵐ ω ∂P, ∀ n, ω ∉ E n := ae_all_iff.2 fun n => measure_eq_zero_iff_ae_notMem.1 (hc n)
    obtain ⟨ω, h2, n, h3⟩ := (h1.and hgap).exists
    exact h2 n h3
  set δ : ℝ := 1 / ((n : ℝ) + 1) with hδd
  have hδ : 0 < δ := by positivity
  obtain ⟨Q, X, hQ, hPQ, hQP, hXm, hXb, hX0, hind, hid⟩ := loc_equiv hκ hE 1 1 hδ
  have hμp : IsProbabilityMeasure (Q.map X) := (Measure.isProbabilityMeasure_map_iff hXm.aemeasurable).2 hQ
  obtain ⟨T, c₀, L₀, b, R, p, hT, hc₀, hL₀, hb, hp, hw⟩ := win_fwd (P := Q.map X) hκ hκ4 hr0 hr hag hα hη hs
  refine ⟨T, c₀, L₀, b, R, hT, hc₀, hL₀, hb, fun hcon => ?_⟩
  have hsk : ∀ k : ℕ, (0 : ℝ≥0) < 1 / ((k : ℝ≥0) + 1) := fun k => by positivity
  choose A hAm hAp hA using fun k : ℕ => hw cB (gb_cB hXb) (1 / ((k : ℝ≥0) + 1)) (hsk k)
  have hq : Q (E n) ≠ 0 := fun h => hn (hPQ h)
  have h1 := le_limsup_measure (P := Q) (A := fun k => E n ∩ X ⁻¹' A k)
    (fun k => ((𝓕.le 1) _ (hEm n)).inter (hXm (hAm k))) (p := Q (E n) * ENNReal.ofReal p)
    (Eventually.of_forall fun k => by rw [hind _ (hEm n) _ (hAm k)]; gcongr; exact hAp k)
  have h2 : Q (limsup (fun k => E n ∩ X ⁻¹' A k) atTop) ≠ 0 := fun h => by
    rw [h, nonpos_iff_eq_zero, mul_eq_zero, ENNReal.ofReal_eq_zero] at h1
    exact h1.elim hq (not_le.2 hp)
  have h3 : ∀ᵐ ω ∂Q, ω ∉ limsup (fun k => E n ∩ X ⁻¹' A k) atTop := by
    filter_upwards [hQP.ae_le hcon, hQP.ae_le hid, hQP.ae_le hζ, hQP.ae_le hE.2.2.2.2] with ω g1 g2 g3 g4 g5
    rw [mem_limsup_iff_frequently_mem] at g5
    have hu : {t : ℝ≥0 | (t : ℝ≥0∞) < ζ ω} = univ := by ext t; simp [g3]
    have hWc : Continuous (W · ω) := by
      have := g4.2.2.2.1; rwa [hu, continuousOn_univ] at this
    have h1ζ : ((1 : ℝ≥0) : ℝ≥0∞) < ζ ω := by rw [g3]; exact ENNReal.coe_lt_top
    obtain ⟨ε, hε, hεg⟩ := exists_gap_half_lt (w := (W · ω)) (vL := fun i t => VL i t ω) (vR := fun i t => VR i t ω)
      g4.2.2.2.1 g4.2.2.2.2.1 g4.2.2.2.2.2.1 h1ζ
    have hlim : Tendsto (fun k : ℕ => (((1 / ((k : ℝ≥0) + 1)) ^ 2 * T : ℝ≥0) : ℝ)) atTop (𝓝 0) := by
      have := ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).pow 2).mul_const (T : ℝ)
      simpa using this
    obtain ⟨k, ⟨hkE, hkA⟩, hk1, hk2⟩ := (g5.and_eventually ((hlim.eventually_lt_const hε).and
      (hlim.eventually_lt_const one_pos))).exists
    refine g1 ⟨1 / ((k : ℝ≥0) + 1), hsk k, (hA k _ hkA).mono fun j hj => hj.congr fun z hz => ?_⟩
    set s : ℝ≥0 := 1 / ((k : ℝ≥0) + 1) with hsd
    have hs0 : (0 : ℝ) < s := NNReal.coe_pos.2 (hsk k)
    congr 1
    refine ExtBeffara.fwdMapInv_congr ((gb_cB hXb).dc κ _) ((gb_cB hXb).d0 κ _) (drA_cont hWc 1) (drA_zero _ _)
      (by positivity) (fun t ht => ?_) ?_
    · have ht0 : (t.toNNReal : ℝ) = t := Real.coe_toNNReal _ ht.1
      have hts : t ≤ ((s ^ 2 * T : ℝ≥0) : ℝ) := by push_cast; exact ht.2
      have h5 := g2 t.toNNReal (NNReal.coe_le_coe.1 (by rw [ht0]; exact hts.trans hk2.le))
        (by rw [g3]; exact ENNReal.coe_lt_top) fun u hu1 hu2 => ?_
      · show √κ * ((X ω).1 t.toNNReal - (X ω).1 0) = W (1 + t.toNNReal) ω - W 1 ω
        rw [h5, hX0, sub_zero]
      · have hd : dist u 1 < ε := by
          have a1 : (1 : ℝ) ≤ u := by exact_mod_cast hu1
          have a2 : (u : ℝ) ≤ 1 + t := by rw [← ht0]; exact_mod_cast hu2
          rw [NNReal.dist_eq, NNReal.coe_one, abs_of_nonneg (by linarith)]
          linarith
        obtain ⟨G1, G2⟩ := hεg u hd
        have e : ∀ Y : ℝ≥0 → Ω → ℝ, kl ζ Y 1 ω = Y 1 ω := fun Y => kl_of h1ζ
        obtain ⟨E1, E2⟩ := hkE
        simp only [e] at E1 E2
        have hδ2 : 2 / ((n : ℝ) + 1) = 2 * δ := by rw [hδd]; ring
        rw [hδ2] at E1 E2
        have key : ∀ a c : ℝ, 2 * δ ≤ |a| → (|a| / 2 < |c| ∨ a = 0) → δ ≤ |c| := fun a c h1 h2 => by
          rcases h2 with h2 | h2
          · linarith
          · rw [h2, abs_zero] at h1; linarith
        exact ⟨fun i => key _ _ (E1 i) ((G1 i).imp_right sub_eq_zero.2), fun i => key _ _ (E2 i)
          ((G2 i).imp_right sub_eq_zero.2)⟩
    · show 0 < ((s : ℂ) * z).im
      rw [show ((s : ℝ≥0) : ℂ) = (((s : ℝ≥0) : ℝ) : ℂ) from rfl, Complex.im_ofReal_mul]
      exact mul_pos hs0 hz
  exact h2 (measure_eq_zero_iff_ae_notMem.2 h3)

end

end IGBlueprint.Lib.ExtMillerWu
