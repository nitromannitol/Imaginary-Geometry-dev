import MoT.S04B3BA

/-!
# B3b, part H: a measure on excursions is determined by what is seen from small levels

`μ`, `ν` are carried by `D`. If for each level `r = 1/(k+1)` the images of `μ` and `ν`, restricted to the paths which reach `r`, under `sh1 r` are proportional,
then `μ = C • ν` with one constant `C`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal BoundedContinuousFunction

namespace MoT.S04B3B

abbrev EE : Type := HalfPath × ℝ≥0

/-- The excursions which exceed `s`. -/
def OO (s : ℝ) : Set EE := Prod.fst ⁻¹' Ov s

theorem isOpen_OO (s : ℝ) : IsOpen (OO s) := (isOpen_Ov s).preimage continuous_fst

/-- What a test function sees from the level `r`. -/
def tst (s : ℝ) (g : EE → ℝ≥0∞) (r : ℝ) (q : EE) : ℝ≥0∞ :=
  (Prod.fst ⁻¹' Hit r : Set EE).indicator (fun q => (Ov s).indicator (fun e => g (e, Lev.hitZero e)) (sh1 r q.1)) q

theorem measurable_g' {s : ℝ} {g : EE → ℝ≥0∞} (hg : Measurable g) : Measurable ((Ov s).indicator fun e : HalfPath => g (e, Lev.hitZero e)) :=
  (hg.comp (measurable_id.prodMk S04L2.measurable_hitZero)).indicator (isOpen_Ov s).measurableSet

theorem lintegral_tst {s : ℝ} {g : EE → ℝ≥0∞} (hg : Measurable g) (r : ℝ) (μ : Measure EE) :
    ∫⁻ q, tst s g r q ∂μ = ∫⁻ e, (Ov s).indicator (fun e : HalfPath => g (e, Lev.hitZero e)) e ∂(μ.restrict (Prod.fst ⁻¹' Hit r)).map fun q => sh1 r q.1 := by
  have hm : Measurable fun q : EE => sh1 r q.1 := (measurable_sh1 r).comp measurable_fst
  rw [lintegral_map (measurable_g' hg) hm]
  exact lintegral_indicator (measurable_fst (measurableSet_hit r)) _

theorem tst_zero {s : ℝ} {g : EE → ℝ≥0∞} {r : ℝ} {q : EE} (h : sh1 r q.1 ∉ Ov s) : tst s g r q = 0 := by
  by_cases h5 : q ∈ (Prod.fst ⁻¹' Hit r : Set EE)
  · rw [tst, indicator_of_mem h5, indicator_of_notMem h]
  · rw [tst, indicator_of_notMem h5]

/-- **The limit `r ↓ 0`.** -/
theorem tendsto_tst {μ : Measure EE} (hD : ∀ᵐ q ∂μ, q ∈ D) {s : ℝ} (hs : 0 < s) (hf : μ (OO s) ≠ ⊤) (g : EE →ᵇ ℝ≥0) :
    Tendsto (fun k => ∫⁻ q, tst s (fun q => g q) (lv k) q ∂μ) atTop (𝓝 (∫⁻ q in OO s, g q ∂μ)) := by
  obtain ⟨K, hK⟩ : ∃ K : ℝ≥0, ∀ q, g q ≤ K := ⟨nndist 0 g, fun q => g.apply_le_nndist_zero q⟩
  have hgm : Measurable fun q : EE => (g q : ℝ≥0∞) := g.continuous.measurable.coe_nnreal_ennreal
  have hO : MeasurableSet (OO s) := (isOpen_OO s).measurableSet
  rw [← lintegral_indicator hO]
  refine tendsto_lintegral_of_dominated_convergence ((OO s).indicator fun _ => (K : ℝ≥0∞)) (fun k => ?_) (fun k => ?_) ?_ ?_
  · exact ((measurable_g' hgm).comp ((measurable_sh1 _).comp measurable_fst)).indicator (measurable_fst (measurableSet_hit _))
  · refine Eventually.of_forall fun q => ?_
    by_cases h1 : sh1 (lv k) q.1 ∈ Ov s
    · have h2 : q ∈ OO s := by
        obtain ⟨u, hu⟩ := h1
        obtain ⟨u', hu'⟩ := sh1_val (lv k) q.1 u
        exact ⟨u', hu' ▸ hu⟩
      rw [indicator_of_mem h2]
      by_cases h5 : q ∈ (Prod.fst ⁻¹' Hit (lv k) : Set EE)
      · rw [tst, indicator_of_mem h5, indicator_of_mem h1]
        exact ENNReal.coe_le_coe.2 (hK _)
      · rw [tst, indicator_of_notMem h5]; exact zero_le
    · rw [tst_zero h1]; exact zero_le
  · rw [lintegral_indicator hO, setLIntegral_const]
    exact ENNReal.mul_ne_top ENNReal.coe_ne_top hf
  · filter_upwards [hD] with q hq
    obtain ⟨⟨h0, -⟩, hlim⟩ := hq
    have h0 : q.1 0 = 0 := h0
    have hlim : Tendsto (fun k => Q (lv k) q.1) atTop (𝓝 q) := hlim
    by_cases h1 : q ∈ OO s
    · rw [indicator_of_mem h1]
      have h2 : Tendsto (fun k => ((g (Q (lv k) q.1) : ℝ≥0) : ℝ≥0∞)) atTop (𝓝 (g q)) :=
        (ENNReal.continuous_coe.tendsto _).comp ((g.continuous.tendsto q).comp hlim)
      refine h2.congr' ?_
      filter_upwards [hlim.eventually ((isOpen_OO s).mem_nhds h1), tendsto_lv.eventually (gt_mem_nhds hs)] with k h3 h4
      have h5 : q ∈ (Prod.fst ⁻¹' Hit (lv k) : Set EE) := Ov_hit (lv_pos k) h4.le h0 h1
      have h6 : sh1 (lv k) q.1 ∈ Ov s := h3
      rw [tst, indicator_of_mem h5, indicator_of_mem h6]; rfl
    · rw [indicator_of_notMem h1]
      refine tendsto_const_nhds.congr fun k => ?_
      have h6 : sh1 (lv k) q.1 ∉ Ov s := fun ⟨u, hu⟩ => by
        obtain ⟨u', hu'⟩ := sh1_val (lv k) q.1 u
        exact h1 ⟨u', hu' ▸ hu⟩
      exact (tst_zero h6).symm

/-- **Uniqueness up to a constant.** -/
theorem eq_smul {μ ν : Measure EE} (hμ : ∀ᵐ q ∂μ, q ∈ D) (hν : ∀ᵐ q ∂ν, q ∈ D) (fμ : ∀ s, 0 < s → μ (OO s) ≠ ⊤) (fν : ∀ s, 0 < s → ν (OO s) ≠ ⊤)
    (pν : ∀ s, 0 < s → ν (OO s) ≠ 0) (a : ℕ → ℝ≥0∞)
    (h : ∀ k, (μ.restrict (Prod.fst ⁻¹' Hit (lv k))).map (fun q => sh1 (lv k) q.1) =
      a k • (ν.restrict (Prod.fst ⁻¹' Hit (lv k))).map fun q => sh1 (lv k) q.1) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ μ = C • ν := by
  have hk : ∀ (s : ℝ) (g : EE →ᵇ ℝ≥0) k, ∫⁻ q, tst s (fun q => g q) (lv k) q ∂μ = a k * ∫⁻ q, tst s (fun q => g q) (lv k) q ∂ν := fun s g k => by
    have hgm : Measurable fun q : EE => (g q : ℝ≥0∞) := g.continuous.measurable.coe_nnreal_ennreal
    rw [lintegral_tst hgm, lintegral_tst hgm, h, lintegral_smul_measure, smul_eq_mul]
  have hone : ∀ s, 0 < s → ∀ (κ : Measure EE), ∫⁻ q in OO s, ((1 : EE →ᵇ ℝ≥0) q : ℝ≥0∞) ∂κ = κ (OO s) := fun s _ κ => by simp
  set C := μ (OO 1) / ν (OO 1) with hC
  have hCt : C ≠ ⊤ := ENNReal.div_ne_top (fμ 1 one_pos) (pν 1 one_pos)
  have ha : Tendsto a atTop (𝓝 C) := by
    have h1 := tendsto_tst hμ one_pos (fμ 1 one_pos) 1
    have h2 := tendsto_tst hν one_pos (fν 1 one_pos) 1
    rw [hone 1 one_pos] at h1 h2
    have h3 := ENNReal.Tendsto.div h1 (Or.inr (pν 1 one_pos)) h2 (Or.inl (fν 1 one_pos))
    refine h3.congr' ?_
    filter_upwards [h2.eventually_ne (pν 1 one_pos), h2.eventually_ne (fν 1 one_pos)] with k h4 h5
    rw [hk, ENNReal.mul_div_cancel_right h4 h5]
  refine ⟨C, hCt, ?_⟩
  have hres : ∀ k, μ.restrict (OO (lv k)) = (C • ν).restrict (OO (lv k)) := fun k => by
    have hs := lv_pos k
    have f1 : IsFiniteMeasure (μ.restrict (OO (lv k))) := ⟨by rw [Measure.restrict_apply_univ]; exact lt_top_iff_ne_top.2 (fμ _ hs)⟩
    refine ext_of_forall_lintegral_eq_of_IsFiniteMeasure fun g => ?_
    have h1 := tendsto_tst hμ hs (fμ _ hs) g
    have h2 := tendsto_tst hν hs (fν _ hs) g
    have h4 : ∫⁻ q in OO (lv k), g q ∂ν ≠ ⊤ := by
      refine ((setLIntegral_mono measurable_const fun q _ => ENNReal.coe_le_coe.2 (g.apply_le_nndist_zero q)).trans_lt ?_).ne
      rw [setLIntegral_const]
      exact ENNReal.mul_lt_top ENNReal.coe_lt_top (lt_top_iff_ne_top.2 (fν _ hs))
    have h3 := ENNReal.Tendsto.mul ha (Or.inr h4) h2 (Or.inr hCt)
    simp only [hk] at h1
    rw [Measure.restrict_smul, lintegral_smul_measure, smul_eq_mul]
    exact tendsto_nhds_unique h1 h3
  have hU : ∀ κ : Measure EE, (∀ᵐ q ∂κ, q ∈ D) → κ.restrict (⋃ k, OO (lv k)) = κ := fun κ hκ => by
    refine Measure.restrict_eq_self_of_ae_mem ?_
    filter_upwards [hκ] with q hq
    obtain ⟨⟨-, u, hu⟩, -⟩ := hq
    obtain ⟨k, hk⟩ := (tendsto_lv.eventually (gt_mem_nhds hu)).exists
    exact mem_iUnion.2 ⟨k, u, hk⟩
  rw [← hU μ hμ, ← hU (C • ν) (Measure.ae_smul_measure hν C)]
  exact Measure.restrict_iUnion_congr.2 hres

end MoT.S04B3B
