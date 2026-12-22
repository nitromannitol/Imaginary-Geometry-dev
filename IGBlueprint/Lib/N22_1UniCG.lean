import IGBlueprint.Lib.N22_1UniGeo
import IGBlueprint.Lib.N22_1FinCG

/-!
# Node 22.1, uniqueness of the lift: second moments of conditional means

* `cg_weight`: the second moment of a conditionally Gaussian variable against a weight.
* `cg_second`: if `Y - N` and `X - m` are conditionally Gaussian with bounded variances, `N` is
  bounded and `X` is square integrable where `Y` is bounded, then `X` is square integrable.
* `green_bdd`: the Green form of a test off the stopped trace is bounded between two times.
* `char_center`: the characters of the centred field given the stopped record.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology TopologicalSpace
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N22_1Uni

open IGBlueprint LQGMetric LQGMetric.MarkovZB IGBlueprint.Lib.N21_3 IGBlueprint.Lib.N21_3Fin
  IGBlueprint.Lib.N22_1Fin

section Abstract

variable {Ω : Type} {G : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
  [IsProbabilityMeasure P]

theorem cg_weight (hG : G ≤ mΩ) {Y v : Ω → ℝ} (h : CG P G Y v) {f : Ω → ℝ≥0∞}
    (hf : Measurable[G] f) :
    ∫⁻ ω, f ω * ENNReal.ofReal (Y ω ^ 2) ∂P ≤ ∫⁻ ω, f ω * ENNReal.ofReal (v ω) ∂P := by
  have hY : AEMeasurable (fun ω => ENNReal.ofReal (Y ω ^ 2)) P := (h.meas.pow_const 2).ennreal_ofReal
  have hv : AEMeasurable (fun ω => ENNReal.ofReal (v ω)) P := (h.vm' hG).ennreal_ofReal
  have hf' : Measurable f := hf.mono hG le_rfl
  have key : (P.withDensity fun ω => ENNReal.ofReal (Y ω ^ 2)).trim hG ≤
      (P.withDensity fun ω => ENNReal.ofReal (v ω)).trim hG := by
    refine Measure.le_iff.2 fun S hS => ?_
    rw [trim_measurableSet_eq hG hS, trim_measurableSet_eq hG hS, withDensity_apply _ (hG S hS),
      withDensity_apply _ (hG S hS)]
    exact h.moment hG hS
  have h1 := lintegral_mono' key (le_refl f)
  rw [lintegral_trim hG hf, lintegral_trim hG hf,
    lintegral_withDensity_eq_lintegral_mul₀ hY hf'.aemeasurable,
    lintegral_withDensity_eq_lintegral_mul₀ hv hf'.aemeasurable] at h1
  simpa only [Pi.mul_apply, mul_comm] using h1

theorem cg_bdd (hG : G ≤ mΩ) {Y v : Ω → ℝ} (h : CG P G Y v) {C : ℝ} (hv : ∀ᵐ ω ∂P, v ω ≤ C) :
    ∫⁻ ω, ENNReal.ofReal (Y ω ^ 2) ∂P ≤ ENNReal.ofReal C := by
  have h1 := h.moment hG MeasurableSet.univ
  rw [setLIntegral_univ, setLIntegral_univ] at h1
  refine h1.trans ((lintegral_mono_ae (hv.mono fun ω hω => ENNReal.ofReal_le_ofReal hω)).trans ?_)
  rw [lintegral_const, measure_univ, mul_one]

theorem sq_split (a b : ℝ) :
    ENNReal.ofReal (a ^ 2) ≤ 2 * ENNReal.ofReal (b ^ 2) + 2 * ENNReal.ofReal ((a - b) ^ 2) := by
  rw [← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul (by norm_num),
    ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_add (by positivity) (by positivity)]
  exact ENNReal.ofReal_le_ofReal (by nlinarith [sq_nonneg (a - 2 * b)])

/-- **Square integrability from a bounded centre.** -/
theorem cg_second (hG : G ≤ mΩ) {Y N X m v1 v0 : Ω → ℝ} (h1 : CG P G (fun ω => Y ω - N ω) v1)
    (h0 : CG P G (fun ω => X ω - m ω) v0) (hm : Measurable[G] m) {C R : ℝ} (hC : 0 ≤ C)
    (hv1 : ∀ᵐ ω ∂P, v1 ω ≤ C) (hv0 : ∀ᵐ ω ∂P, v0 ω ≤ C) (hN : ∀ᵐ ω ∂P, |N ω| ≤ R)
    (hYm : Measurable Y) (hNm : Measurable N) (hXm : Measurable X)
    (hX : ∀ K, ∫⁻ ω in {ω | |Y ω| ≤ K}, ENNReal.ofReal (X ω ^ 2) ∂P < ⊤) :
    ∫⁻ ω, ENNReal.ofReal (X ω ^ 2) ∂P < ⊤ := by
  have hm' : Measurable m := hm.mono hG le_rfl
  set L := √(2 * C + 1) with hL
  have hL2 : L ^ 2 = 2 * C + 1 := Real.sq_sqrt (by positivity)
  have hL0 : 0 ≤ L := Real.sqrt_nonneg _
  set J : ℝ≥0∞ := 2 * ∫⁻ ω in {ω | |Y ω| ≤ R + L}, ENNReal.ofReal (X ω ^ 2) ∂P +
    2 * ENNReal.ofReal C with hJ
  have hJt : J < ⊤ := ENNReal.add_lt_top.2 ⟨ENNReal.mul_lt_top ENNReal.ofNat_lt_top (hX _),
    ENNReal.mul_lt_top ENNReal.ofNat_lt_top ENNReal.ofReal_lt_top⟩
  have hXm2 := cg_bdd hG h0 hv0
  have hX2 : Measurable fun ω => ENNReal.ofReal (X ω ^ 2) := (hXm.pow_const 2).ennreal_ofReal
  have hD2 : Measurable fun ω => ENNReal.ofReal ((X ω - m ω) ^ 2) :=
    ((hXm.sub hm').pow_const 2).ennreal_ofReal
  have hE : MeasurableSet {ω | |Y ω - N ω| ≤ L} :=
    measurableSet_le (hYm.sub hNm).abs measurable_const
  have hE' : MeasurableSet {ω | |Y ω| ≤ R + L} := measurableSet_le hYm.abs measurable_const
  -- the part of the square of `m` where the centre is close
  have hclose : ∫⁻ ω in {ω | |Y ω - N ω| ≤ L}, ENNReal.ofReal (m ω ^ 2) ∂P ≤ J := by
    have e1 : ∀ᵐ ω ∂P, ω ∈ {ω | |Y ω - N ω| ≤ L} → ω ∈ {ω | |Y ω| ≤ R + L} := by
      filter_upwards [hN] with ω hω h
      have h2 : |Y ω| ≤ |Y ω - N ω| + |N ω| := by
        have := abs_add_le (Y ω - N ω) (N ω); rwa [sub_add_cancel] at this
      have h3 : |Y ω - N ω| ≤ L := h
      exact h2.trans (by linarith)
    calc ∫⁻ ω in {ω | |Y ω - N ω| ≤ L}, ENNReal.ofReal (m ω ^ 2) ∂P
        ≤ ∫⁻ ω in {ω | |Y ω| ≤ R + L}, ENNReal.ofReal (m ω ^ 2) ∂P :=
          lintegral_mono' (Measure.restrict_mono_ae e1) le_rfl
      _ ≤ ∫⁻ ω in {ω | |Y ω| ≤ R + L}, (2 * ENNReal.ofReal (X ω ^ 2) +
            2 * ENNReal.ofReal ((X ω - m ω) ^ 2)) ∂P := lintegral_mono fun ω => by
          have := sq_split (m ω) (X ω)
          rwa [show (m ω - X ω) ^ 2 = (X ω - m ω) ^ 2 by ring] at this
      _ = 2 * ∫⁻ ω in {ω | |Y ω| ≤ R + L}, ENNReal.ofReal (X ω ^ 2) ∂P +
            2 * ∫⁻ ω in {ω | |Y ω| ≤ R + L}, ENNReal.ofReal ((X ω - m ω) ^ 2) ∂P := by
          rw [lintegral_add_left (hX2.const_mul 2), lintegral_const_mul _ hX2,
            lintegral_const_mul _ hD2]
      _ ≤ J := by
          exact add_le_add le_rfl (mul_le_mul_right ((setLIntegral_le_lintegral _ _).trans hXm2) 2)
  -- the truncated second moment of `m`
  have htr : ∀ M : ℕ, ∫⁻ ω in {ω | |m ω| ≤ M}, ENNReal.ofReal (m ω ^ 2) ∂P ≤
      ENNReal.ofReal (2 * C + 1) * J := by
    intro M
    have hB : MeasurableSet[G] {ω | |m ω| ≤ M} :=
      hm (measurableSet_le measurable_id.abs measurable_const : MeasurableSet {x : ℝ | |x| ≤ M})
    set f : Ω → ℝ≥0∞ := {ω | |m ω| ≤ M}.indicator fun ω => ENNReal.ofReal (m ω ^ 2) with hf
    have hfG : Measurable[G] f := (hm.pow_const 2).ennreal_ofReal.indicator hB
    have hfm : Measurable f := hfG.mono hG le_rfl
    rw [← lintegral_indicator (hG _ hB)]
    show ∫⁻ ω, f ω ∂P ≤ _
    have hfin : ∫⁻ ω, f ω ∂P < ⊤ := by
      refine (lintegral_mono (g := fun _ => ENNReal.ofReal ((M : ℝ) ^ 2)) fun ω => ?_).trans_lt ?_
      · by_cases hω : ω ∈ {ω | |m ω| ≤ M}
        · rw [hf, indicator_of_mem hω]
          refine ENNReal.ofReal_le_ofReal ?_
          rw [← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) hω 2
        · rw [hf, indicator_of_notMem hω]; exact zero_le
      · rw [lintegral_const, measure_univ, mul_one]; exact ENNReal.ofReal_lt_top
    have hpt : ∀ ω, ENNReal.ofReal (2 * C + 1) * f ω ≤ ENNReal.ofReal (2 * C + 1) *
        {ω | |Y ω - N ω| ≤ L}.indicator (fun ω => ENNReal.ofReal (m ω ^ 2)) ω +
          f ω * ENNReal.ofReal ((Y ω - N ω) ^ 2) := by
      intro ω
      have hle : f ω ≤ ENNReal.ofReal (m ω ^ 2) := indicator_le_self _ _ _
      by_cases hω : ω ∈ {ω | |Y ω - N ω| ≤ L}
      · rw [indicator_of_mem hω]
        exact le_add_right (mul_le_mul_right hle _)
      · rw [indicator_of_notMem hω, mul_zero, zero_add, mul_comm]
        refine mul_le_mul_right (ENNReal.ofReal_le_ofReal ?_) _
        rw [← hL2, ← sq_abs (Y ω - N ω)]
        exact pow_le_pow_left₀ hL0 (not_le.1 hω).le 2
    have h2 := lintegral_mono (μ := P) hpt
    have hYN : Measurable fun ω => f ω * ENNReal.ofReal ((Y ω - N ω) ^ 2) :=
      hfm.mul ((hYm.sub hNm).pow_const 2).ennreal_ofReal
    rw [lintegral_const_mul _ hfm, lintegral_add_right _ hYN, lintegral_const_mul _
      ((hm'.pow_const 2).ennreal_ofReal.indicator hE), lintegral_indicator hE] at h2
    have h3 : ∫⁻ ω, f ω * ENNReal.ofReal ((Y ω - N ω) ^ 2) ∂P ≤
        ENNReal.ofReal C * ∫⁻ ω, f ω ∂P := by
      refine (cg_weight hG h1 hfG).trans ?_
      rw [← lintegral_const_mul _ hfm]
      refine lintegral_mono_ae (hv1.mono fun ω hω => ?_)
      rw [mul_comm]
      exact mul_le_mul_left (ENNReal.ofReal_le_ofReal hω) _
    have h4 : ENNReal.ofReal C * ∫⁻ ω, f ω ∂P + ENNReal.ofReal (C + 1) * ∫⁻ ω, f ω ∂P ≤
        ENNReal.ofReal C * ∫⁻ ω, f ω ∂P + ENNReal.ofReal (2 * C + 1) * J := by
      rw [← add_mul, ← ENNReal.ofReal_add hC (by linarith),
        show C + (C + 1) = 2 * C + 1 by ring, add_comm (ENNReal.ofReal C * _)]
      exact h2.trans (add_le_add (mul_le_mul_right hclose _) h3)
    have h5 := (ENNReal.add_le_add_iff_left
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hfin).ne).1 h4
    refine le_trans ?_ h5
    have : 1 ≤ ENNReal.ofReal (C + 1) := by
      rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (by linarith)
    exact le_mul_of_one_le_left zero_le this
  have hm2 : ∫⁻ ω, ENNReal.ofReal (m ω ^ 2) ∂P ≤ ENNReal.ofReal (2 * C + 1) * J := by
    have hU : ⋃ M : ℕ, {ω | |m ω| ≤ M} = univ := eq_univ_of_forall fun ω =>
      mem_iUnion.2 (exists_nat_ge |m ω|)
    have hd : Directed (· ⊆ ·) fun M : ℕ => {ω | |m ω| ≤ M} :=
      (monotone_nat_of_le_succ fun n ω (hω : |m ω| ≤ n) =>
        hω.trans (by push_cast; linarith)).directed_le
    rw [← setLIntegral_univ, ← hU, setLIntegral_iUnion_of_directed _ hd]
    exact iSup_le htr
  have h6 : ∫⁻ ω, ENNReal.ofReal (X ω ^ 2) ∂P ≤ 2 * ∫⁻ ω, ENNReal.ofReal (m ω ^ 2) ∂P +
      2 * ∫⁻ ω, ENNReal.ofReal ((X ω - m ω) ^ 2) ∂P := by
    rw [← lintegral_const_mul _ (hm'.pow_const 2).ennreal_ofReal, ← lintegral_const_mul _ hD2,
      ← lintegral_add_right _ (hD2.const_mul 2)]
    exact lintegral_mono fun ω => sq_split _ _
  refine h6.trans_lt (ENNReal.add_lt_top.2 ⟨?_, ?_⟩)
  · exact ENNReal.mul_lt_top ENNReal.ofNat_lt_top
      (hm2.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hJt))
  · exact ENNReal.mul_lt_top ENNReal.ofNat_lt_top (hXm2.trans_lt ENNReal.ofReal_lt_top)

end Abstract

variable {V : Window} {p : Seed}

/-- A test is a test of mass zero plus a multiple of a test of mass one. -/
theorem split_mass {ψ : TestC} (hψ : mass ψ = 1) (φ : TestC) :
    ∃ φ₀ : TestC, mass φ₀ = 0 ∧ φ = φ₀ + mass φ • ψ := by
  refine ⟨φ + (-mass φ) • ψ, ?_, ?_⟩
  · have := mass_lin φ ψ 1 (-mass φ)
    rw [one_smul] at this
    rw [this, hψ]; ring
  · rw [add_assoc, ← add_smul, neg_add_cancel, zero_smul, add_zero]

/-- **The Green form off the stopped trace is bounded between two times.** -/
theorem green_bdd (p : Seed) (φ : TestC) (S T : ℝ) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (V : Window) (e : PlaneRay), Adm p V e → ∀ u ≤ e.exitTime V, u ≤ T → S ≤ u →
      greenCov (e.outside u) φ φ ≤ C := by
  obtain ⟨ψ, κ, hψ, h⟩ := N22_1Lev.exists_center_adm p T
  obtain ⟨φ₀, h0, he⟩ := split_mass hψ φ
  obtain ⟨C₀, hC₀, hb⟩ := green_bound0 h0
  refine ⟨2 * C₀ + 2 * (mass φ ^ 2 * |κ - S|), by positivity, fun V e hA u hu huT hS => ?_⟩
  have hP := hA.pit hu
  have h1 := gc_add_le (A := hP.op) hP.anch hP.ne φ₀ (mass φ • ψ)
  have h2 := gc_smul' hP (mass φ) ψ
  rw [(h V e hA u hu huT).var] at h2
  have h3 : greenCov (e.outside u) φ φ = greenCov (e.outside u) (φ₀ + mass φ • ψ : TestC)
      (φ₀ + mass φ • ψ : TestC) := by rw [← he]
  rw [h3]
  refine (h1 : greenCov (e.outside u) _ _ ≤ _).trans (add_le_add ?_ ?_)
  · exact mul_le_mul_of_nonneg_left (hb _ hP) (by norm_num)
  · refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
    rw [show greenCov (hP.op : Set ℂ) (mass φ • ψ : TestC) (mass φ • ψ : TestC) = _ from h2]
    exact mul_le_mul_of_nonneg_left ((by linarith : κ - u ≤ κ - S).trans (le_abs_self _))
      (sq_nonneg _)

theorem green_nonneg {e : PlaneRay} (hA : Adm p V e) {u : ℝ} (hu : u ≤ e.exitTime V) (φ : TestC) :
    0 ≤ greenCov (e.outside u) φ φ :=
  gc_nonneg (A := (hA.pit hu).op) (hA.pit hu).anch (hA.pit hu).ne φ

end IGBlueprint.Lib.N22_1Uni
