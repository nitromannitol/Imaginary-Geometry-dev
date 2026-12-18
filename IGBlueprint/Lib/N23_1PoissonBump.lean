import IGBlueprint.Lib.N23_1BoundaryNull
import Mathlib.Analysis.Complex.Harmonic.Poisson

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric MeasureTheory
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N23_1
open IGBlueprint

set_option maxHeartbeats 800000 in
/-- A compact angular-null boundary set has continuous nonnegative
bumps of arbitrarily small circular mean, equal to one on an open
metric neighborhood of that set. -/
theorem exists_boundary_bump {B : Set ℂ} (hB : IsCompact B) (hBn : B.Nonempty)
    (hnull : volume {θ ∈ Icc (0 : ℝ) fullTurn | cis θ ∈ B} = 0)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ b : ℂ → ℝ, Continuous b ∧ (∀ z, b z ∈ Icc (0 : ℝ) 1) ∧
      Real.circleAverage b 0 1 < ε ∧ ∃ δ > (0 : ℝ),
        ∀ z, infDist z B < δ → b z = 1 := by
  let I := Icc (0 : ℝ) fullTurn
  have hc : Continuous cis := by unfold cis; fun_prop
  have hd : Continuous fun θ : ℝ => infDist (cis θ) B := (continuous_infDist_pt B).comp hc
  let A (n : ℕ) := I ∩ {θ | infDist (cis θ) B ≤ 1/((n : ℝ)+1)}
  have hAm (n : ℕ) : MeasurableSet (A n) := measurableSet_Icc.inter
    (measurableSet_le hd.measurable measurable_const)
  have hAI (n : ℕ) : A n ⊆ I := inter_subset_left
  have hanti : Antitone A := by
    intro n m h θ hθ
    refine ⟨hθ.1,?_⟩
    change infDist (cis θ) B ≤ 1/((n : ℝ)+1)
    have hh : infDist (cis θ) B ≤ 1/((m : ℝ)+1) := hθ.2
    refine hh.trans ?_
    apply one_div_le_one_div_of_le (by positivity)
    exact_mod_cast Nat.succ_le_succ h
  have hInt : (⋂ n, A n) = {θ ∈ I | cis θ ∈ B} := by
    ext θ
    constructor
    · intro h
      refine ⟨(mem_iInter.1 h 0).1,?_⟩
      by_contra hh
      have hpos := (hB.isClosed.notMem_iff_infDist_pos hBn).1 hh
      obtain ⟨n,hn⟩ := exists_nat_one_div_lt hpos
      exact (not_lt_of_ge (mem_iInter.1 h n).2) hn
    · intro h
      refine mem_iInter.2 fun n => ⟨h.1,?_⟩
      change infDist (cis θ) B ≤ 1/((n : ℝ)+1)
      rw [infDist_zero_of_mem h.2]
      positivity
  have hIfin : volume I ≠ ⊤ := isCompact_Icc.measure_lt_top.ne
  have hmeasure := hanti.measure_iInter (fun n => (hAm n).nullMeasurableSet)
    ⟨0,ne_top_of_le_ne_top hIfin (measure_mono (hAI 0))⟩
  rw [hInt,hnull] at hmeasure
  have hturn : 0 < fullTurn := by unfold fullTurn; positivity
  obtain ⟨n,hn⟩ : ∃ n : ℕ, volume (A n) < ENNReal.ofReal (ε*fullTurn) := by
    by_contra! h
    have hh := le_iInf h
    rw [← hmeasure] at hh
    exact (not_le_of_gt (ENNReal.ofReal_pos.2 (mul_pos hε hturn))) hh
  let a : ℝ := (n : ℝ)+1
  have ha : 0 < a := by dsimp [a]; positivity
  let b : ℂ → ℝ := fun z => max 0 (min 1 (2-2*a*infDist z B))
  have hb : Continuous b := continuous_const.max
    (continuous_const.min (continuous_const.sub (continuous_const.mul (continuous_infDist_pt B))))
  have hbI (z : ℂ) : b z ∈ Icc (0 : ℝ) 1 := ⟨le_max_left _ _,max_le zero_le_one (min_le_left _ _)⟩
  have hbc : Continuous (b ∘ cis) := hb.comp hc
  have hbi : IntegrableOn (b ∘ cis) I := hbc.continuousOn.integrableOn_compact isCompact_Icc
  have hAfinite : volume (A n) ≠ ⊤ := ne_top_of_le_ne_top hIfin (measure_mono (hAI n))
  have hcI := (integrableOn_const (C := (1 : ℝ)) hAfinite)
  have hind : IntegrableOn ((A n).indicator fun _ : ℝ => (1 : ℝ)) I := by
    apply (integrable_indicator_iff (hAm n)).2
    unfold IntegrableOn
    rw [Measure.restrict_restrict (hAm n),inter_eq_left.2 (hAI n)]
    exact hcI
  have hle : (∫ θ in I, (b ∘ cis) θ) ≤ (∫ θ in I, (A n).indicator (fun _ => (1 : ℝ)) θ) := by
    apply setIntegral_mono_on hbi hind measurableSet_Icc
    intro θ hθ
    by_cases he : θ ∈ A n
    · rw [indicator_of_mem he]; exact (hbI _).2
    · rw [indicator_of_notMem he]
      have hh : 1/a < infDist (cis θ) B := by
        apply lt_of_not_ge
        intro h
        exact he ⟨hθ,h⟩
      have h' := (div_lt_iff₀ ha).1 hh
      change max 0 (min 1 (2-2*a*infDist (cis θ) B)) ≤ 0
      apply max_le le_rfl
      exact (min_le_right _ _).trans (by nlinarith)
  rw [integral_indicator (hAm n),Measure.restrict_restrict (hAm n),inter_eq_left.2 (hAI n),
    integral_const,measureReal_restrict_apply_univ,smul_eq_mul,mul_one] at hle
  have hsmall : (volume (A n)).toReal < ε*fullTurn := by
    exact (ENNReal.toReal_lt_toReal hAfinite ENNReal.ofReal_ne_top).2 hn |>.trans_le
      (by rw [ENNReal.toReal_ofReal (mul_nonneg hε.le hturn.le)])
  refine ⟨b,hb,hbI,?_,1/(2*a),by positivity,?_⟩
  · rw [Real.circleAverage_def,smul_eq_mul]
    have he : ∫ θ in (0 : ℝ)..2*π, b (circleMap 0 1 θ) = ∫ θ in I, (b ∘ cis) θ := by
      rw [show I = Icc 0 (2*π) from rfl,integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le
        (by positivity : (0 : ℝ) ≤ 2*π)]
      apply intervalIntegral.integral_congr
      intro θ _
      change b (circleMap 0 1 θ) = b (cis θ)
      rw [circleMap_zero]
      simp [cis]
    rw [he]
    change fullTurn⁻¹ * (∫ θ in I, (b ∘ cis) θ) < ε
    rw [← div_eq_inv_mul,div_lt_iff₀ hturn]
    exact hle.trans_lt hsmall
  · intro z hz
    have hh := (lt_div_iff₀ (show 0 < 2*a by positivity)).1 hz
    change max 0 (min 1 (2-2*a*infDist z B)) = 1
    rw [min_eq_left (by nlinarith),max_eq_right zero_le_one]

end IGBlueprint.Lib.N23_1
