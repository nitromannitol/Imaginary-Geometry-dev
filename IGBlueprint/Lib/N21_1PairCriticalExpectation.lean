import IGBlueprint.Lib.N21_1PairCriticalEntropy
import IGBlueprint.Lib.N21_1PairPrefixPaste

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory InteractingSLE
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N21_1Pair

open InteractingSLE.Sec2 InteractingSLE.LocalTime

/-- The continuous observing family determined by a bounded stopping
time has exactly that lifetime in the stopped Itô identity. -/
theorem lifetime_of_stop {Ω : Type} (τ : Ω → ℝ≥0) (H : ℝ≥0)
    (hτ : ∀ ω, τ ω≤H) (ω : Ω) :
    lifetime (fun t => {ω | t≤τ ω}) 0 H ω=τ ω := by
  change lifetimeOf (fun t => t≤τ ω) 0 H=τ ω
  apply le_antisymm
  · unfold lifetimeOf
    apply csSup_le (insert_nonempty _ _)
    rintro u (rfl | hu)
    · exact bot_le
    · exact hu.2
  · exact le_lifetimeOf_of (hτ ω) le_rfl

def criticalReciprocalBound (q μ : ℝ) (a : CircleWord) (H : ℝ≥0) : ℝ :=
  4/q*(2*(2*π*Real.log (2*π)+4)+criticalSpreadEntropyBound a+criticalRegularEntropyBound q μ*H)

/-- Uniform expectation of the truncated reciprocal of an outermost
radial gap when the total continuation weight equals minus two.
The bound is independent of the regularization parameter and of the
particular stopping prefix. -/
theorem critical_outer_reciprocal_expectation {Ω : Type} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ}
    {q μ : ℝ} (hq : 0 < q) {a : CircleWord} (hρ : a.total= -2)
    {j : a.Idx} (hj : ∀ i : a.Idx,i ≤ j)
    {B : ℝ≥0 → Ω → ℝ} (hB : IsFilteredBrownianReal F B P)
    (hBc : ∀ ω, Continuous (B · ω)) (hB₀ : ∀ ω, B 0 ω=0)
    {R : Ω → Radial} (hRa : Adapted F (fun t ω => (R ω).past t))
    (hRf : ∀ ω, (R ω).frozen a) {z : Ω → RawState a}
    {τ : Ω → ℝ≥0} (hτ : IsStoppingTime F (fun ω => (τ ω : WithTop ℝ≥0)))
    {H : ℝ≥0} (hτH : ∀ ω, τ ω≤H)
    (hR : ∀ᵐ ω ∂P, RawThrough q μ a (B · ω) (z ω) (R ω) (τ ω))
    {ε : ℝ} (hε : 0 < ε) (hε1 : ε≤1) :
    Integrable (fun ω => ∫ r in (0:ℝ)..τ ω, xlogxReg'' ε ((R ω).gap a j r.toNNReal)) P ∧
      (∫ ω, (∫ r in (0:ℝ)..τ ω, xlogxReg'' ε ((R ω).gap a j r.toNNReal)) ∂P) ≤
        criticalReciprocalBound q μ a H := by
  let Q (t : ℝ≥0) (ω : Ω) := (R ω).gap a j t
  let b (t : ℝ≥0) (ω : Ω) := criticalGapDrift q μ a (R ω) j t
  let 𝒢 (t : ℝ≥0) : Set Ω := {ω | t≤τ ω}
  have h𝒢a : Antitone 𝒢 := fun _ _ h _ hw => h.trans hw
  have h𝒢m (t : ℝ≥0) : MeasurableSet[F t] (𝒢 t) := by
    simpa only [𝒢,WithTop.coe_le_coe] using hτ.measurableSet_ge t
  obtain ⟨hW,hV⟩ := radial_adapted_coordinates hRa
  have hQm (t : ℝ≥0) : Measurable[F t] (Q t) := ((hV j.val t).add_const (a.offset j)).sub (hW t)
  have hQc (ω : Ω) : Continuous (Q · ω) := (((hRf ω).2.1 _).add continuous_const).sub (hRf ω).1
  have hL (ω : Ω) : lifetime 𝒢 0 H ω=τ ω := lifetime_of_stop τ H hτH ω
  let N := max (2*π) (|q*μ| *H+∑ i : a.Idx,|a.ρ i/2| *(2*π))
  have hpath : ∀ᵐ ω ∂P, IsTanakaPath (-Real.sqrt q) 0 N 0 (lifetime 𝒢 0 H ω)
      (Q · ω) (B · ω) (fun _ => 0) (b · ω) := by
    filter_upwards [hR] with ω hp
    rw [hL]
    refine ⟨(hQc ω).continuousOn,(hBc ω).continuousOn,continuousOn_const,
      ?_,?_,monotoneOn_const,fun _ _ _ _ _ _ => rfl,?_,?_,by
        simp only [sub_self]; exact (by positivity : (0:ℝ)≤2*π).trans (le_max_left _ _)⟩
    · exact criticalGapDrift_integrable hp (hRf ω) le_rfl j
    · intro u hu
      have hh := criticalGapDrift_equation hp (hRf ω) (hB₀ ω) hρ u hu.2 j
      simp only [Q,b,zero_mul,add_zero,NNReal.coe_zero,neg_mul]
      rw [hh]
      ring
    · intro u hu
      have hqrange := ((ordered_cut_iff a (R ω) u).1 (hp u hu.2).1).2 j
      have hh' : |Q u ω|≤2*π := by
        change |(R ω).gap a j u|≤2*π
        rw [abs_of_nonneg hqrange.1]
        exact hqrange.2
      exact hh'.trans (le_max_left _ _)
    · refine (criticalGapDrift_abs_le hp (hRf ω) (hB₀ ω) le_rfl hj).trans ?_
      apply le_max_of_le_right
      exact add_le_add (mul_le_mul_of_nonneg_left (NNReal.coe_le_coe.2 (hτH ω)) (abs_nonneg _)) le_rfl
  have hBf := isFilteredPreBrownian_of_isFilteredBrownianReal hB
  have hIto := integral_sub_eq_of_isTanakaPath (J := fun _ _ => (0:ℝ)) hBf (show (0:ℝ≥0)≤H from bot_le)
    hQm h𝒢m h𝒢a (hasDerivAt_xlogxReg hε) (hasDerivAt_xlogxReg' hε) (continuous_xlogxReg'' hε) hpath
  have hSi := integrable_limitS (show (0:ℝ≥0)≤H from bot_le) hQm h𝒢m h𝒢a
    (continuous_xlogxReg hε) hpath
  have hAi := integrable_limitA (J := fun _ _ => (0:ℝ)) hBf (show (0:ℝ≥0)≤H from bot_le)
    hQm h𝒢m h𝒢a (continuous_xlogxReg' hε) hpath
  have hYi := integrable_limitT (show (0:ℝ≥0)≤H from bot_le) hQm h𝒢m h𝒢a
    (continuous_xlogxReg'' hε) hpath
  simp only [hL,mul_zero,zero_mul,sub_self,add_zero,neg_sq,Real.sq_sqrt hq.le] at hIto hSi hAi hYi
  let Y (ω : Ω) := ∫ r in (0:ℝ)..τ ω,xlogxReg'' ε (Q r.toNNReal ω)
  let A (ω : Ω) := ∫ r in (0:ℝ)..τ ω,xlogxReg' ε (Q r.toNNReal ω)*b r.toNNReal ω
  let K := 2*(2*π*Real.log (2*π)+4)
  have hM : 1≤2*π := by linarith [Real.pi_gt_three]
  have hSbound : (∫ ω, (xlogxReg ε (Q (τ ω) ω)-xlogxReg ε (Q 0 ω)) ∂P)≤K := by
    refine (integral_mono_ae hSi (integrable_const K) ?_).trans_eq ?_
    · filter_upwards [hR] with ω hp
      have hq₁ := ((ordered_cut_iff a (R ω) (τ ω)).1 (hp (τ ω) le_rfl).1).2 j
      have hq₀ := ((ordered_cut_iff a (R ω) 0).1 (hp 0 bot_le).1).2 j
      have hb₁ := abs_le.1 (abs_xlogxReg_nonneg_le hε hε1 hM hq₁.1 hq₁.2)
      have hb₀ := abs_le.1 (abs_xlogxReg_nonneg_le hε hε1 hM hq₀.1 hq₀.2)
      change xlogxReg ε (Q (τ ω) ω)-xlogxReg ε (Q 0 ω)≤K
      dsimp [Q,K]
      linarith
    · simp
  have hC : 0≤criticalRegularEntropyBound q μ := by
    unfold criticalRegularEntropyBound
    have hc : 0≤2+Real.log (2*π) := by linarith [Real.log_nonneg hM]
    positivity
  have hAint : Integrable (fun ω => -A ω) P := hAi.neg
  have hYint : Integrable Y P := hYi
  have hRint : Integrable (fun ω => criticalSpreadEntropyBound a+criticalRegularEntropyBound q μ*H+q/4*Y ω) P :=
    (integrable_const _).add (hYint.const_mul _)
  have hA_lower := integral_mono_ae hAint hRint (by
    filter_upwards [hR] with ω hp
    have hh := criticalEntropy_drift_lower hq hp (hRf ω) (hB₀ ω) le_rfl hj hε hε1
    have hbound := mul_le_mul_of_nonneg_left (NNReal.coe_le_coe.2 (hτH ω)) hC
    dsimp [A,Y,Q,b]
    linarith)
  rw [integral_neg,integral_add (integrable_const _) (hYint.const_mul _),integral_const_mul] at hA_lower
  simp only [integral_const,probReal_univ,one_smul] at hA_lower
  have hsum : q/4*(∫ ω,Y ω ∂P)≤K+criticalSpreadEntropyBound a+criticalRegularEntropyBound q μ*H := by
    change (∫ ω, (xlogxReg ε (Q (τ ω) ω)-xlogxReg ε (Q 0 ω)) ∂P)=
      (∫ ω,A ω ∂P)+q/2*(∫ ω,Y ω ∂P) at hIto
    linarith
  refine ⟨hYi,?_⟩
  unfold criticalReciprocalBound
  change (∫ ω,Y ω ∂P)≤_
  rw [show 4/q*(2*(2*π*Real.log (2*π)+4)+criticalSpreadEntropyBound a+criticalRegularEntropyBound q μ*H)=
    (4*(K+criticalSpreadEntropyBound a+criticalRegularEntropyBound q μ*H))/q by dsimp [K]; ring,le_div_iff₀ hq]
  linarith

end IGBlueprint.Lib.N21_1Pair
