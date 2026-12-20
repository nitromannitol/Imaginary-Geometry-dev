import IGBlueprint.Lib.N21_1PairWarmStateBounds

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory InteractingSLE
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N21_1Pair

/-- The local equations with all initial raw angles prescribed and with
a live ordered cut throughout the observation window. -/
def RawWindow (q μ : ℝ) (a : CircleWord) (B : Angle) (z : RawState a)
    (X : Radial) (τ : ℝ≥0) : Prop :=
  0<τ ∧ τ≤1 ∧ ∀ t≤τ, (X.atCut a t).ordered ∧ ¬(X.atCut a t).killed ∧
    (∀ i : a.Idx, noCollisionTime (X.gap a i) t ∧ X.V i.val t=z.2 i+cotInt (X.gap a i) t) ∧
    X.W t=z.1+Real.sqrt q*B t+q*μ*t-(∑ i : a.Idx,a.ρ i*cotInt (X.gap a i) t)/2

/-- Random initial force angles in a fixed contact stratum and with
uniform interior margin have an exact local adapted radial solution.
The auxiliary zero-weight endpoint marks are deleted after construction. -/
theorem exists_radial_warm_restart {Ω : Type} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ}
    {q μ : ℝ} (hq : 0<q) {a : CircleWord} (haK : ¬a.killed)
    (hNoOpp : ¬((∃ i : a.Idx,a.gap i=0) ∧ (∃ i : a.Idx,a.gap i=2*π)))
    {B : ℝ≥0 → Ω → ℝ} (hB : IsFilteredBrownianReal F B P)
    (hBc : ∀ ω, Continuous (B · ω)) (hB₀ : ∀ ω, B 0 ω=0)
    (hnull : ∀ S : Set Ω, MeasurableSet S → P S=0 → MeasurableSet[F 0] S)
    {z : Ω → RawState a} (hzm : Measurable[F 0] z)
    {ε : ℝ} (hε : 0<ε) (hεSmall : ε≤1/20)
    (hOrder : ∀ ω, Monotone (rawStateGap a (z ω)))
    (hRange : ∀ ω i, rawStateGap a (z ω) i ∈ Icc 0 (2*π))
    (hPattern : ∀ ω i, (a.gap i=0 ↔ rawStateGap a (z ω) i=0) ∧
      (a.gap i=2*π ↔ rawStateGap a (z ω) i=2*π))
    (hMargin : ∀ ω i, ¬(a.gap i=0 ∨ a.gap i=2*π) →
      rawStateGap a (z ω) i ∈ Icc (2*ε) (2*π-2*ε)) :
    ∃ X : Ω → Radial, Measurable X ∧ Adapted F (fun t ω => (X ω).past t) ∧
      (∀ ω, (X ω).frozen a) ∧
      ∃ τ : Ω → ℝ≥0, IsStoppingTime F (fun ω => (τ ω : WithTop ℝ≥0)) ∧
        ∀ᵐ ω ∂P, RawWindow q μ a (B · ω) (z ω) (X ω) (τ ω) := by
  have hK : ¬(withEndMarks a).killed := fun h => haK ((withEndMarks_killed a).1 h)
  have hρ₀ : -2<(withEndMarks a).atGap 0 := lt_of_not_ge (fun h => hK (Or.inl h))
  have hρ₁ : -2<(withEndMarks a).atGap (2*π) := lt_of_not_ge (fun h => hK (Or.inr h))
  let v (ω : Ω) := warmState a ε (z ω)
  have hvm : Measurable[F 0] v := (continuous_warmState a ε).measurable.comp hzm
  have hεπ : ε<π := by linarith [Real.pi_gt_three]
  obtain ⟨hu,hl,hw⟩ := warmWidth_bounds hε hNoOpp
  have hsv (ω : Ω) : (v ω).1≤1/20 ∧ (v ω).2.1≤1/20 :=
    ⟨hu.2.trans (by linarith),hl.2.trans (by linarith)⟩
  have hnv (ω : Ω) : 0≤(v ω).1 ∧ 0≤(v ω).2.1 := ⟨hu.1,hl.1⟩
  obtain ⟨Y,hYm,hYa,hYi,τ,hτ,hY⟩ := exists_radial_warm_window (μ := μ) hq hρ₀ hρ₁
    (firstEndMark_gap a) (lastEndMark_gap a) hB hBc hB₀ hnull hvm hε hεπ hsv
    (fun ω => warmState_margin a ε (z ω) (hMargin ω))
    (fun ω => warmState_regular a ε (z ω))
    (fun ω => warmState_order hε hεπ (hOrder ω) (hRange ω) (hPattern ω) (hMargin ω))
    hnv (show 0 < ε/2 by positivity) (fun _ => hw)
  let X (ω : Ω) := dropEndRadial a (Y ω)
  have hXf (ω : Ω) : (X ω).frozen a := dropEndRadial_frozen (hYi ω).1
  refine ⟨X,measurable_dropEndRadial_comp a hYm (fun ω => ⟨(hYi ω).1.1,(hYi ω).1.2.1⟩),
    adapted_dropEndRadial a hYa,hXf,τ,hτ,?_⟩
  filter_upwards [hY] with ω hy
  refine ⟨hy.1,hy.2.1,fun t ht => ?_⟩
  obtain ⟨ho,hk,hforce,hdriver⟩ := hy.2.2 t ht
  refine ⟨dropEndRadial_ordered ho,?_,fun i => ⟨?_,?_⟩,?_⟩
  · change ¬((dropEndRadial a (Y ω)).atCut a t).killed
    simpa only [CircleWord.killed,dropEndRadial_atGap] using hk
  · simpa only [X,dropEndRadial_gap] using (hforce (originalEndLabel a i)).1
  · have h := (hforce (originalEndLabel a i)).2
    have hz : (Y ω).V (i.val+1) 0=(z ω).2 i := by
      rw [(hYi ω).2.2 (i.val+1)]
      exact warmState_angle a ε (z ω) (hPattern ω) i
    change (Y ω).V (i.val+1) t=(Y ω).V (i.val+1) 0+
      cotInt ((Y ω).gap (withEndMarks a) (originalEndLabel a i)) t at h
    rw [hz] at h
    change (dropEndRadial a (Y ω)).V i.val t=(z ω).2 i+cotInt ((dropEndRadial a (Y ω)).gap a i) t
    rw [dropEndRadial_gap]
    simpa only [dropEndRadial,i.isLt,if_true] using h
  · change (Y ω).W t=(z ω).1+Real.sqrt q*B t ω+q*μ*t-
      (∑ i : a.Idx,a.ρ i*cotInt ((dropEndRadial a (Y ω)).gap a i) t)/2
    rw [dropEndRadial_driver_sum]
    exact (hYi ω).2.1 ▸ hdriver

end IGBlueprint.Lib.N21_1Pair
