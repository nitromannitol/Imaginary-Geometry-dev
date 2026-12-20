import IGBlueprint.Lib.N21_1PairMarkedLiftEquation
import IGBlueprint.Lib.N21_1PairLocalOrder
import IGBlueprint.Lib.N21_1PairCodeAt

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory InteractingSLE
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N21_1Pair

/-- Localize an extended marked solution from an initial state near the
reference corner. All raw radial coordinates are read in the original
clock, with the same force weights and turn indices. -/
theorem radial_window_of_marked {Ω : Type} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ}
    {q μ : ℝ} {a : CircleWord} (hρ₀ : -2<a.atGap 0) (hρ₁ : -2<a.atGap (2*π))
    {i₀ i₁ : a.Idx} (hi₀ : a.gap i₀=0) (hi₁ : a.gap i₁=2*π)
    {R : ℝ → ℝ} {dr : MarkedPairDrifts a.Idx} {ε δ : ℝ} (hε : 0<ε) (hδ : 0<δ)
    (hReq : ∀ x ∈ Ioc 0 (1/10:ℝ), 2/x+R x=Real.cot (x/2))
    (hF : ∀ v, dr.driver v=-(∑ i : a.Idx, (a.ρ i/2)*dr.marks v i))
    (hG0 : ∀ v i, (a.gap i=0 ∨ a.gap i=2*π) → dr.marks v i=0)
    (hG : ∀ v i, ¬(a.gap i=0 ∨ a.gap i=2*π) →
      v.2.2.2 i-v.2.2.1 ∈ Icc ε (2*π-ε) → dr.marks v i=Real.cot ((v.2.2.2 i-v.2.2.1)/2))
    {z : Ω → MarkedPairState a.Idx} (hzm : Measurable[F 0] z)
    (hwindow : ∀ (ω : Ω) (r : Radial) (t : ℝ≥0), ‖markedRadialState a i₀ i₁ r t-z ω‖≤δ →
      (2*π-r.gap a i₁ t≤1/10 ∧ r.gap a i₀ t≤1/10) ∧
      ∀ i : a.Idx, ¬(a.gap i=0 ∨ a.gap i=2*π) → r.gap a i t∈Icc ε (2*π-ε))
    (hzReg : ∀ ω i, a.gap i=0 ∨ a.gap i=2*π → (z ω).2.2.2 i=0)
    (hzOrd : ∀ ω, Monotone (fun i : a.Idx => (radialMarkedLift a (fun _ => z ω)).gap a i 0))
    (V : IterPaths F z) {B : ℝ≥0 → Ω → ℝ}
    (hV : ∀ᵐ ω ∂P, MarkedPairPath q μ (a.atGap 0) (a.atGap (2*π)) R dr (B · ω) (V.1 · ω) 1) :
    ∃ X : Ω → Radial, Measurable X ∧ Adapted F (fun t ω => (X ω).past t) ∧
      (∀ ω, (X ω).frozen a ∧ (X ω).W 0=(z ω).2.2.1 ∧
        ∀ n, (X ω).V n 0=markedLiftAngle a n (z ω)) ∧
      ∃ τ : Ω → ℝ≥0, IsStoppingTime F (fun ω => (τ ω : WithTop ℝ≥0)) ∧
        ∀ᵐ ω ∂P, 0<τ ω ∧ τ ω≤1 ∧
          ∀ t≤τ ω, ((X ω).atCut a t).ordered ∧ ¬((X ω).atCut a t).killed ∧
            (∀ i : a.Idx, noCollisionTime ((X ω).gap a i) t ∧
              (X ω).V i.val t=(X ω).V i.val 0+cotInt ((X ω).gap a i) t) ∧
            (X ω).W t=(X ω).W 0+Real.sqrt q*B t ω+q*μ*t-
              (∑ i : a.Idx,a.ρ i*cotInt ((X ω).gap a i) t)/2 := by
  let X (ω : Ω) := radialMarkedLift a (V.1 · ω)
  have hm (t : ℝ≥0) : Measurable (V.1 t) := (V.2.1 t).mono (F.le t) le_rfl
  have hXm : Measurable X := measurable_radialMarkedLift a (V := V.1) hm V.2.2.1
  have hXa : Adapted F (fun t ω => (X ω).past t) := adapted_radialMarkedLift a V.2.1
  have hXf (ω : Ω) : (X ω).frozen a := radialMarkedLift_frozen a (V.2.2.1 ω)
  have hX0 (ω : Ω) : (X ω).W 0=(z ω).2.2.1 ∧ ∀ n, (X ω).V n 0=markedLiftAngle a n (z ω) := by
    refine ⟨?_,fun n => ?_⟩
    · change (V.1 0 ω).2.2.1=(z ω).2.2.1
      rw [V.2.2.2]
    · change markedLiftAngle a n (V.1 0 ω)=markedLiftAngle a n (z ω)
      rw [V.2.2.2]
  let Y (t : ℝ≥0) (ω : Ω) := δ⁻¹*‖V.1 t ω-z ω‖
  have hYm (t : ℝ≥0) : Measurable[F t] (Y t) := by
    have hz : Measurable[F t] z := hzm.mono (F.mono zero_le) le_rfl
    have hΔ : Measurable[F t] (fun ω => V.1 t ω-z ω) := (V.2.1 t).sub hz
    have hn : Measurable[F t] (fun ω => ‖V.1 t ω-z ω‖) := continuous_norm.measurable.comp hΔ
    exact measurable_const.mul hn
  have hYc (ω : Ω) : Continuous (Y · ω) := continuous_const.mul (((V.2.2.1 ω).sub continuous_const).norm)
  have hY₀ (ω : Ω) : Y 0 ω=0 := by simp [Y,V.2.2.2]
  let τ := Semimart.hitTime Y 1
  have hτ : IsStoppingTime F (fun ω => (τ ω : WithTop ℝ≥0)) :=
    Semimart.isStoppingTime_hitTime hYm hYc 1
  have hτT (ω : Ω) : τ ω≤1 := Semimart.hitTime_le Y 1 ω
  have hnorm (ω : Ω) (t : ℝ≥0) (ht : t≤τ ω) : ‖V.1 t ω-z ω‖≤δ := by
    have hh := (pair_hitTime_bounds (mΩ := mΩ) hYc hY₀ (show (0:ℝ≥0)<1 from one_pos) ω).2 t ht
    rw [abs_of_nonneg (by dsimp [Y]; positivity)] at hh
    dsimp only [Y] at hh
    have hm := mul_le_mul_of_nonneg_left hh hδ.le
    rwa [← mul_assoc,mul_inv_cancel₀ hδ.ne',one_mul,mul_one] at hm
  refine ⟨X,hXm,hXa,fun ω => ⟨hXf ω,(hX0 ω).1,(hX0 ω).2⟩,τ,hτ,?_⟩
  filter_upwards [hV] with ω hv
  have hXinit : Monotone (fun i : a.Idx => (X ω).gap a i 0) := by
    have he (i : a.Idx) : (X ω).gap a i 0=(radialMarkedLift a (fun _ => z ω)).gap a i 0 := by
      simp only [X,Radial.gap,radialMarkedLift,V.2.2.2]
    intro i j hij
    change (X ω).gap a i 0≤(X ω).gap a j 0
    rw [he,he]
    exact hzOrd ω hij
  have hlocal := hv.restrict (hτT ω)
  have hstate (t : ℝ≥0) (ht : t≤τ ω) : markedRadialState a i₀ i₁ (X ω) t=V.1 t ω :=
    markedRadialState_lift a hi₀ hi₁ (V.1 · ω) t
      (fun i hi => markedLift_zero_regular_of_initial (V.2.2.1 ω) hlocal
        (fun j hj => by rw [V.2.2.2]; exact hzReg ω j hj) hG0 ht i hi)
  have hwin (t : ℝ≥0) (ht : t≤τ ω) := hwindow ω (X ω) t (by rw [hstate t ht]; exact hnorm ω t ht)
  have hsmall (t : ℝ≥0) (ht : t≤τ ω) : (V.1 t ω).1≤1/10 ∧ (V.1 t ω).2.1≤1/10 := by
    have h := hwin t ht
    have he := hstate t ht
    exact ⟨by rw [← he]; exact h.1.1,by rw [← he]; exact h.1.2⟩
  have hint (i : a.Idx) (hi : ¬(a.gap i=0 ∨ a.gap i=2*π)) (t : ℝ≥0) (ht : t≤τ ω) :
      (V.1 t ω).2.2.2 i-(V.1 t ω).2.2.1 ∈ Icc ε (2*π-ε) := by
    have h := (hwin t ht).2 i hi
    change (radialMarkedLift a (V.1 · ω)).gap a i t ∈ Icc ε (2*π-ε) at h
    simpa only [radialMarkedLift_gap,(not_or.1 hi).1,(not_or.1 hi).2,if_false] using h
  have hno (i : a.Idx) (t : ℝ≥0) (ht : t≤τ ω) : noCollisionTime ((X ω).gap a i) t :=
    (radialMarkedLift_noCollision (V.2.2.1 ω) (hlocal.restrict ht) hε
      (fun u hu => hsmall u (hu.trans ht)) (fun j hj u hu => hint j hj u (hu.trans ht))).2 i
  have heq (t : ℝ≥0) (ht : t≤τ ω) :=
    markedLift_equations_from_initial (V.2.2.1 ω) hlocal hReq hF hG0 hG hsmall hint t ht
  have horder := local_radial_order_from_initial (hXf ω) hXinit hno (fun i t ht => (heq t ht).1 i)
  have hτpos := (pair_hitTime_bounds (mΩ := mΩ) hYc hY₀ (show (0:ℝ≥0)<1 from one_pos) ω).1
  refine ⟨hτpos,hτT ω,fun t ht => ?_⟩
  have hrange := (radialMarkedLift_noCollision (V.2.2.1 ω) hlocal hε hsmall hint).1
  exact ⟨(ordered_cut_iff a (X ω) t).2 ⟨horder t ht,fun i => hrange i t ht⟩,
    markedLift_not_killed hρ₀ hρ₁ hε (hlocal.nonneg t ht) (hsmall t ht) (fun i hi => hint i hi t ht),
    fun i => ⟨hno i t ht,(heq t ht).1 i⟩,(heq t ht).2⟩

end IGBlueprint.Lib.N21_1Pair
