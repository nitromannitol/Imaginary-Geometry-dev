import IGBlueprint.Lib.N21_1PairMarkedEntrance
import IGBlueprint.Lib.N21_1PairMarkedLiftEquation
import IGBlueprint.Lib.N21_1PairLocalOrder
import IGBlueprint.Lib.N21_1PairCodeAt

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory InteractingSLE
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N21_1Pair

/-- A live frozen word with both endpoints initially occupied has a
strong local radial solution on a positive observing window, using
the original Brownian motion and retaining every labelled force. -/
theorem exists_radial_corner_window {Ω : Type} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ}
    {q μ : ℝ} (hq : 0<q) {a : CircleWord} (ha : a.ordered) (haK : ¬a.killed)
    {i₀ i₁ : a.Idx} (hi₀ : a.gap i₀=0) (hi₁ : a.gap i₁=2*π)
    {B : ℝ≥0 → Ω → ℝ} (hB : IsFilteredBrownianReal F B P)
    (hBc : ∀ ω, Continuous (B · ω)) (hB₀ : ∀ ω, B 0 ω=0)
    (hnull : ∀ S : Set Ω, MeasurableSet S → P S=0 → MeasurableSet[F 0] S) :
    ∃ X : Ω → Radial, Measurable X ∧ Adapted F (fun t ω => (X ω).past t) ∧
      (∀ ω, (X ω).frozen a) ∧ ∃ τ : Ω → ℝ≥0, IsStoppingTime F (fun ω => (τ ω : WithTop ℝ≥0)) ∧
        ∀ᵐ ω ∂P, 0<τ ω ∧ τ ω≤1 ∧ (X ω).frozen a ∧
          ∀ t ≤ τ ω, ((X ω).atCut a t).ordered ∧ ¬((X ω).atCut a t).killed ∧
            (∀ i : a.Idx, noCollisionTime ((X ω).gap a i) t ∧
              (X ω).V i.val t=a.v i+cotInt ((X ω).gap a i) t) ∧
            (X ω).W t=a.w+Real.sqrt q*B t ω+q*μ*t-
              (∑ i : a.Idx, a.ρ i*cotInt ((X ω).gap a i) t)/2 := by
  have hρ : -2<a.atGap 0 ∧ -2<a.atGap (2*π) := by simpa [CircleWord.killed,not_or,not_le] using haK
  obtain ⟨ε,δ,hε,hεπ,hδ,hδsmall,hwindow⟩ := markedRadial_small_window ha
  obtain ⟨dr,hF,hG0,hG⟩ := exists_markedRadialDrifts a hε hεπ
  obtain ⟨R,hR,hRb,hReq,hRp⟩ := exists_extended_cot_remainder
  let z := markedRadialStart a
  obtain ⟨V,hV⟩ := exists_marked_corner (μ := μ) hq hρ.1 hρ.2 hnull hB hBc hB₀ dr hR hRb hRp z.2.2
    (T := (1:ℝ≥0)) one_pos
  have hV0 (ω : Ω) : V.1 0 ω=z := V.2.2.2 ω
  let X (ω : Ω) := radialMarkedLift a (V.1 · ω)
  have hm (t : ℝ≥0) : Measurable (V.1 t) := (V.2.1 t).mono (F.le t) le_rfl
  have hXm : Measurable X := measurable_radialMarkedLift a (V := V.1) hm V.2.2.1
  have hXfrozen (ω : Ω) : (X ω).frozen a := radialMarkedLift_frozen a (V.2.2.1 ω)
  have hXa : Adapted F (fun t ω => (X ω).past t) := adapted_radialMarkedLift a V.2.1
  let Y (t : ℝ≥0) (ω : Ω) := δ⁻¹*‖V.1 t ω-z‖
  have hYm (t : ℝ≥0) : Measurable[F t] (Y t) := by
    have hz : Measurable[F t] (fun ω => V.1 t ω-z) := (V.2.1 t).sub_const z
    have hn : Measurable[F t] (fun ω => ‖V.1 t ω-z‖) := continuous_norm.measurable.comp hz
    exact measurable_const.mul hn
  have hYc (ω : Ω) : Continuous (Y · ω) := continuous_const.mul (((V.2.2.1 ω).sub continuous_const).norm)
  have hY₀ (ω : Ω) : Y 0 ω=0 := by simp [Y,hV0 ω]
  let τ := Semimart.hitTime Y 1
  have hτ : IsStoppingTime F (fun ω => (τ ω : WithTop ℝ≥0)) :=
    Semimart.isStoppingTime_hitTime hYm hYc 1
  have hτT (ω : Ω) : τ ω≤1 := Semimart.hitTime_le Y 1 ω
  have hnorm (ω : Ω) (t : ℝ≥0) (ht : t≤τ ω) : ‖V.1 t ω-z‖≤δ := by
    have hh := (pair_hitTime_bounds (mΩ := mΩ) hYc hY₀ (show (0:ℝ≥0)<1 from one_pos) ω).2 t ht
    rw [abs_of_nonneg (by dsimp [Y]; positivity)] at hh
    dsimp only [Y] at hh
    have hm := mul_le_mul_of_nonneg_left hh hδ.le
    rwa [← mul_assoc,mul_inv_cancel₀ hδ.ne',one_mul,mul_one] at hm
  refine ⟨X,hXm,hXa,hXfrozen,τ,hτ,?_⟩
  filter_upwards [hV] with ω hv
  have hXf : (X ω).frozen a := hXfrozen ω
  have hinit := radialMarkedLift_initial a (V := fun t => V.1 t ω) (hV0 ω)
  have hXinit (i : a.Idx) : (X ω).gap a i 0=a.gap i := by
    simp only [X,Radial.gap,CircleWord.gap,hinit.1,hinit.2]
  have hlocal := hv.restrict (hτT ω)
  have hstate (t : ℝ≥0) (ht : t≤τ ω) :
      markedRadialState a i₀ i₁ (X ω) t=V.1 t ω :=
    markedRadialState_lift a hi₀ hi₁ (V.1 · ω) t
      (fun i hi => markedLift_zero_regular (V.2.2.1 ω) hlocal (hV0 ω) hG0 ht i hi)
  have hwin (t : ℝ≥0) (ht : t≤τ ω) := hwindow i₀ i₁ (X ω) t
    (by rw [hstate t ht]; exact hnorm ω t ht)
  have hsmall (t : ℝ≥0) (ht : t≤τ ω) :
      (V.1 t ω).1≤1/10 ∧ (V.1 t ω).2.1≤1/10 := by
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
    markedLift_equations (V.2.2.1 ω) hlocal (hV0 ω) hReq hF hG0 hG hsmall hint t ht
  have horder := local_radial_order hXf hXinit ha hno (fun i t ht => (heq t ht).1 i)
  have hτpos := (pair_hitTime_bounds (mΩ := mΩ) hYc hY₀ (show (0:ℝ≥0)<1 from one_pos) ω).1
  refine ⟨hτpos,hτT ω,hXf,fun t ht => ?_⟩
  have hrange := (radialMarkedLift_noCollision (V.2.2.1 ω) hlocal hε hsmall hint).1
  exact ⟨(ordered_cut_iff a (X ω) t).2 ⟨horder t ht,fun i => hrange i t ht⟩,
    markedLift_not_killed hρ.1 hρ.2 hε (hlocal.nonneg t ht) (hsmall t ht) (fun i hi => hint i hi t ht),
    fun i => ⟨hno i t ht,(heq t ht).1 i⟩,(heq t ht).2⟩

end IGBlueprint.Lib.N21_1Pair
