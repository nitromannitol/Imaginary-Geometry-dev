import IGBlueprint.Lib.N21_1PairMarkedEntrance
import IGBlueprint.Lib.N21_1PairRadialWindow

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
  have hzReg (i : a.Idx) (hi : a.gap i=0 ∨ a.gap i=2*π) : z.2.2.2 i=0 := by
    simp [z,markedRadialStart,hi]
  have hzinit := radialMarkedLift_initial a (V := fun _ => z) rfl
  have hzOrd : Monotone (fun i : a.Idx => (radialMarkedLift a (fun _ => z)).gap a i 0) := by
    have he (i : a.Idx) : (radialMarkedLift a (fun _ => z)).gap a i 0=a.gap i := by
      simp only [Radial.gap,CircleWord.gap,hzinit.1,hzinit.2]
    intro i j hij
    change (radialMarkedLift a (fun _ => z)).gap a i 0≤(radialMarkedLift a (fun _ => z)).gap a j 0
    rw [he,he]
    exact ha.1 hij
  obtain ⟨X,hXm,hXa,hX0,τ,hτ,hX⟩ :=
    radial_window_of_marked hρ.1 hρ.2 hi₀ hi₁ hε hδ hReq hF hG0 hG
      (z := fun _ => z) measurable_const (fun _ => hwindow i₀ i₁)
      (fun _ i hi => hzReg i hi) (fun _ => hzOrd) V hV
  refine ⟨X,hXm,hXa,fun ω => (hX0 ω).1,τ,hτ,?_⟩
  filter_upwards [hX] with ω hX'
  have hw₀ : (X ω).W 0=a.w := (hX0 ω).2.1.trans hzinit.1
  have hv₀ (i : a.Idx) : (X ω).V i.val 0=a.v i :=
    ((hX0 ω).2.2 i.val).trans (hzinit.2 i)
  refine ⟨hX'.1,hX'.2.1,(hX0 ω).1,fun t ht => ?_⟩
  obtain ⟨he,hk,hv,hw⟩ := hX'.2.2 t ht
  exact ⟨he,hk,fun i => ⟨(hv i).1,by simpa only [hv₀ i] using (hv i).2⟩,
    by simpa only [hw₀] using hw⟩

end IGBlueprint.Lib.N21_1Pair
