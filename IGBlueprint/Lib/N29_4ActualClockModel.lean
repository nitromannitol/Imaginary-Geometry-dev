import IGBlueprint.Lib.N29_4ClockModel
import IGBlueprint.Lib.N29_4StoppedAdapted
import IGBlueprint.Lib.N29_4FirstMomentBound
import IGBlueprint.Lib.N29_4MarkRead

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory Complex Metric
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N29_4
open IGBlueprint InteractingSLE InteractingSLE.Ito
open InteractingSLE.Sec6.Prop65

/-- Initial weighted position in the normalized first sine read. -/
def initialA (w : Word) : ℝ :=
  ((∑ i : Fin (w.atSide .left).length, ((w.atSide .left).get i).2*((w.atSide .left).get i).1)+
    (∑ i : Fin (w.atSide .right).length, ((w.atSide .right).get i).2*((w.atSide .right).get i).1))/2

theorem readA_zero {a : HalfPath} (ha : a.valid) {w : Word} (hw : w.legal) (e : ℝ) :
    readA a w 0 0 e = initialA w := by
  have hl : moment a w .left 0 = ∑ i : Fin (w.atSide .left).length,
      ((w.atSide .left).get i).2*((w.atSide .left).get i).1 := by
    unfold moment
    apply Finset.sum_congr rfl
    intro i _
    rw [(((n29_3 a ha).2.2.2.2.2.1 .left).2.2.2 _ (by
      simpa [Word.atSide,Side.select,Side.sign,Word.xL] using hw.1.2.1 i)).1]
  have hr : moment a w .right 0 = ∑ i : Fin (w.atSide .right).length,
      ((w.atSide .right).get i).2*((w.atSide .right).get i).1 := by
    unfold moment
    apply Finset.sum_congr rfl
    intro i _
    rw [(((n29_3 a ha).2.2.2.2.2.1 .right).2.2.2 _ (by
      simpa [Word.atSide,Side.select,Side.sign,Word.xR] using hw.1.2.2.2 i)).1]
  unfold readA initialA
  rw [hl,hr,((n29_3 a ha).2.2.2.2.2.1 .left).1,((n29_3 a ha).2.2.2.2.2.1 .right).1]
  ring

/-- The actual first sine martingale on any bounded safe stop gives a
continuous normalized capacity-time martingale, its capacity bracket,
and a sampled actual driver. -/
theorem actual_clock_model {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ} {X : Ω → HalfPath}
    {q : ℝ} (hq : 0 < q) {w : Word} (hw : w.legal) (b : ℝ)
    {V : Ω → ℝ≥0 → ℝ} {e : Ω → ℝ}
    {σ : Ω → WithTop ℝ≥0} (hσ : IsStoppingTime (usualAugmentation F P) σ) {T : ℝ≥0}
    (hσT : ∀ x, σ x ≤ T) {R E : ℝ} (hR : 0 < R) (hE : 0 ≤ E)
    (hgeom : ∀ᵐ x ∂P, (X x).valid ∧ Continuous (V x) ∧ V x 0 = 0 ∧ (X x).capContinuous (V x) ∧
      ∀ t : ℝ≥0, (t : WithTop ℝ≥0) ≤ σ x → (X x).track t ⊆ closedBall 0 R ∧
        fillH ((X x).track t) ⊆ closedBall 0 R ∧
        V x t ∈ Icc ((X x).edge .left t) ((X x).edge .right t) ∧ |e x| ≤ E)
    (hVa : ∀ t, ∃ v : Ω → ℝ, Measurable[usualAugmentation F P t] v ∧ (fun x => V x t) =ᵐ[P] v)
    {U Z : ℝ≥0 → Ω → ℝ} (hU : Martingale U (usualAugmentation F P) P)
    (hZ : Martingale Z (usualAugmentation F P) P)
    (hUZ : ∀ᵐ x ∂P, ∀ t, U t x = -(Real.sqrt q)⁻¹*(2*readA (X x) w (cutAt σ t x) (V x (cutAt σ t x)) (e x)) ∧
      Z t x = U t x^2-4*((X x).cap (cutAt σ t x) : ℝ)) :
    ∃ (G : Filtration ℝ≥0 mΩ) (B W : ℝ≥0 → Ω → ℝ) (C : Ω → ℝ≥0) (τ : ℝ≥0 → Ω → ℝ≥0),
      Martingale B G P ∧ Martingale (fun t x => B t x^2-min (t:ℝ) (C x:ℝ)) G P ∧
      StronglyAdapted G W ∧ IsStoppingTime G (fun x => (C x : WithTop ℝ≥0)) ∧
      (∀ x, Continuous (B · x)) ∧ (∀ x, Continuous (W · x)) ∧
      (∀ x, B 0 x = 0) ∧ (∀ x, W 0 x = 0) ∧
      (∀ t x, B t x = B (min t (C x)) x ∧ W t x = W (min t (C x)) x) ∧ (∀ t x, τ t x ≤ T) ∧
      ∀ᵐ x ∂P, C x = (X x).cap (cutAt σ T x) ∧ ∀ t,
        B t x = (readA (X x) w (cutAt σ (τ t x) x) (V x (cutAt σ (τ t x) x)) (e x)-initialA w)/Real.sqrt q ∧
        W t x = V x (cutAt σ (τ t x) x) ∧ (X x).cap (cutAt σ (τ t x) x) = min t (C x) := by
  let c := -(Real.sqrt q)⁻¹*initialA w
  let M := fun t x => -(1/2:ℝ)*U t x+c
  let N := fun t x => (1/4:ℝ)*Z t x-c*U t x+c^2
  let A := fun t x => ((X x).cap (cutAt σ t x) : ℝ)
  let Vst := fun t x => V x (cutAt σ t x)
  have hM : Martingale M (usualAugmentation F P) P := (hU.smul _).add (martingale_const _ _ _)
  have hN : Martingale N (usualAugmentation F P) P := ((hZ.smul _).sub (hU.smul _)).add (martingale_const _ _ _)
  have hVc : ∀ᵐ x ∂P, Continuous (Vst · x) := by
    filter_upwards [hgeom] with x hx
    exact hx.2.1.comp (cutAt_continuous σ (ne_top_of_le_ne_top WithTop.coe_ne_top (hσT x)))
  have hVsa := stopped_adapted_version hσ hVa
    (hgeom.mono fun x hx t ht => hx.2.1.continuousOn)
  obtain ⟨Vs,hVs,hVsc,hVse⟩ := continuous_adapted_version hVsa hVc
  let K := |(Real.sqrt q)⁻¹| *(2+absTotal w .left+absTotal w .right+2*E)*(8*R^2+2*wordRadius w R)+
    |chi q| *(32*R^2)
  have hg : ∀ᵐ x ∂P, Continuous (M · x) ∧ IsClockAt A (fun _ => T) x ∧
      Continuous (Vs · x) ∧ Vs 0 x = 0 ∧ M 0 x = 0 ∧
      (∀ s t, s ≤ t → A s x = A t x → Vs s x = Vs t x) ∧
      (∀ t, |M t x| ≤ (1/2)*K+|c| ∧ |A t x| ≤ R^2/2) ∧ ∀ t, N t x = M t x^2-A t x := by
    filter_upwards [hgeom,hUZ,hVse] with x hx he hv
    obtain ⟨ha,hW,hW0,hcap,hbound⟩ := hx
    have hcut := cutAt_continuous σ (ne_top_of_le_ne_top WithTop.coe_ne_top (hσT x))
    have hm : Monotone (fun t => cutAt σ t x) := fun s t hst => WithTop.coe_le_coe.1 (by
      rw [coe_cutAt,coe_cutAt]; exact min_le_min_right _ (WithTop.coe_le_coe.2 hst))
    have hzero : cutAt σ 0 x = 0 := by apply WithTop.coe_injective; rw [coe_cutAt]; simp
    have hstop (t : ℝ≥0) (ht : T ≤ t) : cutAt σ t x = cutAt σ T x := by
      apply WithTop.coe_injective
      rw [coe_cutAt,coe_cutAt,min_eq_right ((hσT x).trans (WithTop.coe_le_coe.2 ht)),min_eq_right (hσT x)]
    have hUc : Continuous (U · x) := (continuous_const.mul (continuous_const.mul
      ((readA_continuous ha hw hW (e x)).comp hcut))).congr fun t => (he t).1.symm
    refine ⟨continuous_const.mul hUc |>.add continuous_const,⟨?_,?_,?_,?_⟩,hVsc x,?_,?_,?_,?_,?_⟩
    · exact NNReal.continuous_coe.comp ((n29_3 (X x) ha).2.2.1.comp hcut)
    · exact fun s t hst => by exact_mod_cast (n29_3 (X x) ha).2.2.2.1 (hm hst)
    · dsimp [A]; rw [hzero,(n29_3 (X x) ha).2.1,NNReal.coe_zero]
    · intro t ht; dsimp [A]; rw [hstop t ht]
    · rw [hv 0]; change V x (cutAt σ 0 x) = 0
      rw [hzero,hW0]
    · dsimp [M,c]; rw [(he 0).1,hzero,hW0,readA_zero ha hw]; ring
    · intro s t hst h
      obtain ⟨v,hvc,hV⟩ := hcap
      rw [hv s,hv t]
      change V x (cutAt σ s x) = V x (cutAt σ t x)
      rw [hV]
      exact congrArg v (NNReal.coe_injective h)
    · intro t
      obtain ⟨ht,hK,hV,heE⟩ := hbound (cutAt σ t x) (by rw [coe_cutAt]; exact min_le_right _ _)
      refine ⟨?_,?_⟩
      · have h := first_moment_bound ha _ q hw b _ _ hR hK ht hV heE
        dsimp [M]; refine (abs_add_le _ _).trans ?_
        rw [abs_mul,abs_of_nonpos (by norm_num : -(1/2:ℝ) ≤ 0),neg_neg]
        rw [(he t).1]
        exact add_le_add (mul_le_mul_of_nonneg_left h (show 0 ≤ (1/2:ℝ) by norm_num)) le_rfl
      · dsimp [A]; rw [abs_of_nonneg (by positivity)]; exact cap_le_half_radius_sq ha _ hK
    · intro t
      dsimp [M,N,A]; rw [(he t).2]; ring
  obtain ⟨G,B,W,C,τ,hB,hB2,hWa,hC,hBc,hWc,hB0,hW0,hstop,hτb,hEq⟩ := bounded_clock_model hM hN hVs hg
  refine ⟨G,B,W,C,τ,hB,hB2,hWa,hC,hBc,hWc,hB0,hW0,hstop,hτb,?_⟩
  filter_upwards [hEq,hUZ,hVse] with x hx he hv
  refine ⟨NNReal.coe_injective hx.1,fun t => ?_⟩
  refine ⟨?_,(hx.2 t).2.1.trans (hv (τ t x)),?_⟩
  · rw [(hx.2 t).1]
    dsimp [M,c]; rw [(he (τ t x)).1]; ring
  · apply NNReal.coe_injective
    simpa [A,NNReal.coe_min,hx.1] using (hx.2 t).2.2

end IGBlueprint.Lib.N29_4
