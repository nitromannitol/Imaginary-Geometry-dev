import IGBlueprint.Lib.N29_4TerminalClock
import IGBlueprint.Lib.N29_4BracketPatch

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N29_4
open InteractingSLE InteractingSLE.Ito InteractingSLE.Ito.GenCont InteractingSLE.Sec6.Prop65
open MathFin.LevyQuadraticSums

/-- A bounded stopped actual martingale and driver admit simultaneous
continuous capacity-time versions in a filtration where the terminal
capacity is a stopping time. -/
theorem bounded_clock_model {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ} {M N A V : ℝ≥0 → Ω → ℝ}
    (hM : Martingale M (usualAugmentation F P) P) (hN : Martingale N (usualAugmentation F P) P)
    (hVa : StronglyAdapted (usualAugmentation F P) V)
    {K L : ℝ} {T : ℝ≥0}
    (hg : ∀ᵐ x ∂P, Continuous (M · x) ∧ IsClockAt A (fun _ => T) x ∧
      Continuous (V · x) ∧ V 0 x = 0 ∧ M 0 x = 0 ∧
      (∀ s t, s ≤ t → A s x = A t x → V s x = V t x) ∧
      (∀ t, |M t x| ≤ K ∧ |A t x| ≤ L) ∧ ∀ t, N t x = M t x^2-A t x) :
    ∃ (G : Filtration ℝ≥0 mΩ) (B W : ℝ≥0 → Ω → ℝ) (C : Ω → ℝ≥0)
      (τ : ℝ≥0 → Ω → ℝ≥0),
      Martingale B G P ∧ Martingale (fun t x => B t x^2-min (t:ℝ) (C x:ℝ)) G P ∧
      StronglyAdapted G W ∧ IsStoppingTime G (fun x => (C x : WithTop ℝ≥0)) ∧
      (∀ x, Continuous (B · x)) ∧ (∀ x, Continuous (W · x)) ∧
      (∀ x, B 0 x = 0) ∧ (∀ x, W 0 x = 0) ∧
      (∀ t x, B t x = B (min t (C x)) x ∧ W t x = W (min t (C x)) x) ∧
      (∀ t x, τ t x ≤ T) ∧
      (∀ᵐ x ∂P, (C x : ℝ) = A T x ∧ ∀ t,
        B t x = M (τ t x) x ∧ W t x = V (τ t x) x ∧ A (τ t x) x = min (t:ℝ) (A T x)) := by
  have hg' : ∀ᵐ x ∂P, Continuous (M · x) ∧ Continuous (A · x) ∧ Monotone (A · x) ∧
      (∀ t, |M t x| ≤ K ∧ |A t x| ≤ L) ∧ ∀ t, N t x = M t x^2-A t x :=
    hg.mono fun x hx => ⟨hx.1,hx.2.1.cont,hx.2.1.mono,hx.2.2.2.2.2.2.1,hx.2.2.2.2.2.2.2⟩
  obtain ⟨M₁,A₁,hM₁,hN₁,hMc,hAc,hAm,hMb,hAb,hEq⟩ := bounded_bracket_version hM hN hg'
  have hflat := martingale_flat_of_bracket hM₁ hN₁ hMc hAc hAm hMb hAb
  let good : Set Ω := {x | IsClockAt A₁ (fun _ => T) x ∧ Continuous (V · x) ∧ V 0 x = 0 ∧ M₁ 0 x = 0 ∧
    (∀ s t, s ≤ t → A₁ s x = A₁ t x → V s x = V t x) ∧
    (∀ s t, s ≤ t → A₁ s x = A₁ t x → M₁ s x = M₁ t x)}
  have hgood : ∀ᵐ x ∂P, x ∈ good := by
    filter_upwards [hg,hEq,hflat] with x hx he hf
    refine ⟨⟨hAc x,hAm x,?_,?_⟩,hx.2.2.1,hx.2.2.2.1,?_,?_,hf⟩
    · rw [(he 0).2]; exact hx.2.1.zero
    · intro t ht
      rw [(he t).2,(he T).2]; exact hx.2.1.stop t ht
    · rw [(he 0).1]; exact hx.2.2.2.2.1
    · intro s t hst ha
      rw [(he s).2,(he t).2] at ha
      exact hx.2.2.2.2.2.1 s t hst ha
  let bad := toMeasurable P goodᶜ
  let E := badᶜ
  have hbad : P bad = 0 := by dsimp [bad]; rw [measure_toMeasurable]; exact ae_iff.1 hgood
  have hEm : MeasurableSet[usualAugmentation F P 0] E :=
    (measurableSet_usualAugmentation_of_null (measurableSet_toMeasurable P goodᶜ) hbad 0).compl
  have hE (x : Ω) (hx : x ∈ E) : x ∈ good := by
    by_contra hn; exact hx (subset_toMeasurable _ _ hn)
  have hEae : ∀ᵐ x ∂P, x ∈ E := by rw [ae_iff]; simpa [E] using hbad
  let U := fun t => E.indicator (M₁ t)
  let D := fun t => E.indicator (A₁ t)
  let V' := fun t => E.indicator (V t)
  have hU := Sec2.T24Bridge.martingale_indicator_initial hM₁ hEm
  have hU2 : Martingale (fun t x => U t x^2-D t x) (usualAugmentation F P) P := by
    convert Sec2.T24Bridge.martingale_indicator_initial hN₁ hEm using 1
    funext t x
    by_cases hx : x ∈ E <;> simp [U,D,hx]
  have hV'a : StronglyAdapted (usualAugmentation F P) V' :=
    fun t => (hVa t).indicator ((usualAugmentation F P).mono zero_le _ hEm)
  have hUc (x : Ω) : Continuous (U · x) := by
    by_cases hx : x ∈ E
    · simpa [U,hx] using hMc x
    · simpa [U,hx] using (continuous_const : Continuous (fun _ : ℝ≥0 => (0:ℝ)))
  have hVc (x : Ω) : Continuous (V' · x) := by
    by_cases hx : x ∈ E
    · simpa [V',hx] using (hE x hx).2.1
    · simpa [V',hx] using (continuous_const : Continuous (fun _ : ℝ≥0 => (0:ℝ)))
  have hD (x : Ω) : IsClockAt D (fun _ => T) x := by
    by_cases hx : x ∈ E
    · have hc := (hE x hx).1
      exact ⟨by simpa [D,hx] using hc.cont,by simpa [D,hx] using hc.mono,
        by simpa [D,hx] using hc.zero,by simpa [D,hx] using hc.stop⟩
    · exact ⟨by simpa [D,hx] using (continuous_const : Continuous (fun _ : ℝ≥0 => (0:ℝ))),
        by simpa [D,hx] using (monotone_const : Monotone (fun _ : ℝ≥0 => (0:ℝ))),by simp [D,hx],by simp [D,hx]⟩
  have hUflat (x : Ω) (s t : ℝ≥0) (hst : s ≤ t) (he : D s x = D t x) : U s x = U t x := by
    by_cases hx : x ∈ E
    · simp only [D,indicator_of_mem hx] at he
      simpa [U,hx] using (hE x hx).2.2.2.2.2 s t hst he
    · simp [U,hx]
  have hVflat (x : Ω) (s t : ℝ≥0) (hst : s ≤ t) (he : D s x = D t x) : V' s x = V' t x := by
    by_cases hx : x ∈ E
    · simp only [D,indicator_of_mem hx] at he
      simpa [V',hx] using (hE x hx).2.2.2.2.1 s t hst he
    · simp [V',hx]
  have hU0 (x : Ω) : U 0 x = 0 := by
    by_cases hx : x ∈ E
    · simpa [U,hx] using (hE x hx).2.2.2.1
    · simp [U,hx]
  have hV0 (x : Ω) : V' 0 x = 0 := by
    by_cases hx : x ∈ E
    · simpa [V',hx] using (hE x hx).2.2.1
    · simp [V',hx]
  obtain ⟨τ,hτ,hm,hτb,hclock,hB,hB2⟩ := bounded_bracket_sampling hU hU2 hUc hD
  let G₀ := samplingFiltration hτ hm
  let G := usualAugmentation G₀ P
  let C := fun x => (D T x).toNNReal
  have hC (x : Ω) : (C x : ℝ) = D T x := Real.coe_toNNReal _ (by
    have h : D 0 x ≤ D T x := (hD x).mono zero_le; rwa [(hD x).zero] at h)
  have hBc := continuous_readAt_clock hD hUc hUflat hclock
  have hWc := continuous_readAt_clock hD hVc hVflat hclock
  have hG₀ := sampled_nullAugmented_eq hτ hm (P := P)
  have hM' : Martingale (readAt U τ) (nullAugmented G₀ P) P := hG₀.symm ▸ hB
  have hM2' : Martingale (fun t x => readAt U τ t x^2-min (t:ℝ) (D T x)) (nullAugmented G₀ P) P :=
    hG₀.symm ▸ hB2
  have hUb (t : ℝ≥0) (x : Ω) : |U t x| ≤ max K 0 := by
    by_cases hx : x ∈ E
    · simpa [U,hx] using hMb t x
    · simp [U,hx]
  have hDb (t : ℝ≥0) (x : Ω) : |D t x| ≤ max L 0 := by
    by_cases hx : x ∈ E
    · simpa [D,hx] using hAb t x
    · simp [D,hx]
  have hB' := bounded_martingale_usual hM' hBc (ae_of_all _ fun x t => hUb (τ t x) x)
  have hB2' := bounded_martingale_usual hM2' (fun x => ((hBc x).pow 2).sub
    (NNReal.continuous_coe.min continuous_const)) (C := (max K 0)^2+max L 0)
    (ae_of_all _ fun x t => by
      rw [←hclock t x]
      refine (abs_sub _ _).trans (add_le_add ?_ (hDb (τ t x) x))
      rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hUb (τ t x) x) 2)
  refine ⟨G,readAt U τ,readAt V' τ,C,τ,hB',?_,
    (fun t => (stronglyAdapted_readAt hV'a hVc hτ hm t).mono (le_usualAugmentation G₀ P t)),
    terminal_clock_stopping (stronglyAdapted_of_martingale_sq_sub hU hU2) hD hτ hm hclock,
    hBc,hWc,?_,?_,?_,hτb,?_⟩
  · simpa only [hC] using hB2'
  · intro x
    have he : D (τ 0 x) x = D 0 x := by rw [hclock,(hD x).zero,NNReal.coe_zero,min_eq_left]; exact (hC x) ▸ NNReal.coe_nonneg _
    exact (hUflat x 0 _ zero_le he.symm).symm.trans (hU0 x)
  · intro x
    have he : D (τ 0 x) x = D 0 x := by rw [hclock,(hD x).zero,NNReal.coe_zero,min_eq_left]; exact (hC x) ▸ NNReal.coe_nonneg _
    exact (hVflat x 0 _ zero_le he.symm).symm.trans (hV0 x)
  · intro t x
    have he : D (τ t x) x = D (τ (min t (C x)) x) x := by
      rw [hclock,hclock,NNReal.coe_min,hC,min_assoc,min_self]
    have ht' := hm x (min_le_left t (C x))
    exact ⟨(hUflat x _ _ ht' he.symm).symm,(hVflat x _ _ ht' he.symm).symm⟩
  · filter_upwards [hEq,hEae] with x hx hxE
    refine ⟨?_,fun t => ⟨?_,?_,?_⟩⟩
    · rw [hC]; simpa [D,hxE] using (hx T).2
    · simpa [readAt,U,hxE] using (hx (τ t x)).1
    · simp [readAt,V',hxE]
    · have h := hclock t x
      simp only [D,indicator_of_mem hxE] at h
      rw [(hx (τ t x)).2,(hx T).2] at h
      exact h

end IGBlueprint.Lib.N29_4
