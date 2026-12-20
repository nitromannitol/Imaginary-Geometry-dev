import IGBlueprint.Lib.N21_1PairExtendedData
import IGBlueprint.Lib.N21_1PairExpectation
import IGBlueprint.Lib.N21_1PairFiniteGrid

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory InteractingSLE
open scoped NNReal Real

namespace IGBlueprint.Lib.N21_1Pair

open IGBlueprint.Lib.StrongW IGBlueprint.Lib.Semimart

/-- The localizing region for extended pair solutions. Its upper bound N
is arbitrary and does not enter the generator constant. -/
def extendedRegO (δ m N : ℝ) : Set (ℝ × ℝ × ℝ × ℝ × ℝ × ℝ) :=
  {p | p.1 < N ∧ p.2.1 < N ∧ p.2.2.1 < N ∧ p.2.2.2.1 < N ∧
    |p.1-p.2.1|+|p.2.2.1-p.2.2.2.1| < δ*pS p.1 p.2.1 p.2.2.1 p.2.2.2.1 ∧
    m < pS p.1 p.2.1 p.2.2.1 p.2.2.2.1 ∧ |p.2.2.2.2.1| < N ∧ |p.2.2.2.2.2| < N}

def extendedRegK (δ m N : ℝ) : Set (ℝ × ℝ × ℝ × ℝ × ℝ × ℝ) :=
  {p | p.1 ≤ N ∧ p.2.1 ≤ N ∧ p.2.2.1 ≤ N ∧ p.2.2.2.1 ≤ N ∧
    |p.1-p.2.1|+|p.2.2.1-p.2.2.2.1| ≤ δ*pS p.1 p.2.1 p.2.2.1 p.2.2.2.1 ∧
    m ≤ pS p.1 p.2.1 p.2.2.1 p.2.2.2.1 ∧ |p.2.2.2.2.1| ≤ N ∧ |p.2.2.2.2.2| ≤ N}

theorem isOpen_extendedRegO (δ m N : ℝ) : IsOpen (extendedRegO δ m N) := by
  simp only [extendedRegO,Set.ofPred_and]
  unfold pS
  repeat' apply IsOpen.inter
  all_goals exact isOpen_lt (by fun_prop) (by fun_prop)

theorem isClosed_extendedRegK (δ m N : ℝ) : IsClosed (extendedRegK δ m N) := by
  simp only [extendedRegK,Set.ofPred_and]
  unfold pS
  repeat' apply IsClosed.inter
  all_goals exact isClosed_le (by fun_prop) (by fun_prop)

theorem extendedRegO_subset_extendedRegK (δ m N : ℝ) : extendedRegO δ m N ⊆ extendedRegK δ m N :=
  fun _ hp => ⟨hp.1.le,hp.2.1.le,hp.2.2.1.le,hp.2.2.2.1.le,hp.2.2.2.2.1.le,
    hp.2.2.2.2.2.1.le,hp.2.2.2.2.2.2.1.le,hp.2.2.2.2.2.2.2.le⟩

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {𝓕 : Filtration ℝ≥0 mΩ}

/-- The first separation or localization exit on the original clock,
capped by a common stopping time. -/
def extendedPairExit (M x₁ x₂ y₁ y₂ W₁ W₂ : ℝ≥0 → Ω → ℝ) (δ m N : ℝ)
    (T : ℝ≥0) (ξ : Ω → ℝ≥0) (ω : Ω) : ℝ≥0 :=
  min (hittingBtwn (pairSt M x₁ x₂ y₁ y₂ W₁ W₂) (extendedRegO δ m N)ᶜ 0 T ω) (ξ ω)

/-- The stopped expectation inequality for extended solutions. Exceptional
samples on which the extended equation fails are stopped at zero using a
measurable initial null-event envelope. The generator constant is
independent of the finite width and localization cutoffs. -/
theorem extended_pair_integral_cost_le {q μ l r : ℝ} (hl : -2 < l) (hr : -2 < r)
    (w : Wts r l) {R : ℝ → ℝ} (hRb : ∀ x, |R x| ≤ 5) (hRc : Continuous R)
    {δ' K : ℝ} (hK0 : 0 ≤ K) (hK : w.GenBound (extendedK q μ l r) K)
    (hcond : ∀ x₁ x₂ y₁ y₂ W₁ W₂ : ℝ, 0 < x₁ → 0 < x₂ → 0 < y₁ → 0 < y₂ →
      |x₁-x₂|+|y₁-y₂| ≤ δ'*pS x₁ x₂ y₁ y₂ →
      w.Cond (extendedK q μ l r) (pS x₁ x₂ y₁ y₂) (extendedσ q μ l r R x₁ x₂ y₁ y₂)
        ((x₁+x₂)/2) (extendedμ q μ l r R x₁ x₂ y₁ y₂) |x₁-x₂| |y₁-y₂| |W₁-W₂|
        (sgnDens (x₁-x₂) (extendedDx q μ l r R x₁ y₁-extendedDx q μ l r R x₂ y₂))
        (sgnDens (y₁-y₂) (extendedDy q μ l r R x₁ y₁-extendedDy q μ l r R x₂ y₂))
        (sgnDens (W₁-W₂) (extendedDW q μ l r R x₁ y₁-extendedDW q μ l r R x₂ y₂))
        (1/(x₁*x₂)) (1/(y₁*y₂)))
    {B M x₁ x₂ y₁ y₂ W₁ W₂ : ℝ≥0 → Ω → ℝ}
    (hM : ∀ t ω, M t ω = Real.sqrt q*B t ω) (hB0 : ∀ ω, B 0 ω = 0)
    (hmart : Martingale M 𝓕 P)
    (had : StronglyAdapted 𝓕 x₁ ∧ StronglyAdapted 𝓕 x₂ ∧ StronglyAdapted 𝓕 y₁ ∧
      StronglyAdapted 𝓕 y₂ ∧ StronglyAdapted 𝓕 W₁ ∧ StronglyAdapted 𝓕 W₂)
    (hcont : ∀ ω, Continuous (M · ω) ∧ Continuous (x₁ · ω) ∧ Continuous (x₂ · ω) ∧
      Continuous (y₁ · ω) ∧ Continuous (y₂ · ω) ∧ Continuous (W₁ · ω) ∧ Continuous (W₂ · ω))
    (hnull : ∀ A : Set Ω, MeasurableSet A → P A = 0 → MeasurableSet[𝓕 0] A)
    {m N : ℝ} (hm : 0 < m) (hN : 0 ≤ N) {T : ℝ≥0} {ξ : Ω → ℝ≥0}
    (hξ : IsStoppingTime 𝓕 fun ω => (ξ ω : WithTop ℝ≥0))
    (hinit : ∀ ω, pairSt M x₁ x₂ y₁ y₂ W₁ W₂ 0 ω ∈ extendedRegO δ' m N)
    (hinitPos : ∀ ω, 0 ≤ x₁ 0 ω ∧ 0 ≤ x₂ 0 ω ∧ 0 ≤ y₁ 0 ω ∧ 0 ≤ y₂ 0 ω)
    (hpath : ∀ᵐ ω ∂P, ExtendedPairPath q μ l r R (B · ω) (x₁ · ω) (y₁ · ω) (W₁ · ω) T ∧
      ExtendedPairPath q μ l r R (B · ω) (x₂ · ω) (y₂ · ω) (W₂ · ω) T)
    (t : ℝ≥0) :
    let τ := extendedPairExit M x₁ x₂ y₁ y₂ W₁ W₂ δ' m N T ξ
    Integrable (fun ω => pairCost w x₁ x₂ y₁ y₂ W₁ W₂ (min t (τ ω)) ω) P ∧
    (∫ ω, pairCost w x₁ x₂ y₁ y₂ W₁ W₂ (min t (τ ω)) ω ∂P) ≤
      Real.exp (K*t)*(∫ ω, pairCost w x₁ x₂ y₁ y₂ W₁ W₂ 0 ω ∂P) := by
  classical
  let G (ω : Ω) := ExtendedPairPath q μ l r R (B · ω) (x₁ · ω) (y₁ · ω) (W₁ · ω) T ∧
    ExtendedPairPath q μ l r R (B · ω) (x₂ · ω) (y₂ · ω) (W₂ · ω) T
  let A := (toMeasurable P {ω | ¬G ω})ᶜ
  have hAm : MeasurableSet A := (measurableSet_toMeasurable _ _).compl
  have hAa : ∀ᵐ ω ∂P, ω ∈ A := by
    rw [ae_iff,show {ω | ω ∉ A} = toMeasurable P {ω | ¬G ω} by ext ω; simp [A],measure_toMeasurable]
    exact ae_iff.1 hpath
  have hA0 : MeasurableSet[𝓕 0] A := by
    simpa only [compl_compl] using (hnull Aᶜ hAm.compl (ae_iff.1 hAa)).compl
  have hAg (ω : Ω) (hω : ω ∈ A) : G ω := by
    by_contra he
    exact hω (subset_toMeasurable P _ he)
  let τ := extendedPairExit M x₁ x₂ y₁ y₂ W₁ W₂ δ' m N T ξ
  let τ' (ω : Ω) := if ω ∈ A then τ ω else 0
  have hStc (ω : Ω) : Continuous (fun u => pairSt M x₁ x₂ y₁ y₂ W₁ W₂ u ω) := by
    obtain ⟨cM,c1,c2,c3,c4,c5,c6⟩ := hcont ω
    exact c1.prodMk (c2.prodMk (c3.prodMk (c4.prodMk (cM.prodMk (c5.sub c6)))))
  have hStm : Adapted 𝓕 (pairSt M x₁ x₂ y₁ y₂ W₁ W₂) := fun t => by
    obtain ⟨a1,a2,a3,a4,a5,a6⟩ := had
    exact (a1 t).measurable.prodMk ((a2 t).measurable.prodMk ((a3 t).measurable.prodMk
      ((a4 t).measurable.prodMk ((hmart.1 t).measurable.prodMk ((a5 t).measurable.sub (a6 t).measurable)))))
  have hτ : IsStoppingTime 𝓕 fun ω => (τ ω : WithTop ℝ≥0) := by
    have hh := isStoppingTime_exit hStm hStc (isOpen_extendedRegO δ' m N).isClosed_compl T
    have he : (fun ω => (τ ω : WithTop ℝ≥0)) =
        fun ω => min ((hittingBtwn (pairSt M x₁ x₂ y₁ y₂ W₁ W₂) (extendedRegO δ' m N)ᶜ 0 T ω : ℝ≥0) :
          WithTop ℝ≥0) (ξ ω : WithTop ℝ≥0) := funext fun ω => WithTop.coe_min _ _
    rw [he]
    exact hh.min hξ
  have hτ' : IsStoppingTime 𝓕 fun ω => (τ' ω : WithTop ℝ≥0) := by
    intro t
    have he : {ω | (τ' ω : WithTop ℝ≥0) ≤ t} =
        (A ∩ {ω | (τ ω : WithTop ℝ≥0) ≤ t}) ∪ Aᶜ := by
      ext ω
      by_cases hw : ω ∈ A
      · simp [τ',hw]
      · simp [τ',hw]
        exact WithTop.coe_le_coe.2 zero_le
    rw [he]
    exact ((𝓕.mono zero_le _ hA0).inter (hτ t)).union (𝓕.mono zero_le _ hA0.compl)
  have hτT (ω : Ω) : τ ω ≤ T := (min_le_left _ _).trans (hittingBtwn_le ω)
  have hτ'T (ω : Ω) : (τ' ω : ℝ) ≤ T := by
    by_cases hω : ω ∈ A
    · simp only [τ',hω,if_true]
      exact NNReal.coe_le_coe.2 (hτT ω)
    · simp [τ',hω,T.2]
  have hO (ω : Ω) (s : ℝ≥0) (hs : s < τ ω) :
      pairSt M x₁ x₂ y₁ y₂ W₁ W₂ s ω ∈ extendedRegO δ' m N := by
    have hh := notMem_of_lt_hittingBtwn (lt_of_lt_of_le hs (min_le_left _ _)) (zero_le : (0:ℝ≥0) ≤ s)
    simpa using hh
  have hclosedReg (ω : Ω) (s : ℝ≥0) (hs : s ≤ τ ω) :
      pairSt M x₁ x₂ y₁ y₂ W₁ W₂ s ω ∈ extendedRegK δ' m N := by
    rcases hs.lt_or_eq with hlt | he
    · exact extendedRegO_subset_extendedRegK _ _ _ (hO ω s hlt)
    · subst s
      by_cases ht0 : τ ω = 0
      · rw [ht0]; exact extendedRegO_subset_extendedRegK _ _ _ (hinit ω)
      · have hclosed : IsClosed {u | pairSt M x₁ x₂ y₁ y₂ W₁ W₂ u ω ∈ extendedRegK δ' m N} :=
          (isClosed_extendedRegK δ' m N).preimage (hStc ω)
        have hsub : Iio (τ ω) ⊆ {u | pairSt M x₁ x₂ y₁ y₂ W₁ W₂ u ω ∈ extendedRegK δ' m N} :=
          fun u hu => extendedRegO_subset_extendedRegK _ _ _ (hO ω u hu)
        have hcl : τ ω ∈ closure (Iio (τ ω)) := by
          rw [closure_Iio' ⟨0,pos_iff_ne_zero.2 ht0⟩]
          exact mem_Iic.2 le_rfl
        exact hclosed.closure_subset_iff.2 hsub hcl
  have hp₁ (ω : Ω) : ExtendedPairPath q μ l r R (B · ω) (x₁ · ω) (y₁ · ω) (W₁ · ω) (τ' ω) := by
    by_cases hω : ω ∈ A
    · simpa only [τ',hω,if_true] using ((hAg ω hω).1.restrict (hτT ω))
    · simpa only [τ',hω,if_false] using extendedPairPath_zero (q := q) (μ := μ) (l := l) (r := r)
        (R := R) (W := fun t => W₁ t ω) (hB0 ω) (hinitPos ω).1 (hinitPos ω).2.2.1
  have hp₂ (ω : Ω) : ExtendedPairPath q μ l r R (B · ω) (x₂ · ω) (y₂ · ω) (W₂ · ω) (τ' ω) := by
    by_cases hω : ω ∈ A
    · simpa only [τ',hω,if_true] using ((hAg ω hω).2.restrict (hτT ω))
    · simpa only [τ',hω,if_false] using extendedPairPath_zero (q := q) (μ := μ) (l := l) (r := r)
        (R := R) (W := fun t => W₂ t ω) (hB0 ω) (hinitPos ω).2.1 (hinitPos ω).2.2.2
  have hB (ω : Ω) (s : ℝ≥0) (hs : s ≤ τ' ω) : x₁ s ω ≤ N ∧ x₂ s ω ≤ N ∧ y₁ s ω ≤ N ∧ y₂ s ω ≤ N ∧
      m ≤ pS (x₁ s ω) (x₂ s ω) (y₁ s ω) (y₂ s ω) ∧ |M s ω| ≤ N ∧ |W₁ s ω-W₂ s ω| ≤ N := by
    have ht : τ' ω ≤ τ ω := by by_cases hω : ω ∈ A <;> simp [τ',hω]
    obtain ⟨b1,b2,b3,b4,-,b6,b7,b8⟩ := hclosedReg ω s (hs.trans ht)
    exact ⟨b1,b2,b3,b4,b6,b7,b8⟩
  have hO' (ω : Ω) (s : ℝ≥0) (hs : s < τ' ω) :
      |x₁ s ω-x₂ s ω|+|y₁ s ω-y₂ s ω| ≤ δ'*pS (x₁ s ω) (x₂ s ω) (y₁ s ω) (y₂ s ω) := by
    have ht : τ' ω ≤ τ ω := by by_cases hω : ω ∈ A <;> simp [τ',hω]
    exact (hO ω s (hs.trans_le ht)).2.2.2.2.1.le
  have hdata := pairData_of_extended_paths w hRb hRc hm hN hτ' hτ'T hB hO' hcond hmart had hcont hM
    (fun ω => by rw [hM,hB0,mul_zero]) hp₁ hp₂
  have hu (s : ℝ≥0) (ω : Ω) :
      stpX x₁ x₂ τ' (min s (τ' ω)) ω / stpS x₁ x₂ y₁ y₂ τ' (min s (τ' ω)) ω ∈ Icc (0:ℝ) 1 := by
    let a := min (min s (τ' ω)) (τ' ω)
    have ha : a ≤ τ' ω := min_le_right _ _
    have hS : 0 < pS (x₁ a ω) (x₂ a ω) (y₁ a ω) (y₂ a ω) := hm.trans_le (hB ω a ha).2.2.2.2.1
    have hn₁ := (hp₁ ω).nonneg a ha
    have hn₂ := (hp₂ ω).nonneg a ha
    change ((x₁ a ω+x₂ a ω)/2)/pS (x₁ a ω) (x₂ a ω) (y₁ a ω) (y₂ a ω) ∈ Icc 0 1
    refine ⟨div_nonneg (div_nonneg (add_nonneg hn₁.1 hn₂.1) (by norm_num)) hS.le,(div_le_one hS).2 ?_⟩
    unfold pS
    linarith
  have hcost := integral_stD_le hdata hr hl hK0 hK hu
    (fun s ω => ⟨abs_nonneg _,abs_nonneg _,abs_nonneg _⟩) t
  have he (s : ℝ≥0) : stD w (stpS x₁ x₂ y₁ y₂ τ') (stpX x₁ x₂ τ') (stpL x₁ x₂ τ')
      (stpL y₁ y₂ τ') (stpL W₁ W₂ τ') τ' s =
      fun ω => pairCost w x₁ x₂ y₁ y₂ W₁ W₂ (min s (τ' ω)) ω := by
    funext ω
    simp only [stD,stpS,stpX,stpL,pairCost,min_assoc,min_self]
  have hi := hcost.1
  have hh := hcost.2
  change Integrable (stD w (stpS x₁ x₂ y₁ y₂ τ') (stpX x₁ x₂ τ') (stpL x₁ x₂ τ')
    (stpL y₁ y₂ τ') (stpL W₁ W₂ τ') τ' t) P at hi
  rw [he t] at hi
  change (∫ ω, stD w _ _ _ _ _ τ' t ω ∂P) ≤ Real.exp (K*t)*∫ ω, stD w _ _ _ _ _ τ' 0 ω ∂P at hh
  rw [he t,he 0] at hh
  simp only [min_eq_left (zero_le : (0:ℝ≥0) ≤ _)] at hh
  have hEqCost : (fun ω => pairCost w x₁ x₂ y₁ y₂ W₁ W₂ (min t (τ' ω)) ω) =ᵐ[P]
      (fun ω => pairCost w x₁ x₂ y₁ y₂ W₁ W₂ (min t (τ ω)) ω) :=
    hAa.mono fun ω hω => by simp [τ',hω]
  refine ⟨hi.congr hEqCost,?_⟩
  change (∫ ω, pairCost w x₁ x₂ y₁ y₂ W₁ W₂ (min t (τ ω)) ω ∂P) ≤ _
  rw [← integral_congr_ae hEqCost]
  exact hh

end IGBlueprint.Lib.N21_1Pair
