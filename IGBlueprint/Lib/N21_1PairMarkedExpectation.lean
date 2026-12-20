import IGBlueprint.Lib.N21_1PairMarkedData
import IGBlueprint.Lib.N21_1PairMarkedFiniteGrid

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal Real

namespace IGBlueprint.Lib.N21_1Pair

open IGBlueprint.Lib.StrongW IGBlueprint.Lib.Semimart

variable {ι : Type*} [Fintype ι]

/-- Localizing region for two full marked states and their common noise. -/
def markedRegO (δ m N : ℝ) : Set (ℝ × (MarkedPairState ι × MarkedPairState ι)) :=
  {p | p.2.1.1 < N ∧ p.2.2.1 < N ∧ p.2.1.2.1 < N ∧ p.2.2.2.1 < N ∧
    markedLx p.2.1 p.2.2+markedLy p.2.1 p.2.2 < δ*markedWidth p.2.1 p.2.2 ∧
    m < markedWidth p.2.1 p.2.2 ∧ |p.1| < N ∧ markedLz p.2.1 p.2.2 < N}

def markedRegK (δ m N : ℝ) : Set (ℝ × (MarkedPairState ι × MarkedPairState ι)) :=
  {p | p.2.1.1 ≤ N ∧ p.2.2.1 ≤ N ∧ p.2.1.2.1 ≤ N ∧ p.2.2.2.1 ≤ N ∧
    markedLx p.2.1 p.2.2+markedLy p.2.1 p.2.2 ≤ δ*markedWidth p.2.1 p.2.2 ∧
    m ≤ markedWidth p.2.1 p.2.2 ∧ |p.1| ≤ N ∧ markedLz p.2.1 p.2.2 ≤ N}

theorem isOpen_markedRegO (δ m N : ℝ) : IsOpen (markedRegO (ι := ι) δ m N) := by
  simp only [markedRegO,Set.ofPred_and]
  unfold markedLx markedLy markedWidth pS markedLz
  repeat' apply IsOpen.inter
  all_goals exact isOpen_lt (by fun_prop) (by fun_prop)

theorem isClosed_markedRegK (δ m N : ℝ) : IsClosed (markedRegK (ι := ι) δ m N) := by
  simp only [markedRegK,Set.ofPred_and]
  unfold markedLx markedLy markedWidth pS markedLz
  repeat' apply IsClosed.inter
  all_goals exact isClosed_le (by fun_prop) (by fun_prop)

theorem markedRegO_subset_markedRegK (δ m N : ℝ) : markedRegO (ι := ι) δ m N ⊆ markedRegK δ m N :=
  fun _ hp => ⟨hp.1.le,hp.2.1.le,hp.2.2.1.le,hp.2.2.2.1.le,hp.2.2.2.2.1.le,
    hp.2.2.2.2.2.1.le,hp.2.2.2.2.2.2.1.le,hp.2.2.2.2.2.2.2.le⟩

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {𝓕 : Filtration ℝ≥0 mΩ}

def markedState (M : ℝ≥0 → Ω → ℝ) (V W : ℝ≥0 → Ω → MarkedPairState ι) (t : ℝ≥0) (ω : Ω) :=
  (M t ω,(V t ω,W t ω))

def markedExit (M : ℝ≥0 → Ω → ℝ) (V W : ℝ≥0 → Ω → MarkedPairState ι) (δ m N : ℝ)
    (T : ℝ≥0) (ξ : Ω → ℝ≥0) (ω : Ω) : ℝ≥0 :=
  min (hittingBtwn (markedState M V W) (markedRegO δ m N)ᶜ 0 T ω) (ξ ω)

def markedCost {l r : ℝ} (w : Wts r l) (v v' : MarkedPairState ι) : ℝ :=
  w.D (markedWidth v v') (markedMean v v'/markedWidth v v') (markedLx v v') (markedLy v v') (markedLz v v')

/-- Expected weighted cost bound for marked pairs, with generator
constant independent of the localization and finite positive width cutoffs. -/
theorem marked_pair_integral_cost_le {q μ l r : ℝ} (hq : 0 < q) (hl : -2 < l) (hr : -2 < r)
    (w : Wts r l) {R : ℝ → ℝ} (hRb : ∀ x, |R x| ≤ 5) (hRc : Continuous R) (dr : MarkedPairDrifts ι)
    {δ K : ℝ} (hK0 : 0 ≤ K) (hK : w.GenBound (markedK q μ l r dr) K)
    (hcond : ∀ v v' : MarkedPairState ι, 0 < v.1 → 0 < v'.1 → 0 < v.2.1 → 0 < v'.2.1 →
      markedLx v v'+markedLy v v' ≤ δ*markedWidth v v' →
      w.Cond (markedK q μ l r dr) (markedWidth v v') (markedWidthD q μ l r R v v')
        (markedMean v v') (markedMeanD q μ l r R dr v v') (markedLx v v') (markedLy v v') (markedLz v v')
        (markedLxD q μ l r R dr v v') (markedLyD q μ l r R dr v v')
        (markedLzD q μ l r R dr v v') (1/(v.1*v'.1)) (1/(v.2.1*v'.2.1)))
    {B M : ℝ≥0 → Ω → ℝ} {V W : ℝ≥0 → Ω → MarkedPairState ι}
    (hM : ∀ t ω, M t ω=Real.sqrt q*B t ω) (hB0 : ∀ ω, B 0 ω=0) (hmart : Martingale M 𝓕 P)
    (hVc : ∀ ω, Continuous (V · ω)) (hWc : ∀ ω, Continuous (W · ω)) (hMc : ∀ ω, Continuous (M · ω))
    (hV : StronglyAdapted 𝓕 V) (hW : StronglyAdapted 𝓕 W)
    (hnull : ∀ A : Set Ω, MeasurableSet A → P A=0 → MeasurableSet[𝓕 0] A)
    {m N : ℝ} (hm : 0 < m) (hN : 0 ≤ N) {T : ℝ≥0} {ξ : Ω → ℝ≥0}
    (hξ : IsStoppingTime 𝓕 fun ω => (ξ ω : WithTop ℝ≥0))
    (hinit : ∀ ω, markedState M V W 0 ω ∈ markedRegO δ m N)
    (hinitPos : ∀ ω, 0 ≤ (V 0 ω).1 ∧ 0 ≤ (W 0 ω).1 ∧ 0 ≤ (V 0 ω).2.1 ∧ 0 ≤ (W 0 ω).2.1)
    (hpath : ∀ᵐ ω ∂P, MarkedPairPath q μ l r R dr (B · ω) (V · ω) T ∧
      MarkedPairPath q μ l r R dr (B · ω) (W · ω) T)
    (t : ℝ≥0) :
    let τ := markedExit M V W δ m N T ξ
    Integrable (fun ω => markedCost w (V (min t (τ ω)) ω) (W (min t (τ ω)) ω)) P ∧
    (∫ ω, markedCost w (V (min t (τ ω)) ω) (W (min t (τ ω)) ω) ∂P) ≤
      Real.exp (K*t)*(∫ ω, markedCost w (V 0 ω) (W 0 ω) ∂P) := by
  classical
  let G (ω : Ω) := MarkedPairPath q μ l r R dr (B · ω) (V · ω) T ∧ MarkedPairPath q μ l r R dr (B · ω) (W · ω) T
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
  let τ := markedExit M V W δ m N T ξ
  let τ' (ω : Ω) := if ω ∈ A then τ ω else 0
  have hStc (ω : Ω) : Continuous (fun u => markedState M V W u ω) :=
    (hMc ω).prodMk ((hVc ω).prodMk (hWc ω))
  have hStm : Adapted 𝓕 (markedState M V W) := fun t =>
    ((hmart.1 t).measurable.prodMk ((hV t).measurable.prodMk (hW t).measurable))
  have hτ : IsStoppingTime 𝓕 fun ω => (τ ω : WithTop ℝ≥0) := by
    have hh := isStoppingTime_exit hStm hStc (isOpen_markedRegO (ι := ι) δ m N).isClosed_compl T
    have he : (fun ω => (τ ω : WithTop ℝ≥0)) =
        fun ω => min ((hittingBtwn (markedState M V W) (markedRegO δ m N)ᶜ 0 T ω : ℝ≥0) : WithTop ℝ≥0)
          (ξ ω : WithTop ℝ≥0) := funext fun ω => WithTop.coe_min _ _
    rw [he]; exact hh.min hξ
  have hτ' : IsStoppingTime 𝓕 fun ω => (τ' ω : WithTop ℝ≥0) := by
    intro t
    have he : {ω | (τ' ω : WithTop ℝ≥0) ≤ t} = (A ∩ {ω | (τ ω : WithTop ℝ≥0) ≤ t}) ∪ Aᶜ := by
      ext ω
      by_cases hw : ω ∈ A
      · simp [τ',hw]
      · simp [τ',hw]; exact WithTop.coe_le_coe.2 zero_le
    rw [he]
    exact ((𝓕.mono zero_le _ hA0).inter (hτ t)).union (𝓕.mono zero_le _ hA0.compl)
  have hτT (ω : Ω) : τ ω ≤ T := (min_le_left _ _).trans (hittingBtwn_le ω)
  have hτ'T (ω : Ω) : (τ' ω:ℝ) ≤ T := by
    by_cases hω : ω ∈ A
    · simp only [τ',hω,if_true]; exact NNReal.coe_le_coe.2 (hτT ω)
    · simp [τ',hω,T.2]
  have hO (ω : Ω) (s : ℝ≥0) (hs : s < τ ω) : markedState M V W s ω ∈ markedRegO δ m N := by
    have hh := notMem_of_lt_hittingBtwn (lt_of_lt_of_le hs (min_le_left _ _)) (zero_le : (0:ℝ≥0) ≤ s)
    simpa using hh
  have hclosedReg (ω : Ω) (s : ℝ≥0) (hs : s ≤ τ ω) : markedState M V W s ω ∈ markedRegK δ m N := by
    rcases hs.lt_or_eq with hlt | he
    · exact markedRegO_subset_markedRegK _ _ _ (hO ω s hlt)
    · subst s
      by_cases ht0 : τ ω = 0
      · rw [ht0]; exact markedRegO_subset_markedRegK _ _ _ (hinit ω)
      · have hc : IsClosed {u | markedState M V W u ω ∈ markedRegK δ m N} :=
          (isClosed_markedRegK δ m N).preimage (hStc ω)
        have hsub : Iio (τ ω) ⊆ {u | markedState M V W u ω ∈ markedRegK δ m N} :=
          fun u hu => markedRegO_subset_markedRegK _ _ _ (hO ω u hu)
        have hcl : τ ω ∈ closure (Iio (τ ω)) := by
          rw [closure_Iio' ⟨0,pos_iff_ne_zero.2 ht0⟩]; exact mem_Iic.2 le_rfl
        exact hc.closure_subset_iff.2 hsub hcl
  have hp (ω : Ω) : MarkedPairPath q μ l r R dr (B · ω) (V · ω) (τ' ω) := by
    by_cases hω : ω ∈ A
    · simpa only [τ',hω,if_true] using ((hAg ω hω).1.restrict (hτT ω))
    · simpa only [τ',hω,if_false] using markedPairPath_zero (μ := μ) (l := l) (r := r)
        (rem := R) (dr := dr) (V := fun t => V t ω) hq (hB0 ω) (hinitPos ω).1 (hinitPos ω).2.2.1
  have hp' (ω : Ω) : MarkedPairPath q μ l r R dr (B · ω) (W · ω) (τ' ω) := by
    by_cases hω : ω ∈ A
    · simpa only [τ',hω,if_true] using ((hAg ω hω).2.restrict (hτT ω))
    · simpa only [τ',hω,if_false] using markedPairPath_zero (μ := μ) (l := l) (r := r)
        (rem := R) (dr := dr) (V := fun t => W t ω) hq (hB0 ω) (hinitPos ω).2.1 (hinitPos ω).2.2.2
  have hτle (ω : Ω) : τ' ω ≤ τ ω := by by_cases hω : ω ∈ A <;> simp [τ',hω]
  have hb (ω : Ω) (s : ℝ≥0) (hs : s ≤ τ' ω) : (V s ω).1 ≤ N ∧ (W s ω).1 ≤ N ∧
      (V s ω).2.1 ≤ N ∧ (W s ω).2.1 ≤ N ∧ m ≤ markedWidth (V s ω) (W s ω) ∧
      |M s ω| ≤ N ∧ markedLz (V s ω) (W s ω) ≤ N := by
    obtain ⟨b1,b2,b3,b4,-,b6,b7,b8⟩ := hclosedReg ω s (hs.trans (hτle ω))
    exact ⟨b1,b2,b3,b4,b6,b7,b8⟩
  have ho (ω : Ω) (s : ℝ≥0) (hs : s < τ' ω) :
      markedLx (V s ω) (W s ω)+markedLy (V s ω) (W s ω) ≤ δ*markedWidth (V s ω) (W s ω) :=
    (hO ω s (hs.trans_le (hτle ω))).2.2.2.2.1.le
  have hd := pairData_of_marked_paths hq w hRb hRc dr hm hN hτ' hτ'T hM hB0 hmart hMc hV hW hVc hWc hb ho hcond hp hp'
  have hu (s : ℝ≥0) (ω : Ω) : markedStop markedMean V W τ' (min s (τ' ω)) ω /
      markedStop markedWidth V W τ' (min s (τ' ω)) ω ∈ Icc (0:ℝ) 1 := by
    let a := min (min s (τ' ω)) (τ' ω)
    have ha : a ≤ τ' ω := min_le_right _ _
    have hS : 0 < markedWidth (V a ω) (W a ω) := hm.trans_le (hb ω a ha).2.2.2.2.1
    have hn₁ := (hp ω).nonneg a ha
    have hn₂ := (hp' ω).nonneg a ha
    change markedMean (V a ω) (W a ω)/markedWidth (V a ω) (W a ω) ∈ Icc 0 1
    refine ⟨div_nonneg (div_nonneg (add_nonneg hn₁.1 hn₂.1) (by norm_num)) hS.le,(div_le_one hS).2 ?_⟩
    unfold markedMean markedWidth pS
    linarith
  have hcost := integral_stD_le hd hr hl hK0 hK hu (fun s ω =>
    ⟨abs_nonneg _,abs_nonneg _,markedLz_nonneg _ _⟩) t
  have he (s : ℝ≥0) : stD w (markedStop markedWidth V W τ') (markedStop markedMean V W τ')
      (markedStop markedLx V W τ') (markedStop markedLy V W τ') (markedStop markedLz V W τ') τ' s =
      fun ω => markedCost w (V (min s (τ' ω)) ω) (W (min s (τ' ω)) ω) := by
    funext ω
    simp only [stD,markedStop,markedCost,min_assoc,min_self]
  have hi := hcost.1
  have hh := hcost.2
  rw [he t] at hi
  rw [he t,he 0] at hh
  simp only [min_eq_left (zero_le : (0:ℝ≥0) ≤ _)] at hh
  have hEqCost : (fun ω => markedCost w (V (min t (τ' ω)) ω) (W (min t (τ' ω)) ω)) =ᵐ[P]
      (fun ω => markedCost w (V (min t (τ ω)) ω) (W (min t (τ ω)) ω)) :=
    hAa.mono fun ω hω => by simp [τ',hω]
  refine ⟨hi.congr hEqCost,?_⟩
  change (∫ ω, markedCost w (V (min t (τ ω)) ω) (W (min t (τ ω)) ω) ∂P) ≤ _
  rw [← integral_congr_ae hEqCost]
  exact hh

end IGBlueprint.Lib.N21_1Pair
