import IGBlueprint.Lib.N21_1PairMarkedPrimitives
import IGBlueprint.Lib.N21_1PairExpectation

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal Real

namespace IGBlueprint.Lib.N21_1Pair

open IGBlueprint.Lib.StrongW IGBlueprint.Lib.PathAC IGBlueprint.Lib.Semimart

variable {Ω : Type*} {ι : Type*} [Fintype ι] {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {𝓕 : Filtration ℝ≥0 mΩ}

def markedStop (g : MarkedPairState ι → MarkedPairState ι → ℝ)
    (V W : ℝ≥0 → Ω → MarkedPairState ι) (τ : Ω → ℝ≥0) (t : ℝ≥0) (ω : Ω) : ℝ :=
  g (V (min t (τ ω)) ω) (W (min t (τ ω)) ω)

def markedDens (g : MarkedPairState ι → MarkedPairState ι → ℝ)
    (V W : ℝ≥0 → Ω → MarkedPairState ι) (τ : Ω → ℝ≥0) (u : ℝ) (ω : Ω) : ℝ :=
  markedCut (τ ω) g (V · ω) (W · ω) u

def markedInvX (V W : ℝ≥0 → Ω → MarkedPairState ι) (u : ℝ) (ω : Ω) : ℝ :=
  1/((V u.toNNReal ω).1*(W u.toNNReal ω).1)

def markedInvY (V W : ℝ≥0 → Ω → MarkedPairState ι) (u : ℝ) (ω : Ω) : ℝ :=
  1/((V u.toNNReal ω).2.1*(W u.toNNReal ω).2.1)

theorem markedStop_adapted {g : MarkedPairState ι → MarkedPairState ι → ℝ}
    (hg : Continuous (fun p : MarkedPairState ι × MarkedPairState ι => g p.1 p.2))
    {V W : ℝ≥0 → Ω → MarkedPairState ι} (hV : StronglyAdapted 𝓕 V) (hW : StronglyAdapted 𝓕 W)
    (hcV : ∀ ω, Continuous (V · ω)) (hcW : ∀ ω, Continuous (W · ω))
    {τ : Ω → ℝ≥0} (hτ : IsStoppingTime 𝓕 fun ω => (τ ω : WithTop ℝ≥0)) :
    StronglyAdapted 𝓕 (markedStop g V W τ) :=
  adapted_stop (Y := fun t ω => g (V t ω) (W t ω))
    (fun t => (hg.measurable.comp ((hV t).measurable.prodMk (hW t).measurable)).stronglyMeasurable)
    (fun ω => hg.comp ((hcV ω).prodMk (hcW ω))) hτ

/-- Comparison data for the general marked pair on a common localization,
read directly from the stopped original-clock equations. -/
theorem pairData_of_marked_paths {q μ l r : ℝ} (hq : 0 < q) (w : Wts r l) {R : ℝ → ℝ}
    (hRb : ∀ x, |R x| ≤ 5) (hRc : Continuous R) (dr : MarkedPairDrifts ι)
    {δ m N : ℝ} (hm : 0 < m) (hN : 0 ≤ N)
    {V W : ℝ≥0 → Ω → MarkedPairState ι} {τ : Ω → ℝ≥0} {T : ℝ≥0}
    (hτ : IsStoppingTime 𝓕 fun ω => (τ ω : WithTop ℝ≥0)) (hτT : ∀ ω, (τ ω:ℝ) ≤ T)
    {B M : ℝ≥0 → Ω → ℝ} (hM : ∀ t ω, M t ω=Real.sqrt q*B t ω)
    (hB₀ : ∀ ω, B 0 ω=0) (hmart : Martingale M 𝓕 P)
    (hcM : ∀ ω, Continuous (M · ω))
    (hV : StronglyAdapted 𝓕 V) (hW : StronglyAdapted 𝓕 W)
    (hcV : ∀ ω, Continuous (V · ω)) (hcW : ∀ ω, Continuous (W · ω))
    (hB : ∀ ω t, t ≤ τ ω → (V t ω).1 ≤ N ∧ (W t ω).1 ≤ N ∧ (V t ω).2.1 ≤ N ∧ (W t ω).2.1 ≤ N ∧
      m ≤ markedWidth (V t ω) (W t ω) ∧ |M t ω| ≤ N ∧ markedLz (V t ω) (W t ω) ≤ N)
    (hO : ∀ ω t, t < τ ω → markedLx (V t ω) (W t ω)+markedLy (V t ω) (W t ω) ≤ δ*markedWidth (V t ω) (W t ω))
    (hcond : ∀ v v' : MarkedPairState ι, 0 < v.1 → 0 < v'.1 → 0 < v.2.1 → 0 < v'.2.1 →
      markedLx v v'+markedLy v v' ≤ δ*markedWidth v v' →
      w.Cond (markedK q μ l r dr) (markedWidth v v') (markedWidthD q μ l r R v v')
        (markedMean v v') (markedMeanD q μ l r R dr v v') (markedLx v v') (markedLy v v') (markedLz v v')
        (markedLxD q μ l r R dr v v') (markedLyD q μ l r R dr v v')
        (markedLzD q μ l r R dr v v') (1/(v.1*v'.1)) (1/(v.2.1*v'.2.1)))
    (hp : ∀ ω, MarkedPairPath q μ l r R dr (B · ω) (V · ω) (τ ω))
    (hp' : ∀ ω, MarkedPairPath q μ l r R dr (B · ω) (W · ω) (τ ω)) :
    w.PairData (markedK q μ l r dr) P 𝓕 τ
      (markedStop markedWidth V W τ) (markedStop markedMean V W τ) (stpP M τ)
      (markedStop markedLx V W τ) (markedStop markedLy V W τ) (markedStop markedLz V W τ)
      (markedDens (markedWidthD q μ l r R) V W τ) (markedDens (markedMeanD q μ l r R dr) V W τ)
      (markedDens (markedLxD q μ l r R dr) V W τ) (markedDens (markedLyD q μ l r R dr) V W τ)
      (markedDens (markedLzD q μ l r R dr) V W τ) (markedInvX V W) (markedInvY V W)
      m N (pcA l r*(2*N)+markedPcB q μ l r dr*T) T := by
  have hpr (ω : Ω) := marked_pair_primitives hq hRc (hB₀ ω) (hcV ω) (hcW ω) (hp ω) (hp' ω)
  have hmt (ω : Ω) (t : ℝ≥0) : min t (τ ω) ≤ τ ω := min_le_right _ _
  have hμ (ω : Ω) : IsPrim (fun u => rp (markedStop markedMean V W τ) ω u-rp (stpP M τ) ω u)
      (fun u => markedDens (markedMeanD q μ l r R dr) V W τ u ω) := by
    simpa only [rp,markedStop,stpP,hM,markedDens] using (hpr ω).2.1
  have hPa (ω : Ω) : ∀ᵐ u : ℝ ∂volume, u ∈ Icc 0 ((τ ω:ℝ≥0):ℝ) →
      0 < (V u.toNNReal ω).1 ∧ 0 < (W u.toNNReal ω).1 ∧ 0 < (V u.toNNReal ω).2.1 ∧ 0 < (W u.toNNReal ω).2.1 := by
    filter_upwards [(ae_restrict_iff' measurableSet_Icc).1 (hp ω).pos,(ae_restrict_iff' measurableSet_Icc).1 (hp' ω).pos] with u hu hu' hm
    exact ⟨(hu hm).1,(hu' hm).1,(hu hm).2,(hu' hm).2⟩
  refine {
    hm := hm
    hN := hN
    hT := T.2
    S_ge := fun t ω => (hB ω _ (hmt ω t)).2.2.2.2.1
    S_prim := fun ω => (hpr ω).1
    Lx_prim := fun ω => (hpr ω).2.2.1
    Ly_prim := fun ω => (hpr ω).2.2.2.1
    Lz_prim := fun ω => (hpr ω).2.2.2.2
    X_cont := fun ω => (((hcV ω).fst.add (hcW ω).fst).div_const 2).comp (continuous_id.min continuous_const)
    μX_int := fun ω a b => (hμ ω).int a b
    X_eq := fun a b ω => by
      have hh := (hμ ω).eq a b
      simp only [rp,Real.toNNReal_coe] at hh
      linarith
    mart := ?_
    stop := hτ
    τ_le := hτT
    S_ad := markedStop_adapted (by unfold markedWidth pS; fun_prop) hV hW hcV hcW hτ
    X_ad := markedStop_adapted (by unfold markedMean; fun_prop) hV hW hcV hcW hτ
    Lx_ad := markedStop_adapted (by unfold markedLx; fun_prop) hV hW hcV hcW hτ
    Ly_ad := markedStop_adapted (by unfold markedLy; fun_prop) hV hW hcV hcW hτ
    Lz_ad := markedStop_adapted continuous_markedLz hV hW hcV hcW hτ
    M_bdd := fun t ω _ => (hB ω _ (hmt ω t)).2.2.2.2.2.1
    X_bdd := fun t ω _ => by
      obtain ⟨b1,b2,-⟩ := hB ω _ (hmt ω t)
      have n1 := ((hp ω).nonneg _ (hmt ω t)).1
      have n2 := ((hp' ω).nonneg _ (hmt ω t)).1
      simp only [markedStop,markedMean]
      rw [abs_of_nonneg (by positivity)]
      linarith
    Lx_bdd := fun t ω _ => by
      obtain ⟨b1,b2,-⟩ := hB ω _ (hmt ω t)
      simp only [markedStop,markedLx,abs_abs]
      exact abs_sub_le_of_nonneg_of_le ((hp ω).nonneg _ (hmt ω t)).1 b1 ((hp' ω).nonneg _ (hmt ω t)).1 b2
    Ly_bdd := fun t ω _ => by
      obtain ⟨-,-,b1,b2,-⟩ := hB ω _ (hmt ω t)
      simp only [markedStop,markedLy,abs_abs]
      exact abs_sub_le_of_nonneg_of_le ((hp ω).nonneg _ (hmt ω t)).2 b1 ((hp' ω).nonneg _ (hmt ω t)).2 b2
    Lz_bdd := fun t ω _ => by
      simp only [markedStop,abs_of_nonneg (markedLz_nonneg _ _)]
      exact (hB ω _ (hmt ω t)).2.2.2.2.2.2
    var := fun ω => ?_
    cond := fun ω => ?_ }
  · have he : (fun t ω => stpP M τ (min t (τ ω)) ω) = fun t ω => M (min t (τ ω)) ω := by
      funext t ω
      simp only [stpP,min_assoc,min_self]
    rw [he]; exact martingale_stop hmart hcM hτ
  · let σ := fun u => markedDens (markedWidthD q μ l r R) V W τ u ω
    let μX := fun u => markedDens (markedMeanD q μ l r R dr) V W τ u ω
    let ℓx := fun u => markedDens (markedLxD q μ l r R dr) V W τ u ω
    let ℓy := fun u => markedDens (markedLyD q μ l r R dr) V W τ u ω
    let ℓz := fun u => markedDens (markedLzD q μ l r R dr) V W τ u ω
    change (∫ u in (0:ℝ)..τ ω, |σ u|+|μX u|+|ℓx u|+|ℓy u|+|ℓz u|) ≤ _
    have hi : IntervalIntegrable (fun u => |σ u|+|μX u|+|ℓx u|+|ℓy u|+|ℓz u|) volume 0 (τ ω) :=
      (((((hpr ω).1.int 0 _).abs.add ((hμ ω).int 0 _).abs).add
        ((hpr ω).2.2.1.int 0 _).abs).add ((hpr ω).2.2.2.1.int 0 _).abs).add ((hpr ω).2.2.2.2.int 0 _).abs
    have hi' : IntervalIntegrable (fun u => pcA l r*σ u+markedPcB q μ l r dr) volume 0 (τ ω) :=
      (((hpr ω).1.int 0 _).const_mul _).add intervalIntegrable_const
    have hle : (∫ u in (0:ℝ)..τ ω, |σ u|+|μX u|+|ℓx u|+|ℓy u|+|ℓz u|) ≤
        ∫ u in (0:ℝ)..τ ω, pcA l r*σ u+markedPcB q μ l r dr := by
      refine intervalIntegral.integral_mono_ae_restrict (τ ω).2 hi hi' ?_
      filter_upwards [ae_restrict_of_ae (hPa ω)] with u hu
      by_cases ha : 0 < u ∧ u < (τ ω:ℝ)
      · obtain ⟨n1,n2,n3,n4⟩ := hu ⟨ha.1.le,ha.2.le⟩
        simp only [σ,μX,ℓx,ℓy,ℓz,markedDens,markedCut,cutAt,posDens,ha.1,ha.2,↓reduceIte,markedLxD,markedLyD]
        exact marked_gs_le hRb dr _ _ n1 n2 n3 n4
      · have hz (g : MarkedPairState ι → MarkedPairState ι → ℝ) : markedDens g V W τ u ω=0 := by
          unfold markedDens markedCut cutAt posDens
          split_ifs with h1 h2
          · exact (ha ⟨h2,h1⟩).elim
          · rfl
          · rfl
        simpa only [σ,μX,ℓx,ℓy,ℓz,hz,abs_zero,add_zero,mul_zero,zero_add] using markedPcB_nonneg q μ l r dr
    refine hle.trans ?_
    dsimp only [σ,markedDens]
    rw [intervalIntegral.integral_add (((hpr ω).1.int 0 _).const_mul _) intervalIntegrable_const,
      intervalIntegral.integral_const_mul,← (hpr ω).1.eq,intervalIntegral.integral_const,smul_eq_mul,sub_zero]
    have hs1 : markedWidth (V (min (τ ω) (τ ω)) ω) (W (min (τ ω) (τ ω)) ω) ≤ 2*N := by
      obtain ⟨b1,b2,b3,b4,-⟩ := hB ω _ (hmt ω (τ ω))
      unfold markedWidth pS
      linarith
    have hs0 : 0 ≤ markedWidth (V (min 0 (τ ω)) ω) (W (min 0 (τ ω)) ω) :=
      hm.le.trans (hB ω _ (hmt ω 0)).2.2.2.2.1
    simp only [Real.toNNReal_coe,Real.toNNReal_zero]
    have ea := mul_le_mul_of_nonneg_left (show markedWidth (V (min (τ ω) (τ ω)) ω) (W (min (τ ω) (τ ω)) ω)-
      markedWidth (V (min 0 (τ ω)) ω) (W (min 0 (τ ω)) ω) ≤ 2*N by linarith) (pcA_nonneg l r)
    have eb := mul_le_mul_of_nonneg_left (hτT ω) (markedPcB_nonneg q μ l r dr)
    linarith
  · have hn : ∀ᵐ u : ℝ ∂volume, u ≠ 0 := compl_mem_ae_iff.2 (measure_singleton 0)
    filter_upwards [hPa ω,hn] with u hu hn h0 hτ'
    have hpos : 0 < u := lt_of_le_of_ne h0 (Ne.symm hn)
    obtain ⟨n1,n2,n3,n4⟩ := hu ⟨h0,hτ'.le⟩
    have hlt : u.toNNReal < τ ω := (Real.toNNReal_lt_iff_lt_coe h0).2 hτ'
    have hh := hcond _ _ n1 n2 n3 n4 (hO ω _ hlt)
    simp only [rp,markedStop,markedDens,markedCut,cutAt,posDens,hpos,hτ',↓reduceIte,min_eq_left hlt.le,markedInvX,markedInvY]
    exact hh

end IGBlueprint.Lib.N21_1Pair
