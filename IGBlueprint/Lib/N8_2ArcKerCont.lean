import IGBlueprint.Lib.N8_2ArcDefs
import IGBlueprint.Lib.N8_2From73
import IGBlueprint.Lib.N42_1ListCode

/-!
Card 24 of node 8.2: the law of the arc of a pass depends continuously on the state, by the
continuity of the pass law.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N8_2Arc
open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N8_2PassPrem (codedArc PassCont PassMoving pos)

private theorem isOpen_good (nL nR : ℕ) : IsOpen (Good nL nR) := by
  have hL : ∀ i : Fin nL, Continuous fun x : St nL nR => x.2.1 i := fun i =>
    (continuous_apply i).comp (continuous_fst.comp continuous_snd)
  have hR : ∀ j : Fin nR, Continuous fun x : St nL nR => x.2.2 j := fun j =>
    (continuous_apply j).comp (continuous_snd.comp continuous_snd)
  have e : Good nL nR = (⋂ i : Fin nL, {x | x.2.1 i < 0}) ∩ (⋂ j : Fin nR, {x | 0 < x.2.2 j}) ∩
      (⋂ i : Fin nL, ⋂ j : Fin nL, {x | i < j → x.2.1 j < x.2.1 i}) ∩
      (⋂ i : Fin nR, ⋂ j : Fin nR, {x | i < j → x.2.2 i < x.2.2 j}) := by
    ext x
    simp only [Good, mem_setOf_eq, mem_inter_iff, mem_iInter]
    constructor
    · rintro ⟨h1, h2, h3, h4⟩
      exact ⟨⟨⟨h1, h2⟩, fun i j h => h3 h⟩, fun i j h => h4 h⟩
    · rintro ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩
      exact ⟨h1, h2, fun i j h => h3 i j h, fun i j h => h4 i j h⟩
  rw [e]
  refine ((IsOpen.inter (IsOpen.inter ?_ ?_) ?_).inter ?_)
  · exact isOpen_iInter_of_finite fun i => isOpen_lt (hL i) continuous_const
  · exact isOpen_iInter_of_finite fun j => isOpen_lt continuous_const (hR j)
  · refine isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j => ?_
    by_cases h : i < j
    · simpa [h] using isOpen_lt (hL j) (hL i)
    · simp [h]
  · refine isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j => ?_
    by_cases h : i < j
    · simpa [h] using isOpen_lt (hR i) (hR j)
    · simp [h]

private theorem measurable_stateWord {nL nR : ℕ} (ρL : Fin nL → ℝ) (ρR : Fin nR → ℝ) :
    Measurable (stateWord ρL ρR) := by
  refine measurable_comap_iff.2 ?_
  have h1 : Measurable fun x : St nL nR => fun i => (x.2.1 i, ρL i) :=
    measurable_pi_iff.2 fun i =>
      ((measurable_pi_apply i).comp (measurable_fst.comp measurable_snd)).prodMk measurable_const
  have h2 : Measurable fun x : St nL nR => fun j => (x.2.2 j, ρR j) :=
    measurable_pi_iff.2 fun j =>
      ((measurable_pi_apply j).comp (measurable_snd.comp measurable_snd)).prodMk measurable_const
  exact (N42_1ListCode.measurable_ofFn.comp h1).prodMk (N42_1ListCode.measurable_ofFn.comp h2)

private theorem getD_ofFn {n : ℕ} (f : Fin n → ℝ × ℝ) (i : ℕ) :
    (List.ofFn f).getD i (0,0) = if h : i < n then f ⟨i, h⟩ else (0,0) := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_ofFn]
  split_ifs <;> rfl

private theorem pos_left {nL nR : ℕ} (ρL : Fin nL → ℝ) (ρR : Fin nR → ℝ) (x : St nL nR) (i : ℕ) :
    pos (stateWord ρL ρR x) .left i = if h : i < nL then x.2.1 ⟨i, h⟩ else 0 := by
  show ((List.ofFn fun i => (x.2.1 i, ρL i)).getD i (0,0)).1 = _
  rw [getD_ofFn]
  split_ifs <;> rfl

private theorem pos_right {nL nR : ℕ} (ρL : Fin nL → ℝ) (ρR : Fin nR → ℝ) (x : St nL nR) (i : ℕ) :
    pos (stateWord ρL ρR x) .right i = if h : i < nR then x.2.2 ⟨i, h⟩ else 0 := by
  show ((List.ofFn fun j => (x.2.2 j, ρR j)).getD i (0,0)).1 = _
  rw [getD_ofFn]
  split_ifs <;> rfl

private theorem passMoving_state {nL nR : ℕ} (ρL : Fin nL → ℝ) (ρR : Fin nR → ℝ) {x : St nL nR}
    {y : ℕ → St nL nR} (hx : x ∈ Good nL nR) (hy : ∀ n, y n ∈ Good nL nR)
    (ht : Tendsto y atTop (𝓝 x)) :
    PassMoving (stateWord ρL ρR x) (fun n => stateWord ρL ρR (y n)) := by
  have hL : ∀ i : Fin nL, Tendsto (fun n => (y n).2.1 i) atTop (𝓝 (x.2.1 i)) := fun i =>
    (((continuous_apply i).comp (continuous_fst.comp continuous_snd)).tendsto x).comp ht
  have hR : ∀ j : Fin nR, Tendsto (fun n => (y n).2.2 j) atTop (𝓝 (x.2.2 j)) := fun j =>
    (((continuous_apply j).comp (continuous_snd.comp continuous_snd)).tendsto x).comp ht
  refine ⟨fun n s => ?_, fun n s i => ?_, fun s i => ?_, fun s i j h0 he n => ?_⟩
  · cases s
    · show (List.ofFn fun i => ((y n).2.1 i, ρL i)).map Prod.snd =
        (List.ofFn fun i => (x.2.1 i, ρL i)).map Prod.snd
      simp only [List.map_ofFn]
      rfl
    · show (List.ofFn fun j => ((y n).2.2 j, ρR j)).map Prod.snd =
        (List.ofFn fun j => (x.2.2 j, ρR j)).map Prod.snd
      simp only [List.map_ofFn]
      rfl
  · cases s
    · rw [pos_left, pos_left]
      split_ifs with h
      · exact iff_of_false (hx.1 _).ne ((hy n).1 _).ne
      · exact Iff.rfl
    · rw [pos_right, pos_right]
      split_ifs with h
      · exact iff_of_false (hx.2.1 _).ne' ((hy n).2.1 _).ne'
      · exact Iff.rfl
  · cases s
    · simp only [pos_left]
      split_ifs with h
      exacts [hL _, tendsto_const_nhds]
    · simp only [pos_right]
      split_ifs with h
      exacts [hR _, tendsto_const_nhds]
  · cases s
    · simp only [pos_left] at h0 he ⊢
      by_cases hi : i < nL
      · rw [dif_pos hi] at h0 he
        by_cases hj : j < nL
        · rw [dif_pos hj] at he
          have h1 : (⟨i, hi⟩ : Fin nL) = ⟨j, hj⟩ := hx.2.2.1.injective he
          have h2 : i = j := Fin.mk.inj_iff.1 h1
          subst h2
          rfl
        · rw [dif_neg hj] at he
          exact absurd he h0
      · rw [dif_neg hi] at h0
        exact absurd rfl h0
    · simp only [pos_right] at h0 he ⊢
      by_cases hi : i < nR
      · rw [dif_pos hi] at h0 he
        by_cases hj : j < nR
        · rw [dif_pos hj] at he
          have h1 : (⟨i, hi⟩ : Fin nR) = ⟨j, hj⟩ := hx.2.2.2.injective he
          have h2 : i = j := Fin.mk.inj_iff.1 h1
          subst h2
          rfl
        · rw [dif_neg hj] at he
          exact absurd he h0
      · rw [dif_neg hi] at h0
        exact absurd rfl h0

private theorem sepSiteCount_state {nL nR : ℕ} (ρL : Fin nL → ℝ) (ρR : Fin nR → ℝ)
    (x : St nL nR) (s : Side) :
    N7_3Base.sepSiteCount s (stateWord ρL ρR x) ≤ max nL nR := by
  unfold N7_3Base.sepSiteCount
  cases s
  · have h : (stateWord ρL ρR x).sites .left ⊆ range x.2.1 := by
      rintro z ⟨b, hb⟩
      obtain ⟨i, hi⟩ := List.mem_ofFn.1 (show (z, b) ∈ List.ofFn (fun i => (x.2.1 i, ρL i)) from hb)
      exact ⟨i, (Prod.mk.inj hi).1⟩
    refine le_trans (ncard_le_ncard (inter_subset_left.trans h) (finite_range _)) ?_
    refine le_trans ?_ (le_max_left nL nR)
    rw [← image_univ]
    exact (ncard_image_le finite_univ).trans (by simp [ncard_univ])
  · have h : (stateWord ρL ρR x).sites .right ⊆ range x.2.2 := by
      rintro z ⟨b, hb⟩
      obtain ⟨i, hi⟩ := List.mem_ofFn.1 (show (z, b) ∈ List.ofFn (fun j => (x.2.2 j, ρR j)) from hb)
      exact ⟨i, (Prod.mk.inj hi).1⟩
    refine le_trans (ncard_le_ncard (inter_subset_left.trans h) (finite_range _)) ?_
    refine le_trans ?_ (le_max_right nL nR)
    rw [← image_univ]
    exact (ncard_image_le finite_univ).trans (by simp [ncard_univ])

theorem passKernel_continuousOn {k : ℝ} (hk : ordinary k) (hcont : PassCont k) {s : Side} {nL nR : ℕ}
    {ρL : Fin nL → ℝ} {ρR : Fin nR → ℝ}
    (hok : ∀ x ∈ Good nL nR, N7_3Base.PassWordOK k s (stateWord ρL ρR x)) {N : ℕ} (hN : max nL nR < N)
    (f : BoundedContinuousFunction Curve ℝ) :
    Measurable (fun x => ∫ c, f c ∂passKernel k s ρL ρR N x) ∧
      ContinuousOn (fun x => ∫ c, f c ∂passKernel k s ρL ρR N x) (Good nL nR) := by
  have hcm : ∀ w : Word, Measurable (codedArc k s w N) := fun w =>
    N8_2PassPrem.measurable_codedArc k s w N
  have hP : ∀ x : St nL nR, IsProbabilityMeasure (passKernel k s ρL ρR N x) := fun x => by
    haveI : IsProbabilityMeasure ((stateWord ρL ρR x).field k) :=
      N7_3Base.isProbabilityMeasure_word_field hk.1 _
    exact (Measure.isProbabilityMeasure_map_iff (hcm _).aemeasurable).2 inferInstance
  refine ⟨?_, ?_⟩
  · let κ : Kernel (St nL nR) HField :=
      ⟨fun x => (stateWord ρL ρR x).field k,
        (N7_3Base.measurable_word_field k hk.1).comp (measurable_stateWord ρL ρR)⟩
    haveI : IsMarkovKernel κ := ⟨fun x => N7_3Base.isProbabilityMeasure_word_field hk.1 _⟩
    have e : (fun x => ∫ c, f c ∂passKernel k s ρL ρR N x) =
        fun x => ∫ h, f (codedArc k s (stateWord ρL ρR x) N h) ∂κ x := by
      funext x
      exact integral_map (hcm _).aemeasurable f.continuous.aestronglyMeasurable
    rw [e]
    have hj : Measurable fun p : St nL nR × HField =>
        f (codedArc k s (stateWord ρL ρR p.1) N p.2) := by
      have h1 : Measurable fun p : St nL nR × HField => (stateWord ρL ρR p.1, p.2) :=
        ((measurable_stateWord ρL ρR).comp measurable_fst).prodMk measurable_snd
      exact f.continuous.measurable.comp ((N8_2From73.measurable_codedArc_joint k s N).comp h1)
    exact (StronglyMeasurable.integral_kernel_prod_right' (κ := κ)
      hj.stronglyMeasurable).measurable
  · intro x hx
    refine ContinuousAt.continuousWithinAt (tendsto_nhds_iff_seq_tendsto.2 fun y ht => ?_)
    have hev : ∀ᶠ n in atTop, y n ∈ Good nL nR := ht.eventually ((isOpen_good nL nR).mem_nhds hx)
    obtain ⟨n0, hn0⟩ := eventually_atTop.1 hev
    refine (tendsto_add_atTop_iff_nat n0).1 ?_
    have hy : ∀ n, y (n + n0) ∈ Good nL nR := fun n => hn0 _ (Nat.le_add_left _ _)
    have h := hcont s (stateWord ρL ρR x) (fun n => stateWord ρL ρR (y (n + n0))) (hok x hx)
      (fun n => hok _ (hy n))
      (passMoving_state ρL ρR hx hy (ht.comp (tendsto_add_atTop_nat n0))) N
      ((sepSiteCount_state ρL ρR x s).trans_lt hN)
    let μs : ℕ → ProbabilityMeasure Curve :=
      fun n => ⟨passKernel k s ρL ρR N (y (n + n0)), hP _⟩
    let μ0 : ProbabilityMeasure Curve := ⟨passKernel k s ρL ρR N x, hP x⟩
    have h2 : Tendsto μs atTop (𝓝 μ0) := by
      refine tendsto_iff_forall_lipschitz_integral_tendsto.2 fun g hg hgl => ?_
      obtain ⟨C, hC⟩ := hg
      obtain ⟨L, hL⟩ := hgl
      show Tendsto (fun n => ∫ c, g c ∂passKernel k s ρL ρR N (y (n + n0))) atTop
        (𝓝 (∫ c, g c ∂passKernel k s ρL ρR N x))
      refine h g (fun c ε hε => ?_) ⟨C + |g (Curve.const (pt 0))|, fun c => ?_⟩
      · refine ⟨ε / (L + 1), by positivity, fun d hd => ?_⟩
        have h1 := hL.dist_le_mul c d
        rw [Real.dist_eq, CurveBorel.dist_eq_fd] at h1
        refine lt_of_le_of_lt h1 ?_
        rw [lt_div_iff₀ (by positivity)] at hd
        have h0 : 0 ≤ Curve.fd c d := by rw [← CurveBorel.dist_eq_fd]; exact dist_nonneg
        nlinarith
      · have h1 := hC c (Curve.const (pt 0))
        rw [Real.dist_eq] at h1
        have h3 := abs_sub_abs_le_abs_sub (g c) (g (Curve.const (pt 0)))
        linarith
    exact (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1 h2) f

end IGBlueprint.Lib.N8_2Arc
