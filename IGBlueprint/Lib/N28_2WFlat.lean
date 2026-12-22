import IGBlueprint.Lib.N27_1_ExpTurn
import IGBlueprint.Lib.N27_5BankRay
import IGBlueprint.Lib.N28_2BridgeDefs
import IGBlueprint.Lib.N29_1Secants

/-! Piece B of lemma W under mark_const (node 28.2): along the arm of a chart, between close
times, the turn of the chart is the argument of the strand, up to the side constant. -/

noncomputable section

open Set Filter Topology Metric Complex
open scoped Real NNReal Classical

namespace IGBlueprint.Lib.N28_2W

open IGBlueprint IGBlueprint.Lib N27_1 N27_1.Q025 N27_1.Q025.Items N21_3 N29_1 N25_6 N27_5
  IGBlueprint.Lib.N28_2

/-- B. The turn of the chart along the arm between close times is the argument of the strand,
up to the side constant. (Without `w - v < δ` it is false: `expTurn` is a principal
argument.) -/
theorem flat_transfer {p : Seed} {x : PlanePair p} (hg : N27_5.GoodRay x.1) (i m : ℤ) (σ : Side)
    {f : ℂ → ℂ} {turn : ℂ → ℂ → ℝ} {y : ℝ → ℝ} {a j : ℝ}
    (hfi : InjOn f (closure (halfDisk 2)))
    (hpl : PairLift (closure (halfDisk 2)) f turn)
    (hyc : ContinuousOn y (Icc a j))
    (hym : σ.select (StrictMonoOn y (Icc a j)) (StrictAntiOn y (Icc a j)))
    (hyr : ∀ v ∈ Ico a j, y v ∈ σ.ray) (hyj : y j = 0) (hyI : ∀ v ∈ Icc a j, |y v| < 1)
    (hyf : ∀ v ∈ Icc a j, f (y v) = x.1.η v)
    (hturn : ∀ᶠ v in 𝓝[<] j,
      (strand p x i m).arg v j - turn (y v) 0 = σ.select 0 π) :
    ∃ δ > 0, ∀ v ∈ Ico a j, ∀ w ∈ Ico a j, v < w → w - v < δ →
      turn (y v) (y w) = (strand p x i m).arg v w - σ.select 0 π := by
  set e : PlaneRay := x.1 with he
  set L : ℝ → ℂ := e.tipLog with hL
  have hLc : Continuous L := hg.cont_tip
  obtain ⟨δ, hδ, huc⟩ := Metric.uniformContinuousOn_iff.1
    (isCompact_Icc.uniformContinuousOn_of_continuous (hLc.continuousOn (s := Icc a j))) π
    Real.pi_pos
  refine ⟨δ, hδ, fun v hv w hw hvw hclose => ?_⟩
  have haj : a < j := hv.1.trans_lt hv.2
  have him : ∀ q : ℝ × ℝ, a ≤ q.1 → q.1 < q.2 → q.2 ≤ j → q.2 - q.1 < δ →
      |(L q.2).im - (L q.1).im| < π := by
    intro q h1 h2 h3 h4
    have hd : dist q.2 q.1 < δ := by
      rw [Real.dist_eq, abs_of_pos (sub_pos.2 h2)]
      exact h4
    have h5 := huc q.2 ⟨h1.trans h2.le, h3⟩ q.1 ⟨h1, h2.le.trans h3⟩ hd
    rw [dist_eq_norm] at h5
    rw [← sub_im]
    exact (abs_im_le_norm _).trans_lt h5
  set S : Set (ℝ × ℝ) := {q | a ≤ q.1 ∧ q.1 < q.2 ∧ q.2 ≤ j ∧ q.2 - q.1 < δ} with hS
  have hSc : Convex ℝ S := by
    intro q hq q' hq' c d hc hd hcd
    have e1 : ∀ {u u' l : ℝ}, l ≤ u → l ≤ u' → l ≤ c * u + d * u' := fun h h' => by
      have := add_le_add (mul_le_mul_of_nonneg_left h hc) (mul_le_mul_of_nonneg_left h' hd)
      rwa [← add_mul, hcd, one_mul] at this
    have e2 : ∀ {u u' l : ℝ}, u < l → u' < l → c * u + d * u' < l := fun h h' => by
      have := convex_Iio (𝕜 := ℝ) _ (mem_Iio.2 h) (mem_Iio.2 h') hc hd hcd
      simpa using this
    have e3 : ∀ {u u' l : ℝ}, u ≤ l → u' ≤ l → c * u + d * u' ≤ l := fun h h' => by
      have := convex_Iic (𝕜 := ℝ) _ (mem_Iic.2 h) (mem_Iic.2 h') hc hd hcd
      simpa using this
    refine ⟨?_, ?_, ?_, ?_⟩
    · simpa using e1 hq.1 hq'.1
    · have := e2 (l := 0) (sub_neg.2 hq.2.1) (sub_neg.2 hq'.2.1)
      simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      nlinarith
    · simpa using e3 hq.2.2.1 hq'.2.2.1
    · have := e2 hq.2.2.2 hq'.2.2.2
      simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      nlinarith
  -- the two arguments of the chord from `η v` to `η w`
  have harg : ∀ v w : ℝ, (strand p x i m).arg v w =
      logSecants univ L v w + expTurn (L v) (L w) + ((i + m : ℤ) : ℝ) * (2 * π) := by
    intro v w
    rw [strand, hg.line_arg]
  have hp : N29_1.ProperLine L :=
    ⟨hLc, hg.inj_tip, hg.lo_tip, N29_1.tendsto_re_tipLog_atTop hg.log⟩
  set Δ : ℝ × ℝ → ℝ := fun q =>
    (strand p x i m).arg q.1 q.2 - turn (y q.1) (y q.2) - σ.select 0 π with hΔ
  have hyinj : InjOn y (Icc a j) := by
    by_cases h : σ = Side.left
    · rw [Side.select, ite_eq_left h] at hym
      exact hym.injOn
    · rw [Side.select, ite_eq_right h] at hym
      exact hym.injOn
  have hmem : ∀ u ∈ Icc a j, ((y u : ℝ) : ℂ) ∈ closure (halfDisk 2) := by
    intro u hu
    refine mem_closure_halfDisk ?_ (by simp)
    rw [norm_real, Real.norm_eq_abs]
    linarith [hyI u hu]
  have hI1 : ∀ q ∈ S, q.1 ∈ Icc a j := fun q hq => ⟨hq.1, hq.2.1.le.trans hq.2.2.1⟩
  have hI2 : ∀ q ∈ S, q.2 ∈ Icc a j := fun q hq => ⟨hq.1.trans hq.2.1.le, hq.2.2.1⟩
  have hyne : ∀ q ∈ S, ((y q.1 : ℝ) : ℂ) ≠ ((y q.2 : ℝ) : ℂ) := fun q hq h =>
    hq.2.1.ne (hyinj (hI1 q hq) (hI2 q hq) (ofReal_injective h))
  have hΔc : ContinuousOn Δ S := by
    have h1 : ContinuousOn (fun q : ℝ × ℝ => logSecants univ L q.1 q.2) S :=
      (logSecants_spec hp).1.1.mono fun q hq => ⟨mem_univ _, mem_univ _, hq.2.1⟩
    have h2 : ContinuousOn (fun q : ℝ × ℝ => expTurn (L q.1) (L q.2)) S := by
      intro q hq
      have h := tendsto_expTurn (l := 𝓝[S] q) (a := fun q => L q.1) (c := fun q => L q.2)
        ((hLc.comp continuous_fst).continuousAt.continuousWithinAt)
        ((hLc.comp continuous_snd).continuousAt.continuousWithinAt)
        (him q hq.1 hq.2.1 hq.2.2.1 hq.2.2.2)
      exact h
    have h3 : ContinuousOn (fun q : ℝ × ℝ => turn (y q.1) (y q.2)) S := by
      have hy : ContinuousOn (fun q : ℝ × ℝ => (((y q.1 : ℝ) : ℂ), ((y q.2 : ℝ) : ℂ))) S :=
        (continuous_ofReal.comp_continuousOn
            (hyc.comp continuous_fst.continuousOn hI1)).prodMk
          (continuous_ofReal.comp_continuousOn (hyc.comp continuous_snd.continuousOn hI2))
      exact hpl.1.comp hy fun q hq => ⟨hmem _ (hI1 q hq), hmem _ (hI2 q hq), hyne q hq⟩
    have h4 : ContinuousOn (fun q : ℝ × ℝ =>
        logSecants univ L q.1 q.2 + expTurn (L q.1) (L q.2) + ((i + m : ℤ) : ℝ) * (2 * π)
          - turn (y q.1) (y q.2) - σ.select 0 π) S :=
      (((h1.add h2).add (continuousOn_const (c := ((i + m : ℤ) : ℝ) * (2 * π)))).sub h3).sub
        (continuousOn_const (c := σ.select 0 π))
    refine h4.congr fun q _ => ?_
    simp only [hΔ, harg]
  -- both are arguments of the same chord, so they differ by whole turns
  have hΔz : ∀ q ∈ S, ∃ n : ℤ, Δ q = n * (2 * π) := by
    intro q hq
    have hLne : L q.1 ≠ L q.2 := fun h => hq.2.1.ne (hg.inj_tip h)
    have hQ : expQuot (L q.2 - L q.1) ≠ 0 := by
      refine slitPlane_ne_zero (expQuot_mem_slitPlane ?_)
      rw [sub_im]
      exact him q hq.1 hq.2.1 hq.2.2.1 hq.2.2.2
    have hA : ArgOf (logSecants univ L q.1 q.2 + expTurn (L q.1) (L q.2))
        (e.η q.2 - e.η q.1) := by
      have h := argOf_mul ((logSecants_spec hp).1.2 q ⟨mem_univ _, mem_univ _, hq.2.1⟩)
        (argOf_exp_sub hLne hQ)
      rwa [mul_div_cancel₀ _ (sub_ne_zero.2 hLne.symm), hL, hg.exp_tip, hg.exp_tip, ← hL] at h
    have hB : ArgOf (turn (y q.1) (y q.2) + σ.select 0 π) (e.η q.2 - e.η q.1) := by
      have h := (hpl.2 _ (hmem _ (hI1 q hq)) _ (hmem _ (hI2 q hq)) (hyne q hq)).1
      rw [hyf _ (hI1 q hq), hyf _ (hI2 q hq)] at h
      have hne0 : ((y q.2 : ℝ) : ℂ) - ((y q.1 : ℝ) : ℂ) ≠ 0 := sub_ne_zero.2 (hyne q hq).symm
      by_cases hσ : σ = Side.left
      · rw [Side.select, ite_eq_left hσ] at hym ⊢
        have hd : 0 < y q.2 - y q.1 := sub_pos.2 (hym (hI1 q hq) (hI2 q hq) hq.2.1)
        have h0 : ArgOf 0 (((y q.2 - y q.1 : ℝ)) : ℂ) := by
          refine ⟨ofReal_ne_zero.2 hd.ne', ?_⟩
          simp only [cis, norm_real, Real.norm_of_nonneg hd.le, ofReal_zero, zero_mul,
            Complex.exp_zero, mul_one]
        have h' := argOf_mul h h0
        rwa [ofReal_sub, div_mul_cancel₀ _ hne0] at h'
      · rw [Side.select, ite_eq_right hσ] at hym ⊢
        have hd : 0 < y q.1 - y q.2 := sub_pos.2 (hym (hI1 q hq) (hI2 q hq) hq.2.1)
        have h0 : ArgOf π (-(((y q.1 - y q.2 : ℝ)) : ℂ)) := by
          refine ⟨neg_ne_zero.2 (ofReal_ne_zero.2 hd.ne'), ?_⟩
          simp only [cis, norm_neg, norm_real, Real.norm_of_nonneg hd.le, Complex.exp_pi_mul_I,
            mul_neg, mul_one]
        have h' := argOf_mul h h0
        rwa [ofReal_sub, neg_sub, div_mul_cancel₀ _ hne0] at h'
    have hcis : cis (logSecants univ L q.1 q.2 + expTurn (L q.1) (L q.2))
        = cis (turn (y q.1) (y q.2) + σ.select 0 π) :=
      mul_left_cancel₀ (ofReal_ne_zero.2 (norm_ne_zero_iff.2 hA.1)) (hA.2.symm.trans hB.2)
    obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 hcis
    have h2 := congrArg Complex.im hn
    simp at h2
    refine ⟨n + (i + m), ?_⟩
    simp only [hΔ, harg]
    push_cast
    linarith
  -- the corner `(j, j)`
  obtain ⟨v0, hv0, hv0a, hv0j, hv0δ⟩ : ∃ v0,
      (strand p x i m).arg v0 j - turn (y v0) 0 = σ.select 0 π ∧ a ≤ v0 ∧ v0 < j ∧
        j - v0 < δ := by
    have h1 : ∀ᶠ v in 𝓝[<] j, a ≤ v ∧ v < j ∧ j - v < δ := by
      filter_upwards [Ioo_mem_nhdsLT (max_lt haj (sub_lt_self j hδ))] with v hv
      have h2 := (le_max_left a (j - δ)).trans_lt hv.1
      have h3 := (le_max_right a (j - δ)).trans_lt hv.1
      exact ⟨h2.le, hv.2, by linarith⟩
    obtain ⟨v, h2, h3⟩ := (hturn.and h1).exists
    exact ⟨v, h2, h3⟩
  have h0S : (v0, j) ∈ S := ⟨hv0a, hv0j, le_rfl, hv0δ⟩
  have h0 : Δ (v0, j) = 0 := by
    simp only [hΔ, hyj, ofReal_zero]
    linarith
  have hS' : (v, w) ∈ S := ⟨hv.1, hvw, hw.2.le, hclose⟩
  have hconst : Δ (v, w) = Δ (v0, j) :=
    N27_1.Q025.Items.const_of_turns hSc.isPreconnected hΔc hΔz hS' h0S
  rw [h0] at hconst
  simp only [hΔ] at hconst
  linarith

end IGBlueprint.Lib.N28_2W
