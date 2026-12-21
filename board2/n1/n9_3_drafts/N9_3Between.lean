import IGBlueprint.Updates
import IGBlueprint.Lib.N7_3Pocket
import IGBlueprint.Lib.N3_2FreeShore
import IGBlueprint.Lib.N7_3Base

/-!
# Node 9.3, Module 3: Existence and Orientation Uniqueness of `betweenChart` for `SafeWalks`

Given a middle curve `M` (`halfChord M ∧ M.Simple ∧ Disjoint M.trace .left.physicalRay ∧
Disjoint M.trace .right.physicalRay`) and safe walk pairs `SafeWalks .left M W_L` and
`SafeWalks .right M W_R`, let `S_L := shield W_L = W_L.2.rev` and `S_R := shield W_R = W_R.2.rev`.

This module proves (`betweenChart_safeWalks_spec`):
`∃ U : Window, points U ⊆ QuantumZipper.H ∧ IsBetween S_L S_R (onSphere U) (betweenChart S_L S_R)`.

Proof:
1. **Existence (`exists_isBetween_of_safeWalks`)**: `S_L` avoids `.right.physicalRay`, so it has a
   full right pocket `P₁ := incident S_L 1`; `S_R` lies in `closure (onSphere P₁.dom)` and avoids
   `S_L.openTrace`, so `S_R' := S_R.map (InverseOn P₁.chart (closure half))` avoids `.left.physicalRay`
   and has a full left pocket `P₂ := incident S_R' (-1)`. Then `f_bet := P₁.chart ∘ P₂.chart`
   satisfies `IsBetween S_L S_R (P₁.chart '' onSphere P₂.dom) f_bet` with `U_bet ⊆ half`!
2. **Orientation uniqueness (`isBetween_region_unique`)**: via an explicit continuous logarithm on
   the compact closed unit disk `closedBall (0 : ℂ) 1` (`exists_continuousOn_log_closedBall`) and the
   Blaschke factor `(z - w₀)/(z - star w₀)` on the Möbius image `M₀(z) = (z - z₁)/(z + i)`
   (`arg_change_of_simple_zero`), any strip chart onto `U_bet` has boundary argument change `+2π`
   along `ℝ`, whereas any strip chart onto a disjoint region containing `-i` has boundary argument
   change `-2π`, yielding `4π = 0`, contradiction!

Imports ONLY `S07`/`S08`/`S09`-free modules.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric Complex
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N9_3Between

open IGBlueprint QuantumZipper

private theorem mem_closure_half_of_im {z : ℂ} (hz : 0 ≤ z.im) : pt z ∈ closure half := by
  rcases hz.lt_or_eq with h | h
  · exact subset_closure (N17_2Chart.mem_half.2 h)
  · have e : z = (z.re : ℂ) := Complex.ext rfl (by simp [h])
    rw [e]; exact N9_8.realPt_mem_closure_half z.re

private theorem subset_of_frontier {C V : Set Sph} (hC : IsPreconnected C) (hV : IsOpen V)
    (hfr : ∀ x ∈ C, x ∉ frontier V) (hne : (C ∩ V).Nonempty) : C ⊆ V := by
  refine hC.subset_left_of_subset_union (v := (closure V)ᶜ) hV isClosed_closure.isOpen_compl ?_ ?_ hne
  · rw [Set.disjoint_left]; intro x hx hx'; exact hx' (subset_closure hx)
  · intro x hx
    by_cases hxV : x ∈ V
    · exact Or.inl hxV
    · right; intro hcl; exact hfr x hx (by rw [hV.frontier_eq]; exact ⟨hcl, hxV⟩)

private theorem near_ball {c : Curve} {x : ℝ} (hx : realPt x ∉ c.trace) :
    ∃ r0 > 0, Metric.ball (x : ℂ) r0 ∩ {w : ℂ | 0 < w.im} ⊆ QuantumZipper.H \ c.finiteTrace := by
  have hcl : IsClosed c.finiteTrace := (N9_8.isClosed_trace c).preimage OnePoint.continuous_coe
  obtain ⟨r0, hr0, hball⟩ := Metric.isOpen_iff.1 hcl.isOpen_compl _ (show (x : ℂ) ∈ _ from hx)
  exact ⟨r0, hr0, fun w hw => ⟨hw.2, hball hw.1⟩⟩

/-! ### 1. Explicit Continuous Logarithm on `closedBall (0 : ℂ) 1` and Blaschke Argument Change -/

/-- Any continuous nowhere-vanishing map `q : ℂ → ℂ` on the compact closed unit disk
`closedBall (0 : ℂ) 1` admits a continuous logarithm `L` on `closedBall (0 : ℂ) 1`
(`Complex.exp (L u) = q u`). -/
theorem exists_continuousOn_log_closedBall {q : ℂ → ℂ}
    (hq_cont : ContinuousOn q (Metric.closedBall (0 : ℂ) 1))
    (hq_ne : ∀ u ∈ Metric.closedBall (0 : ℂ) 1, q u ≠ 0) :
    ∃ L : ℂ → ℂ, ContinuousOn L (Metric.closedBall (0 : ℂ) 1) ∧
      ∀ u ∈ Metric.closedBall (0 : ℂ) 1, Complex.exp (L u) = q u := by
  have hcomp : IsCompact (Metric.closedBall (0 : ℂ) 1) := isCompact_closedBall 0 1
  have hne : (Metric.closedBall (0 : ℂ) 1).Nonempty := ⟨0, Metric.mem_closedBall_self zero_le_one⟩
  obtain ⟨u₀, hu₀, hmin⟩ := hcomp.exists_isMinOn hne (continuous_norm.comp_continuousOn hq_cont)
  let m : ℝ := ‖q u₀‖
  have hm : 0 < m := norm_pos_iff.2 (hq_ne u₀ hu₀)
  have huc := hcomp.uniformContinuousOn_of_continuous hq_cont
  rw [Metric.uniformContinuousOn_iff] at huc
  obtain ⟨δ, hδ, hδ_uc⟩ := huc (m / 2) (half_pos hm)
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / δ)
  have hN_pos : 0 < N := by
    by_contra h0; push_neg at h0
    have hN0 : N = 0 := Nat.le_zero.1 h0
    rw [hN0, Nat.cast_zero] at hN
    linarith [div_pos one_pos hδ]
  have hN_real : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.2 hN_pos
  have hinv_lt : (1 : ℝ) / (N : ℝ) < δ := by
    rw [div_lt_iff₀ hN_real]
    have h1 := (div_lt_iff₀ hδ).1 hN
    linarith
  let ptStep : ℕ → ℂ → ℂ := fun k u => (((k : ℝ) / (N : ℝ)) : ℂ) * u
  have hpt_mem : ∀ k ≤ N, ∀ u ∈ Metric.closedBall (0 : ℂ) 1, ptStep k u ∈ Metric.closedBall (0 : ℂ) 1 :=
    fun k hk u hu => by
      rw [Metric.mem_closedBall, dist_zero_right] at hu ⊢
      rw [show ptStep k u = (((k : ℝ) / (N : ℝ)) : ℂ) * u from rfl, norm_mul, Complex.norm_real,
        Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      have hle : (k : ℝ) / (N : ℝ) ≤ 1 := (div_le_one hN_real).2 (Nat.cast_le.2 hk)
      nlinarith [norm_nonneg u]
  have hstep_slit : ∀ k < N, ∀ u ∈ Metric.closedBall (0 : ℂ) 1,
      q (ptStep (k + 1) u) / q (ptStep k u) ∈ Complex.slitPlane := fun k hk u hu => by
    have hmem1 := hpt_mem k hk.le u hu
    have hmem2 := hpt_mem (k + 1) hk u hu
    have hdist : dist (ptStep (k + 1) u) (ptStep k u) < δ := by
      rw [dist_eq_norm]
      have hdiff : ptStep (k + 1) u - ptStep k u = (((1 : ℝ) / (N : ℝ)) : ℂ) * u := by
        simp only [ptStep]; push_cast; ring
      rw [hdiff, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      have hu1 : ‖u‖ ≤ 1 := by rwa [Metric.mem_closedBall, dist_zero_right] at hu
      calc (1 / (N : ℝ)) * ‖u‖ ≤ (1 / (N : ℝ)) * 1 := mul_le_mul_of_nonneg_left hu1 (by positivity)
        _ < δ := by linarith
    have hq_diff : ‖q (ptStep (k + 1) u) - q (ptStep k u)‖ < m / 2 := by
      simpa [dist_eq_norm] using hδ_uc _ hmem2 _ hmem1 hdist
    have hq_lb : m ≤ ‖q (ptStep k u)‖ := hmin hmem1
    have hrat : ‖q (ptStep (k + 1) u) / q (ptStep k u) - 1‖ < 1 / 2 := by
      have hne0 := hq_ne _ hmem1
      rw [show q (ptStep (k + 1) u) / q (ptStep k u) - 1 =
        (q (ptStep (k + 1) u) - q (ptStep k u)) / q (ptStep k u) by field_simp [hne0], norm_div]
      rw [div_lt_iff₀ (norm_pos_iff.2 hne0)]
      linarith
    left
    have hre := (Complex.re_le_norm (1 - q (ptStep (k + 1) u) / q (ptStep k u))).trans
      (by rw [norm_sub_rev]; exact hrat.le)
    simp only [Complex.sub_re, Complex.one_re] at hre
    linarith
  let L : ℂ → ℂ := fun u =>
    Complex.log (q 0) + ∑ k ∈ Finset.range N, Complex.log (q (ptStep (k + 1) u) / q (ptStep k u))
  refine ⟨L, ?_, ?_⟩
  · refine continuousOn_const.add (continuousOn_finset_sum _ fun k hk => ?_)
    have hkN : k < N := Finset.mem_range.1 hk
    intro u hu
    have hq1 : ContinuousWithinAt (fun w => q (ptStep (k + 1) w)) (Metric.closedBall 0 1) u :=
      (hq_cont _ (hpt_mem (k + 1) hkN u hu)).comp
        (continuous_const.mul continuous_id).continuousWithinAt (fun w hw => hpt_mem (k + 1) hkN w hw)
    have hq0 : ContinuousWithinAt (fun w => q (ptStep k w)) (Metric.closedBall 0 1) u :=
      (hq_cont _ (hpt_mem k hkN.le u hu)).comp
        (continuous_const.mul continuous_id).continuousWithinAt (fun w hw => hpt_mem k hkN.le w hw)
    exact (Complex.continuousAt_clog (hstep_slit k hkN u hu)).comp_continuousWithinAt
      (hq1.div hq0 (hq_ne _ (hpt_mem k hkN.le u hu)))
  · intro u hu
    simp only [L, Complex.exp_add, Complex.exp_sum, Complex.exp_log (hq_ne 0 (Metric.mem_closedBall_self zero_le_one))]
    have hprod : ∏ k ∈ Finset.range N, Complex.exp (Complex.log (q (ptStep (k + 1) u) / q (ptStep k u))) =
        q (ptStep N u) / q (ptStep 0 u) := by
      have hterm : ∀ k ∈ Finset.range N,
          Complex.exp (Complex.log (q (ptStep (k + 1) u) / q (ptStep k u))) =
            q (ptStep (k + 1) u) / q (ptStep k u) := fun k hk =>
        Complex.exp_log (div_ne_zero (hq_ne _ (hpt_mem (k + 1) (Finset.mem_range.1 hk) u hu))
          (hq_ne _ (hpt_mem k (Finset.mem_range.1 hk).le u hu)))
      rw [Finset.prod_congr rfl hterm]
      clear hterm
      induction N with
      | zero => exact absurd hN_pos (lt_irrefl 0)
      | succ m ih =>
        -- Telescoping product on `Finset.range`
        have htel : ∀ M : ℕ, M ≤ m + 1 →
            ∏ k ∈ Finset.range M, (q (ptStep (k + 1) u) / q (ptStep k u)) =
              q (ptStep M u) / q (ptStep 0 u) := by
          intro M
          induction M with
          | zero => intro _; simp [div_self (hq_ne _ (hpt_mem 0 (Nat.zero_le _) u hu))]
          | succ j ihj =>
            intro hj
            rw [Finset.prod_range_succ, ihj (Nat.le_of_succ_le hj)]
            have hne_j : q (ptStep j u) ≠ 0 := hq_ne _ (hpt_mem j (Nat.le_of_succ_le hj) u hu)
            have hne_0 : q (ptStep 0 u) ≠ 0 := hq_ne _ (hpt_mem 0 (Nat.zero_le _) u hu)
            field_simp [hne_j, hne_0]
        exact htel (m + 1) le_rfl
    rw [hprod]
    have h0 : ptStep 0 u = 0 := by simp [ptStep]
    have hN_eq : ptStep N u = u := by simp [ptStep, div_self hN_real.ne']
    rw [h0, hN_eq, mul_div_cancel₀ _ (hq_ne 0 (Metric.mem_closedBall_self zero_le_one))]

/-- Any holomorphic map `h : H → ℂ` extending continuously to `closure half` (including `pole`),
nonzero on `ℝ ∪ {∞}`, with a unique simple zero `w₀ ∈ H` (`h w₀ = 0`, `deriv h w₀ ≠ 0`,
`∀ z ∈ H, h z = 0 → z = w₀`), admits a continuous argument lift `a : ℝ → ℝ` on `ℝ` with
`h t / ‖h t‖ = exp (i * a t)` and net change `a(+∞) - a(-∞) = +2π`. -/
theorem arg_change_of_simple_zero {h : ℂ → ℂ} {h_inf : ℂ} {w₀ : ℂ}
    (hw₀ : w₀ ∈ QuantumZipper.H)
    (hh_diff : DifferentiableOn ℂ h QuantumZipper.H)
    (hh_cont : ContinuousOn h QuantumZipper.Hbar)
    (hh_inf : Tendsto h (Filter.cocompact ℂ ⊓ 𝓟 QuantumZipper.Hbar) (𝓝 h_inf))
    (hh_w₀ : h w₀ = 0) (hh_dw₀ : deriv h w₀ ≠ 0)
    (hh_nz_H : ∀ z ∈ QuantumZipper.H, z ≠ w₀ → h z ≠ 0)
    (hh_nz_R : ∀ t : ℝ, h (t : ℂ) ≠ 0) (hh_nz_inf : h_inf ≠ 0) :
    ∃ (a : ℝ → ℝ) (c : ℝ), Continuous a ∧
      (∀ t : ℝ, h (t : ℂ) = (‖h (t : ℂ)‖ : ℂ) * Complex.exp ((a t : ℂ) * Complex.I)) ∧
      Tendsto a atBot (𝓝 (c - 2 * π)) ∧ Tendsto a atTop (𝓝 c) := by
  -- Define `q : ℂ → ℂ` on `Hbar` by dividing out the Blaschke factor `(z - w₀)/(z - star w₀)`
  have hstar_not_Hbar : ∀ z ∈ QuantumZipper.Hbar, z - star w₀ ≠ 0 := fun z hz h0 => by
    have heq : z = star w₀ := sub_eq_zero.1 h0
    have him : z.im = -w₀.im := by rw [heq]; simp
    have : 0 ≤ z.im := hz
    have : 0 < w₀.im := hw₀
    linarith
  let qH : ℂ → ℂ := fun z =>
    if z = w₀ then deriv h w₀ * (w₀ - star w₀) else h z * (z - star w₀) / (z - w₀)
  have hqH_nz : ∀ z ∈ QuantumZipper.Hbar, qH z ≠ 0 := fun z hz => by
    dsimp only [qH]; split_ifs with hzw
    · refine mul_ne_zero hh_dw₀ (sub_ne_zero.2 fun heq => ?_)
      have := congrArg Complex.im heq; simp at this
      have : 0 < w₀.im := hw₀; linarith
    · refine div_ne_zero (mul_ne_zero ?_ (hstar_not_Hbar z hz)) (sub_ne_zero.2 hzw)
      rcases eq_or_lt_of_le (show 0 ≤ z.im from hz) with him0 | himp
      · rw [show z = (z.re : ℂ) by exact Complex.ext rfl (by simp [← him0])]; exact hh_nz_R z.re
      · exact hh_nz_H z himp hzw
  have hqH_cont : ContinuousOn qH QuantumZipper.Hbar := by
    intro z hz
    by_cases hzw : z = w₀
    · subst hzw
      have hH_mem : QuantumZipper.H ∈ 𝓝 w₀ := QuantumZipper.isOpen_H.mem_nhds hw₀
      have hda := hh_diff.differentiableAt hH_mem
      have hslope : Tendsto (fun u => (h u - h w₀) / (u - w₀)) (𝓝[≠] w₀) (𝓝 (deriv h w₀)) :=
        hasDerivAt_iff_tendsto_slope.1 hda.hasDerivAt
      have hlim : Tendsto qH (𝓝[≠] w₀) (𝓝 (qH w₀)) := by
        have h1 : Tendsto (fun u => ((h u - h w₀) / (u - w₀)) * (u - star w₀)) (𝓝[≠] w₀)
            (𝓝 (deriv h w₀ * (w₀ - star w₀))) :=
          hslope.mul ((continuous_id.sub continuous_const).continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
        refine h1.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with u hu
        have hu' : u ≠ w₀ := hu
        simp only [qH, if_neg hu', hh_w₀, sub_zero]; ring
      have hcont_at : ContinuousAt qH w₀ := continuousAt_iff_punctured_nhds.2 hlim
      exact hcont_at.continuousWithinAt
    · have hcont_expr : ContinuousWithinAt (fun u => h u * (u - star w₀) / (u - w₀)) QuantumZipper.Hbar z :=
        ((hh_cont z hz).mul (continuous_id.sub continuous_const).continuousWithinAt).div
          (continuous_id.sub continuous_const).continuousWithinAt (sub_ne_zero.2 hzw)
      refine hcont_expr.congr_of_eventuallyEq ?_ (by simp [qH, hzw])
      filter_upwards [nhdsWithin_le_nhds (isOpen_ne.mem_nhds hzw)] with u hu
      simp [qH, hu]
  have hqH_inf : Tendsto qH (Filter.cocompact ℂ ⊓ 𝓟 QuantumZipper.Hbar) (𝓝 h_inf) := by
    -- `(z - star w₀) / (z - w₀) = 1 + (w₀ - star w₀) / (z - w₀) → 1` at `cocompact ℂ`!
    have hrat : Tendsto (fun z : ℂ => (z - star w₀) / (z - w₀)) (Filter.cocompact ℂ) (𝓝 1) := by
      have hinv : Tendsto (fun z : ℂ => (z - w₀)⁻¹) (Filter.cocompact ℂ) (𝓝 0) := by
        rw [← Metric.cobounded_eq_cocompact]
        have hsub : Tendsto (fun z : ℂ => z - w₀) (Metric.cobounded ℂ) (Metric.cobounded ℂ) := by
          rw [← tendsto_norm_atTop_iff_cobounded]
          refine tendsto_atTop_mono (fun z => ?_)
            (tendsto_norm_cobounded_atTop.atTop_add tendsto_const_nhds (b := -‖w₀‖))
          have := norm_sub_le z w₀; linarith [norm_sub_norm_le z w₀]
        exact tendsto_inv₀_cobounded.comp hsub
      have h1 : Tendsto (fun z : ℂ => 1 + (w₀ - star w₀) * (z - w₀)⁻¹) (Filter.cocompact ℂ) (𝓝 1) := by
        simpa using tendsto_const_nhds.add (tendsto_const_nhds.mul hinv)
      refine h1.congr' ?_
      filter_upwards [Filter.mem_cocompact.2 ⟨Metric.closedBall 0 (‖w₀‖ + 1), isCompact_closedBall _ _,
        fun z hz => hz⟩] with z hz
      have hne : z - w₀ ≠ 0 := by
        intro h0; have : z = w₀ := sub_eq_zero.1 h0
        apply hz; rw [this, Metric.mem_closedBall, dist_zero_right]; linarith
      field_simp [hne]; ring
    have hprod := hh_inf.mul (hrat.mono_left inf_le_left)
    rw [mul_one] at hprod
    refine hprod.congr' ?_
    filter_upwards [Filter.mem_inf_of_left (Filter.mem_cocompact.2 ⟨Metric.closedBall 0 (‖w₀‖ + 1),
      isCompact_closedBall _ _, fun z hz => hz⟩)] with z hz
    have hne : z ≠ w₀ := fun h0 => hz (by rw [h0, Metric.mem_closedBall, dist_zero_right]; linarith)
    simp only [qH, if_neg hne, mul_div_assoc]
  -- Pull `qH` back to `closedBall (0 : ℂ) 1` via inverse Cayley `u ↦ i * (1 + u) / (1 - u)` (sending `1 ↦ ∞`)!
  let cayInv : ℂ → ℂ := fun u => Complex.I * (1 + u) / (1 - u)
  let cay : ℂ → ℂ := fun z => (z - Complex.I) / (z + Complex.I)
  have hcayInv_Hbar : ∀ u ∈ Metric.closedBall (0 : ℂ) 1, u ≠ 1 → cayInv u ∈ QuantumZipper.Hbar :=
    fun u hu hu1 => by
      show 0 ≤ (cayInv u).im
      have hne : 1 - u ≠ 0 := sub_ne_zero.2 hu1.symm
      have him : (cayInv u).im = (1 - ‖u‖ ^ 2) / ‖1 - u‖ ^ 2 := by
        have h1 : cayInv u = (Complex.I * (1 + u) * star (1 - u)) / (‖1 - u‖ ^ 2 : ℂ) := by
          dsimp only [cayInv]
          rw [← Complex.mul_conj', mul_div_mul_right _ _ (star_ne_zero.2 hne)]
          ring
        rw [h1, show (‖1 - u‖ ^ 2 : ℂ) = ((‖1 - u‖ ^ 2 : ℝ) : ℂ) by push_cast; rfl,
          Complex.div_ofReal_im]
        congr 1
        simp only [Complex.mul_im, Complex.mul_re, Complex.I_re, Complex.I_im,
          Complex.add_re, Complex.add_im, Complex.one_re, Complex.one_im,
          Complex.star_def, Complex.conj_re, Complex.conj_im, Complex.sub_re, Complex.sub_im,
          Complex.sq_norm, Complex.normSq_apply]
        ring
      rw [him]
      have hu1' : ‖u‖ ≤ 1 := by rwa [Metric.mem_closedBall, dist_zero_right] at hu
      exact div_nonneg (by nlinarith [norm_nonneg u]) (sq_nonneg _)
  let qD : ℂ → ℂ := fun u => if u = 1 then h_inf else qH (cayInv u)
  have hqD_nz : ∀ u ∈ Metric.closedBall (0 : ℂ) 1, qD u ≠ 0 := fun u hu => by
    dsimp only [qD]; split_ifs with h1
    · exact hh_nz_inf
    · exact hqH_nz _ (hcayInv_Hbar u hu h1)
  have hqD_cont : ContinuousOn qD (Metric.closedBall (0 : ℂ) 1) := by
    intro u hu
    by_cases h1 : u = 1
    · subst h1
      rw [ContinuousWithinAt, show qD 1 = h_inf by simp [qD]]
      have htend : Tendsto cayInv (𝓝[Metric.closedBall (0 : ℂ) 1 \ {1}] 1)
          (Filter.cocompact ℂ ⊓ 𝓟 QuantumZipper.Hbar) := by
        refine tendsto_inf.2 ⟨?_, ?_⟩
        · rw [← Metric.cobounded_eq_cocompact, ← tendsto_norm_atTop_iff_cobounded]
          have hnum : Tendsto (fun w : ℂ => ‖Complex.I * (1 + w)‖) (𝓝[Metric.closedBall (0 : ℂ) 1 \ {1}] 1) (𝓝 2) := by
            have h1' : Continuous fun w : ℂ => ‖Complex.I * (1 + w)‖ :=
              (continuous_const.mul (continuous_const.add continuous_id)).norm
            have hval : ‖Complex.I * (1 + (1 : ℂ))‖ = 2 := by
              rw [norm_mul, Complex.norm_I, one_mul]; norm_num
            exact (hval ▸ h1'.continuousAt.tendsto).mono_left nhdsWithin_le_nhds
          have hden : Tendsto (fun w : ℂ => ‖1 - w‖) (𝓝[Metric.closedBall (0 : ℂ) 1 \ {1}] 1) (𝓝[>] 0) := by
            refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
            · have h1' : Continuous fun w : ℂ => ‖1 - w‖ := (continuous_const.sub continuous_id).norm
              simpa using h1'.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
            · filter_upwards [self_mem_nhdsWithin] with w hw
              exact norm_pos_iff.2 (sub_ne_zero.2 hw.2.symm)
          have hdiv := hnum.mul (tendsto_inv_nhdsGT_zero.comp hden)
          have htop : Tendsto (fun w : ℂ => ‖Complex.I * (1 + w)‖ * ‖1 - w‖⁻¹)
              (𝓝[Metric.closedBall (0 : ℂ) 1 \ {1}] 1) atTop :=
            Filter.Tendsto.pos_mul_atTop two_pos hnum (tendsto_inv_nhdsGT_zero.comp hden)
          exact htop.congr fun w => by simp [cayInv, norm_div, div_eq_mul_inv]
        · rw [tendsto_principal]
          filter_upwards [self_mem_nhdsWithin] with w hw
          exact hcayInv_Hbar w hw.1 hw.2
      have hlim_ne : Tendsto qD (𝓝[Metric.closedBall (0 : ℂ) 1 \ {1}] 1) (𝓝 h_inf) :=
        (hqH_inf.comp htend).congr' (by
          filter_upwards [self_mem_nhdsWithin] with w hw
          simp [qD, hw.2])
      -- Add back the single point `1`
      rw [Metric.tendsto_nhdsWithin_nhds] at hlim_ne ⊢
      intro ε hε
      obtain ⟨δ, hδ, hball⟩ := hlim_ne ε hε
      refine ⟨δ, hδ, fun w hw hwd => ?_⟩
      by_cases hw1 : w = 1
      · subst hw1; simp [qD, hε]
      · exact hball ⟨hw, hw1⟩ hwd
    · have hS_mem : Metric.closedBall (0 : ℂ) 1 \ {1} ∈ 𝓝[Metric.closedBall (0 : ℂ) 1] u :=
        inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds (isOpen_ne.mem_nhds h1))
      have hcay_c : ContinuousWithinAt cayInv (Metric.closedBall (0 : ℂ) 1 \ {1}) u :=
        ((continuous_const.mul (continuous_const.add continuous_id)).div
          (continuous_const.sub continuous_id) (sub_ne_zero.2 (Ne.symm h1))).continuousWithinAt
      have hcomp : ContinuousWithinAt (qH ∘ cayInv) (Metric.closedBall (0 : ℂ) 1 \ {1}) u :=
        (hqH_cont _ (hcayInv_Hbar u hu h1)).comp hcay_c fun w hw => hcayInv_Hbar w hw.1 hw.2
      have hcomp2 : ContinuousWithinAt (qH ∘ cayInv) (Metric.closedBall (0 : ℂ) 1) u :=
        continuousWithinAt_of_nhdsWithin_eq (by rw [nhdsWithin_eq_iff_eventuallyEq]; exact Filter.eventuallyEq_of_mem hS_mem fun _ _ => rfl) |>.mp hcomp
      -- Simpler via `ContinuousWithinAt.congr_of_eventuallyEq` directly on `nhdsWithin`:
      rw [ContinuousWithinAt]
      have hlim := hcomp.tendsto.mono_left (le_inf le_rfl (le_principal_iff.2 hS_mem) |> fun h => by
        rwa [nhdsWithin, inf_assoc, ← inf_principal] at h)
      refine hlim.congr' ?_
      filter_upwards [hS_mem] with w hw
      simp [qD, hw.2]
  -- Extract continuous log `L` on `closedBall (0 : ℂ) 1`!
  obtain ⟨L, hL_cont, hL_exp⟩ := exists_continuousOn_log_closedBall hqD_cont hqD_nz
  -- Pull back along `t ↦ cay (t : ℂ) ∈ sphere 0 1 ⊆ closedBall 0 1`!
  have hcay_mem : ∀ t : ℝ, cay (t : ℂ) ∈ Metric.closedBall (0 : ℂ) 1 := fun t => by
    rw [Metric.mem_closedBall, dist_zero_right]
    have hnorm : ‖cay (t : ℂ)‖ = 1 := by
      dsimp only [cay]
      rw [norm_div, ← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), Complex.sq_norm, Complex.sq_norm,
        Complex.normSq_apply, Complex.normSq_apply]
      simp; ring
    rw [hnorm]
  have hcay_ne1 : ∀ t : ℝ, cay (t : ℂ) ≠ 1 := fun t h1 => by
    have hne : (t : ℂ) + Complex.I ≠ 0 := by
      intro h0; have := congrArg Complex.im h0; simp at this
    have := (div_eq_one_iff_eq hne).1 h1
    have := congrArg Complex.im this; simp at this
  have hcayInv_cay : ∀ t : ℝ, cayInv (cay (t : ℂ)) = (t : ℂ) := fun t => by
    have hne : (t : ℂ) + Complex.I ≠ 0 := by
      intro h0; have := congrArg Complex.im h0; simp at this
    dsimp only [cayInv, cay]
    field_simp [hne]; ring_nf; rw [Complex.I_sq]; ring
  have hcay_cont : Continuous fun t : ℝ => cay (t : ℂ) := by
    refine (Complex.continuous_ofReal.sub continuous_const).div
      (Complex.continuous_ofReal.add continuous_const) fun t => ?_
    intro h0; have := congrArg Complex.im h0; simp at this
  have hcay_top : Tendsto (fun t : ℝ => cay (t : ℂ)) atTop (𝓝 1) := by
    have h1 : Tendsto (fun t : ℝ => 1 - (2 * Complex.I) * ((t : ℂ) + Complex.I)⁻¹) atTop (𝓝 1) := by
      have hinv : Tendsto (fun t : ℝ => ((t : ℂ) + Complex.I)⁻¹) atTop (𝓝 0) := by
        refine tendsto_inv₀_cobounded.comp ?_
        rw [← tendsto_norm_atTop_iff_cobounded]
        refine tendsto_atTop_mono (fun t => ?_) tendsto_id
        calc t ≤ |(t : ℝ)| := le_abs_self t
          _ = |((t : ℂ) + Complex.I).re| := by simp
          _ ≤ ‖(t : ℂ) + Complex.I‖ := Complex.abs_re_le_norm _
      simpa using tendsto_const_nhds.sub (tendsto_const_nhds.mul hinv)
    refine h1.congr fun t => ?_
    have hne : (t : ℂ) + Complex.I ≠ 0 := by intro h0; have := congrArg Complex.im h0; simp at this
    dsimp only [cay]; field_simp [hne]; ring
  have hcay_bot : Tendsto (fun t : ℝ => cay (t : ℂ)) atBot (𝓝 1) := by
    have h1 : Tendsto (fun t : ℝ => 1 - (2 * Complex.I) * ((t : ℂ) + Complex.I)⁻¹) atBot (𝓝 1) := by
      have hinv : Tendsto (fun t : ℝ => ((t : ℂ) + Complex.I)⁻¹) atBot (𝓝 0) := by
        refine tendsto_inv₀_cobounded.comp ?_
        rw [← tendsto_norm_atTop_iff_cobounded]
        refine tendsto_atTop_mono (fun t => ?_) tendsto_neg_atBot_atTop
        calc -t ≤ |(t : ℝ)| := neg_le_abs t
          _ = |((t : ℂ) + Complex.I).re| := by simp
          _ ≤ ‖(t : ℂ) + Complex.I‖ := Complex.abs_re_le_norm _
      simpa using tendsto_const_nhds.sub (tendsto_const_nhds.mul hinv)
    refine h1.congr fun t => ?_
    have hne : (t : ℂ) + Complex.I ≠ 0 := by intro h0; have := congrArg Complex.im h0; simp at this
    dsimp only [cay]; field_simp [hne]; ring
  -- Explicit continuous argument lift `a t := (L (cay t)).im + arg (t - w₀) - arg (t - star w₀)`!
  let a : ℝ → ℝ := fun t => (L (cay (t : ℂ))).im + ((t : ℂ) - w₀).arg - ((t : ℂ) - star w₀).arg
  have ha_cont : Continuous a := by
    have hL_c : Continuous fun t : ℝ => (L (cay (t : ℂ))).im :=
      Complex.continuous_im.comp (hL_cont.comp_continuous hcay_cont hcay_mem)
    have hslit1 : ∀ t : ℝ, (t : ℂ) - w₀ ∈ Complex.slitPlane := fun t => by
      right; simp only [Complex.sub_im, Complex.ofReal_im, zero_sub, neg_ne_zero]
      exact (show 0 < w₀.im from hw₀).ne'
    have hslit2 : ∀ t : ℝ, (t : ℂ) - star w₀ ∈ Complex.slitPlane := fun t => by
      right; simp only [Complex.sub_im, Complex.ofReal_im, Complex.star_def, Complex.conj_im,
        sub_neg_eq_add, zero_add]
      exact (show 0 < w₀.im from hw₀).ne'
    have ha1 : Continuous fun t : ℝ => ((t : ℂ) - w₀).arg :=
      continuous_iff_continuousAt.2 fun t =>
        (Complex.continuousAt_arg (hslit1 t)).comp (Complex.continuous_ofReal.sub continuous_const).continuousAt
    have ha2 : Continuous fun t : ℝ => ((t : ℂ) - star w₀).arg :=
      continuous_iff_continuousAt.2 fun t =>
        (Complex.continuousAt_arg (hslit2 t)).comp (Complex.continuous_ofReal.sub continuous_const).continuousAt
    exact (hL_c.add ha1).sub ha2
  refine ⟨a, (L 1).im, ha_cont, ?_, ?_, ?_⟩
  · -- `h t = ‖h t‖ * exp (a t * I)`
    intro t
    have hq_t : qH (t : ℂ) = Complex.exp (L (cay (t : ℂ))) := by
      have h1 := hL_exp (cay (t : ℂ)) (hcay_mem t)
      rw [show qD (cay (t : ℂ)) = qH (t : ℂ) by simp [qD, hcay_ne1 t, hcayInv_cay t]] at h1
      exact h1.symm
    have htw_ne : (t : ℂ) ≠ w₀ := fun heq => by
      have := congrArg Complex.im heq; simp at this; linarith [show 0 < w₀.im from hw₀]
    have htws_ne : (t : ℂ) - star w₀ ≠ 0 := hstar_not_Hbar (t : ℂ) (by simp)
    have hht : h (t : ℂ) = qH (t : ℂ) * (((t : ℂ) - w₀) / ((t : ℂ) - star w₀)) := by
      simp only [qH, if_neg htw_ne]
      field_simp [sub_ne_zero.2 htw_ne, htws_ne]
    have hnorm_eq : ‖(t : ℂ) - w₀‖ = ‖(t : ℂ) - star w₀‖ := by
      rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), Complex.sq_norm, Complex.sq_norm,
        Complex.normSq_apply, Complex.normSq_apply]
      simp; ring
    have hnorm_h : ‖h (t : ℂ)‖ = Real.exp (L (cay (t : ℂ))).re := by
      rw [hht, norm_mul, norm_div, hnorm_eq, div_self (norm_pos_iff.2 htws_ne).ne', mul_one,
        hq_t, Complex.norm_exp]
    have h1 := Complex.norm_mul_exp_arg_mul_I ((t : ℂ) - w₀)
    have h2 := Complex.norm_mul_exp_arg_mul_I ((t : ℂ) - star w₀)
    have hrat_eq : ((t : ℂ) - w₀) / ((t : ℂ) - star w₀) =
        Complex.exp (((((t : ℂ) - w₀).arg - ((t : ℂ) - star w₀).arg : ℝ) : ℂ) * Complex.I) := by
      rw [← h1, ← h2, hnorm_eq]
      have hne_n : (‖(t : ℂ) - star w₀‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (norm_pos_iff.2 htws_ne).ne'
      rw [mul_div_mul_left _ _ hne_n, ← Complex.exp_sub]
      congr 1; push_cast; ring
    have hexp_split : Complex.exp (L (cay (t : ℂ))) =
        (Real.exp (L (cay (t : ℂ))).re : ℂ) * Complex.exp (((L (cay (t : ℂ))).im : ℂ) * Complex.I) := by
      rw [← Complex.ofReal_exp, ← Complex.exp_add, Complex.re_add_im]
    rw [hht, hq_t, hrat_eq, hnorm_h, hexp_split, mul_assoc, ← Complex.exp_add]
    congr 1; push_cast; simp [a]; ring
  · -- `Tendsto a atBot (𝓝 ((L 1).im - 2 * π))`
    have hL_lim : Tendsto (fun t : ℝ => (L (cay (t : ℂ))).im) atBot (𝓝 (L 1).im) :=
      (Complex.continuous_im.continuousAt.tendsto).comp
        ((hL_cont 1 (Metric.mem_closedBall_self zero_le_one)).tendsto.comp
          (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hcay_bot
            (Eventually.of_forall hcay_mem)))
    have hrat_bot : ∀ y : ℝ, 0 < y →
        Tendsto (fun t : ℝ => (t - w₀.re) / √((t - w₀.re) ^ 2 + y ^ 2)) atBot (𝓝 (-1)) := fun y hy => by
      have hinv : Tendsto (fun t : ℝ => y ^ 2 / (t - w₀.re) ^ 2) atBot (𝓝 0) := by
        have hsq : Tendsto (fun t : ℝ => (t - w₀.re) ^ 2) atBot atTop := by
          have h1 : Tendsto (fun t : ℝ => -(t - w₀.re)) atBot atTop :=
            tendsto_neg_atBot_atTop.comp (tendsto_id.atBot_add tendsto_const_nhds)
          exact (tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp h1 |>.congr fun t => by ring
        exact tendsto_const_nhds.div_atTop hsq
      have h1 : Tendsto (fun t : ℝ => -(1 / √(1 + y ^ 2 / (t - w₀.re) ^ 2))) atBot (𝓝 (-1)) := by
        have hden : Tendsto (fun t : ℝ => √(1 + y ^ 2 / (t - w₀.re) ^ 2)) atBot (𝓝 1) := by
          simpa using (Real.continuous_sqrt.tendsto 1).comp (tendsto_const_nhds.add hinv)
        simpa using (tendsto_const_nhds.div hden one_ne_zero).neg
      refine h1.congr' ?_
      filter_upwards [Filter.eventually_lt_atBot w₀.re] with t ht
      have hneg : t - w₀.re < 0 := sub_neg.2 ht
      have hpos : 0 < -(t - w₀.re) := neg_pos.2 hneg
      have hsq_eq : (t - w₀.re) ^ 2 + y ^ 2 = (-(t - w₀.re)) ^ 2 * (1 + y ^ 2 / (t - w₀.re) ^ 2) := by
        field_simp [hneg.ne]; ring
      rw [hsq_eq, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hpos.le]
      field_simp [hpos.ne', (Real.sqrt_pos.2 (by positivity : 0 < 1 + y ^ 2 / (t - w₀.re) ^ 2)).ne']
    have ha1_bot : Tendsto (fun t : ℝ => ((t : ℂ) - w₀).arg) atBot (𝓝 (-π)) := by
      have h2 := (Real.continuous_arccos.tendsto (-1)).comp (hrat_bot w₀.im hw₀) |>.neg
      rw [Real.arccos_neg_one] at h2
      refine h2.congr fun t => ?_
      have him : ((t : ℂ) - w₀).im < 0 := by simp [show 0 < w₀.im from hw₀]
      have harg_neg : ((t : ℂ) - w₀).arg < 0 := Complex.arg_neg_iff.2 him
      have hcos : Real.cos (-((t : ℂ) - w₀).arg) = (t - w₀.re) / √((t - w₀.re) ^ 2 + w₀.im ^ 2) := by
        rw [Real.cos_neg, Complex.cos_arg (fun h0 => by rw [h0] at him; exact lt_irrefl 0 him)]
        have hn : ‖(t : ℂ) - w₀‖ = √((t - w₀.re) ^ 2 + w₀.im ^ 2) := by
          rw [Complex.norm_def, Complex.normSq_apply]; simp [pow_two]
        simp [hn]
      rw [← hcos, Real.arccos_cos (by linarith) (by linarith [Complex.neg_pi_lt_arg ((t : ℂ) - w₀)]), neg_neg]
    have ha2_bot : Tendsto (fun t : ℝ => ((t : ℂ) - star w₀).arg) atBot (𝓝 π) := by
      have h2 := (Real.continuous_arccos.tendsto (-1)).comp (hrat_bot w₀.im hw₀)
      rw [Real.arccos_neg_one] at h2
      refine h2.congr fun t => ?_
      have him : 0 < ((t : ℂ) - star w₀).im := by simp [show 0 < w₀.im from hw₀]
      have harg_nn : 0 ≤ ((t : ℂ) - star w₀).arg := Complex.arg_nonneg_iff.2 him.le
      have hcos : Real.cos ((t : ℂ) - star w₀).arg = (t - w₀.re) / √((t - w₀.re) ^ 2 + w₀.im ^ 2) := by
        rw [Complex.cos_arg (fun h0 => by rw [h0] at him; exact lt_irrefl 0 him)]
        have hn : ‖(t : ℂ) - star w₀‖ = √((t - w₀.re) ^ 2 + w₀.im ^ 2) := by
          rw [Complex.norm_def, Complex.normSq_apply]; simp [pow_two]
        simp [hn]
      rw [← hcos, Real.arccos_cos harg_nn (Complex.arg_le_pi _)]
    have hsum := (hL_lim.add ha1_bot).sub ha2_bot
    simpa [a, sub_eq_add_neg, add_assoc, two_mul] using hsum
  · -- `Tendsto a atTop (𝓝 (L 1).im)`
    have hL_lim : Tendsto (fun t : ℝ => (L (cay (t : ℂ))).im) atTop (𝓝 (L 1).im) :=
      (Complex.continuous_im.continuousAt.tendsto).comp
        ((hL_cont 1 (Metric.mem_closedBall_self zero_le_one)).tendsto.comp
          (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hcay_top
            (Eventually.of_forall hcay_mem)))
    have hrat_top : ∀ y : ℝ, 0 < y →
        Tendsto (fun t : ℝ => (t - w₀.re) / √((t - w₀.re) ^ 2 + y ^ 2)) atTop (𝓝 1) := fun y hy => by
      have hinv : Tendsto (fun t : ℝ => y ^ 2 / (t - w₀.re) ^ 2) atTop (𝓝 0) := by
        have hsq : Tendsto (fun t : ℝ => (t - w₀.re) ^ 2) atTop atTop :=
          (tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp (tendsto_id.atTop_add tendsto_const_nhds)
        exact tendsto_const_nhds.div_atTop hsq
      have h1 : Tendsto (fun t : ℝ => 1 / √(1 + y ^ 2 / (t - w₀.re) ^ 2)) atTop (𝓝 1) := by
        have hden : Tendsto (fun t : ℝ => √(1 + y ^ 2 / (t - w₀.re) ^ 2)) atTop (𝓝 1) := by
          simpa using (Real.continuous_sqrt.tendsto 1).comp (tendsto_const_nhds.add hinv)
        simpa using tendsto_const_nhds.div hden one_ne_zero
      refine h1.congr' ?_
      filter_upwards [Filter.eventually_gt_atTop w₀.re] with t ht
      have hpos : 0 < t - w₀.re := sub_pos.2 ht
      have hsq_eq : (t - w₀.re) ^ 2 + y ^ 2 = (t - w₀.re) ^ 2 * (1 + y ^ 2 / (t - w₀.re) ^ 2) := by
        field_simp [hpos.ne']; ring
      rw [hsq_eq, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hpos.le]
      field_simp [hpos.ne', (Real.sqrt_pos.2 (by positivity : 0 < 1 + y ^ 2 / (t - w₀.re) ^ 2)).ne']
    have ha1_top : Tendsto (fun t : ℝ => ((t : ℂ) - w₀).arg) atTop (𝓝 0) := by
      have h2 := (Real.continuous_arccos.tendsto 1).comp (hrat_top w₀.im hw₀) |>.neg
      rw [Real.arccos_one, neg_zero] at h2
      refine h2.congr fun t => ?_
      have him : ((t : ℂ) - w₀).im < 0 := by simp [show 0 < w₀.im from hw₀]
      have harg_neg : ((t : ℂ) - w₀).arg < 0 := Complex.arg_neg_iff.2 him
      have hcos : Real.cos (-((t : ℂ) - w₀).arg) = (t - w₀.re) / √((t - w₀.re) ^ 2 + w₀.im ^ 2) := by
        rw [Real.cos_neg, Complex.cos_arg (fun h0 => by rw [h0] at him; exact lt_irrefl 0 him)]
        have hn : ‖(t : ℂ) - w₀‖ = √((t - w₀.re) ^ 2 + w₀.im ^ 2) := by
          rw [Complex.norm_def, Complex.normSq_apply]; simp [pow_two]
        simp [hn]
      rw [← hcos, Real.arccos_cos (by linarith) (by linarith [Complex.neg_pi_lt_arg ((t : ℂ) - w₀)]), neg_neg]
    have ha2_top : Tendsto (fun t : ℝ => ((t : ℂ) - star w₀).arg) atTop (𝓝 0) := by
      have h2 := (Real.continuous_arccos.tendsto 1).comp (hrat_top w₀.im hw₀)
      rw [Real.arccos_one] at h2
      refine h2.congr fun t => ?_
      have him : 0 < ((t : ℂ) - star w₀).im := by simp [show 0 < w₀.im from hw₀]
      have harg_nn : 0 ≤ ((t : ℂ) - star w₀).arg := Complex.arg_nonneg_iff.2 him.le
      have hcos : Real.cos ((t : ℂ) - star w₀).arg = (t - w₀.re) / √((t - w₀.re) ^ 2 + w₀.im ^ 2) := by
        rw [Complex.cos_arg (fun h0 => by rw [h0] at him; exact lt_irrefl 0 him)]
        have hn : ‖(t : ℂ) - star w₀‖ = √((t - w₀.re) ^ 2 + w₀.im ^ 2) := by
          rw [Complex.norm_def, Complex.normSq_apply]; simp [pow_two]
        simp [hn]
      rw [← hcos, Real.arccos_cos harg_nn (Complex.arg_le_pi _)]
    have hsum := (hL_lim.add ha1_top).sub ha2_top
    simpa [a] using hsum

/-! ### 2. Existence and Uniqueness of `betweenChart` for `SafeWalks` -/

/-- Two continuous argument lifts of the same nowhere-zero curve on `ℝ` differ by a constant! -/
theorem arg_lift_sub_const {f : ℝ → ℂ} {a b : ℝ → ℝ} (ha : Continuous a) (hb : Continuous b)
    (hf : ∀ t : ℝ, f t ≠ 0)
    (hfa : ∀ t : ℝ, f t = (‖f t‖ : ℂ) * Complex.exp ((a t : ℂ) * Complex.I))
    (hfb : ∀ t : ℝ, f t = (‖f t‖ : ℂ) * Complex.exp ((b t : ℂ) * Complex.I)) :
    ∃ C : ℝ, ∀ t : ℝ, a t - b t = C := by
  have hexp : ∀ t : ℝ, Complex.exp (((a t - b t : ℝ) : ℂ) * Complex.I) = 1 := fun t => by
    have hn : (‖f t‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (norm_pos_iff.2 (hf t)).ne'
    have h1 := mul_left_cancel₀ hn ((hfa t).symm.trans (hfb t))
    rw [show ((a t - b t : ℝ) : ℂ) * Complex.I = (a t : ℂ) * Complex.I - (b t : ℂ) * Complex.I by push_cast; ring,
      Complex.exp_sub, h1, div_self (Complex.exp_ne_zero _)]
  have hint : ∀ t : ℝ, ∃ n : ℤ, (a t - b t) / (2 * π) = (n : ℝ) := fun t => by
    obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.1 (hexp t)
    refine ⟨n, ?_⟩
    have him := congrArg Complex.im hn
    simp only [Complex.mul_im, Complex.ofReal_re, Complex.I_im, mul_one, Complex.ofReal_im,
      Complex.I_re, mul_zero, add_zero, Complex.intCast_re, Complex.intCast_im] at him
    have hpi : (2 * π : ℝ) ≠ 0 := by positivity
    rw [div_eq_iff hpi]; linarith
  -- `g t := (a t - b t) / (2 * π)` is continuous and takes values in `ℤ` (discrete!), hence constant on connected `ℝ`!
  let g : ℝ → ℝ := fun t => (a t - b t) / (2 * π)
  have hg_cont : Continuous g := (ha.sub hb).div_const _
  have hconst : ∀ t : ℝ, g t = g 0 := fun t => by
    obtain ⟨n₀, hn₀⟩ := hint 0
    have hopen : IsOpen {x : ℝ | g x = (n₀ : ℝ)} := by
      have heq : {x : ℝ | g x = (n₀ : ℝ)} = g ⁻¹' Ioo ((n₀ : ℝ) - 1 / 2) ((n₀ : ℝ) + 1 / 2) := by
        ext x; simp only [mem_setOf_eq, mem_preimage, mem_Ioo]
        constructor
        · intro hx; rw [hx]; exact ⟨by linarith, by linarith⟩
        · rintro ⟨h1, h2⟩
          obtain ⟨m, hm⟩ := hint x
          rw [hm] at h1 h2 ⊢
          have hlt1 : (n₀ : ℝ) - 1 < (m : ℝ) := by linarith
          have hlt2 : (m : ℝ) < (n₀ : ℝ) + 1 := by linarith
          have hm_ge : n₀ ≤ m := by
            have : n₀ - 1 < m := by exact_mod_cast hlt1
            omega
          have hm_le : m ≤ n₀ := by
            have : m < n₀ + 1 := by exact_mod_cast hlt2
            omega
          exact_mod_cast le_antisymm hm_le hm_ge
      rw [heq]; exact isOpen_Ioo.preimage hg_cont
    have hclosed : IsClosed {x : ℝ | g x = (n₀ : ℝ)} := isClosed_eq hg_cont continuous_const
    have huniv : {x : ℝ | g x = (n₀ : ℝ)} = univ :=
      isClopen_iff.1 ⟨hclosed, hopen⟩ |>.resolve_left (Set.Nonempty.ne_empty ⟨0, hn₀⟩)
    have ht' : t ∈ {x : ℝ | g x = (n₀ : ℝ)} := huniv.symm ▸ mem_univ t
    exact ht'.trans hn₀.symm
  refine ⟨a 0 - b 0, fun t => ?_⟩
  have h1 := hconst t
  dsimp only [g] at h1
  have hpi : (2 * π : ℝ) ≠ 0 := by positivity
  exact (div_left_inj' hpi).1 h1

/-- Composition of two `StripChart`s `f` (on `U`) and `g` (on `V ⊆ half`) gives a `StripChart`
onto `f '' V` whose banks are the `f`-images of `g`'s banks. -/
theorem stripChart_comp_half {f g : SphereMap} {U V : Region} {a b : Sph}
    (hf : StripChart f U a b) (hUpole : pole ∉ U)
    (hg : StripChart g V (pt 0) pole) (hV : V ⊆ half) :
    StripChart (f ∘ g) (f '' V) a b ∧
    (∀ s : Side, bank (f ∘ g) s = f '' bank g s) := by
  have hVpole : pole ∉ V := fun hp => by
    have := hV hp; obtain ⟨z, -, hz⟩ := this; exact OnePoint.coe_ne_infty z hz
  have hmaps_cl : MapsTo g (closure half) (closure half) := by
    intro p hp
    have hcl : g '' closure half ⊆ closure V := by
      rintro _ ⟨q, hq, rfl⟩; exact hg.1.1.1.2.2.1.mapsTo.closure hg.1.1.2 hq
    exact closure_mono hV (hcl ⟨p, hp, rfl⟩)
  have hf_homeo_open : IsOpen (f '' V) := by
    -- `localCoord f : H → {w | pt w ∈ U}` is an open holomorphic bijection, and `V ⊆ half` is open!
    have hconf := N17_2Chart.conformal hUpole hf
    let V_c : Set ℂ := {z | pt z ∈ V}
    have hVc_open : IsOpen V_c := OnePoint.continuous_coe.isOpen_preimage V hg.1.1.1.2.1.1
    have hVc_H : V_c ⊆ QuantumZipper.H := fun z hz => N17_2Chart.mem_half.1 (hV hz)
    have himg_eq : f '' V = pt '' (localCoord f '' V_c) := by
      ext p; constructor
      · rintro ⟨q, hqV, rfl⟩
        obtain ⟨z, hzH, rfl⟩ := hV hqV
        exact ⟨localCoord f z, ⟨z, hqV, rfl⟩, (N17_2Chart.chart_pt hUpole hf hzH).symm⟩
      · rintro ⟨_, ⟨z, hzV, rfl⟩, rfl⟩
        exact ⟨pt z, hzV, N17_2Chart.chart_pt hUpole hf (hVc_H hzV)⟩
    rw [himg_eq]
    refine OnePoint.isOpenMap_coe _ ?_
    rw [isOpen_iff_mem_nhds]
    rintro w ⟨z, hzV, rfl⟩
    have hzH : z ∈ QuantumZipper.H := hVc_H hzV
    have hdne : deriv (localCoord f) z ≠ 0 :=
      QuantumZipper.CA.deriv_ne_zero_of_injOn QuantumZipper.isOpen_H hconf.1 hconf.2.2.1 hzH
    have hst : HasStrictDerivAt (localCoord f) (deriv (localCoord f) z) z :=
      (hconf.1.analyticAt (QuantumZipper.isOpen_H.mem_nhds hzH)).hasStrictDerivAt
    exact hst.map_nhds_eq_of_equiv hdne ▸ image_mem_map (hVc_open.mem_nhds hzV)
  refine ⟨⟨⟨⟨⟨hf.1.1.1.1,
    ⟨hf_homeo_open, hg.1.1.1.2.1.2.image f (hf.1.1.1.2.2.2.1.mono hV)⟩,
    (hf.1.1.1.2.2.1.injOn.mono hV).bijOn_image.comp hg.1.1.1.2.2.1,
    hf.1.1.1.2.2.2.1.comp hg.1.1.1.2.2.2.1 (fun p hp => hV (hg.1.1.1.2.2.1.mapsTo hp)),
    ?_⟩,
    hf.1.1.2.comp hg.1.1.2 hmaps_cl⟩,
    by simp [hg.1.2.1, hf.1.2.1], by simp [hg.1.2.2, hf.1.2.2]⟩,
    hf.1.2.1.comp hg.1.2.1 hmaps_cl⟩,
    fun s => by simp [bank, Set.image_comp]⟩
  intro z hz _
  have hzH : z ∈ QuantumZipper.H := N17_2Chart.mem_half.1 hz
  have hgz_V : g (pt z) ∈ V := hg.1.1.1.2.2.1.mapsTo hz
  have hgz_H : localCoord g z ∈ QuantumZipper.H :=
    N17_2Chart.mem_half.1 (hV (N17_2Chart.chart_pt hVpole hg hzH ▸ hgz_V))
  have hda_g : DifferentiableAt ℂ (localCoord g) z :=
    hg.1.1.1.2.2.2.2 z hz (N17_2Chart.chart_ne_pole hVpole hg hzH)
  have hda_f : DifferentiableAt ℂ (localCoord f) (localCoord g z) :=
    hf.1.1.1.2.2.2.2 (localCoord g z) (N17_2Chart.mem_half.2 hgz_H)
      (N17_2Chart.chart_ne_pole hUpole hf hgz_H)
  have hev : localCoord (f ∘ g) =ᶠ[𝓝 z] fun u => localCoord f (localCoord g u) := by
    filter_upwards [QuantumZipper.isOpen_H.mem_nhds hzH] with u hu
    show value (f (g (pt u))) = value (f (pt (localCoord g u)))
    rw [N17_2Chart.chart_pt hVpole hg hu]
  exact (hda_f.comp z hda_g).congr_of_eventuallyEq hev

/-- **Existence of an interior `IsBetween S_L S_R U_bet f_bet` (`U_bet ⊆ half`)**
for any middle chord `M` and safe shields `S_L = shield W_L`, `S_R = shield W_R`. -/
theorem exists_isBetween_of_safeWalks {M : Curve} {W_L W_R : WalkPair}
    (hM_hc : halfChord M) (hM_simp : M.Simple)
    (hM_disjL : Disjoint M.trace Side.left.physicalRay)
    (hM_disjR : Disjoint M.trace Side.right.physicalRay)
    (hWL : SafeWalks .left M W_L) (hWR : SafeWalks .right M W_R) :
    let S_L := shield W_L
    let S_R := shield W_R
    ∃ (U_bet : Region) (f_bet : SphereMap),
      U_bet ⊆ half ∧ IsBetween S_L S_R U_bet f_bet := by
  intro S_L S_R
  have hSL_hc : halfChord S_L := hWL.2.1
  have hSL_simp : S_L.Simple := N17_2Rev.simple_rev hWL.2.2.2.1
  have hSR_hc : halfChord S_R := hWR.2.1
  have hSR_simp : S_R.Simple := N17_2Rev.simple_rev hWR.2.2.2.1
  have hSL_tr : S_L.trace = W_L.2.trace := N7_3Base.curve_trace_rev W_L.2
  have hSR_tr : S_R.trace = W_R.2.trace := N7_3Base.curve_trace_rev W_R.2
  -- Unpack the left and right full-ray pockets `q_L`, `q_R` of `M`
  obtain ⟨hqL_sp, hqL_side, hqL_base⟩ := N7_3Pocket.full_ray_pocket hM_simp hM_hc hM_disjL
  obtain ⟨hqR_sp, hqR_side, hqR_base⟩ := N7_3Pocket.full_ray_pocket hM_simp hM_hc hM_disjR
  let q_L := incident M Side.left.sign
  let q_R := incident M Side.right.sign
  have hSL_sub_qL : S_L.trace ⊆ closure (onSphere q_L.dom) := hSL_tr ▸ hWL.2.2.2.2.2.2
  have hSR_sub_qR : S_R.trace ⊆ closure (onSphere q_R.dom) := hSR_tr ▸ hWR.2.2.2.2.2.2
  have hSL_disj_M : Disjoint S_L.trace M.openTrace :=
    Set.disjoint_left.2 fun p hp hM => Set.disjoint_left.1 hWL.2.2.2.2.1 (Or.inr (hSL_tr ▸ hp)) hM
  have hSR_disj_M : Disjoint S_R.trace M.openTrace :=
    Set.disjoint_left.2 fun p hp hM => Set.disjoint_left.1 hWR.2.2.2.2.1 (Or.inr (hSR_tr ▸ hp)) hM
  -- Step 1: `S_L` is disjoint from `.right.physicalRay`!
  have hSL_disj_R : Disjoint S_L.trace Side.right.physicalRay := by
    rw [Set.disjoint_left]; intro p hpSL hpR
    have hp_cl := hSL_sub_qL hpSL
    have hcl_qL : closure (onSphere q_L.dom) = q_L.chart '' closure half := by
      have hcomp : IsCompact (closure half) := isClosed_closure.isCompact
      refine subset_antisymm (closure_minimal (fun u hu => ?_) (hcomp.image_of_continuousOn hqL_sp.1.2.2.2.2.1.1.1.2).isClosed)
        (by rintro _ ⟨u, hu, rfl⟩; exact hqL_sp.1.2.2.2.2.1.1.1.1.2.2.1.mapsTo.closure hqL_sp.1.2.2.2.2.1.1.1.2 hu)
      obtain ⟨u', hu', rfl⟩ := hqL_sp.1.2.2.2.2.1.1.1.1.2.2.1.surjOn hu
      exact ⟨u', subset_closure hu', rfl⟩
    obtain ⟨u, hu_cl, hqu⟩ := hcl_qL ▸ hp_cl
    by_cases huH : u ∈ half
    · have hm : p ∈ onSphere q_L.dom := hqu ▸ hqL_sp.1.2.2.2.2.1.1.1.1.2.2.1.mapsTo huH
      obtain ⟨w, hw, hwp⟩ := hm
      obtain ⟨r, hr, hrp⟩ := hpR
      have hw_H : 0 < w.im := by
        obtain ⟨w₀, -, hce⟩ := hqL_sp.1.2.2.2.1
        exact (connectedComponentIn_subset _ _ (hce ▸ hw)).1
      have hwr := OnePoint.coe_injective (hwp.trans hrp.symm)
      rw [hwr] at hw_H; simp at hw_H
    · -- `u ∈ closure half \ half`: `u ∈ .left.physicalRay ∪ .right.physicalRay ∪ {pt 0, pole}`
      rcases eq_or_ne u pole with rfl | hnp
      · have h1 := hqL_sp.1.2.2.2.2.1.1.2.2
        rw [h1] at hqu
        exact Set.disjoint_left.1 hM_disjR (hqu ▸ N9_8.run_mem_trace M _) hpR
      · let w : ℂ := value u
        have hwu : pt w = u := N17_2Chart.pt_value hnp
        have hwim : w.im = 0 := by
          have hnn : 0 ≤ w.im := by
            by_contra hlt; push_neg at hlt
            have hopen : IsOpen (pt '' {z : ℂ | z.im < 0}) :=
              OnePoint.isOpenMap_coe _ (isOpen_lt continuous_im continuous_const)
            have hdisj : Disjoint (pt '' {z : ℂ | z.im < 0}) half := by
              rw [Set.disjoint_left]; rintro _ ⟨a, ha, rfl⟩ ⟨b, hb, hab⟩
              have := OnePoint.coe_injective hab; subst this; linarith
            exact Set.disjoint_left.1 (hdisj.closure_right hopen) ⟨w, hlt, hwu⟩ hu_cl
          exact le_antisymm (not_lt.1 fun hpos => huH (hwu ▸ N17_2Chart.mem_half.2 hpos)) hnn
        have hureal : u = realPt w.re := by rw [← hwu]; congr 1; exact Complex.ext rfl hwim.symm
        rcases lt_trichotomy w.re 0 with hneg | h0 | hpos
        · have hmemL : p ∈ q_L.base := by
            rw [← hqu, hureal]; unfold Pocket.base; rw [hqL_side]
            exact ⟨realPt w.re, ⟨w.re, show 0 < (-1 : ℝ) * w.re by linarith, rfl⟩, rfl⟩
          rw [hqL_base] at hmemL
          obtain ⟨a, ha, hpa⟩ := hmemL; obtain ⟨b, hb, hpb⟩ := hpR
          have hab := N4_5D.realPt_inj (hpa.trans hpb.symm)
          have ha' : a < 0 := by show -1 * a > 0 at ha; linarith
          have hb' : 0 < b := by show 1 * b > 0 at hb; linarith
          linarith
        · have hu0 : u = pt 0 := by rw [hureal, h0]; rfl
          rw [hu0, hqL_sp.1.2.2.2.2.1.1.2.1] at hqu
          exact Set.disjoint_left.1 hM_disjR (hqu ▸ N9_8.run_mem_trace M _) hpR
        · have hmemR : p ∈ bank q_L.chart q_L.side.opp := by
            rw [← hqu, hureal, hqL_side]
            exact ⟨realPt w.re, ⟨w.re, show 0 < (1 : ℝ) * w.re by linarith, rfl⟩, rfl⟩
          rw [hqL_sp.1.2.2.2.2.2.2.1] at hmemR
          exact Set.disjoint_left.1 hM_disjR (N9_8.openTrace_part_subset M _ _ hmemR) hpR
  -- Step 2: Take full right pocket `P₁ := incident S_L 1` of `S_L`!
  obtain ⟨hP1_sp, hP1_side, hP1_base⟩ := N7_3Pocket.full_ray_pocket hSL_simp hSL_hc hSL_disj_R
  let P₁ := incident S_L Side.right.sign
  have hP1_fl : P₁.first = 0 ∧ P₁.last = 1 :=
    N3_2FreeShore.first_last hSL_simp hSL_hc.1 hSL_hc.2.1 hP1_sp.1
      (by rw [hP1_side]; exact Set.disjoint_left.2 fun r hr hsr =>
        Set.disjoint_left.1 hSL_disj_R hr ⟨r, hsr, rfl⟩)
  have hP1_sc : StripChart P₁.chart (onSphere P₁.dom) (pt 0) pole := by
    have h := hP1_sp.1.2.2.2.2.1
    rw [hP1_fl.1, hP1_fl.2, hSL_hc.1, hSL_hc.2.1] at h; exact h
  have hP1_bankL : bank P₁.chart .left = S_L.openTrace := by
    have h := hP1_sp.1.2.2.2.2.2.2.1
    rw [hP1_side] at h; simp only [Side.opp] at h
    rw [h]; unfold Pocket.arc; rw [hP1_fl.1, hP1_fl.2, N1_1.part_zero_one]
  -- Show `onSphere q_R.dom ∪ M.openTrace ⊆ onSphere P₁.dom`!
  have hqR_in_P1 : onSphere q_R.dom ⊆ onSphere P₁.dom := by
    -- `points q_R.dom` is connected in `H \ S_L.finiteTrace` (disjoint from `S_L.trace ⊆ closure q_L.dom`),
    -- and reaches `.right.physicalRay = P₁.base`, so it meets `points P₁.dom`, hence `⊆ points P₁.dom`!
    have hqR_disj_SL : Disjoint (onSphere q_R.dom) S_L.trace := by
      rw [Set.disjoint_left]; intro p hpR hpSL
      have hp_cl := hSL_sub_qL hpSL
      -- `onSphere q_R.dom` is open and disjoint from `onSphere q_L.dom` (`q_L.dom ≠ q_R.dom` since their bases are disjoint!)
      have hdisj_dom : Disjoint (points q_R.dom) (points q_L.dom) := by
        obtain ⟨wR, hwR, hceR⟩ := hqR_sp.1.2.2.2.1
        obtain ⟨wL, hwL, hceL⟩ := hqL_sp.1.2.2.2.1
        by_contra hnot; rw [Set.not_disjoint_iff] at hnot
        obtain ⟨z, hzR, hzL⟩ := hnot
        have heq_dom : points q_R.dom = points q_L.dom := by
          rw [hceR, hceL]
          exact (connectedComponentIn_eq (hceR ▸ hzR)).symm.trans (connectedComponentIn_eq (hceL ▸ hzL))
        -- Then `q_R.base = .right.physicalRay ⊆ closure (onSphere q_L.dom)`, impossible by same argument as `hSL_disj_R`!
        have hr1 : realPt 1 ∈ closure (onSphere q_L.dom) := by
          have h1 : realPt 1 ∈ closure (onSphere q_R.dom) := by
            have : realPt 1 ∈ q_R.base := by rw [hqR_base]; exact ⟨1, by show 0 < (1 : ℝ) * 1; norm_num, rfl⟩
            obtain ⟨u, hu, hqu⟩ := this
            exact hqu ▸ hqR_sp.1.2.2.2.2.1.1.1.1.2.2.1.mapsTo.closure hqR_sp.1.2.2.2.2.1.1.1.2 (subset_closure (by
              -- `realPt 1 ∈ q_R.base` -> `∈ q_R.chart '' closure half = closure (onSphere q_R.dom)`
              exact N4_5J.realPt_mem_closure _ |> fun _ => by
                obtain ⟨a, ha, rfl⟩ := hu; exact N4_5J.realPt_mem_closure a))
          simpa [onSphere, heq_dom] using h1
        -- Contradiction: `realPt 1 ∈ closure (onSphere q_L.dom)` contradicts `q_L.chart '' closure half` missing `.right.physicalRay`!
        have hcl_qL : closure (onSphere q_L.dom) = q_L.chart '' closure half := by
          have hcomp : IsCompact (closure half) := isClosed_closure.isCompact
          refine subset_antisymm (closure_minimal (fun u hu => ?_) (hcomp.image_of_continuousOn hqL_sp.1.2.2.2.2.1.1.1.2).isClosed)
            (by rintro _ ⟨u, hu, rfl⟩; exact hqL_sp.1.2.2.2.2.1.1.1.1.2.2.1.mapsTo.closure hqL_sp.1.2.2.2.2.1.1.1.2 hu)
          obtain ⟨u', hu', rfl⟩ := hqL_sp.1.2.2.2.2.1.1.1.1.2.2.1.surjOn hu
          exact ⟨u', subset_closure hu', rfl⟩
        obtain ⟨u, hu_cl, hqu⟩ := hcl_qL ▸ hr1
        have hpR1 : realPt 1 ∈ Side.right.physicalRay := ⟨1, by show 0 < (1 : ℝ) * 1; norm_num, rfl⟩
        by_cases huH : u ∈ half
        · obtain ⟨w, hw, hwp⟩ := hqL_sp.1.2.2.2.2.1.1.1.1.2.2.1.mapsTo huH
          have hw_H : 0 < w.im := by
            obtain ⟨w₀, -, hce⟩ := hqL_sp.1.2.2.2.1; exact (connectedComponentIn_subset _ _ (hce ▸ hw)).1
          have := OnePoint.coe_injective (hwp.trans hqu)
          rw [this] at hw_H; simp at hw_H
        · rcases eq_or_ne u pole with rfl | hnp
          · rw [hqL_sp.1.2.2.2.2.1.1.2.2] at hqu
            exact Set.disjoint_left.1 hM_disjR (hqu ▸ N9_8.run_mem_trace M _) hpR1
          · let w : ℂ := value u
            have hwu : pt w = u := N17_2Chart.pt_value hnp
            have hwim : w.im = 0 := by
              have hnn : 0 ≤ w.im := by
                by_contra hlt; push_neg at hlt
                have hopen : IsOpen (pt '' {z : ℂ | z.im < 0}) :=
                  OnePoint.isOpenMap_coe _ (isOpen_lt continuous_im continuous_const)
                have hdisj : Disjoint (pt '' {z : ℂ | z.im < 0}) half := by
                  rw [Set.disjoint_left]; rintro _ ⟨a, ha, rfl⟩ ⟨b, hb, hab⟩
                  have := OnePoint.coe_injective hab; subst this; linarith
                exact Set.disjoint_left.1 (hdisj.closure_right hopen) ⟨w, hlt, hwu⟩ hu_cl
              exact le_antisymm (not_lt.1 fun hpos => huH (hwu ▸ N17_2Chart.mem_half.2 hpos)) hnn
            have hureal : u = realPt w.re := by rw [← hwu]; congr 1; exact Complex.ext rfl hwim.symm
            rcases lt_trichotomy w.re 0 with hneg | h0 | hpos
            · have hmemL : realPt 1 ∈ q_L.base := by
                rw [← hqu, hureal]; unfold Pocket.base; rw [hqL_side]
                exact ⟨realPt w.re, ⟨w.re, show 0 < (-1 : ℝ) * w.re by linarith, rfl⟩, rfl⟩
              rw [hqL_base] at hmemL
              obtain ⟨a, ha, hpa⟩ := hmemL
              have ha1 := N4_5D.realPt_inj hpa
              have : (-1 : ℝ) * a > 0 := ha; linarith
            · have hu0 : u = pt 0 := by rw [hureal, h0]; rfl
              rw [hu0, hqL_sp.1.2.2.2.2.1.1.2.1] at hqu
              exact Set.disjoint_left.1 hM_disjR (hqu ▸ N9_8.run_mem_trace M _) hpR1
            · have hmemR : realPt 1 ∈ bank q_L.chart q_L.side.opp := by
                rw [← hqu, hureal, hqL_side]
                exact ⟨realPt w.re, ⟨w.re, show 0 < (1 : ℝ) * w.re by linarith, rfl⟩, rfl⟩
              rw [hqL_sp.1.2.2.2.2.2.2.1] at hmemR
              exact Set.disjoint_left.1 hM_disjR (N9_8.openTrace_part_subset M _ _ hmemR) hpR1
      have hdisj_sph : Disjoint (onSphere q_R.dom) (onSphere q_L.dom) := by
        rw [Set.disjoint_left]; rintro _ ⟨a, ha, rfl⟩ ⟨b, hb, hab⟩
        exact Set.disjoint_left.1 hdisj_dom ha (OnePoint.coe_injective hab ▸ hb)
      exact Set.disjoint_left.1 (hdisj_sph.closure_right (OnePoint.isOpenMap_coe _ q_R.dom.isOpen)) hpR hp_cl
    -- Near `realPt 1`, both `points q_R.dom` and `points P₁.dom` contain an upper half-disk!
    have hqR_sub_A : points q_R.dom ⊆ IGBlueprint.H \ S_L.finiteTrace := fun z hz => by
      obtain ⟨w₀, -, hce⟩ := hqR_sp.1.2.2.2.1
      exact ⟨(connectedComponentIn_subset _ _ (hce ▸ hz)).1,
        fun hSL => Set.disjoint_left.1 hqR_disj_SL ⟨z, hz, rfl⟩ hSL⟩
    -- Find a common point `z₀ ∈ points q_R.dom ∩ points P₁.dom` near `realPt 1`
    have h1_not_M : realPt 1 ∉ M.trace := fun hm =>
      Set.disjoint_left.1 hM_disjR hm ⟨1, by show 0 < (1 : ℝ) * 1; norm_num, rfl⟩
    have h1_not_SL : realPt 1 ∉ S_L.trace := fun hm =>
      Set.disjoint_left.1 hSL_disj_R hm ⟨1, by show 0 < (1 : ℝ) * 1; norm_num, rfl⟩
    obtain ⟨r1, hr1, hB1⟩ := near_ball h1_not_M
    obtain ⟨r2, hr2, hB2⟩ := near_ball h1_not_SL
    let r0 := min r1 r2
    have hr0 : 0 < r0 := lt_min hr1 hr2
    let B0 := Metric.ball (1 : ℂ) r0 ∩ QuantumZipper.H
    have hB0_pc : IsPreconnected B0 := ((convex_ball _ _).inter (convex_halfSpace_im_gt 0)).isPreconnected
    have hB0_M : B0 ⊆ IGBlueprint.H \ M.finiteTrace := fun z hz =>
      hB1 ⟨Metric.ball_subset_ball (min_le_left _ _) hz.1, hz.2⟩
    have hB0_SL : B0 ⊆ IGBlueprint.H \ S_L.finiteTrace := fun z hz =>
      hB2 ⟨Metric.ball_subset_ball (min_le_right _ _) hz.1, hz.2⟩
    -- By continuity of `q_R.chart` and `P₁.chart` at `realPt 1`, both `points q_R.dom` and `points P₁.dom` meet `B0`, hence contain `B0`!
    have hB0_in : ∀ {c : Curve} {q : Pocket}, N9_8.ispec c 1 q → q.side = .right →
        (B0 ⊆ IGBlueprint.H \ c.finiteTrace) → B0 ⊆ points q.dom := fun {c} {q} hqs hqside hBsub => by
      have hopen : IsOpen (pt '' Metric.ball (1 : ℂ) r0) := OnePoint.isOpenMap_coe _ Metric.isOpen_ball
      have hpre := (hqs.1.2.2.2.2.1.1.1.2 (realPt 1) (N4_5J.realPt_mem_closure _)).preimage_mem_nhdsWithin
        (hopen.mem_nhds (by
          have h1 : q.chart (realPt 1) = realPt 1 := by
            have := hqs.2.2.1; rwa [hqside, Side.sign] at this
          rw [h1]; exact ⟨1, Metric.mem_ball_self hr0, rfl⟩))
      obtain ⟨V, hVo, h1V, hVsub⟩ := mem_nhdsWithin.1 hpre
      obtain ⟨δ, hδ, hδb⟩ := Metric.mem_nhds_iff.1
        ((OnePoint.continuous_coe.continuousAt).preimage_mem_nhds (hVo.mem_nhds h1V))
      let u₀ : ℂ := 1 + ((δ / 2 : ℝ) : ℂ) * Complex.I
      have hu₀_H : 0 < u₀.im := by simp [u₀]; linarith
      have hfu₀_B : q.chart (pt u₀) ∈ pt '' Metric.ball (1 : ℂ) r0 :=
        hVsub ⟨hδb (by rw [Metric.mem_ball, dist_eq_norm, show u₀ - 1 = ((δ / 2 : ℝ) : ℂ) * Complex.I by simp [u₀],
          norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (half_pos hδ)]; linarith),
          subset_closure (N17_2Chart.mem_half.2 hu₀_H)⟩
      obtain ⟨z₀, hz₀_dom, hz₀_eq⟩ := hqs.1.2.2.2.2.1.1.1.1.2.2.1.mapsTo (N17_2Chart.mem_half.2 hu₀_H)
      obtain ⟨z₀', hz₀'_B, hz₀'_eq⟩ := hfu₀_B
      have hz₀_B : z₀ ∈ Metric.ball (1 : ℂ) r0 := OnePoint.coe_injective (hz₀_eq.trans hz₀'_eq.symm) ▸ hz₀'_B
      obtain ⟨w₀, -, hce⟩ := hqs.1.2.2.2.1
      have hz₀_H : z₀ ∈ QuantumZipper.H := (connectedComponentIn_subset _ _ (hce ▸ hz₀_dom)).1
      have hcomp_eq : points q.dom = connectedComponentIn (IGBlueprint.H \ c.finiteTrace) z₀ := by
        rw [hce]; exact (connectedComponentIn_eq (hce ▸ hz₀_dom)).symm
      rw [hcomp_eq]; exact hB0_pc.subset_connectedComponentIn ⟨hz₀_B, hz₀_H⟩ hBsub
    have hB0_qR : B0 ⊆ points q_R.dom := hB0_in hqR_sp hqR_side hB0_M
    have hB0_P1 : B0 ⊆ points P₁.dom := hB0_in hP1_sp hP1_side hB0_SL
    let z_com : ℂ := 1 + ((r0 / 2 : ℝ) : ℂ) * Complex.I
    have hz_com_B0 : z_com ∈ B0 := ⟨by
      rw [Metric.mem_ball, dist_eq_norm, show z_com - 1 = ((r0 / 2 : ℝ) : ℂ) * Complex.I by simp [z_com],
        norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (half_pos hr0)]; linarith,
      by simp [z_com]; linarith⟩
    obtain ⟨w₁, -, hce1⟩ := hP1_sp.1.2.2.2.1
    have hP1_eq : points P₁.dom = connectedComponentIn (IGBlueprint.H \ S_L.finiteTrace) z_com := by
      rw [hce1]; exact (connectedComponentIn_eq (hce1 ▸ hB0_P1 hz_com_B0)).symm
    rintro _ ⟨z, hz, rfl⟩
    refine ⟨z, ?_, rfl⟩
    rw [hP1_eq]
    have hqR_conn : IsPreconnected (points q_R.dom) := by
      obtain ⟨wR, -, hceR⟩ := hqR_sp.1.2.2.2.1
      rw [hceR]; exact isPreconnected_connectedComponentIn
    exact hqR_conn.subset_connectedComponentIn (hB0_qR hz_com_B0) hqR_sub_A hz
  have hM_in_P1 : M.openTrace ⊆ onSphere P₁.dom := by
    -- `M.openTrace ⊆ half` is connected, disjoint from `S_L.trace`, and lies in `closure (onSphere q_R.dom)`
    -- so its finite points lie in `H \ S_L.finiteTrace`, and meet `points P₁.dom` (near any point of `M.openTrace`,
    -- `q_R.dom ⊆ P₁.dom` meets every ball around `M.run (1/2)`)!
    have hM_sub_half : M.openTrace ⊆ half := by
      intro p hp
      have hp_cl : p ∈ closure half := hM_hc.2.2 (N9_8.openTrace_subset_trace M hp)
      have hp_np : p ≠ pole := fun h => by
        obtain ⟨t, ht, htp⟩ := hp
        have := hM_simp ⟨ht.1.le, ht.2.le⟩ unitInterval.one_mem (htp.trans (h.trans hM_hc.2.1.symm))
        linarith [ht.2]
      have hp_n0 : p ≠ pt 0 := fun h => by
        obtain ⟨t, ht, htp⟩ := hp
        have := hM_simp ⟨ht.1.le, ht.2.le⟩ unitInterval.zero_mem (htp.trans (h.trans hM_hc.1.symm))
        linarith [ht.1]
      let z := value p
      have hzp : pt z = p := N17_2Chart.pt_value hp_np
      have hnn : 0 ≤ z.im := by
        by_contra hlt; push_neg at hlt
        have hopen : IsOpen (pt '' {u : ℂ | u.im < 0}) :=
          OnePoint.isOpenMap_coe _ (isOpen_lt continuous_im continuous_const)
        have hdisj : Disjoint (pt '' {u : ℂ | u.im < 0}) half := by
          rw [Set.disjoint_left]; rintro _ ⟨a, ha, rfl⟩ ⟨b, hb, hab⟩
          have := OnePoint.coe_injective hab; subst this; linarith
        exact Set.disjoint_left.1 (hdisj.closure_right hopen) ⟨z, hlt, hzp⟩ hp_cl
      rcases eq_or_lt_of_le hnn with him0 | himp
      · exfalso
        have hzr : p = realPt z.re := by rw [← hzp]; congr 1; exact Complex.ext rfl him0.symm
        rcases lt_trichotomy z.re 0 with hneg | h0 | hpos
        · exact Set.disjoint_left.1 hM_disjL (N9_8.openTrace_subset_trace M hp)
            (hzr ▸ ⟨z.re, show 0 < (-1 : ℝ) * z.re by linarith, rfl⟩)
        · exact hp_n0 (by rw [hzr, h0]; rfl)
        · exact Set.disjoint_left.1 hM_disjR (N9_8.openTrace_subset_trace M hp)
            (hzr ▸ ⟨z.re, show 0 < (1 : ℝ) * z.re by linarith, rfl⟩)
      · exact hzp ▸ N17_2Chart.mem_half.2 himp
    let M_c : Set ℂ := value '' M.openTrace
    have hMc_sub_A : M_c ⊆ IGBlueprint.H \ S_L.finiteTrace := by
      rintro _ ⟨p, hp, rfl⟩
      have hpH := hM_sub_half hp
      obtain ⟨z, hzH, hzp⟩ := hpH
      have hvp : value p = z := by rw [← hzp]; rfl
      rw [hvp]
      exact ⟨hzH, fun hSL => Set.disjoint_left.1 hSL_disj_M (hzp ▸ hSL) hp⟩
    have hMc_conn : IsPreconnected M_c := by
      have h1 : M.openTrace = M.run '' Ioo (0 : ℝ) 1 := by ext p; simp [Curve.openTrace]
      have hcont_c : ContinuousOn (value ∘ M.run) (Ioo (0 : ℝ) 1) := by
        intro t ht
        have hnp : M.run t ≠ pole := fun hp => by
          obtain ⟨z, -, hz⟩ := hM_sub_half ⟨t, ht, rfl⟩; exact OnePoint.coe_ne_infty z (hz.trans hp)
        rw [ContinuousWithinAt, ← OnePoint.isOpenEmbedding_coe.tendsto_nhds_iff]
        have hrun_c := (N17_2Window.continuous_run M).continuousWithinAt (s := Ioo (0 : ℝ) 1) (x := t)
        refine hrun_c.congr_of_eventuallyEq ?_ (N17_2Chart.pt_value hnp)
        filter_upwards [self_mem_nhdsWithin] with s hs
        have hsnp : M.run s ≠ pole := fun hp => by
          obtain ⟨z, -, hz⟩ := hM_sub_half ⟨s, hs, rfl⟩; exact OnePoint.coe_ne_infty z (hz.trans hp)
        exact N17_2Chart.pt_value hsnp
      have heq : M_c = (value ∘ M.run) '' Ioo (0 : ℝ) 1 := by rw [← Set.image_comp, h1]
      rw [heq]; exact isPreconnected_Ioo.image _ hcont_c
    -- `M_c` meets `points P₁.dom` because `M.run (1/2) ∈ closure (onSphere q_R.dom) ⊆ closure (onSphere P₁.dom)`
    -- and `H \ S_L.finiteTrace` is open!
    have hmid_mem : M.run (1 / 2) ∈ M.openTrace := ⟨1 / 2, by norm_num, rfl⟩
    let z_m : ℂ := value (M.run (1 / 2))
    have hzm_A : z_m ∈ IGBlueprint.H \ S_L.finiteTrace := hMc_sub_A ⟨M.run (1 / 2), hmid_mem, rfl⟩
    have hA_open : IsOpen (IGBlueprint.H \ S_L.finiteTrace) :=
      QuantumZipper.isOpen_H.sdiff ((N9_8.isClosed_trace S_L).preimage OnePoint.continuous_coe)
    obtain ⟨δ, hδ, hδA⟩ := Metric.isOpen_iff.1 hA_open z_m hzm_A
    -- `M.run (1/2) ∈ bank q_R.chart .left ⊆ closure (onSphere q_R.dom)` -> `ball z_m δ` meets `points q_R.dom ⊆ points P₁.dom`!
    have hzm_cl : pt z_m ∈ closure (onSphere q_R.dom) := by
      have hnp : M.run (1 / 2) ≠ pole := fun hp => by
        obtain ⟨z, -, hz⟩ := hM_sub_half hmid_mem; exact OnePoint.coe_ne_infty z (hz.trans hp)
      rw [N17_2Chart.pt_value hnp]
      have hflR : q_R.first = 0 ∧ q_R.last = 1 :=
        N3_2FreeShore.first_last hM_simp hM_hc.1 hM_hc.2.1 hqR_sp.1
          (by rw [hqR_side]; exact Set.disjoint_left.2 fun r hr hsr =>
            Set.disjoint_left.1 hM_disjR hr ⟨r, hsr, rfl⟩)
      have hbank : bank q_R.chart q_R.side.opp = M.openTrace := by
        rw [hqR_sp.1.2.2.2.2.2.2.1]; unfold Pocket.arc; rw [hflR.1, hflR.2, N1_1.part_zero_one]
      have hm : M.run (1 / 2) ∈ bank q_R.chart q_R.side.opp := hbank.symm ▸ hmid_mem
      obtain ⟨u, hu, hqu⟩ := hm
      have hu_cl : u ∈ closure half := by
        obtain ⟨a, -, rfl⟩ := hu; exact N4_5J.realPt_mem_closure a
      exact hqu ▸ hqR_sp.1.2.2.2.2.1.1.1.1.2.2.1.mapsTo.closure hqR_sp.1.2.2.2.2.1.1.1.2 hu_cl
    have hopen_ball : IsOpen (pt '' Metric.ball z_m δ) := OnePoint.isOpenMap_coe _ Metric.isOpen_ball
    obtain ⟨_, ⟨z_q, hz_q_dom, rfl⟩, ⟨z_q', hz_q'_ball, hz_q_eq⟩⟩ :=
      mem_closure_iff.1 hzm_cl (pt '' Metric.ball z_m δ) hopen_ball ⟨z_m, Metric.mem_ball_self hδ, rfl⟩
    have hz_q_ball : z_q ∈ Metric.ball z_m δ := OnePoint.coe_injective hz_q_eq ▸ hz_q'_ball
    have hz_q_P1 : z_q ∈ points P₁.dom := by
      have hm := hqR_in_P1 ⟨z_q, hz_q_dom, rfl⟩
      obtain ⟨w, hw, hwq⟩ := hm; exact OnePoint.coe_injective hwq ▸ hw
    obtain ⟨w₁, -, hce1⟩ := hP1_sp.1.2.2.2.1
    have hP1_eq : points P₁.dom = connectedComponentIn (IGBlueprint.H \ S_L.finiteTrace) z_q := by
      rw [hce1]; exact (connectedComponentIn_eq (hce1 ▸ hz_q_P1)).symm
    have hzm_P1 : z_m ∈ points P₁.dom := by
      rw [hP1_eq]
      exact (convex_ball z_m δ).isPreconnected.subset_connectedComponentIn hz_q_ball hδA
        (Metric.mem_ball_self hδ)
    have hMc_P1 : M_c ⊆ points P₁.dom := by
      rw [hce1, (connectedComponentIn_eq (hce1 ▸ hzm_P1)).symm]
      exact hMc_conn.subset_connectedComponentIn ⟨M.run (1 / 2), hmid_mem, rfl⟩ hMc_sub_A
    intro p hp
    have hnp : p ≠ pole := fun h => by
      obtain ⟨z, -, hz⟩ := hM_sub_half hp; exact OnePoint.coe_ne_infty z (hz.trans h)
    rw [← N17_2Chart.pt_value hnp]
    exact ⟨value p, hMc_P1 ⟨p, hp, rfl⟩, rfl⟩
  -- Step 3: Pull `S_R` back by `P₁.chart⁻¹` to a simple `halfChord` `S_R'` avoiding `.left.physicalRay`!
  have hSR_sub_P1 : S_R.trace ⊆ closure (onSphere P₁.dom) :=
    hSR_sub_qR.trans (closure_mono hqR_in_P1)
  have hSR_disj_SLopen : Disjoint S_R.trace S_L.openTrace := by
    rw [Set.disjoint_left]; intro p hpSR hpSL
    have hp_qR : p ∈ closure (onSphere q_R.dom) := hSR_sub_qR hpSR
    have hp_qL : p ∈ closure (onSphere q_L.dom) := hSL_sub_qL (N9_8.openTrace_subset_trace S_L hpSL)
    -- `p ∈ closure (onSphere q_L.dom) ∩ closure (onSphere q_R.dom)` implies `p ∈ M.trace`!
    -- Since `p ∉ M.openTrace` (`hSR_disj_M`), `p ∈ {pt 0, pole}`, contradicting `p ∈ S_L.openTrace`!
    have hp_M : p ∈ M.trace := by
      -- Since `q_L.chart '' closure half = closure (onSphere q_L.dom)`, `p = q_L.chart u`:
      -- `u ∈ half` is impossible (then `p ∈ onSphere q_L.dom`, open & disjoint from `onSphere q_R.dom`);
      -- `u ∈ .left.physicalRay` is impossible (then `p ∈ .left.physicalRay`, which misses `closure (onSphere q_R.dom)`);
      -- so `u ∈ {pt 0, pole} ∪ .right.physicalRay`, which maps to `M.trace`!
      have hcl_qL : closure (onSphere q_L.dom) = q_L.chart '' closure half := by
        have hcomp : IsCompact (closure half) := isClosed_closure.isCompact
        refine subset_antisymm (closure_minimal (fun u hu => ?_) (hcomp.image_of_continuousOn hqL_sp.1.2.2.2.2.1.1.1.2).isClosed)
          (by rintro _ ⟨u, hu, rfl⟩; exact hqL_sp.1.2.2.2.2.1.1.1.1.2.2.1.mapsTo.closure hqL_sp.1.2.2.2.2.1.1.1.2 hu)
        obtain ⟨u', hu', rfl⟩ := hqL_sp.1.2.2.2.2.1.1.1.1.2.2.1.surjOn hu
        exact ⟨u', subset_closure hu', rfl⟩
      obtain ⟨u, hu_cl, hqu⟩ := hcl_qL ▸ hp_qL
      by_cases huH : u ∈ half
      · exfalso
        have hp_inL : p ∈ onSphere q_L.dom := hqu ▸ hqL_sp.1.2.2.2.2.1.1.1.1.2.2.1.mapsTo huH
        -- `onSphere q_L.dom` is open & disjoint from `onSphere q_R.dom`
        have hdisj : Disjoint (onSphere q_L.dom) (onSphere q_R.dom) := by
          rw [Set.disjoint_left]; rintro _ ⟨a, ha, rfl⟩ ⟨b, hb, hab⟩
          have hab' := OnePoint.coe_injective hab; subst hab'
          -- Same contradiction: `onSphere q_L.dom` meets `onSphere q_R.dom` -> `points q_L.dom = points q_R.dom`, impossible!
          obtain ⟨wR, -, hceR⟩ := hqR_sp.1.2.2.2.1; obtain ⟨wL, -, hceL⟩ := hqL_sp.1.2.2.2.1
          have heq : points q_L.dom = points q_R.dom := by
            rw [hceL, hceR]; exact (connectedComponentIn_eq (hceL ▸ ha)).symm.trans (connectedComponentIn_eq (hceR ▸ hb))
          have hSL_r : S_L.trace ⊆ closure (onSphere q_R.dom) := by simpa [onSphere, heq] using hSL_sub_qL
          -- Wait: `realPt (-1) ∈ q_L.base ⊆ closure (onSphere q_L.dom) = closure (onSphere q_R.dom)`,
          -- while `q_R.chart '' closure half` misses `.left.physicalRay`!
          have h1 : realPt (-1) ∈ q_L.base := by rw [hqL_base]; exact ⟨-1, by show 0 < (-1 : ℝ) * (-1); norm_num, rfl⟩
          obtain ⟨v, hv, hqv⟩ := h1
          have hcl_m : realPt (-1) ∈ closure (onSphere q_R.dom) := by
            have : realPt (-1) ∈ closure (onSphere q_L.dom) :=
              hqv ▸ hqL_sp.1.2.2.2.2.1.1.1.1.2.2.1.mapsTo.closure hqL_sp.1.2.2.2.2.1.1.1.2
                (by obtain ⟨x, -, rfl⟩ := hv; exact N4_5J.realPt_mem_closure x)
            simpa [onSphere, heq] using this
          have hcl_qR : closure (onSphere q_R.dom) = q_R.chart '' closure half := by
            have hcomp : IsCompact (closure half) := isClosed_closure.isCompact
            refine subset_antisymm (closure_minimal (fun u hu => ?_) (hcomp.image_of_continuousOn hqR_sp.1.2.2.2.2.1.1.1.2).isClosed)
              (by rintro _ ⟨u, hu, rfl⟩; exact hqR_sp.1.2.2.2.2.1.1.1.1.2.2.1.mapsTo.closure hqR_sp.1.2.2.2.2.1.1.1.2 hu)
            obtain ⟨u', hu', rfl⟩ := hqR_sp.1.2.2.2.2.1.1.1.1.2.2.1.surjOn hu
            exact ⟨u', subset_closure hu', rfl⟩
          obtain ⟨u', hu'_cl, hqu'⟩ := hcl_qR ▸ hcl_m
          have hmL : realPt (-1) ∈ Side.left.physicalRay := ⟨-1, by show 0 < (-1 : ℝ) * (-1); norm_num, rfl⟩
          by_cases hu'H : u' ∈ half
          · obtain ⟨w, hw, hwp⟩ := hqR_sp.1.2.2.2.2.1.1.1.1.2.2.1.mapsTo hu'H
            have hw_H : 0 < w.im := (connectedComponentIn_subset _ _ (hceR ▸ hw)).1
            rw [OnePoint.coe_injective (hwp.trans hqu')] at hw_H; simp at hw_H
          · rcases eq_or_ne u' pole with rfl | hnp'
            · rw [hqR_sp.1.2.2.2.2.1.1.2.2] at hqu'; exact Set.disjoint_left.1 hM_disjL (hqu' ▸ N9_8.run_mem_trace M _) hmL
            · let w := value u'; have hwu : pt w = u' := N17_2Chart.pt_value hnp'
              have hwim : w.im = 0 := by
                have hnn : 0 ≤ w.im := by
                  by_contra hlt; push_neg at hlt
                  have hopen := OnePoint.isOpenMap_coe _ (isOpen_lt continuous_im continuous_const)
                  have hd : Disjoint (pt '' {z : ℂ | z.im < 0}) half := by
                    rw [Set.disjoint_left]; rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, hxy⟩; rw [OnePoint.coe_injective hxy] at hx; linarith
                  exact Set.disjoint_left.1 (hd.closure_right hopen) ⟨w, hlt, hwu⟩ hu'_cl
                exact le_antisymm (not_lt.1 fun hpos => hu'H (hwu ▸ N17_2Chart.mem_half.2 hpos)) hnn
              have hureal : u' = realPt w.re := by rw [← hwu]; congr 1; exact Complex.ext rfl hwim.symm
              rcases lt_trichotomy w.re 0 with hneg | h0 | hpos
              · have hmemL : realPt (-1) ∈ bank q_R.chart q_R.side.opp := by
                  rw [← hqu', hureal, hqR_side]; exact ⟨realPt w.re, ⟨w.re, show 0 < (-1 : ℝ) * w.re by linarith, rfl⟩, rfl⟩
                rw [hqR_sp.1.2.2.2.2.2.2.1] at hmemL
                exact Set.disjoint_left.1 hM_disjL (N9_8.openTrace_part_subset M _ _ hmemL) hmL
              · have hu0 : u' = pt 0 := by rw [hureal, h0]; rfl
                rw [hu0, hqR_sp.1.2.2.2.2.1.1.2.1] at hqu'; exact Set.disjoint_left.1 hM_disjL (hqu' ▸ N9_8.run_mem_trace M _) hmL
              · have hmemR : realPt (-1) ∈ q_R.base := by
                  rw [← hqu', hureal]; unfold Pocket.base; rw [hqR_side]
                  exact ⟨realPt w.re, ⟨w.re, show 0 < (1 : ℝ) * w.re by linarith, rfl⟩, rfl⟩
                rw [hqR_base] at hmemR; obtain ⟨x, hx, hpx⟩ := hmemR
                have hx1 := N4_5D.realPt_inj hpx; have : (1 : ℝ) * x > 0 := hx; linarith
        exact Set.disjoint_left.1 (hdisj.closure_right (OnePoint.isOpenMap_coe _ q_L.dom.isOpen)) hp_inL hp_qR
      · rcases eq_or_ne u pole with rfl | hnp
        · rw [hqL_sp.1.2.2.2.2.1.1.2.2] at hqu; exact hqu ▸ N9_8.run_mem_trace M _
        · let w := value u; have hwu : pt w = u := N17_2Chart.pt_value hnp
          have hwim : w.im = 0 := by
            have hnn : 0 ≤ w.im := by
              by_contra hlt; push_neg at hlt
              have hopen := OnePoint.isOpenMap_coe _ (isOpen_lt continuous_im continuous_const)
              have hd : Disjoint (pt '' {z : ℂ | z.im < 0}) half := by
                rw [Set.disjoint_left]; rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, hxy⟩; rw [OnePoint.coe_injective hxy] at hx; linarith
              exact Set.disjoint_left.1 (hd.closure_right hopen) ⟨w, hlt, hwu⟩ hu_cl
            exact le_antisymm (not_lt.1 fun hpos => huH (hwu ▸ N17_2Chart.mem_half.2 hpos)) hnn
          have hureal : u = realPt w.re := by rw [← hwu]; congr 1; exact Complex.ext rfl hwim.symm
          rcases lt_trichotomy w.re 0 with hneg | h0 | hpos
          · exfalso
            have hpL : p ∈ Side.left.physicalRay := by
              rw [← hqL_base, ← hqu, hureal]; unfold Pocket.base; rw [hqL_side]
              exact ⟨realPt w.re, ⟨w.re, show 0 < (-1 : ℝ) * w.re by linarith, rfl⟩, rfl⟩
            -- `p ∈ .left.physicalRay ∩ closure (onSphere q_R.dom)` is impossible!
            have hcl_qR : closure (onSphere q_R.dom) = q_R.chart '' closure half := by
              have hcomp : IsCompact (closure half) := isClosed_closure.isCompact
              refine subset_antisymm (closure_minimal (fun u hu => ?_) (hcomp.image_of_continuousOn hqR_sp.1.2.2.2.2.1.1.1.2).isClosed)
                (by rintro _ ⟨u, hu, rfl⟩; exact hqR_sp.1.2.2.2.2.1.1.1.1.2.2.1.mapsTo.closure hqR_sp.1.2.2.2.2.1.1.1.2 hu)
              obtain ⟨u', hu', rfl⟩ := hqR_sp.1.2.2.2.2.1.1.1.1.2.2.1.surjOn hu
              exact ⟨u', subset_closure hu', rfl⟩
            obtain ⟨u', hu'_cl, hqu'⟩ := hcl_qR ▸ hp_qR
            by_cases hu'H : u' ∈ half
            · obtain ⟨w', hw', hwp'⟩ := hqR_sp.1.2.2.2.2.1.1.1.1.2.2.1.mapsTo hu'H
              have hw_H : 0 < w'.im := by obtain ⟨w₀, -, hce⟩ := hqR_sp.1.2.2.2.1; exact (connectedComponentIn_subset _ _ (hce ▸ hw')).1
              obtain ⟨x, -, hpx⟩ := hpL
              rw [OnePoint.coe_injective (hwp'.trans (hqu'.trans hpx.symm))] at hw_H; simp at hw_H
            · rcases eq_or_ne u' pole with rfl | hnp'
              · rw [hqR_sp.1.2.2.2.2.1.1.2.2] at hqu'; exact Set.disjoint_left.1 hM_disjL (hqu' ▸ N9_8.run_mem_trace M _) hpL
              · let w' := value u'; have hwu' : pt w' = u' := N17_2Chart.pt_value hnp'
                have hwim' : w'.im = 0 := by
                  have hnn : 0 ≤ w'.im := by
                    by_contra hlt; push_neg at hlt
                    have hopen := OnePoint.isOpenMap_coe _ (isOpen_lt continuous_im continuous_const)
                    have hd : Disjoint (pt '' {z : ℂ | z.im < 0}) half := by
                      rw [Set.disjoint_left]; rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, hxy⟩; rw [OnePoint.coe_injective hxy] at hx; linarith
                    exact Set.disjoint_left.1 (hd.closure_right hopen) ⟨w', hlt, hwu'⟩ hu'_cl
                  exact le_antisymm (not_lt.1 fun hpos => hu'H (hwu' ▸ N17_2Chart.mem_half.2 hpos)) hnn
                have hureal' : u' = realPt w'.re := by rw [← hwu']; congr 1; exact Complex.ext rfl hwim'.symm
                rcases lt_trichotomy w'.re 0 with hneg' | h0' | hpos'
                · have hm : p ∈ bank q_R.chart q_R.side.opp := by
                    rw [← hqu', hureal', hqR_side]; exact ⟨realPt w'.re, ⟨w'.re, show 0 < (-1 : ℝ) * w'.re by linarith, rfl⟩, rfl⟩
                  rw [hqR_sp.1.2.2.2.2.2.2.1] at hm; exact Set.disjoint_left.1 hM_disjL (N9_8.openTrace_part_subset M _ _ hm) hpL
                · have hu0 : u' = pt 0 := by rw [hureal', h0']; rfl
                  rw [hu0, hqR_sp.1.2.2.2.2.1.1.2.1] at hqu'; exact Set.disjoint_left.1 hM_disjL (hqu' ▸ N9_8.run_mem_trace M _) hpL
                · have hm : p ∈ q_R.base := by
                    rw [← hqu', hureal']; unfold Pocket.base; rw [hqR_side]
                    exact ⟨realPt w'.re, ⟨w'.re, show 0 < (1 : ℝ) * w'.re by linarith, rfl⟩, rfl⟩
                  rw [hqR_base] at hm; obtain ⟨a, ha, hpa⟩ := hm; obtain ⟨b, hb, hpb⟩ := hpL
                  have hab := N4_5D.realPt_inj (hpa.trans hpb.symm)
                  have : (1 : ℝ) * a > 0 := ha; have : (-1 : ℝ) * b > 0 := hb; linarith
          · have hu0 : u = pt 0 := by rw [hureal, h0]; rfl
            rw [hu0, hqL_sp.1.2.2.2.2.1.1.2.1] at hqu; exact hqu ▸ N9_8.run_mem_trace M _
          · have hm : p ∈ bank q_L.chart q_L.side.opp := by
              rw [← hqu, hureal, hqL_side]; exact ⟨realPt w.re, ⟨w.re, show 0 < (1 : ℝ) * w.re by linarith, rfl⟩, rfl⟩
            rw [hqL_sp.1.2.2.2.2.2.2.1] at hm; exact N9_8.openTrace_part_subset M _ _ hm
    obtain ⟨tM, htM, htpM⟩ := hp_M
    rcases eq_or_lt_of_le htM.1 with rfl | ht0
    · obtain ⟨tL, htL, htpL⟩ := hpSL
      have h0L := hM_hc.1.symm.trans (htpM.trans htpL.symm)
      have := hSL_simp unitInterval.zero_mem ⟨htL.1.le, htL.2.le⟩ (hSL_hc.1.trans h0L)
      linarith [htL.1]
    · rcases eq_or_lt_of_le htM.2 with rfl | ht1
      · obtain ⟨tL, htL, htpL⟩ := hpSL
        have h1L := hM_hc.2.1.symm.trans (htpM.trans htpL.symm)
        have := hSL_simp unitInterval.one_mem ⟨htL.1.le, htL.2.le⟩ (hSL_hc.2.1.trans h1L)
        linarith [htL.2]
      · exact Set.disjoint_left.1 hSR_disj_M hpSR ⟨tM, ⟨ht0, ht1⟩, htpM⟩
  -- Pull back `S_R` along `finv₁ := InverseOn P₁.chart (closure half)`
  let finv₁ : Sph → Sph := InverseOn P₁.chart (closure half)
  have hcl_P1 : P₁.chart '' closure half = closure (onSphere P₁.dom) := by
    have hcomp : IsCompact (closure half) := isClosed_closure.isCompact
    refine subset_antisymm (by rintro _ ⟨u, hu, rfl⟩; exact hP1_sc.1.1.1.2.2.1.mapsTo.closure hP1_sc.1.1.2 hu)
      (closure_minimal (fun u hu => ?_) (hcomp.image_of_continuousOn hP1_sc.1.1.2).isClosed)
    obtain ⟨u', hu', rfl⟩ := hP1_sc.1.1.1.2.2.1.surjOn hu; exact ⟨u', subset_closure hu', rfl⟩
  have hfinv₁_spec : ∀ p ∈ closure (onSphere P₁.dom), finv₁ p ∈ closure half ∧ P₁.chart (finv₁ p) = p := fun p hp => by
    obtain ⟨u, hu, hpu⟩ := hcl_P1.symm ▸ hp
    exact Classical.epsilon_spec (p := fun y => y ∈ closure half ∧ P₁.chart y = p) ⟨u, hu, hpu⟩
  have hfinv₁_left : ∀ u ∈ closure half, finv₁ (P₁.chart u) = u := fun u hu => by
    have hspec := hfinv₁_spec (P₁.chart u) (hcl_P1 ▸ ⟨u, hu, rfl⟩)
    exact hP1_sc.1.2.1 hspec.1 hu hspec.2
  have hfinv₁_cont : ContinuousOn finv₁ (closure (onSphere P₁.dom)) := by
    have hcomp : IsCompact (closure half) := isClosed_closure.isCompact
    exact (hcomp.continuousOn_invFunOn_of_continuousOn_injOn hP1_sc.1.1.2 hP1_sc.1.2.1).congr
      (fun q hq => by
        obtain ⟨u, hu, rfl⟩ := hcl_P1.symm ▸ hq
        have h2 : Function.invFunOn P₁.chart (closure half) (P₁.chart u) = u :=
          hP1_sc.1.2.1 (Function.invFunOn_mem ⟨u, hu, rfl⟩) hu (Function.invFunOn_eq ⟨u, hu, rfl⟩)
        exact (hfinv₁_left u hu).trans h2.symm) |>.mono (by rw [hcl_P1])
  let S_R' : Curve := S_R.map finv₁
  have hSR_comp : IsCompact (closure (onSphere P₁.dom)) := isClosed_closure.isCompact
  have hinj_finv₁ : InjOn finv₁ (closure (onSphere P₁.dom)) := fun a ha b hb heq => by
    have h1 := (hfinv₁_spec a ha).2; have h2 := (hfinv₁_spec b hb).2; rw [← h1, ← h2, heq]
  have hSR'_tr : S_R'.trace = finv₁ '' S_R.trace :=
    N7_3Base.curve_trace_map hSR_comp hfinv₁_cont hSR_sub_P1
  have hSR'_start : S_R'.start = pt 0 := by
    rw [N7_3Base.curve_start_map hSR_comp hfinv₁_cont hSR_sub_P1, hSR_hc.1,
      ← hP1_sc.1.2.1, hfinv₁_left _ N17_2Chart.pt_zero_mem]
  have hSR'_finish : S_R'.finish = pole := by
    rw [N7_3Base.curve_finish_map hSR_comp hfinv₁_cont hSR_sub_P1, hSR_hc.2.1,
      ← hP1_sc.1.2.2, hfinv₁_left _ N17_2Chart.pole_mem]
  have hSR'_hc : halfChord S_R' :=
    ⟨hSR'_start, hSR'_finish, by rw [hSR'_tr]; rintro _ ⟨p, hp, rfl⟩; exact (hfinv₁_spec p (hSR_sub_P1 hp)).1⟩
  have hSR'_simp : S_R'.Simple :=
    N7_3Base.curve_simple_map hSR_simp hSR_comp hfinv₁_cont hSR_sub_P1 hinj_finv₁
  have hSR'_open : S_R'.openTrace = finv₁ '' S_R.openTrace := by
    have hopen_eq : ∀ {c : Curve}, c.Simple → c.openTrace = c.trace \ {c.start, c.finish} := fun {c} hs => by
      ext z; constructor
      · rintro ⟨t, ht, rfl⟩
        refine ⟨⟨t, ⟨ht.1.le, ht.2.le⟩, rfl⟩, ?_⟩
        rintro (h0 | h1)
        · exact ht.1.ne' (hs ⟨ht.1.le, ht.2.le⟩ unitInterval.zero_mem h0)
        · exact ht.2.ne (hs ⟨ht.1.le, ht.2.le⟩ unitInterval.one_mem h1)
      · rintro ⟨⟨t, ht, rfl⟩, hne⟩
        refine ⟨t, ⟨lt_of_le_of_ne ht.1 fun h0 => hne (Or.inl (by rw [← h0]; rfl)),
          lt_of_le_of_ne ht.2 fun h1 => hne (Or.inr (by rw [h1]; rfl))⟩, rfl⟩
    rw [hopen_eq hSR'_simp, hopen_eq hSR_simp, hSR'_tr,
      N7_3Base.curve_start_map hSR_comp hfinv₁_cont hSR_sub_P1,
      N7_3Base.curve_finish_map hSR_comp hfinv₁_cont hSR_sub_P1]
    ext q; constructor
    · rintro ⟨⟨p, hp, rfl⟩, hne⟩
      refine ⟨p, ⟨hp, fun hp01 => hne ?_⟩, rfl⟩
      rcases hp01 with rfl | rfl; exact Or.inl rfl; exact Or.inr rfl
    · rintro ⟨p, ⟨hp, hne⟩, rfl⟩
      refine ⟨⟨p, hp, rfl⟩, fun h01 => hne ?_⟩
      rcases h01 with h0 | h1
      · exact Or.inl (hinj_finv₁ (hSR_sub_P1 hp) (hSR_sub_P1 ⟨0, unitInterval.zero_mem, rfl⟩) h0)
      · exact Or.inr (hinj_finv₁ (hSR_sub_P1 hp) (hSR_sub_P1 ⟨1, unitInterval.one_mem, rfl⟩) h1)
  have hSR'_disj_L : Disjoint S_R'.trace Side.left.physicalRay := by
    rw [hSR'_tr, Set.disjoint_left]; rintro _ ⟨p, hp, rfl⟩ hL
    have hp_SL : p ∈ S_L.openTrace := by
      rw [← hP1_bankL, ← (hfinv₁_spec p (hSR_sub_P1 hp)).2]
      exact ⟨finv₁ p, hL, rfl⟩
    exact Set.disjoint_left.1 hSR_disj_SLopen hp hp_SL
  -- Step 4: Take full left pocket `P₂ := incident S_R' (-1)` of `S_R'` and compose `P₁.chart ∘ P₂.chart`!
  obtain ⟨hP2_sp, hP2_side, hP2_base⟩ := N7_3Pocket.full_ray_pocket hSR'_simp hSR'_hc hSR'_disj_L
  let P₂ := incident S_R' Side.left.sign
  have hP2_fl : P₂.first = 0 ∧ P₂.last = 1 :=
    N3_2FreeShore.first_last hSR'_simp hSR'_hc.1 hSR'_hc.2.1 hP2_sp.1
      (by rw [hP2_side]; exact Set.disjoint_left.2 fun r hr hsr =>
        Set.disjoint_left.1 hSR'_disj_L hr ⟨r, hsr, rfl⟩)
  have hP2_sc : StripChart P₂.chart (onSphere P₂.dom) (pt 0) pole := by
    have h := hP2_sp.1.2.2.2.2.1
    rw [hP2_fl.1, hP2_fl.2, hSR'_hc.1, hSR'_hc.2.1] at h; exact h
  have hP2_bankL : bank P₂.chart .left = Side.left.physicalRay := by
    have := hP2_base; unfold Pocket.base at this; rwa [hP2_side] at this
  have hP2_bankR : bank P₂.chart .right = S_R'.openTrace := by
    have h := hP2_sp.1.2.2.2.2.2.2.1
    rw [hP2_side] at h; simp only [Side.opp] at h
    rw [h]; unfold Pocket.arc; rw [hP2_fl.1, hP2_fl.2, N1_1.part_zero_one]
  have hP1_np : pole ∉ onSphere P₁.dom := fun ⟨w, -, hw⟩ => OnePoint.coe_ne_infty w hw
  have hP2_sub_half : onSphere P₂.dom ⊆ half := by
    rintro _ ⟨z, hz, rfl⟩
    obtain ⟨w₀, -, hce⟩ := hP2_sp.1.2.2.2.1
    exact N17_2Chart.mem_half.2 (connectedComponentIn_subset _ _ (hce ▸ hz)).1
  obtain ⟨hcomp_sc, hcomp_bank⟩ := stripChart_comp_half hP1_sc hP1_np hP2_sc hP2_sub_half
  let U_bet : Region := P₁.chart '' onSphere P₂.dom
  let f_bet : SphereMap := P₁.chart ∘ P₂.chart
  have hU_bet_half : U_bet ⊆ half := by
    rintro _ ⟨p, hp, rfl⟩
    have hm := hP1_sc.1.1.1.2.2.1.mapsTo (hP2_sub_half hp)
    obtain ⟨z, hz, rfl⟩ := hm
    obtain ⟨w₀, -, hce⟩ := hP1_sp.1.2.2.2.1
    exact N17_2Chart.mem_half.2 (connectedComponentIn_subset _ _ (hce ▸ hz)).1
  have hbankL_eq : bank f_bet .left = S_L.openTrace := by
    rw [hcomp_bank .left, hP2_bankL]; exact hP1_bankL
  have hbankR_eq : bank f_bet .right = S_R.openTrace := by
    rw [hcomp_bank .right, hP2_bankR, hSR'_open, ← Set.image_comp]
    ext p; constructor
    · rintro ⟨q, hq, rfl⟩
      exact (hfinv₁_spec q (hSR_sub_P1 (N9_8.openTrace_subset_trace S_R hq))).2.symm ▸ hq
    · intro hp
      exact ⟨p, hp, (hfinv₁_spec p (hSR_sub_P1 (N9_8.openTrace_subset_trace S_R hp))).2⟩
  exact ⟨U_bet, f_bet, hU_bet_half,
    by rw [hSL_hc.1, hSL_hc.2.1]; exact hcomp_sc,
    by rw [hSR_hc.1, hSL_hc.1], by rw [hSR_hc.2.1, hSL_hc.2.1], hbankL_eq, hbankR_eq⟩

/-- **Orientation Uniqueness of `IsBetween`**: if `IsBetween L R U₁ f₁` and `IsBetween L R U₂ f₂`
hold for two simple curves `L, R`, then `U₁ = U₂`!
Proved unconditionally via the Möbius map `M₀` sending `p₁ = f₁(i) ∈ U₁ ↦ pt 0` and
`p₂ = f₂(i) ∈ U₂ ↦ pole` and our Blaschke argument-change theorem (`+2π = -2π`). -/
theorem isBetween_region_unique {L R : Curve} {U₁ U₂ : Region} {f₁ f₂ : SphereMap}
    (h₁ : IsBetween L R U₁ f₁) (h₂ : IsBetween L R U₂ f₂)
    (hU₁_np : pole ∉ U₁) (hU₂_np : pole ∉ U₂) : U₁ = U₂ := by
  have hcl_eq : ∀ {U : Region} {f : SphereMap}, IsBetween L R U f →
      closure U = f '' closure half ∧ frontier U = f '' (closure half \ half) := fun {U} {f} hB => by
    have hcomp : IsCompact (closure half) := isClosed_closure.isCompact
    have hcl : closure U = f '' closure half := by
      refine subset_antisymm
        (closure_minimal (fun p hp => ?_) (hcomp.image_of_continuousOn hB.1.1.1.2).isClosed)
        (by rintro _ ⟨q, hq, rfl⟩; exact hB.1.1.1.1.2.2.1.mapsTo.closure hB.1.1.1.2 hq)
      obtain ⟨q, hq, rfl⟩ := hB.1.1.1.1.2.2.1.surjOn hp
      exact ⟨q, subset_closure hq, rfl⟩
    have hUimg : U = f '' half := hB.1.1.1.1.2.2.1.image_eq.symm
    have hfr : frontier U = f '' (closure half \ half) := by
      rw [hB.1.1.1.1.2.1.1.frontier_eq, hcl, hUimg,
        Set.image_diff (hB.1.1.2.1)]
    exact ⟨hcl, hfr⟩
  have hbdry_eq : ∀ {U : Region} {f : SphereMap}, IsBetween L R U f →
      f '' (closure half \ half) = {L.start, L.finish} ∪ L.openTrace ∪ R.openTrace := fun {U} {f} hB => by
    have hcl_decomp : closure half \ half =
        {pt 0, pole} ∪ Side.left.physicalRay ∪ Side.right.physicalRay := by
      ext p; constructor
      · rintro ⟨hp_cl, hp_nh⟩
        rcases eq_or_ne p pole with rfl | hnp
        · exact Or.inl (Or.inl (Or.inr rfl))
        · let z := value p
          have hzp : pt z = p := N17_2Chart.pt_value hnp
          have hnn : 0 ≤ z.im := by
            by_contra hlt; push_neg at hlt
            have hopen := OnePoint.isOpenMap_coe _ (isOpen_lt continuous_im continuous_const)
            have hd : Disjoint (pt '' {w : ℂ | w.im < 0}) half := by
              rw [Set.disjoint_left]; rintro _ ⟨a, ha, rfl⟩ ⟨b, hb, hab⟩; rw [OnePoint.coe_injective hab] at ha; linarith
            exact Set.disjoint_left.1 (hd.closure_right hopen) ⟨z, hlt, hzp⟩ hp_cl
          have him0 : z.im = 0 := le_antisymm (not_lt.1 fun hpos => hp_nh (hzp ▸ N17_2Chart.mem_half.2 hpos)) hnn
          have hpr : p = realPt z.re := by rw [← hzp]; congr 1; exact Complex.ext rfl him0.symm
          rcases lt_trichotomy z.re 0 with hneg | h0 | hpos
          · exact Or.inl (Or.inr (hpr ▸ ⟨z.re, show 0 < (-1 : ℝ) * z.re by linarith, rfl⟩))
          · exact Or.inl (Or.inl (Or.inl (by rw [hpr, h0]; rfl)))
          · exact Or.inr (hpr ▸ ⟨z.re, show 0 < (1 : ℝ) * z.re by linarith, rfl⟩)
      · rintro ((rfl | rfl) | ⟨r, hr, rfl⟩ | ⟨r, hr, rfl⟩)
        · exact ⟨N17_2Chart.pt_zero_mem, fun h => by obtain ⟨z, hz, h0⟩ := h; rw [← OnePoint.coe_injective h0] at hz; simp at hz⟩
        · exact ⟨N17_2Chart.pole_mem, fun ⟨z, -, hz⟩ => OnePoint.coe_ne_infty z hz⟩
        · exact ⟨N4_5J.realPt_mem_closure r, fun ⟨z, hz, hzr⟩ => by rw [← OnePoint.coe_injective hzr] at hz; simp at hz⟩
        · exact ⟨N4_5J.realPt_mem_closure r, fun ⟨z, hz, hzr⟩ => by rw [← OnePoint.coe_injective hzr] at hz; simp at hz⟩
    rw [hcl_decomp, Set.image_union, Set.image_union, Set.image_pair, hB.1.1.2.1, hB.1.1.2.2]
    change {L.start, L.finish} ∪ bank f .left ∪ bank f .right = _
    rw [hB.2.2.2.1, hB.2.2.2.2]
  have hfr1 := (hcl_eq h₁).2.trans (hbdry_eq h₁)
  have hfr2 := (hcl_eq h₂).2.trans (hbdry_eq h₂)
  -- Either `U₁ = U₂` or `Disjoint U₁ U₂`!
  by_cases hne : (U₁ ∩ U₂).Nonempty
  · have h12 : U₁ ⊆ U₂ := subset_of_frontier h₁.1.1.1.1.2.1.2.isPreconnected
      h₂.1.1.1.1.2.1.1 (fun x hx hxfr => by
        rw [hfr2, ← hfr1, h₁.1.1.1.1.2.1.1.frontier_eq] at hxfr; exact hxfr.2 hx) hne
    have h21 : U₂ ⊆ U₁ := subset_of_frontier h₂.1.1.1.1.2.1.2.isPreconnected
      h₁.1.1.1.1.2.1.1 (fun x hx hxfr => by
        rw [hfr1, ← hfr2, h₂.1.1.1.1.2.1.1.frontier_eq] at hxfr; exact hxfr.2 hx) (Set.inter_comm U₁ U₂ ▸ hne)
    exact subset_antisymm h12 h21
  · exfalso
    have hdisj : Disjoint U₁ U₂ := Set.disjoint_iff_inter_eq_empty.2 (Set.not_nonempty_iff_eq_empty.1 hne)
    let p₁ : Sph := f₁ (pt Complex.I)
    let p₂ : Sph := f₂ (pt Complex.I)
    have hp₁_U1 : p₁ ∈ U₁ := h₁.1.1.1.1.2.2.1.mapsTo (N17_2Chart.mem_half.2 (by simp))
    have hp₂_U2 : p₂ ∈ U₂ := h₂.1.1.1.1.2.2.1.mapsTo (N17_2Chart.mem_half.2 (by simp))
    have hp₁_not_cl2 : p₁ ∉ closure U₂ :=
      Set.disjoint_left.1 (hdisj.closure_right h₁.1.1.1.1.2.1.1) hp₁_U1
    have hp₂_not_cl1 : p₂ ∉ closure U₁ :=
      Set.disjoint_right.1 (hdisj.closure_left h₂.1.1.1.1.2.1.1) hp₂_U2
    have hp12 : p₁ ≠ p₂ := fun heq => Set.disjoint_left.1 hdisj hp₁_U1 (heq ▸ hp₂_U2)
    have hp₁_np : p₁ ≠ pole := fun hp => hU₁_np (hp ▸ hp₁_U1)
    have hp₂_np : p₂ ≠ pole := fun hp => hU₂_np (hp ▸ hp₂_U2)
    let z₁ : ℂ := value p₁
    let z₂ : ℂ := value p₂
    have hz₁ : pt z₁ = p₁ := N17_2Chart.pt_value hp₁_np
    have hz₂ : pt z₂ = p₂ := N17_2Chart.pt_value hp₂_np
    have hz12 : z₁ ≠ z₂ := fun heq => hp12 (by rw [← hz₁, ← hz₂, heq])
    -- Explicit Möbius homeomorphism `M₀ : Sph ≃ₜ Sph` sending `p₁ = pt z₁ ↦ pt 0` and `p₂ = pt z₂ ↦ pole`!
    -- Formula on `ℂ \ {z₂}`: `w ↦ (w - z₂)⁻¹ - (z₁ - z₂)⁻¹`.
    let T₂ : Sph ≃ₜ Sph := SphereTopology.toPole z₂
    let c₁ : ℂ := (z₁ - z₂)⁻¹
    let S₁ : Sph ≃ₜ Sph :=
      { toFun := OnePoint.map (fun z : ℂ => z - c₁)
        invFun := OnePoint.map (fun z : ℂ => z + c₁)
        left_inv := fun p => by induction p using OnePoint.rec with | infty => rfl | coe z => simp [OnePoint.map]
        right_inv := fun p => by induction p using OnePoint.rec with | infty => rfl | coe z => simp [OnePoint.map]
        continuous_toFun := OnePoint.continuous_map (continuous_id.sub continuous_const) (by
          rw [Filter.coclosedCompact_eq_cocompact, ← Metric.cobounded_eq_cocompact, ← tendsto_norm_atTop_iff_cobounded]
          refine tendsto_atTop_mono (fun z => ?_) (tendsto_norm_cobounded_atTop.atTop_add tendsto_const_nhds (b := -‖c₁‖))
          linarith [norm_sub_norm_le z c₁])
        continuous_invFun := OnePoint.continuous_map (continuous_id.add continuous_const) (by
          rw [Filter.coclosedCompact_eq_cocompact, ← Metric.cobounded_eq_cocompact, ← tendsto_norm_atTop_iff_cobounded]
          refine tendsto_atTop_mono (fun z => ?_) (tendsto_norm_cobounded_atTop.atTop_add tendsto_const_nhds (b := -‖c₁‖))
          have := norm_sub_norm_le z (-c₁); simp at this; linarith) }
    let M₀ : Sph ≃ₜ Sph := T₂.trans S₁
    have hM₀_pt : ∀ w : ℂ, w ≠ z₂ → M₀ (pt w) = pt ((w - z₂)⁻¹ - c₁) := fun w hw => by
      change S₁ (T₂ (pt w)) = _
      rw [SphereTopology.toPole_apply_pt, SphereTopology.invert_pt_of_ne (sub_ne_zero.2 hw)]; rfl
    have hM₀_p1 : M₀ p₁ = pt 0 := by
      rw [← hz₁, hM₀_pt z₁ hz12]; simp [c₁]
    have hM₀_p2 : M₀ p₂ = pole := by
      change S₁ (T₂ p₂) = pole
      rw [← hz₂, SphereTopology.toPole_apply_self]; rfl
    have hM₀_pole : M₀ pole = pt (-c₁) := by
      change S₁ (T₂ pole) = _; rw [show T₂ pole = pt 0 from rfl]; simp [S₁, OnePoint.map]
    -- `h₁ := value ∘ M₀ ∘ f₁ ∘ pt` on `Hbar` has a unique simple zero at `Complex.I ∈ H`, no poles on `closure half`!
    let h₁_fn : ℂ → ℂ := fun z => value (M₀ (f₁ (pt z)))
    let h₁_inf : ℂ := value (M₀ (f₁ pole))
    have hf₁_np_cl : ∀ p ∈ closure half, M₀ (f₁ p) ≠ pole := fun p hp hm => by
      have hf1p : f₁ p = p₂ := M₀.injective (hm.trans hM₀_p2.symm)
      exact hp₂_not_cl1 (hf1p ▸ (hcl_eq h₁).1.symm ▸ ⟨p, hp, rfl⟩)
    have hf₁_n0_bdry : ∀ p ∈ closure half \ half, M₀ (f₁ p) ≠ pt 0 := fun p hp hm => by
      have hf1p : f₁ p = p₁ := M₀.injective (hm.trans hM₀_p1.symm)
      have hfr_mem : p₁ ∈ frontier U₁ := hf1p ▸ (hcl_eq h₁).2.symm ▸ ⟨p, hp, rfl⟩
      rw [h₁.1.1.1.1.2.1.1.frontier_eq] at hfr_mem
      exact hfr_mem.2 hp₁_U1
    have hconf₁ := N17_2Chart.conformal hU₁_np h₁.1
    have hh₁_diff : DifferentiableOn ℂ h₁_fn QuantumZipper.H := fun z hz => by
      have hne_z2 : localCoord f₁ z ≠ z₂ := fun heq => by
        have h1' : f₁ (pt z) = p₂ := by rw [N17_2Chart.chart_pt hU₁_np h₁.1 hz, heq, hz₂]
        exact hf₁_np_cl (pt z) (subset_closure (N17_2Chart.mem_half.2 hz)) (by rw [h1', hM₀_p2])
      have hda_f : DifferentiableAt ℂ (localCoord f₁) z :=
        hconf₁.1.differentiableAt (QuantumZipper.isOpen_H.mem_nhds hz)
      have hda_M : DifferentiableAt ℂ (fun w : ℂ => (w - z₂)⁻¹ - c₁) (localCoord f₁ z) :=
        ((differentiableAt_id.sub_const z₂).inv (sub_ne_zero.2 hne_z2)).sub_const c₁
      have hev : h₁_fn =ᶠ[𝓝 z] fun u => (localCoord f₁ u - z₂)⁻¹ - c₁ := by
        filter_upwards [QuantumZipper.isOpen_H.mem_nhds hz] with u hu
        have hu_ne : localCoord f₁ u ≠ z₂ := fun heq => by
          have h1' : f₁ (pt u) = p₂ := by rw [N17_2Chart.chart_pt hU₁_np h₁.1 hu, heq, hz₂]
          exact hf₁_np_cl (pt u) (subset_closure (N17_2Chart.mem_half.2 hu)) (by rw [h1', hM₀_p2])
        simp only [h₁_fn, N17_2Chart.chart_pt hU₁_np h₁.1 hu, hM₀_pt _ hu_ne]; rfl
      exact ((hda_M.comp z hda_f).congr_of_eventuallyEq hev.symm).differentiableWithinAt
    have hh₁_cont : ContinuousOn h₁_fn QuantumZipper.Hbar := fun z hz => by
      have hcl : ∀ w ∈ QuantumZipper.Hbar, pt w ∈ closure half := fun w hw => mem_closure_half_of_im hw
      have h1' : ContinuousWithinAt (fun w => M₀ (f₁ (pt w))) QuantumZipper.Hbar z :=
        (M₀.continuous.continuousAt.comp_continuousWithinAt
          ((h₁.1.1.1.2 (pt z) (hcl z hz)).comp OnePoint.continuous_coe.continuousWithinAt hcl))
      rw [ContinuousWithinAt, ← OnePoint.isOpenEmbedding_coe.tendsto_nhds_iff]
      refine h1'.congr_of_eventuallyEq ?_ (N17_2Chart.pt_value (hf₁_np_cl (pt z) (hcl z hz)))
      filter_upwards [self_mem_nhdsWithin] with w hw
      exact N17_2Chart.pt_value (hf₁_np_cl (pt w) (hcl w hw))
    have hh₁_inf : Tendsto h₁_fn (Filter.cocompact ℂ ⊓ 𝓟 QuantumZipper.Hbar) (𝓝 h₁_inf) := by
      have hpt_pole : Tendsto pt (Filter.cocompact ℂ ⊓ 𝓟 QuantumZipper.Hbar) (𝓝[closure half] pole) := by
        refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
        · have h := OnePoint.tendsto_coe_infty (X := ℂ)
          rw [Filter.coclosedCompact_eq_cocompact] at h
          exact h.mono_left inf_le_left
        · filter_upwards [Filter.mem_inf_of_right (Filter.mem_principal_self QuantumZipper.Hbar)] with z hz
          exact mem_closure_half_of_im hz
      have hlim : Tendsto (fun z => M₀ (f₁ (pt z))) (Filter.cocompact ℂ ⊓ 𝓟 QuantumZipper.Hbar)
          (𝓝 (M₀ (f₁ pole))) :=
        (M₀.continuous.continuousAt.tendsto).comp ((h₁.1.1.1.2 pole N17_2Chart.pole_mem).tendsto.comp hpt_pole)
      rw [← OnePoint.isOpenEmbedding_coe.tendsto_nhds_iff]
      have hpt_inf : pt h₁_inf = M₀ (f₁ pole) := N17_2Chart.pt_value (hf₁_np_cl pole N17_2Chart.pole_mem)
      rw [hpt_inf]
      refine hlim.congr' ?_
      filter_upwards [Filter.mem_inf_of_right (Filter.mem_principal_self QuantumZipper.Hbar)] with z hz
      exact N17_2Chart.pt_value (hf₁_np_cl (pt z) (mem_closure_half_of_im hz))
    have hh₁_I : h₁_fn Complex.I = 0 := by simp [h₁_fn, p₁, hM₀_p1]; rfl
    have hh₁_dI : deriv h₁_fn Complex.I ≠ 0 := by
      have hI_H : Complex.I ∈ QuantumZipper.H := by simp [QuantumZipper.H]
      have hda_f : DifferentiableAt ℂ (localCoord f₁) Complex.I :=
        hconf₁.1.differentiableAt (QuantumZipper.isOpen_H.mem_nhds hI_H)
      have hne_df : deriv (localCoord f₁) Complex.I ≠ 0 :=
        QuantumZipper.CA.deriv_ne_zero_of_injOn QuantumZipper.isOpen_H hconf₁.1 hconf₁.2.2.1 hI_H
      have hlcI : localCoord f₁ Complex.I = z₁ := rfl
      have hda_M : HasDerivAt (fun w : ℂ => (w - z₂)⁻¹ - c₁) (-((z₁ - z₂) ^ 2)⁻¹) z₁ := by
        have h1' := ((hasDerivAt_id z₁).sub_const z₂).inv (sub_ne_zero.2 hz12)
        simpa using h1'.sub_const c₁
      have hev : h₁_fn =ᶠ[𝓝 Complex.I] fun u => (localCoord f₁ u - z₂)⁻¹ - c₁ := by
        filter_upwards [QuantumZipper.isOpen_H.mem_nhds hI_H] with u hu
        have hu_ne : localCoord f₁ u ≠ z₂ := fun heq => by
          have h1' : f₁ (pt u) = p₂ := by rw [N17_2Chart.chart_pt hU₁_np h₁.1 hu, heq, hz₂]
          exact hf₁_np_cl (pt u) (subset_closure (N17_2Chart.mem_half.2 hu)) (by rw [h1', hM₀_p2])
        simp only [h₁_fn, N17_2Chart.chart_pt hU₁_np h₁.1 hu, hM₀_pt _ hu_ne]; rfl
      have hcomp := (hlcI ▸ hda_M).comp Complex.I hda_f.hasDerivAt
      rw [hev.deriv_eq, hcomp.deriv]
      exact mul_ne_zero (neg_ne_zero.2 (inv_ne_zero (pow_ne_zero 2 (sub_ne_zero.2 hz12)))) hne_df
    have hh₁_nz_H : ∀ z ∈ QuantumZipper.H, z ≠ Complex.I → h₁_fn z ≠ 0 := fun z hz hne h0 => by
      have hpt0 : M₀ (f₁ (pt z)) = pt 0 := by
        rw [← N17_2Chart.pt_value (hf₁_np_cl (pt z) (subset_closure (N17_2Chart.mem_half.2 hz))), h0]
      have hf1z : f₁ (pt z) = f₁ (pt Complex.I) := M₀.injective (hpt0.trans hM₀_p1.symm)
      exact hne (OnePoint.coe_injective (h₁.1.1.2.1 (subset_closure (N17_2Chart.mem_half.2 hz))
        (subset_closure (N17_2Chart.mem_half.2 (by simp))) hf1z))
    have hh₁_nz_R : ∀ t : ℝ, h₁_fn (t : ℂ) ≠ 0 := fun t h0 => by
      have hbd : realPt t ∈ closure half \ half := ⟨N4_5J.realPt_mem_closure t, fun ⟨w, hw, hwt⟩ => by
        rw [← OnePoint.coe_injective hwt] at hw; simp at hw⟩
      have hpt0 : M₀ (f₁ (realPt t)) = pt 0 := by
        rw [← N17_2Chart.pt_value (hf₁_np_cl (realPt t) hbd.1), show value (M₀ (f₁ (realPt t))) = h₁_fn (t : ℂ) from rfl, h0]
      exact hf₁_n0_bdry (realPt t) hbd hpt0
    have hh₁_nz_inf : h₁_inf ≠ 0 := fun h0 => by
      have hbd : pole ∈ closure half \ half := ⟨N17_2Chart.pole_mem, fun ⟨w, -, hw⟩ => OnePoint.coe_ne_infty w hw⟩
      have hpt0 : M₀ (f₁ pole) = pt 0 := by
        rw [← N17_2Chart.pt_value (hf₁_np_cl pole hbd.1), show value (M₀ (f₁ pole)) = h₁_inf from rfl, h0]
      exact hf₁_n0_bdry pole hbd hpt0
    -- Apply `arg_change_of_simple_zero` to `h₁_fn`!
    obtain ⟨a₁, c₁_lim, ha₁_cont, ha₁_eq, ha₁_bot, ha₁_top⟩ :=
      arg_change_of_simple_zero (by simp [QuantumZipper.H]) hh₁_diff hh₁_cont hh₁_inf
        hh₁_I hh₁_dI hh₁_nz_H hh₁_nz_R hh₁_nz_inf
    -- Now apply `arg_change_of_simple_zero` to `h₂_inv := (value ∘ M₀ ∘ f₂ ∘ pt)⁻¹` (i.e. `value ∘ invert ∘ M₀ ∘ f₂ ∘ pt`)!
    let invM₀ : Sph ≃ₜ Sph := M₀.trans SphereTopology.invert
    have hinvM₀_p2 : invM₀ p₂ = pt 0 := by change SphereTopology.invert (M₀ p₂) = pt 0; rw [hM₀_p2]; rfl
    have hinvM₀_p1 : invM₀ p₁ = pole := by change SphereTopology.invert (M₀ p₁) = pole; rw [hM₀_p1]; rfl
    let h₂_inv : ℂ → ℂ := fun z => value (invM₀ (f₂ (pt z)))
    let h₂_inv_inf : ℂ := value (invM₀ (f₂ pole))
    have hf₂_np_cl : ∀ p ∈ closure half, invM₀ (f₂ p) ≠ pole := fun p hp hm => by
      have hf2p : f₂ p = p₁ := invM₀.injective (hm.trans hinvM₀_p1.symm)
      exact hp₁_not_cl2 (hf2p ▸ (hcl_eq h₂).1.symm ▸ ⟨p, hp, rfl⟩)
    have hf₂_n0_bdry : ∀ p ∈ closure half \ half, invM₀ (f₂ p) ≠ pt 0 := fun p hp hm => by
      have hf2p : f₂ p = p₂ := invM₀.injective (hm.trans hinvM₀_p2.symm)
      have hfr_mem : p₂ ∈ frontier U₂ := hf2p ▸ (hcl_eq h₂).2.symm ▸ ⟨p, hp, rfl⟩
      rw [h₂.1.1.1.1.2.1.1.frontier_eq] at hfr_mem
      exact hfr_mem.2 hp₂_U2
    have hconf₂ := N17_2Chart.conformal hU₂_np h₂.1
    -- Formula for `value (invM₀ (pt w))` away from `z₁`: `(w - z₂) / (1 - c₁ * (w - z₂))`!
    have hinvM₀_formula : ∀ w : ℂ, w ≠ z₁ →
        value (invM₀ (pt w)) = (w - z₂) / (1 - c₁ * (w - z₂)) := fun w hw => by
      by_cases hwz2 : w = z₂
      · subst hwz2
        have h1' : invM₀ (pt z₂) = pt 0 := by rw [hz₂]; exact hinvM₀_p2
        rw [h1']; simp [value]
      · have hM : M₀ (pt w) = pt ((w - z₂)⁻¹ - c₁) := hM₀_pt w hwz2
        have hne0 : (w - z₂)⁻¹ - c₁ ≠ 0 := fun h0 => by
          have : (w - z₂)⁻¹ = (z₁ - z₂)⁻¹ := sub_eq_zero.1 h0
          have := inv_injective this
          exact hw (by linear_combination this)
        have hinv : invM₀ (pt w) = pt (((w - z₂)⁻¹ - c₁)⁻¹) := by
          change SphereTopology.invert (M₀ (pt w)) = _; rw [hM, SphereTopology.invert_pt_of_ne hne0]
        rw [hinv]; change ((w - z₂)⁻¹ - c₁)⁻¹ = (w - z₂) / (1 - c₁ * (w - z₂))
        have hden : 1 - c₁ * (w - z₂) ≠ 0 := fun h0 => hne0 (by
          have h1' : c₁ * (w - z₂) = 1 := (sub_eq_zero.1 h0).symm
          have h2' : (w - z₂)⁻¹ = c₁ := by field_simp [sub_ne_zero.2 hwz2]; linarith
          exact sub_eq_zero.2 h2')
        field_simp [sub_ne_zero.2 hwz2, hden]
    have hh₂_diff : DifferentiableOn ℂ h₂_inv QuantumZipper.H := fun z hz => by
      have hne_z1 : localCoord f₂ z ≠ z₁ := fun heq => by
        have h1' : f₂ (pt z) = p₁ := by rw [N17_2Chart.chart_pt hU₂_np h₂.1 hz, heq, hz₁]
        exact hf₂_np_cl (pt z) (subset_closure (N17_2Chart.mem_half.2 hz)) (by rw [h1', hinvM₀_p1])
      have hden_ne : 1 - c₁ * (localCoord f₂ z - z₂) ≠ 0 := fun h0 => by
        apply hne_z1
        have h1' : (z₁ - z₂)⁻¹ * (localCoord f₂ z - z₂) = 1 := (sub_eq_zero.1 h0).symm
        have h2' : localCoord f₂ z - z₂ = z₁ - z₂ := by
          have := congrArg ((z₁ - z₂) * ·) h1'
          simpa [← mul_assoc, mul_inv_cancel₀ (sub_ne_zero.2 hz12)] using this
        linear_combination h2'
      have hda_f : DifferentiableAt ℂ (localCoord f₂) z :=
        hconf₂.1.differentiableAt (QuantumZipper.isOpen_H.mem_nhds hz)
      have hda_M : DifferentiableAt ℂ (fun w : ℂ => (w - z₂) / (1 - c₁ * (w - z₂))) (localCoord f₂ z) :=
        (differentiableAt_id.sub_const z₂).div
          ((differentiableAt_const _).sub ((differentiableAt_const _).mul (differentiableAt_id.sub_const z₂)))
          hden_ne
      have hev : h₂_inv =ᶠ[𝓝 z] fun u => (localCoord f₂ u - z₂) / (1 - c₁ * (localCoord f₂ u - z₂)) := by
        filter_upwards [QuantumZipper.isOpen_H.mem_nhds hz] with u hu
        have hu_ne : localCoord f₂ u ≠ z₁ := fun heq => by
          have h1' : f₂ (pt u) = p₁ := by rw [N17_2Chart.chart_pt hU₂_np h₂.1 hu, heq, hz₁]
          exact hf₂_np_cl (pt u) (subset_closure (N17_2Chart.mem_half.2 hu)) (by rw [h1', hinvM₀_p1])
        simp only [h₂_inv, N17_2Chart.chart_pt hU₂_np h₂.1 hu, hinvM₀_formula _ hu_ne]
      exact ((hda_M.comp z hda_f).congr_of_eventuallyEq hev.symm).differentiableWithinAt
    have hh₂_cont : ContinuousOn h₂_inv QuantumZipper.Hbar := fun z hz => by
      have hcl : ∀ w ∈ QuantumZipper.Hbar, pt w ∈ closure half := fun w hw => mem_closure_half_of_im hw
      have h1' : ContinuousWithinAt (fun w => invM₀ (f₂ (pt w))) QuantumZipper.Hbar z :=
        (invM₀.continuous.continuousAt.comp_continuousWithinAt
          ((h₂.1.1.1.2 (pt z) (hcl z hz)).comp OnePoint.continuous_coe.continuousWithinAt hcl))
      rw [ContinuousWithinAt, ← OnePoint.isOpenEmbedding_coe.tendsto_nhds_iff]
      refine h1'.congr_of_eventuallyEq ?_ (N17_2Chart.pt_value (hf₂_np_cl (pt z) (hcl z hz)))
      filter_upwards [self_mem_nhdsWithin] with w hw
      exact N17_2Chart.pt_value (hf₂_np_cl (pt w) (hcl w hw))
    have hh₂_inf : Tendsto h₂_inv (Filter.cocompact ℂ ⊓ 𝓟 QuantumZipper.Hbar) (𝓝 h₂_inv_inf) := by
      have hpt_pole : Tendsto pt (Filter.cocompact ℂ ⊓ 𝓟 QuantumZipper.Hbar) (𝓝[closure half] pole) := by
        refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
        · have h := OnePoint.tendsto_coe_infty (X := ℂ)
          rw [Filter.coclosedCompact_eq_cocompact] at h; exact h.mono_left inf_le_left
        · filter_upwards [Filter.mem_inf_of_right (Filter.mem_principal_self QuantumZipper.Hbar)] with z hz
          exact mem_closure_half_of_im hz
      have hlim : Tendsto (fun z => invM₀ (f₂ (pt z))) (Filter.cocompact ℂ ⊓ 𝓟 QuantumZipper.Hbar)
          (𝓝 (invM₀ (f₂ pole))) :=
        (invM₀.continuous.continuousAt.tendsto).comp ((h₂.1.1.1.2 pole N17_2Chart.pole_mem).tendsto.comp hpt_pole)
      rw [← OnePoint.isOpenEmbedding_coe.tendsto_nhds_iff, N17_2Chart.pt_value (hf₂_np_cl pole N17_2Chart.pole_mem)]
      refine hlim.congr' ?_
      filter_upwards [Filter.mem_inf_of_right (Filter.mem_principal_self QuantumZipper.Hbar)] with z hz
      exact N17_2Chart.pt_value (hf₂_np_cl (pt z) (mem_closure_half_of_im hz))
    have hh₂_I : h₂_inv Complex.I = 0 := by simp [h₂_inv, p₂, hinvM₀_p2]; rfl
    have hh₂_dI : deriv h₂_inv Complex.I ≠ 0 := by
      have hI_H : Complex.I ∈ QuantumZipper.H := by simp [QuantumZipper.H]
      have hda_f : DifferentiableAt ℂ (localCoord f₂) Complex.I :=
        hconf₂.1.differentiableAt (QuantumZipper.isOpen_H.mem_nhds hI_H)
      have hne_df : deriv (localCoord f₂) Complex.I ≠ 0 :=
        QuantumZipper.CA.deriv_ne_zero_of_injOn QuantumZipper.isOpen_H hconf₂.1 hconf₂.2.2.1 hI_H
      have hlcI : localCoord f₂ Complex.I = z₂ := rfl
      have hda_M : HasDerivAt (fun w : ℂ => (w - z₂) / (1 - c₁ * (w - z₂))) 1 z₂ := by
        have hnum := (hasDerivAt_id z₂).sub_const z₂
        have hden : HasDerivAt (fun w : ℂ => 1 - c₁ * (w - z₂)) (-c₁) z₂ := by
          simpa using (hasDerivAt_const z₂ (1 : ℂ)).sub (hnum.const_mul c₁)
        have hdiv := hnum.div hden (by simp)
        convert hdiv using 1; simp
      have hev : h₂_inv =ᶠ[𝓝 Complex.I] fun u => (localCoord f₂ u - z₂) / (1 - c₁ * (localCoord f₂ u - z₂)) := by
        filter_upwards [QuantumZipper.isOpen_H.mem_nhds hI_H] with u hu
        have hu_ne : localCoord f₂ u ≠ z₁ := fun heq => by
          have h1' : f₂ (pt u) = p₁ := by rw [N17_2Chart.chart_pt hU₂_np h₂.1 hu, heq, hz₁]
          exact hf₂_np_cl (pt u) (subset_closure (N17_2Chart.mem_half.2 hu)) (by rw [h1', hinvM₀_p1])
        simp only [h₂_inv, N17_2Chart.chart_pt hU₂_np h₂.1 hu, hinvM₀_formula _ hu_ne]
      have hcomp := (hlcI ▸ hda_M).comp Complex.I hda_f.hasDerivAt
      rw [hev.deriv_eq, hcomp.deriv, one_mul]; exact hne_df
    have hh₂_nz_H : ∀ z ∈ QuantumZipper.H, z ≠ Complex.I → h₂_inv z ≠ 0 := fun z hz hne h0 => by
      have hpt0 : invM₀ (f₂ (pt z)) = pt 0 := by
        rw [← N17_2Chart.pt_value (hf₂_np_cl (pt z) (subset_closure (N17_2Chart.mem_half.2 hz))), h0]
      have hf2z : f₂ (pt z) = f₂ (pt Complex.I) := invM₀.injective (hpt0.trans hinvM₀_p2.symm)
      exact hne (OnePoint.coe_injective (h₂.1.1.2.1 (subset_closure (N17_2Chart.mem_half.2 hz))
        (subset_closure (N17_2Chart.mem_half.2 (by simp))) hf2z))
    have hh₂_nz_R : ∀ t : ℝ, h₂_inv (t : ℂ) ≠ 0 := fun t h0 => by
      have hbd : realPt t ∈ closure half \ half := ⟨N4_5J.realPt_mem_closure t, fun ⟨w, hw, hwt⟩ => by
        rw [← OnePoint.coe_injective hwt] at hw; simp at hw⟩
      have hpt0 : invM₀ (f₂ (realPt t)) = pt 0 := by
        rw [← N17_2Chart.pt_value (hf₂_np_cl (realPt t) hbd.1), show value (invM₀ (f₂ (realPt t))) = h₂_inv (t : ℂ) from rfl, h0]
      exact hf₂_n0_bdry (realPt t) hbd hpt0
    have hh₂_nz_inf : h₂_inv_inf ≠ 0 := fun h0 => by
      have hbd : pole ∈ closure half \ half := ⟨N17_2Chart.pole_mem, fun ⟨w, -, hw⟩ => OnePoint.coe_ne_infty w hw⟩
      have hpt0 : invM₀ (f₂ pole) = pt 0 := by
        rw [← N17_2Chart.pt_value (hf₂_np_cl pole hbd.1), show value (invM₀ (f₂ pole)) = h₂_inv_inf from rfl, h0]
      exact hf₂_n0_bdry pole hbd hpt0
    obtain ⟨a₂, c₂_lim, ha₂_cont, ha₂_eq, ha₂_bot, ha₂_top⟩ :=
      arg_change_of_simple_zero (by simp [QuantumZipper.H]) hh₂_diff hh₂_cont hh₂_inf
        hh₂_I hh₂_dI hh₂_nz_H hh₂_nz_R hh₂_nz_inf
    -- Construct the strictly increasing boundary reparametrization `θ : ℝ → ℝ` with `f₁ (realPt (θ t)) = f₂ (realPt t)`!
    let finv₁ : Sph → Sph := InverseOn f₁ (closure half)
    have hfinv₁_spec : ∀ p ∈ f₁ '' closure half, finv₁ p ∈ closure half ∧ f₁ (finv₁ p) = p := fun p ⟨q, hq, hqp⟩ =>
      Classical.epsilon_spec (p := fun y => y ∈ closure half ∧ f₁ y = p) ⟨q, hq, hqp⟩
    have hfinv₁_cont : ContinuousOn finv₁ (f₁ '' closure half) := by
      have hcomp : IsCompact (closure half) := isClosed_closure.isCompact
      exact (hcomp.continuousOn_invFunOn_of_continuousOn_injOn h₁.1.1.1.2 h₁.1.1.2.1).congr fun q hq => by
        obtain ⟨u, hu, rfl⟩ := hq
        have h1' := h₁.1.1.2.1 (hfinv₁_spec _ ⟨u, hu, rfl⟩).1 hu (hfinv₁_spec _ ⟨u, hu, rfl⟩).2
        have h2' := h₁.1.1.2.1 (Function.invFunOn_mem ⟨u, hu, rfl⟩) hu (Function.invFunOn_eq ⟨u, hu, rfl⟩)
        exact h1'.trans h2'.symm
    have hbdry_same : f₂ '' (closure half \ half) = f₁ '' (closure half \ half) :=
      (hbdry_eq h₂).trans (hbdry_eq h₁).symm
    have hθ_ex : ∀ t : ℝ, ∃ s : ℝ, f₁ (realPt s) = f₂ (realPt t) ∧
        (t < 0 → s < 0) ∧ (t = 0 → s = 0) ∧ (0 < t → 0 < s) := fun t => by
      rcases lt_trichotomy t 0 with hneg | rfl | hpos
      · have hm : f₂ (realPt t) ∈ bank f₂ .left := ⟨realPt t, ⟨t, show 0 < (-1 : ℝ) * t by linarith, rfl⟩, rfl⟩
        rw [h₂.2.2.2.1, ← h₁.2.2.2.1] at hm
        obtain ⟨_, ⟨s, hs, rfl⟩, hfs⟩ := hm
        have hs' : s < 0 := by show (-1 : ℝ) * s > 0 at hs; linarith
        exact ⟨s, hfs, fun _ => hs', fun h => absurd h hneg.ne, fun h => absurd h (not_lt.2 hneg.le)⟩
      · refine ⟨0, ?_, fun h => absurd h (lt_irrefl 0), fun _ => rfl, fun h => absurd h (lt_irrefl 0)⟩
        change f₁ (pt 0) = f₂ (pt 0); rw [h₁.1.1.2.1, h₂.1.1.2.1]
      · have hm : f₂ (realPt t) ∈ bank f₂ .right := ⟨realPt t, ⟨t, show 0 < (1 : ℝ) * t by linarith, rfl⟩, rfl⟩
        rw [h₂.2.2.2.2, ← h₁.2.2.2.2] at hm
        obtain ⟨_, ⟨s, hs, rfl⟩, hfs⟩ := hm
        have hs' : 0 < s := by show (1 : ℝ) * s > 0 at hs; linarith
        exact ⟨s, hfs, fun h => absurd h (not_lt.2 hpos.le), fun h => absurd h hpos.ne', fun _ => hs'⟩
    let θ : ℝ → ℝ := fun t => (value (finv₁ (f₂ (realPt t)))).re
    have hθ_eq : ∀ t : ℝ, f₁ (realPt (θ t)) = f₂ (realPt t) ∧
        (t < 0 → θ t < 0) ∧ (t = 0 → θ t = 0) ∧ (0 < t → 0 < θ t) := fun t => by
      obtain ⟨s, hfs, hn, hz, hp⟩ := hθ_ex t
      have hspec := hfinv₁_spec (f₂ (realPt t)) ⟨realPt s, N4_5J.realPt_mem_closure s, hfs⟩
      have hinv_s : finv₁ (f₂ (realPt t)) = realPt s :=
        h₁.1.1.2.1 hspec.1 (N4_5J.realPt_mem_closure s) (hspec.2.trans hfs.symm)
      have hθs : θ t = s := by simp [θ, hinv_s]; rfl
      rw [hθs]; exact ⟨hfs, hn, hz, hp⟩
    have hθ_cont : Continuous θ := by
      have h1' : Continuous fun t : ℝ => finv₁ (f₂ (realPt t)) :=
        hfinv₁_cont.comp_continuous
          (h₂.1.1.1.2.comp_continuous (OnePoint.continuous_coe.comp Complex.continuous_ofReal)
            (fun t => N4_5J.realPt_mem_closure t))
          (fun t => by obtain ⟨s, hfs, -⟩ := hθ_ex t; exact ⟨realPt s, N4_5J.realPt_mem_closure s, hfs⟩)
      have h2' : Continuous fun t : ℝ => value (finv₁ (f₂ (realPt t))) := by
        rw [continuous_iff_continuousAt]; intro t
        rw [ContinuousAt, ← OnePoint.isOpenEmbedding_coe.tendsto_nhds_iff]
        refine h1'.continuousAt.tendsto.congr fun s => ?_
        have hinv_s : finv₁ (f₂ (realPt s)) = realPt (θ s) := by
          have hspec := hfinv₁_spec (f₂ (realPt s)) ⟨realPt (θ s), N4_5J.realPt_mem_closure _, (hθ_eq s).1⟩
          exact h₁.1.1.2.1 hspec.1 (N4_5J.realPt_mem_closure _) (hspec.2.trans (hθ_eq s).1.symm)
        rw [hinv_s]; rfl
      exact Complex.continuous_re.comp h2'
    have hθ_top : Tendsto θ atTop atTop := by
      -- `f₂ (realPt t) → f₂ pole = f₁ pole` as `t → +∞`, so `finv₁ (f₂ (realPt t)) → pole`, hence `|θ t| → ∞`, and `θ t > 0` for `t > 0`!
      have hf2_lim : Tendsto (fun t : ℝ => f₂ (realPt t)) atTop (𝓝 (f₁ pole)) := by
        rw [h₁.1.1.2.2, ← h₂.1.1.2.2]
        have hpt_lim : Tendsto (fun t : ℝ => realPt t) atTop (𝓝[closure half] pole) := by
          refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun t => N4_5J.realPt_mem_closure t⟩
          rw [← tendsto_comap_iff, OnePoint.comap_coe_nhds_infty, Filter.coclosedCompact_eq_cocompact,
            ← Metric.cobounded_eq_cocompact, ← tendsto_norm_atTop_iff_cobounded]
          exact tendsto_atTop_mono (fun t => by rw [Complex.norm_real, Real.norm_eq_abs]; exact le_abs_self t) tendsto_id
        exact (h₂.1.1.1.2 pole N17_2Chart.pole_mem).tendsto.comp hpt_lim
      have hfinv_lim : Tendsto (fun t : ℝ => finv₁ (f₂ (realPt t))) atTop (𝓝 pole) := by
        have hpole_eq : finv₁ (f₁ pole) = pole :=
          h₁.1.1.2.1 (hfinv₁_spec _ ⟨pole, N17_2Chart.pole_mem, rfl⟩).1 N17_2Chart.pole_mem
            (hfinv₁_spec _ ⟨pole, N17_2Chart.pole_mem, rfl⟩).2
        rw [← hpole_eq]
        exact (hfinv₁_cont (f₁ pole) ⟨pole, N17_2Chart.pole_mem, rfl⟩).tendsto.comp
          (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hf2_lim
            (Eventually.of_forall fun t => ⟨realPt (θ t), N4_5J.realPt_mem_closure _, (hθ_eq t).1⟩))
      have hnorm_lim : Tendsto (fun t : ℝ => |θ t|) atTop atTop := by
        have hpt_eq : (fun t : ℝ => finv₁ (f₂ (realPt t))) = fun t => pt ((θ t : ℂ)) := funext fun t => by
          have hspec := hfinv₁_spec (f₂ (realPt t)) ⟨realPt (θ t), N4_5J.realPt_mem_closure _, (hθ_eq t).1⟩
          exact h₁.1.1.2.1 hspec.1 (N4_5J.realPt_mem_closure _) (hspec.2.trans (hθ_eq t).1.symm)
        rw [hpt_eq] at hfinv_lim
        have h1' : Tendsto (fun t : ℝ => ‖(θ t : ℂ)‖) atTop atTop :=
          tendsto_norm_atTop_iff_cobounded.2 <| by
            rw [Metric.cobounded_eq_cocompact, ← Filter.coclosedCompact_eq_cocompact,
              ← OnePoint.comap_coe_nhds_infty, tendsto_comap_iff]
            exact hfinv_lim
        exact h1'.congr fun t => by simp [Complex.norm_real]
      refine hnorm_lim.congr' ?_
      filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with t ht
      exact abs_of_pos ((hθ_eq t).2.2.2 ht)
    have hθ_bot : Tendsto θ atBot atBot := by
      have hf2_lim : Tendsto (fun t : ℝ => f₂ (realPt t)) atBot (𝓝 (f₁ pole)) := by
        rw [h₁.1.1.2.2, ← h₂.1.1.2.2]
        have hpt_lim : Tendsto (fun t : ℝ => realPt t) atBot (𝓝[closure half] pole) := by
          refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun t => N4_5J.realPt_mem_closure t⟩
          rw [← tendsto_comap_iff, OnePoint.comap_coe_nhds_infty, Filter.coclosedCompact_eq_cocompact,
            ← Metric.cobounded_eq_cocompact, ← tendsto_norm_atTop_iff_cobounded]
          exact tendsto_atTop_mono (fun t => by rw [Complex.norm_real, Real.norm_eq_abs]; exact neg_le_abs t)
            tendsto_neg_atBot_atTop
        exact (h₂.1.1.1.2 pole N17_2Chart.pole_mem).tendsto.comp hpt_lim
      have hfinv_lim : Tendsto (fun t : ℝ => finv₁ (f₂ (realPt t))) atBot (𝓝 pole) := by
        have hpole_eq : finv₁ (f₁ pole) = pole :=
          h₁.1.1.2.1 (hfinv₁_spec _ ⟨pole, N17_2Chart.pole_mem, rfl⟩).1 N17_2Chart.pole_mem
            (hfinv₁_spec _ ⟨pole, N17_2Chart.pole_mem, rfl⟩).2
        rw [← hpole_eq]
        exact (hfinv₁_cont (f₁ pole) ⟨pole, N17_2Chart.pole_mem, rfl⟩).tendsto.comp
          (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hf2_lim
            (Eventually.of_forall fun t => ⟨realPt (θ t), N4_5J.realPt_mem_closure _, (hθ_eq t).1⟩))
      have hnorm_lim : Tendsto (fun t : ℝ => |θ t|) atBot atTop := by
        have hpt_eq : (fun t : ℝ => finv₁ (f₂ (realPt t))) = fun t => pt ((θ t : ℂ)) := funext fun t => by
          have hspec := hfinv₁_spec (f₂ (realPt t)) ⟨realPt (θ t), N4_5J.realPt_mem_closure _, (hθ_eq t).1⟩
          exact h₁.1.1.2.1 hspec.1 (N4_5J.realPt_mem_closure _) (hspec.2.trans (hθ_eq t).1.symm)
        rw [hpt_eq] at hfinv_lim
        have h1' : Tendsto (fun t : ℝ => ‖(θ t : ℂ)‖) atBot atTop :=
          tendsto_norm_atTop_iff_cobounded.2 <| by
            rw [Metric.cobounded_eq_cocompact, ← Filter.coclosedCompact_eq_cocompact,
              ← OnePoint.comap_coe_nhds_infty, tendsto_comap_iff]
            exact hfinv_lim
        exact h1'.congr fun t => by simp [Complex.norm_real]
      have hneg_top : Tendsto (fun t : ℝ => -θ t) atBot atTop := by
        refine hnorm_lim.congr' ?_
        filter_upwards [Filter.eventually_lt_atBot (0 : ℝ)] with t ht
        exact abs_of_neg ((hθ_eq t).2.1 ht)
      exact tendsto_neg_atTop_atBot.comp hneg_top |>.congr fun t => neg_neg (θ t)
    -- On `ℝ`, `h₁_fn (θ t) = (h₂_inv t)⁻¹`, so `a₁ (θ t)` and `-a₂ t` are BOTH continuous argument lifts of `h₁_fn (θ t)`!
    have hprod_one : ∀ t : ℝ, h₁_fn (θ t : ℂ) = (h₂_inv (t : ℂ))⁻¹ := fun t => by
      have hf_eq : f₁ (realPt (θ t)) = f₂ (realPt t) := (hθ_eq t).1
      have hM_eq : M₀ (f₂ (realPt t)) = pt (h₁_fn (θ t : ℂ)) := by
        rw [← hf_eq]
        exact (N17_2Chart.pt_value (hf₁_np_cl (realPt (θ t)) (N4_5J.realPt_mem_closure _))).symm
      have hinv_eq : invM₀ (f₂ (realPt t)) = pt ((h₁_fn (θ t : ℂ))⁻¹) := by
        change SphereTopology.invert (M₀ (f₂ (realPt t))) = _
        rw [hM_eq, SphereTopology.invert_pt_of_ne (hh₁_nz_R (θ t))]
      have h2_eq : h₂_inv (t : ℂ) = (h₁_fn (θ t : ℂ))⁻¹ := by
        show value (invM₀ (f₂ (realPt t))) = _
        rw [hinv_eq]; rfl
      rw [h2_eq, inv_inv]
    have hlift2 : ∀ t : ℝ, h₁_fn (θ t : ℂ) =
        (‖h₁_fn (θ t : ℂ)‖ : ℂ) * Complex.exp (((-a₂ t : ℝ) : ℂ) * Complex.I) := fun t => by
      rw [hprod_one t, ha₂_eq t, mul_inv, norm_inv, ← Complex.exp_neg]
      simp only [Complex.ofReal_inv, Complex.ofReal_neg, neg_mul]
    obtain ⟨C, hC⟩ := arg_lift_sub_const (ha₁_cont.comp hθ_cont) ha₂_cont.neg
      (fun t => hh₁_nz_R (θ t)) (fun t => ha₁_eq (θ t)) hlift2
    have hC_top : c₁_lim + c₂_lim = C := by
      have h1' : Tendsto (fun t => a₁ (θ t) - (-a₂ t)) atTop (𝓝 (c₁_lim + c₂_lim)) := by
        simpa [sub_neg_eq_add] using (ha₁_top.comp hθ_top).add ha₂_top
      have h2' : Tendsto (fun t => a₁ (θ t) - (-a₂ t)) atTop (𝓝 C) :=
        tendsto_const_nhds.congr fun t => (hC t).symm
      exact tendsto_nhds_unique h1' h2'
    have hC_bot : (c₁_lim - 2 * π) + (c₂_lim - 2 * π) = C := by
      have h1' : Tendsto (fun t => a₁ (θ t) - (-a₂ t)) atBot (𝓝 ((c₁_lim - 2 * π) + (c₂_lim - 2 * π))) := by
        simpa [sub_neg_eq_add] using (ha₁_bot.comp hθ_bot).add ha₂_bot
      have h2' : Tendsto (fun t => a₁ (θ t) - (-a₂ t)) atBot (𝓝 C) :=
        tendsto_const_nhds.congr fun t => (hC t).symm
      exact tendsto_nhds_unique h1' h2'
    linarith [Real.pi_pos]

/-- **Main Theorem of `N9_3Between`**: for any middle curve `M` and safe walk pairs `W_L, W_R`,
`betweenChart (shield W_L) (shield W_R)` is a `StripChart` onto an open window `U ⊆ H` whose
left bank is `(shield W_L).openTrace` and right bank is `(shield W_R).openTrace`. -/
theorem betweenChart_safeWalks_spec {M : Curve} {W_L W_R : WalkPair}
    (hM_hc : halfChord M) (hM_simp : M.Simple)
    (hM_disjL : Disjoint M.trace Side.left.physicalRay)
    (hM_disjR : Disjoint M.trace Side.right.physicalRay)
    (hWL : SafeWalks .left M W_L) (hWR : SafeWalks .right M W_R) :
    let S_L := shield W_L
    let S_R := shield W_R
    ∃ U : Window, points U ⊆ QuantumZipper.H ∧
      IsBetween S_L S_R (onSphere U) (betweenChart S_L S_R) := by
  intro S_L S_R
  obtain ⟨U_bet, f_bet, hU_half, hBet⟩ :=
    exists_isBetween_of_safeWalks hM_hc hM_simp hM_disjL hM_disjR hWL hWR
  obtain ⟨U', hU'⟩ : ∃ U', IsBetween S_L S_R U' (betweenChart S_L S_R) :=
    Classical.epsilon_spec (p := fun g => ∃ U, IsBetween S_L S_R U g) ⟨f_bet, U_bet, hBet⟩
  have hSL_fin : S_L.finish = pole := hWL.2.1.2.1
  have hU_np : pole ∉ U_bet := fun hp => by
    obtain ⟨z, -, hz⟩ := hU_half hp; exact OnePoint.coe_ne_infty z hz
  have hU'_np : pole ∉ U' := fun hp => by
    obtain ⟨q, hqH, hfq⟩ := hU'.1.1.1.1.2.2.1.surjOn hp
    have hfp : betweenChart S_L S_R pole = pole := by rw [← hSL_fin]; exact hU'.1.1.2.2
    have hq_pole : q = pole := hU'.1.1.2.1 (subset_closure hqH) N17_2Chart.pole_mem (hfq.trans hfp.symm)
    rw [hq_pole] at hqH
    obtain ⟨z, -, hz⟩ := hqH; exact OnePoint.coe_ne_infty z hz
  have hU_eq : U' = U_bet := isBetween_region_unique hU' hBet hU'_np hU_np
  have hU'_half : U' ⊆ half := hU_eq ▸ hU_half
  let W_set : Set ℂ := {z | pt z ∈ U'}
  have hW_open : IsOpen W_set := OnePoint.continuous_coe.isOpen_preimage U' hU'.1.1.1.1.2.1.1
  let W : Window := ⟨W_set, hW_open⟩
  have hW_sub : points W ⊆ QuantumZipper.H := fun z hz => N17_2Chart.mem_half.1 (hU'_half hz)
  have hW_sph : onSphere W = U' := by
    ext p; constructor
    · rintro ⟨z, hz, rfl⟩; exact hz
    · intro hp
      obtain ⟨z, -, rfl⟩ := hU'_half hp
      exact ⟨z, hp, rfl⟩
  exact ⟨W, hW_sub, hW_sph.symm ▸ hU'⟩

end IGBlueprint.Lib.N9_3Between