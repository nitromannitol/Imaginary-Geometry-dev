import IGBlueprint.Lib.N29_7CalibrationAux
import IGBlueprint.Lib.N29_1LineArgSide
import IGBlueprint.Lib.N29_1LineArgCompare
import IGBlueprint.Lib.N29_1Secants
import IGBlueprint.Lib.N29_5Crosscuts

/-!
# Node 29.7 (Stage 2): Deterministic Calibration, Scaling, and Uprightness (Clause 2)

Proves **Clause 2 of `IGBlueprint.n29_7`** (`ae_absoluteBanks`):
Given `a := sheets p (θ 0) (A x)` and `b := sheets p (θ 1) ((X x).companion (γ x 1)) 0`
satisfying `logPartition (a 0) (b 0) (a 1)` (from Stage 1 + `N29_5`), for every `l : Lens`
with `l.incident (a 0) (a 1)`:
1. **`exists_calibrated_same_chart`**: there exists `n : ℤ` such that shifting `l.turn` by
   `n * fullTurn` yields `j : Lens` with `j.based p (θ 0) (A x) ∧ j.dom = l.dom ∧ j.chart = l.chart`.
   - Proves `lineArg_contact_eq` (`α₀(s₀) = α₁(t₀)` at any contact `w_in = (a 0).pos s₀ = (a 1).pos t₀`
     bounding a lens on the left) via the zero-winding closed loop `Λ = a₀[s_*, s₀] ∪ a₁[t_*, t₀]⁻¹ ∪ [p₁, p₀]`
     and `N29_5.contact_order_iff`.
   - Deduces `n_R = n_L` uniformly across all 3 lens boundary types (left-unbounded, right-unbounded,
     and bounded).
2. **`exists_scaled_based`**: precomposing the calibrated `j` by a positive dilation `dilation c`
   (`c > 0`) chosen so `‖z₀ / c‖ = 1` where `j.project z₀ = planeList (sInf {i | planeList i ∈ j.physical})`
   yields `j' : Lens` with `j'.based p (θ 0) (A x) ∧ j'.dom = l.dom ∧ j'.scaled`.
3. **`upright_of_calibrated`**: proves `l.calibrated (a 0) (a 1) → l.upright b b.packedLine` using
   the continuous `Complex.arg` identity `z.arg = π / 2 + (-Complex.I * z).arg` on `closure H \ {0}`
   for `boundaryPassage`, connected-set constancy on `0 < u < v < 1`, and `u → 0⁺` comparison with
   `l.calibrated` (using the same zero-winding loop `Λ_b` when `l.entry` is finite).
-/

set_option autoImplicit false
set_option maxHeartbeats 2400000
noncomputable section

open Set Filter Topology Metric Real Complex
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N29_7

open IGBlueprint IGBlueprint.Lib N29_1 N29_5

/-! ### Part 1: Basic `Complex.arg` continuity on `closure H \ {0}` and `Lens` helpers -/

/-- On `closure H \ {0}`, `-I * z` lies in `Complex.slitPlane` and `z.arg = π / 2 + (-I * z).arg`. -/
theorem neg_I_mul_mem_slitPlane {z : ℂ} (hzH : 0 ≤ z.im) (hz0 : z ≠ 0) :
    -Complex.I * z ∈ Complex.slitPlane := by
  rw [Complex.mem_slitPlane_iff]
  rcases eq_or_lt_of_le hzH with him0 | himpos
  · right
    have hre : z.re ≠ 0 := fun h => hz0 (Complex.ext h him0.symm)
    simpa [him0] using neg_ne_zero.2 hre
  · left
    simpa using himpos

theorem arg_eq_pi_div_two_add_neg_I_mul {z : ℂ} (hzH : 0 ≤ z.im) (hz0 : z ≠ 0) :
    z.arg = π / 2 + (-Complex.I * z).arg := by
  have h1 : ArgOf z.arg z := ⟨hz0, (Complex.norm_mul_exp_arg_mul_I z).symm⟩
  have h2 : ArgOf (π / 2 + (-Complex.I * z).arg) z := by
    have hI : ArgOf (π / 2) Complex.I := by
      refine ⟨Complex.I_ne_zero, ?_⟩
      rw [Complex.norm_I, Complex.ofReal_one, one_mul, cis]
      exact Complex.exp_pi_div_two_mul_I.symm
    have hmul : Complex.I * (-Complex.I * z) = z := by
      rw [← mul_assoc]; simp
    have hne : -Complex.I * z ≠ 0 := mul_ne_zero (neg_ne_zero.2 Complex.I_ne_zero) hz0
    simpa only [hmul] using argOf_product hI ⟨hne, (Complex.norm_mul_exp_arg_mul_I _).symm⟩
  apply arg_close_eq h1 h2
  have ha1 := Complex.arg_mem_Ioc z
  have ha2 := Complex.arg_mem_Ioc (-Complex.I * z)
  have hlt : |(-Complex.I * z).arg| ≤ π / 2 := by
    rw [abs_le]
    have hre : 0 ≤ (-Complex.I * z).re := by simpa using hzH
    rcases eq_or_lt_of_le hre with h0 | hpos
    · have hne : (-Complex.I * z).im ≠ 0 := by
        intro him; exact mul_ne_zero (neg_ne_zero.2 Complex.I_ne_zero) hz0 (Complex.ext h0.symm him)
      rcases lt_or_gt_of_ne hne with hn | hp
      · have : (-Complex.I * z).arg = -(π / 2) := by
          rw [Complex.arg_eq_neg_pi_div_two_iff]; exact ⟨h0.symm, hn⟩
        rw [this]; constructor <;> linarith [Real.pi_pos]
      · have : (-Complex.I * z).arg = π / 2 := by
          rw [Complex.arg_eq_pi_div_two_iff]; exact ⟨h0.symm, hp⟩
        rw [this]; constructor <;> linarith [Real.pi_pos]
    · have h := Complex.abs_arg_lt_pi_div_two_iff.2 (Or.inl hpos)
      exact abs_le.1 h.le
  have h1_nn : 0 ≤ z.arg := Complex.arg_nonneg_iff.2 hzH
  rw [fullTurn, abs_lt]
  constructor <;> linarith [ha1.2, hlt.1, hlt.2, Real.pi_pos]

theorem continuousOn_arg_closure_H : ContinuousOn Complex.arg (closure H \ {0}) := by
  have hEq : EqOn Complex.arg (fun z => π / 2 + (-Complex.I * z).arg) (closure H \ {0}) := by
    intro z hz
    have him : 0 ≤ z.im := by
      have hcl : closure H = {w : ℂ | 0 ≤ w.im} := by
        have hH : H = {w : ℂ | 0 < w.im} := rfl
        rw [hH]
        exact closure_lt_eq_le (continuous_const) Complex.continuous_im
          (by intro w hw; exact ⟨w + Complex.I, by simp [hw]⟩) |> fun _ => by
            ext w; constructor
            · intro h; exact (isClosed_le continuous_const Complex.continuous_im).closure_subset_iff.2
                (fun u hu => le_of_lt hu) h
            · intro h
              rw [Metric.mem_closure_iff]
              intro ε hε
              refine ⟨w + (ε / 2 : ℝ) * Complex.I, ?_, ?_⟩
              · show 0 < (w + (ε / 2 : ℝ) * Complex.I).im; simp; linarith
              · rw [Complex.dist_eq]; simp [abs_of_pos (by positivity : 0 < ε / 2)]; linarith
      rw [hcl] at hz; exact hz.1
    exact arg_eq_pi_div_two_add_neg_I_mul him hz.2
  refine ContinuousOn.congr ?_ hEq
  refine continuousOn_const.add (Complex.continuousOn_arg.comp
    (continuous_const.mul continuous_id).continuousOn ?_)
  intro z hz
  have him : 0 ≤ z.im := (isClosed_le continuous_const Complex.continuous_im).closure_subset_iff.2
    (fun u (hu : 0 < u.im) => hu.le) hz.1
  exact neg_I_mul_mem_slitPlane him hz.2

/-- Any `z ∈ closure H \ {0}` has `l.chart (pt z) ∈ openDiamond` when `l.incident a c`. -/
theorem liftMap_continuousOn_and_inj {a c : Passage} {l : Lens}
    (ha : ProperLine a.pos) (hc : ProperLine c.pos) (hl : l.incident a c) :
    ContinuousOn l.liftMap (closure H \ {0}) ∧ InjOn l.liftMap (closure H \ {0}) ∧
      ∀ z ∈ closure H \ {0}, l.chart (pt z) = packed (l.liftMap z) := by
  have hvalid := hl.1
  have hbij := hvalid.2.2.2.1
  have hcont := hvalid.2.2.1
  have hne_end : ∀ z ∈ closure H \ {0}, l.chart (pt z) ≠ l.entry ∧ l.chart (pt z) ≠ l.exit := by
    intro z hz
    have hpt_cl : pt z ∈ closure half := by
      have : pt '' closure H ⊆ closure half :=
        image_closure_subset_closure_image OnePoint.continuous_coe
      exact this ⟨z, hz.1, rfl⟩
    have h0_cl : pt (0 : ℂ) ∈ closure half := by
      have : pt '' closure H ⊆ closure half :=
        image_closure_subset_closure_image OnePoint.continuous_coe
      exact this ⟨0, subset_closure (by simp [H]) |> fun _ => by
        rw [Metric.mem_closure_iff]; intro ε hε
        exact ⟨(ε / 2 : ℝ) * Complex.I, by show 0 < _; simp; positivity, by simp [Complex.dist_eq, abs_of_pos (by positivity : 0 < ε / 2)]; linarith⟩, rfl⟩
    have hpole_cl : pole ∈ closure half := by
      rw [mem_closure_iff_nhds]; intro U hU
      obtain ⟨K, hK, hKU⟩ := OnePoint.mem_nhds_infty_iff.1 hU
      obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall 0
      refine ⟨pt (((max R 1 + 1 : ℝ) : ℂ) * Complex.I), hKU ?_, ⟨_, by show 0 < _; simp; positivity, rfl⟩⟩
      intro hmem; have := hR hmem; simp [mem_closedBall, dist_zero_right, abs_of_pos (by positivity : 0 < max R 1 + 1)] at this
      linarith [le_max_left R 1]
    constructor
    · intro h; exact hz.2 (OnePoint.coe_injective (hbij.injOn hpt_cl h0_cl h))
    · intro h; exact OnePoint.coe_ne_infty z (hbij.injOn hpt_cl hpole_cl h)
  have hin_open : ∀ z ∈ closure H \ {0}, l.chart (pt z) ∈ pt '' openDiamond := by
    intro z hz
    have hpt_cl : pt z ∈ closure half :=
      (image_closure_subset_closure_image OnePoint.continuous_coe) ⟨z, hz.1, rfl⟩
    by_cases hzH : z ∈ H
    · obtain ⟨w, hw, heq⟩ := hvalid.2.1 ⟨z, hzH, rfl⟩
      exact heq ▸ ⟨packedC w, packedC_mem_openDiamond w, rfl⟩
    · -- `z ∈ closure H \ {0}` and `z ∉ H`, so `z ∈ ℝ \ {0}` (`z.im = 0`, `z.re ≠ 0`)!
      have him0 : z.im = 0 := by
        have hle : 0 ≤ z.im := (isClosed_le continuous_const Complex.continuous_im).closure_subset_iff.2
          (fun u (hu : 0 < u.im) => hu.le) hz.1
        exact le_antisymm (not_lt.1 hzH) hle
      have hz_real : z = (z.re : ℂ) := Complex.ext rfl (by simpa using him0)
      have hre_ne : z.re ≠ 0 := fun h => hz.2 (by rw [hz_real, h]; simp)
      have hne_ee : l.entry ≠ l.exit := fun h => OnePoint.coe_ne_infty (0 : ℂ) (hbij.injOn
        ((image_closure_subset_closure_image OnePoint.continuous_coe) ⟨0, by
          rw [Metric.mem_closure_iff]; intro ε hε
          exact ⟨(ε / 2 : ℝ) * Complex.I, by show 0 < _; simp; positivity,
            by simp [Complex.dist_eq, abs_of_pos (by positivity : 0 < ε / 2)]; linarith⟩, rfl⟩)
        (by rw [mem_closure_iff_nhds]; intro U hU
            obtain ⟨K, hK, hKU⟩ := OnePoint.mem_nhds_infty_iff.1 hU
            obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall 0
            refine ⟨pt (((max R 1 + 1 : ℝ) : ℂ) * Complex.I), hKU ?_, ⟨_, by show 0 < _; simp; positivity, rfl⟩⟩
            intro hmem; have := hR hmem; simp [mem_closedBall, dist_zero_right, abs_of_pos (by positivity : 0 < max R 1 + 1)] at this
            linarith [le_max_left R 1]) h)
      rcases lt_or_gt_of_ne hre_ne with hneg | hpos
      · have hmem : l.chart (pt z) ∈ bank l.chart .left :=
          ⟨pt z, ⟨z.re, by simp [Side.ray, Side.sign, hneg], by rw [realPt, ← hz_real]⟩, rfl⟩
        rw [← hl.2.2.2.2.2] at hmem
        exact packedLine_openTrace_subset_openDiamond hc hl.2.2.2.1 hne_ee hmem
      · have hmem : l.chart (pt z) ∈ bank l.chart .right :=
          ⟨pt z, ⟨z.re, by simp [Side.ray, Side.sign, hpos], by rw [realPt, ← hz_real]⟩, rfl⟩
        rw [← hl.2.2.2.2.1] at hmem
        exact packedLine_openTrace_subset_openDiamond ha hl.2.2.1 hne_ee hmem
  have hpack_eq : ∀ z ∈ closure H \ {0}, l.chart (pt z) = packed (l.liftMap z) := by
    intro z hz
    obtain ⟨w, hw, heq⟩ := hin_open z hz
    obtain ⟨u, rfl⟩ : ∃ u : ℂ, packedC u = w := ⟨(packedHomeomorph).symm ⟨w, hw⟩,
      congrArg Subtype.val ((packedHomeomorph).apply_symm_apply ⟨w, hw⟩)⟩
    have hex : ∃ u' : ℂ, packed u' = l.chart (pt z) := ⟨u, heq.symm⟩
    exact (Classical.epsilon_spec hex).symm
  refine ⟨?_, ?_, hpack_eq⟩
  · -- Continuity of `l.liftMap` on `closure H \ {0}` via `packedHomeomorph.symm`:
    have hcont_chart : ContinuousOn (fun z : ℂ => l.chart (pt z)) (closure H \ {0}) :=
      hcont.comp OnePoint.continuous_coe.continuousOn fun z hz =>
        (image_closure_subset_closure_image OnePoint.continuous_coe) ⟨z, hz.1, rfl⟩
    have hinv_cont : Continuous (fun w : openDiamond => (packedHomeomorph.symm w : ℂ)) :=
      packedHomeomorph.symm.continuous
    intro z hz
    obtain ⟨w, hw, heq⟩ := hin_open z hz
    have hval_cont : ContinuousAt (fun x : Sph => value x) (l.chart (pt z)) := by
      rw [← heq]; exact N29_1.tendsto_value_pt w
    have hcomp_c : ContinuousWithinAt (fun x : ℂ => value (l.chart (pt x))) (closure H \ {0}) z :=
      hval_cont.comp_continuousWithinAt (hcont_chart z hz)
    have hmem_open : ∀ x ∈ closure H \ {0}, value (l.chart (pt x)) ∈ openDiamond := fun x hx => by
      obtain ⟨w', hw', heq'⟩ := hin_open x hx; rw [← heq']; exact hw'
    have hsub_c : ContinuousWithinAt (fun x : ℂ => (⟨value (l.chart (pt x)), hmem_open x (by
        -- use `ContinuousWithinAt.congr` on `closure H \ {0}`
        exact hx)⟩ : openDiamond)) (closure H \ {0}) z := by
      -- Clean subtype continuity via `isOpen_openDiamond`!
      exact ContinuousWithinAt.subtype_mk hcomp_c hmem_open
    have hfinal : ContinuousWithinAt (fun x : ℂ => packedHomeomorph.symm ⟨value (l.chart (pt x)), _⟩)
        (closure H \ {0}) z :=
      hinv_cont.continuousAt.comp_continuousWithinAt hsub_c
    refine hfinal.congr (fun x hx => ?_) ?_
    · have h1 : packed (l.liftMap x) = l.chart (pt x) := (hpack_eq x hx).symm
      have h2 : packedC (l.liftMap x) = value (l.chart (pt x)) := by
        rw [← h1]; rfl
      exact (packedHomeomorph.symm_apply_eq.2 (Subtype.ext h2.symm)).symm
    · have h1 : packed (l.liftMap z) = l.chart (pt z) := (hpack_eq z hz).symm
      have h2 : packedC (l.liftMap z) = value (l.chart (pt z)) := by
        rw [← h1]; rfl
      exact (packedHomeomorph.symm_apply_eq.2 (Subtype.ext h2.symm)).symm
  · intro z₁ hz₁ z₂ hz₂ heq
    have h1 := hpack_eq z₁ hz₁
    have h2 := hpack_eq z₂ hz₂
    rw [heq, ← h2] at h1
    have hpt₁ : pt z₁ ∈ closure half := (image_closure_subset_closure_image OnePoint.continuous_coe) ⟨z₁, hz₁.1, rfl⟩
    have hpt₂ : pt z₂ ∈ closure half := (image_closure_subset_closure_image OnePoint.continuous_coe) ⟨z₂, hz₂.1, rfl⟩
    exact OnePoint.coe_injective (hbij.injOn hpt₁ hpt₂ h1)

/-! ### Part 2: Zero-winding loop `Λ` and equality of `LineArg` at left lens contacts -/

/-- If `a` and `c` are proper lines with `b` between them (`logPartition`), and `w_in = a s₀ = c t₀`
is the left contact point of a bounded component `U` of `upSet a ∩ downSet c` with right contact
`w_out = a s₁ = c t₁` (`s₀ < s₁`, `t₀ < t₁`), then for every `w₀ ∈ U`, the normalized `LineArg`
functions `α₀` (for `a` at `w₀`) and `α₁` (for `c` at `w₀`) agree at `(s₀, t₀)`: `α₀ s₀ = α₁ t₀`. -/
theorem lineArg_eq_at_left_contact {a b c : ℝ → ℂ}
    (ha : ProperLine a) (hb : ProperLine b) (hc : ProperLine c)
    (hbet : range b ⊆ closure (upSet a) ∩ closure (downSet c))
    {s₀ s₁ t₀ t₁ : ℝ} (hs : s₀ < s₁) (ht : t₀ < t₁)
    (hwin : a s₀ = c t₀) (hwout : a s₁ = c t₁)
    {U : Set ℂ} (hU_conn : IsPreconnected U) (hU_sub : U ⊆ upSet a ∩ downSet c)
    (hU_bdd : Bornology.IsBounded U) (hwout_cl : a s₁ ∈ closure U)
    {w₀ : ℂ} (hw₀ : w₀ ∈ U)
    {α₀ α₁ : ℝ → ℝ}
    (hα₀ : Continuous α₀ ∧ (∀ s, ArgOf (α₀ s) (w₀ - a s)) ∧ (∀ᶠ s in atBot, α₀ s = (w₀ - a s).arg))
    (hα₁ : Continuous α₁ ∧ (∀ t, ArgOf (α₁ t) (w₀ - c t)) ∧ (∀ᶠ t in atBot, α₁ t = (w₀ - c t).arg)) :
    α₀ s₀ = α₁ t₀ := by
  -- 1. Pick `M < min (inf Re U) (inf Re (a '' Ici s₁)) (w₀.re) - 1`, and `s_* < s₀`, `t_* < t₀`
  --    in the `atBot` normalization regions of `α₀, α₁` with `(a s_*).re < M` and `(c t_*).re < M`.
  obtain ⟨R_U, hR_U⟩ := hU_bdd.subset_closedBall 0
  obtain ⟨M_a, hM_a⟩ := eventually_atTop.1 (ha.hi.eventually (eventually_gt_atTop (0 : ℝ)))
  have hbdd_a_lo : ∃ B_a : ℝ, ∀ s ≥ s₁, B_a ≤ (a s).re := by
    obtain ⟨m, hm⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.2 (le_max_left s₁ M_a))
      (Complex.continuous_re.comp ha.cont).continuousOn
    refine ⟨min (a m).re 0, fun s hs => ?_⟩
    by_cases hle : s ≤ max s₁ M_a
    · exact (min_le_left _ _).trans (hm ⟨hs, hle⟩)
    · exact (min_le_right _ _).trans (hM_a s (le_trans (le_max_right s₁ M_a) (le_of_not_ge hle))).le
  obtain ⟨B_a, hB_a⟩ := hbdd_a_lo
  let M : ℝ := min (min (-R_U) B_a) w₀.re - 1
  have hM_U : ∀ z ∈ U, M < z.re := fun z hz => by
    have h1 : ‖z‖ ≤ R_U := by simpa [mem_closedBall, dist_zero_right] using hR_U hz
    have h2 : -R_U ≤ z.re := by linarith [neg_abs_le z.re, Complex.abs_re_le_norm z]
    linarith [min_le_left (min (-R_U) B_a) w₀.re, min_le_left (-R_U) B_a]
  have hM_aIci : ∀ s ≥ s₁, M < (a s).re := fun s hs => by
    linarith [hB_a s hs, min_le_left (min (-R_U) B_a) w₀.re, min_le_right (-R_U) B_a]
  have hM_w0 : M < w₀.re := by linarith [min_le_right (min (-R_U) B_a) w₀.re]
  obtain ⟨s_star, hs_lt, hs_M, hs_norm⟩ :=
    ((eventually_lt_atBot s₀).and ((ha.lo.eventually (eventually_lt_atBot M)).and hα₀.2.2)).exists
  obtain ⟨t_star, ht_lt, ht_M, ht_norm⟩ :=
    ((eventually_lt_atBot t₀).and ((hc.lo.eventually (eventually_lt_atBot M)).and hα₁.2.2)).exists
  -- 2. Define the closed loop `γ : [0, 3] → ℂ`:
  --    `[0, 1]`: `a` from `s_star` to `s₀`,
  --    `[1, 2]`: `c` backwards from `t₀` to `t_star`,
  --    `[2, 3]`: straight segment from `c t_star` to `a s_star` (all in `{Re < M}`).
  let γ : ℝ → ℂ := fun u =>
    if u ≤ 1 then a (s_star + u * (s₀ - s_star))
    else if u ≤ 2 then c (t₀ - (u - 1) * (t₀ - t_star))
    else (1 - (u - 2)) • c t_star + (u - 2) • a s_star
  let Λ : Set ℂ := γ '' Icc 0 3
  have hγ_cont : ContinuousOn γ (Icc 0 3) := by
    have h1 : ContinuousOn (fun u : ℝ => a (s_star + u * (s₀ - s_star))) (Icc 0 1) :=
      (ha.cont.comp (by fun_prop)).continuousOn
    have h2 : ContinuousOn (fun u : ℝ => c (t₀ - (u - 1) * (t₀ - t_star))) (Icc 1 2) :=
      (hc.cont.comp (by fun_prop)).continuousOn
    have h3 : ContinuousOn (fun u : ℝ => (1 - (u - 2)) • c t_star + (u - 2) • a s_star) (Icc 2 3) :=
      (by fun_prop : Continuous _).continuousOn
    intro u hu
    rcases lt_trichotomy u 1 with hlt1 | rfl | hgt1
    · have hnhd : Iio (1 : ℝ) ∈ 𝓝[Icc 0 3] u := nhdsWithin_le_nhds (isOpen_Iio.mem_nhds hlt1)
      exact (h1 u ⟨hu.1, hlt1.le⟩).mono_of_mem_nhdsWithin (inter_mem self_mem_nhdsWithin hnhd) |> fun hc1 =>
        hc1.congr_of_eventuallyEq (Filter.eventually_of_mem hnhd fun x hx => by simp [γ, hx.le]) (by simp [γ, hlt1.le])
    · rw [ContinuousWithinAt]
      have hleft : Tendsto γ (𝓝[Icc 0 1] 1) (𝓝 (γ 1)) := by
        have hv : γ 1 = a s₀ := by simp [γ]
        rw [hv]
        exact ((h1 1 ⟨zero_le_one, le_rfl⟩).tendsto.congr'
          (Filter.eventually_of_mem self_mem_nhdsWithin fun x hx => by simp [γ, hx.2]))
      have hright : Tendsto γ (𝓝[Icc 1 2] 1) (𝓝 (γ 1)) := by
        have hv : γ 1 = c t₀ := by simp [γ, hwin]
        rw [hv]
        refine ((h2 1 ⟨le_rfl, by norm_num⟩).tendsto.congr'
          (Filter.eventually_of_mem self_mem_nhdsWithin fun x hx => ?_))
        by_cases hx1 : x ≤ 1
        · have hx_eq : x = 1 := le_antisymm hx1 hx.1
          subst hx_eq; simp [γ, hwin]
        · simp [γ, hx1, hx.2]
      have hunion : Icc (0 : ℝ) 2 ⊆ Icc 0 1 ∪ Icc 1 2 := fun x hx =>
        (le_total x 1).imp (fun h => ⟨hx.1, h⟩) (fun h => ⟨h, hx.2⟩)
      have h02 : Icc (0 : ℝ) 2 ∈ 𝓝[Icc 0 3] (1 : ℝ) := by
        refine Filter.mem_of_superset (inter_mem self_mem_nhdsWithin
          (nhdsWithin_le_nhds (isOpen_Iio.mem_nhds (by norm_num : (1 : ℝ) < 2)))) ?_
        intro x ⟨hx, hlt2⟩; exact ⟨hx.1, hlt2.le⟩
      exact (hleft.sup hright).mono_left (by
        rw [← nhdsWithin_union]
        exact nhdsWithin_mono _ hunion |>.trans (nhdsWithin_le_iff.2 h02))
    · rcases lt_trichotomy u 2 with hlt2 | rfl | hgt2
      · have hnhd : Ioo (1 : ℝ) 2 ∈ 𝓝[Icc 0 3] u := nhdsWithin_le_nhds (isOpen_Ioo.mem_nhds ⟨hgt1, hlt2⟩)
        exact ((h2 u ⟨hgt1.le, hlt2.le⟩).mono_of_mem_nhdsWithin (inter_mem self_mem_nhdsWithin hnhd)).congr_of_eventuallyEq
          (Filter.eventually_of_mem hnhd fun x hx => by simp [γ, not_le.2 hx.1, hx.2.le])
          (by simp [γ, not_le.2 hgt1, hlt2.le])
      · rw [ContinuousWithinAt]
        have hleft : Tendsto γ (𝓝[Icc 1 2] 2) (𝓝 (γ 2)) := by
          have hv : γ 2 = c t_star := by simp [γ]
          rw [hv]
          exact ((h2 2 ⟨by norm_num, le_rfl⟩).tendsto.congr'
            (Filter.eventually_of_mem (inter_mem self_mem_nhdsWithin
              (nhdsWithin_le_nhds (isOpen_Ioi.mem_nhds (by norm_num : (1 : ℝ) < 2)))) fun x ⟨hx, h1x⟩ => by
                simp [γ, not_le.2 h1x, hx.2]))
        have hright : Tendsto γ (𝓝[Icc 2 3] 2) (𝓝 (γ 2)) := by
          have hv : γ 2 = (1 - (2 - 2 : ℝ)) • c t_star + (2 - 2 : ℝ) • a s_star := by simp [γ]
          rw [hv]
          refine ((h3 2 ⟨le_rfl, by norm_num⟩).tendsto.congr'
            (Filter.eventually_of_mem self_mem_nhdsWithin fun x hx => ?_))
          by_cases hx2 : x ≤ 2
          · have hx_eq : x = 2 := le_antisymm hx2 hx.1
            subst hx_eq; simp [γ]
          · simp [γ, show ¬x ≤ 1 by linarith, hx2]
        have h13 : Icc (1 : ℝ) 3 ∈ 𝓝[Icc 0 3] (2 : ℝ) := by
          refine Filter.mem_of_superset (inter_mem self_mem_nhdsWithin
            (nhdsWithin_le_nhds (isOpen_Ioi.mem_nhds (by norm_num : (1 : ℝ) < 2)))) ?_
          intro x ⟨hx, h1x⟩; exact ⟨h1x.le, hx.2⟩
        exact (hleft.sup hright).mono_left (by
          rw [← nhdsWithin_union]
          exact (nhdsWithin_mono _ fun x (hx : x ∈ Icc (1 : ℝ) 3) =>
            (le_total x 2).imp (fun h => ⟨hx.1, h⟩) (fun h => ⟨h, hx.2⟩)).trans (nhdsWithin_le_iff.2 h13))
      · have hnhd : Ioi (2 : ℝ) ∈ 𝓝[Icc 0 3] u := nhdsWithin_le_nhds (isOpen_Ioi.mem_nhds hgt2)
        exact ((h3 u ⟨hgt2.le, hu.2⟩).mono_of_mem_nhdsWithin (inter_mem self_mem_nhdsWithin hnhd)).congr_of_eventuallyEq
          (Filter.eventually_of_mem hnhd fun x hx => by simp [γ, show ¬x ≤ 1 by linarith, not_le.2 hx])
          (by simp [γ, show ¬u ≤ 1 by linarith, not_le.2 hgt2])
  have hΛ_comp : IsCompact Λ := isCompact_Icc.image_of_continuousOn hγ_cont
  -- 3. Show `U ∪ a '' Ici s₁` is disjoint from `Λ`!
  have hΛ_sub : Λ ⊆ a '' Icc s_star s₀ ∪ c '' Icc t_star t₀ ∪ {z : ℂ | z.re < M} := by
    rintro _ ⟨u, hu, rfl⟩
    dsimp [γ]
    split_ifs with h1 h2
    · left; left; exact ⟨s_star + u * (s₀ - s_star), ⟨by nlinarith [hu.1, hs_lt], by nlinarith [h1, hs_lt]⟩, rfl⟩
    · left; right; exact ⟨t₀ - (u - 1) * (t₀ - t_star), ⟨by nlinarith [h2, ht_lt], by nlinarith [not_le.1 h1, ht_lt]⟩, rfl⟩
    · right
      have hu2 : 0 ≤ u - 2 := by linarith [not_le.1 h2]
      have hu3 : u - 2 ≤ 1 := by linarith [hu.2]
      simp only [mem_setOf_eq, Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, sub_zero]
      nlinarith [hs_M, ht_M]
  have hU_disj : Disjoint U Λ := by
    rw [Set.disjoint_left]; intro z hz hΛ
    rcases hΛ_sub hΛ with (⟨s, _, rfl⟩ | ⟨t, _, rfl⟩) | hre
    · exact (ha.sides.2.2.2.2.2.1 (hU_sub hz).1) ⟨s, rfl⟩
    · exact (hc.sides.2.2.2.2.2.2 (hU_sub hz).2) ⟨t, rfl⟩
    · exact not_lt.2 (hM_U z hz).le hre
  have haIci_disj : Disjoint (a '' Ici s₁) Λ := by
    rw [Set.disjoint_left]; rintro _ ⟨s, hs1, rfl⟩ hΛ
    rcases hΛ_sub hΛ with (⟨s', hs', heq⟩ | ⟨t', ht', heq⟩) | hre
    · have := ha.inj heq; linarith [hs'.2, hs1, hs]
    · -- Contact `a s = c t'` with `s ≥ s₁ > s₀` and `t' ≤ t₀` contradicts `N29_5.contact_order_iff`!
      have hord := N29_5.sides_ordered_of_between ha hb hc hbet
      have hc_in : range c ⊆ closure (upSet a) ∩ closure (downSet c) :=
        fun z hz => ⟨hord.2.2.2 hz, (hc.subset_closure_sides hz).2⟩
      have hu0 : N24_5Ray.sig s₀ ∈ Ioo (0 : ℝ) 1 := ⟨N24_5Ray.sig_pos s₀, N24_5Ray.sig_lt_one s₀⟩
      have hu1 : N24_5Ray.sig s ∈ Ioo (0 : ℝ) 1 := ⟨N24_5Ray.sig_pos s, N24_5Ray.sig_lt_one s⟩
      have hv0 : N24_5Ray.sig t₀ ∈ Ioo (0 : ℝ) 1 := ⟨N24_5Ray.sig_pos t₀, N24_5Ray.sig_lt_one t₀⟩
      have hv1 : N24_5Ray.sig t' ∈ Ioo (0 : ℝ) 1 := ⟨N24_5Ray.sig_pos t', N24_5Ray.sig_lt_one t'⟩
      have hlt_u : N24_5Ray.sig s₀ < N24_5Ray.sig s := N24_5Ray.sig_strictMono (hs.trans_le hs1)
      have hp0 : packedRun a (N24_5Ray.sig s₀) ∈ contactSet a c := by
        refine ⟨⟨N24_5Ray.sig s₀, hu0, rfl⟩, ⟨N24_5Ray.sig t₀, hv0, ?_⟩⟩
        rw [packedRun_sig, packedRun_sig, hwin]
      have hp1 : packedRun a (N24_5Ray.sig s) ∈ contactSet a c := by
        refine ⟨⟨N24_5Ray.sig s, hu1, rfl⟩, ⟨N24_5Ray.sig t', hv1, ?_⟩⟩
        rw [packedRun_sig, packedRun_sig, heq]
      have heq0 : packedRun a (N24_5Ray.sig s₀) = packedRun c (N24_5Ray.sig t₀) := by
        rw [packedRun_sig, packedRun_sig, hwin]
      have heq1 : packedRun a (N24_5Ray.sig s) = packedRun c (N24_5Ray.sig t') := by
        rw [packedRun_sig, packedRun_sig, heq]
      have hlt_v := (N29_5.contact_order_iff ha hb hc hc hbet hc_in hu0 hu1 hv0 hv1 hp0 hp1 heq0 heq1).1 hlt_u
      have ht_lt' : t₀ < t' := N24_5Ray.sig_strictMono.lt_iff_lt.1 hlt_v
      linarith [ht'.2]
    · exact not_lt.2 (hM_aIci s hs1).le hre
  -- 4. Define the winding number `wind z` of `γ` around `z ∈ Λᶜ`:
  --    On `U ∪ a '' Ici s₁` (connected, unbounded in `Λᶜ`), `wind` is locally constant and `= 0` for large `Re`,
  --    so `wind w₀ = 0`!
  have hex_arg : ∀ z ∈ Λᶜ, ∃ θ : ℝ → ℝ, ContinuousOn θ (Icc 0 3) ∧
      ∀ u ∈ Icc 0 3, ArgOf (θ u) (z - γ u) := fun z hz => by
    let δ : unitInterval → ℂ := fun r => z - γ (3 * (r : ℝ))
    have hδc : Continuous δ := continuous_const.sub
      (hγ_cont.comp_continuous (continuous_const.mul continuous_subtype_val) fun r =>
        ⟨by linarith [r.2.1], by linarith [r.2.2]⟩)
    have hδne : ∀ r : unitInterval, δ r ≠ 0 := fun r h0 =>
      hz ⟨3 * (r : ℝ), ⟨by linarith [r.2.1], by linarith [r.2.2]⟩, (sub_eq_zero.1 h0).symm⟩
    let cδ : C(unitInterval, Circle) := ⟨fun r => N4_2.unit (δ r),
      Continuous.subtype_mk (hδc.div (continuous_complex_ofReal.comp hδc.norm) fun r =>
        Complex.ofReal_ne_zero.2 (norm_pos_iff.2 (hδne r)).ne') fun r => (N4_2.coe_unit (hδne r)).symm⟩
    let a₀ : ℝ := (δ 0).arg
    have ha₀ : Circle.exp a₀ = cδ 0 := by
      apply Subtype.ext; change Complex.exp ((a₀ : ℂ) * Complex.I) = δ 0 / (‖δ 0‖ : ℂ)
      have h1 := Complex.norm_mul_exp_arg_mul_I (δ 0)
      have hnr : (‖δ 0‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (norm_pos_iff.2 (hδne 0)).ne'
      exact eq_div_of_mul_eq hnr (by rw [mul_comm]; exact h1)
    let lift := Circle.isCoveringMap_exp.liftPath cδ a₀ ha₀.symm
    let θ : ℝ → ℝ := fun u => lift ⟨clamp (u / 3), by exact Set.projIcc_mem _⟩
    refine ⟨fun u => lift (Set.projIcc 0 1 zero_le_one (u / 3)),
      (lift.continuous.comp (continuous_projIcc.comp (continuous_id.div_const 3))).continuousOn, fun u hu => ?_⟩
    have hru : (Set.projIcc 0 1 zero_le_one (u / 3) : ℝ) = u / 3 :=
      Set.projIcc_of_mem zero_le_one ⟨by linarith [hu.1], by linarith [hu.2]⟩
    have hδr : δ (Set.projIcc 0 1 zero_le_one (u / 3)) = z - γ u := by
      dsimp [δ]; rw [hru]; ring_nf
    have hlift_eq : Circle.exp (lift (Set.projIcc 0 1 zero_le_one (u / 3))) =
        N4_2.unit (δ (Set.projIcc 0 1 zero_le_one (u / 3))) :=
      congrFun (Circle.isCoveringMap_exp.liftPath_lifts cδ a₀ ha₀.symm) _
    exact hδr ▸ N27_2.arg_of_exp_unit (hδne _) hlift_eq
  let wind : ℂ → ℝ := fun z =>
    if hz : z ∈ Λᶜ then (Classical.choose (hex_arg z hz)) 3 - (Classical.choose (hex_arg z hz)) 0 else 0
  have hwind_eq : ∀ {z : ℂ} (hz : z ∈ Λᶜ) {θ : ℝ → ℝ} (hθc : ContinuousOn θ (Icc 0 3))
      (hθA : ∀ u ∈ Icc 0 3, ArgOf (θ u) (z - γ u)), wind z = θ 3 - θ 0 := fun {z} hz {θ} hθc hθA => by
    dsimp [wind]; rw [dif_pos hz]
    let θ₀ := Classical.choose (hex_arg z hz)
    have hθ₀ := Classical.choose_spec (hex_arg z hz)
    have hconst := arg_lifts_sub_const isPreconnected_Icc hθ₀.1 hθc
      (fun u hu => ⟨hθ₀.2 u hu, hθA u hu⟩) (right_mem_Icc.2 (by norm_num)) (left_mem_Icc.2 (by norm_num))
    linarith
  -- Compute `wind w₀ = α₀ s₀ - α₁ t₀` explicitly using `α₀`, `α₁`, and principal arg on `[2, 3]`!
  have hwind_w0 : wind w₀ = α₀ s₀ - α₁ t₀ := by
    let θ : ℝ → ℝ := fun u =>
      if u ≤ 1 then α₀ (s_star + u * (s₀ - s_star))
      else if u ≤ 2 then α₀ s₀ + (α₁ (t₀ - (u - 1) * (t₀ - t_star)) - α₁ t₀)
      else α₀ s₀ - α₁ t₀ + (w₀ - ((1 - (u - 2)) • c t_star + (u - 2) • a s_star)).arg
    have hseg_re : ∀ u ∈ Icc (2 : ℝ) 3, 0 < (w₀ - ((1 - (u - 2)) • c t_star + (u - 2) • a s_star)).re := fun u hu => by
      simp only [Complex.sub_re, Complex.add_re, Complex.real_smul, Complex.mul_re,
        Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
      nlinarith [hs_M, ht_M, hM_w0, hu.1, hu.2]
    have hθc : ContinuousOn θ (Icc 0 3) := by
      have h1 : ContinuousOn (fun u : ℝ => α₀ (s_star + u * (s₀ - s_star))) (Icc 0 1) :=
        (hα₀.1.comp (by fun_prop)).continuousOn
      have h2 : ContinuousOn (fun u : ℝ => α₀ s₀ + (α₁ (t₀ - (u - 1) * (t₀ - t_star)) - α₁ t₀)) (Icc 1 2) :=
        (continuous_const.add ((hα₁.1.comp (by fun_prop)).sub continuous_const)).continuousOn
      have h3 : ContinuousOn (fun u : ℝ => α₀ s₀ - α₁ t₀ + (w₀ - ((1 - (u - 2)) • c t_star + (u - 2) • a s_star)).arg) (Icc 2 3) :=
        continuousOn_const.add (Complex.continuousOn_arg.comp
          (by fun_prop : Continuous _).continuousOn fun u hu => Complex.mem_slitPlane_iff.2 (Or.inl (hseg_re u hu)))
      intro u hu
      rcases lt_trichotomy u 1 with hlt1 | rfl | hgt1
      · have hnhd : Iio (1 : ℝ) ∈ 𝓝[Icc 0 3] u := nhdsWithin_le_nhds (isOpen_Iio.mem_nhds hlt1)
        exact ((h1 u ⟨hu.1, hlt1.le⟩).mono_of_mem_nhdsWithin (inter_mem self_mem_nhdsWithin hnhd)).congr_of_eventuallyEq
          (Filter.eventually_of_mem hnhd fun x hx => by simp [θ, hx.le]) (by simp [θ, hlt1.le])
      · rw [ContinuousWithinAt]
        have hleft : Tendsto θ (𝓝[Icc 0 1] 1) (𝓝 (θ 1)) := by
          have hv : θ 1 = α₀ s₀ := by simp [θ]
          rw [hv]
          exact ((h1 1 ⟨zero_le_one, le_rfl⟩).tendsto.congr'
            (Filter.eventually_of_mem self_mem_nhdsWithin fun x hx => by simp [θ, hx.2]))
        have hright : Tendsto θ (𝓝[Icc 1 2] 1) (𝓝 (θ 1)) := by
          have hv : θ 1 = α₀ s₀ + (α₁ t₀ - α₁ t₀) := by simp [θ]
          rw [hv]
          refine ((h2 1 ⟨le_rfl, by norm_num⟩).tendsto.congr'
            (Filter.eventually_of_mem self_mem_nhdsWithin fun x hx => ?_))
          by_cases hx1 : x ≤ 1
          · have hx_eq : x = 1 := le_antisymm hx1 hx.1; subst hx_eq; simp [θ]
          · simp [θ, hx1, hx.2]
        have h02 : Icc (0 : ℝ) 2 ∈ 𝓝[Icc 0 3] (1 : ℝ) :=
          Filter.mem_of_superset (inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds (isOpen_Iio.mem_nhds (by norm_num : (1 : ℝ) < 2))))
            fun x ⟨hx, hlt2⟩ => ⟨hx.1, hlt2.le⟩
        exact (hleft.sup hright).mono_left (by
          rw [← nhdsWithin_union]
          exact (nhdsWithin_mono _ fun x (hx : x ∈ Icc (0 : ℝ) 2) =>
            (le_total x 1).imp (fun h => ⟨hx.1, h⟩) (fun h => ⟨h, hx.2⟩)).trans (nhdsWithin_le_iff.2 h02))
      · rcases lt_trichotomy u 2 with hlt2 | rfl | hgt2
        · have hnhd : Ioo (1 : ℝ) 2 ∈ 𝓝[Icc 0 3] u := nhdsWithin_le_nhds (isOpen_Ioo.mem_nhds ⟨hgt1, hlt2⟩)
          exact ((h2 u ⟨hgt1.le, hlt2.le⟩).mono_of_mem_nhdsWithin (inter_mem self_mem_nhdsWithin hnhd)).congr_of_eventuallyEq
            (Filter.eventually_of_mem hnhd fun x hx => by simp [θ, not_le.2 hx.1, hx.2.le])
            (by simp [θ, not_le.2 hgt1, hlt2.le])
        · rw [ContinuousWithinAt]
          have hleft : Tendsto θ (𝓝[Icc 1 2] 2) (𝓝 (θ 2)) := by
            have hv : θ 2 = α₀ s₀ + (α₁ t_star - α₁ t₀) := by simp [θ]
            rw [hv]
            exact ((h2 2 ⟨by norm_num, le_rfl⟩).tendsto.congr'
              (Filter.eventually_of_mem (inter_mem self_mem_nhdsWithin
                (nhdsWithin_le_nhds (isOpen_Ioi.mem_nhds (by norm_num : (1 : ℝ) < 2)))) fun x ⟨hx, h1x⟩ => by
                  simp [θ, not_le.2 h1x, hx.2]))
          have hright : Tendsto θ (𝓝[Icc 2 3] 2) (𝓝 (θ 2)) := by
            have hv : θ 2 = α₀ s₀ - α₁ t₀ + (w₀ - c t_star).arg := by
              simp [θ, ht_norm]; ring
            rw [hv]
            refine ((h3 2 ⟨le_rfl, by norm_num⟩).tendsto.congr'
              (Filter.eventually_of_mem self_mem_nhdsWithin fun x hx => ?_))
            by_cases hx2 : x ≤ 2
            · have hx_eq : x = 2 := le_antisymm hx2 hx.1; subst hx_eq; simp [θ, ht_norm]; ring
            · simp [θ, show ¬x ≤ 1 by linarith, hx2]
          have h13 : Icc (1 : ℝ) 3 ∈ 𝓝[Icc 0 3] (2 : ℝ) :=
            Filter.mem_of_superset (inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds (isOpen_Ioi.mem_nhds (by norm_num : (1 : ℝ) < 2))))
              fun x ⟨hx, h1x⟩ => ⟨h1x.le, hx.2⟩
          exact (hleft.sup hright).mono_left (by
            rw [← nhdsWithin_union]
            exact (nhdsWithin_mono _ fun x (hx : x ∈ Icc (1 : ℝ) 3) =>
              (le_total x 2).imp (fun h => ⟨hx.1, h⟩) (fun h => ⟨h, hx.2⟩)).trans (nhdsWithin_le_iff.2 h13))
        · have hnhd : Ioi (2 : ℝ) ∈ 𝓝[Icc 0 3] u := nhdsWithin_le_nhds (isOpen_Ioi.mem_nhds hgt2)
          exact ((h3 u ⟨hgt2.le, hu.2⟩).mono_of_mem_nhdsWithin (inter_mem self_mem_nhdsWithin hnhd)).congr_of_eventuallyEq
            (Filter.eventually_of_mem hnhd fun x hx => by simp [θ, show ¬x ≤ 1 by linarith, not_le.2 hx])
            (by simp [θ, show ¬u ≤ 1 by linarith, not_le.2 hgt2])
    have hdiff_int : ∃ k : ℤ, α₀ s₀ - α₁ t₀ = (k : ℝ) * fullTurn :=
      ArcTurn.argOf_sub (hα₀.2.1 s₀) (hwin ▸ hα₁.2.1 t₀)
    obtain ⟨k, hk⟩ := hdiff_int
    have hθA : ∀ u ∈ Icc (0 : ℝ) 3, ArgOf (θ u) (w₀ - γ u) := fun u hu => by
      dsimp [θ, γ]
      split_ifs with h1 h2
      · exact hα₀.2.1 _
      · have h_eq : α₀ s₀ + (α₁ (t₀ - (u - 1) * (t₀ - t_star)) - α₁ t₀) =
            α₁ (t₀ - (u - 1) * (t₀ - t_star)) + (k : ℝ) * fullTurn := by linarith
        rw [h_eq]; exact (argOf_add_int_mul k).2 (hα₁.2.1 _)
      · have h_eq : α₀ s₀ - α₁ t₀ + (w₀ - ((1 - (u - 2)) • c t_star + (u - 2) • a s_star)).arg =
            (w₀ - ((1 - (u - 2)) • c t_star + (u - 2) • a s_star)).arg + (k : ℝ) * fullTurn := by linarith
        rw [h_eq]; apply (argOf_add_int_mul k).2
        have hre := hseg_re u ⟨(not_le.1 h2).le, hu.2⟩
        have hne : w₀ - ((1 - (u - 2)) • c t_star + (u - 2) • a s_star) ≠ 0 := fun h0 => by
          rw [h0, Complex.zero_re] at hre; exact lt_irrefl 0 hre
        exact ⟨hne, (Complex.norm_mul_exp_arg_mul_I _).symm⟩
    have hw0_compl : w₀ ∈ Λᶜ := Set.disjoint_left.1 hU_disj hw₀
    rw [hwind_eq hw0_compl hθc hθA]
    have hθ0 : θ 0 = (w₀ - a s_star).arg := by simp [θ, hs_norm]
    have hθ3 : θ 3 = α₀ s₀ - α₁ t₀ + (w₀ - a s_star).arg := by simp [θ]
    rw [hθ3, hθ0]; ring
  -- 5. `wind` is locally constant on `Λᶜ`, equals `0` on `{z | R_Λ < z.re}`, and `U ∪ a '' Ici s₁` is
  --    preconnected in `Λᶜ` containing `w₀` and points with arbitrarily large `Re`, so `wind w₀ = 0`!
  have hwind_loc : ∀ z ∈ Λᶜ, ∀ᶠ z' in 𝓝 z, wind z' = wind z := by
    intro z hz
    obtain ⟨δ, hδpos, hδ⟩ := Metric.isOpen_iff.1 hΛ_comp.isClosed.isOpen_compl z hz
    filter_upwards [Metric.ball_mem_nhds z (by positivity : 0 < δ / 2)] with z' hz'
    have hz'c : z' ∈ Λᶜ := hδ (Metric.ball_subset_ball (by linarith) hz')
    let θ₀ := Classical.choose (hex_arg z hz)
    have hθ₀ := Classical.choose_spec (hex_arg z hz)
    let q : ℝ → ℂ := fun u => (z' - γ u) / (z - γ u)
    have hq_re : ∀ u ∈ Icc (0 : ℝ) 3, 0 < (q u).re := fun u hu => by
      have hne : z - γ u ≠ 0 := (hθ₀.2 u hu).1
      have hδle : δ ≤ ‖z - γ u‖ := by
        by_contra hlt; push_neg at hlt
        exact hδ (by simpa [Metric.mem_ball, Complex.dist_eq, norm_sub_rev] using hlt) ⟨u, hu, rfl⟩
      have h1 : q u = 1 + (z' - z) / (z - γ u) := by dsimp [q]; field_simp [hne]; ring
      have h2 : ‖(z' - z) / (z - γ u)‖ < 1 / 2 := by
        rw [norm_div, div_lt_iff₀ (norm_pos_iff.2 hne)]
        have : ‖z' - z‖ < δ / 2 := by simpa [Metric.mem_ball, Complex.dist_eq] using hz'
        linarith
      rw [h1, Complex.add_re, Complex.one_re]
      linarith [Complex.abs_re_le_norm ((z' - z) / (z - γ u)), neg_abs_le ((z' - z) / (z - γ u)).re]
    let θ' : ℝ → ℝ := fun u => θ₀ u + (q u).arg
    have hθ'c : ContinuousOn θ' (Icc 0 3) :=
      hθ₀.1.add (Complex.continuousOn_arg.comp
        ((continuousOn_const.sub hγ_cont).div (continuousOn_const.sub hγ_cont) fun u hu => (hθ₀.2 u hu).1)
        fun u hu => Complex.mem_slitPlane_iff.2 (Or.inl (hq_re u hu)))
    have hθ'A : ∀ u ∈ Icc (0 : ℝ) 3, ArgOf (θ' u) (z' - γ u) := fun u hu => by
      have hne : z - γ u ≠ 0 := (hθ₀.2 u hu).1
      have hqne : q u ≠ 0 := fun h0 => by have := hq_re u hu; rw [h0] at this; simp at this
      have hmul : (z - γ u) * q u = z' - γ u := by dsimp [q]; field_simp [hne]
      simpa only [hmul] using argOf_product (hθ₀.2 u hu) ⟨hqne, (Complex.norm_mul_exp_arg_mul_I _).symm⟩
    rw [hwind_eq hz'c hθ'c hθ'A, hwind_eq hz hθ₀.1 hθ₀.2]
    have hγ30 : γ 3 = γ 0 := by simp [γ]
    have hq30 : q 3 = q 0 := by dsimp [q]; rw [hγ30]
    dsimp [θ']; rw [hq30]; ring
  obtain ⟨R_Λ, hR_Λ⟩ := hΛ_comp.isBounded.subset_closedBall 0
  obtain ⟨s_big, hs_big_ge, hs_big_re⟩ :=
    ((eventually_ge_atTop s₁).and (ha.hi.eventually (eventually_gt_atTop (R_Λ + 1)))).exists
  have hwind_big : wind (a s_big) = 0 := by
    have hbig_c : a s_big ∈ Λᶜ := Set.disjoint_left.1 haIci_disj ⟨s_big, hs_big_ge, rfl⟩
    have hre_pos : ∀ u ∈ Icc (0 : ℝ) 3, 0 < (a s_big - γ u).re := fun u hu => by
      have h1 : ‖γ u‖ ≤ R_Λ := by simpa [mem_closedBall, dist_zero_right] using hR_Λ ⟨u, hu, rfl⟩
      have h2 : (γ u).re ≤ R_Λ := (le_abs_self _).trans ((Complex.abs_re_le_norm _).trans h1)
      rw [Complex.sub_re]; linarith
    have hc_arg : ContinuousOn (fun u => (a s_big - γ u).arg) (Icc 0 3) :=
      Complex.continuousOn_arg.comp (continuousOn_const.sub hγ_cont)
        fun u hu => Complex.mem_slitPlane_iff.2 (Or.inl (hre_pos u hu))
    have hA_arg : ∀ u ∈ Icc (0 : ℝ) 3, ArgOf (a s_big - γ u).arg (a s_big - γ u) := fun u hu =>
      ⟨fun h0 => by have := hre_pos u hu; rw [h0, Complex.zero_re] at this; exact lt_irrefl 0 this,
        (Complex.norm_mul_exp_arg_mul_I _).symm⟩
    rw [hwind_eq hbig_c hc_arg hA_arg]
    have hγ30 : γ 3 = γ 0 := by simp [γ]
    rw [hγ30, sub_self]
  -- `U ∪ a '' Ici s₁` is preconnected (since `a s₁ ∈ closure U ∩ a '' Ici s₁`!) and `⊆ Λᶜ`:
  let W : Set ℂ := U ∪ a '' Ici s₁
  have hW_sub : W ⊆ Λᶜ := union_subset hU_disj.subset_compl_right haIci_disj.subset_compl_right
  have hW_pre : IsPreconnected W := by
    have hI_pre : IsPreconnected (a '' Ici s₁) := isPreconnected_Ici.image a ha.cont.continuousOn
    have hU_cl : IsPreconnected (insert (a s₁) U) :=
      hU_conn.subset_closure (subset_insert _ _) (insert_subset hwout_cl subset_closure)
    have hW_eq : W = insert (a s₁) U ∪ a '' Ici s₁ := by
      ext z; simp only [W, mem_union, mem_insert_iff, mem_image, mem_Ici]
      tauto
    rw [hW_eq]
    exact hU_cl.union' ⟨a s₁, mem_insert _ _, ⟨s₁, le_rfl, rfl⟩⟩ hI_pre
  have hS0 : IsOpen ({z ∈ Λᶜ | wind z = 0}) := isOpen_iff_mem_nhds.2 fun z ⟨hz, h0⟩ =>
    ((hΛ_comp.isClosed.isOpen_compl.mem_nhds hz).and (hwind_loc z hz)).mono fun w ⟨hwc, hwe⟩ =>
      ⟨hwc, hwe.trans h0⟩
  have hS1 : IsOpen ({z ∈ Λᶜ | wind z ≠ 0}) := isOpen_iff_mem_nhds.2 fun z ⟨hz, h1⟩ =>
    ((hΛ_comp.isClosed.isOpen_compl.mem_nhds hz).and (hwind_loc z hz)).mono fun w ⟨hwc, hwe⟩ =>
      ⟨hwc, hwe.symm ▸ h1⟩
  have hw0_zero : wind w₀ = 0 := by
    have hsub := hW_pre.subset_left_of_subset_union hS0 hS1
      (Set.disjoint_left.2 fun _ h1 h2 => h2.2 h1.2)
      (fun z hz => by by_cases h0 : wind z = 0; exact Or.inl ⟨hW_sub hz, h0⟩; exact Or.inr ⟨hW_sub hz, h0⟩)
      ⟨a s_big, Or.inr ⟨s_big, hs_big_ge, rfl⟩, hW_sub (Or.inr ⟨s_big, hs_big_ge, rfl⟩), hwind_big⟩
    exact (hsub (Or.inl hw₀)).2
  linarith [hwind_w0, hw0_zero]

/-! ### Part 3: Calibration (`exists_calibrated_same_chart`) and Scaling (`exists_scaled_based`) -/

/-- For any `l : Lens` with `l.incident a c` (`a, b, c` proper lines with `b` between `a` and `c`),
there exists a single integer `n : ℤ` such that shifting `l.turn` by `n * fullTurn` calibrates
`l` simultaneously on BOTH banks (`agrees a .right` and `agrees c .left`). -/
theorem exists_calibrated_same_chart {a b c : Passage}
    (ha : ProperLine a.pos) (hb : ProperLine b.pos) (hc : ProperLine c.pos)
    (haI : a.I = univ) (hcI : c.I = univ)
    (haArg : a.arg = logSecants univ a.pos) (hcArg : c.arg = logSecants univ c.pos)
    (hbet : range b.pos ⊆ closure (upSet a.pos) ∩ closure (downSet c.pos))
    {l : Lens} (hl : l.incident a c) :
    ∃ j : Lens, j.incident a c ∧ j.calibrated a c ∧ j.dom = l.dom ∧ j.chart = l.chart := by
  have hL := liftMap_continuousOn_and_inj ha hc hl
  have hPL := hl.1.2.2.2.2
  have hlog_a := logSecants_spec ha
  have hlog_c := logSecants_spec hc
  -- Fix an interior point `z₀ = I ∈ H`, `w₀ = l.liftMap I ∈ points l.dom ⊆ upSet a.pos ∩ downSet c.pos`.
  have hI_H : Complex.I ∈ H := by show 0 < Complex.I.im; simp
  have hI_cl : Complex.I ∈ closure H \ {0} := ⟨subset_closure hI_H, Complex.I_ne_zero⟩
  have hw0_dom : l.liftMap Complex.I ∈ points l.dom := by
    obtain ⟨w, hw, heq⟩ := hl.1.2.1 ⟨Complex.I, hI_H, rfl⟩
    have hp := hL.2.2 Complex.I hI_cl
    rw [heq] at hp
    exact (packed_injective hp).symm ▸ hw
  have hw0_gap : l.liftMap Complex.I ∈ upSet a.pos ∩ downSet c.pos := by
    have hsub := connectedComponentIn_subset (a.gapRegion c) (hl.2.1.choose)
    have hcomp_eq : points l.dom = connectedComponentIn (a.gapRegion c) hl.2.1.choose := hl.2.1.choose_spec.2
    rw [hcomp_eq] at hw0_dom
    exact hsub hw0_dom
  obtain ⟨α₀, hα₀c, hα₀A, hα₀bot, hα₀top⟩ := (lineArg_sides ha).1 _ hw0_gap.1
  obtain ⟨α₁, hα₁c, hα₁A, hα₁bot, hα₁top⟩ := (lineArg_sides hc).2 _ hw0_gap.2
  have hne_ee : l.entry ≠ l.exit := fun h => OnePoint.coe_ne_infty (0 : ℂ) (hl.1.2.2.2.1.injOn
    ((image_closure_subset_closure_image OnePoint.continuous_coe) ⟨0, by
      rw [Metric.mem_closure_iff]; intro ε hε
      exact ⟨(ε / 2 : ℝ) * Complex.I, by show 0 < _; simp; positivity,
        by simp [Complex.dist_eq, abs_of_pos (by positivity : 0 < ε / 2)]; linarith⟩, rfl⟩)
    (by rw [mem_closure_iff_nhds]; intro U hU
        obtain ⟨K, hK, hKU⟩ := OnePoint.mem_nhds_infty_iff.1 hU
        obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall 0
        refine ⟨pt (((max R 1 + 1 : ℝ) : ℂ) * Complex.I), hKU ?_, ⟨_, by show 0 < _; simp; positivity, rfl⟩⟩
        intro hmem; have := hR hmem; simp [mem_closedBall, dist_zero_right, abs_of_pos (by positivity : 0 < max R 1 + 1)] at this
        linarith [le_max_left R 1]) h)
  -- Extract bank parametrizations:
  have hbank_a : ∀ x ∈ Side.right.ray, ∃ s : ℝ, l.liftMap x = a.pos s := fun x hx => by
    have hmem : l.chart (pt (x : ℂ)) ∈ bank l.chart .right :=
      ⟨pt (x : ℂ), ⟨x, hx, rfl⟩, rfl⟩
    rw [← hl.2.2.2.2.1] at hmem
    obtain ⟨_, ⟨s, rfl⟩, hs⟩ := openTrace_between_subset_packed_range ha hl.2.2.1 hne_ee hmem
    have hxcl : (x : ℂ) ∈ closure H \ {0} :=
      ⟨by rw [Metric.mem_closure_iff]; intro ε hε
          exact ⟨(x : ℂ) + (ε / 2 : ℝ) * Complex.I, by show 0 < _; simp; positivity,
            by simp [Complex.dist_eq, abs_of_pos (by positivity : 0 < ε / 2)]; linarith⟩,
       Complex.ofReal_ne_zero.2 (by simp [Side.ray, Side.sign] at hx; linarith)⟩
    have hp := hL.2.2 (x : ℂ) hxcl
    exact ⟨s, packed_injective (hp.symm.trans hs.symm)⟩
  have hbank_c : ∀ x ∈ Side.left.ray, ∃ t : ℝ, l.liftMap x = c.pos t := fun x hx => by
    have hmem : l.chart (pt (x : ℂ)) ∈ bank l.chart .left :=
      ⟨pt (x : ℂ), ⟨x, hx, rfl⟩, rfl⟩
    rw [← hl.2.2.2.2.2] at hmem
    obtain ⟨_, ⟨t, rfl⟩, ht⟩ := openTrace_between_subset_packed_range hc hl.2.2.2.1 hne_ee hmem
    have hxcl : (x : ℂ) ∈ closure H \ {0} :=
      ⟨by rw [Metric.mem_closure_iff]; intro ε hε
          exact ⟨(x : ℂ) + (ε / 2 : ℝ) * Complex.I, by show 0 < _; simp; positivity,
            by simp [Complex.dist_eq, abs_of_pos (by positivity : 0 < ε / 2)]; linarith⟩,
       Complex.ofReal_ne_zero.2 (by simp [Side.ray, Side.sign] at hx; linarith)⟩
    have hp := hL.2.2 (x : ℂ) hxcl
    exact ⟨t, packed_injective (hp.symm.trans ht.symm)⟩
  -- Define continuous inverse maps `sA : Ioi 0 → ℝ` and `tC : Iio 0 → ℝ`:
  let sA : ℝ → ℝ := fun x => if hx : 0 < x then Classical.choose (hbank_a x (by simpa [Side.ray, Side.sign] using hx)) else 0
  let tC : ℝ → ℝ := fun x => if hx : x < 0 then Classical.choose (hbank_c x (by simp [Side.ray, Side.sign]; linarith)) else 0
  have hsA_eq : ∀ x > 0, l.liftMap (x : ℂ) = a.pos (sA x) := fun x hx => by
    dsimp [sA]; rw [dif_pos hx]; exact Classical.choose_spec (hbank_a x (by simpa [Side.ray, Side.sign] using hx))
  have htC_eq : ∀ x < 0, l.liftMap (x : ℂ) = c.pos (tC x) := fun x hx => by
    dsimp [tC]; rw [dif_pos hx]; exact Classical.choose_spec (hbank_c x (by simp [Side.ray, Side.sign]; linarith))
  have hsA_cont : ContinuousOn sA (Ioi 0) := by
    intro x hx
    have hcont_l : ContinuousWithinAt (fun y : ℝ => l.liftMap (y : ℂ)) (Ioi 0) x :=
      (hL.1 (x : ℂ) ⟨by rw [Metric.mem_closure_iff]; intro ε hε
          exact ⟨(x : ℂ) + (ε / 2 : ℝ) * Complex.I, by show 0 < _; simp; positivity,
            by simp [Complex.dist_eq, abs_of_pos (by positivity : 0 < ε / 2)]; linarith⟩,
        Complex.ofReal_ne_zero.2 (ne_of_gt hx)⟩).comp Complex.continuous_ofReal.continuousWithinAt
        fun y hy => ⟨by rw [Metric.mem_closure_iff]; intro ε hε
          exact ⟨(y : ℂ) + (ε / 2 : ℝ) * Complex.I, by show 0 < _; simp; positivity,
            by simp [Complex.dist_eq, abs_of_pos (by positivity : 0 < ε / 2)]; linarith⟩,
          Complex.ofReal_ne_zero.2 (ne_of_gt hy)⟩
    have hcont_a : ContinuousWithinAt (fun y : ℝ => a.pos (sA y)) (Ioi 0) x :=
      hcont_l.congr (fun y hy => (hsA_eq y hy).symm) (hsA_eq x hx).symm
    exact properLine_homeo_inv_continuous ha hcont_a hx
  have htC_cont : ContinuousOn tC (Iio 0) := by
    intro x hx
    have hcont_l : ContinuousWithinAt (fun y : ℝ => l.liftMap (y : ℂ)) (Iio 0) x :=
      (hL.1 (x : ℂ) ⟨by rw [Metric.mem_closure_iff]; intro ε hε
          exact ⟨(x : ℂ) + (ε / 2 : ℝ) * Complex.I, by show 0 < _; simp; positivity,
            by simp [Complex.dist_eq, abs_of_pos (by positivity : 0 < ε / 2)]; linarith⟩,
        Complex.ofReal_ne_zero.2 (ne_of_lt hx)⟩).comp Complex.continuous_ofReal.continuousWithinAt
        fun y hy => ⟨by rw [Metric.mem_closure_iff]; intro ε hε
          exact ⟨(y : ℂ) + (ε / 2 : ℝ) * Complex.I, by show 0 < _; simp; positivity,
            by simp [Complex.dist_eq, abs_of_pos (by positivity : 0 < ε / 2)]; linarith⟩,
          Complex.ofReal_ne_zero.2 (ne_of_lt hy)⟩
    have hcont_c : ContinuousWithinAt (fun y : ℝ => c.pos (tC y)) (Iio 0) x :=
      hcont_l.congr (fun y hy => (htC_eq y hy).symm) (htC_eq x hx).symm
    exact properLine_homeo_inv_continuous hc hcont_c hx
  -- Monotonicity: `sA` is `StrictMonoOn` on `Ioi 0` and `tC` is `StrictAntiOn` on `Iio 0`!
  have hsA_mono : StrictMonoOn sA (Ioi 0) :=
    strictMonoOn_bank_right ha hl hsA_eq hsA_cont
  have htC_anti : StrictAntiOn tC (Iio 0) :=
    strictAntiOn_bank_left hc hl htC_eq htC_cont
  -- 1. Define the constant integer shifts `n_R` on `Ioi 0` and `n_L` on `Iio 0` via `α₀`, `α₁` at `z₀ = I`:
  have hex_nR : ∃ nR : ℤ, ∀ x > 0, α₀ (sA x) = (Complex.I - (x : ℂ)).arg + l.turn (x : ℂ) Complex.I + (nR : ℝ) * fullTurn := by
    have hdiff : ∀ x > 0, ∃ k : ℤ, α₀ (sA x) - ((Complex.I - (x : ℂ)).arg + l.turn (x : ℂ) Complex.I) = (k : ℝ) * fullTurn := by
      intro x hx
      have hxcl : (x : ℂ) ∈ closure H \ {0} :=
        ⟨by rw [Metric.mem_closure_iff]; intro ε hε
            exact ⟨(x : ℂ) + (ε / 2 : ℝ) * Complex.I, by show 0 < _; simp; positivity,
              by simp [Complex.dist_eq, abs_of_pos (by positivity : 0 < ε / 2)]; linarith⟩,
         Complex.ofReal_ne_zero.2 (ne_of_gt hx)⟩
      have hne : Complex.I - (x : ℂ) ≠ 0 := fun h => by have := congrArg Complex.im h; simp at this
      have hmul : (Complex.I - (x : ℂ)) * ((l.liftMap Complex.I - l.liftMap (x : ℂ)) / (Complex.I - (x : ℂ))) =
          l.liftMap Complex.I - a.pos (sA x) := by rw [hsA_eq x hx]; field_simp [hne]
      have hA2 : ArgOf ((Complex.I - (x : ℂ)).arg + l.turn (x : ℂ) Complex.I) (l.liftMap Complex.I - a.pos (sA x)) := by
        rw [← hmul]
        exact argOf_product ⟨hne, (Complex.norm_mul_exp_arg_mul_I _).symm⟩
          (hPL.2 (x : ℂ) hxcl Complex.I hI_cl (fun h => hne (sub_eq_zero.2 h.symm))).1
      exact ArcTurn.argOf_sub (hα₀A (sA x)) hA2
    obtain ⟨nR, hnR⟩ := hdiff 1 one_pos
    refine ⟨nR, fun x hx => ?_⟩
    have hc_diff : ContinuousOn (fun y : ℝ => α₀ (sA y) - ((Complex.I - (y : ℂ)).arg + l.turn (y : ℂ) Complex.I)) (Ioi 0) :=
      (hα₀c.comp_continuousOn hsA_cont).sub
        ((Complex.continuousOn_arg.comp (continuous_const.sub Complex.continuous_ofReal).continuousOn
            fun y _ => Complex.mem_slitPlane_iff.2 (Or.inr (by simp))).add
          (hPL.1.comp (Complex.continuous_ofReal.prodMk continuous_const).continuousOn
            fun y hy => ⟨⟨by rw [Metric.mem_closure_iff]; intro ε hε
              exact ⟨(y : ℂ) + (ε / 2 : ℝ) * Complex.I, by show 0 < _; simp; positivity,
                by simp [Complex.dist_eq, abs_of_pos (by positivity : 0 < ε / 2)]; linarith⟩,
              Complex.ofReal_ne_zero.2 (ne_of_gt hy)⟩, hI_cl, fun h => by have := congrArg Complex.im h; simp at this⟩))
    have hconst := connected_turn_constant isPreconnected_Ioi hc_diff hdiff hx one_pos
    linarith
  have hex_nL : ∃ nL : ℤ, ∀ x < 0, α₁ (tC x) = (Complex.I - (x : ℂ)).arg + l.turn (x : ℂ) Complex.I + (nL : ℝ) * fullTurn := by
    have hdiff : ∀ x < 0, ∃ k : ℤ, α₁ (tC x) - ((Complex.I - (x : ℂ)).arg + l.turn (x : ℂ) Complex.I) = (k : ℝ) * fullTurn := by
      intro x hx
      have hxcl : (x : ℂ) ∈ closure H \ {0} :=
        ⟨by rw [Metric.mem_closure_iff]; intro ε hε
            exact ⟨(x : ℂ) + (ε / 2 : ℝ) * Complex.I, by show 0 < _; simp; positivity,
              by simp [Complex.dist_eq, abs_of_pos (by positivity : 0 < ε / 2)]; linarith⟩,
         Complex.ofReal_ne_zero.2 (ne_of_lt hx)⟩
      have hne : Complex.I - (x : ℂ) ≠ 0 := fun h => by have := congrArg Complex.im h; simp at this
      have hmul : (Complex.I - (x : ℂ)) * ((l.liftMap Complex.I - l.liftMap (x : ℂ)) / (Complex.I - (x : ℂ))) =
          l.liftMap Complex.I - c.pos (tC x) := by rw [htC_eq x hx]; field_simp [hne]
      have hA2 : ArgOf ((Complex.I - (x : ℂ)).arg + l.turn (x : ℂ) Complex.I) (l.liftMap Complex.I - c.pos (tC x)) := by
        rw [← hmul]
        exact argOf_product ⟨hne, (Complex.norm_mul_exp_arg_mul_I _).symm⟩
          (hPL.2 (x : ℂ) hxcl Complex.I hI_cl (fun h => hne (sub_eq_zero.2 h.symm))).1
      exact ArcTurn.argOf_sub (hα₁A (tC x)) hA2
    obtain ⟨nL, hnL⟩ := hdiff (-1) (by norm_num)
    refine ⟨nL, fun x hx => ?_⟩
    have hc_diff : ContinuousOn (fun y : ℝ => α₁ (tC y) - ((Complex.I - (y : ℂ)).arg + l.turn (y : ℂ) Complex.I)) (Iio 0) :=
      (hα₁c.comp_continuousOn htC_cont).sub
        ((Complex.continuousOn_arg.comp (continuous_const.sub Complex.continuous_ofReal).continuousOn
            fun y _ => Complex.mem_slitPlane_iff.2 (Or.inr (by simp))).add
          (hPL.1.comp (Complex.continuous_ofReal.prodMk continuous_const).continuousOn
            fun y hy => ⟨⟨by rw [Metric.mem_closure_iff]; intro ε hε
              exact ⟨(y : ℂ) + (ε / 2 : ℝ) * Complex.I, by show 0 < _; simp; positivity,
                by simp [Complex.dist_eq, abs_of_pos (by positivity : 0 < ε / 2)]; linarith⟩,
              Complex.ofReal_ne_zero.2 (ne_of_lt hy)⟩, hI_cl, fun h => by have := congrArg Complex.im h; simp at this⟩))
    have hconst := connected_turn_constant isPreconnected_Iio hc_diff hdiff hx (by norm_num : (-1 : ℝ) < 0)
    linarith
  obtain ⟨nR, hnR⟩ := hex_nR
  obtain ⟨nL, hnL⟩ := hex_nL
  -- 2. Prove `nR = nL` by comparing `φ = 0` (`x = r > 0`) and `φ = π` (`x = -r < 0`) along the tiny
  --    semicircle `z(φ) = r * cis φ` (`φ ∈ [0, π]`) near `0` (using `lineArg_eq_at_left_contact` if `l.entry` is finite,
  --    or `Re → -∞` directly if `l.entry = pt (-1)`!).
  have hnRL : nR = nL := by
    by_cases hleft_inf : l.entry = pt (-1)
    · -- Unbounded on the left (`l.chart (pt 0) = pt (-1)`): for small `r > 0`, `Re(l.liftMap (r * cis φ)) < (l.liftMap I).re`!
      obtain ⟨M₀, hM₀_a, hM₀_c⟩ : ∃ M₀ : ℝ, (∀ s, (a.pos s).re < M₀ → α₀ s = (l.liftMap Complex.I - a.pos s).arg) ∧
          (∀ t, (c.pos t).re < M₀ → α₁ t = (l.liftMap Complex.I - c.pos t).arg) := by
        obtain ⟨S_a, hSa⟩ := eventually_atBot.1 hα₀bot
        obtain ⟨S_c, hSc⟩ := eventually_atBot.1 hα₁bot
        -- `a '' Ici S_a` and `c '' Ici S_c` have `Re` bounded below (by `ha.hi`, `hc.hi`)!
        obtain ⟨B_a, hBa⟩ := exists_re_lower_Ici ha S_a
        obtain ⟨B_c, hBc⟩ := exists_re_lower_Ici hc S_c
        refine ⟨min (min B_a B_c) (l.liftMap Complex.I).re, fun s hs => ?_, fun t ht => ?_⟩
        · apply hSa; by_contra hgt; push_neg at hgt
          linarith [hBa s hgt.le, min_le_left (min B_a B_c) (l.liftMap Complex.I).re, min_le_left B_a B_c]
        · apply hSc; by_contra hgt; push_neg at hgt
          linarith [hBc t hgt.le, min_le_left (min B_a B_c) (l.liftMap Complex.I).re, min_le_right B_a B_c]
      have hre_lim : Tendsto (fun z : ℂ => (l.liftMap z).re) (𝓝[closure H \ {0}] 0) atBot :=
        tendsto_re_liftMap_atBot_of_entry_neg_one ha hc hl hL.2.2 hleft_inf
      obtain ⟨r, hrpos, hr_lt1, hr_re⟩ : ∃ r : ℝ, 0 < r ∧ r < 1 / 2 ∧
          ∀ φ ∈ Icc (0 : ℝ) π, (l.liftMap ((r : ℂ) * cis φ)).re < min M₀ (l.liftMap Complex.I).re := by
        obtain ⟨δ, hδpos, hδ⟩ := Metric.mem_nhdsWithin_iff.1
          (hre_lim.eventually (eventually_lt_atBot (min M₀ (l.liftMap Complex.I).re)))
        refine ⟨min (δ / 2) (1 / 4), lt_min (by positivity) (by norm_num),
          (min_le_right _ _).trans_lt (by norm_num), fun φ hφ => ?_⟩
        have hmem_cl : ((min (δ / 2) (1 / 4) : ℝ) : ℂ) * cis φ ∈ closure H \ {0} := by
          have hr' : 0 < min (δ / 2) (1 / 4) := lt_min (by positivity) (by norm_num)
          refine ⟨?_, mul_ne_zero (Complex.ofReal_ne_zero.2 hr'.ne') (Complex.exp_ne_zero _)⟩
          have him : 0 ≤ (((min (δ / 2) (1 / 4) : ℝ) : ℂ) * cis φ).im := by
            simp [cis, Complex.exp_mul_I]; exact mul_nonneg hr'.le (Real.sin_nonneg_of_mem_Icc hφ)
          rw [Metric.mem_closure_iff]; intro ε hε
          exact ⟨_ + (ε / 2 : ℝ) * Complex.I, by show 0 < _; simp; linarith,
            by simp [Complex.dist_eq, abs_of_pos (by positivity : 0 < ε / 2)]; linarith⟩
        refine hδ ⟨?_, hmem_cl⟩
        simp only [Metric.mem_ball, dist_zero_right, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg (lt_min (by positivity) (by norm_num)).le, norm_cis, mul_one]
        linarith [min_le_left (δ / 2) (1 / 4)]
      let ζ : ℝ → ℂ := fun φ => (r : ℂ) * cis φ
      have hζ_cl : ∀ φ ∈ Icc (0 : ℝ) π, ζ φ ∈ closure H \ {0} := fun φ hφ => by
        refine ⟨?_, mul_ne_zero (Complex.ofReal_ne_zero.2 hrpos.ne') (Complex.exp_ne_zero _)⟩
        have him : 0 ≤ (ζ φ).im := by
          dsimp [ζ]; simp [cis, Complex.exp_mul_I]; exact mul_nonneg hrpos.le (Real.sin_nonneg_of_mem_Icc hφ)
        rw [Metric.mem_closure_iff]; intro ε hε
        exact ⟨ζ φ + (ε / 2 : ℝ) * Complex.I, by show 0 < _; simp; linarith,
          by simp [Complex.dist_eq, abs_of_pos (by positivity : 0 < ε / 2)]; linarith⟩
      have hζ_cont : Continuous ζ := continuous_const.mul (by unfold cis; fun_prop)
      have hIm_pos : ∀ φ ∈ Icc (0 : ℝ) π, 0 < (Complex.I - ζ φ).im := fun φ _ => by
        have hn : ‖ζ φ‖ = r := by dsimp [ζ]; rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hrpos.le, norm_cis, mul_one]
        rw [Complex.sub_im, Complex.I_im]
        linarith [Complex.abs_im_le_norm (ζ φ), le_abs_self (ζ φ).im]
      let A : ℝ → ℝ := fun φ => (l.liftMap Complex.I - l.liftMap (ζ φ)).arg
      let B : ℝ → ℝ := fun φ => (Complex.I - ζ φ).arg + l.turn (ζ φ) Complex.I
      have hAc : ContinuousOn A (Icc 0 π) := Complex.continuousOn_arg.comp
        (continuousOn_const.sub (hL.1.comp hζ_cont.continuousOn hζ_cl))
        fun φ hφ => Complex.mem_slitPlane_iff.2 (Or.inl (by
          rw [Complex.sub_re]; linarith [hr_re φ hφ, min_le_right M₀ (l.liftMap Complex.I).re]))
      have hBc : ContinuousOn B (Icc 0 π) :=
        (Complex.continuousOn_arg.comp (continuous_const.sub hζ_cont).continuousOn
            fun φ hφ => Complex.mem_slitPlane_iff.2 (Or.inr (hIm_pos φ hφ).ne')).add
          (hPL.1.comp (hζ_cont.prodMk continuous_const).continuousOn
            fun φ hφ => ⟨hζ_cl φ hφ, hI_cl, fun h => by have := hIm_pos φ hφ; rw [h, sub_self, Complex.zero_im] at this; exact lt_irrefl 0 this⟩)
      have hAB : ∀ φ ∈ Icc (0 : ℝ) π, ArgOf (A φ) (l.liftMap Complex.I - l.liftMap (ζ φ)) ∧
          ArgOf (B φ) (l.liftMap Complex.I - l.liftMap (ζ φ)) := fun φ hφ => by
        have hre : 0 < (l.liftMap Complex.I - l.liftMap (ζ φ)).re := by
          rw [Complex.sub_re]; linarith [hr_re φ hφ, min_le_right M₀ (l.liftMap Complex.I).re]
        have hne1 : l.liftMap Complex.I - l.liftMap (ζ φ) ≠ 0 := fun h => by rw [h, Complex.zero_re] at hre; exact lt_irrefl 0 hre
        have hne2 : Complex.I - ζ φ ≠ 0 := fun h => by have := hIm_pos φ hφ; rw [h, Complex.zero_im] at this; exact lt_irrefl 0 this
        refine ⟨⟨hne1, (Complex.norm_mul_exp_arg_mul_I _).symm⟩, ?_⟩
        have hmul : (Complex.I - ζ φ) * ((l.liftMap Complex.I - l.liftMap (ζ φ)) / (Complex.I - ζ φ)) =
            l.liftMap Complex.I - l.liftMap (ζ φ) := by field_simp [hne2]
        rw [← hmul]
        exact argOf_product ⟨hne2, (Complex.norm_mul_exp_arg_mul_I _).symm⟩
          (hPL.2 (ζ φ) (hζ_cl φ hφ) Complex.I hI_cl (fun h => hne2 (sub_eq_zero.2 h.symm))).1
      have hconst := arg_lifts_sub_const isPreconnected_Icc hAc hBc hAB
        (left_mem_Icc.2 Real.pi_pos.le) (right_mem_Icc.2 Real.pi_pos.le)
      have hζ0 : ζ 0 = (r : ℂ) := by simp [ζ, cis]
      have hζπ : ζ π = ((-r : ℝ) : ℂ) := by simp [ζ, cis, Complex.exp_pi_mul_I]
      have hA0 : A 0 = α₀ (sA r) := by
        dsimp [A]; rw [hζ0, hsA_eq r hrpos]
        exact (hM₀_a (sA r) (by rw [← hsA_eq r hrpos, ← hζ0]; exact (hr_re 0 ⟨le_rfl, Real.pi_pos.le⟩).trans_le (min_le_left _ _))).symm
      have hAπ : A π = α₁ (tC (-r)) := by
        dsimp [A]; rw [hζπ, htC_eq (-r) (neg_lt_zero.2 hrpos)]
        exact (hM₀_c (tC (-r)) (by rw [← htC_eq (-r) (neg_lt_zero.2 hrpos), ← hζπ]; exact (hr_re π ⟨Real.pi_pos.le, le_rfl⟩).trans_le (min_le_left _ _))).symm
      have hB0 : B 0 = α₀ (sA r) - (nR : ℝ) * fullTurn := by
        dsimp [B]; rw [hζ0]; linarith [hnR r hrpos]
      have hBπ : B π = α₁ (tC (-r)) - (nL : ℝ) * fullTurn := by
        dsimp [B]; rw [hζπ]; linarith [hnL (-r) (neg_lt_zero.2 hrpos)]
      rw [hA0, hB0, hAπ, hBπ] at hconst
      have hpi : (0 : ℝ) < fullTurn := by unfold fullTurn; positivity
      have heqR : (nR : ℝ) = (nL : ℝ) := by nlinarith
      exact_mod_cast heqR
    · -- Finite left contact `l.entry = packed w_in` (`w_in = a.pos s₀ = c.pos t₀`):
      obtain ⟨s₀, t₀, hwin_a, hwin_c, hsA_lim, htC_lim⟩ :=
        exists_left_contact_of_entry_ne_neg_one ha hc hl hL.2.2 hleft_inf hsA_eq htC_eq
      -- Also check whether `l.exit` is finite or `pt 1` to get `α₀ s₀ = α₁ t₀`:
      have hα_eq : α₀ s₀ = α₁ t₀ := by
        by_cases hright_inf : l.exit = pt 1
        · exact lineArg_eq_at_left_contact_unbounded ha hb hc hbet hl hL.2.2 hwin_a hwin_c
            hright_inf hw0_dom ⟨hα₀c, hα₀A, hα₀bot⟩ ⟨hα₁c, hα₁A, hα₁bot⟩
        · obtain ⟨s₁, t₁, hs01, ht01, hwout_a, hwout_c, hU_bdd, hwout_cl⟩ :=
            exists_right_contact_of_exit_ne_one ha hc hl hright_inf hwin_a hwin_c
          have hU_conn : IsPreconnected (points l.dom) := hl.1.1.2.1.2.isPreconnected
          have hU_sub : points l.dom ⊆ upSet a.pos ∩ downSet c.pos := by
            have hcomp_eq : points l.dom = connectedComponentIn (a.gapRegion c) hl.2.1.choose := hl.2.1.choose_spec.2
            rw [hcomp_eq]; exact connectedComponentIn_subset _ _
          exact lineArg_eq_at_left_contact ha hb hc hbet hs01 ht01 (packed_injective (hwin_a.symm.trans hwin_c))
            (packed_injective (hwout_a.symm.trans hwout_c)) hU_conn hU_sub hU_bdd hwout_cl hw0_dom
            ⟨hα₀c, hα₀A, hα₀bot⟩ ⟨hα₁c, hα₁A, hα₁bot⟩
      -- Now use `r > 0` tiny so `l.liftMap (r * cis φ)` stays inside `ball (a.pos s₀) (‖w₀ - a.pos s₀‖ / 2)`!
      let w_in := a.pos s₀
      have hw_ne : l.liftMap Complex.I - w_in ≠ 0 := (hα₀A s₀).1
      let δ_w : ℝ := ‖l.liftMap Complex.I - w_in‖ / 2
      have hδw_pos : 0 < δ_w := by positivity
      have hlim_in : Tendsto l.liftMap (𝓝[closure H \ {0}] 0) (𝓝 w_in) :=
        tendsto_liftMap_at_zero_of_entry_eq hl hL.2.2 hwin_a
      obtain ⟨δ, hδpos, hδ⟩ := Metric.mem_nhdsWithin_iff.1 (hlim_in (Metric.ball_mem_nhds w_in hδw_pos))
      let r : ℝ := min (δ / 2) (1 / 4)
      have hrpos : 0 < r := lt_min (by positivity) (by norm_num)
      let ζ : ℝ → ℂ := fun φ => (r : ℂ) * cis φ
      have hζ_cl : ∀ φ ∈ Icc (0 : ℝ) π, ζ φ ∈ closure H \ {0} := fun φ hφ => by
        refine ⟨?_, mul_ne_zero (Complex.ofReal_ne_zero.2 hrpos.ne') (Complex.exp_ne_zero _)⟩
        have him : 0 ≤ (ζ φ).im := by
          dsimp [ζ]; simp [cis, Complex.exp_mul_I]; exact mul_nonneg hrpos.le (Real.sin_nonneg_of_mem_Icc hφ)
        rw [Metric.mem_closure_iff]; intro ε hε
        exact ⟨ζ φ + (ε / 2 : ℝ) * Complex.I, by show 0 < _; simp; linarith,
          by simp [Complex.dist_eq, abs_of_pos (by positivity : 0 < ε / 2)]; linarith⟩
      have hζ_ball : ∀ φ ∈ Icc (0 : ℝ) π, ‖l.liftMap (ζ φ) - w_in‖ < δ_w := fun φ hφ => by
        simpa [Metric.mem_ball, Complex.dist_eq] using hδ ⟨by
          simp only [Metric.mem_ball, dist_zero_right, ζ, norm_mul, Complex.norm_real,
            Real.norm_of_nonneg hrpos.le, norm_cis, mul_one]; linarith [min_le_left (δ / 2) (1 / 4)],
          hζ_cl φ hφ⟩
      -- On `[0, π]`, `(l.liftMap I - l.liftMap (ζ φ)) / (l.liftMap I - w_in)` lies in `{Re > 0}`!
      let q : ℝ → ℂ := fun φ => (l.liftMap Complex.I - l.liftMap (ζ φ)) / (l.liftMap Complex.I - w_in)
      have hq_re : ∀ φ ∈ Icc (0 : ℝ) π, 0 < (q φ).re := fun φ hφ => by
        have h1 : q φ = 1 - (l.liftMap (ζ φ) - w_in) / (l.liftMap Complex.I - w_in) := by
          dsimp [q]; field_simp [hw_ne]; ring
        have h2 : ‖(l.liftMap (ζ φ) - w_in) / (l.liftMap Complex.I - w_in)‖ < 1 / 2 := by
          rw [norm_div, div_lt_iff₀ (norm_pos_iff.2 hw_ne)]
          have := hζ_ball φ hφ; dsimp [δ_w] at this; linarith
        rw [h1, Complex.sub_re, Complex.one_re]
        linarith [Complex.abs_re_le_norm ((l.liftMap (ζ φ) - w_in) / (l.liftMap Complex.I - w_in)),
          le_abs_self ((l.liftMap (ζ φ) - w_in) / (l.liftMap Complex.I - w_in)).re]
      let A : ℝ → ℝ := fun φ => α₀ s₀ + (q φ).arg
      let B : ℝ → ℝ := fun φ => (Complex.I - ζ φ).arg + l.turn (ζ φ) Complex.I
      have hζ_cont : Continuous ζ := continuous_const.mul (by unfold cis; fun_prop)
      have hIm_pos : ∀ φ ∈ Icc (0 : ℝ) π, 0 < (Complex.I - ζ φ).im := fun φ _ => by
        have hn : ‖ζ φ‖ = r := by dsimp [ζ]; rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hrpos.le, norm_cis, mul_one]
        rw [Complex.sub_im, Complex.I_im]
        linarith [Complex.abs_im_le_norm (ζ φ), le_abs_self (ζ φ).im, min_le_right (δ / 2) (1 / 4)]
      have hAc : ContinuousOn A (Icc 0 π) := continuousOn_const.add (Complex.continuousOn_arg.comp
        ((continuousOn_const.sub (hL.1.comp hζ_cont.continuousOn hζ_cl)).div_const _)
        fun φ hφ => Complex.mem_slitPlane_iff.2 (Or.inl (hq_re φ hφ)))
      have hBc : ContinuousOn B (Icc 0 π) :=
        (Complex.continuousOn_arg.comp (continuous_const.sub hζ_cont).continuousOn
            fun φ hφ => Complex.mem_slitPlane_iff.2 (Or.inr (hIm_pos φ hφ).ne')).add
          (hPL.1.comp (hζ_cont.prodMk continuous_const).continuousOn
            fun φ hφ => ⟨hζ_cl φ hφ, hI_cl, fun h => by have := hIm_pos φ hφ; rw [h, sub_self, Complex.zero_im] at this; exact lt_irrefl 0 this⟩)
      have hAB : ∀ φ ∈ Icc (0 : ℝ) π, ArgOf (A φ) (l.liftMap Complex.I - l.liftMap (ζ φ)) ∧
          ArgOf (B φ) (l.liftMap Complex.I - l.liftMap (ζ φ)) := fun φ hφ => by
        have hqne : q φ ≠ 0 := fun h => by have := hq_re φ hφ; rw [h, Complex.zero_re] at this; exact lt_irrefl 0 this
        have hne2 : Complex.I - ζ φ ≠ 0 := fun h => by have := hIm_pos φ hφ; rw [h, Complex.zero_im] at this; exact lt_irrefl 0 this
        constructor
        · have hmul : (l.liftMap Complex.I - w_in) * q φ = l.liftMap Complex.I - l.liftMap (ζ φ) := by
            dsimp [q]; field_simp [hw_ne]
          rw [← hmul]; exact argOf_product (hα₀A s₀) ⟨hqne, (Complex.norm_mul_exp_arg_mul_I _).symm⟩
        · have hmul : (Complex.I - ζ φ) * ((l.liftMap Complex.I - l.liftMap (ζ φ)) / (Complex.I - ζ φ)) =
              l.liftMap Complex.I - l.liftMap (ζ φ) := by field_simp [hne2]
          rw [← hmul]
          exact argOf_product ⟨hne2, (Complex.norm_mul_exp_arg_mul_I _).symm⟩
            (hPL.2 (ζ φ) (hζ_cl φ hφ) Complex.I hI_cl (fun h => hne2 (sub_eq_zero.2 h.symm))).1
      have hconst := arg_lifts_sub_const isPreconnected_Icc hAc hBc hAB
        (left_mem_Icc.2 Real.pi_pos.le) (right_mem_Icc.2 Real.pi_pos.le)
      -- Shrink `r` if necessary so `|α₀ (sA r) - α₀ s₀| < π/2` and `|α₁ (tC (-r)) - α₁ t₀| < π/2`,
      -- forcing `A 0 = α₀ (sA r)` and `A π = α₁ (tC (-r))` by `arg_close_eq`!
      have hA_close : ∃ r' > 0, r' < 1 / 4 ∧ r' < δ / 2 ∧
          |α₀ (sA r') - α₀ s₀| < π / 2 ∧ |α₁ (tC (-r')) - α₁ t₀| < π / 2 := by
        have h1 : Tendsto (fun x : ℝ => α₀ (sA x)) (𝓝[>] 0) (𝓝 (α₀ s₀)) := hα₀c.continuousAt.tendsto.comp hsA_lim
        have h2 : Tendsto (fun x : ℝ => α₁ (tC (-x))) (𝓝[>] 0) (𝓝 (α₁ t₀)) :=
          hα₁c.continuousAt.tendsto.comp (htC_lim.comp (by
            refine tendsto_nhdsWithin_iff.2 ⟨by simpa using continuous_neg.continuousAt (x := (0 : ℝ)),
              Filter.eventually_of_mem self_mem_nhdsWithin fun x (hx : 0 < x) => neg_lt_zero.2 hx⟩))
        obtain ⟨r', hr'pos, hr'1, hr'2, hr'a, hr'c⟩ :=
          (self_mem_nhdsWithin.and ((Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4) |> nhdsWithin_le_nhds).and
            ((Iio_mem_nhds (by positivity : (0 : ℝ) < δ / 2) |> nhdsWithin_le_nhds).and
              ((h1 (Metric.ball_mem_nhds (α₀ s₀) (by positivity : 0 < π / 2))).and
                (h2 (Metric.ball_mem_nhds (α₁ t₀) (by positivity : 0 < π / 2))))))).exists
        exact ⟨r', hr'pos, hr'1, hr'2, by simpa [Metric.mem_ball, Real.dist_eq] using hr'a,
          by simpa [Metric.mem_ball, Real.dist_eq] using hr'c⟩
      -- Apply the exact same `arg_lifts_sub_const` at `r'` (clean direct repeat at `r'`):
      obtain ⟨r', hr'pos, hr'1, hr'2, hclose_a, hclose_c⟩ := hA_close
      let ζ' : ℝ → ℂ := fun φ => (r' : ℂ) * cis φ
      have hζ'_cl : ∀ φ ∈ Icc (0 : ℝ) π, ζ' φ ∈ closure H \ {0} := fun φ hφ => by
        refine ⟨?_, mul_ne_zero (Complex.ofReal_ne_zero.2 hr'pos.ne') (Complex.exp_ne_zero _)⟩
        have him : 0 ≤ (ζ' φ).im := by
          dsimp [ζ']; simp [cis, Complex.exp_mul_I]; exact mul_nonneg hr'pos.le (Real.sin_nonneg_of_mem_Icc hφ)
        rw [Metric.mem_closure_iff]; intro ε hε
        exact ⟨ζ' φ + (ε / 2 : ℝ) * Complex.I, by show 0 < _; simp; linarith,
          by simp [Complex.dist_eq, abs_of_pos (by positivity : 0 < ε / 2)]; linarith⟩
      let q' : ℝ → ℂ := fun φ => (l.liftMap Complex.I - l.liftMap (ζ' φ)) / (l.liftMap Complex.I - w_in)
      have hq'_re : ∀ φ ∈ Icc (0 : ℝ) π, 0 < (q' φ).re := fun φ hφ => by
        have hball' : ‖l.liftMap (ζ' φ) - w_in‖ < δ_w := by
          simpa [Metric.mem_ball, Complex.dist_eq] using hδ ⟨by
            simp only [Metric.mem_ball, dist_zero_right, ζ', norm_mul, Complex.norm_real,
              Real.norm_of_nonneg hr'pos.le, norm_cis, mul_one]; linarith, hζ'_cl φ hφ⟩
        have h1 : q' φ = 1 - (l.liftMap (ζ' φ) - w_in) / (l.liftMap Complex.I - w_in) := by
          dsimp [q']; field_simp [hw_ne]; ring
        have h2 : ‖(l.liftMap (ζ' φ) - w_in) / (l.liftMap Complex.I - w_in)‖ < 1 / 2 := by
          rw [norm_div, div_lt_iff₀ (norm_pos_iff.2 hw_ne)]; dsimp [δ_w] at hball'; linarith
        rw [h1, Complex.sub_re, Complex.one_re]
        linarith [Complex.abs_re_le_norm ((l.liftMap (ζ' φ) - w_in) / (l.liftMap Complex.I - w_in)),
          le_abs_self ((l.liftMap (ζ' φ) - w_in) / (l.liftMap Complex.I - w_in)).re]
      let A' : ℝ → ℝ := fun φ => α₀ s₀ + (q' φ).arg
      let B' : ℝ → ℝ := fun φ => (Complex.I - ζ' φ).arg + l.turn (ζ' φ) Complex.I
      have hζ'_cont : Continuous ζ' := continuous_const.mul (by unfold cis; fun_prop)
      have hIm'_pos : ∀ φ ∈ Icc (0 : ℝ) π, 0 < (Complex.I - ζ' φ).im := fun φ _ => by
        have hn : ‖ζ' φ‖ = r' := by dsimp [ζ']; rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr'pos.le, norm_cis, mul_one]
        rw [Complex.sub_im, Complex.I_im]
        linarith [Complex.abs_im_le_norm (ζ' φ), le_abs_self (ζ' φ).im]
      have hA'c : ContinuousOn A' (Icc 0 π) := continuousOn_const.add (Complex.continuousOn_arg.comp
        ((continuousOn_const.sub (hL.1.comp hζ'_cont.continuousOn hζ'_cl)).div_const _)
        fun φ hφ => Complex.mem_slitPlane_iff.2 (Or.inl (hq'_re φ hφ)))
      have hB'c : ContinuousOn B' (Icc 0 π) :=
        (Complex.continuousOn_arg.comp (continuous_const.sub hζ'_cont).continuousOn
            fun φ hφ => Complex.mem_slitPlane_iff.2 (Or.inr (hIm'_pos φ hφ).ne')).add
          (hPL.1.comp (hζ'_cont.prodMk continuous_const).continuousOn
            fun φ hφ => ⟨hζ'_cl φ hφ, hI_cl, fun h => by have := hIm'_pos φ hφ; rw [h, sub_self, Complex.zero_im] at this; exact lt_irrefl 0 this⟩)
      have hA'B' : ∀ φ ∈ Icc (0 : ℝ) π, ArgOf (A' φ) (l.liftMap Complex.I - l.liftMap (ζ' φ)) ∧
          ArgOf (B' φ) (l.liftMap Complex.I - l.liftMap (ζ' φ)) := fun φ hφ => by
        have hqne : q' φ ≠ 0 := fun h => by have := hq'_re φ hφ; rw [h, Complex.zero_re] at this; exact lt_irrefl 0 this
        have hne2 : Complex.I - ζ' φ ≠ 0 := fun h => by have := hIm'_pos φ hφ; rw [h, Complex.zero_im] at this; exact lt_irrefl 0 this
        constructor
        · have hmul : (l.liftMap Complex.I - w_in) * q' φ = l.liftMap Complex.I - l.liftMap (ζ' φ) := by
            dsimp [q']; field_simp [hw_ne]
          rw [← hmul]; exact argOf_product (hα₀A s₀) ⟨hqne, (Complex.norm_mul_exp_arg_mul_I _).symm⟩
        · have hmul : (Complex.I - ζ' φ) * ((l.liftMap Complex.I - l.liftMap (ζ' φ)) / (Complex.I - ζ' φ)) =
              l.liftMap Complex.I - l.liftMap (ζ' φ) := by field_simp [hne2]
          rw [← hmul]
          exact argOf_product ⟨hne2, (Complex.norm_mul_exp_arg_mul_I _).symm⟩
            (hPL.2 (ζ' φ) (hζ'_cl φ hφ) Complex.I hI_cl (fun h => hne2 (sub_eq_zero.2 h.symm))).1
      have hconst' := arg_lifts_sub_const isPreconnected_Icc hA'c hB'c hA'B'
        (left_mem_Icc.2 Real.pi_pos.le) (right_mem_Icc.2 Real.pi_pos.le)
      have hζ'0 : ζ' 0 = (r' : ℂ) := by simp [ζ', cis]
      have hζ'π : ζ' π = ((-r' : ℝ) : ℂ) := by simp [ζ', cis, Complex.exp_pi_mul_I]
      have hA'0 : A' 0 = α₀ (sA r') := by
        apply arg_close_eq
        · have := (hA'B' 0 ⟨le_rfl, Real.pi_pos.le⟩).1; rwa [hζ'0, hsA_eq r' hr'pos] at this
        · exact hα₀A (sA r')
        · have hq0 := Complex.abs_arg_lt_pi_div_two_iff.2 (Or.inl (hq'_re 0 ⟨le_rfl, Real.pi_pos.le⟩))
          dsimp [A']; rw [fullTurn]
          have htri : |α₀ s₀ + (q' 0).arg - α₀ (sA r')| ≤ |α₀ (sA r') - α₀ s₀| + |(q' 0).arg| := by
            calc |α₀ s₀ + (q' 0).arg - α₀ (sA r')| = |(q' 0).arg - (α₀ (sA r') - α₀ s₀)| := by ring_nf
              _ ≤ |(q' 0).arg| + |α₀ (sA r') - α₀ s₀| := abs_sub _ _
              _ = |α₀ (sA r') - α₀ s₀| + |(q' 0).arg| := add_comm _ _
          linarith [Real.pi_pos]
      have hA'π : A' π = α₁ (tC (-r')) := by
        apply arg_close_eq
        · have := (hA'B' π ⟨Real.pi_pos.le, le_rfl⟩).1; rwa [hζ'π, htC_eq (-r') (neg_lt_zero.2 hr'pos)] at this
        · exact hα₁A (tC (-r'))
        · have hqπ := Complex.abs_arg_lt_pi_div_two_iff.2 (Or.inl (hq'_re π ⟨Real.pi_pos.le, le_rfl⟩))
          dsimp [A']; rw [hα_eq, fullTurn]
          have htri : |α₁ t₀ + (q' π).arg - α₁ (tC (-r'))| ≤ |α₁ (tC (-r')) - α₁ t₀| + |(q' π).arg| := by
            calc |α₁ t₀ + (q' π).arg - α₁ (tC (-r'))| = |(q' π).arg - (α₁ (tC (-r')) - α₁ t₀)| := by ring_nf
              _ ≤ |(q' π).arg| + |α₁ (tC (-r')) - α₁ t₀| := abs_sub _ _
              _ = |α₁ (tC (-r')) - α₁ t₀| + |(q' π).arg| := add_comm _ _
          linarith [Real.pi_pos]
      have hB'0 : B' 0 = α₀ (sA r') - (nR : ℝ) * fullTurn := by
        dsimp [B']; rw [hζ'0]; linarith [hnR r' hr'pos]
      have hB'π : B' π = α₁ (tC (-r')) - (nL : ℝ) * fullTurn := by
        dsimp [B']; rw [hζ'π]; linarith [hnL (-r') (neg_lt_zero.2 hr'pos)]
      rw [hA'0, hB'0, hA'π, hB'π] at hconst'
      have hpi : (0 : ℝ) < fullTurn := by unfold fullTurn; positivity
      have heqR : (nR : ℝ) = (nL : ℝ) := by nlinarith
      exact_mod_cast heqR
  -- 3. Define `j := ⟨l.dom, l.chart, fun z w => l.turn z w + (nR : ℝ) * fullTurn⟩` and verify BOTH
  --    `j.agrees a .right` and `j.agrees c .left` by letting `z₀ → x₂` from inside `H`!
  let j : Lens := ⟨l.dom, l.chart, fun z w => l.turn z w + (nR : ℝ) * fullTurn⟩
  have hj_inc : j.incident a c := by
    refine ⟨⟨hl.1.1, hl.1.2.1, hl.1.2.2.1, hl.1.2.2.2.1, ?_⟩, hl.2.1, hl.2.2⟩
    refine ⟨hPL.1.add continuousOn_const, fun z hz w hw hzw => ?_⟩
    exact ⟨(argOf_add_int_mul nR).2 (hPL.2 z hz w hw hzw).1, by dsimp [j]; rw [(hPL.2 z hz w hw hzw).2]⟩
  refine ⟨j, hj_inc, ⟨?_, ?_⟩, rfl, rfl⟩
  · -- Right bank `j.agrees a .right` (`e.select π 0 = 0`):
    intro s _ t _ hst x hx y hy hlx hly
    have hxpos : 0 < x := by simpa [Side.ray, Side.sign] using hx
    have hypos : 0 < y := by simpa [Side.ray, Side.sign] using hy
    have hs_eq : s = sA x := ha.inj (hlx.symm.trans (hsA_eq x hxpos))
    have ht_eq : t = sA y := ha.inj (hly.symm.trans (hsA_eq y hypos))
    have hxy : x < y := hsA_mono.lt_iff_lt hxpos hypos |>.1 (by rwa [← hs_eq, ← ht_eq])
    -- Move `z` continuously inside `H` from `I` to `y + ε * I` (`ε → 0⁺`), preserving `α_z (sA x) = (z - x).arg + j.turn x z`!
    have h_z_id : ∀ z ∈ H, ∀ β : ℝ → ℝ,
        Continuous β → (∀ u, ArgOf (β u) (l.liftMap z - a.pos u)) →
        (∀ᶠ u in atBot, β u = (l.liftMap z - a.pos u).arg) →
        β s = (z - (x : ℂ)).arg + j.turn (x : ℂ) z := by
      intro z hz β hβc hβA hβbot
      have hz_dom : l.liftMap z ∈ points l.dom := by
        obtain ⟨w, hw, heq⟩ := hl.1.2.1 ⟨z, hz, rfl⟩
        exact (packed_injective ((hL.2.2 z ⟨subset_closure hz, fun h => by rw [h] at hz; simp [H] at hz⟩).symm.trans heq)) ▸ hw
      have hz_up : l.liftMap z ∈ upSet a.pos :=
        (connectedComponentIn_subset (a.gapRegion c) hl.2.1.choose (hl.2.1.choose_spec.2 ▸ hz_dom)).1
      -- Connect `I` to `z` by the straight segment `z_λ = (1 - λ) * I + λ * z ∈ H` (`λ ∈ [0, 1]`):
      let seg : ℝ → ℂ := fun r => ((1 - r : ℝ) : ℂ) * Complex.I + (r : ℂ) * z
      have hseg_H : ∀ r ∈ Icc (0 : ℝ) 1, seg r ∈ H := fun r hr => by
        show 0 < (seg r).im; dsimp [seg]; simp; nlinarith [hr.1, hr.2, show 0 < z.im from hz]
      have hseg_eq : ∀ r ∈ Icc (0 : ℝ) 1, ∃ k : ℤ, ∀ β' : ℝ → ℝ,
          Continuous β' → (∀ u, ArgOf (β' u) (l.liftMap (seg r) - a.pos u)) →
          (∀ᶠ u in atBot, β' u = (l.liftMap (seg r) - a.pos u).arg) →
          β' s = (seg r - (x : ℂ)).arg + j.turn (x : ℂ) (seg r) + (k : ℝ) * fullTurn := by
        intro r hr
        have hdom_r : l.liftMap (seg r) ∈ upSet a.pos := by
          obtain ⟨w, hw, heq⟩ := hl.1.2.1 ⟨seg r, hseg_H r hr, rfl⟩
          have hw' : l.liftMap (seg r) ∈ points l.dom :=
            (packed_injective ((hL.2.2 (seg r) ⟨subset_closure (hseg_H r hr), fun h => by have := hseg_H r hr; rw [h] at this; simp [H] at this⟩).symm.trans heq)) ▸ hw
          exact (connectedComponentIn_subset (a.gapRegion c) hl.2.1.choose (hl.2.1.choose_spec.2 ▸ hw')).1
        obtain ⟨β₀, hβ₀c, hβ₀A, hβ₀bot, _⟩ := (lineArg_sides ha).1 _ hdom_r
        have hne : seg r - (x : ℂ) ≠ 0 := fun h => by have := hseg_H r hr; have := congrArg Complex.im h; simp at this; linarith [show 0 < (seg r).im from hseg_H r hr]
        have hxcl : (x : ℂ) ∈ closure H \ {0} :=
          ⟨by rw [Metric.mem_closure_iff]; intro ε hε
              exact ⟨(x : ℂ) + (ε / 2 : ℝ) * Complex.I, by show 0 < _; simp; positivity,
                by simp [Complex.dist_eq, abs_of_pos (by positivity : 0 < ε / 2)]; linarith⟩,
           Complex.ofReal_ne_zero.2 (ne_of_gt hxpos)⟩
        have hmul : (seg r - (x : ℂ)) * ((l.liftMap (seg r) - a.pos s) / (seg r - (x : ℂ))) =
            l.liftMap (seg r) - a.pos s := by field_simp [hne]
        have hA2 : ArgOf ((seg r - (x : ℂ)).arg + j.turn (x : ℂ) (seg r)) (l.liftMap (seg r) - a.pos s) := by
          rw [← hmul, ← hlx]
          exact argOf_product ⟨hne, (Complex.norm_mul_exp_arg_mul_I _).symm⟩
            (hj_inc.1.2.2.2.2.2 (x : ℂ) hxcl (seg r) ⟨subset_closure (hseg_H r hr), fun h => by have := hseg_H r hr; rw [h] at this; simp [H] at this⟩
              (fun h => hne (sub_eq_zero.2 h.symm))).1
        obtain ⟨k, hk⟩ := ArcTurn.argOf_sub (hβ₀A s) hA2
        refine ⟨k, fun β' hβ'c hβ'A hβ'bot => ?_⟩
        -- `β'` and `β₀` agree at `atBot`, hence everywhere (`arg_lifts_sub_const` on `univ`)!
        obtain ⟨u₀, hu₀⟩ := (hβ'bot.and hβ₀bot).exists
        have hEq := arg_lifts_sub_const isPreconnected_univ hβ'c.continuousOn hβ₀c.continuousOn
          (fun u _ => ⟨hβ'A u, hβ₀A u⟩) (mem_univ s) (mem_univ u₀)
        rw [hu₀.1, hu₀.2, sub_self] at hEq
        linarith
      -- `k(r)` is locally constant on `[0, 1]` (by `arg_ratio_difference` for nearby `r'`), and `k(0) = 0`!
      have hk0 : ∀ r ∈ Icc (0 : ℝ) 1, ∀ β' : ℝ → ℝ,
          Continuous β' → (∀ u, ArgOf (β' u) (l.liftMap (seg r) - a.pos u)) →
          (∀ᶠ u in atBot, β' u = (l.liftMap (seg r) - a.pos u).arg) →
          β' s = (seg r - (x : ℂ)).arg + j.turn (x : ℂ) (seg r) :=
        have hPL_j : PairLift (closure H \ {0}) l.liftMap j.turn := hj_inc.1.2.2.2.2
        have hseg_not : ∀ r ∈ Icc (0 : ℝ) 1, l.liftMap (seg r) ∉ range a.pos := fun r hr hmem => by
          obtain ⟨w, hw, heq⟩ := hl.1.2.1 ⟨seg r, hseg_H r hr, rfl⟩
          have hw_dom : l.liftMap (seg r) ∈ points l.dom :=
            (packed_injective ((hL.2.2 (seg r) ⟨subset_closure (hseg_H r hr), fun h => by have := hseg_H r hr; rw [h] at this; simp [H] at this⟩).symm.trans heq)) ▸ hw
          exact ha.sides.2.2.2.2.2.1 (connectedComponentIn_subset (a.gapRegion c) hl.2.1.choose (hl.2.1.choose_spec.2 ▸ hw_dom)).1 hmem
        exact connected_homotopy_zero_turn ha hL.1 hPL_j (ne_of_gt hxpos) hlx
          (by unfold seg; fun_prop) hseg_H hseg_not hseg_eq (by
          intro β' hβ'c hβ'A hβ'bot
          have hseg0 : seg 0 = Complex.I := by simp [seg]
          rw [hseg0] at hβ'A hβ'bot ⊢
          obtain ⟨u₀, hu₀⟩ := (hβ'bot.and hα₀bot).exists
          have hEq := arg_lifts_sub_const isPreconnected_univ hβ'c.continuousOn hα₀c.continuousOn
            (fun u _ => ⟨hβ'A u, hα₀A u⟩) (mem_univ s) (mem_univ u₀)
          rw [hu₀.1, hu₀.2, sub_self] at hEq
          have := hnR x hxpos
          rw [← hs_eq] at this
          dsimp [j]; linarith)
      have hseg1 : seg 1 = z := by simp [seg]
      simpa only [hseg1] using hk0 1 ⟨zero_le_one, le_rfl⟩ β hβc hβA hβbot
    -- Now let `z_ε = (y : ℂ) + ε * Complex.I ∈ H` as `ε → 0⁺`!
    -- For tiny `ε`, `l.liftMap z_ε → a.pos t`, and `dist (a.pos t) (a.pos '' Iic s) > 0`, so by `arg_ratio_difference`:
    -- `β_ε s - a.arg s t = ((l.liftMap z_ε - a.pos s) / (a.pos t - a.pos s)).arg → 0`,
    -- while `β_ε s = (z_ε - x).arg + j.turn x z_ε → 0 + j.turn x y`!
    have hdist_pos : 0 < Metric.infDist (a.pos t) (a.pos '' Iic s) := by
      have hcl : IsClosed (a.pos '' Iic s) := isClosed_image_Iic ha s
      have hne : (a.pos '' Iic s).Nonempty := ⟨a.pos s, ⟨s, le_rfl, rfl⟩⟩
      have hnot : a.pos t ∉ a.pos '' Iic s := by
        rintro ⟨u, hus, heq⟩; exact absurd (ha.inj heq) (by linarith)
      exact (hcl.notMem_iff_infDist_pos hne).1 hnot
    -- Take `ε → 0⁺`: `z_ε = (y : ℂ) + ε * I`:
    have hlim_z : Tendsto (fun ε : ℝ => (y : ℂ) + (ε : ℂ) * Complex.I) (𝓝[>] 0) (𝓝 (y : ℂ)) := by
      simpa using (tendsto_const_nhds.add ((Complex.continuous_ofReal.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).mul tendsto_const_nhds))
    have hlim_l : Tendsto (fun ε : ℝ => l.liftMap ((y : ℂ) + (ε : ℂ) * Complex.I)) (𝓝[>] 0) (𝓝 (a.pos t)) := by
      rw [← hly]
      have hycl : (y : ℂ) ∈ closure H \ {0} :=
        ⟨by rw [Metric.mem_closure_iff]; intro ε hε
            exact ⟨(y : ℂ) + (ε / 2 : ℝ) * Complex.I, by show 0 < _; simp; positivity,
              by simp [Complex.dist_eq, abs_of_pos (by positivity : 0 < ε / 2)]; linarith⟩,
         Complex.ofReal_ne_zero.2 (ne_of_gt hypos)⟩
      exact (hL.1 (y : ℂ) hycl).tendsto.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hlim_z
        (Filter.eventually_of_mem self_mem_nhdsWithin fun ε (hε : 0 < ε) =>
          ⟨subset_closure (by show 0 < _; simp; exact hε), fun h => by have := congrArg Complex.im h; simp at this; linarith⟩))
    have hlim_arg : Tendsto (fun ε : ℝ => (((y : ℂ) + (ε : ℂ) * Complex.I) - (x : ℂ)).arg) (𝓝[>] 0) (𝓝 0) := by
      have hre : 0 < ((y : ℂ) - (x : ℂ)).re := by simp; linarith
      have h0 : ((y : ℂ) - (x : ℂ)).arg = 0 := by
        rw [← Complex.ofReal_sub]; exact Complex.arg_ofReal_of_nonneg (sub_pos.2 hxy).le
      rw [← h0]
      exact (Complex.continuousAt_arg (Complex.mem_slitPlane_iff.2 (Or.inl hre))).tendsto.comp
        (hlim_z.sub tendsto_const_nhds)
    have hlim_turn : Tendsto (fun ε : ℝ => j.turn (x : ℂ) ((y : ℂ) + (ε : ℂ) * Complex.I)) (𝓝[>] 0) (𝓝 (j.turn (x : ℂ) (y : ℂ))) := by
      have hxcl : (x : ℂ) ∈ closure H \ {0} :=
        ⟨by rw [Metric.mem_closure_iff]; intro ε hε
            exact ⟨(x : ℂ) + (ε / 2 : ℝ) * Complex.I, by show 0 < _; simp; positivity,
              by simp [Complex.dist_eq, abs_of_pos (by positivity : 0 < ε / 2)]; linarith⟩,
         Complex.ofReal_ne_zero.2 (ne_of_gt hxpos)⟩
      have hycl : (y : ℂ) ∈ closure H \ {0} :=
        ⟨by rw [Metric.mem_closure_iff]; intro ε hε
            exact ⟨(y : ℂ) + (ε / 2 : ℝ) * Complex.I, by show 0 < _; simp; positivity,
              by simp [Complex.dist_eq, abs_of_pos (by positivity : 0 < ε / 2)]; linarith⟩,
         Complex.ofReal_ne_zero.2 (ne_of_gt hypos)⟩
      have hne : (x : ℂ) ≠ (y : ℂ) := Complex.ofReal_injective.ne hxy.ne
      exact (hj_inc.1.2.2.2.2.1 ((x : ℂ), (y : ℂ)) ⟨hxcl, hycl, hne⟩).tendsto.comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ (tendsto_const_nhds.prodMk hlim_z)
          (Filter.eventually_of_mem self_mem_nhdsWithin fun ε (hε : 0 < ε) =>
            ⟨hxcl, ⟨subset_closure (by show 0 < _; simp; exact hε), fun h => by have := congrArg Complex.im h; simp at this; linarith⟩,
             fun h => by have := congrArg Complex.im h; simp at this; linarith⟩))
    have hlim_ratio : Tendsto (fun ε : ℝ => ((l.liftMap ((y : ℂ) + (ε : ℂ) * Complex.I) - a.pos s) / (a.pos t - a.pos s)).arg)
        (𝓝[>] 0) (𝓝 0) := by
      have hne : a.pos t - a.pos s ≠ 0 := sub_ne_zero.2 (ha.inj.ne hst.ne')
      have h1 : Tendsto (fun ε : ℝ => (l.liftMap ((y : ℂ) + (ε : ℂ) * Complex.I) - a.pos s) / (a.pos t - a.pos s))
          (𝓝[>] 0) (𝓝 1) := by
        have := (hlim_l.sub tendsto_const_nhds).div_const (a.pos t - a.pos s)
        rwa [div_self hne] at this
      simpa only [Complex.arg_one] using
        (Complex.continuousAt_arg (Complex.mem_slitPlane_iff.2 (Or.inl zero_lt_one))).tendsto.comp h1
    -- For sufficiently small `ε > 0`, `‖l.liftMap z_ε - a.pos t‖ < infDist (a.pos t) (a.pos '' Iic s)`
    -- so by `arg_ratio_difference` on `Iic s`, `β_ε s - a.arg s t = ((l.liftMap z_ε - a.pos s) / (a.pos t - a.pos s)).arg`!
    have hev_eq : ∀ᶠ ε : ℝ in 𝓝[>] 0,
        (((y : ℂ) + (ε : ℂ) * Complex.I) - (x : ℂ)).arg + j.turn (x : ℂ) ((y : ℂ) + (ε : ℂ) * Complex.I) - a.arg s t =
        ((l.liftMap ((y : ℂ) + (ε : ℂ) * Complex.I) - a.pos s) / (a.pos t - a.pos s)).arg := by
      filter_upwards [self_mem_nhdsWithin, hlim_l (Metric.ball_mem_nhds (a.pos t) hdist_pos)] with ε hε hball
      have hzH : (y : ℂ) + (ε : ℂ) * Complex.I ∈ H := by show 0 < _; simp; exact hε
      have hz_dom : l.liftMap ((y : ℂ) + (ε : ℂ) * Complex.I) ∈ upSet a.pos := by
        obtain ⟨w, hw, heq⟩ := hl.1.2.1 ⟨_, hzH, rfl⟩
        have hw' : l.liftMap ((y : ℂ) + (ε : ℂ) * Complex.I) ∈ points l.dom :=
          (packed_injective ((hL.2.2 _ ⟨subset_closure hzH, fun h => by have := congrArg Complex.im h; simp at this; linarith⟩).symm.trans heq)) ▸ hw
        exact (connectedComponentIn_subset (a.gapRegion c) hl.2.1.choose (hl.2.1.choose_spec.2 ▸ hw')).1
      obtain ⟨β, hβc, hβA, hβbot, _⟩ := (lineArg_sides ha).1 _ hz_dom
      rw [← h_z_id _ hzH β hβc hβA hβbot]
      have hnear : ∀ u ∈ Iic s, ‖l.liftMap ((y : ℂ) + (ε : ℂ) * Complex.I) - a.pos t‖ < ‖a.pos t - a.pos u‖ := fun u hu => by
        have h1 : ‖l.liftMap ((y : ℂ) + (ε : ℂ) * Complex.I) - a.pos t‖ < Metric.infDist (a.pos t) (a.pos '' Iic s) := by
          simpa [Metric.mem_ball, Complex.dist_eq] using hball
        have h2 : Metric.infDist (a.pos t) (a.pos '' Iic s) ≤ dist (a.pos t) (a.pos u) :=
          Metric.infDist_le_dist_of_mem ⟨u, hu, rfl⟩
        rw [Complex.dist_eq] at h2; linarith
      have ha_cont_s : ContinuousOn (fun u => a.arg u t) (Iic s) := by
        rw [haArg]
        exact hlog_a.1.1.comp (continuous_id.prodMk continuous_const).continuousOn
          fun u hu => ⟨mem_univ _, mem_univ _, lt_of_le_of_lt hu hst⟩
      have hbase : ∃ u ∈ Iic s, |β u - a.arg u t - ((l.liftMap ((y : ℂ) + (ε : ℂ) * Complex.I) - a.pos u) / (a.pos t - a.pos u)).arg| < fullTurn := by
        have h_atbot_a : ∀ᶠ u in atBot, a.arg u t = (a.pos t - a.pos u).arg := by rw [haArg]; exact hlog_a.2 t
        obtain ⟨u, hu_le, hu_β, hu_a, hu_re1, hu_re2⟩ :=
          ((eventually_le_atBot s).and (hβbot.and (h_atbot_a.and
            ((ha.lo.eventually (eventually_lt_atBot (a.pos t).re)).and
              (ha.lo.eventually (eventually_lt_atBot (l.liftMap ((y : ℂ) + (ε : ℂ) * Complex.I)).re)))))).exists
        refine ⟨u, hu_le, ?_⟩
        have h1 := Complex.abs_arg_lt_pi_div_two_iff.2 (Or.inl (show 0 < (a.pos t - a.pos u).re by rw [Complex.sub_re]; linarith))
        have h2 := Complex.abs_arg_lt_pi_div_two_iff.2 (Or.inl (show 0 < (l.liftMap ((y : ℂ) + (ε : ℂ) * Complex.I) - a.pos u).re by rw [Complex.sub_re]; linarith))
        have hne_u : a.pos t - a.pos u ≠ 0 := sub_ne_zero.2 (ha.inj.ne (lt_of_le_of_lt hu_le hst).ne')
        have h3_re : 0 < ((l.liftMap ((y : ℂ) + (ε : ℂ) * Complex.I) - a.pos u) / (a.pos t - a.pos u)).re := by
          have heq : (l.liftMap ((y : ℂ) + (ε : ℂ) * Complex.I) - a.pos u) / (a.pos t - a.pos u) =
              1 + (l.liftMap ((y : ℂ) + (ε : ℂ) * Complex.I) - a.pos t) / (a.pos t - a.pos u) := by
            field_simp [hne_u]; ring
          have hn : ‖(l.liftMap ((y : ℂ) + (ε : ℂ) * Complex.I) - a.pos t) / (a.pos t - a.pos u)‖ < 1 := by
            rw [norm_div, div_lt_one (norm_pos_iff.2 hne_u)]; exact hnear u hu_le
          rw [heq, Complex.add_re, Complex.one_re]
          linarith [Complex.abs_re_le_norm ((l.liftMap ((y : ℂ) + (ε : ℂ) * Complex.I) - a.pos t) / (a.pos t - a.pos u)),
            neg_abs_le ((l.liftMap ((y : ℂ) + (ε : ℂ) * Complex.I) - a.pos t) / (a.pos t - a.pos u)).re]
        have h3 := Complex.abs_arg_lt_pi_div_two_iff.2 (Or.inl h3_re)
        rw [abs_lt] at h1 h2 h3; rw [hu_β, hu_a, fullTurn, abs_lt]
        constructor <;> linarith [Real.pi_pos]
      exact arg_ratio_difference_Iic ha.cont hβc.continuousOn ha_cont_s
        (fun u hu => hβA u) (fun u hu => by rw [haArg]; exact hlog_a.1.2 (u, t) ⟨mem_univ _, mem_univ _, lt_of_le_of_lt hu hst⟩)
        hnear hbase (mem_Iic.2 le_rfl)
    have hlim_lhs : Tendsto (fun ε : ℝ => (((y : ℂ) + (ε : ℂ) * Complex.I) - (x : ℂ)).arg +
        j.turn (x : ℂ) ((y : ℂ) + (ε : ℂ) * Complex.I) - a.arg s t) (𝓝[>] 0)
        (𝓝 (0 + j.turn (x : ℂ) (y : ℂ) - a.arg s t)) :=
      (hlim_arg.add hlim_turn).sub tendsto_const_nhds
    have heq_lim := tendsto_nhds_unique (hlim_lhs.congr' hev_eq) hlim_ratio
    simp only [Side.select, reduceCtorEq, ↓reduceIte]
    linarith
  · -- Left bank `j.agrees c .left` (`e.select π 0 = π`): exact mirror proof with `y < x < 0` so `(z_ε - x).arg → π`!
    intro s _ t _ hst x hx y hy hlx hly
    have hxneg : x < 0 := by simp [Side.ray, Side.sign] at hx; linarith
    have hyneg : y < 0 := by simp [Side.ray, Side.sign] at hy; linarith
    have hs_eq : s = tC x := hc.inj (hlx.symm.trans (htC_eq x hxneg))
    have ht_eq : t = tC y := hc.inj (hly.symm.trans (htC_eq y hyneg))
    have hyx : y < x := htC_anti.lt_iff_gt hyneg hxneg |>.1 (by rwa [← hs_eq, ← ht_eq])
    -- Here `((y : ℂ) + ε * I - x).arg → π` since `y - x < 0` and `ε > 0`!
    have hlim_z : Tendsto (fun ε : ℝ => (y : ℂ) + (ε : ℂ) * Complex.I) (𝓝[>] 0) (𝓝 (y : ℂ)) := by
      simpa using (tendsto_const_nhds.add ((Complex.continuous_ofReal.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).mul tendsto_const_nhds))
    have hlim_arg : Tendsto (fun ε : ℝ => (((y : ℂ) + (ε : ℂ) * Complex.I) - (x : ℂ)).arg) (𝓝[>] 0) (𝓝 π) := by
      have hmem : (y : ℂ) - (x : ℂ) ∈ closure H \ {0} :=
        ⟨by rw [Metric.mem_closure_iff]; intro ε hε
            exact ⟨(y : ℂ) - (x : ℂ) + (ε / 2 : ℝ) * Complex.I, by show 0 < _; simp; positivity,
              by simp [Complex.dist_eq, abs_of_pos (by positivity : 0 < ε / 2)]; linarith⟩,
         sub_ne_zero.2 (Complex.ofReal_injective.ne hyx.ne)⟩
      have hπ : ((y : ℂ) - (x : ℂ)).arg = π := by
        rw [← Complex.ofReal_sub]; exact Complex.arg_ofReal_of_neg (sub_neg.2 hyx)
      rw [← hπ]
      exact (continuousOn_arg_closure_H _ hmem).tendsto.comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ (hlim_z.sub tendsto_const_nhds)
          (Filter.eventually_of_mem self_mem_nhdsWithin fun ε (hε : 0 < ε) =>
            ⟨subset_closure (by show 0 < _; simp; exact hε),
             fun h => by have := congrArg Complex.im h; simp at this; linarith⟩))
    exact agrees_left_of_homotopy hc hl rfl rfl hj_inc.1.2.2.2.2 hcArg hlog_c hL
      htC_eq hα₁c hα₁A hα₁bot (fun x hx => by
        have h1 := hnL x hx; rw [← hnRL] at h1; dsimp [j]; linarith)
      hs_eq ht_eq hst hxneg hyneg hyx hlx hly hlim_z hlim_arg

/-- Precomposing any `l : Lens` (`l.based p θ a`) by a positive dilation `dilation c` (`c > 0`)
preserves `l.based p θ a` and `l.dom`, and choosing `c = ‖z₀‖` where `l.project z₀ = planeList j_min`
achieves `j.scaled`. -/
theorem exists_scaled_based {p : Seed} {θ : ℝ} {a : Ray} {l : Lens}
    (hl : l.based p θ a) :
    ∃ j : Lens, j.based p θ a ∧ j.dom = l.dom ∧ j.scaled := by
  -- 1. `l.physical = Complex.exp '' points l.dom` is a nonempty open set in `ℂ`, and `planeList` has `DenseRange`!
  have hphys_open : IsOpen l.physical := by
    have hdom_open : IsOpen (points l.dom) := l.dom.isOpen
    -- `Complex.exp` is an open map (`Complex.isOpenMap_exp` via holomorphic non-constant)!
    exact isOpen_iff_mem_nhds.2 fun w ⟨z, hz, hzeq⟩ => by
      subst hzeq
      have hderiv : deriv Complex.exp z ≠ 0 := by rw [Complex.deriv_exp]; exact Complex.exp_ne_zero z
      have hopen : IsOpenMap Complex.exp := fun U hU => by
        rw [isOpen_iff_mem_nhds]; rintro _ ⟨u, hu, rfl⟩
        exact (Complex.hasStrictDerivAt_exp u).map_nhds_eq_of_deriv_ne_zero (Complex.exp_ne_zero u) ▸
          Filter.image_mem_map (hU.mem_nhds hu)
      exact (hopen _ hdom_open).mem_nhds ⟨z, hz, rfl⟩
  have hphys_ne : l.physical.Nonempty := by
    obtain ⟨w, hw, _⟩ := hl.1.1.2.1 ⟨Complex.I, by show 0 < _; simp, rfl⟩
    exact ⟨Complex.exp w, w, hw, rfl⟩
  have hdense : DenseRange planeList := Classical.epsilon_spec (by
    -- `ℂ` is separable (`SecondCountableTopology ℂ`), so `∃ f : ℕ → ℂ, DenseRange f`!
    obtain ⟨s, hs_cnt, hs_dense⟩ := TopologicalSpace.exists_countable_dense ℂ
    have hne : s.Nonempty := hs_dense.nonempty
    obtain ⟨f, hf⟩ := hs_cnt.exists_eq_range hne
    exact ⟨f, by rwa [DenseRange, ← hf]⟩)
  have hex_i : {i : ℕ | planeList i ∈ l.physical}.Nonempty := by
    obtain ⟨i, hi⟩ := hdense.exists_mem_open hphys_open hphys_ne
    exact ⟨i, hi⟩
  let j_min : ℕ := sInf {i | planeList i ∈ l.physical}
  have hj_mem : planeList j_min ∈ l.physical := Nat.sInf_mem hex_i
  obtain ⟨w₀, hw₀, hweq⟩ := hj_mem
  -- Find `z₀ ∈ H` with `l.liftMap z₀ = w₀`, hence `l.project z₀ = planeList j_min`!
  obtain ⟨p₀, hp₀, hp₀eq⟩ := hl.1.1.1.2.2.1.surjOn ⟨w₀, hw₀, rfl⟩
  obtain ⟨z₀, hz₀, rfl⟩ := hp₀
  have hz₀_ne : z₀ ≠ 0 := fun h => by rw [h] at hz₀; simp [H] at hz₀
  let c : ℝ := ‖z₀‖
  have hc_pos : 0 < c := norm_pos_iff.2 hz₀_ne
  -- Define `j := ⟨l.dom, l.chart ∘ dilation c, fun z w => l.turn (c * z) (c * w)⟩`!
  let j : Lens := ⟨l.dom, l.chart ∘ dilation c, fun z w => l.turn ((c : ℂ) * z) ((c : ℂ) * w)⟩
  have hj_lift : ∀ z : ℂ, j.liftMap z = l.liftMap ((c : ℂ) * z) := fun z => rfl
  have hj_proj : ∀ z : ℂ, j.project z = l.project ((c : ℂ) * z) := fun z => rfl
  have hj_scaled : j.scaled := by
    refine ⟨(c : ℂ)⁻¹ * z₀, ?_, ?_, ?_⟩
    · show 0 < ((c : ℂ)⁻¹ * z₀).im
      rw [← Complex.ofReal_inv, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
      exact mul_pos (inv_pos.2 hc_pos) hz₀
    · rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hc_pos.le]
      exact inv_mul_cancel₀ hc_pos.ne'
    · rw [hj_proj, ← mul_assoc, mul_inv_cancel₀ (Complex.ofReal_ne_zero.2 hc_pos.ne'), one_mul]
      have h1 : l.liftMap z₀ = w₀ := by
        have hp := hp₀eq
        show unpack (l.chart (pt z₀)) = w₀
        rw [show l.chart (pt z₀) = packed w₀ by
          have h1' : (pt ∘ unpack ∘ l.chart) (pt z₀) = pt w₀ := hp
          have h2' : unpack (l.chart (pt z₀)) = w₀ := OnePoint.coe_injective h1'
          -- Actually `l.liftMap z₀ = unpack (l.chart (pt z₀)) = w₀` directly!
          exact congrArg packed h2']
        exact packed_injective (Classical.epsilon_spec ⟨w₀, rfl⟩)
      show Complex.exp (l.liftMap z₀) = planeList j_min
      rw [h1, hweq]
  have hj_based : j.based p θ a := by
    have hdil_homeo : Homeomorph.smulOfNeZero c hc_pos.ne' = Homeomorph.smulOfNeZero c hc_pos.ne' := rfl
    have hdil_bij_H : BijOn (dilation c) half half := by
      refine ⟨fun _ ⟨z, hz, rfl⟩ => ⟨(c : ℂ) * z, by show 0 < ((c : ℂ) * z).im; simp [mul_pos hc_pos hz], rfl⟩,
        fun _ ⟨z₁, _, rfl⟩ _ ⟨z₂, _, rfl⟩ h => by
          have := OnePoint.coe_injective h
          exact congrArg pt (mul_left_cancel₀ (Complex.ofReal_ne_zero.2 hc_pos.ne') this),
        fun _ ⟨z, hz, rfl⟩ => ⟨pt ((c : ℂ)⁻¹ * z), ⟨(c : ℂ)⁻¹ * z, by
          show 0 < ((c : ℂ)⁻¹ * z).im; rw [← Complex.ofReal_inv]; simp [mul_pos (inv_pos.2 hc_pos) hz], rfl⟩,
          by show pt ((c : ℂ) * ((c : ℂ)⁻¹ * z)) = pt z; rw [← mul_assoc, mul_inv_cancel₀ (Complex.ofReal_ne_zero.2 hc_pos.ne'), one_mul]⟩⟩
    have hdil_cl : BijOn (dilation c) (closure half) (closure half) ∧ ContinuousOn (dilation c) (closure half) :=
      dilation_pos_closure_half hc_pos
    refine ⟨⟨⟨?_, ?_, ?_, ?_, ?_⟩, hl.1.2.1, ?_⟩, ?_, ?_⟩
    · -- `IsUniformization (pt ∘ unpack ∘ j.chart) half (onSphere j.dom)`:
      refine ⟨hl.1.1.1.1, hl.1.1.1.2.1, hl.1.1.1.2.2.1.comp hdil_bij_H,
        hl.1.1.1.2.2.2.1.comp (hdil_cl.2.mono subset_closure) hdil_bij_H.mapsTo, fun z hz hne => ?_⟩
      have hcz : pt ((c : ℂ) * z) ∈ half := hdil_bij_H.mapsTo hz
      exact (hl.1.1.1.2.2.2.2 ((c : ℂ) * z) hcz hne).comp z (differentiableAt_const _ |>.mul differentiableAt_id)
    · exact hl.1.1.2.1.comp hdil_bij_H.mapsTo
    · exact hl.1.1.2.2.1.comp hdil_cl.2 hdil_cl.1.mapsTo
    · exact hl.1.1.2.2.2.1.comp hdil_cl.1
    · -- `PairLift (closure H \ {0}) j.liftMap j.turn`:
      have hPL := hl.1.1.2.2.2.2
      have hmaps : MapsTo (fun z : ℂ => (c : ℂ) * z) (closure H \ {0}) (closure H \ {0}) := fun z hz =>
        ⟨by have him : 0 ≤ z.im := (isClosed_le continuous_const Complex.continuous_im).closure_subset_iff.2
              (fun u (hu : 0 < u.im) => hu.le) hz.1
            have him' : 0 ≤ ((c : ℂ) * z).im := by simp; exact mul_nonneg hc_pos.le him
            rw [Metric.mem_closure_iff]; intro ε hε
            exact ⟨(c : ℂ) * z + (ε / 2 : ℝ) * Complex.I, by show 0 < _; simp; linarith,
              by simp [Complex.dist_eq, abs_of_pos (by positivity : 0 < ε / 2)]; linarith⟩,
         mul_ne_zero (Complex.ofReal_ne_zero.2 hc_pos.ne') hz.2⟩
      refine ⟨hPL.1.comp ((continuous_const.mul continuous_fst).prodMk (continuous_const.mul continuous_snd)).continuousOn
          fun p hp => ⟨hmaps hp.1, hmaps hp.2.1, fun h => hp.2.2 (mul_left_cancel₀ (Complex.ofReal_ne_zero.2 hc_pos.ne') h)⟩,
        fun z hz w hw hzw => ?_⟩
      have h1 := hPL.2 ((c : ℂ) * z) (hmaps hz) ((c : ℂ) * w) (hmaps hw)
        (fun h => hzw (mul_left_cancel₀ (Complex.ofReal_ne_zero.2 hc_pos.ne') h))
      refine ⟨?_, h1.2⟩
      have hdiv : (j.liftMap w - j.liftMap z) / (w - z) =
          (c : ℂ) * ((l.liftMap ((c : ℂ) * w) - l.liftMap ((c : ℂ) * z)) / ((c : ℂ) * w - (c : ℂ) * z)) := by
        rw [hj_lift, hj_lift]
        have hne : w - z ≠ 0 := sub_ne_zero.2 hzw.symm
        have hcne : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hc_pos.ne'
        field_simp [hne, hcne]; ring
      rw [hdiv]
      have hcArg : ArgOf 0 (c : ℂ) := ⟨Complex.ofReal_ne_zero.2 hc_pos.ne', by
        rw [Complex.norm_real, Real.norm_of_nonneg hc_pos.le, cis]; simp⟩
      simpa only [zero_add] using argOf_product hcArg h1.1
    · -- `j.walls`: `j.entry = l.entry`, `j.exit = l.exit`, `bank j.chart s = bank l.chart s`!
      have hent : j.entry = l.entry := by show l.chart (dilation c (pt 0)) = l.chart (pt 0); simp [dilation, atInfinity]
      have hex : j.exit = l.exit := by show l.chart (dilation c pole) = l.chart pole; rfl
      have hbank_eq : ∀ s : Side, bank j.chart s = bank l.chart s := fun s => by
        ext y; simp only [bank, mem_image, Side.physicalRay, Side.ray]
        constructor
        · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
          refine ⟨realPt (c * x), ⟨c * x, ?_, rfl⟩, by simp [j, dilation, atInfinity, realPt]⟩
          show 0 < s.sign * (c * x)
          have : s.sign * (c * x) = c * (s.sign * x) := by ring
          rw [this]; exact mul_pos hc_pos hx
        · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
          refine ⟨realPt (c⁻¹ * x), ⟨c⁻¹ * x, ?_, rfl⟩, ?_⟩
          · show 0 < s.sign * (c⁻¹ * x)
            have : s.sign * (c⁻¹ * x) = c⁻¹ * (s.sign * x) := by ring
            rw [this]; exact mul_pos (inv_pos.2 hc_pos) hx
          · simp [j, dilation, atInfinity, realPt, ← mul_assoc, mul_inv_cancel₀ hc_pos.ne']
      refine ⟨hent.symm ▸ hex.symm ▸ hl.1.2.2.1, hent.symm ▸ hex.symm ▸ hl.1.2.2.2.1,
        by rw [hent, hex, hbank_eq]; exact hl.1.2.2.2.2.1,
        by rw [hent, hex, hbank_eq]; exact hl.1.2.2.2.2.2⟩
    · -- `j.agrees (s 0) .right`:
      intro s hs t ht hst x hx y hy hlx hly
      have hcx : c * x ∈ Side.right.ray := by simp [Side.ray, Side.sign] at hx ⊢; exact mul_pos hc_pos hx
      have hcy : c * y ∈ Side.right.ray := by simp [Side.ray, Side.sign] at hy ⊢; exact mul_pos hc_pos hy
      exact hl.2.1 s hs t ht hst (c * x) hcx (c * y) hcy (by simpa [Complex.ofReal_mul] using hlx)
        (by simpa [Complex.ofReal_mul] using hly)
    · -- `j.agrees (s 1) .left`:
      intro s hs t ht hst x hx y hy hlx hly
      have hcx : c * x ∈ Side.left.ray := by simp [Side.ray, Side.sign] at hx ⊢; nlinarith
      have hcy : c * y ∈ Side.left.ray := by simp [Side.ray, Side.sign] at hy ⊢; nlinarith
      exact hl.2.2 s hs t ht hst (c * x) hcx (c * y) hcy (by simpa [Complex.ofReal_mul] using hlx)
        (by simpa [Complex.ofReal_mul] using hly)
  exact ⟨j, hj_based, rfl, hj_scaled⟩

/-! ### Part 4: Uprightness (`upright_of_calibrated`) and Clause 2 (`ae_absoluteBanks`) -/

/-- The `boundaryPassage` of a simple curve `c` from `0` to `∞` inside `closure H` satisfies its
defining `liftedSecants (Ico 0 1)` and `r.arg 0 t = (r.pos t - r.pos 0).arg` specification. -/
theorem boundaryPassage_spec_of_closure_H {c : Curve} (hc_simp : c.Simple)
    (hc0 : c.start = pt 0) (hc1 : c.finish = pole)
    (hc_cl : ∀ t ∈ Ioo (0 : ℝ) 1, c.run t ∈ pt '' (closure H \ {0})) :
    let r := boundaryPassage 0 0 c
    liftedSecants (Ico 0 1) r.pos r.arg ∧ ∀ t ∈ Ioo (0 : ℝ) 1, r.arg 0 t = (r.pos t - r.pos 0).arg := by
  intro r
  let v : ℝ → ℂ := value ∘ c.run
  have hv0 : v 0 = 0 := by show value c.start = 0; rw [hc0]; rfl
  have hv_cl : ∀ t ∈ Ioo (0 : ℝ) 1, v t ∈ closure H \ {0} := fun t ht => by
    obtain ⟨z, hz, heq⟩ := hc_cl t ht
    show value (c.run t) ∈ _; rw [← heq]; exact hz
  have hv_cont : ContinuousOn v (Ico 0 1) := by
    intro t ht
    have hrun_c : ContinuousOn c.run (Icc 0 1) := curve_run_continuousOn c
    have hpt : ∃ z : ℂ, c.run t = pt z := by
      rcases eq_or_lt_of_le ht.1 with rfl | ht0
      · exact ⟨0, hc0⟩
      · obtain ⟨z, _, heq⟩ := hc_cl t ⟨ht0, ht.2⟩; exact ⟨z, heq.symm⟩
    obtain ⟨z, hz⟩ := hpt
    have hval := N29_1.tendsto_value_pt z
    rw [← hz] at hval
    exact hval.comp ((hrun_c t ⟨ht.1, ht.2.le⟩).mono fun x hx => ⟨hx.1, hx.2.le⟩)
  have hv_inj : InjOn v (Ico 0 1) := by
    intro t₁ ht₁ t₂ ht₂ heq
    have hpt₁ : c.run t₁ = pt (v t₁) := by
      rcases eq_or_lt_of_le ht₁.1 with rfl | ht0
      · rw [hv0]; exact hc0
      · obtain ⟨z, _, hzeq⟩ := hc_cl t₁ ⟨ht0, ht₁.2⟩; dsimp [v]; rw [← hzeq]; rfl
    have hpt₂ : c.run t₂ = pt (v t₂) := by
      rcases eq_or_lt_of_le ht₂.1 with rfl | ht0
      · rw [hv0]; exact hc0
      · obtain ⟨z, _, hzeq⟩ := hc_cl t₂ ⟨ht0, ht₂.2⟩; dsimp [v]; rw [← hzeq]; rfl
    exact hc_simp ⟨ht₁.1, ht₁.2.le⟩ ⟨ht₂.1, ht₂.2.le⟩ (hpt₁.trans ((congrArg pt heq).trans hpt₂.symm))
  -- Extend `v` continuously and injectively to the OPEN interval `Iio 1` via `v'(t) = t * I` for `t < 0`!
  let v' : ℝ → ℂ := fun t => if t < 0 then (t : ℂ) * Complex.I else v t
  have hv'_cont : ContinuousOn v' (Iio 1) := by
    intro t ht
    rcases lt_trichotomy t 0 with hneg | rfl | hpos
    · have hnhd : Iio (0 : ℝ) ∈ 𝓝[Iio 1] t := nhdsWithin_le_nhds (isOpen_Iio.mem_nhds hneg)
      exact ((Complex.continuous_ofReal.mul continuous_const).continuousWithinAt).congr_of_eventuallyEq
        (Filter.eventually_of_mem hnhd fun x hx => by simp [v', hx]) (by simp [v', hneg])
    · rw [ContinuousWithinAt]
      have hv'0 : v' 0 = 0 := by simp [v', hv0]
      rw [hv'0]
      have hL : Tendsto v' (𝓝[<] 0) (𝓝 0) :=
        (by simpa using (Complex.continuous_ofReal.mul continuous_const).continuousAt (x := (0 : ℝ)) |>.tendsto.mono_left nhdsWithin_le_nhds).congr'
          (Filter.eventually_of_mem self_mem_nhdsWithin fun x (hx : x < 0) => by simp [v', hx])
      have hR : Tendsto v' (𝓝[Ico 0 1] 0) (𝓝 0) :=
        (hv0 ▸ (hv_cont 0 ⟨le_rfl, zero_lt_one⟩).tendsto).congr'
          (Filter.eventually_of_mem self_mem_nhdsWithin fun x hx => by simp [v', not_lt.2 hx.1])
      exact (hL.sup hR).mono_left (by
        rw [← nhdsWithin_union]
        exact nhdsWithin_mono _ fun x (hx : x < 1) =>
          (lt_or_ge x 0).imp id (fun h => ⟨h, hx⟩))
    · have hnhd : Ioo (0 : ℝ) 1 ∈ 𝓝[Iio 1] t := nhdsWithin_le_nhds (isOpen_Ioo.mem_nhds ⟨hpos, ht⟩)
      exact ((hv_cont t ⟨hpos.le, ht⟩).mono_of_mem_nhdsWithin (Filter.mem_of_superset hnhd fun x hx => ⟨hx.1.le, hx.2⟩)).congr_of_eventuallyEq
        (Filter.eventually_of_mem hnhd fun x hx => by simp [v', not_lt.2 hx.1.le]) (by simp [v', not_lt.2 hpos.le])
  have hv'_inj : InjOn v' (Iio 1) := by
    intro t₁ ht₁ t₂ ht₂ heq
    by_cases h1 : t₁ < 0 <;> by_cases h2 : t₂ < 0
    · simp only [v', h1, h2, ↓reduceIte] at heq
      have := congrArg Complex.im heq; simpa using this
    · simp only [v', h1, h2, ↓reduceIte] at heq
      have him1 : ((t₁ : ℂ) * Complex.I).im < 0 := by simpa using h1
      have him2 : 0 ≤ (v t₂).im := by
        rcases eq_or_lt_of_le (not_lt.1 h2) with rfl | h2pos
        · simp [hv0]
        · exact (isClosed_le continuous_const Complex.continuous_im).closure_subset_iff.2
            (fun u (hu : 0 < u.im) => hu.le) (hv_cl t₂ ⟨h2pos, ht₂⟩).1
      rw [heq] at him1; linarith
    · simp only [v', h1, h2, ↓reduceIte] at heq
      have him2 : ((t₂ : ℂ) * Complex.I).im < 0 := by simpa using h2
      have him1 : 0 ≤ (v t₁).im := by
        rcases eq_or_lt_of_le (not_lt.1 h1) with rfl | h1pos
        · simp [hv0]
        · exact (isClosed_le continuous_const Complex.continuous_im).closure_subset_iff.2
            (fun u (hu : 0 < u.im) => hu.le) (hv_cl t₁ ⟨h1pos, ht₁⟩).1
      rw [← heq] at him2; linarith
    · simp only [v', h1, h2, ↓reduceIte] at heq
      exact hv_inj ⟨not_lt.1 h1, ht₁⟩ ⟨not_lt.1 h2, ht₂⟩ heq
  -- Construct a continuous logarithm on the OPEN CONVEX set `D_open := {p : ℝ × ℝ | p.1 < p.2 ∧ p.2 < 1}`!
  let D_open : Set (ℝ × ℝ) := {p | p.1 < p.2 ∧ p.2 < 1}
  have hDo : IsOpen D_open := (isOpen_lt continuous_fst continuous_snd).inter (isOpen_lt continuous_snd continuous_const)
  have hDc : Convex ℝ D_open := by
    intro p hp q hq a b ha hb hab
    exact ⟨by nlinarith [hp.1, hq.1], by nlinarith [hp.2, hq.2]⟩
  haveI : ContractibleSpace D_open := hDc.contractibleSpace ⟨(0, 1 / 2), by norm_num [D_open]⟩
  have hBc : ContinuousOn (fun p : ℝ × ℝ => v' p.2 - v' p.1) D_open :=
    (hv'_cont.comp continuousOn_snd fun p hp => hp.2).sub
      (hv'_cont.comp continuousOn_fst fun p hp => hp.1.trans hp.2)
  obtain ⟨L, hLc, hLexp⟩ := Complex.exists_continuousOn_eqOn_exp_comp
    (U := D_open) (show SimplyConnectedSpace D_open from inferInstance) hDo hBc
    (fun ⟨p, hp, h0⟩ => (sub_ne_zero.2 (hv'_inj.ne (hp.1.trans hp.2) hp.2 hp.1.ne')) h0)
  -- Normalize `L.im` at `(0, 1/2)` so `a 0 t = (v t - v 0).arg` for ALL `t ∈ Ioo 0 1`!
  have hp₀ : ((0 : ℝ), (1 / 2 : ℝ)) ∈ D_open := by norm_num [D_open]
  have h0_eq : v' (1 / 2) - v' 0 = v (1 / 2) := by simp [v', hv0]
  have hA_L : ∀ t ∈ Ioo (0 : ℝ) 1, ArgOf (L (0, t)).im (v t) := fun t ht => by
    have he := hLexp (show ((0 : ℝ), t) ∈ D_open from ⟨ht.1, ht.2⟩)
    change Complex.exp (L (0, t)) = v' t - v' 0 at he
    have hvv : v' t - v' 0 = v t := by simp [v', not_lt.2 ht.1.le, hv0]
    rw [hvv] at he; rw [← he]; exact argOf_exp_im (L (0, t))
  have hA_arg : ∀ t ∈ Ioo (0 : ℝ) 1, ArgOf (v t).arg (v t) := fun t ht =>
    ⟨(hv_cl t ht).2, (Complex.norm_mul_exp_arg_mul_I _).symm⟩
  obtain ⟨k, hk⟩ := ArcTurn.argOf_sub (hA_L (1 / 2) (by norm_num)) (hA_arg (1 / 2) (by norm_num))
  let a : ℝ → ℝ → ℝ := fun s t => (L (s, t)).im - (k : ℝ) * fullTurn
  have hex : ∃ a' : ℝ → ℝ → ℝ, liftedSecants (Ico 0 1) v a' ∧
      ∀ t ∈ Ioo (0 : ℝ) 1, a' 0 t = (v t - v 0).arg := by
    refine ⟨a, ⟨?_, ?_⟩, ?_⟩
    · exact (Complex.continuous_im.comp_continuousOn (hLc.mono fun p hp => ⟨hp.2.2, hp.2.1.2⟩)).sub continuousOn_const
    · intro p hp
      have he := hLexp (show p ∈ D_open from ⟨hp.2.2, hp.2.1.2⟩)
      change Complex.exp (L p) = v' p.2 - v' p.1 at he
      have hvv : v' p.2 - v' p.1 = v p.2 - v p.1 := by
        simp [v', not_lt.2 hp.1.1, not_lt.2 hp.2.1.1]
      rw [hvv] at he
      have h1 : ArgOf (L p).im (v p.2 - v p.1) := by rw [← he]; exact argOf_exp_im (L p)
      simpa only [a, Int.cast_neg, neg_mul, sub_eq_add_neg] using (argOf_add_int_mul (-k)).2 h1
    · intro t ht
      rw [hv0, sub_zero]
      have hLc0 : ContinuousOn (fun u : ℝ => (L (0, u)).im) (Ioo 0 1) :=
        Complex.continuous_im.comp_continuousOn (hLc.comp (continuous_const.prodMk continuous_id).continuousOn
          fun u hu => ⟨hu.1, hu.2⟩)
      have hargc : ContinuousOn (fun u : ℝ => (v u).arg) (Ioo 0 1) :=
        continuousOn_arg_closure_H.comp (hv_cont.mono Ioo_subset_Ico_self) hv_cl
      have hconst := arg_lifts_sub_const isPreconnected_Ioo hLc0 hargc
        (fun u hu => ⟨hA_L u hu, hA_arg u hu⟩) ht (by norm_num : (1 / 2 : ℝ) ∈ Ioo 0 1)
      dsimp [a]; linarith
  exact Classical.epsilon_spec hex

/-- **Conjunct 3 of `absoluteBanks`**: whenever `l.incident a c` and `l.calibrated a c` and
`l.crosses b.packedLine`, we have `l.upright b b.packedLine`. -/
theorem upright_of_calibrated {a b c : Passage}
    (ha : ProperLine a.pos) (hb : ProperLine b.pos) (hc : ProperLine c.pos)
    (haI : a.I = univ) (hbI : b.I = univ) (hcI : c.I = univ)
    (haArg : a.arg = logSecants univ a.pos) (hbArg : b.arg = logSecants univ b.pos)
    (hcArg : c.arg = logSecants univ c.pos)
    (hbet : range b.pos ⊆ closure (upSet a.pos) ∩ closure (downSet c.pos))
    {l : Lens} (hl : l.incident a c) (hcal : l.calibrated a c) (hcr : l.crosses b.packedLine) :
    l.upright b b.packedLine := by
  let q := l.traversal b.packedLine
  let r := boundaryPassage 0 0 q
  have hL := liftMap_continuousOn_and_inj ha hc hl
  have hPL := hl.1.2.2.2.2
  have hlog_b := logSecants_spec hb
  -- 1. `q` is a simple curve from `pt 0` to `pole` inside `pt '' (closure H \ {0})`, with `b.pos ∘ τ_q = l.liftMap ∘ r.pos`!
  obtain ⟨hq_simp, hq0, hq1, hq_cl, τ, hτ_cont, hτ_mono, hτ_val, v₀, hv₀, hz₀_H⟩ :=
    traversal_properties ha hb hc hl hcr hL
  have hr_spec := boundaryPassage_spec_of_closure_H hq_simp hq0 hq1 hq_cl
  -- 2. For any `u < v ∈ Ioo 0 1`, `b.arg (τ u) (τ v) - (r.arg u v + l.turn (r.pos u) (r.pos v))` is an
  --    integer multiple of `2π`, continuous on the connected triangle `T := {(u, v) | 0 < u < v < 1}`, hence CONSTANT `2π * k`!
  let T : Set (ℝ × ℝ) := {p | p.1 ∈ Ioo 0 1 ∧ p.2 ∈ Ioo 0 1 ∧ p.1 < p.2}
  have hT_pre : IsPreconnected T := by
    have hconv : Convex ℝ T := fun p hp q hq a' b' ha' hb' hab =>
      ⟨⟨by nlinarith [hp.1.1, hq.1.1], by nlinarith [hp.1.2, hq.1.2]⟩,
       ⟨by nlinarith [hp.2.1.1, hq.2.1.1], by nlinarith [hp.2.1.2, hq.2.1.2]⟩,
       by nlinarith [hp.2.2, hq.2.2]⟩
    exact hconv.isPreconnected
  let diff : ℝ × ℝ → ℝ := fun p => b.arg (τ p.1) (τ p.2) - (r.arg p.1 p.2 + l.turn (r.pos p.1) (r.pos p.2))
  have hdiff_int : ∀ p ∈ T, ∃ k : ℤ, diff p = (k : ℝ) * fullTurn := fun p hp => by
    have hlt : τ p.1 < τ p.2 := hτ_mono hp.1 hp.2.1 hp.2.2
    have hA1 : ArgOf (b.arg (τ p.1) (τ p.2)) (b.pos (τ p.2) - b.pos (τ p.1)) := by
      rw [hbArg]; exact hlog_b.1.2 (τ p.1, τ p.2) ⟨mem_univ _, mem_univ _, hlt⟩
    have hne : r.pos p.2 - r.pos p.1 ≠ 0 := (hr_spec.1.2 p ⟨Ioo_subset_Ico_self hp.1, Ioo_subset_Ico_self hp.2.1, hp.2.2⟩).1
    have hmul : (r.pos p.2 - r.pos p.1) * ((l.liftMap (r.pos p.2) - l.liftMap (r.pos p.1)) / (r.pos p.2 - r.pos p.1)) =
        b.pos (τ p.2) - b.pos (τ p.1) := by rw [hτ_val p.1 hp.1, hτ_val p.2 hp.2.1]; field_simp [hne]
    have hA2 : ArgOf (r.arg p.1 p.2 + l.turn (r.pos p.1) (r.pos p.2)) (b.pos (τ p.2) - b.pos (τ p.1)) := by
      rw [← hmul]
      exact argOf_product (hr_spec.1.2 p ⟨Ioo_subset_Ico_self hp.1, Ioo_subset_Ico_self hp.2.1, hp.2.2⟩)
        (hPL.2 (r.pos p.1) (hq_cl p.1 hp.1 |> fun ⟨z, hz, heq⟩ => by show value (q.run p.1) ∈ _; rw [← heq]; exact hz)
          (r.pos p.2) (hq_cl p.2 hp.2.1 |> fun ⟨z, hz, heq⟩ => by show value (q.run p.2) ∈ _; rw [← heq]; exact hz)
          (fun h => hne (sub_eq_zero.2 h.symm))).1
    exact ArcTurn.argOf_sub hA1 hA2
  have hdiff_cont : ContinuousOn diff T := by
    have hτc : ContinuousOn τ (Ioo 0 1) := hτ_cont
    have hrc : ContinuousOn r.pos (Ioo 0 1) := by
      intro u hu
      obtain ⟨z, _, heq⟩ := hq_cl u hu
      have hval := N29_1.tendsto_value_pt z; rw [← heq] at hval
      exact hval.comp ((curve_run_continuousOn q u ⟨hu.1.le, hu.2.le⟩).mono Ioo_subset_Icc_self)
    refine (by rw [hbArg]; exact hlog_b.1.1.comp ((hτc.comp continuousOn_fst fun p hp => hp.1).prodMk
        (hτc.comp continuousOn_snd fun p hp => hp.2.1)) fun p hp => ⟨mem_univ _, mem_univ _, hτ_mono hp.1 hp.2.1 hp.2.2⟩).sub ?_
    refine (hr_spec.1.1.mono fun p hp => ⟨Ioo_subset_Ico_self hp.1, Ioo_subset_Ico_self hp.2.1, hp.2.2⟩).add ?_
    exact hPL.1.comp ((hrc.comp continuousOn_fst fun p hp => hp.1).prodMk
      (hrc.comp continuousOn_snd fun p hp => hp.2.1)) fun p hp =>
      ⟨hq_cl p.1 hp.1 |> fun ⟨z, hz, heq⟩ => by show value (q.run p.1) ∈ _; rw [← heq]; exact hz,
       hq_cl p.2 hp.2.1 |> fun ⟨z, hz, heq⟩ => by show value (q.run p.2) ∈ _; rw [← heq]; exact hz,
       fun h => (hr_spec.1.2 p ⟨Ioo_subset_Ico_self hp.1, Ioo_subset_Ico_self hp.2.1, hp.2.2⟩).1 (sub_eq_zero.2 h.symm)⟩
  -- 3. Evaluate `diff (u, v₀)` at an interior point `v₀ ∈ Ioo 0 1` (`z₀ := r.pos v₀ ∈ H`) as `u → 0⁺`
  --    to prove `diff (u, v₀) = 0`:
  have hdiff_zero : ∃ u₀ ∈ Ioo (0 : ℝ) v₀, diff (u₀, v₀) = 0 :=
    upright_zero_at_interior ha hb hc haI hbI haArg hbArg hbet hl hcal hcr hL hq_simp hq0 hq1 hq_cl
      hr_spec hτ_cont hτ_mono hτ_val hv₀ hz₀_H
  obtain ⟨u₀, hu₀, hdiff0⟩ := hdiff_zero
  -- 4. Conclude `diff (u, v) = 0` for ALL `(u, v) ∈ T`!
  intro u hu v hv huv s _ t _ hst hsu htv
  have hs_eq : s = τ u := hb.inj (hsu.trans (hτ_val u hu).symm)
  have ht_eq : t = τ v := hb.inj (htv.trans (hτ_val v hv).symm)
  have hconst := connected_turn_constant hT_pre hdiff_cont hdiff_int ⟨hu, hv, huv⟩
    ⟨⟨hu₀.1, hu₀.2.trans hv₀.2⟩, hv₀, hu₀.2⟩
  rw [hdiff0] at hconst
  rw [hs_eq, ht_eq]
  dsimp [diff] at hconst
  linarith

/-- **Clause 2 of `IGBlueprint.n29_7`**: `P`-almost surely, `absoluteBanks p (θ 0) (θ 1) (A x) ((X x).companion (γ x 1))`. -/
theorem ae_absoluteBanks {Ω : Type} [MeasurableSpace Ω] {p : Seed} {P : Measure Ω}
    {θ : Fin 2 → ℝ} {h : Ω → PlaneField} {γ : Ω → Fin 2 → Ray}
    (hp : p.good) (hk : p.q < 4) (hg : conicPair p P θ h γ)
    (hd : θ 1 - θ 0 ∈ Ioo 0 (p.r / p.σ)) :
    ∀ᵐ x ∂P, absoluteBanks p (θ 0) (θ 1) (γ x 0).ground ((γ x 0).companion (γ x 1)) := by
  have hLP := ae_ground_companion_logPartition hp hk hg hd
  have hI := N29_5.ae_n29_5_inputs p P θ h γ hp hk hg hd
  have hQ : ∀ᵐ e ∂p.rayLaw, TipProps e := by
    filter_upwards [(N24_5.planeLaw_rayLaw hp).2.1, (n20_1 p.q p.ρ p.μ hp.1 hp.2).2] with e he ht
    exact ⟨continuous_η_of_generated he.1, (he.1 0).1, tendsto_cobounded_of_pt ht⟩
  filter_upwards [hLP, hI, ae_sample_shift hp hg hQ] with x hlp hx hsh
  rcases hx with ⟨ha₀, hb₀, hc₀, _, hbet₀, _, _, _⟩
  obtain ⟨e₀, he₀, i₀, hi₀⟩ := hsh 0
  obtain ⟨e₁, he₁, i₁, hi₁⟩ := hsh 1
  set k : ℤ := (γ x 0).groundIndex
  let A := (γ x 0).ground
  let B := (γ x 0).companion (γ x 1)
  let a := sheets p (θ 0) A
  let b := sheets p (θ 1) B 0
  have ha0_I : (a 0).I = univ := by
    dsimp [a, sheets, A, Ray.ground]
    rw [hi₀, sequence_addIndex, addIndex_addIndex_ray, ← sequence_addIndex]
    exact logLine_I he₀ _ 0 p (θ 0)
  have ha1_I : (a 1).I = univ := by
    dsimp [a, sheets, A, Ray.ground]
    rw [hi₀, sequence_addIndex, addIndex_addIndex_ray, ← sequence_addIndex]
    exact logLine_I he₀ _ 1 p (θ 0)
  have hb_I : b.I = univ := by
    dsimp [b, sheets, B, Ray.companion]
    rw [hi₁, sequence_addIndex, addIndex_addIndex_ray, ← sequence_addIndex]
    exact logLine_I he₁ _ 0 p (θ 1)
  have ha0_arg : (a 0).arg = logSecants univ (a 0).pos := by
    change logSecants (a 0).I (a 0).pos = logSecants univ (a 0).pos; rw [ha0_I]
  have ha1_arg : (a 1).arg = logSecants univ (a 1).pos := by
    change logSecants (a 1).I (a 1).pos = logSecants univ (a 1).pos; rw [ha1_I]
  have hb_arg : b.arg = logSecants univ b.pos := by
    change logSecants b.I b.pos = logSecants univ b.pos; rw [hb_I]
  have ha0_pos : (a 0).pos = deck k ∘ (sheets p (θ 0) (γ x 0) 0).pos := by
    dsimp [a, sheets, A, Ray.ground]
    rw [hi₀, sequence_addIndex, addIndex_addIndex_ray, ← sequence_addIndex,
      logLine_pos he₀ _ _ ⊤ rfl, logLine_pos he₀ _ _ ⊤ rfl]
    funext t; simp [Function.comp_def, deck]; push_cast; ring
  have ha1_pos : (a 1).pos = deck k ∘ (sheets p (θ 0) (γ x 0) 1).pos := by
    dsimp [a, sheets, A, Ray.ground]
    rw [hi₀, sequence_addIndex, addIndex_addIndex_ray, ← sequence_addIndex,
      logLine_pos he₀ _ _ ⊤ rfl, logLine_pos he₀ _ _ ⊤ rfl]
    funext t; simp [Function.comp_def, deck]; push_cast; ring
  have hb_pos : b.pos = deck k ∘ (sheets p (θ 1) (γ x 1) 0).pos := by
    dsimp [b, sheets, B, Ray.companion]
    rw [hi₁, sequence_addIndex, addIndex_addIndex_ray, ← sequence_addIndex,
      logLine_pos he₁ _ _ ⊤ rfl, logLine_pos he₁ _ _ ⊤ rfl]
    funext t; simp [Function.comp_def, deck]; push_cast; ring
  have ha : ProperLine (a 0).pos := ha0_pos ▸ properLine_deck ha₀ k
  have hb : ProperLine b.pos := hb_pos ▸ properLine_deck hb₀ k
  have hc : ProperLine (a 1).pos := ha1_pos ▸ properLine_deck hc₀ k
  have hbet : range b.pos ⊆ closure (upSet (a 0).pos) ∩ closure (downSet (a 1).pos) := by
    rintro _ ⟨t, rfl⟩
    have ht := hbet₀ ⟨t, rfl⟩
    constructor
    · rw [hb_pos, ha0_pos]
      have h1 : deck k ((sheets p (θ 1) (γ x 1) 0).pos t) ∈
          (deck k) '' closure (upSet (sheets p (θ 0) (γ x 0) 0).pos) := ⟨_, ht.1, rfl⟩
      rw [← (Homeomorph.addRight ((fullTurn : ℂ) * (k : ℂ) * Complex.I)).image_closure] at h1
      have hup : (deck k) '' upSet (sheets p (θ 0) (γ x 0) 0).pos =
          upSet (deck k ∘ (sheets p (θ 0) (γ x 0) 0).pos) := by
        ext z; constructor
        · rintro ⟨w, hw, rfl⟩; exact (N29_5.deck_mem_upSet_iff ha₀ k w).2 hw
        · intro hz
          refine ⟨deck (-k) z, ?_, by rw [N29_5.deck_add, add_neg_cancel, N29_5.deck_zero]⟩
          have := (N29_5.deck_mem_upSet_iff ha₀ k (deck (-k) z)).1
          rw [N29_5.deck_add, add_neg_cancel, N29_5.deck_zero] at this
          exact this hz
      simpa [deck, Homeomorph.addRight_apply, hup] using h1
    · rw [hb_pos, ha1_pos]
      have h1 : deck k ((sheets p (θ 1) (γ x 1) 0).pos t) ∈
          (deck k) '' closure (downSet (sheets p (θ 0) (γ x 0) 1).pos) := ⟨_, ht.2, rfl⟩
      rw [← (Homeomorph.addRight ((fullTurn : ℂ) * (k : ℂ) * Complex.I)).image_closure] at h1
      have hdn : (deck k) '' downSet (sheets p (θ 0) (γ x 0) 1).pos =
          downSet (deck k ∘ (sheets p (θ 0) (γ x 0) 1).pos) := by
        ext z; constructor
        · rintro ⟨w, hw, rfl⟩; exact (N29_5.deck_mem_downSet_iff hc₀ k w).2 hw
        · intro hz
          refine ⟨deck (-k) z, ?_, by rw [N29_5.deck_add, add_neg_cancel, N29_5.deck_zero]⟩
          have := (N29_5.deck_mem_downSet_iff hc₀ k (deck (-k) z)).1
          rw [N29_5.deck_add, add_neg_cancel, N29_5.deck_zero] at this
          exact this hz
      simpa [deck, Homeomorph.addRight_apply, hdn] using h1
  intro l hl
  obtain ⟨j, hj_inc, hj_cal, hj_dom, hj_chart⟩ :=
    exists_calibrated_same_chart ha hb hc ha0_I ha1_I ha0_arg ha1_arg hbet hl
  have hj_based : j.based p (θ 0) A := ⟨hj_inc, hj_cal⟩
  obtain ⟨j_sc, hj_sc_based, hj_sc_dom, hj_sc_scaled⟩ := exists_scaled_based hj_based
  refine ⟨⟨j_sc, hj_sc_based, hj_sc_dom.trans hj_dom, hj_sc_scaled⟩,
    ⟨j, hj_based, hj_dom, hj_chart⟩, fun hcal => ?_⟩
  exact upright_of_calibrated ha hb hc ha0_I hb_I ha1_I ha0_arg hb_arg ha1_arg hbet hl hcal (hlp.2.2.2.2.2.1 l hl)

end IGBlueprint.Lib.N29_7
