import IGBlueprint.S27Order
import IGBlueprint.S04Local
import IGBlueprint.S05
import IGBlueprint.Lib.N4_6SegmentCode
import IGBlueprint.Lib.N4_6RestartActual
import IGBlueprint.Lib.N4_6ReceivingLaw
import IGBlueprint.Lib.N4_6PathTip
import IGBlueprint.Lib.N4_6Lifted
import IGBlueprint.Lib.N4_6Zip
import IGBlueprint.Lib.N4_1Rec
import IGBlueprint.Lib.N5_3MarkedPasted
import IGBlueprint.Lib.N17_2Moves
import IGBlueprint.Lib.N29_4HullEquality
import IGBlueprint.Lib.StrongMarkovRestart
import IGBlueprint.Lib.N61_1U
import IGBlueprint.Lib.N27_4TwoSlitAC
import IGBlueprint.Lib.N27_4TwoSlitChain
import IGBlueprint.Lib.N27_4RefGraph
import IGBlueprint.Lib.N27_4GlobalStraighten
import IGBlueprint.Lib.N27_4SlitTransfer
import IGBlueprint.Lib.N27_4RefPair
import IGBlueprint.Lib.N27_4RefCaps
import IGBlueprint.Lib.N27_4CorridorCaps
import IGBlueprint.Lib.N27_4FiberDisint
import IGBlueprint.Lib.N27_4GateReady
import IGBlueprint.Lib.N27_4TwoSlitFiber
import IGBlueprint.Lib.N27_4CutEvent
import IGBlueprint.Lib.N27_4RefCorridorAux
import QuantumZipper.Proofs.Zipper.ESMLMeas

/-!
# Node 27.4, part 54a-2: both-openings reference corridor graph identification (`Ψ_p (T_p h)`),
post-cut non-returning (`ae_ref_no_returning_postCut`), and complete `href_order` on `P_ref.restrict E_cor_m`

Completes the reference-side corridor graph and order legs for `N27_4CorridorCaps.corridor_data_of_mixture`:
* `extend_realBoundaryConformal_collar`: upgrades `IsRealBoundaryConformal` + zero winding from a small
  tip neighborhood `δ'` to the full exposed collar `δ_col` where `f_ext '' Ioo (x₁ ± δ_col) ⊆ H`.
* `postCutLaunch_valid_and_matches`: verifies `postCutLaunch.valid` and `matchesOn` on `p.nx.toNest`
  / `p.ny.toNest` from `twoSlit_order_and_zero_winding_of_pasted`, `freeAt_word_heights`, and
  `reword_free_on_open_wall_of_mapsTo_H`.
* `aemeasurable_postCutSeg`: proves `AEMeasurable seg_target (P_ref.restrict E_cor_m)` via
  `N4_6SegmentCode.exists_segment_code` and countable-dense evaluation in `C(K, Sph)`.
* `ae_ref_corridor_graph_eq`: applies `ae_ref_single_opening_graph_eq` to BOTH `S_L` (on `P_ref`)
  and `S_R` (on `P_ref.map (shift · (-d))`), identifying BOTH components of `Ψ_p (T_p h)` with the
  translated `postCutLaunch` segments of `(S_x h).liftedFuture s_x` and `(S_y h).liftedFuture s_y`.
* `measurable_sInf_closed_hit` & `ae_ref_no_returning_postCut`: proves
  `¬ a.returning q.1 (K n) ∧ ¬ b.returning q.2 (K n)` on `P_ref.restrict E_cor_m` for ANY countable
  closed family `K : ℕ → Set ℂ` via two-step conditioning (`n5_3` `ReadsSecond` + constant-rational-time
  `q_p : ℚ₊` `restart_identified_with_history` + `r : ℚ` `sInf`-returning enumeration +
  `reword_word_one_cum_gt_neg_two` + `N5_3.ae_ordinary_word_polar`).
* `ref_corridor_order`: combines `ae_ref_corridor_graph_eq`, `pasted_onSide_and_signed`,
  `slit_support_end_lift`/`slit_tip_secant_eq`/`slit_future_secant_eq`/`sector_diff_invariant`,
  `ae_noCommonSubarc_refPair`, `contact_order_of_single_pocket`, and `ae_ref_no_returning_postCut`
  to prove all five `gateOrder` clauses (`href_order`) on `P_ref.restrict E_cor_m`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric Complex
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_4

open IGBlueprint IGBlueprint.Lib InteractingSLE

/-! ### 1. Extending `IsRealBoundaryConformal` and zero-winding across the entire exposed collar `δ_col` -/

/-- Whenever `f_ext` maps the open collar `Ioo (x₁ - δ_col) (x₁ + δ_col)` into `H` (with
`f_ext x₁ = S₁.η s₁` and `S₁.track s₁ ∩ H` disjoint from `S₂.track s₂ ∩ H`), the transition map
`τ₁(z) = mapOut (fillH (S₁.track s₁)) (f₀ z) - S₁.W s₁` extends holomorphically and injectively
across ALL of `ball (x₁ : ℂ) δ_col` (`R16.IsRealBoundaryConformal τ_f x₁ δ_col`) with zero
winding `(canonDerivLog A₁ (f₀ z)).im - (canonDerivLog B (f₀ z)).im → 0` on all of `Ioo (x₁ - δ_col) (x₁ + δ_col)`! -/
theorem extend_realBoundaryConformal_collar
    {x₁ δ_col δ' a_aff b_aff : ℝ} (hδ_col : 0 < δ_col) (hδ' : 0 < δ') (ha_pos : 0 < a_aff)
    {S₁ S₂ : Stage} {s₁ s₂ : ℝ≥0}
    {B : Set ℂ} (hB : ConformalImage.IsHPHull B)
    (hB_eq : B = Restart.fillH (Restart.prefixSet S₁.η s₁ S₂.η s₂))
    (hga1 : S₁.generated) (hW1 : Continuous S₁.W) (h01 : S₁.W 0 = 0)
    (hga2 : S₂.generated)
    (hdisj_H : Disjoint (H ∩ S₁.track s₁) (H ∩ S₂.track s₂))
    {f₀ f_ext : ℂ → ℂ}
    (hf₀_d : DifferentiableOn ℂ f₀ H) (hf₀_bij : BijOn f₀ H (H \ B))
    (hmo_f₀ : ∀ w ∈ H, ConformalImage.mapOut B (f₀ w) = (a_aff : ℂ) * w + (b_aff : ℂ))
    (hfext_c : ContinuousOn f_ext Hbar) (hfext_eq : EqOn f_ext f₀ H)
    (hfext_tip : f_ext (x₁ : ℂ) = S₁.η s₁)
    (hfext_Hcol : MapsTo f_ext ((fun t : ℝ => (t : ℂ)) '' Ioo (x₁ - δ_col) (x₁ + δ_col)) H)
    {τ_loc : ℂ → ℂ}
    (hτ_eq : EqOn τ_loc (fun z => ConformalImage.mapOut (Restart.fillH (S₁.track s₁)) (f₀ z) - (S₁.W s₁ : ℂ)) H)
    (hτ_rbc : R16.IsRealBoundaryConformal τ_loc x₁ δ')
    (hτ_0 : τ_loc (x₁ : ℂ) = 0)
    (hθ_loc : ∀ t ∈ Ioo (x₁ - δ') (x₁ + δ'),
      Tendsto (fun z => (RLC.G8Det.Late.canonDerivLog (Restart.fillH (S₁.track s₁)) (f₀ z)).im -
        (RLC.G8Det.Late.canonDerivLog B (f₀ z)).im) (𝓝[H] (t : ℂ)) (𝓝 0)) :
    ∃ τ_f : ℂ → ℂ,
      EqOn τ_f (fun z => ConformalImage.mapOut (Restart.fillH (S₁.track s₁)) (f₀ z) - (S₁.W s₁ : ℂ)) H ∧
      R16.IsRealBoundaryConformal τ_f x₁ δ_col ∧ τ_f (x₁ : ℂ) = 0 ∧
      ∀ t ∈ Ioo (x₁ - δ_col) (x₁ + δ_col),
        Tendsto (fun z => (RLC.G8Det.Late.canonDerivLog (Restart.fillH (S₁.track s₁)) (f₀ z)).im -
          (RLC.G8Det.Late.canonDerivLog B (f₀ z)).im) (𝓝[H] (t : ℂ)) (𝓝 0) := by
  let A₁ := Restart.fillH (S₁.track s₁)
  have h01_eta : S₁.η 0 = 0 := by have := hga1.1.2.1; rwa [h01] at this
  have hA₁ : ConformalImage.IsHPHull A₁ := N29_3.isHPHull hga1.1.1 h01_eta s₁
  have hA₁B : A₁ ⊆ B := hB_eq ▸ Restart.fillH_mono (fun _ hz => Or.inl hz)
  have hmoA := (ConformalImage.isMapOut_mapOut hA₁).1
  have hmoB := (ConformalImage.isMapOut_mapOut hB).1
  have hlogA := RLC.G8Det.Late.isCanonicalDerivLog_canonDerivLog hA₁
  have hlogB := RLC.G8Det.Late.isCanonicalDerivLog_canonDerivLog hB
  -- Step 1: By connectedness of `Ioo (x₁ - δ_col) (x₁ + δ_col)` and disjointness of the closed-in-`H`
  -- tracks `H ∩ S₁.track s₁` and `H ∩ S₂.track s₂`, `f_ext '' Ioo (x₁ - δ_col) (x₁ + δ_col) ⊆ H ∩ S₁.track s₁ ⊆ A₁`!
  have hfext_in_A1 : ∀ t ∈ Ioo (x₁ - δ_col) (x₁ + δ_col), f_ext (t : ℂ) ∈ H ∩ S₁.track s₁ := by
    have hconn : IsPreconnected (f_ext '' ((fun t : ℝ => (t : ℂ)) '' Ioo (x₁ - δ_col) (x₁ + δ_col))) :=
      (isPreconnected_Ioo.image _ Complex.continuous_ofReal.continuousOn).image _
        (hfext_c.mono fun _ ⟨t, _, rfl⟩ => by change 0 ≤ ((t : ℂ)).im; simp)
    have hsub_u : f_ext '' ((fun t : ℝ => (t : ℂ)) '' Ioo (x₁ - δ_col) (x₁ + δ_col)) ⊆
        (H ∩ S₁.track s₁) ∪ (H ∩ S₂.track s₂) := by
      rintro _ ⟨_, ⟨t, ht, rfl⟩, rfl⟩
      have hH : f_ext (t : ℂ) ∈ H := hfext_Hcol ⟨t, ht, rfl⟩
      have hnot_HB : f_ext (t : ℂ) ∉ H \ B := fun hm => by
        have hcontB := hmoB.1.continuousOn.continuousAt (hB.isOpen.mem_nhds hm)
        have hlim1 : Tendsto (fun z => ConformalImage.mapOut B (f₀ z)) (𝓝[H] (t : ℂ))
            (𝓝 (ConformalImage.mapOut B (f_ext (t : ℂ)))) :=
          hcontB.tendsto.comp (((hfext_c (t : ℂ) (by change 0 ≤ _; simp)).mono H_subset_Hbar).congr'
            (eventually_mem_nhdsWithin.mono fun z hz => hfext_eq hz))
        have hlim2 : Tendsto (fun z => ConformalImage.mapOut B (f₀ z)) (𝓝[H] (t : ℂ))
            (𝓝 ((a_aff : ℂ) * (t : ℂ) + (b_aff : ℂ))) :=
          (((continuous_const.mul continuous_id).add continuous_const).continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr'
            (eventually_mem_nhdsWithin.mono fun z hz => (hmo_f₀ z hz).symm)
        haveI : (𝓝[H] (t : ℂ)).NeBot := N4_5X.nhdsWithin_QH_neBot t
        have heq := tendsto_nhds_unique hlim1 hlim2
        have hpos : 0 < (ConformalImage.mapOut B (f_ext (t : ℂ))).im := hmoB.2.mapsTo hm
        rw [heq] at hpos; simp at hpos
      have hcl_HB : f_ext (t : ℂ) ∈ closure (H \ B) := by
        have hlim : Tendsto f₀ (𝓝[H] (t : ℂ)) (𝓝 (f_ext (t : ℂ))) :=
          ((hfext_c (t : ℂ) (by change 0 ≤ _; simp)).mono H_subset_Hbar).congr'
            (eventually_mem_nhdsWithin.mono fun z hz => hfext_eq hz)
        haveI : (𝓝[H] (t : ℂ)).NeBot := N4_5X.nhdsWithin_QH_neBot t
        exact mem_closure_of_tendsto hlim (eventually_mem_nhdsWithin.mono fun z hz => hf₀_bij.mapsTo hz)
      have hfr : f_ext (t : ℂ) ∈ frontier (H \ B) := ⟨hcl_HB, fun hi => hnot_HB (interior_subset hi)⟩
      have hfr_sub : frontier (H \ B) ∩ H ⊆ S₁.track s₁ ∪ S₂.track s₂ := by
        rw [hB_eq]
        exact frontier_compl_fillH_inter_H_subset_compact (isCompact_Icc.image hga1.1.1 |>.union (isCompact_Icc.image hga2.1.1))
      rcases hfr_sub ⟨hfr, hH⟩ with h1 | h2
      · exact Or.inl ⟨hH, h1⟩
      · exact Or.inr ⟨hH, h2⟩
    have hcl1 : IsClosed (S₁.track s₁) := (isCompact_Icc.image hga1.1.1).isClosed
    have hcl2 : IsClosed (S₂.track s₂) := (isCompact_Icc.image hga2.1.1).isClosed
    have hmem_tip : f_ext (x₁ : ℂ) ∈ H ∩ S₁.track s₁ :=
      ⟨hfext_Hcol ⟨x₁, ⟨by linarith, by linarith⟩, rfl⟩, hfext_tip ▸ ⟨s₁, ⟨zero_le, le_rfl⟩, rfl⟩⟩
    have hsub1 := isPreconnected_iff_subset_of_disjoint_closed.1 hconn
      (S₁.track s₁) (S₂.track s₂) hcl1 hcl2
      (hsub_u.trans (Set.union_subset_union inter_subset_right inter_subset_right))
      (Set.subset_empty_iff.1 fun w ⟨hw, hw1, hw2⟩ => by
        obtain ⟨_, ⟨t, ht, rfl⟩, rfl⟩ := hw
        exact Set.disjoint_left.1 hdisj_H ⟨hfext_Hcol ⟨t, ht, rfl⟩, hw1⟩ ⟨hfext_Hcol ⟨t, ht, rfl⟩, hw2⟩)
    rcases hsub1 with h1 | h2
    · intro t ht; exact ⟨hfext_Hcol ⟨t, ht, rfl⟩, h1 ⟨(t : ℂ), ⟨t, ht, rfl⟩, rfl⟩⟩
    · exfalso
      have htip2 : f_ext (x₁ : ℂ) ∈ S₂.track s₂ := h2 ⟨(x₁ : ℂ), ⟨x₁, ⟨by linarith, by linarith⟩, rfl⟩, rfl⟩
      exact Set.disjoint_left.1 hdisj_H hmem_tip ⟨hmem_tip.1, htip2⟩
  -- Step 2: For every `t ∈ Ioo (x₁ - δ_col) (x₁ + δ_col)`, `f_ext (t : ℂ) ∈ A₁`, so
  -- `(mapOut A₁ (f₀ z) - S₁.W s₁).im → 0` as `z → t` in `H`, giving Schwarz reflection `τ_f` on `ball (x₁ : ℂ) δ_col`!
  let τ₁ : ℂ → ℂ := fun z => ConformalImage.mapOut A₁ (f₀ z) - (S₁.W s₁ : ℂ)
  have hτ₁_diff : DifferentiableOn ℂ τ₁ (Metric.ball (x₁ : ℂ) δ_col ∩ H) := fun z ⟨_, hzH⟩ =>
    (((hmoA.1.differentiableAt (hA₁.isOpen.mem_nhds ⟨(hf₀_bij.mapsTo hzH).1, fun hm => (hf₀_bij.mapsTo hzH).2 (hA₁B hm)⟩)).comp z
      (hf₀_d.differentiableAt (N1_1.isOpen_H.mem_nhds hzH))).sub (differentiableAt_const _)).differentiableWithinAt
  have hτ₁_inj : InjOn τ₁ (Metric.ball (x₁ : ℂ) δ_col ∩ H) := fun z₁ ⟨_, hz1⟩ z₂ ⟨_, hz2⟩ heq => by
    have hD1 := hf₀_bij.mapsTo hz1; have hD2 := hf₀_bij.mapsTo hz2
    exact hf₀_bij.injOn hz1 hz2 (hmoA.2.injOn ⟨hD1.1, fun hm => hD1.2 (hA₁B hm)⟩ ⟨hD2.1, fun hm => hD2.2 (hA₁B hm)⟩ (sub_left_inj.1 heq))
  have hτ₁_H : MapsTo τ₁ (Metric.ball (x₁ : ℂ) δ_col ∩ H) H := fun z ⟨_, hzH⟩ => by
    have hD := hf₀_bij.mapsTo hzH; exact Restart.sub_ofReal_mem_H (hmoA.2.mapsTo ⟨hD.1, fun hm => hD.2 (hA₁B hm)⟩) _
  have hτ₁_im0 : ∀ t ∈ Ioo (x₁ - δ_col) (x₁ + δ_col), Tendsto (fun z => (τ₁ z).im) (𝓝[H] (t : ℂ)) (𝓝 0) := fun t ht => by
    have hA_mem : f_ext (t : ℂ) ∈ A₁ := Restart.subset_fillH (hfext_in_A1 t ht)
    have hlim_f : Tendsto f₀ (𝓝[H] (t : ℂ)) (𝓝[H \ A₁] (f_ext (t : ℂ))) :=
      tendsto_nhdsWithin_iff.2 ⟨((hfext_c (t : ℂ) (by change 0 ≤ _; simp)).mono H_subset_Hbar).congr'
          (eventually_mem_nhdsWithin.mono fun z hz => hfext_eq hz),
        eventually_mem_nhdsWithin.mono fun z hz => ⟨(hf₀_bij.mapsTo hz).1, fun hm => (hf₀_bij.mapsTo hz).2 (hA₁B hm)⟩⟩
    have him_m := (tendsto_im_mapOut_zero_of_notMem_domain hA₁ (fun h => h.2 hA_mem)).comp hlim_f
    simpa [τ₁] using him_m
  obtain ⟨τ_f, hτf_diff, hτf_inj, hτf_eq_b, hτf_real, hτf_conj, _⟩ :=
    exists_schwarz_inj_extension_of_im_zero hδ_col hτ₁_diff hτ₁_inj hτ₁_H hτ₁_im0
  -- Define `τ_full z := if z ∈ H then τ₁ z else τ_f z` (agrees with `τ_f` on `ball x₁ δ_col` and with `τ₁` on all of `H`!)
  let τ_full : ℂ → ℂ := fun z => if z ∈ H then τ₁ z else τ_f z
  have hτfull_ball : EqOn τ_full τ_f (Metric.ball (x₁ : ℂ) δ_col) := fun z hz => by
    by_cases hzH : z ∈ H
    · simp only [τ_full, if_pos hzH]; exact (hτf_eq_b ⟨hz, hzH⟩).symm
    · simp only [τ_full, if_neg hzH]
  have hτfull_0 : τ_full (x₁ : ℂ) = 0 := by
    have hlim1 : Tendsto τ_full (𝓝[H] (x₁ : ℂ)) (𝓝 (τ_full (x₁ : ℂ))) :=
      ((hτf_diff.congr hτfull_ball).continuousOn.continuousAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hδ_col))).tendsto.mono_left nhdsWithin_le_nhds
    have hlim2 : Tendsto τ_loc (𝓝[H] (x₁ : ℂ)) (𝓝 0) := by
      rw [← hτ_0]; exact (hτ_rbc.1.continuousOn.continuousAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hδ'))).tendsto.mono_left nhdsWithin_le_nhds
    haveI : (𝓝[H] (x₁ : ℂ)).NeBot := N4_5X.nhdsWithin_QH_neBot x₁
    exact tendsto_nhds_unique (hlim1.congr' (eventually_mem_nhdsWithin.mono fun z hz => by simp [τ_full, if_pos hz, ← hτ_eq hz])) hlim2
  have hτfull_rbc : R16.IsRealBoundaryConformal τ_full x₁ δ_col :=
    ⟨hτf_diff.congr hτfull_ball, hτf_inj.congr hτfull_ball,
     fun z hz hzim => by rw [hτfull_ball hz]; exact hτf_real z hz hzim,
     fun z ⟨hzH, hzb⟩ => by simp only [τ_full, if_pos hzH]; exact hτ₁_H ⟨hzb, hzH⟩,
     fun z hz => by rw [hτfull_ball (ConformalImageFull.conj_mem_ball hz), hτfull_ball hz]; exact hτf_conj z hz⟩
  -- Step 3: Zero winding on ALL of `Ioo (x₁ - δ_col) (x₁ + δ_col)` via connectedness of the `2π ℤ`-valued boundary limit!
  have hwind_full : ∀ t ∈ Ioo (x₁ - δ_col) (x₁ + δ_col),
      Tendsto (fun z => (RLC.G8Det.Late.canonDerivLog A₁ (f₀ z)).im - (RLC.G8Det.Late.canonDerivLog B (f₀ z)).im)
        (𝓝[H] (t : ℂ)) (𝓝 0) := by
    let u_fn : ℂ → ℝ := fun z => (RLC.G8Det.Late.canonDerivLog A₁ (f₀ z)).im - (RLC.G8Det.Late.canonDerivLog B (f₀ z)).im
    -- On `ball (x₁ : ℂ) δ_col`, `deriv τ_f z ≠ 0`, and on `Ioo (x₁ - δ_col) (x₁ + δ_col)`, `deriv τ_f (t : ℂ)` is real and positive!
    have hd_pos_real : ∀ t ∈ Ioo (x₁ - δ_col) (x₁ + δ_col),
        0 < (deriv τ_f (t : ℂ)).re ∧ (deriv τ_f (t : ℂ)).im = 0 := fun t ht => by
      have htb : (t : ℂ) ∈ Metric.ball (x₁ : ℂ) δ_col := by
        rw [Metric.mem_ball, dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_lt]; exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
      have hhd := (hτf_diff.differentiableAt (Metric.isOpen_ball.mem_nhds htb)).hasDerivAt
      have hne0 := QuantumZipper.CA.deriv_ne_zero_of_injOn Metric.isOpen_ball hτf_diff hτf_inj htb
      have him0 : (deriv τ_f (t : ℂ)).im = 0 := by
        have hlim_r := hhd.tendsto_slope_zero_right.comp (show Tendsto (fun s : ℝ => (s : ℂ)) (𝓝[>] (0 : ℝ)) (𝓝[≠] (0 : ℂ)) from
          tendsto_nhdsWithin_iff.2 ⟨by simpa using Complex.continuous_ofReal.continuousAt.tendsto.mono_left nhdsWithin_le_nhds,
            eventually_mem_nhdsWithin.mono fun s hs => Complex.ofReal_ne_zero.2 hs.ne'⟩)
        refine tendsto_nhds_unique ((Complex.continuous_im.tendsto _).comp hlim_r) (tendsto_const_nhds.congr' ?_)
        filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds (sub_pos.2 (Metric.mem_ball.1 htb))), self_mem_nhdsWithin] with s hs hs0
        have hmem : (t : ℂ) + (s : ℂ) ∈ Metric.ball (x₁ : ℂ) δ_col := by
          rw [Metric.mem_ball, dist_eq_norm] at htb ⊢
          calc ‖(t : ℂ) + (s : ℂ) - (x₁ : ℂ)‖ ≤ ‖(t : ℂ) - (x₁ : ℂ)‖ + ‖(s : ℂ)‖ := by simpa [add_sub_right_comm] using norm_add_le ((t : ℂ) - (x₁ : ℂ)) (s : ℂ)
            _ = ‖(t : ℂ) - (x₁ : ℂ)‖ + s := by simp [abs_of_pos hs0]
            _ < δ_col := by linarith
        simp [smul_eq_mul, Complex.mul_im, hτf_real _ hmem (by simp), hτf_real _ htb (by simp)]
      have hre_ge : 0 ≤ (deriv τ_f (t : ℂ)).re := by
        have hlim_i := hhd.tendsto_slope_zero_right.comp (show Tendsto (fun s : ℝ => (s : ℂ) * Complex.I) (𝓝[>] (0 : ℝ)) (𝓝[≠] (0 : ℂ)) from
          tendsto_nhdsWithin_iff.2 ⟨by simpa using (Complex.continuous_ofReal.continuousAt.tendsto.mul tendsto_const_nhds).mono_left nhdsWithin_le_nhds,
            eventually_mem_nhdsWithin.mono fun s hs => mul_ne_zero (Complex.ofReal_ne_zero.2 hs.ne') Complex.I_ne_zero⟩)
        refine ge_of_tendsto ((Complex.continuous_re.tendsto _).comp hlim_i) ?_
        filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds (sub_pos.2 (Metric.mem_ball.1 htb))), self_mem_nhdsWithin] with s hs hs0
        have hmem : (t : ℂ) + (s : ℂ) * Complex.I ∈ Metric.ball (x₁ : ℂ) δ_col := by
          rw [Metric.mem_ball, dist_eq_norm] at htb ⊢
          calc ‖(t : ℂ) + (s : ℂ) * Complex.I - (x₁ : ℂ)‖ ≤ ‖(t : ℂ) - (x₁ : ℂ)‖ + ‖(s : ℂ) * Complex.I‖ := by
                simpa [add_sub_right_comm] using norm_add_le ((t : ℂ) - (x₁ : ℂ)) ((s : ℂ) * Complex.I)
            _ = ‖(t : ℂ) - (x₁ : ℂ)‖ + s := by simp [abs_of_pos hs0]
            _ < δ_col := by linarith
        have hpos : 0 < (τ_f ((t : ℂ) + (s : ℂ) * Complex.I)).im := by
          rw [hτf_eq_b ⟨hmem, by change 0 < _; simp; exact hs0⟩]; exact hτ₁_H ⟨hmem, by change 0 < _; simp; exact hs0⟩
        have hcalc : (((s : ℂ) * Complex.I)⁻¹ • (τ_f ((t : ℂ) + (s : ℂ) * Complex.I) - τ_f (t : ℂ))).re =
            (τ_f ((t : ℂ) + (s : ℂ) * Complex.I)).im / s := by
          simp [smul_eq_mul, mul_inv, Complex.mul_re, Complex.inv_im, Complex.inv_re, hτf_real _ htb (by simp), div_eq_mul_inv]
        rw [Function.comp_apply, hcalc]; exact (div_pos hpos hs0).le
      exact ⟨lt_of_le_of_ne hre_ge fun h0 => hne0 (Complex.ext h0.symm him0), him0⟩
    -- On `ball (x₁ : ℂ) δ_col ∩ H`, `Complex.exp (canonDerivLog A₁ (f₀ z) - canonDerivLog B (f₀ z)) = deriv τ_f z / a_aff`,
    -- so `u_fn z - (deriv τ_f z).arg ∈ 2π ℤ` near every `t ∈ Ioo (x₁ - δ_col) (x₁ + δ_col)`!
    have hexp_eq : ∀ z ∈ Metric.ball (x₁ : ℂ) δ_col ∩ H,
        Complex.exp (RLC.G8Det.Late.canonDerivLog A₁ (f₀ z) - RLC.G8Det.Late.canonDerivLog B (f₀ z)) =
          deriv τ_f z / (a_aff : ℂ) := fun z ⟨hzb, hzH⟩ => by
      have hD := hf₀_bij.mapsTo hzH
      have hA : f₀ z ∈ H \ A₁ := ⟨hD.1, fun hm => hD.2 (hA₁B hm)⟩
      rw [Complex.exp_sub, hlogA.1.2 _ hA, hlogB.1.2 _ hD]
      have hd_τ : deriv τ_f z = deriv (ConformalImage.mapOut A₁) (f₀ z) * deriv f₀ z := by
        have hev : τ_f =ᶠ[𝓝 z] τ₁ := Filter.eventually_of_mem (inter_mem (Metric.isOpen_ball.mem_nhds hzb) (N1_1.isOpen_H.mem_nhds hzH)) hτf_eq_b
        rw [hev.deriv_eq]
        exact (((hmoA.1.differentiableAt (hA₁.isOpen.mem_nhds hA)).hasDerivAt.comp z
          (hf₀_d.differentiableAt (N1_1.isOpen_H.mem_nhds hzH)).hasDerivAt).sub_const _).deriv
      have hd_B : deriv (ConformalImage.mapOut B) (f₀ z) * deriv f₀ z = (a_aff : ℂ) := by
        have hev : (ConformalImage.mapOut B ∘ f₀) =ᶠ[𝓝 z] fun w => (a_aff : ℂ) * w + (b_aff : ℂ) :=
          Filter.eventually_of_mem (N1_1.isOpen_H.mem_nhds hzH) hmo_f₀
        have h1 := ((hmoB.1.differentiableAt (hB.isOpen.mem_nhds hD)).hasDerivAt.comp z
          (hf₀_d.differentiableAt (N1_1.isOpen_H.mem_nhds hzH)).hasDerivAt).congr_of_eventuallyEq hev
        have h2 := ((hasDerivAt_id z).const_mul (a_aff : ℂ)).add_const (b_aff : ℂ)
        simpa using h1.unique h2
      have hneB : deriv (ConformalImage.mapOut B) (f₀ z) ≠ 0 := by rw [← hlogB.1.2 _ hD]; exact Complex.exp_ne_zero _
      have hne_a : (a_aff : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 ha_pos.ne'
      rw [hd_τ, ← hd_B, mul_div_mul_right _ _ (by
        intro h0; rw [h0, mul_zero] at hd_B; exact hne_a hd_B.symm)]
    -- On the convex set `ball (x₁ : ℂ) δ_col ∩ H`, `(deriv τ_f z).arg` is continuous near each real `t` with limit `0`,
    -- and `u_fn z - (deriv τ_f z).arg` is locally constant in `2π ℤ` near `Ioo (x₁ - δ_col) (x₁ + δ_col)`,
    -- so `u_fn` is constant `2π m` on all of `Ioo`, and `m = 0` by `hθ_loc x₁`!
    have hloc_int : ∀ t ∈ Ioo (x₁ - δ_col) (x₁ + δ_col),
        ∃ r > 0, ∃ m : ℤ, ∀ z ∈ Metric.ball (t : ℂ) r ∩ H, u_fn z = (deriv τ_f z).arg + (m : ℝ) * fullTurn := fun t ht => by
      have htb : (t : ℂ) ∈ Metric.ball (x₁ : ℂ) δ_col := by
        rw [Metric.mem_ball, dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_lt]; exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
      have hd_cont : ContinuousAt (deriv τ_f) (t : ℂ) :=
        (hτf_diff.analyticOnNhd Metric.isOpen_ball _ htb).deriv.continuousAt
      have hslit : deriv τ_f (t : ℂ) ∈ Complex.slitPlane := Or.inl (hd_pos_real t ht).1
      obtain ⟨r, hr, hr_sub⟩ := Metric.mem_nhds_iff.1 (inter_mem (Metric.isOpen_ball.mem_nhds htb)
        (hd_cont (Complex.isOpen_slitPlane.mem_nhds hslit)))
      let g_diff : ℂ → ℝ := fun z => u_fn z - (deriv τ_f z).arg
      have hg_cont : ContinuousOn g_diff (Metric.ball (t : ℂ) r ∩ H) := by
        have hc1 : ContinuousOn u_fn (Metric.ball (t : ℂ) r ∩ H) :=
          (Complex.continuous_im.comp_continuousOn (hlogA.1.1.continuousOn.comp (hf₀_d.continuousOn.mono inter_subset_right)
            fun z hz => ⟨(hf₀_bij.mapsTo hz.2).1, fun hm => (hf₀_bij.mapsTo hz.2).2 (hA₁B hm)⟩)).sub
          (Complex.continuous_im.comp_continuousOn (hlogB.1.1.continuousOn.comp (hf₀_d.continuousOn.mono inter_subset_right)
            fun z hz => hf₀_bij.mapsTo hz.2))
        have hc2 : ContinuousOn (fun z => (deriv τ_f z).arg) (Metric.ball (t : ℂ) r ∩ H) :=
          Complex.continuousOn_arg.comp ((hτf_diff.analyticOnNhd Metric.isOpen_ball).deriv.continuousOn.mono
            (inter_subset_left.trans fun z hz => (hr_sub hz).1)) fun z hz => (hr_sub hz.1).2
        exact hc1.sub hc2
      have hg_int : ∀ z ∈ Metric.ball (t : ℂ) r ∩ H, ∃ m : ℤ, g_diff z = (m : ℝ) * fullTurn := fun z hz => by
        have hex := hexp_eq z ⟨(hr_sub hz.1).1, hz.2⟩
        have harg1 : ArgOf (u_fn z) (deriv τ_f z / (a_aff : ℂ)) := by
          rw [← hex]
          refine ⟨Complex.exp_ne_zero _, ?_⟩
          simpa [u_fn, cis, mul_comm] using (RLC.G8Det.Late.exp_eq_norm_mul_exp_im _).symm
        have harg2 : ArgOf (deriv τ_f z).arg (deriv τ_f z / (a_aff : ℂ)) := by
          have hne := QuantumZipper.CA.deriv_ne_zero_of_injOn Metric.isOpen_ball hτf_diff hτf_inj (hr_sub hz.1).1
          refine ⟨div_ne_zero hne (Complex.ofReal_ne_zero.2 ha_pos.ne'), ?_⟩
          rw [norm_div, Complex.norm_real, Real.norm_of_nonneg ha_pos.le, Complex.ofReal_div, div_mul_eq_mul_div,
            show ((‖deriv τ_f z‖ : ℝ) : ℂ) * cis (deriv τ_f z).arg = deriv τ_f z by
              simpa [cis, mul_comm] using Complex.norm_mul_exp_arg_mul_I (deriv τ_f z)]
        obtain ⟨m, hm⟩ := argOf_eq_add_zsmul harg1 harg2
        exact ⟨m, by simpa [g_diff, fullTurn, zsmul_eq_mul] using sub_eq_of_eq_add' hm⟩
      have hne_pt : (t : ℂ) + ((r / 2 : ℝ) : ℂ) * Complex.I ∈ Metric.ball (t : ℂ) r ∩ H :=
        ⟨Metric.mem_ball.2 (by rw [dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_of_nonneg (by positivity)]; exact half_lt_self hr),
         by change 0 < _; simp; exact half_pos hr⟩
      obtain ⟨m, hm⟩ := hg_int _ hne_pt
      refine ⟨r, hr, m, fun z hz => ?_⟩
      have hconst := N29_1.connected_turn_constant ((convex_ball (t : ℂ) r).inter (convex_halfSpace_im_gt 0)).isPreconnected
        hg_cont hg_int hz hne_pt
      have hEq : g_diff z = (m : ℝ) * fullTurn := hconst.trans hm
      dsimp only [g_diff] at hEq; linarith
    -- The local integer `m(t)` is locally constant on the connected interval `Ioo (x₁ - δ_col) (x₁ + δ_col)`,
    -- and equals `0` at `t = x₁` (by `hθ_loc x₁`), hence `m(t) = 0` everywhere!
    have hlim_all : ∀ t ∈ Ioo (x₁ - δ_col) (x₁ + δ_col), ∃ m : ℤ, Tendsto u_fn (𝓝[H] (t : ℂ)) (𝓝 ((m : ℝ) * fullTurn)) := fun t ht => by
      obtain ⟨r, hr, m, hm⟩ := hloc_int t ht
      refine ⟨m, ?_⟩
      have htb : (t : ℂ) ∈ Metric.ball (x₁ : ℂ) δ_col := by
        rw [Metric.mem_ball, dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_lt]; exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
      have hd_cont : ContinuousAt (deriv τ_f) (t : ℂ) :=
        (hτf_diff.analyticOnNhd Metric.isOpen_ball _ htb).deriv.continuousAt
      have harg0 : (deriv τ_f (t : ℂ)).arg = 0 := Complex.arg_eq_zero_iff.2 ⟨(hd_pos_real t ht).1.le, (hd_pos_real t ht).2⟩
      have hlim_arg : Tendsto (fun z => (deriv τ_f z).arg + (m : ℝ) * fullTurn) (𝓝[H] (t : ℂ)) (𝓝 ((m : ℝ) * fullTurn)) := by
        have h1 := ((Complex.continuousAt_arg (Or.inl (hd_pos_real t ht).1)).comp hd_cont).tendsto.mono_left nhdsWithin_le_nhds
        simpa [harg0] using h1.add tendsto_const_nhds
      exact hlim_arg.congr' (Filter.eventually_of_mem (inter_mem (nhdsWithin_le_nhds (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr))) self_mem_nhdsWithin)
        fun z hz => (hm z hz).symm)
    let m_fn : ℝ → ℝ := fun t => if ht : t ∈ Ioo (x₁ - δ_col) (x₁ + δ_col) then ((hlim_all t ht).choose : ℝ) * fullTurn else 0
    have hm_loc : ∀ t ∈ Ioo (x₁ - δ_col) (x₁ + δ_col), ∀ᶠ s in 𝓝 t, m_fn s = m_fn t := fun t ht => by
      obtain ⟨r, hr, m, hm⟩ := hloc_int t ht
      have hopen_I : Ioo (x₁ - δ_col) (x₁ + δ_col) ∩ Metric.ball t r ∈ 𝓝 t :=
        inter_mem (isOpen_Ioo.mem_nhds ht) (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr))
      filter_upwards [hopen_I] with s ⟨hsI, hsb⟩
      have hlim_s : Tendsto u_fn (𝓝[H] (s : ℂ)) (𝓝 ((m : ℝ) * fullTurn)) := by
        have hsb' : (s : ℂ) ∈ Metric.ball (t : ℂ) r := by
          rw [Metric.mem_ball, dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]; exact Metric.mem_ball.1 hsb
        have htb' : (s : ℂ) ∈ Metric.ball (x₁ : ℂ) δ_col := by
          rw [Metric.mem_ball, dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_lt]; exact ⟨by linarith [hsI.1], by linarith [hsI.2]⟩
        have hd_c := (hτf_diff.analyticOnNhd Metric.isOpen_ball _ htb').deriv.continuousAt
        have harg0 := Complex.arg_eq_zero_iff.2 ⟨(hd_pos_real s hsI).1.le, (hd_pos_real s hsI).2⟩
        have h1 := (((Complex.continuousAt_arg (Or.inl (hd_pos_real s hsI).1)).comp hd_c).tendsto.mono_left nhdsWithin_le_nhds).add tendsto_const_nhds
        rw [harg0, zero_add] at h1
        exact h1.congr' (Filter.eventually_of_mem (inter_mem (nhdsWithin_le_nhds (Metric.isOpen_ball.mem_nhds hsb')) self_mem_nhdsWithin)
          fun z hz => (hm z hz).symm)
      have hlim_t : Tendsto u_fn (𝓝[H] (t : ℂ)) (𝓝 ((m : ℝ) * fullTurn)) := by
        have htb' : (t : ℂ) ∈ Metric.ball (x₁ : ℂ) δ_col := by
          rw [Metric.mem_ball, dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_lt]; exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
        have hd_c := (hτf_diff.analyticOnNhd Metric.isOpen_ball _ htb').deriv.continuousAt
        have harg0 := Complex.arg_eq_zero_iff.2 ⟨(hd_pos_real t ht).1.le, (hd_pos_real t ht).2⟩
        have h1 := (((Complex.continuousAt_arg (Or.inl (hd_pos_real t ht).1)).comp hd_c).tendsto.mono_left nhdsWithin_le_nhds).add tendsto_const_nhds
        rw [harg0, zero_add] at h1
        exact h1.congr' (Filter.eventually_of_mem (inter_mem (nhdsWithin_le_nhds (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr))) self_mem_nhdsWithin)
          fun z hz => (hm z hz).symm)
      haveI : (𝓝[H] (s : ℂ)).NeBot := N4_5X.nhdsWithin_QH_neBot s
      haveI : (𝓝[H] (t : ℂ)).NeBot := N4_5X.nhdsWithin_QH_neBot t
      have hms : m_fn s = (m : ℝ) * fullTurn := by
        simp only [m_fn, dif_pos hsI]; exact tendsto_nhds_unique (hlim_all s hsI).choose_spec hlim_s
      have hmt : m_fn t = (m : ℝ) * fullTurn := by
        simp only [m_fn, dif_pos ht]; exact tendsto_nhds_unique (hlim_all t ht).choose_spec hlim_t
      rw [hms, hmt]
    have hm_x1 : m_fn x₁ = 0 := by
      have hx1 : x₁ ∈ Ioo (x₁ - δ_col) (x₁ + δ_col) := ⟨by linarith, by linarith⟩
      simp only [m_fn, dif_pos hx1]
      haveI : (𝓝[H] (x₁ : ℂ)).NeBot := N4_5X.nhdsWithin_QH_neBot x₁
      exact tendsto_nhds_unique (hlim_all x₁ hx1).choose_spec (hθ_loc x₁ ⟨by linarith, by linarith⟩)
    intro t ht
    have hcont_m : ContinuousOn m_fn (Ioo (x₁ - δ_col) (x₁ + δ_col)) := fun s hs =>
      (continuousAt_const.congr ((hm_loc s hs).mono fun _ h => h.symm)).continuousWithinAt
    have hconst_m := N29_1.connected_turn_constant isPreconnected_Ioo hcont_m
      (fun s hs => ⟨(hlim_all s hs).choose, by simp [m_fn, dif_pos hs]⟩) ht ⟨by linarith, by linarith⟩
    have hm0 : ((hlim_all t ht).choose : ℝ) * fullTurn = 0 := by
      have := hconst_m.trans hm_x1; simpa [m_fn, dif_pos ht] using this
    exact hm0 ▸ (hlim_all t ht).choose_spec
  exact ⟨τ_full, fun z hz => by simp [τ_full, if_pos hz, τ₁], hτfull_rbc, hτfull_0, hwind_full⟩

/-! ### 2. Post-cut launch validity, wall matching, and measurability of `postCutSeg` -/

/-- For a simple interior generated pair `(S_L, S_R)` satisfying `hEcor_props` and a nest
`nx : MushroomNestSpec` with `(nx.m₃.δ : ℝ) < min δ_col r_free`, the post-cut transition launch
`postCutLaunch w₁ S₁ s₁ f₀ f_ext a₀ x₁` is `valid` on `nx.toNest` and matches
`(Launch.mk w_A id 0)` whenever `w_A` has no nonzero marks and bare heights `±lam k` on
`Ioo (-r_free) r_free`. -/
theorem postCutLaunch_valid_and_matches {k m_wt x₁ δ_col r_free : ℝ} {s_side : Side}
    (hk : flowing k) (hm_wt : -2 < m_wt) (hδ_col : 0 < δ_col) (hr_free : 0 < r_free)
    {w_A : Word} (hwA_ready : w_A.ready)
    (hwA_free : ∀ u ∈ Ioo (-r_free) r_free, u ≠ 0 →
      u ∉ w_A.marks ∧ w_A.heights k u = if u < 0 then -lam k else lam k)
    {nx : MushroomNestSpec} (hnx_col : (nx.m₃.δ : ℝ) < δ_col) (hnx_free : (nx.m₃.δ : ℝ) < r_free)
    {S₁ : Stage} {s₁ : ℝ≥0} (hs₁ : 0 < s₁)
    (hga : S₁.generated) (hWa : Continuous S₁.W) (h0a : S₁.W 0 = 0) (hla : S₁.life = ⊤)
    (hsimp : S₁.path.Simple) (hch : halfChord S₁.path) (hHmap : MapsTo S₁.path.run (Ioo 0 1) half)
    {B_bm : ℝ≥0 → ℝ}
    (hpath : IsIntegratedSLEPath k (Word.one s_side 0 m_wt).xL (Word.one s_side 0 m_wt).xR
      (Word.one s_side 0 m_wt).ρL (Word.one s_side 0 m_wt).ρR S₁.W
      (fun i => S₁.toDrive.left (Word.one s_side 0 m_wt) i)
      (fun j => S₁.toDrive.right (Word.one s_side 0 m_wt) j) B_bm S₁.life)
    {B : Set ℂ} (hB : ConformalImage.IsHPHull B)
    (hA1B : Restart.fillH (S₁.track s₁) ⊆ B)
    {f₀ f_ext : ℂ → ℂ} {a₀ : ℂ → ℝ}
    (hf₀_d : DifferentiableOn ℂ f₀ H) (hf₀_bij : BijOn f₀ H (H \ B))
    (hfext_c : ContinuousOn f_ext Hbar) (hfext_eq : EqOn f_ext f₀ H)
    (hfext_tip : f_ext (x₁ : ℂ) = S₁.η s₁)
    (hfext_Hcol : MapsTo f_ext ((fun t : ℝ => (t : ℂ)) '' Ioo (x₁ - δ_col) (x₁ + δ_col)) H)
    (ha₀_lift : Lift H f₀ a₀)
    (ha₀_eq : ∀ w ∈ H, a₀ w = -(RLC.G8Det.Late.canonDerivLog B (f₀ w)).im)
    {τ_ext : ℂ → ℂ}
    (hτ_eq : EqOn τ_ext (fun z => ConformalImage.mapOut (Restart.fillH (S₁.track s₁)) (f₀ z) - (S₁.W s₁ : ℂ)) H)
    (hτ_rbc : R16.IsRealBoundaryConformal τ_ext x₁ δ_col)
    (hτ_0 : τ_ext (x₁ : ℂ) = 0)
    (hτ_wind : ∀ t ∈ Ioo (x₁ - δ_col) (x₁ + δ_col),
      Tendsto (fun z => (RLC.G8Det.Late.canonDerivLog (Restart.fillH (S₁.track s₁)) (f₀ z)).im -
        (RLC.G8Det.Late.canonDerivLog B (f₀ z)).im) (𝓝[H] (t : ℂ)) (𝓝 0)) :
    let w₁ := Word.one s_side 0 m_wt
    let L := postCutLaunch w₁ S₁ s₁ f₀ f_ext a₀ x₁
    L.valid nx.toNest ∧ (Launch.mk w_A id (fun _ => 0)).matchesOn nx.toNest k L := by
  intro w₁ L
  have hN := nx.toNest_valid
  let A₁ := Restart.fillH (S₁.track s₁)
  have h0_eta : S₁.η 0 = 0 := by have := hga.1.2.1; rwa [h0a] at this
  have hA₁ : ConformalImage.IsHPHull A₁ := N29_3.isHPHull hga.1.1 h0_eta s₁
  have hmoA := (ConformalImage.isMapOut_mapOut hA₁).1
  have hlogA := RLC.G8Det.Late.isCanonicalDerivLog_canonDerivLog hA₁
  have hfh : QuantumZipper.fwdHull (fun r : ℝ => S₁.W r.toNNReal) (s₁ : ℝ) = A₁ :=
    fwdHull_eq_fillH_alive hga (hla ▸ ENNReal.coe_lt_top)
  have hfwd := fwdMap_and_logDerivFwd_eq_mapOut hga hWa h0a hfh
  have hw_re_ord : (S₁.reword w₁ s₁).ordered :=
    (N15_1M.ready_reword_of_path hpath (hla ▸ ENNReal.coe_lt_top)).1
  have hw_re_leg : (S₁.reword w₁ s₁).legal :=
    ⟨hw_re_ord, fun s' r hr => reword_word_one_cum_gt_neg_two hm_wt s_side S₁ s₁ s' r hr⟩
  have hw_re_ready : (S₁.reword w₁ s₁).ready := N5_2.ready_of_legal hw_re_leg
  let g_tr : ℂ → ℂ := fun z => τ_ext (z + (x₁ : ℂ))
  have houter_sub_Hbar : closure (onSphere nx.toNest.outer.inside) ⊆
      pt '' (H ∪ (fun t : ℝ => (t : ℂ)) '' Icc (-(nx.m₃.δ : ℝ)) (nx.m₃.δ : ℝ)) := by
    intro p hp
    by_cases hpH : p ∈ onSphere H
    · obtain ⟨w, hwH, rfl⟩ := hpH; exact ⟨w, Or.inl hwH, rfl⟩
    · have hfr : p ∈ frontier (onSphere nx.toNest.outer.inside) :=
        ⟨hp, fun hi => hpH (by rw [(N6_3Nest.isOpen_pt_image nx.toNest.outer.inside.isOpen).interior_eq] at hi
                               obtain ⟨w, hw, rfl⟩ := hi; exact ⟨w, hN.2.2.1.2.2.1.1 hw, rfl⟩)⟩
      rw [hN.2.2.1.2.2.2.2.2.2.1] at hfr
      rcases hfr with he | ⟨x, hx, rfl⟩
      · rcases hN.2.2.1.2.2.1.1.2.2.2 he with ⟨w, hwH, rfl⟩ | h0 | h1'
        · exact ⟨w, Or.inl hwH, rfl⟩
        · rw [h0, hN.2.2.1.2.2.2.1]; exact ⟨_, Or.inr ⟨_, ⟨le_rfl, (hN.2.2.1.1.trans hN.2.2.1.2.1).le⟩, rfl⟩, rfl⟩
        · rw [h1', hN.2.2.1.2.2.2.2.1]; exact ⟨_, Or.inr ⟨_, ⟨(hN.2.2.1.1.trans hN.2.2.1.2.1).le, le_rfl⟩, rfl⟩, rfl⟩
      · exact ⟨(x : ℂ), Or.inr ⟨x, hx, rfl⟩, rfl⟩
  have hL_eq_gtr : ∀ w ∈ H ∪ (fun t : ℝ => (t : ℂ)) '' Icc (-(nx.m₃.δ : ℝ)) (nx.m₃.δ : ℝ),
      L.embed (pt w) = pt (g_tr w) := fun w hw => by
    rcases hw with hwH | ⟨t, ht, rfl⟩
    · have hw0 : w ≠ 0 := fun h => by rw [h] at hwH; simp [H] at hwH
      have hw' : w + (x₁ : ℂ) ∈ H := by change 0 < (w + (x₁ : ℂ)).im; simpa using hwH
      have hD := hf₀_bij.mapsTo hw'
      have hA : f_ext (w + (x₁ : ℂ)) ∈ H \ A₁ := by rw [hfext_eq hw']; exact ⟨hD.1, fun hm => hD.2 (hA1B hm)⟩
      simp only [L, postCutLaunch, postCutEmbed, hw0, ↓reduceIte, hA, hfext_eq hw', g_tr, hτ_eq hw']
    · by_cases ht0 : t = 0
      · subst ht0; simp [L, postCutLaunch, postCutEmbed, g_tr, hτ_0]
      · have ht_ball : (t : ℂ) + (x₁ : ℂ) ∈ Metric.ball (x₁ : ℂ) δ_col := by
          rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_right, Complex.norm_real, Real.norm_eq_abs]
          exact (abs_le.2 ht).trans_lt hnx_col
        have hf_notA : f_ext ((t : ℂ) + (x₁ : ℂ)) ∉ H \ A₁ := by
          intro hmem
          have hcont_m := (hmoA.1.continuousOn.continuousAt (hA₁.isOpen.mem_nhds hmem)).sub continuousAt_const
          have hlim1 : Tendsto (fun u => ConformalImage.mapOut A₁ (f₀ (u + (x₁ : ℂ))) - (S₁.W s₁ : ℂ))
              (𝓝[H] (t : ℂ)) (𝓝 (ConformalImage.mapOut A₁ (f_ext ((t : ℂ) + (x₁ : ℂ))) - (S₁.W s₁ : ℂ))) :=
            (hcont_m.tendsto.comp (((hfext_c ((t : ℂ) + (x₁ : ℂ)) (by change 0 ≤ _; simp)).tendsto.comp
              (tendsto_nhdsWithin_iff.2 ⟨(continuous_id.add continuous_const).continuousAt.tendsto.mono_left nhdsWithin_le_nhds,
                eventually_mem_nhdsWithin.mono fun u hu => H_subset_Hbar (by change 0 < (u + (x₁ : ℂ)).im; simpa using hu)⟩)).congr'
                (eventually_mem_nhdsWithin.mono fun u hu => hfext_eq (by change 0 < (u + (x₁ : ℂ)).im; simpa using hu))))
          have hlim2 : Tendsto (fun u => ConformalImage.mapOut A₁ (f₀ (u + (x₁ : ℂ))) - (S₁.W s₁ : ℂ))
              (𝓝[H] (t : ℂ)) (𝓝 (g_tr (t : ℂ))) := by
            have h1 := (hτ_rbc.1.continuousOn.continuousAt (Metric.isOpen_ball.mem_nhds ht_ball)).tendsto.comp
              ((continuous_id.add continuous_const).continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
            refine h1.congr' (eventually_mem_nhdsWithin.mono fun u hu => ?_)
            exact hτ_eq (by change 0 < (u + (x₁ : ℂ)).im; simpa using hu)
          haveI : (𝓝[H] (t : ℂ)).NeBot := N4_5X.nhdsWithin_QH_neBot t
          have heq := tendsto_nhds_unique hlim1 hlim2
          have him_pos : 0 < (ConformalImage.mapOut A₁ (f_ext ((t : ℂ) + (x₁ : ℂ))) - (S₁.W s₁ : ℂ)).im := by
            simpa using hmoA.2.mapsTo hmem
          have him_zero : (g_tr (t : ℂ)).im = 0 := hτ_rbc.2.2.1 _ ht_ball (by simp)
          rw [heq] at him_pos; linarith
        have hlim_tr : Tendsto (fun u => ConformalImage.mapOut A₁ (f_ext (u + (x₁ : ℂ))) - (S₁.W s₁ : ℂ))
            (𝓝[H] (t : ℂ)) (𝓝 (g_tr (t : ℂ))) := by
          have h1 := (hτ_rbc.1.continuousOn.continuousAt (Metric.isOpen_ball.mem_nhds ht_ball)).tendsto.comp
            ((continuous_id.add continuous_const).continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
          refine h1.congr' (eventually_mem_nhdsWithin.mono fun u hu => ?_)
          rw [hfext_eq (by change 0 < (u + (x₁ : ℂ)).im; simpa using hu)]
          exact hτ_eq (by change 0 < (u + (x₁ : ℂ)).im; simpa using hu)
        haveI : (𝓝[H] (t : ℂ)).NeBot := N4_5X.nhdsWithin_QH_neBot t
        simp only [L, postCutLaunch, postCutEmbed, Complex.ofReal_eq_zero.not.2 ht0, ↓reduceIte, hf_notA]
        rw [hlim_tr.limUnder_eq]
  have hgtr_cont : ContinuousOn g_tr (H ∪ (fun t : ℝ => (t : ℂ)) '' Icc (-(nx.m₃.δ : ℝ)) (nx.m₃.δ : ℝ)) := fun w hw => by
    rcases hw with hwH | ⟨t, ht, rfl⟩
    · have hw' : w + (x₁ : ℂ) ∈ H := by change 0 < (w + (x₁ : ℂ)).im; simpa using hwH
      have hd1 := ((hmoA.1.differentiableAt (hA₁.isOpen.mem_nhds ⟨(hf₀_bij.mapsTo hw').1, fun hm => (hf₀_bij.mapsTo hw').2 (hA1B hm)⟩)).comp _
        (hf₀_d.differentiableAt (N1_1.isOpen_H.mem_nhds hw'))).sub (differentiableAt_const _)
      have hc := hd1.continuousAt.comp (continuous_id.add continuous_const).continuousAt
      exact hc.continuousWithinAt.congr_of_eventuallyEq
        (Filter.eventually_of_mem (nhdsWithin_le_nhds (N1_1.isOpen_H.mem_nhds hwH)) fun u hu =>
          hτ_eq (by change 0 < (u + (x₁ : ℂ)).im; simpa using hu))
        (hτ_eq hw')
    · have ht_ball : (t : ℂ) + (x₁ : ℂ) ∈ Metric.ball (x₁ : ℂ) δ_col := by
        rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_right, Complex.norm_real, Real.norm_eq_abs]
        exact (abs_le.2 ht).trans_lt hnx_col
      exact ((hτ_rbc.1.continuousOn.continuousAt (Metric.isOpen_ball.mem_nhds ht_ball)).comp
        (continuous_id.add continuous_const).continuousAt).continuousWithinAt
  have hgtr_inj : InjOn g_tr (H ∪ (fun t : ℝ => (t : ℂ)) '' Icc (-(nx.m₃.δ : ℝ)) (nx.m₃.δ : ℝ)) := fun w₁ hw₁ w₂ hw₂ heq => by
    rcases hw₁ with hw₁H | ⟨t₁, ht₁, rfl⟩ <;> rcases hw₂ with hw₂H | ⟨t₂, ht₂, rfl⟩
    · have h1 := hτ_eq (by change 0 < (w₁ + (x₁ : ℂ)).im; simpa using hw₁H)
      have h2 := hτ_eq (by change 0 < (w₂ + (x₁ : ℂ)).im; simpa using hw₂H)
      rw [h1, h2] at heq
      have h3 := sub_left_inj.1 heq
      have hD1 := hf₀_bij.mapsTo (by change 0 < (w₁ + (x₁ : ℂ)).im; simpa using hw₁H)
      have hD2 := hf₀_bij.mapsTo (by change 0 < (w₂ + (x₁ : ℂ)).im; simpa using hw₂H)
      have h4 := hmoA.2.injOn ⟨hD1.1, fun hm => hD1.2 (hA1B hm)⟩ ⟨hD2.1, fun hm => hD2.2 (hA1B hm)⟩ h3
      exact add_right_cancel (hf₀_bij.injOn (by change 0 < (w₁ + (x₁ : ℂ)).im; simpa using hw₁H)
        (by change 0 < (w₂ + (x₁ : ℂ)).im; simpa using hw₂H) h4)
    · exfalso
      have h1 : 0 < (g_tr w₁).im := by
        rw [show g_tr w₁ = ConformalImage.mapOut A₁ (f₀ (w₁ + (x₁ : ℂ))) - (S₁.W s₁ : ℂ) from hτ_eq (by change 0 < (w₁ + (x₁ : ℂ)).im; simpa using hw₁H)]
        have hD1 := hf₀_bij.mapsTo (by change 0 < (w₁ + (x₁ : ℂ)).im; simpa using hw₁H)
        simpa using hmoA.2.mapsTo ⟨hD1.1, fun hm => hD1.2 (hA1B hm)⟩
      have h2 : (g_tr (t₂ : ℂ)).im = 0 := hτ_rbc.2.2.1 _ (by
        rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_right, Complex.norm_real, Real.norm_eq_abs]
        exact (abs_le.2 ht₂).trans_lt hnx_col) (by simp)
      rw [heq] at h1; linarith
    · exfalso
      have h1 : (g_tr (t₁ : ℂ)).im = 0 := hτ_rbc.2.2.1 _ (by
        rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_right, Complex.norm_real, Real.norm_eq_abs]
        exact (abs_le.2 ht₁).trans_lt hnx_col) (by simp)
      have h2 : 0 < (g_tr w₂).im := by
        rw [show g_tr w₂ = ConformalImage.mapOut A₁ (f₀ (w₂ + (x₁ : ℂ))) - (S₁.W s₁ : ℂ) from hτ_eq (by change 0 < (w₂ + (x₁ : ℂ)).im; simpa using hw₂H)]
        have hD2 := hf₀_bij.mapsTo (by change 0 < (w₂ + (x₁ : ℂ)).im; simpa using hw₂H)
        simpa using hmoA.2.mapsTo ⟨hD2.1, fun hm => hD2.2 (hA1B hm)⟩
      rw [← heq] at h2; linarith
    · have hb1 : (t₁ : ℂ) + (x₁ : ℂ) ∈ Metric.ball (x₁ : ℂ) δ_col := by
        rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_right, Complex.norm_real, Real.norm_eq_abs]
        exact (abs_le.2 ht₁).trans_lt hnx_col
      have hb2 : (t₂ : ℂ) + (x₁ : ℂ) ∈ Metric.ball (x₁ : ℂ) δ_col := by
        rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_right, Complex.norm_real, Real.norm_eq_abs]
        exact (abs_le.2 ht₂).trans_lt hnx_col
      exact add_right_cancel (hτ_rbc.2.1 hb1 hb2 heq)
  have hgtr_diff : DifferentiableOn ℂ (localCoord L.embed) (points nx.toNest.outer.inside) := fun w hw => by
    have hwH := hN.2.2.1.2.2.1.1 hw
    have hw' : w + (x₁ : ℂ) ∈ H := by change 0 < (w + (x₁ : ℂ)).im; simpa using hwH
    have hd1 := ((hmoA.1.differentiableAt (hA₁.isOpen.mem_nhds ⟨(hf₀_bij.mapsTo hw').1, fun hm => (hf₀_bij.mapsTo hw').2 (hA1B hm)⟩)).comp _
      (hf₀_d.differentiableAt (N1_1.isOpen_H.mem_nhds hw'))).sub (differentiableAt_const _)
    exact (hd1.comp w (differentiableAt_id.add (differentiableAt_const _))).differentiableWithinAt.congr_of_eventuallyEq
      (Filter.eventually_of_mem (nhdsWithin_le_nhds (nx.toNest.outer.inside.isOpen.mem_nhds hw)) fun u hu =>
        localCoord_postCutEmbed_eq hA1B (fun z hz => hf₀_bij.mapsTo hz) hfext_eq (hN.2.2.1.2.2.1.1 hu))
      (localCoord_postCutEmbed_eq hA1B (fun z hz => hf₀_bij.mapsTo hz) hfext_eq hwH)
  have hL_lift : Lift (points nx.toNest.outer.inside) (localCoord L.embed) L.arg := by
    have hcont_a : ContinuousOn L.arg (points nx.toNest.outer.inside) := by
      have hc1 := ha₀_lift.1.comp (continuous_id.add continuous_const).continuousOn
        fun w hw => by change 0 < (w + (x₁ : ℂ)).im; simpa using hN.2.2.1.2.2.1.1 hw
      have hc2 := Complex.continuous_im.comp_continuousOn (hlogA.1.1.continuousOn.comp
        (hf₀_d.continuousOn.comp (continuous_id.add continuous_const).continuousOn
          fun w hw => by change 0 < (w + (x₁ : ℂ)).im; simpa using hN.2.2.1.2.2.1.1 hw)
        fun w hw => by
          have hD := hf₀_bij.mapsTo (by change 0 < (w + (x₁ : ℂ)).im; simpa using hN.2.2.1.2.2.1.1 hw)
          exact ⟨hD.1, fun hm => hD.2 (hA1B hm)⟩)
      exact hc1.add hc2
    refine ⟨hcont_a, fun w hw => ?_⟩
    have hwH := hN.2.2.1.2.2.1.1 hw
    have hw' : w + (x₁ : ℂ) ∈ H := by change 0 < (w + (x₁ : ℂ)).im; simpa using hwH
    have hD := hf₀_bij.mapsTo hw'
    have hA : f₀ (w + (x₁ : ℂ)) ∈ H \ A₁ := ⟨hD.1, fun hm => hD.2 (hA1B hm)⟩
    have hd_eq : deriv (localCoord L.embed) w = deriv (ConformalImage.mapOut A₁) (f₀ (w + (x₁ : ℂ))) * deriv f₀ (w + (x₁ : ℂ)) := by
      have hev : localCoord L.embed =ᶠ[𝓝 w] fun u => ConformalImage.mapOut A₁ (f₀ (u + (x₁ : ℂ))) - (S₁.W s₁ : ℂ) :=
        Filter.eventually_of_mem (nx.toNest.outer.inside.isOpen.mem_nhds hw) fun u hu =>
          localCoord_postCutEmbed_eq hA1B (fun z hz => hf₀_bij.mapsTo hz) hfext_eq (hN.2.2.1.2.2.1.1 hu)
      rw [hev.deriv_eq]
      have hd1 := (hmoA.1.differentiableAt (hA₁.isOpen.mem_nhds hA)).hasDerivAt
      have hd2 := (hf₀_d.differentiableAt (N1_1.isOpen_H.mem_nhds hw')).hasDerivAt
      have hd3 := (hasDerivAt_id w).add_const (x₁ : ℂ)
      have hc := ((hd1.comp _ (hd2.comp w hd3)).sub_const (S₁.W s₁ : ℂ)).deriv
      simpa using hc
    have hlf0 := ha₀_lift.2 (w + (x₁ : ℂ)) hw'
    rw [hd_eq, ← hlogA.1.2 _ hA]
    refine ⟨mul_ne_zero (Complex.exp_ne_zero _) hlf0.1, ?_⟩
    have he := RLC.G8Det.Late.exp_eq_norm_mul_exp_im (RLC.G8Det.Late.canonDerivLog A₁ (f₀ (w + (x₁ : ℂ))))
    rw [norm_mul, show L.arg w = a₀ (w + (x₁ : ℂ)) + (RLC.G8Det.Late.canonDerivLog A₁ (f₀ (w + (x₁ : ℂ)))).im from rfl,
      Complex.ofReal_add, cis_add]
    calc Complex.exp (RLC.G8Det.Late.canonDerivLog A₁ (f₀ (w + (x₁ : ℂ)))) * deriv f₀ (w + (x₁ : ℂ))
        = ((‖Complex.exp (RLC.G8Det.Late.canonDerivLog A₁ (f₀ (w + (x₁ : ℂ))))‖ : ℝ) : ℂ) *
            cis (RLC.G8Det.Late.canonDerivLog A₁ (f₀ (w + (x₁ : ℂ)))).im *
            (((‖deriv f₀ (w + (x₁ : ℂ))‖ : ℝ) : ℂ) * cis (a₀ (w + (x₁ : ℂ)))) := by
          rw [← hlf0.2]; congr 1; simpa [cis, mul_comm] using he
      _ = _ := by push_cast; ring
  have hwall_sm : StrictMonoOn L.wall nx.toNest.outer.flat := by
    have hwall_eq : EqOn L.wall (fun t : ℝ => (g_tr (t : ℂ)).re) nx.toNest.outer.flat := fun t ht => by
      unfold Launch.wall; rw [show realPt t = pt (t : ℂ) from rfl, hL_eq_gtr (t : ℂ) (Or.inr ⟨t, ht, rfl⟩)]; rfl
    have hcont_w : ContinuousOn (fun t : ℝ => (g_tr (t : ℂ)).re) nx.toNest.outer.flat :=
      Complex.continuous_re.comp_continuousOn (hgtr_cont.comp Complex.continuous_ofReal.continuousOn fun t ht => Or.inr ⟨t, ht, rfl⟩)
    have hinj_w : InjOn (fun t : ℝ => (g_tr (t : ℂ)).re) nx.toNest.outer.flat := fun t₁ ht₁ t₂ ht₂ heq => by
      have him1 : (g_tr (t₁ : ℂ)).im = 0 := hτ_rbc.2.2.1 _ (by
        rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_right, Complex.norm_real, Real.norm_eq_abs]; exact (abs_le.2 ht₁).trans_lt hnx_col) (by simp)
      have him2 : (g_tr (t₂ : ℂ)).im = 0 := hτ_rbc.2.2.1 _ (by
        rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_right, Complex.norm_real, Real.norm_eq_abs]; exact (abs_le.2 ht₂).trans_lt hnx_col) (by simp)
      exact Complex.ofReal_injective (hgtr_inj (Or.inr ⟨t₁, ht₁, rfl⟩) (Or.inr ⟨t₂, ht₂, rfl⟩) (Complex.ext heq (him1.trans him2.symm)))
    rcases hcont_w.strictMonoOn_or_strictAntiOn (convex_Icc _ _).ordConnected hinj_w with hsm | hsa
    · exact fun t₁ ht₁ t₂ ht₂ hlt => by rw [hwall_eq ht₁, hwall_eq ht₂]; exact hsm ht₁ ht₂ hlt
    · exfalso
      have h0b : (x₁ : ℂ) ∈ Metric.ball (x₁ : ℂ) δ_col := Metric.mem_ball_self hδ_col
      have hhd := (hτ_rbc.1.differentiableAt (Metric.isOpen_ball.mem_nhds h0b)).hasDerivAt
      have hne0 : deriv τ_ext (x₁ : ℂ) ≠ 0 := QuantumZipper.CA.deriv_ne_zero_of_injOn Metric.isOpen_ball hτ_rbc.1 hτ_rbc.2.1 h0b
      have hre_ge : 0 ≤ (deriv τ_ext (x₁ : ℂ)).re := by
        have hlim_i := hhd.tendsto_slope_zero_right.comp (show Tendsto (fun t : ℝ => (t : ℂ) * Complex.I) (𝓝[>] (0 : ℝ)) (𝓝[≠] (0 : ℂ)) from
          tendsto_nhdsWithin_iff.2 ⟨by simpa using (Complex.continuous_ofReal.continuousAt.tendsto.mul tendsto_const_nhds).mono_left nhdsWithin_le_nhds,
            eventually_mem_nhdsWithin.mono fun t ht => mul_ne_zero (Complex.ofReal_ne_zero.2 ht.ne') Complex.I_ne_zero⟩)
        refine ge_of_tendsto ((Complex.continuous_re.tendsto _).comp hlim_i) ?_
        filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds hδ_col), self_mem_nhdsWithin] with t ht ht0
        have hmem : (x₁ : ℂ) + (t : ℂ) * Complex.I ∈ Metric.ball (x₁ : ℂ) δ_col := by
          rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_of_nonneg ht0.le]; exact ht
        have him_pos : 0 < (τ_ext ((x₁ : ℂ) + (t : ℂ) * Complex.I)).im := hτ_rbc.2.2.2.1 ⟨by change 0 < _; simp; exact ht0, hmem⟩
        have hcalc : (((t : ℂ) * Complex.I)⁻¹ • (τ_ext ((x₁ : ℂ) + (t : ℂ) * Complex.I) - τ_ext (x₁ : ℂ))).re =
            (τ_ext ((x₁ : ℂ) + (t : ℂ) * Complex.I)).im / t := by
          rw [hτ_0, sub_zero]; simp [smul_eq_mul, mul_inv, Complex.mul_re, Complex.inv_im, Complex.inv_re, div_eq_mul_inv]
        rw [Function.comp_apply, hcalc]; exact (div_pos him_pos ht0).le
      have him_eq0 : (deriv τ_ext (x₁ : ℂ)).im = 0 := by
        have hlim_r := hhd.tendsto_slope_zero_right.comp (show Tendsto (fun t : ℝ => (t : ℂ)) (𝓝[>] (0 : ℝ)) (𝓝[≠] (0 : ℂ)) from
          tendsto_nhdsWithin_iff.2 ⟨by simpa using Complex.continuous_ofReal.continuousAt.tendsto.mono_left nhdsWithin_le_nhds,
            eventually_mem_nhdsWithin.mono fun t ht => Complex.ofReal_ne_zero.2 ht.ne'⟩)
        refine tendsto_nhds_unique ((Complex.continuous_im.tendsto _).comp hlim_r) (tendsto_const_nhds.congr' ?_)
        filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds hδ_col), self_mem_nhdsWithin] with t ht ht0
        have hmem : (x₁ : ℂ) + (t : ℂ) ∈ Metric.ball (x₁ : ℂ) δ_col := by
          rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, Complex.norm_real, Real.norm_of_nonneg ht0.le]; exact ht
        have h1 := hτ_rbc.2.2.1 _ hmem (by simp)
        simp [hτ_0, smul_eq_mul, Complex.mul_im, h1]
      have hre_le : (deriv τ_ext (x₁ : ℂ)).re ≤ 0 := by
        have hlim_r := hhd.tendsto_slope_zero_right.comp (show Tendsto (fun t : ℝ => (t : ℂ)) (𝓝[>] (0 : ℝ)) (𝓝[≠] (0 : ℂ)) from
          tendsto_nhdsWithin_iff.2 ⟨by simpa using Complex.continuous_ofReal.continuousAt.tendsto.mono_left nhdsWithin_le_nhds,
            eventually_mem_nhdsWithin.mono fun t ht => Complex.ofReal_ne_zero.2 ht.ne'⟩)
        refine le_of_tendsto ((Complex.continuous_re.tendsto _).comp hlim_r) ?_
        filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds nx.hv₃.1), self_mem_nhdsWithin] with t ht ht0
        have ht_fl : t ∈ nx.toNest.outer.flat := ⟨by linarith [nx.hv₃.1], ht.le⟩
        have h0_fl : (0 : ℝ) ∈ nx.toNest.outer.flat := ⟨by linarith [nx.hv₃.1], nx.hv₃.1.le⟩
        have hneg : (g_tr (t : ℂ)).re < 0 := by have := hsa h0_fl ht_fl ht0; simpa [g_tr, hτ_0] using this
        have hcalc : ((t : ℂ)⁻¹ • (τ_ext ((x₁ : ℂ) + (t : ℂ)) - τ_ext (x₁ : ℂ))).re = (g_tr (t : ℂ)).re / t := by
          rw [hτ_0, sub_zero, add_comm]; simp [g_tr, smul_eq_mul, Complex.mul_re, div_eq_mul_inv]
        rw [Function.comp_apply, hcalc]; exact (div_neg_of_neg_of_pos hneg ht0).le
      exact hne0 (Complex.ext (le_antisymm hre_le hre_ge) him_eq0)
  have hL_val : L.valid nx.toNest := by
    refine ⟨hw_re_ready, by simp [L, postCutLaunch, postCutEmbed], ?_, ?_, ?_, ?_, hgtr_diff, hL_lift, hwall_sm, ?_⟩
    · intro p hp
      obtain ⟨w, hw, rfl⟩ := houter_sub_Hbar hp
      exact (OnePoint.continuous_coe.continuousAt.comp_continuousWithinAt (hgtr_cont w hw)).congr_of_eventuallyEq
        (Filter.eventually_of_mem self_mem_nhdsWithin fun q hq => by
          obtain ⟨u, hu, rfl⟩ := houter_sub_Hbar hq; exact hL_eq_gtr u hu) (hL_eq_gtr w hw)
    · intro p₁ hp₁ p₂ hp₂ heq
      obtain ⟨w₁, hw₁, rfl⟩ := houter_sub_Hbar hp₁
      obtain ⟨w₂, hw₂, rfl⟩ := houter_sub_Hbar hp₂
      rw [hL_eq_gtr w₁ hw₁, hL_eq_gtr w₂ hw₂] at heq
      exact congrArg pt (hgtr_inj hw₁ hw₂ (OnePoint.coe_injective heq))
    · rintro ⟨u, hu, hpol⟩; obtain ⟨w, hw, rfl⟩ := houter_sub_Hbar hu; rw [hL_eq_gtr w hw] at hpol; exact OnePoint.coe_ne_infty _ hpol
    · rintro _ ⟨p, ⟨w, hw, rfl⟩, rfl⟩
      have hwH := hN.2.2.1.2.2.1.1 hw
      rw [hL_eq_gtr w (Or.inl hwH)]
      have hD := hf₀_bij.mapsTo (by change 0 < (w + (x₁ : ℂ)).im; simpa using hwH)
      refine ⟨g_tr w, ?_, rfl⟩
      rw [show g_tr w = ConformalImage.mapOut A₁ (f₀ (w + (x₁ : ℂ))) - (S₁.W s₁ : ℂ) from hτ_eq (by change 0 < (w + (x₁ : ℂ)).im; simpa using hwH)]
      exact Restart.sub_ofReal_mem_H (hmoA.2.mapsTo ⟨hD.1, fun hm => hD.2 (hA1B hm)⟩) _
    · intro t ht
      rw [show realPt t = pt (t : ℂ) from rfl, hL_eq_gtr (t : ℂ) (Or.inr ⟨t, ht, rfl⟩)]
      have him0 : (g_tr (t : ℂ)).im = 0 := hτ_rbc.2.2.1 _ (by
        rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_right, Complex.norm_real, Real.norm_eq_abs]; exact (abs_le.2 ht).trans_lt hnx_col) (by simp)
      have hwall_t : L.wall t = (g_tr (t : ℂ)).re := by
        unfold Launch.wall; rw [show realPt t = pt (t : ℂ) from rfl, hL_eq_gtr (t : ℂ) (Or.inr ⟨t, ht, rfl⟩)]; rfl
      rw [hwall_t]; exact congrArg pt (Complex.ext rfl him0)
  have hwall_cont : ContinuousOn L.wall (Ioo (-(nx.m₃.δ : ℝ)) (nx.m₃.δ : ℝ)) := by
    have h1 := Complex.continuous_re.comp_continuousOn (hgtr_cont.comp Complex.continuous_ofReal.continuousOn
      fun t ht => Or.inr ⟨t, Ioo_subset_Icc_self ht, rfl⟩)
    exact h1.congr fun t ht => by
      unfold Launch.wall; rw [show realPt t = pt (t : ℂ) from rfl, hL_eq_gtr (t : ℂ) (Or.inr ⟨t, Ioo_subset_Icc_self ht, rfl⟩)]; rfl
  have hwall_0 : L.wall 0 = 0 := by unfold Launch.wall; simp [L, postCutLaunch, postCutEmbed]
  have hwall_H : ∀ t ∈ Ioo (-(nx.m₃.δ : ℝ)) (nx.m₃.δ : ℝ),
      ∃ z ∈ QuantumZipper.H, Tendsto (S₁.unzip s₁) (𝓝[QuantumZipper.H] (L.wall t : ℂ)) (𝓝 z) := fun t ht => by
    refine ⟨f_ext ((t + x₁ : ℝ) : ℂ), hfext_Hcol ⟨t + x₁, ⟨by linarith [ht.1, hnx_col], by linarith [ht.2, hnx_col]⟩, rfl⟩, ?_⟩
    have ht_b : (t : ℂ) + (x₁ : ℂ) ∈ Metric.ball (x₁ : ℂ) δ_col := by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_right, Complex.norm_real, Real.norm_eq_abs]; exact (abs_lt.2 ht).trans hnx_col
    have hopen := QuantumZipper.CA.isOpen_image_of_injOn Metric.isOpen_ball hτ_rbc.1 hτ_rbc.2.1
    have hgt_eq : τ_ext ((t : ℂ) + (x₁ : ℂ)) = (L.wall t : ℂ) := by
      have him0 := hτ_rbc.2.2.1 _ ht_b (by simp)
      have hwt : L.wall t = (g_tr (t : ℂ)).re := by
        unfold Launch.wall; rw [show realPt t = pt (t : ℂ) from rfl, hL_eq_gtr (t : ℂ) (Or.inr ⟨t, Ioo_subset_Icc_self ht, rfl⟩)]; rfl
      rw [hwt]; exact Complex.ext rfl him0
    have hinv_c := (QuantumZipper.CA.differentiableOn_inv_of_isConformalBijection Metric.isOpen_ball hopen
      ⟨hτ_rbc.1, ⟨mapsTo_image _ _, hτ_rbc.2.1, surjOn_image _ _⟩⟩
      (fun u ⟨z, hz, rfl⟩ => by rwa [hτ_rbc.2.1.leftInvOn_invFunOn hz])
      (fun u hu => hτ_rbc.2.1.rightInvOn_invFunOn hu)).continuousOn.continuousAt
        (hopen.mem_nhds ⟨(t : ℂ) + (x₁ : ℂ), ht_b, hgt_eq⟩)
    have hlim_inv : Tendsto (Function.invFunOn τ_ext (Metric.ball (x₁ : ℂ) δ_col))
        (𝓝[QuantumZipper.H] (L.wall t : ℂ)) (𝓝[Hbar] ((t + x₁ : ℝ) : ℂ)) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · have h1 := hinv_c.tendsto.mono_left nhdsWithin_le_nhds
        rw [← hgt_eq, hτ_rbc.2.1.leftInvOn_invFunOn ht_b] at h1; simpa [Complex.ofReal_add] using h1
      · filter_upwards [nhdsWithin_le_nhds (hopen.mem_nhds ⟨(t : ℂ) + (x₁ : ℂ), ht_b, hgt_eq⟩), self_mem_nhdsWithin] with w ⟨z, hzb, hτz⟩ hwH
        rw [← hτz, hτ_rbc.2.1.leftInvOn_invFunOn hzb]
        by_contra hneg; push_neg at hneg
        have h1 : (τ_ext z).im ≤ 0 := by
          have hcz : conj z ∈ Metric.ball (x₁ : ℂ) δ_col := ConformalImageFull.conj_mem_ball hzb
          have hpos : 0 < (τ_ext (conj z)).im := hτ_rbc.2.2.2.1 ⟨by change 0 < _; simp; linarith, hcz⟩
          have hconj : τ_ext (conj z) = conj (τ_ext z) := hτ_rbc.2.2.2.2 z hzb
          rw [hconj, Complex.conj_im] at hpos; linarith
        rw [hτz] at h1; linarith [show 0 < w.im from hwH]
    have hlim_f := (hfext_c ((t + x₁ : ℝ) : ℂ) (by change 0 ≤ _; simp)).tendsto.comp hlim_inv
    refine hlim_f.congr' ?_
    filter_upwards [nhdsWithin_le_nhds (hopen.mem_nhds ⟨(t : ℂ) + (x₁ : ℂ), ht_b, hgt_eq⟩), self_mem_nhdsWithin] with w ⟨z, hzb, hτz⟩ hwH
    have hzH : z ∈ H := by
      rcases lt_trichotomy z.im 0 with hneg | h0 | hpos
      · exfalso; have hconj := hτ_rbc.2.2.2.2 z hzb
        have hpos' : 0 < (τ_ext (conj z)).im := hτ_rbc.2.2.2.1 ⟨by change 0 < _; simp; linarith, ConformalImageFull.conj_mem_ball hzb⟩
        rw [hconj, Complex.conj_im, hτz] at hpos'; linarith [show 0 < w.im from hwH]
      · exfalso; have := hτ_rbc.2.2.1 z hzb h0; rw [hτz] at this; linarith [show 0 < w.im from hwH]
      · exact hpos
    have hinv_w : Function.invFunOn τ_ext (Metric.ball (x₁ : ℂ) δ_col) w = z := by rw [← hτz]; exact hτ_rbc.2.1.leftInvOn_invFunOn hzb
    have hD := hf₀_bij.mapsTo hzH
    have hA : f₀ z ∈ H \ A₁ := ⟨hD.1, fun hm => hD.2 (hA1B hm)⟩
    have hgw : QuantumZipper.fwdMap (fun r : ℝ => S₁.W r.toNNReal) (s₁ : ℝ) (f₀ z) = w := by
      rw [hfwd.1 hA, ← hτ_eq hzH, hτz]
    simp only [Function.comp_apply, hinv_w, hfext_eq hzH]
    dsimp only [Stage.unzip, Stage.toDrive]; rw [← hgw]
    exact (QuantumZipper.invFwdMap_fwdMap (hWa.comp continuous_real_toNNReal) (by simp [h0a]) s₁.coe_nonneg (hfh.symm ▸ hA)).symm
  have hfree_re := reword_free_on_open_wall_of_mapsTo_H hk.1 hm_wt nx.hv₃.1 hs₁ hga hWa h0a hla hsimp hch hHmap
    hpath hwall_cont hwall_0 hwall_H
  refine ⟨hL_val, fun t ht => ?_⟩
  have ht_ioo : t ∈ Ioo (-(nx.m₃.δ : ℝ)) (nx.m₃.δ : ℝ) := ht
  have harg_lim : Tendsto L.arg (𝓝[points nx.toNest.outer.inside] (t : ℂ)) (𝓝 0) := by
    have h1 := (hτ_wind (t + x₁) ⟨by linarith [ht_ioo.1, hnx_col], by linarith [ht_ioo.2, hnx_col]⟩).comp
      (tendsto_nhdsWithin_iff.2 ⟨by simpa [Complex.ofReal_add] using ((continuous_id.add continuous_const).continuousAt.tendsto (x := (t : ℂ))).mono_left nhdsWithin_le_nhds,
        eventually_mem_nhdsWithin.mono fun u hu => by change 0 < (u + (x₁ : ℂ)).im; simpa using hN.2.2.1.2.2.1.1 hu⟩)
    refine h1.congr' (eventually_mem_nhdsWithin.mono fun u hu => ?_)
    have hu' : u + (x₁ : ℂ) ∈ H := by change 0 < (u + (x₁ : ℂ)).im; simpa using hN.2.2.1.2.2.1.1 hu
    simp only [Function.comp_apply, L, postCutLaunch, postCutArg, ha₀_eq _ hu']; ring
  refine ⟨?_, ⟨0, tendsto_const_nhds, harg_lim⟩, ?_⟩
  · by_cases ht0 : t = 0
    · subst ht0; simp [hwall_0, Word.marks, InteractingSLE.forceJumpSet]
    · have hwt0 : L.wall t ≠ 0 := fun h => ht0 (hwall_sm.injOn (Ioo_subset_Icc_self ht_ioo) ⟨by linarith [nx.hv₃.1], nx.hv₃.1.le⟩ (h.trans hwall_0.symm))
      have h1 := (hwA_free t ⟨by linarith [ht_ioo.1, hnx_free], by linarith [ht_ioo.2, hnx_free]⟩ ht0).1
      have h2 := (hfree_re (L.wall t) ⟨t, ht_ioo, rfl⟩ hwt0).1
      exact ⟨fun h => (h1 h).elim, fun h => (h2 h).elim⟩
  · intro ht_nm
    have ht0 : t ≠ 0 := fun h => ht_nm (by subst h; simp [Word.marks, InteractingSLE.forceJumpSet])
    have hwt0 : L.wall t ≠ 0 := fun h => ht0 (hwall_sm.injOn (Ioo_subset_Icc_self ht_ioo) ⟨by linarith [nx.hv₃.1], nx.hv₃.1.le⟩ (h.trans hwall_0.symm))
    have h1 := (hwA_free t ⟨by linarith [ht_ioo.1, hnx_free], by linarith [ht_ioo.2, hnx_free]⟩ ht0).2
    have h2 := (hfree_re (L.wall t) ⟨t, ht_ioo, rfl⟩ hwt0).2
    have hsign : L.wall t < 0 ↔ t < 0 := by
      constructor
      · intro hlt; by_contra hge; push_neg at hge
        have hpos : 0 < L.wall t := hwall_0 ▸ hwall_sm ⟨by linarith [nx.hv₃.1], nx.hv₃.1.le⟩ (Ioo_subset_Icc_self ht_ioo) (lt_of_le_of_ne hge ht0.symm)
        linarith
      · intro hlt; exact hwall_0 ▸ hwall_sm (Ioo_subset_Icc_self ht_ioo) ⟨by linarith [nx.hv₃.1], nx.hv₃.1.le⟩ hlt
    simpa [hsign] using h1.trans h2.symm

/-- `AEMeasurable` of `h ↦ (postCutLaunch w₁ (S₁ h) s₁ (f₀ h) (f_ext h) (a₀ h) x₁).segment nx.toNest ((S₁ h).liftedFuture s₁)`
on `P.restrict E`, via `N4_6SegmentCode.exists_segment_code` and countable-dense evaluation in `C(K, Sph)`. -/
theorem aemeasurable_postCutSeg {k m_wt x₁ : ℝ} {s_side : Side}
    (hk : flowing k) (hw₁ : (Word.one s_side 0 m_wt).legal) {s₁ : ℝ≥0} (hs₁ : 0 < s₁)
    {P : Measure HField} [IsProbabilityMeasure P]
    {S₁ : HField → Stage} (hS₁ : HasLaw (fun h => (S₁ h, h)) (coupled k (Word.one s_side 0 m_wt)) P)
    {E : Set HField} (hEm : MeasurableSet E)
    {nx : MushroomNestSpec}
    {f₀ : HField → ℂ → ℂ} {f_ext : HField → ℂ → ℂ} {a₀ : HField → ℂ → ℝ}
    (hf₀_m : ∀ z ∈ H, Measurable fun h => E.indicator (fun h' => f₀ h' z) h)
    (hS₁_m : Measurable S₁)
    (hmapA₁_m : ∀ z ∈ H, Measurable (fun h =>
      {h' | h' ∈ E ∧ Continuous (S₁ h').η ∧ (S₁ h').η 0 = 0 ∧ z ∈ H \ Restart.fillH ((S₁ h').track s₁)}.indicator
        (fun h' => ConformalImage.mapOut (Restart.fillH ((S₁ h').track s₁)) z) h))
    (hE_val : ∀ᵐ h ∂P.restrict E,
      (S₁ h).generated ∧ (S₁ h).W 0 = 0 ∧
      (postCutLaunch (Word.one s_side 0 m_wt) (S₁ h) s₁ (f₀ h) (f_ext h) (a₀ h) x₁).valid nx.toNest ∧
      ∀ z ∈ points nx.toNest.outer.inside,
        f₀ h (z + (x₁ : ℂ)) ∈ H \ Restart.fillH ((S₁ h).track s₁) ∧
        localCoord (postCutLaunch (Word.one s_side 0 m_wt) (S₁ h) s₁ (f₀ h) (f_ext h) (a₀ h) x₁).embed z =
          ConformalImage.mapOut (Restart.fillH ((S₁ h).track s₁)) (f₀ h (z + (x₁ : ℂ))) - ((S₁ h).W s₁ : ℂ)) :
    AEMeasurable (fun h => (postCutLaunch (Word.one s_side 0 m_wt) (S₁ h) s₁ (f₀ h) (f_ext h) (a₀ h) x₁).segment
      nx.toNest ((S₁ h).liftedFuture s₁)) (P.restrict E) := by
  let w₁ := Word.one s_side 0 m_wt
  have hN := nx.toNest_valid
  obtain ⟨S₀, hS₀_m, hS₀_eq⟩ := N4_6SegmentCode.exists_segment_code hN
  let K := closure (onSphere nx.toNest.outer.inside)
  have hK_comp : IsCompact K := isClosed_closure.isCompact
  letI : CompactSpace K := isCompact_iff_compactSpace.1 hK_comp
  have hlf_aem : AEMeasurable (fun h => (S₁ h).liftedFuture s₁) P :=
    (aemeasurable_liftedFuture_coupled hk.1 hw₁ hs₁).comp_aemeasurable (hS₁.2 ▸ hS₁.1)
  have hC_aem : ∃ C_emb : HField → C(K, Sph), Measurable C_emb ∧
      ∀ᵐ h ∂P.restrict E, ∀ x : K, C_emb h x =
        (postCutLaunch w₁ (S₁ h) s₁ (f₀ h) (f_ext h) (a₀ h) x₁).embed x.1 := by
    let E_ok : Set HField := E ∩ {h | (S₁ h).generated ∧ (S₁ h).W 0 = 0 ∧
      (postCutLaunch w₁ (S₁ h) s₁ (f₀ h) (f_ext h) (a₀ h) x₁).valid nx.toNest ∧
      ∀ z ∈ points nx.toNest.outer.inside,
        f₀ h (z + (x₁ : ℂ)) ∈ H \ Restart.fillH ((S₁ h).track s₁) ∧
        localCoord (postCutLaunch w₁ (S₁ h) s₁ (f₀ h) (f_ext h) (a₀ h) x₁).embed z =
          ConformalImage.mapOut (Restart.fillH ((S₁ h).track s₁)) (f₀ h (z + (x₁ : ℂ))) - ((S₁ h).W s₁ : ℂ)}
    let C_raw : HField → C(K, Sph) := fun h =>
      if hh : h ∈ E_ok then ⟨fun x => (postCutLaunch w₁ (S₁ h) s₁ (f₀ h) (f_ext h) (a₀ h) x₁).embed x.1, hh.2.2.2.1.2.2.1.restrict⟩
      else ContinuousMap.const K (pt 0)
    have hpt_aem : ∀ z ∈ points nx.toNest.outer.inside,
        AEMeasurable (fun h => C_raw h ⟨pt z, subset_closure ⟨z, ‹_›, rfl⟩⟩) (P.restrict E) := fun z hz => by
      have hz' : z + (x₁ : ℂ) ∈ H := by change 0 < (z + (x₁ : ℂ)).im; simpa using hN.2.2.1.2.2.1.1 hz
      let app : ℕ → HField → ℂ := fun n h =>
        let g := gridPt n (E.indicator (fun h' => f₀ h' (z + (x₁ : ℂ))) h)
        {h' | h' ∈ E ∧ Continuous (S₁ h').η ∧ (S₁ h').η 0 = 0 ∧ g ∈ H \ Restart.fillH ((S₁ h').track s₁)}.indicator
          (fun h' => ConformalImage.mapOut (Restart.fillH ((S₁ h').track s₁)) g) h - ((S₁ h).W s₁ : ℂ)
      have happ_m : ∀ n, Measurable (app n) := fun n => by
        have hgrid_m : Measurable fun h => gridPt n (E.indicator (fun h' => f₀ h' (z + (x₁ : ℂ))) h) :=
          (measurable_gridPt n).comp (hf₀_m _ hz')
        have hW_m : Measurable fun h => ((S₁ h).W s₁ : ℂ) :=
          Complex.continuous_ofReal.measurable.comp ((N27_4.measurable_stage_W s₁).comp hS₁_m)
        have h1 : Measurable fun h => {h' | h' ∈ E ∧ Continuous (S₁ h').η ∧ (S₁ h').η 0 = 0 ∧
            gridPt n (E.indicator (fun h'' => f₀ h'' (z + (x₁ : ℂ))) h) ∈
              H \ Restart.fillH ((S₁ h').track s₁)}.indicator
            (fun h' => ConformalImage.mapOut (Restart.fillH ((S₁ h').track s₁)) (gridPt n (E.indicator (fun h'' => f₀ h'' (z + (x₁ : ℂ))) h))) h := by
          refine measurable_of_countable_range_comp (f := fun h => gridPt n (E.indicator (fun h'' => f₀ h'' (z + (x₁ : ℂ))) h))
            hgrid_m (countable_range_gridPt n) fun q _ => ?_
          by_cases hqH : q ∈ H
          · exact hmapA₁_m q hqH
          · have h0 : (fun h => {h' | h' ∈ E ∧ Continuous (S₁ h').η ∧ (S₁ h').η 0 = 0 ∧
                q ∈ H \ Restart.fillH ((S₁ h').track s₁)}.indicator
                (fun h' => ConformalImage.mapOut (Restart.fillH ((S₁ h').track s₁)) q) h) = 0 :=
              funext fun h => indicator_of_notMem (fun hh => hqH hh.2.2.2.1) _
            rw [h0]; exact measurable_const
        exact h1.sub hW_m
      have happ_lim : ∀ᵐ h ∂P.restrict E, Tendsto (fun n => pt (app n h)) atTop
          (𝓝 (C_raw h ⟨pt z, subset_closure ⟨z, hz, rfl⟩⟩)) := by
        filter_upwards [ae_restrict_mem hEm, hE_val] with h hE ⟨hga, h0a, hval, hloc⟩
        have hok : h ∈ E_ok := ⟨hE, hga, h0a, hval, hloc⟩
        have hCw : C_raw h ⟨pt z, subset_closure ⟨z, hz, rfl⟩⟩ =
            pt (ConformalImage.mapOut (Restart.fillH ((S₁ h).track s₁)) (f₀ h (z + (x₁ : ℂ))) - ((S₁ h).W s₁ : ℂ)) := by
          simp only [C_raw, dif_pos hok, ContinuousMap.coe_mk]
          have hne : (postCutLaunch w₁ (S₁ h) s₁ (f₀ h) (f_ext h) (a₀ h) x₁).embed (pt z) ≠ pole := fun hp =>
            hval.2.2.2.2.2.1 (hp ▸ ⟨pt z, subset_closure ⟨z, hz, rfl⟩, rfl⟩)
          rw [← N74_1Full.pt_value hne]
          exact congrArg pt (hloc z hz).2
        rw [hCw]
        apply OnePoint.continuous_coe.continuousAt.tendsto.comp
        have h0_eta : (S₁ h).η 0 = 0 := by have := hga.1.2.1; rwa [h0a] at this
        have hcont_eta : Continuous (S₁ h).η := N2_5.continuous_eta_of_generated hga
        have hA_h : ConformalImage.IsHPHull (Restart.fillH ((S₁ h).track s₁)) := N29_3.isHPHull hga.1.1 h0_eta s₁
        have hopen : IsOpen (H \ Restart.fillH ((S₁ h).track s₁)) := hA_h.isOpen
        have hcont := (ConformalImage.isMapOut_mapOut hA_h).1.1.continuousOn.continuousAt (hopen.mem_nhds (hloc z hz).1)
        have hgrid_lim : Tendsto (fun n => gridPt n (f₀ h (z + (x₁ : ℂ)))) atTop (𝓝 (f₀ h (z + (x₁ : ℂ)))) :=
          tendsto_gridPt _
        refine ((hcont.tendsto.comp hgrid_lim).sub tendsto_const_nhds).congr' ?_
        filter_upwards [hgrid_lim (hopen.mem_nhds (hloc z hz).1)] with n hn
        simp only [app, indicator_of_mem hE,
          indicator_of_mem (show h ∈ {h' | h' ∈ E ∧ Continuous (S₁ h').η ∧ (S₁ h').η 0 = 0 ∧
            gridPt n (f₀ h (z + (x₁ : ℂ))) ∈ H \ Restart.fillH ((S₁ h').track s₁)} from ⟨hE, hcont_eta, h0_eta, hn⟩)]
      exact aemeasurable_of_tendsto_metrizable_ae atTop (fun n => OnePoint.continuous_coe.measurable.comp (happ_m n)) happ_lim
    obtain ⟨D, hD_sub, hD_ct, hD_dense⟩ : ∃ D : Set K, (∀ x ∈ D, x.1 ∈ onSphere nx.toNest.outer.inside) ∧ D.Countable ∧ Dense D := by
      have hopen_sub : Dense {x : K | x.1 ∈ onSphere nx.toNest.outer.inside} := fun x => by
        rw [mem_closure_iff]; intro U hUo hxU
        obtain ⟨V, hVo, rfl⟩ := isOpen_induced_iff.1 hUo
        obtain ⟨p, hpV, hpI⟩ := mem_closure_iff.1 x.2 V hVo hxU
        exact ⟨⟨p, subset_closure hpI⟩, hpV, hpI⟩
      obtain ⟨D, hD_sub, hD_ct, hD_cl⟩ := TopologicalSpace.exists_countable_dense_subset {x : K | x.1 ∈ onSphere nx.toNest.outer.inside}
      exact ⟨D, fun x hx => hD_sub hx, hD_ct, fun x => by rw [hD_cl]; exact hopen_sub x⟩
    have hCraw_aem : AEMeasurable C_raw (P.restrict E) :=
      aemeasurable_continuousMap_of_dense_eval hD_ct hD_dense fun x hx => by
        obtain ⟨z, hz, hzx⟩ := hD_sub x hx
        have hxeq : x = ⟨pt z, subset_closure ⟨z, hz, rfl⟩⟩ := Subtype.ext hzx
        rw [hxeq]; exact hpt_aem z hz
    refine ⟨hCraw_aem.mk C_raw, hCraw_aem.measurable_mk, ?_⟩
    filter_upwards [ae_restrict_mem hEm, hE_val, hCraw_aem.ae_eq_mk] with h hE ⟨hga, h0a, hval, hloc⟩ hmk x
    rw [← hmk]
    simp only [C_raw, dif_pos (show h ∈ E_ok from ⟨hE, hga, h0a, hval, hloc⟩), ContinuousMap.coe_mk]
  obtain ⟨C_emb, hC_m, hC_ae⟩ := hC_aem
  have hgeom_lf : ∀ᵐ h ∂P, ((S₁ h).liftedFuture s₁).start = pt 0 ∧ ((S₁ h).liftedFuture s₁).trace ⊆ closure half := by
    have hx : ∀ m : MushroomNestSpec, ∃ G : Fld m.toNest.middle.inside → Curve, Measurable G ∧
        ∀ L : Launch, L.valid m.toNest → (Launch.mk Word.bare id (fun _ => 0)).matchesOn m.toNest k L →
          ∀ᵐ z ∂paired k L.word, G (L.localField m.toNest k z.2) = L.segment m.toNest z.1 := fun m => by
      obtain ⟨G, hGm, -, hGB⟩ := N5_2.fixed_ambient_graph hk.1 (n4_1 k hk.1).1 m.toNest_valid word_bare_ready
      refine ⟨G, hGm, fun L hL hM => ?_⟩
      have h1 := hGB L hL hM
      rw [paired_eq_map_graphPath hk.1 hL.1.1]
      exact ae_map_of_ae (((N15_6.fieldGraph_graphPath hk.1 hL.1.1).1).prodMk measurable_id).aemeasurable h1
    choose G_b hGb_m hGb_ag using hx
    exact (ae_preCond_hull_graph_at_const hk hw₁ hs₁ hS₁ G_b hGb_m hGb_ag).mono fun _ h => ⟨h.1, h.2.1⟩
  refine (hS₀_m.comp_aemeasurable (hC_m.aemeasurable.prodMk (hlf_aem.mono_measure Measure.restrict_le_self))).congr ?_
  filter_upwards [hC_ae, hE_val, ae_restrict_of_ae hgeom_lf] with h hCh ⟨_, _, hval, _⟩ ⟨h0, htr⟩
  exact (hS₀_eq (C_emb h) (postCutLaunch w₁ (S₁ h) s₁ (f₀ h) (f_ext h) (a₀ h) x₁) hval hCh _ h0 htr).symm

/-! ### 3. Both-openings reference corridor graph identification (`ae_ref_corridor_graph_eq`) -/

/-- **Both-openings reference corridor graph identification**:
Constructs `Ψ : Fld p.obsWin → Curve × Curve` (the exact common ambient graph from
`common_passage_graph_on_corridor` / `corridor_common_graph`) such that:
1. `Measurable Ψ`,
2. On `g.steps.law`, `Ψ (restrictField p.obsWin h)` equals the translated mushroom-exit segments of
   `(g.steps.line k g.x g.α h, g.steps.line k g.y g.β h)`, AND
3. On `P_ref.restrict E_cor_m`, `Ψ (T_p h)` equals the translated `postCutLaunch` segments of
   `((S_x h).liftedFuture s_x, (S_y h).liftedFuture s_y)`! -/
theorem ae_ref_corridor_graph_eq {k δ_col : ℝ} {e : Side} {g : GatePair}
    (hk : flowing k) (hg : g.ordered k e)
    (t_L t_R : ℚ) (htL : 0 < (t_L : ℝ)) (htR : 0 < (t_R : ℝ)) (hδ : 0 < δ_col)
    {E_cor_m : Set HField} (hEcor_m : MeasurableSet E_cor_m)
    {A_L A_R A_u : HField → Window} {M_u : HField → HField}
    {f₀ : HField → ℂ → ℂ} {a₀ : HField → ℂ → ℝ} {uL_of uR_of : HField → ℝ}
    (hAL_m : Measurable A_L) (hAR_m : Measurable A_R)
    (hAu_eq : A_u = fun h => leaveOpen hWin ![A_L h, A_R h]) (hMu_m : Measurable M_u)
    (hAL_sub : ∀ h, A_L h ≤ hWin) (hAR_sub : ∀ h, A_R h ≤ hWin)
    (hCL : Containment (Background.proper hWin ((refWordL k (e.sign * g.height k)).mean k))
      ((refWordL k (e.sign * g.height k)).field k) id A_L)
    (hCR : Containment (Background.proper hWin ((refWordL k (e.sign * g.height k)).mean k))
      ((refWordL k (e.sign * g.height k)).field k) id A_R)
    (hLM_u : LocalMean (Background.proper hWin ((refWordL k (e.sign * g.height k)).mean k))
      ((refWordL k (e.sign * g.height k)).field k) id A_u M_u)
    (hEcor_det : ∀ h₁ h₂ : HField, h₁ ∈ E_cor_m → h₂ ∈ E_cor_m →
      A_u h₁ = A_u h₂ → A_L h₁ = A_L h₂ → A_R h₁ = A_R h₂ →
      EqOn (f₀ h₁) (f₀ h₂) H ∧ EqOn (a₀ h₁) (a₀ h₂) H ∧
      (N62_4.uniformStageGraph ((k, refWordL k (e.sign * g.height k)), h₁)).track (t_L : ℝ).toNNReal =
        (N62_4.uniformStageGraph ((k, refWordL k (e.sign * g.height k)), h₂)).track (t_L : ℝ).toNNReal ∧
      (N62_4.uniformStageGraph ((k, refWordR k (e.sign * g.height k)), shift h₁ (-(e.sign * g.height k)))).track (t_R : ℝ).toNNReal =
        (N62_4.uniformStageGraph ((k, refWordR k (e.sign * g.height k)), shift h₂ (-(e.sign * g.height k)))).track (t_R : ℝ).toNNReal ∧
      (N62_4.uniformStageGraph ((k, refWordL k (e.sign * g.height k)), h₁)).W (t_L : ℝ).toNNReal =
        (N62_4.uniformStageGraph ((k, refWordL k (e.sign * g.height k)), h₂)).W (t_L : ℝ).toNNReal ∧
      (N62_4.uniformStageGraph ((k, refWordR k (e.sign * g.height k)), shift h₁ (-(e.sign * g.height k)))).W (t_R : ℝ).toNNReal =
        (N62_4.uniformStageGraph ((k, refWordR k (e.sign * g.height k)), shift h₂ (-(e.sign * g.height k)))).W (t_R : ℝ).toNNReal)
    (hEcor_props : ∀ᵐ h ∂((refWordL k (e.sign * g.height k)).field k).restrict E_cor_m,
      let d := e.sign * g.height k
      let S_L := N62_4.uniformStageGraph ((k, refWordL k d), h)
      let S_R := N62_4.uniformStageGraph ((k, refWordR k d), shift h (-d))
      let s_L := (t_L : ℝ).toNNReal
      let s_R := (t_R : ℝ).toNNReal
      let B := Restart.fillH (Restart.prefixSet S_L.η s_L S_R.η s_R)
      let x_min := e.select g.y g.x
      let x_max := e.select g.x g.y
      ActiveCapSep S_L S_R t_L t_R ∧
      points (A_L h) = H \ (H ∩ S_L.track s_L) ∧
      points (A_R h) = H \ (H ∩ S_R.track s_R) ∧
      points (A_u h) = H \ (H ∩ (S_L.track s_L ∪ S_R.track s_R)) ∧
      ConformalImage.IsHPHull B ∧
      uL_of h < uR_of h ∧
      (∀ w ∈ H, ConformalImage.mapOut B (f₀ h w) =
        (((uR_of h - uL_of h) / (x_max - x_min) : ℝ) : ℂ) * w +
          ((uL_of h - ((uR_of h - uL_of h) / (x_max - x_min)) * x_min : ℝ) : ℂ)) ∧
      Harmonic (points (A_u h)) (hvalue (M_u h)) ∧
      DifferentiableOn ℂ (f₀ h) H ∧ BijOn (f₀ h) H (H \ B) ∧
      (∃ f_ext : ℂ → ℂ, ContinuousOn f_ext Hbar ∧ EqOn f_ext (f₀ h) H ∧
        f_ext (x_min : ℂ) = S_L.η s_L ∧ f_ext (x_max : ℂ) = S_R.η s_R ∧
        MapsTo f_ext ((fun t : ℝ => (t : ℂ)) '' Ioo (x_min - δ_col) (x_min + δ_col)) H ∧
        MapsTo f_ext ((fun t : ℝ => (t : ℂ)) '' Ioo (x_max - δ_col) (x_max + δ_col)) H) ∧
      Lift H (f₀ h) (a₀ h) ∧
      (∀ w ∈ H, a₀ h w = -(RLC.G8Det.Late.canonDerivLog B (f₀ h w)).im) ∧
      (∀ t ∈ Ioo (x_min - δ_col) (x_min + δ_col),
        Tendsto (fun z =>
          hvalue (M_u h) (f₀ h z) +
            chi k * (RLC.G8Det.Late.canonDerivLog (Restart.fillH (S_L.track s_L)) (f₀ h z)).im -
            Word.bare.mean k (ConformalImage.mapOut (Restart.fillH (S_L.track s_L)) (f₀ h z) - (S_L.W s_L : ℂ)))
          (𝓝[H] (t : ℂ)) (𝓝 0)) ∧
      (∀ t ∈ Ioo (x_max - δ_col) (x_max + δ_col),
        Tendsto (fun z =>
          hvalue (M_u h) (f₀ h z) - d +
            chi k * (RLC.G8Det.Late.canonDerivLog (Restart.fillH (S_R.track s_R)) (f₀ h z)).im -
            Word.bare.mean k (ConformalImage.mapOut (Restart.fillH (S_R.track s_R)) (f₀ h z) - (S_R.W s_R : ℂ)))
          (𝓝[H] (t : ℂ)) (𝓝 0)) ∧
      S_L.generated ∧ Continuous S_L.W ∧ S_L.W 0 = 0 ∧ S_L.life = ⊤ ∧
      S_L.path.Simple ∧ halfChord S_L.path ∧ MapsTo S_L.path.run (Ioo 0 1) half ∧
      S_R.generated ∧ Continuous S_R.W ∧ S_R.W 0 = 0 ∧ S_R.life = ⊤ ∧
      S_R.path.Simple ∧ halfChord S_R.path ∧ MapsTo S_R.path.run (Ioo 0 1) half ∧
      Pasted S_L.path S_R.path .right ∧ Pasted S_R.path S_L.path .left)
    (hf₀_m : ∀ z ∈ H, Measurable fun h => E_cor_m.indicator (fun h' => f₀ h' z) h)
    {r_x r_y : ℝ} (hrx : 0 < r_x) (hry : 0 < r_y)
    (hfree_x : ∀ u ∈ Ioo (-r_x) r_x, u ≠ 0 →
      u ∉ (g.steps.word k g.x g.α).marks ∧ (g.steps.word k g.x g.α).heights k u = if u < 0 then -lam k else lam k)
    (hfree_y : ∀ u ∈ Ioo (-r_y) r_y, u ≠ 0 →
      u ∉ (g.steps.word k g.y g.β).marks ∧ (g.steps.word k g.y g.β).heights k u = if u < 0 then -lam k else lam k)
    (p : CorridorNestSpec g (min δ_col (min r_x r_y)))
    (hTp_aem : AEMeasurable (fun h => coordField p.obsWin (f₀ h) (a₀ h) (chi k)
      (shift h (e.select (-g.β * chi k) (-(e.sign * g.height k) - g.β * chi k))))
      (((refWordL k (e.sign * g.height k)).field k).restrict E_cor_m)) :
    let d := e.sign * g.height k
    let c_shift := e.select (-g.β * chi k) (-d - g.β * chi k)
    let P_ref := (refWordL k d).field k
    let S_L : HField → Stage := fun h => N62_4.uniformStageGraph ((k, refWordL k d), h)
    let S_R : HField → Stage := fun h => N62_4.uniformStageGraph ((k, refWordR k d), shift h (-d))
    let T_p : HField → Fld p.obsWin := fun h => coordField p.obsWin (f₀ h) (a₀ h) (chi k) (shift h c_shift)
    ∃ Ψ : Fld p.obsWin → Curve × Curve,
      Measurable Ψ ∧
      (∀ᵐ h ∂g.steps.law,
        (Ψ (restrictField p.obsWin h)).1 =
          ((g.steps.line k g.x g.α h).map (translate (-g.x))).through p.nx.toNest.inner.edge.trace
            |>.map (translate g.x) ∧
        (Ψ (restrictField p.obsWin h)).2 =
          ((g.steps.line k g.y g.β h).map (translate (-g.y))).through p.ny.toNest.inner.edge.trace
            |>.map (translate g.y)) ∧
      (∀ᵐ h ∂P_ref.restrict E_cor_m,
        ∃ f_ext : ℂ → ℂ, ContinuousOn f_ext Hbar ∧ EqOn f_ext (f₀ h) H ∧
          let s_L := (t_L : ℝ).toNNReal
          let s_R := (t_R : ℝ).toNNReal
          let S_x := e.select (S_R h) (S_L h)
          let S_y := e.select (S_L h) (S_R h)
          let s_x := e.select s_R s_L
          let s_y := e.select s_L s_R
          let w_x := e.select (refWordR k d) (refWordL k d)
          let w_y := e.select (refWordL k d) (refWordR k d)
          let Bx := postCutLaunch w_x S_x s_x (f₀ h) f_ext (a₀ h) g.x
          let By := postCutLaunch w_y S_y s_y (f₀ h) f_ext (a₀ h) g.y
          f_ext (g.x : ℂ) = S_x.η s_x ∧ f_ext (g.y : ℂ) = S_y.η s_y ∧
          Bx.valid p.nx.toNest ∧ By.valid p.ny.toNest ∧
          (Ψ (T_p h)).1 = (Bx.segment p.nx.toNest (S_x.liftedFuture s_x)).map (translate g.x) ∧
          (Ψ (T_p h)).2 = (By.segment p.ny.toNest (S_y.liftedFuture s_y)).map (translate g.y)) := by
  intro d c_shift P_ref S_L S_R T_p
  have hd : 0 < d := hg.2.2
  have hm_gt : -2 < d / lam k - 2 := by linarith [div_pos hd (lam_pos hk.1)]
  have hwL_leg := refWordL_legal hk hd
  have hwR_leg := refWordR_legal hk hd
  obtain ⟨hP, hSL, hSR, _, _⟩ := refPair_couplings hk hd
  haveI : IsProbabilityMeasure P_ref := hP
  let s_L := (t_L : ℝ).toNNReal
  let s_R := (t_R : ℝ).toNNReal
  have hsL_pos : 0 < s_L := Real.toNNReal_pos.2 htL
  have hsR_pos : 0 < s_R := Real.toNNReal_pos.2 htR
  have hsub_x' : (fun z => z + (g.x : ℂ)) '' points p.nx.toNest.middle.inside ⊆ points p.obsWin := by
    rw [p.obsWin_points]; exact p.hsub_x
  have hsub_y' : (fun z => z + (g.y : ℂ)) '' points p.ny.toNest.middle.inside ⊆ points p.obsWin := by
    rw [p.obsWin_points]; exact p.hsub_y
  obtain ⟨Gx, hGx_m, hGx_A, hGx_B⟩ :=
    common_passage_graph_on_corridor hk hg.1.1 hg.1.2.2.1 p.nx.toNest_valid hsub_x'
  obtain ⟨Gy, hGy_m, hGy_A, hGy_B⟩ :=
    common_passage_graph_on_corridor hk hg.1.1 hg.1.2.2.2 p.ny.toNest_valid hsub_y'
  let Ψ : Fld p.obsWin → Curve × Curve := fun u =>
    ((Gx (pullToOpening g.x g.α k u)).map (translate g.x),
     (Gy (pullToOpening g.y g.β k u)).map (translate g.y))
  have htr_m : ∀ x : ℝ, Measurable (fun c : Curve => c.map (translate x)) := fun x =>
    (N17_2Chart.continuous_mapCurve (N5_2.continuous_translate x)).measurable
  have hΨ_m : Measurable Ψ :=
    ((htr_m g.x).comp (hGx_m.comp (measurable_pullToOpening g.x g.α k hsub_x'))).prodMk
      ((htr_m g.y).comp (hGy_m.comp (measurable_pullToOpening g.y g.β k hsub_y')))
  -- Gate-side agreement of `Ψ` (exact same calculation as `corridor_common_graph`):
  have hΨ_g : ∀ᵐ h ∂g.steps.law,
      (Ψ (restrictField p.obsWin h)).1 =
        ((g.steps.line k g.x g.α h).map (translate (-g.x))).through p.nx.toNest.inner.edge.trace
          |>.map (translate g.x) ∧
      (Ψ (restrictField p.obsWin h)).2 =
        ((g.steps.line k g.y g.β h).map (translate (-g.y))).through p.ny.toNest.inner.edge.trace
          |>.map (translate g.y) := by
    have hpull_comm : ∀ (x θ : ℝ) (N : Nest) (hN : N.valid),
        ((fun z => z + (x : ℂ)) '' points N.middle.inside ⊆ points p.obsWin) →
        ∀ h : HField,
          pullToOpening (W := p.obsWin) (N := N) x θ k (restrictField p.obsWin h) =
            (Launch.mk (g.steps.word k x θ) id (fun _ => 0)).localField N k
              (pullAdd hWin (fun z => z + (x : ℂ)) (fun _ => θ * chi k) h) := fun x θ N hN hsub h => by
      have hN_le : N.middle.inside ≤ hWin := hN.2.1.2.2.1.1
      unfold pullToOpening Launch.localField coordField
      rw [← N21_2.pullAdd_id_restrict p.obsWin_sub_H h,
        N4_6FieldCompose.pullAdd_comp differentiableOn_id (injOn_id _) p.obsWin_sub_H continuousOn_const
          (differentiableOn_id.add (differentiableOn_const _)) (fun _ _ _ _ h' => add_right_cancel h')
          (fun z hz => hsub ⟨z, hz, rfl⟩) continuousOn_const]
      have h0 : (fun _ : ℂ => -(chi k) * (0 : ℝ)) = fun _ => 0 := by funext _; ring
      rw [h0, N21_2.pullAdd_id_restrict hN_le, N21_2.restrictField_pullAdd hN_le
        (differentiableOn_id.add (differentiableOn_const _)) (fun _ _ _ _ h' => add_right_cancel h')
        (fun z hz => by change 0 < (z + (x : ℂ)).im; simpa using hz) continuousOn_const]
      exact N4_6FieldRead.pullAdd_congr_on (fun _ _ => rfl) (fun _ _ => by simp)
    have htr_cancel : ∀ (x : ℝ) (c : Curve), (c.map (translate x)).map (translate (-x)) = c := fun x c => by
      rw [N61_1.map_comp_curve (N5_2.continuous_translate x) (N5_2.continuous_translate (-x))]
      have hid : translate (-x) ∘ translate x = id := funext fun q => by cases q <;> simp [translate, OnePoint.map]
      rw [hid]; exact N1_2.map_eq_self (N4_3Rep.hasRep c) fun _ _ => rfl
    have hm_tr_x : Measurable (fun h : HField => pullAdd hWin (fun z => z + (g.x : ℂ)) (fun _ => g.α * chi k) h) :=
      N4_1.measurable_pullAdd (differentiableOn_id.add (differentiableOn_const _))
        (fun _ _ _ _ h => add_right_cancel h) (fun z hz => by change 0 < (z + (g.x : ℂ)).im; simpa using hz)
        (fun _ _ => by simp) continuousOn_const
    have hm_tr_y : Measurable (fun h : HField => pullAdd hWin (fun z => z + (g.y : ℂ)) (fun _ => g.β * chi k) h) :=
      N4_1.measurable_pullAdd (differentiableOn_id.add (differentiableOn_const _))
        (fun _ _ _ _ h => add_right_cancel h) (fun z hz => by change 0 < (z + (g.y : ℂ)).im; simpa using hz)
        (fun _ _ => by simp) continuousOn_const
    rw [← N42_1WordField.word_flow_field_law hg.1.1 hk.1 g.x g.α] at hGx_A
    rw [← N42_1WordField.word_flow_field_law hg.1.1 hk.1 g.y g.β] at hGy_A
    filter_upwards [ae_of_ae_map hm_tr_x.aemeasurable hGx_A, ae_of_ae_map hm_tr_y.aemeasurable hGy_A] with h hx hy
    refine ⟨?_, ?_⟩
    · simp only [Ψ]; rw [hpull_comm g.x g.α _ p.nx.toNest_valid hsub_x' h, hx]; unfold Steps.line Launch.segment; rw [htr_cancel]; rfl
    · simp only [Ψ]; rw [hpull_comm g.y g.β _ p.ny.toNest_valid hsub_y' h, hy]; unfold Steps.line Launch.segment; rw [htr_cancel]; rfl
  have hcal := shift_boundary_calibration (k := k) (g := g) (e := e)
  let f_ext_of : HField → ℂ → ℂ := fun h =>
    if hex : ∃ f_ext : ℂ → ℂ, ContinuousOn f_ext Hbar ∧ EqOn f_ext (f₀ h) H ∧
        f_ext ((e.select g.y g.x : ℝ) : ℂ) = (S_L h).η s_L ∧
        f_ext ((e.select g.x g.y : ℝ) : ℂ) = (S_R h).η s_R ∧
        MapsTo f_ext ((fun t : ℝ => (t : ℂ)) '' Ioo (e.select g.y g.x - δ_col) (e.select g.y g.x + δ_col)) H ∧
        MapsTo f_ext ((fun t : ℝ => (t : ℂ)) '' Ioo (e.select g.x g.y - δ_col) (e.select g.x g.y + δ_col)) H
    then hex.choose else f₀ h
  have hpath_L : ∀ᵐ h ∂P_ref, ∃ B_bm : ℝ≥0 → ℝ,
      IsIntegratedSLEPath k (refWordL k d).xL (refWordL k d).xR (refWordL k d).ρL (refWordL k d).ρR
        (S_L h).W (fun i => (S_L h).toDrive.left (refWordL k d) i)
        (fun j => (S_L h).toDrive.right (refWordL k d) j) B_bm (S_L h).life :=
    N27_4.ae_isIntegratedSLEPath_of_hasLaw hk.1 hwL_leg.1 hSL
  have hpath_R : ∀ᵐ h ∂P_ref, ∃ B_bm : ℝ≥0 → ℝ,
      IsIntegratedSLEPath k (refWordR k d).xL (refWordR k d).xR (refWordR k d).ρL (refWordR k d).ρR
        (S_R h).W (fun i => (S_R h).toDrive.left (refWordR k d) i)
        (fun j => (S_R h).toDrive.right (refWordR k d) j) B_bm (S_R h).life :=
    N27_4.ae_isIntegratedSLEPath_of_hasLaw hk.1 hwR_leg.1 hSR
  have hSL_m : Measurable S_L := N62_4.measurable_uniformStageGraph.comp (measurable_const.prodMk measurable_id)
  have hSR_m : Measurable S_R := N62_4.measurable_uniformStageGraph.comp (measurable_const.prodMk (N25_2.measurable_add_fld _))
  have hmapAL_m : ∀ z ∈ H, Measurable fun h =>
      {h' | h' ∈ E_cor_m ∧ Continuous (S_L h').η ∧ (S_L h').η 0 = 0 ∧ z ∈ H \ Restart.fillH ((S_L h').track s_L)}.indicator
        (fun h' => ConformalImage.mapOut (Restart.fillH ((S_L h').track s_L)) z) h := fun z _ => by
    convert (measurable_indicator_mapOut_of_stage hSL_m s_L z).indicator hEcor_m using 1
    funext h; by_cases h1 : h ∈ E_cor_m <;> by_cases h2 : Continuous (S_L h).η ∧ (S_L h).η 0 = 0 ∧ z ∈ H \ Restart.fillH ((S_L h).track s_L) <;> simp [h1, h2]
  have hmapAR_m : ∀ z ∈ H, Measurable fun h =>
      {h' | h' ∈ E_cor_m ∧ Continuous (S_R h').η ∧ (S_R h').η 0 = 0 ∧ z ∈ H \ Restart.fillH ((S_R h').track s_R)}.indicator
        (fun h' => ConformalImage.mapOut (Restart.fillH ((S_R h').track s_R)) z) h := fun z _ => by
    convert (measurable_indicator_mapOut_of_stage hSR_m s_R z).indicator hEcor_m using 1
    funext h; by_cases h1 : h ∈ E_cor_m <;> by_cases h2 : Continuous (S_R h).η ∧ (S_R h).η 0 = 0 ∧ z ∈ H \ Restart.fillH ((S_R h).track s_R) <;> simp [h1, h2]
  have hboth_valid : ∀ᵐ h ∂P_ref.restrict E_cor_m,
      let f_ext := f_ext_of h
      ContinuousOn f_ext Hbar ∧ EqOn f_ext (f₀ h) H ∧
      f_ext ((e.select g.y g.x : ℝ) : ℂ) = (S_L h).η s_L ∧
      f_ext ((e.select g.x g.y : ℝ) : ℂ) = (S_R h).η s_R ∧
      MapsTo f_ext ((fun t : ℝ => (t : ℂ)) '' Ioo (e.select g.y g.x - δ_col) (e.select g.y g.x + δ_col)) H ∧
      MapsTo f_ext ((fun t : ℝ => (t : ℂ)) '' Ioo (e.select g.x g.y - δ_col) (e.select g.x g.y + δ_col)) H ∧
      (let S_x := e.select (S_R h) (S_L h); let S_y := e.select (S_L h) (S_R h)
       let s_x := e.select s_R s_L; let s_y := e.select s_L s_R
       let w_x := e.select (refWordR k d) (refWordL k d); let w_y := e.select (refWordL k d) (refWordR k d)
       (postCutLaunch w_x S_x s_x (f₀ h) f_ext (a₀ h) g.x).valid p.nx.toNest ∧
       (Launch.mk (g.steps.word k g.x g.α) id (fun _ => 0)).matchesOn p.nx.toNest k
         (postCutLaunch w_x S_x s_x (f₀ h) f_ext (a₀ h) g.x) ∧
       (postCutLaunch w_y S_y s_y (f₀ h) f_ext (a₀ h) g.y).valid p.ny.toNest ∧
       (Launch.mk (g.steps.word k g.y g.β) id (fun _ => 0)).matchesOn p.ny.toNest k
         (postCutLaunch w_y S_y s_y (f₀ h) f_ext (a₀ h) g.y)) := by
    have hxmin : e.select g.y g.x < e.select g.x g.y := by
      have h1 := hg.2.1; cases e <;> simp [Side.select, Side.sign] at h1 ⊢ <;> linarith
    have hwA_x_r := freeAt_word_ready hk.1 hg.1.1 hg.1.2.2.1
    have hwA_y_r := freeAt_word_ready hk.1 hg.1.1 hg.1.2.2.2
    filter_upwards [hEcor_props, ae_restrict_of_ae hpath_L, ae_restrict_of_ae hpath_R] with h hp hpL hpR
    obtain ⟨hact, _, _, _, hB_h, hu_lt, hmo_f₀, _, hf₀_d, hf₀_bij, hex_f, ha₀_l, ha₀_eq, _, _,
      hgaL, hWL, h0L, hlL, hsaL, hhL, hintL, hgaR, hWR, h0R, hlR, hsaR, hhR, hintR, hLR, hRL⟩ := hp
    have hspec := hex_f.choose_spec
    have hfext_eq_def : f_ext_of h = hex_f.choose := dif_pos hex_f
    rw [hfext_eq_def]
    obtain ⟨u_L', u_R', δ', hδ', ψ', hu'_lt, hψ'_c, hψ'_bij, hgB_ψ', hψ'_L, hψ'_R,
      ⟨τL_ext, hτL_eq, hτL_rbc, hτL_0⟩, hθL, ⟨τR_ext, hτR_eq, hτR_rbc, hτR_0⟩, hθR⟩ :=
      twoSlit_order_and_zero_winding_of_pasted (x_min := e.select g.y g.x) (x_max := e.select g.x g.y) hxmin
        hgaL hWL h0L hlL hsaL hhL hintL hgaR hWR h0R hlR hsaR hhR hintR hLR hRL hact hact.2.2.2.2.2.1
    -- Identify `(u_L', u_R') = (uL_of h, uR_of h)` from `f_ext x_min = (S_L h).η s_L`, `f_ext x_max = (S_R h).η s_R`,
    -- and `mapOut B (f₀ h w) = a_aff * w + b_aff`!
    have hu_same : u_L' = uL_of h ∧ u_R' = uR_of h := by
      have ha_pos := div_pos (sub_pos.2 hu_lt) (sub_pos.2 hxmin)
      have ha'_pos := div_pos (sub_pos.2 hu'_lt) (sub_pos.2 hxmin)
      have hB_eq_L : ∀ w ∈ H, f₀ h w = ψ' ((((uR_of h - uL_of h) / (e.select g.x g.y - e.select g.y g.x) : ℝ) : ℂ) * w +
          ((uL_of h - ((uR_of h - uL_of h) / (e.select g.x g.y - e.select g.y g.x)) * e.select g.y g.x : ℝ) : ℂ)) := fun w hw => by
        have hw' : (((uR_of h - uL_of h) / (e.select g.x g.y - e.select g.y g.x) : ℝ) : ℂ) * w +
            ((uL_of h - ((uR_of h - uL_of h) / (e.select g.x g.y - e.select g.y g.x)) * e.select g.y g.x : ℝ) : ℂ) ∈ H := by
          change 0 < _; simp [Complex.mul_im]; exact mul_pos ha_pos hw
        exact (ConformalImage.isMapOut_mapOut hB_h).1.2.injOn (hf₀_bij.mapsTo hw) (hψ'_bij.mapsTo hw') ((hmo_f₀ w hw).trans (hgB_ψ' _ hw').symm)
      -- Taking `w → x_min` and `w → x_max` in `H` gives `ψ' (uL_of h) = (S_L h).η s_L = ψ' u_L'` and `ψ' (uR_of h) = (S_R h).η s_R = ψ' u_R'`!
      have hψ_uL : ψ' (uL_of h : ℂ) = (S_L h).η s_L := by
        have hlim1 : Tendsto (f₀ h) (𝓝[H] ((e.select g.y g.x : ℝ) : ℂ)) (𝓝 ((S_L h).η s_L)) := by
          rw [← hspec.2.2.1]; exact ((hspec.1 _ (by change 0 ≤ _; simp)).mono H_subset_Hbar).congr'
            (eventually_mem_nhdsWithin.mono fun w hw => hspec.2.1 hw)
        have hlim2 : Tendsto (f₀ h) (𝓝[H] ((e.select g.y g.x : ℝ) : ℂ)) (𝓝 (ψ' (uL_of h : ℂ))) := by
          have hc := (hψ'_c (uL_of h : ℂ) (by change 0 ≤ _; simp)).tendsto.comp
            (tendsto_nhdsWithin_iff.2 ⟨by
              have hval : (((uR_of h - uL_of h) / (e.select g.x g.y - e.select g.y g.x) : ℝ) : ℂ) * ((e.select g.y g.x : ℝ) : ℂ) +
                  ((uL_of h - ((uR_of h - uL_of h) / (e.select g.x g.y - e.select g.y g.x)) * e.select g.y g.x : ℝ) : ℂ) = (uL_of h : ℂ) := by
                push_cast; ring
              rw [← hval]; exact ((continuous_const.mul continuous_id).add continuous_const).continuousAt.tendsto.mono_left nhdsWithin_le_nhds,
              eventually_mem_nhdsWithin.mono fun w hw => H_subset_Hbar (by change 0 < _; simp [Complex.mul_im]; exact mul_pos ha_pos hw)⟩)
          exact hc.congr' (eventually_mem_nhdsWithin.mono fun w hw => (hB_eq_L w hw).symm)
        haveI : (𝓝[H] ((e.select g.y g.x : ℝ) : ℂ)).NeBot := N4_5X.nhdsWithin_QH_neBot _
        exact (tendsto_nhds_unique hlim1 hlim2).symm
      have hψ_uR : ψ' (uR_of h : ℂ) = (S_R h).η s_R := by
        have hlim1 : Tendsto (f₀ h) (𝓝[H] ((e.select g.x g.y : ℝ) : ℂ)) (𝓝 ((S_R h).η s_R)) := by
          rw [← hspec.2.2.2.1]; exact ((hspec.1 _ (by change 0 ≤ _; simp)).mono H_subset_Hbar).congr'
            (eventually_mem_nhdsWithin.mono fun w hw => hspec.2.1 hw)
        have hlim2 : Tendsto (f₀ h) (𝓝[H] ((e.select g.x g.y : ℝ) : ℂ)) (𝓝 (ψ' (uR_of h : ℂ))) := by
          have hc := (hψ'_c (uR_of h : ℂ) (by change 0 ≤ _; simp)).tendsto.comp
            (tendsto_nhdsWithin_iff.2 ⟨by
              have hne : e.select g.x g.y - e.select g.y g.x ≠ 0 := sub_ne_zero.2 hxmin.ne'
              have hval : (((uR_of h - uL_of h) / (e.select g.x g.y - e.select g.y g.x) : ℝ) : ℂ) * ((e.select g.x g.y : ℝ) : ℂ) +
                  ((uL_of h - ((uR_of h - uL_of h) / (e.select g.x g.y - e.select g.y g.x)) * e.select g.y g.x : ℝ) : ℂ) = (uR_of h : ℂ) := by
                push_cast; field_simp [hne]; ring
              rw [← hval]; exact ((continuous_const.mul continuous_id).add continuous_const).continuousAt.tendsto.mono_left nhdsWithin_le_nhds,
              eventually_mem_nhdsWithin.mono fun w hw => H_subset_Hbar (by change 0 < _; simp [Complex.mul_im]; exact mul_pos ha_pos hw)⟩)
          exact hc.congr' (eventually_mem_nhdsWithin.mono fun w hw => (hB_eq_L w hw).symm)
        haveI : (𝓝[H] ((e.select g.x g.y : ℝ) : ℂ)).NeBot := N4_5X.nhdsWithin_QH_neBot _
        exact (tendsto_nhds_unique hlim1 hlim2).symm
      exact ⟨tip_coord_unique_of_simple_slit hB_h hgaL hWL h0L hlL hsaL hhL hintL hact hψ'_c hψ'_bij hgB_ψ' hψ'_L hψ_uL,
             tip_coord_unique_of_simple_slit (fillH_prefixSet_comm (S_L h).η (S_R h).η s_L s_R ▸ hB_h)
               hgaR hWR h0R hlR hsaR hhR hintR (ActiveCapSep.symm hact) hψ'_c
               (fillH_prefixSet_comm (S_L h).η (S_R h).η s_L s_R ▸ hψ'_bij)
               (fillH_prefixSet_comm (S_L h).η (S_R h).η s_L s_R ▸ hgB_ψ') hψ'_R hψ_uR⟩
    have hf₀_eq_aff : EqOn (f₀ h) (fun w => ψ' ((((u_R' - u_L') / (e.select g.x g.y - e.select g.y g.x) : ℝ) : ℂ) * w +
        ((u_L' - ((u_R' - u_L') / (e.select g.x g.y - e.select g.y g.x)) * e.select g.y g.x : ℝ) : ℂ))) H := fun w hw => by
      rw [hu_same.1, hu_same.2]
      have ha_pos := div_pos (sub_pos.2 hu_lt) (sub_pos.2 hxmin)
      have hw' : (((uR_of h - uL_of h) / (e.select g.x g.y - e.select g.y g.x) : ℝ) : ℂ) * w +
          ((uL_of h - ((uR_of h - uL_of h) / (e.select g.x g.y - e.select g.y g.x)) * e.select g.y g.x : ℝ) : ℂ) ∈ H := by
        change 0 < _; simp [Complex.mul_im]; exact mul_pos ha_pos hw
      exact (ConformalImage.isMapOut_mapOut hB_h).1.2.injOn (hf₀_bij.mapsTo hw) (hψ'_bij.mapsTo hw') ((hmo_f₀ w hw).trans (hgB_ψ' _ hw').symm)
    have hdisj_H : Disjoint (H ∩ (S_L h).track s_L) (H ∩ (S_R h).track s_R) := hact.2.2.1
    have hALB : Restart.fillH ((S_L h).track s_L) ⊆ Restart.fillH (Restart.prefixSet (S_L h).η s_L (S_R h).η s_R) :=
      Restart.fillH_mono (fun _ hz => Or.inl hz)
    have hARB : Restart.fillH ((S_R h).track s_R) ⊆ Restart.fillH (Restart.prefixSet (S_L h).η s_L (S_R h).η s_R) :=
      Restart.fillH_mono (fun _ hz => Or.inr hz)
    obtain ⟨τL_f, hτLf_eq, hτLf_rbc, hτLf_0, hθLf⟩ :=
      extend_realBoundaryConformal_collar hδ hδ' (div_pos (sub_pos.2 hu_lt) (sub_pos.2 hxmin))
        hB_h rfl hgaL hWL h0L hgaR hdisj_H hf₀_d hf₀_bij hmo_f₀
        hspec.1 hspec.2.1 hspec.2.2.1 hspec.2.2.2.2.1
        (fun z hz => (hτL_eq hz).trans (by rw [hf₀_eq_aff hz])) hτL_rbc hτL_0
        (fun t ht => (hθL t ht).congr' (eventually_mem_nhdsWithin.mono fun z hz => by rw [hf₀_eq_aff hz]))
    obtain ⟨τR_f, hτRf_eq, hτRf_rbc, hτRf_0, hθRf⟩ :=
      extend_realBoundaryConformal_collar hδ hδ' (div_pos (sub_pos.2 hu_lt) (sub_pos.2 hxmin))
        hB_h (fillH_prefixSet_comm (S_L h).η (S_R h).η s_L s_R) hgaR hWR h0R hgaL hdisj_H.symm hf₀_d hf₀_bij hmo_f₀
        hspec.1 hspec.2.1 hspec.2.2.2.1 hspec.2.2.2.2.2
        (fun z hz => (hτR_eq hz).trans (by rw [hf₀_eq_aff hz])) hτR_rbc hτR_0
        (fun t ht => (hθR t ht).congr' (eventually_mem_nhdsWithin.mono fun z hz => by rw [hf₀_eq_aff hz]))
    refine ⟨hspec.1, hspec.2.1, hspec.2.2.1, hspec.2.2.2.1, hspec.2.2.2.2.1, hspec.2.2.2.2.2, ?_⟩
    cases he : e with
    | right =>
      simp only [Side.select] at *
      have hL := postCutLaunch_valid_and_matches hk hm_gt hδ hrx hwA_x_r hfree_x
        (p.hx_col.trans_le (min_le_left _ _)) (p.hx_col.trans_le ((min_le_right _ _).trans (min_le_left _ _)))
        hsL_pos hgaL hWL h0L hlL hsaL hhL hintL hpL.choose_spec hB_h hALB hf₀_d hf₀_bij
        hspec.1 hspec.2.1 hspec.2.2.1 hspec.2.2.2.2.1 ha₀_l ha₀_eq hτLf_eq hτLf_rbc hτLf_0 hθLf
      have hR := postCutLaunch_valid_and_matches hk hm_gt hδ hry hwA_y_r hfree_y
        (p.hy_col.trans_le (min_le_left _ _)) (p.hy_col.trans_le ((min_le_right _ _).trans (min_le_right _ _)))
        hsR_pos hgaR hWR h0R hlR hsaR hhR hintR hpR.choose_spec hB_h hARB hf₀_d hf₀_bij
        hspec.1 hspec.2.1 hspec.2.2.2.1 hspec.2.2.2.2.2 ha₀_l ha₀_eq hτRf_eq hτRf_rbc hτRf_0 hθRf
      exact ⟨hL.1, hL.2, hR.1, hR.2⟩
    | left =>
      simp only [Side.select] at *
      have hR := postCutLaunch_valid_and_matches hk hm_gt hδ hrx hwA_x_r hfree_x
        (p.hx_col.trans_le (min_le_left _ _)) (p.hx_col.trans_le ((min_le_right _ _).trans (min_le_left _ _)))
        hsR_pos hgaR hWR h0R hlR hsaR hhR hintR hpR.choose_spec hB_h hARB hf₀_d hf₀_bij
        hspec.1 hspec.2.1 hspec.2.2.2.1 hspec.2.2.2.2.2 ha₀_l ha₀_eq hτRf_eq hτRf_rbc hτRf_0 hθRf
      have hL := postCutLaunch_valid_and_matches hk hm_gt hδ hry hwA_y_r hfree_y
        (p.hy_col.trans_le (min_le_left _ _)) (p.hy_col.trans_le ((min_le_right _ _).trans (min_le_right _ _)))
        hsL_pos hgaL hWL h0L hlL hsaL hhL hintL hpL.choose_spec hB_h hALB hf₀_d hf₀_bij
        hspec.1 hspec.2.1 hspec.2.2.1 hspec.2.2.2.2.1 ha₀_l ha₀_eq hτLf_eq hτLf_rbc hτLf_0 hθLf
      exact ⟨hR.1, hR.2, hL.1, hL.2⟩
  -- Invoke `ae_ref_single_opening_graph_eq` for `S_L` (on `P_ref`) and `S_R` (on `P_ref.map (shift · (-d))`)!
  have hL_graph : ∀ᵐ h ∂P_ref.restrict E_cor_m,
      (match e with
       | .right => Gx (pullToOpening g.x g.α k (T_p h)) =
           (postCutLaunch (refWordL k d) (S_L h) s_L (f₀ h) (f_ext_of h) (a₀ h) g.x).segment p.nx.toNest ((S_L h).liftedFuture s_L)
       | .left => Gy (pullToOpening g.y g.β k (T_p h)) =
           (postCutLaunch (refWordL k d) (S_L h) s_L (f₀ h) (f_ext_of h) (a₀ h) g.y).segment p.ny.toNest ((S_L h).liftedFuture s_L)) := by
    cases he : e with
    | right =>
      simp only [Side.select] at *
      have hseg_m := aemeasurable_postCutSeg hk hwL_leg hsL_pos hSL hEcor_m (nx := p.nx) hf₀_m hSL_m hmapAL_m
        (by filter_upwards [hEcor_props, hboth_valid] with h hp hv
            refine ⟨hp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hv.2.2.2.2.2.2.1, fun z hz => ?_⟩
            have hD := hp.2.2.2.2.2.2.2.2.2.1.mapsTo (by change 0 < (z + (g.x : ℂ)).im; simpa using p.nx.toNest_valid.2.2.1.2.2.1.1 hz)
            have hALB : Restart.fillH ((S_L h).track s_L) ⊆ Restart.fillH (Restart.prefixSet (S_L h).η s_L (S_R h).η s_R) :=
              Restart.fillH_mono (fun _ hu => Or.inl hu)
            exact ⟨⟨hD.1, fun hm => hD.2 (hALB hm)⟩, localCoord_postCutEmbed_eq hALB (fun w hw => hp.2.2.2.2.2.2.2.2.2.1.mapsTo hw) hv.2.1 (p.nx.toNest_valid.2.2.1.2.2.1.1 hz)⟩)
      exact ae_ref_single_opening_graph_eq hk hm_gt hδ hwL_leg hsL_pos
        (word_harmonic_mean (refWordL k d) k) (word_field_eq_background (refWordL k d) k)
        hSL hAL_m hAR_m hMu_m hAL_sub hAR_sub hCL hCR (hAu_eq ▸ hLM_u) hEcor_m p.obsWin_sub_H hsub_x'
        (fun t ht => ⟨by linarith [ht.1, p.hx_col, min_le_left δ_col (min r_x r_y)], by linarith [ht.2, p.hx_col, min_le_left δ_col (min r_x r_y)]⟩)
        hTp_aem hseg_m hGx_m hGx_B hcal.1
        (by filter_upwards [hEcor_props, hboth_valid, ae_restrict_of_ae hpath_L] with h hp hv hpL
            have hALB : Restart.fillH ((S_L h).track s_L) ⊆ Restart.fillH (Restart.prefixSet (S_L h).η s_L (S_R h).η s_R) :=
              Restart.fillH_mono (fun _ hu => Or.inl hu)
            exact ⟨hp.2.1, hp.2.2.2.2.1, hALB,
              hp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
              hp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
              hp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
              hp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hpL,
              hp.2.2.2.2.2.2.2.2.1, hp.2.2.2.2.2.2.2.2.2.1, hp.2.2.2.2.2.2.2.2.2.2.2.1,
              ⟨f_ext_of h, hv.1, hv.2.1, hv.2.2.1, hv.2.2.2.2.1, hv.2.2.2.2.2.2.1, hv.2.2.2.2.2.2.2.1, rfl⟩,
              hp.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩)
        (fun h₁ h₂ h1 h2 hAu hAL hAR => by
          have hd' := hEcor_det h₁ h₂ h1 h2 (hAu_eq.symm ▸ hAu) hAL hAR
          exact ⟨hd'.1, hd'.2.1, hd'.2.2.1, hd'.2.2.2.2.1⟩)
    | left =>
      simp only [Side.select] at *
      have hseg_m := aemeasurable_postCutSeg hk hwL_leg hsL_pos hSL hEcor_m (nx := p.ny) hf₀_m hSL_m hmapAL_m
        (by filter_upwards [hEcor_props, hboth_valid] with h hp hv
            refine ⟨hp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hv.2.2.2.2.2.2.2.2.1, fun z hz => ?_⟩
            have hD := hp.2.2.2.2.2.2.2.2.2.1.mapsTo (by change 0 < (z + (g.y : ℂ)).im; simpa using p.ny.toNest_valid.2.2.1.2.2.1.1 hz)
            have hALB : Restart.fillH ((S_L h).track s_L) ⊆ Restart.fillH (Restart.prefixSet (S_L h).η s_L (S_R h).η s_R) :=
              Restart.fillH_mono (fun _ hu => Or.inl hu)
            exact ⟨⟨hD.1, fun hm => hD.2 (hALB hm)⟩, localCoord_postCutEmbed_eq hALB (fun w hw => hp.2.2.2.2.2.2.2.2.2.1.mapsTo hw) hv.2.1 (p.ny.toNest_valid.2.2.1.2.2.1.1 hz)⟩)
      exact ae_ref_single_opening_graph_eq hk hm_gt hδ hwL_leg hsL_pos
        (word_harmonic_mean (refWordL k d) k) (word_field_eq_background (refWordL k d) k)
        hSL hAL_m hAR_m hMu_m hAL_sub hAR_sub hCL hCR (hAu_eq ▸ hLM_u) hEcor_m p.obsWin_sub_H hsub_y'
        (fun t ht => ⟨by linarith [ht.1, p.hy_col, min_le_left δ_col (min r_x r_y)], by linarith [ht.2, p.hy_col, min_le_left δ_col (min r_x r_y)]⟩)
        hTp_aem hseg_m hGy_m hGy_B hcal.1
        (by filter_upwards [hEcor_props, hboth_valid, ae_restrict_of_ae hpath_L] with h hp hv hpL
            have hALB : Restart.fillH ((S_L h).track s_L) ⊆ Restart.fillH (Restart.prefixSet (S_L h).η s_L (S_R h).η s_R) :=
              Restart.fillH_mono (fun _ hu => Or.inl hu)
            exact ⟨hp.2.1, hp.2.2.2.2.1, hALB,
              hp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
              hp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
              hp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
              hp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hpL,
              hp.2.2.2.2.2.2.2.2.1, hp.2.2.2.2.2.2.2.2.2.1, hp.2.2.2.2.2.2.2.2.2.2.2.1,
              ⟨f_ext_of h, hv.1, hv.2.1, hv.2.2.1, hv.2.2.2.2.1, hv.2.2.2.2.2.2.2.2.1, hv.2.2.2.2.2.2.2.2.2, rfl⟩,
              hp.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩)
        (fun h₁ h₂ h1 h2 hAu hAL hAR => by
          have hd' := hEcor_det h₁ h₂ h1 h2 (hAu_eq.symm ▸ hAu) hAL hAR
          exact ⟨hd'.1, hd'.2.1, hd'.2.2.1, hd'.2.2.2.2.1⟩)
  have hR_graph : ∀ᵐ h ∂P_ref.restrict E_cor_m,
      (match e with
       | .right => Gy (pullToOpening g.y g.β k (T_p h)) =
           (postCutLaunch (refWordR k d) (S_R h) s_R (f₀ h) (f_ext_of h) (a₀ h) g.y).segment p.ny.toNest ((S_R h).liftedFuture s_R)
       | .left => Gx (pullToOpening g.x g.α k (T_p h)) =
           (postCutLaunch (refWordR k d) (S_R h) s_R (f₀ h) (f_ext_of h) (a₀ h) g.x).segment p.nx.toNest ((S_R h).liftedFuture s_R)) := by
    let φ_sh : HField → HField := fun h => shift h (-d)
    let φ_inv : HField → HField := fun h' => shift h' d
    have hφ_inv : ∀ h, φ_inv (φ_sh h) = h := fun h => by simp [φ_sh, φ_inv, N25_2Pin.shift_shift]
    have hφ_inv' : ∀ h', φ_sh (φ_inv h') = h' := fun h' => by simp [φ_sh, φ_inv, N25_2Pin.shift_shift]
    let P_ref' := (refWordR k d).field k
    have hP'_eq : P_ref' = P_ref.map φ_sh := (shift_hasLaw_refWordR hk hd).symm
    haveI : IsProbabilityMeasure P_ref' := by rw [hP'_eq]; exact Measure.isProbabilityMeasure_map (N25_2.measurable_add_fld _).aemeasurable
    let E' := φ_inv ⁻¹' E_cor_m
    have hE'_m : MeasurableSet E' := (N25_2.measurable_add_fld _) hEcor_m
    have hres_eq : P_ref'.restrict E' = (P_ref.restrict E_cor_m).map φ_sh := by
      rw [hP'_eq, Measure.restrict_map (N25_2.measurable_add_fld _) hE'_m]
      congr 1; ext h; simp [E', hφ_inv]
    let S_R' : HField → Stage := fun h' => N62_4.uniformStageGraph ((k, refWordR k d), h')
    have hSR'_law : HasLaw (fun h' => (S_R' h', h')) (coupled k (refWordR k d)) P_ref' := by
      rw [hP'_eq]; exact ⟨(N62_4.measurable_uniformStageGraph.comp (measurable_const.prodMk measurable_id) |>.prodMk measurable_id).aemeasurable,
        by rw [Measure.map_map (N62_4.measurable_uniformStageGraph.comp (measurable_const.prodMk measurable_id) |>.prodMk measurable_id)
              (N25_2.measurable_add_fld _)]; exact hSR.2⟩
    let A1' : HField → Window := fun h' => A_R (φ_inv h')
    let A2' : HField → Window := fun h' => A_L (φ_inv h')
    let Mu' : HField → HField := fun h' => shift (M_u (φ_inv h')) (-d)
    have hC1' := containment_pushforward_shift hCR (-d) (refWord_mean_sub hk hd)
    have hC2' := containment_pushforward_shift hCL (-d) (refWord_mean_sub hk hd)
    have hLM' := localMean_pushforward_shift (hAu_eq ▸ hLM_u) (-d) (refWord_mean_sub hk hd)
    have hAu'_comm : (fun h' => leaveOpen hWin ![A1' h', A2' h']) = fun h' => A_u (φ_inv h') := by
      funext h'; rw [hAu_eq]; exact N27_4.leaveOpen_fin2_comm hWin _ _
    have hsh_cancel : ∀ h', shift h' (d + c_shift) = shift (φ_inv h') c_shift := fun h' => by
      simp [φ_inv, N25_2Pin.shift_shift, add_comm]
    have hTp'_aem : AEMeasurable (fun h' => coordField p.obsWin (f₀ (φ_inv h')) (a₀ (φ_inv h')) (chi k) (shift h' (d + c_shift))) (P_ref'.restrict E') := by
      rw [hres_eq]
      refine ⟨(hTp_aem.mk T_p) ∘ φ_inv, hTp_aem.measurable_mk.comp (N25_2.measurable_add_fld _), ?_⟩
      exact ae_map_of_ae (N25_2.measurable_add_fld _).aemeasurable
        (hTp_aem.ae_eq_mk.mono fun h hh => by simpa [T_p, hsh_cancel, hφ_inv] using hh)
    have hR' : ∀ᵐ h' ∂P_ref'.restrict E',
        (match e with
         | .right => Gy (pullToOpening g.y g.β k (coordField p.obsWin (f₀ (φ_inv h')) (a₀ (φ_inv h')) (chi k) (shift h' (d + c_shift)))) =
             (postCutLaunch (refWordR k d) (S_R' h') s_R (f₀ (φ_inv h')) (f_ext_of (φ_inv h')) (a₀ (φ_inv h')) g.y).segment p.ny.toNest ((S_R' h').liftedFuture s_R)
         | .left => Gx (pullToOpening g.x g.α k (coordField p.obsWin (f₀ (φ_inv h')) (a₀ (φ_inv h')) (chi k) (shift h' (d + c_shift)))) =
             (postCutLaunch (refWordR k d) (S_R' h') s_R (f₀ (φ_inv h')) (f_ext_of (φ_inv h')) (a₀ (φ_inv h')) g.x).segment p.nx.toNest ((S_R' h').liftedFuture s_R)) := by
      cases he : e with
      | right =>
        simp only [Side.select] at *
        have hseg_m := aemeasurable_postCutSeg hk hwR_leg hsR_pos hSR'_law hE'_m (nx := p.ny)
          (fun z hz => by
            have heq : (fun h' => E'.indicator (fun h'' => f₀ (φ_inv h'') z) h') = (fun h => E_cor_m.indicator (fun h'' => f₀ h'' z) h) ∘ φ_inv :=
              funext fun h' => by by_cases hh : h' ∈ E' <;> simp [E', hh]
            rw [heq]; exact (hf₀_m z hz).comp (N25_2.measurable_add_fld _))
          (N62_4.measurable_uniformStageGraph.comp (measurable_const.prodMk measurable_id))
          (fun z hz => by
            have heq : (fun h' => {h'' | h'' ∈ E' ∧ Continuous (S_R' h'').η ∧ (S_R' h'').η 0 = 0 ∧
                z ∈ H \ Restart.fillH ((S_R' h'').track s_R)}.indicator
                (fun h'' => ConformalImage.mapOut (Restart.fillH ((S_R' h'').track s_R)) z) h') =
                (fun h => {h'' | h'' ∈ E_cor_m ∧ Continuous (S_R h'').η ∧ (S_R h'').η 0 = 0 ∧
                  z ∈ H \ Restart.fillH ((S_R h'').track s_R)}.indicator
                  (fun h'' => ConformalImage.mapOut (Restart.fillH ((S_R h'').track s_R)) z) h) ∘ φ_inv :=
              funext fun h' => by simp [S_R', S_R, E', hφ_inv']
            rw [heq]; exact (hmapAR_m z hz).comp (N25_2.measurable_add_fld _))
          (by rw [hres_eq]; refine ae_map_of_ae (N25_2.measurable_add_fld _).aemeasurable ?_
              filter_upwards [hEcor_props, hboth_valid] with h hp hv
              simp only [hφ_inv, S_R', S_R, φ_sh]
              refine ⟨hp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
                hv.2.2.2.2.2.2.2.2.1, fun z hz => ?_⟩
              have hD := hp.2.2.2.2.2.2.2.2.2.1.mapsTo (by change 0 < (z + (g.y : ℂ)).im; simpa using p.ny.toNest_valid.2.2.1.2.2.1.1 hz)
              have hARB : Restart.fillH ((S_R h).track s_R) ⊆ Restart.fillH (Restart.prefixSet (S_L h).η s_L (S_R h).η s_R) :=
                Restart.fillH_mono (fun _ hu => Or.inr hu)
              exact ⟨⟨hD.1, fun hm => hD.2 (hARB hm)⟩, localCoord_postCutEmbed_eq hARB (fun w hw => hp.2.2.2.2.2.2.2.2.2.1.mapsTo hw) hv.2.1 (p.ny.toNest_valid.2.2.1.2.2.1.1 hz)⟩)
        exact ae_ref_single_opening_graph_eq hk hm_gt hδ hwR_leg hsR_pos
          (word_harmonic_mean (refWordR k d) k) (word_field_eq_background (refWordR k d) k)
          hSR'_law (hAR_m.comp (N25_2.measurable_add_fld _)) (hAL_m.comp (N25_2.measurable_add_fld _))
          ((N25_2.measurable_add_fld _).comp (hMu_m.comp (N25_2.measurable_add_fld _)))
          (fun h' => hAR_sub _) (fun h' => hAL_sub _) hC1' hC2' (hAu'_comm.symm ▸ hLM') hE'_m p.obsWin_sub_H hsub_y'
          (fun t ht => ⟨by linarith [ht.1, p.hy_col, min_le_left δ_col (min r_x r_y)], by linarith [ht.2, p.hy_col, min_le_left δ_col (min r_x r_y)]⟩)
          hTp'_aem hseg_m hGy_m hGy_B hcal.2
          (by rw [hres_eq]; refine ae_map_of_ae (N25_2.measurable_add_fld _).aemeasurable ?_
              filter_upwards [hEcor_props, hboth_valid, ae_restrict_of_ae hpath_R] with h hp hv hpR
              simp only [A1', A2', Mu', S_R', S_R, φ_sh, hφ_inv, hAu'_comm]
              have hARB : Restart.fillH ((S_R h).track s_R) ⊆ Restart.fillH (Restart.prefixSet (S_L h).η s_L (S_R h).η s_R) :=
                Restart.fillH_mono (fun _ hu => Or.inr hu)
              exact ⟨hp.2.2.1, hp.2.2.2.2.1, hARB,
                hp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
                hp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
                hp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
                hp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hpR,
                hp.2.2.2.2.2.2.2.2.1, hp.2.2.2.2.2.2.2.2.2.1, hp.2.2.2.2.2.2.2.2.2.2.2.1,
                ⟨f_ext_of h, hv.1, hv.2.1, hv.2.2.2.1, hv.2.2.2.2.2, hv.2.2.2.2.2.2.2.2.1, hv.2.2.2.2.2.2.2.2.2, rfl⟩,
                fun t ht => by
                  refine (hp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 t ht).congr' (eventually_mem_nhdsWithin.mono fun z hz => ?_)
                  have hfz : f₀ h z ∈ points (A_u h) := by
                    rw [hp.2.2.2.1]; exact ⟨(hp.2.2.2.2.2.2.2.2.2.1.mapsTo hz).1, fun hm => (hp.2.2.2.2.2.2.2.2.2.1.mapsTo hz).2 (Restart.subset_fillH hm)⟩
                  rw [hvalue_shift_const (A_u h).isOpen (hAu_eq ▸ fun w hw => (points_leaveOpen_subset hWin _ hw).1)
                    hp.2.2.2.2.2.2.2.1 (-d) hfz]; ring⟩)
          (fun h₁' h₂' h1 h2 hAu hA1 hA2 => by
            have hd' := hEcor_det (φ_inv h₁') (φ_inv h₂') h1 h2 (by simpa [hAu'_comm] using hAu) hA2 hA1
            exact ⟨hd'.1, hd'.2.1, hd'.2.2.2.1, hd'.2.2.2.2.2⟩)
      | left =>
        simp only [Side.select] at *
        have hseg_m := aemeasurable_postCutSeg hk hwR_leg hsR_pos hSR'_law hE'_m (nx := p.nx)
          (fun z hz => by
            have heq : (fun h' => E'.indicator (fun h'' => f₀ (φ_inv h'') z) h') = (fun h => E_cor_m.indicator (fun h'' => f₀ h'' z) h) ∘ φ_inv :=
              funext fun h' => by by_cases hh : h' ∈ E' <;> simp [E', hh]
            rw [heq]; exact (hf₀_m z hz).comp (N25_2.measurable_add_fld _))
          (N62_4.measurable_uniformStageGraph.comp (measurable_const.prodMk measurable_id))
          (fun z hz => by
            have heq : (fun h' => {h'' | h'' ∈ E' ∧ Continuous (S_R' h'').η ∧ (S_R' h'').η 0 = 0 ∧
                z ∈ H \ Restart.fillH ((S_R' h'').track s_R)}.indicator
                (fun h'' => ConformalImage.mapOut (Restart.fillH ((S_R' h'').track s_R)) z) h') =
                (fun h => {h'' | h'' ∈ E_cor_m ∧ Continuous (S_R h'').η ∧ (S_R h'').η 0 = 0 ∧
                  z ∈ H \ Restart.fillH ((S_R h'').track s_R)}.indicator
                  (fun h'' => ConformalImage.mapOut (Restart.fillH ((S_R h'').track s_R)) z) h) ∘ φ_inv :=
              funext fun h' => by simp [S_R', S_R, E', hφ_inv']
            rw [heq]; exact (hmapAR_m z hz).comp (N25_2.measurable_add_fld _))
          (by rw [hres_eq]; refine ae_map_of_ae (N25_2.measurable_add_fld _).aemeasurable ?_
              filter_upwards [hEcor_props, hboth_valid] with h hp hv
              simp only [hφ_inv, S_R', S_R, φ_sh]
              refine ⟨hp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
                hv.2.2.2.2.2.2.1, fun z hz => ?_⟩
              have hD := hp.2.2.2.2.2.2.2.2.2.1.mapsTo (by change 0 < (z + (g.x : ℂ)).im; simpa using p.nx.toNest_valid.2.2.1.2.2.1.1 hz)
              have hARB : Restart.fillH ((S_R h).track s_R) ⊆ Restart.fillH (Restart.prefixSet (S_L h).η s_L (S_R h).η s_R) :=
                Restart.fillH_mono (fun _ hu => Or.inr hu)
              exact ⟨⟨hD.1, fun hm => hD.2 (hARB hm)⟩, localCoord_postCutEmbed_eq hARB (fun w hw => hp.2.2.2.2.2.2.2.2.2.1.mapsTo hw) hv.2.1 (p.nx.toNest_valid.2.2.1.2.2.1.1 hz)⟩)
        exact ae_ref_single_opening_graph_eq hk hm_gt hδ hwR_leg hsR_pos
          (word_harmonic_mean (refWordR k d) k) (word_field_eq_background (refWordR k d) k)
          hSR'_law (hAR_m.comp (N25_2.measurable_add_fld _)) (hAL_m.comp (N25_2.measurable_add_fld _))
          ((N25_2.measurable_add_fld _).comp (hMu_m.comp (N25_2.measurable_add_fld _)))
          (fun h' => hAR_sub _) (fun h' => hAL_sub _) hC1' hC2' (hAu'_comm.symm ▸ hLM') hE'_m p.obsWin_sub_H hsub_x'
          (fun t ht => ⟨by linarith [ht.1, p.hx_col, min_le_left δ_col (min r_x r_y)], by linarith [ht.2, p.hx_col, min_le_left δ_col (min r_x r_y)]⟩)
          hTp'_aem hseg_m hGx_m hGx_B hcal.2
          (by rw [hres_eq]; refine ae_map_of_ae (N25_2.measurable_add_fld _).aemeasurable ?_
              filter_upwards [hEcor_props, hboth_valid, ae_restrict_of_ae hpath_R] with h hp hv hpR
              simp only [A1', A2', Mu', S_R', S_R, φ_sh, hφ_inv, hAu'_comm]
              have hARB : Restart.fillH ((S_R h).track s_R) ⊆ Restart.fillH (Restart.prefixSet (S_L h).η s_L (S_R h).η s_R) :=
                Restart.fillH_mono (fun _ hu => Or.inr hu)
              exact ⟨hp.2.2.1, hp.2.2.2.2.1, hARB,
                hp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
                hp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
                hp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
                hp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hpR,
                hp.2.2.2.2.2.2.2.2.1, hp.2.2.2.2.2.2.2.2.2.1, hp.2.2.2.2.2.2.2.2.2.2.2.1,
                ⟨f_ext_of h, hv.1, hv.2.1, hv.2.2.2.1, hv.2.2.2.2.2, hv.2.2.2.2.2.2.1, hv.2.2.2.2.2.2.2.1, rfl⟩,
                fun t ht => by
                  refine (hp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 t ht).congr' (eventually_mem_nhdsWithin.mono fun z hz => ?_)
                  have hfz : f₀ h z ∈ points (A_u h) := by
                    rw [hp.2.2.2.1]; exact ⟨(hp.2.2.2.2.2.2.2.2.2.1.mapsTo hz).1, fun hm => (hp.2.2.2.2.2.2.2.2.2.1.mapsTo hz).2 (Restart.subset_fillH hm)⟩
                  rw [hvalue_shift_const (A_u h).isOpen (hAu_eq ▸ fun w hw => (points_leaveOpen_subset hWin _ hw).1)
                    hp.2.2.2.2.2.2.2.1 (-d) hfz]; ring⟩)
          (fun h₁' h₂' h1 h2 hAu hA1 hA2 => by
            have hd' := hEcor_det (φ_inv h₁') (φ_inv h₂') h1 h2 (by simpa [hAu'_comm] using hAu) hA2 hA1
            exact ⟨hd'.1, hd'.2.1, hd'.2.2.2.1, hd'.2.2.2.2.2⟩)
    rw [hres_eq] at hR'
    filter_upwards [ae_of_ae_map (N25_2.measurable_add_fld _).aemeasurable hR'] with h hh
    cases e <;> simpa only [S_R', S_R, φ_sh, hφ_inv, hsh_cancel, T_p] using hh
  refine ⟨Ψ, hΨ_m, hΨ_g, ?_⟩
  filter_upwards [hboth_valid, hL_graph, hR_graph] with h hv hLg hRg
  refine ⟨f_ext_of h, hv.1, hv.2.1, ?_⟩
  cases he : e with
  | right =>
    simp only [Side.select, Ψ] at *
    exact ⟨hv.2.2.1, hv.2.2.2.1, hv.2.2.2.2.2.2.1, hv.2.2.2.2.2.2.2.2.1,
      congrArg (fun c => c.map (translate g.x)) hLg,
      congrArg (fun c => c.map (translate g.y)) hRg⟩
  | left =>
    simp only [Side.select, Ψ] at *
    exact ⟨hv.2.2.2.1, hv.2.2.1, hv.2.2.2.2.2.2.1, hv.2.2.2.2.2.2.2.2.1,
      congrArg (fun c => c.map (translate g.x)) hRg,
      congrArg (fun c => c.map (translate g.y)) hLg⟩

/-! ### 4. Measurable `sInf` returning-time enumeration and `ae_ref_no_returning_postCut` -/

/-- For a fixed closed set `K : Set ℂ`, a fixed continuous path `γ : ℝ → ℂ` on `Ico r 1`, and a
measurable family of continuous maps `g : Ω → ℝ → ℂ` (`ω ↦ g ω u` measurable for each `u ∈ ℚ`),
the first hitting time `u_ret(ω) := sInf (insert 1 {u ∈ Ico r 1 | g ω u ∈ K})` is `Measurable`! -/
theorem measurable_sInf_closed_hit {Ω : Type*} [MeasurableSpace Ω]
    {K : Set ℂ} (hKc : IsClosed K) {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1)
    {g : Ω → ℝ → ℂ} (hg_m : ∀ q : ℚ, Measurable (fun ω => g ω q))
    (hg_c : ∀ ω, ContinuousOn (g ω) (Ico r 1)) :
    Measurable fun ω => sInf (insert (1 : ℝ) {u ∈ Ico r 1 | g ω u ∈ K}) := by
  refine measurable_of_Iio fun a => ?_
  by_cases har : a ≤ r
  · have hemp : {ω | sInf (insert (1 : ℝ) {u ∈ Ico r 1 | g ω u ∈ K}) < a} = ∅ := by
      ext ω; simp only [mem_setOf_eq, mem_empty_iff_false, iff_false, not_lt]
      exact har.trans (le_csInf (insert_nonempty _ _) fun u hu => by rcases hu with rfl | hu; exact hr1.le; exact hu.1.1)
    rw [hemp]; exact MeasurableSet.empty
  · push_neg at har
    by_cases ha1 : 1 < a
    · have huniv : {ω | sInf (insert (1 : ℝ) {u ∈ Ico r 1 | g ω u ∈ K}) < a} = univ := by
        ext ω; simp only [mem_setOf_eq, mem_univ, iff_true]
        exact (csInf_le ⟨r, fun u hu => by rcases hu with rfl | hu; exact hr1.le; exact hu.1.1⟩ (mem_insert _ _)).trans_lt ha1
      rw [huniv]; exact MeasurableSet.univ
    · push_neg at ha1
      -- For `r < a ≤ 1`: guard `K = ∅` first, then characterize `sInf < a` via rational points!
      by_cases hKne : K.Nonempty
      · have heq' : {ω | sInf (insert (1 : ℝ) {u ∈ Ico r 1 | g ω u ∈ K}) < a} =
            ⋃ (b : ℚ) (_ : r < (b : ℝ) ∧ (b : ℝ) < a),
              ⋂ j : ℕ, ⋃ (q : ℚ) (_ : r ≤ (q : ℝ) ∧ (q : ℝ) ≤ (b : ℝ)),
                {ω | Metric.infDist (g ω q) K < 1 / ((j : ℝ) + 1)} := by
          ext ω; simp only [mem_setOf_eq, mem_iUnion, mem_iInter]; constructor
          · intro hlt
            obtain ⟨u, hu_mem, hua⟩ := exists_lt_of_csInf_lt (insert_nonempty _ _) hlt
            rcases hu_mem with rfl | ⟨hu_ico, huK⟩
            · linarith
            · obtain ⟨b, hbu, hba⟩ := exists_rat_btwn (show max r u < a from max_lt har hua)
              refine ⟨b, ⟨lt_of_le_of_lt (le_max_left _ _) hbu, hba⟩, fun j => ?_⟩
              have hcont_u : ContinuousWithinAt (fun t => Metric.infDist (g ω t) K) (Icc r (b : ℝ)) u :=
                (Metric.continuous_infDist_pt K).continuousAt.comp_continuousWithinAt
                  ((hg_c ω).mono (fun t ht => ⟨ht.1, ht.2.trans_lt (hba.trans_le ha1)⟩) u ⟨hu_ico.1, (le_max_right _ _).trans hbu.le⟩)
              have h0 : Metric.infDist (g ω u) K = 0 := Metric.infDist_zero_of_mem huK
              obtain ⟨δ, hδ, hδ_sub⟩ := Metric.continuousWithinAt_iff.1 hcont_u (1 / ((j : ℝ) + 1)) (by positivity)
              have hlt_b : r < (b : ℝ) := lt_of_le_of_lt (le_max_left _ _) hbu
              obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show max r (u - δ / 2) < min (b : ℝ) (u + δ / 2) from
                lt_min (max_lt hlt_b (by linarith [le_max_right r u, hbu])) (max_lt (by linarith [hu_ico.1]) (by linarith)))
              have hq_icc : (q : ℝ) ∈ Icc r (b : ℝ) := ⟨(le_max_left _ _).trans hq1.le, hq2.le.trans (min_le_left _ _)⟩
              have hq_dist : dist (q : ℝ) u < δ := by
                rw [Real.dist_eq, abs_lt]
                exact ⟨by linarith [le_max_right r (u - δ / 2)], by linarith [min_le_right (b : ℝ) (u + δ / 2)]⟩
              refine ⟨q, hq_icc, ?_⟩
              have := hδ_sub hq_icc hq_dist
              rw [h0, Real.dist_eq, sub_zero, abs_of_nonneg Metric.infDist_nonneg] at this; exact this
          · rintro ⟨b, ⟨hrb, hba⟩, hall⟩
            have hseq : ∀ j : ℕ, ∃ q : ℚ, (q : ℝ) ∈ Icc r (b : ℝ) ∧ Metric.infDist (g ω q) K < 1 / ((j : ℝ) + 1) := fun j => by
              obtain ⟨q, hq, hd⟩ := hall j; exact ⟨q, hq, hd⟩
            choose q_j hqj_in hqj_d using hseq
            obtain ⟨u, hu_in, φ, hφ_mono, hφ_lim⟩ := isCompact_Icc.tendsto_subseq (fun j => hqj_in j)
            have hlim_d : Tendsto (fun j => Metric.infDist (g ω (q_j (φ j))) K) atTop (𝓝 (Metric.infDist (g ω u) K)) :=
              ((Metric.continuous_infDist_pt K).continuousAt.comp_continuousWithinAt
                ((hg_c ω).mono (fun t ht => ⟨ht.1, ht.2.trans_lt (hba.trans_le ha1)⟩) u hu_in)).tendsto.comp
                (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hφ_lim (Eventually.of_forall fun j => hqj_in (φ j)))
            have hlim_0 : Tendsto (fun j => Metric.infDist (g ω (q_j (φ j))) K) atTop (𝓝 0) :=
              squeeze_zero (fun _ => Metric.infDist_nonneg) (fun j => (hqj_d (φ j)).le.trans
                (one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right (hφ_mono.id_le j) 1)))
                tendsto_one_div_add_atTop_nhds_zero_nat
            have huK : g ω u ∈ K := (hKc.mem_iff_infDist_zero hKne).2 (tendsto_nhds_unique hlim_d hlim_0)
            exact (csInf_le ⟨r, fun v hv => by rcases hv with rfl | hv; exact hr1.le; exact hv.1.1⟩
              (mem_insert_of_mem _ ⟨⟨hu_in.1, hu_in.2.trans_lt (hba.trans_le ha1)⟩, huK⟩)).trans_lt (hu_in.2.trans_lt hba)
        rw [heq']
        exact MeasurableSet.iUnion fun b => MeasurableSet.iUnion fun _ =>
          MeasurableSet.iInter fun j => MeasurableSet.iUnion fun q => MeasurableSet.iUnion fun _ =>
            measurableSet_lt ((Metric.continuous_infDist_pt K).measurable.comp (hg_m q)) measurable_const
      · rw [Set.not_nonempty_iff_eq_empty] at hKne
        have hemp : {ω | sInf (insert (1 : ℝ) {u ∈ Ico r 1 | g ω u ∈ K}) < a} = ∅ := by
          ext ω; simp [hKne, not_lt.2 ha1]
        rw [hemp]; exact MeasurableSet.empty

/-- Two generated infinite-lifetime stages with continuous zero-started drivers and the same simple
interior half-chord path have identical capacity-`s` tracks, tips, and clock times! -/
theorem cl_and_track_eq_of_path_eq {a b : Stage} {s : ℝ≥0}
    (ha : a.generated) (hWa : Continuous a.W) (h0a : a.W 0 = 0) (hla : a.life = ⊤)
    (hb : b.generated) (hWb : Continuous b.W) (h0b : b.W 0 = 0) (hlb : b.life = ⊤)
    (hsimp : a.path.Simple) (hhalf : halfChord a.path) (hint : MapsTo a.path.run (Ioo 0 1) half)
    (hpath : a.path = b.path) :
    StrongMarkov.cl a s = StrongMarkov.cl b s ∧ a.track s = b.track s ∧ a.η s = b.η s := by
  have hcl_eq : StrongMarkov.cl a s = StrongMarkov.cl b s := by
    have h0a_eta : a.η 0 = 0 := by have := ha.1.2.1; rwa [h0a] at this
    have h0b_eta : b.η 0 = 0 := by have := hb.1.2.1; rwa [h0b] at this
    have hAa : ConformalImage.IsHPHull (Restart.fillH (a.track s)) := N29_3.isHPHull ha.1.1 h0a_eta s
    have hAb : ConformalImage.IsHPHull (Restart.fillH (b.track s)) := N29_3.isHPHull hb.1.1 h0b_eta s
    have hcap_a : HPHull.hcap ⟨Restart.fillH (a.track s), hAa⟩ = 2 * (s : ℝ) := by
      have hfh := fwdHull_eq_fillH_alive ha (hla ▸ ENNReal.coe_lt_top) (s := s)
      have hcW : Continuous a.toDrive.realDriver := hWa.comp continuous_real_toNNReal
      have hc0 : a.toDrive.realDriver 0 = 0 := by simp [Drive.realDriver, h0a]
      simpa [← hfh] using hcap_fwdHull hcW hc0 s.coe_nonneg
    have hcap_b : HPHull.hcap ⟨Restart.fillH (b.track s), hAb⟩ = 2 * (s : ℝ) := by
      have hfh := fwdHull_eq_fillH_alive hb (hlb ▸ ENNReal.coe_lt_top) (s := s)
      have hcW : Continuous b.toDrive.realDriver := hWb.comp continuous_real_toNNReal
      have hc0 : b.toDrive.realDriver 0 = 0 := by simp [Drive.realDriver, h0b]
      simpa [← hfh] using hcap_fwdHull hcW hc0 s.coe_nonneg
    have htr_a : a.track s = value '' (a.path.run '' Icc 0 (StrongMarkov.cl a s)) :=
      track_eq_image_run_Icc ha hWa h0a hla hsimp hhalf hint s
    have htr_b : b.track s = value '' (a.path.run '' Icc 0 (StrongMarkov.cl b s)) := by
      rw [hpath]; exact track_eq_image_run_Icc hb hWb h0b hlb (hpath ▸ hsimp) (hpath ▸ hhalf) (hpath ▸ hint) s
    have hcl_lt1_a : StrongMarkov.cl a s < 1 := StrongMarkov.cl_lt_one_of_life_top ha hWa h0a hla s
    have hcl_lt1_b : StrongMarkov.cl b s < 1 := StrongMarkov.cl_lt_one_of_life_top hb hWb h0b hlb s
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hsub : Restart.fillH (a.track s) ⊆ Restart.fillH (b.track s) :=
        Restart.fillH_mono (by rw [htr_a, htr_b]; exact image_mono (image_mono (Icc_subset_Icc_right hlt.le)))
      have heq := N29_4.hull_eq_of_subset_of_hcap_eq (A := ⟨_, hAa⟩) (B := ⟨_, hAb⟩) hsub (hcap_a.trans hcap_b.symm)
      have hmem : value (a.path.run (StrongMarkov.cl b s)) ∈ Restart.fillH (a.track s) := by
        rw [heq]
        have hb_oo : StrongMarkov.cl b s ∈ Ioo (0 : ℝ) 1 := ⟨(StrongMarkov.cl_mem a s).1.trans_lt hlt, hcl_lt1_b⟩
        obtain ⟨z, hzH, hze⟩ := hint hb_oo
        exact Restart.subset_fillH ⟨by rw [hze]; exact hzH, by rw [htr_b]; exact ⟨_, ⟨_, ⟨(StrongMarkov.cl_mem b s).1, le_rfl⟩, rfl⟩, rfl⟩⟩
      -- Yet `value '' (a.path.run '' Ico (cl b s) 1)` is unbounded, connected, and disjoint from `a.track s`!
      have hX_sub : value '' (a.path.run '' Ico (StrongMarkov.cl b s) 1) ⊆ H \ a.track s := by
        rintro _ ⟨_, ⟨t, ht, rfl⟩, rfl⟩
        have ht_oo : t ∈ Ioo (0 : ℝ) 1 := ⟨((StrongMarkov.cl_mem a s).1.trans_lt hlt).trans_le ht.1, ht.2⟩
        obtain ⟨z, hzH, hze⟩ := hint ht_oo
        refine ⟨by rw [hze]; exact hzH, ?_⟩
        rw [htr_a]; rintro ⟨_, ⟨u, hu, rfl⟩, hu_eq⟩
        have hfin_u : a.path.run u ≠ pole := fun hp => by
          have : u = 1 := hsimp.injOn (by exact ⟨hu.1, hu.2.trans hcl_lt1_a.le⟩) ⟨zero_le_one, le_rfl⟩ (hp.trans hhalf.2.1.symm)
          linarith [hu.2, hcl_lt1_a]
        have hfin_t : a.path.run t ≠ pole := by rw [hze]; exact OnePoint.coe_ne_infty z
        have hrun_eq : a.path.run u = a.path.run t := by
          rw [← N74_1Full.pt_value hfin_u, ← N74_1Full.pt_value hfin_t]; exact congrArg pt hu_eq
        have hut : u = t := hsimp.injOn ⟨hu.1, hu.2.trans hcl_lt1_a.le⟩ ⟨ht_oo.1.le, ht.2.le⟩ hrun_eq
        linarith [hu.2, ht.1]
      have hX_pre : IsPreconnected (value '' (a.path.run '' Ico (StrongMarkov.cl b s) 1)) := by
        have hc_on : ContinuousOn (fun t => value (a.path.run t)) (Ico (StrongMarkov.cl b s) 1) := fun t ht => by
          have ht_oo : t ∈ Ioo (0 : ℝ) 1 := ⟨((StrongMarkov.cl_mem a s).1.trans_lt hlt).trans_le ht.1, ht.2⟩
          obtain ⟨z, _, hze⟩ := hint ht_oo
          exact (by rw [hze]; exact SphereRiemann.continuousAt_value _).comp_continuousWithinAt
            (N17_2Window.continuous_run a.path).continuousOn.continuousWithinAt
        simpa only [image_image] using isPreconnected_Ico.image _ hc_on
      have hX_unb : ¬ Bornology.IsBounded (value '' (a.path.run '' Ico (StrongMarkov.cl b s) 1)) := by
        intro hbd
        obtain ⟨R, hR⟩ := hbd.subset_closedBall (0 : ℂ)
        have hlim : Tendsto a.path.run (𝓝[<] (1 : ℝ)) (𝓝 pole) := by
          rw [← hhalf.2.1]; exact (N17_2Window.continuous_run a.path).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
        have hopen : IsOpen ((OnePoint.coe '' Metric.closedBall (0 : ℂ) R)ᶜ : Set Sph) :=
          (Metric.isCompact_closedBall (0 : ℂ) R |>.image OnePoint.continuous_coe).isClosed.isOpen_compl
        have hmem_p : pole ∈ ((OnePoint.coe '' Metric.closedBall (0 : ℂ) R)ᶜ : Set Sph) := by
          rintro ⟨w, _, hw⟩; exact OnePoint.coe_ne_infty w hw
        obtain ⟨t, ht1, ht2⟩ := ((hlim (hopen.mem_nhds hmem_p)).and (Ioo_mem_nhdsLT hcl_lt1_b)).exists
        obtain ⟨z, _, hze⟩ := hint ⟨((StrongMarkov.cl_mem a s).1.trans_lt hlt).trans ht2.1, ht2.2⟩
        have hz_cb : z ∈ Metric.closedBall (0 : ℂ) R := by
          have := hR ⟨_, ⟨t, ⟨ht2.1.le, ht2.2⟩, rfl⟩, rfl⟩; rwa [hze] at this
        exact ht1 ⟨z, hz_cb, hze.symm⟩
      exact (HalfPlaneSep.subset_H_diff_fillH_of_not_isBounded (isCompact_Icc.image (N2_5.continuous_eta_of_generated ha)).isClosed
        hX_pre hX_unb hX_sub ⟨_, ⟨StrongMarkov.cl b s, ⟨le_rfl, hcl_lt1_b⟩, rfl⟩, rfl⟩).2 hmem
    · have hsub : Restart.fillH (b.track s) ⊆ Restart.fillH (a.track s) :=
        Restart.fillH_mono (by rw [htr_a, htr_b]; exact image_mono (image_mono (Icc_subset_Icc_right hgt.le)))
      have heq := N29_4.hull_eq_of_subset_of_hcap_eq (A := ⟨_, hAb⟩) (B := ⟨_, hAa⟩) hsub (hcap_b.trans hcap_a.symm)
      have hmem : value (a.path.run (StrongMarkov.cl a s)) ∈ Restart.fillH (b.track s) := by
        rw [heq]
        have ha_oo : StrongMarkov.cl a s ∈ Ioo (0 : ℝ) 1 := ⟨(StrongMarkov.cl_mem b s).1.trans_lt hgt, hcl_lt1_a⟩
        obtain ⟨z, hzH, hze⟩ := hint ha_oo
        exact Restart.subset_fillH ⟨by rw [hze]; exact hzH, by rw [htr_a]; exact ⟨_, ⟨_, ⟨(StrongMarkov.cl_mem a s).1, le_rfl⟩, rfl⟩, rfl⟩⟩
      have hX_sub : value '' (a.path.run '' Ico (StrongMarkov.cl a s) 1) ⊆ H \ b.track s := by
        rintro _ ⟨_, ⟨t, ht, rfl⟩, rfl⟩
        have ht_oo : t ∈ Ioo (0 : ℝ) 1 := ⟨((StrongMarkov.cl_mem b s).1.trans_lt hgt).trans_le ht.1, ht.2⟩
        obtain ⟨z, hzH, hze⟩ := hint ht_oo
        refine ⟨by rw [hze]; exact hzH, ?_⟩
        rw [htr_b]; rintro ⟨_, ⟨u, hu, rfl⟩, hu_eq⟩
        have hfin_u : a.path.run u ≠ pole := fun hp => by
          have : u = 1 := hsimp.injOn ⟨hu.1, hu.2.trans hcl_lt1_b.le⟩ ⟨zero_le_one, le_rfl⟩ (hp.trans hhalf.2.1.symm)
          linarith [hu.2, hcl_lt1_b]
        have hfin_t : a.path.run t ≠ pole := by rw [hze]; exact OnePoint.coe_ne_infty z
        have hrun_eq : a.path.run u = a.path.run t := by
          rw [← N74_1Full.pt_value hfin_u, ← N74_1Full.pt_value hfin_t]; exact congrArg pt hu_eq
        have hut : u = t := hsimp.injOn ⟨hu.1, hu.2.trans hcl_lt1_b.le⟩ ⟨ht_oo.1.le, ht.2.le⟩ hrun_eq
        linarith [hu.2, ht.1]
      have hX_pre : IsPreconnected (value '' (a.path.run '' Ico (StrongMarkov.cl a s) 1)) := by
        have hc_on : ContinuousOn (fun t => value (a.path.run t)) (Ico (StrongMarkov.cl a s) 1) := fun t ht => by
          have ht_oo : t ∈ Ioo (0 : ℝ) 1 := ⟨((StrongMarkov.cl_mem b s).1.trans_lt hgt).trans_le ht.1, ht.2⟩
          obtain ⟨z, _, hze⟩ := hint ht_oo
          exact (by rw [hze]; exact SphereRiemann.continuousAt_value _).comp_continuousWithinAt
            (N17_2Window.continuous_run a.path).continuousOn.continuousWithinAt
        simpa only [image_image] using isPreconnected_Ico.image _ hc_on
      have hX_unb : ¬ Bornology.IsBounded (value '' (a.path.run '' Ico (StrongMarkov.cl a s) 1)) := by
        intro hbd
        obtain ⟨R, hR⟩ := hbd.subset_closedBall (0 : ℂ)
        have hlim : Tendsto a.path.run (𝓝[<] (1 : ℝ)) (𝓝 pole) := by
          rw [← hhalf.2.1]; exact (N17_2Window.continuous_run a.path).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
        have hopen : IsOpen ((OnePoint.coe '' Metric.closedBall (0 : ℂ) R)ᶜ : Set Sph) :=
          (Metric.isCompact_closedBall (0 : ℂ) R |>.image OnePoint.continuous_coe).isClosed.isOpen_compl
        have hmem_p : pole ∈ ((OnePoint.coe '' Metric.closedBall (0 : ℂ) R)ᶜ : Set Sph) := by
          rintro ⟨w, _, hw⟩; exact OnePoint.coe_ne_infty w hw
        obtain ⟨t, ht1, ht2⟩ := ((hlim (hopen.mem_nhds hmem_p)).and (Ioo_mem_nhdsLT hcl_lt1_a)).exists
        obtain ⟨z, _, hze⟩ := hint ⟨((StrongMarkov.cl_mem b s).1.trans_lt hgt).trans ht2.1, ht2.2⟩
        have hz_cb : z ∈ Metric.closedBall (0 : ℂ) R := by
          have := hR ⟨_, ⟨t, ⟨ht2.1.le, ht2.2⟩, rfl⟩, rfl⟩; rwa [hze] at this
        exact ht1 ⟨z, hz_cb, hze.symm⟩
      exact (HalfPlaneSep.subset_H_diff_fillH_of_not_isBounded (isCompact_Icc.image (N2_5.continuous_eta_of_generated hb)).isClosed
        hX_pre hX_unb hX_sub ⟨_, ⟨StrongMarkov.cl a s, ⟨le_rfl, hcl_lt1_a⟩, rfl⟩, rfl⟩).2 hmem
  have htr_eq : a.track s = b.track s := by
    rw [track_eq_image_run_Icc ha hWa h0a hla hsimp hhalf hint s,
      track_eq_image_run_Icc hb hWb h0b hlb (hpath ▸ hsimp) (hpath ▸ hhalf) (hpath ▸ hint) s, ← hpath, hcl_eq]
  have hη_eq : a.η s = b.η s := by
    have ha_run := StrongMarkov.run_cl_eq_eta ha hWa h0a hla s
    have hb_run := StrongMarkov.run_cl_eq_eta hb hWb h0b hlb s
    exact OnePoint.coe_injective (ha_run.symm.trans (by rw [hpath, hcl_eq]; exact hb_run))
  exact ⟨hcl_eq, htr_eq, hη_eq⟩

/-- Constructs an `hstop.measurableSpace`-measurable real target point `x_post : Ω_c → ℝ`
capturing the first post-cut returning point of `c` to `f₀ h '' (K_n ∩ H)` after `r` in the
restarted coordinates of `(Q_c ω).liftedFuture sq`. -/
theorem exists_measurable_postCut_returning_point
    {k : ℝ} {e : Side} {g : GatePair} {w_p : Word} {s_p : Side}
    {Ω_c : Type} [mΩ : MeasurableSpace Ω_c] [StandardBorelSpace Ω_c]
    {P_c : Measure Ω_c} [IsProbabilityMeasure P_c]
    {𝓕_c : Filtration ℝ≥0 mΩ}
    {W_c : ℝ≥0 → Ω_c → ℝ}
    {VL_c : Fin w_p.left.length → ℝ≥0 → Ω_c → ℝ}
    {VR_c : Fin w_p.right.length → ℝ≥0 → Ω_c → ℝ}
    {B_c' : ℝ≥0 → Ω_c → ℝ} {ζ_c : Ω_c → ℝ≥0∞} {h_c : Ω_c → HField}
    (hk : flowing k) (hg : g.ordered k e) (hwp_ord : w_p.ordered)
    (hC : InteractingSLE.IsOptionalHullCoupling k w_p.xL w_p.xR w_p.ρL w_p.ρR P_c 𝓕_c W_c VL_c VR_c B_c' ζ_c h_c)
    (hX : InteractingSLE.IsMeasurableKilledDriving W_c VL_c VR_c ζ_c)
    {sq : ℝ≥0} (hsq : 0 < sq)
    (hstop : IsStoppingTime (InteractingSLE.drivingFiltration P_c hX) fun _ : Ω_c => (sq : WithTop ℝ≥0))
    {A_st B_st : HField → Stage} {A_c B_c : HField → Curve}
    {f₀ : HField → ℂ → ℂ} {uL_of uR_of : HField → ℝ}
    {E_cor_m : Set HField} {s_A s_B : ℝ≥0} {c : Curve} {p_c : Pocket} {h₀ : HField}
    (hsA : 0 < s_A) (hsB : 0 < s_B)
    (hh₀_E : h₀ ∈ E_cor_m) (hh₀_c : A_c h₀ = c)
    (hAc : ∀ h, A_c h = (A_st h).path) (hBc : ∀ h, B_c h = (B_st h).path)
    (hga0 : (A_st h₀).generated) (hW0 : Continuous (A_st h₀).W) (h00 : (A_st h₀).W 0 = 0) (hl0 : (A_st h₀).life = ⊤)
    (hc_simp : c.Simple) (hc_half : halfChord c) (hc_int : MapsTo c.run (Ioo 0 1) half)
    (hp_c : p_c.ofChord c) (hp_s : p_c.side = s_p) (hp0 : p_c.first = 0) (hp1 : p_c.last = 1)
    {K_n : Set ℂ} (hKn_c : IsClosed K_n)
    {r : ℝ} (hr0 : StrongMarkov.cl (A_st h₀) s_A < r) (hr1 : r < 1) :
    let Q_c := N2_3KK.stageOfC w_p W_c VL_c VR_c ζ_c
    ∃ x_post : Ω_c → ℝ,
      Measurable[hstop.measurableSpace] x_post ∧
      ∀ᵐ ω ∂P_c, ∀ (h : HField), h ∈ E_cor_m → A_c h = c → p_c.branch (B_c h) = (Q_c ω).path →
        (let B := Restart.fillH (Restart.prefixSet (A_st h).η s_A (B_st h).η s_B)
         ConformalImage.IsHPHull B ∧ uL_of h < uR_of h ∧
         (∀ w ∈ H, ConformalImage.mapOut B (f₀ h w) =
           (((uR_of h - uL_of h) / (e.select g.x g.y - e.select g.y g.x) : ℝ) : ℂ) * w +
             ((uL_of h - ((uR_of h - uL_of h) / (e.select g.x g.y - e.select g.y g.x)) * e.select g.y g.x : ℝ) : ℂ)) ∧
         BijOn (f₀ h) H (H \ B) ∧
         (A_st h).generated ∧ Continuous (A_st h).W ∧ (A_st h).W 0 = 0 ∧ (A_st h).life = ⊤ ∧
         (B_st h).generated ∧ Continuous (B_st h).W ∧ (B_st h).W 0 = 0 ∧ (B_st h).life = ⊤ ∧
         (B_c h).Simple ∧ halfChord (B_c h) ∧ MapsTo (B_c h).run (Ioo 0 1) half ∧
         Pasted c (B_c h) s_p ∧ Pasted (B_c h) c s_p.opp ∧
         Disjoint ((B_st h).track s_B \ {0}) c.finiteTrace ∧
         Disjoint (H ∩ (A_st h).track s_A) (H ∩ (B_st h).track s_B) ∧
         Tendsto (ConformalImage.mapOut B) (𝓝[H \ B] ((A_st h).η s_A)) (𝓝 (((match s_p with | .right => uL_of h | .left => uR_of h) : ℝ) : ℂ)) ∧
         Tendsto (ConformalImage.mapOut B) (𝓝[H \ B] ((B_st h).η s_B)) (𝓝 (((match s_p with | .right => uR_of h | .left => uL_of h) : ℝ) : ℂ))) →
        (B_st h).track s_B ⊆ value '' (p_c.chart '' (pt '' (Q_c ω).track sq)) →
        ∀ u ∈ Ioo r 1,
          (∀ t ∈ Ico r u, value (c.run t) ∉ f₀ h '' (K_n ∩ H)) →
          value (c.run u) ∈ f₀ h '' (K_n ∩ H) →
          value (c.run u) ∉ Restart.fillH (Restart.prefixSet (A_st h).η s_A (B_st h).η s_B) →
          ∀ t_v : ℝ≥0, sq < t_v → p_c.chart (pt ((Q_c ω).η t_v)) = c.run u →
            x_post ω ≠ 0 ∧ realPt (x_post ω) ∈ ((Q_c ω).liftedFuture sq).trace := by
  intro Q_c
  letI : MeasurableSpace Ω_c := hstop.measurableSpace
  have hxmin : e.select g.y g.x < e.select g.x g.y := by
    have h1 := hg.2.1; cases e <;> simp [Side.select, Side.sign] at h1 ⊢ <;> linarith
  -- 1. Build the `hstop.measurableSpace`-measurable stopped driver `W_stop` and clamped trace `η_stop` on `[0, sq]`!
  let W_stop : Ω_c → ℝ≥0 → ℝ := fun ω => N4_1Rec.killAt sq (ζ_c ω) (fun u => W_c u ω)
  have hle_stop : InteractingSLE.killedDrivingSigma W_c VL_c VR_c ζ_c sq ≤ hstop.measurableSpace := by
    have h1 : InteractingSLE.killedDrivingSigma W_c VL_c VR_c ζ_c sq ≤ InteractingSLE.drivingFiltration P_c hX sq :=
      InteractingSLE.Ito.le_usualAugmentation _ P_c sq
    exact h1.trans (fun s hs u => by
      by_cases hsq_u : (sq : WithTop ℝ≥0) ≤ u
      · simpa [Set.inter_univ, show {ω : Ω_c | (sq : WithTop ℝ≥0) ≤ u} = univ from Set.eq_univ_of_forall fun _ => hsq_u] using
          (InteractingSLE.drivingFiltration P_c hX).mono (by exact_mod_cast hsq_u) s hs
      · simp [show {ω : Ω_c | (sq : WithTop ℝ≥0) ≤ u} = ∅ from Set.eq_empty_of_forall_notMem fun _ => hsq_u])
  have hW_stop_pi : Measurable[hstop.measurableSpace] W_stop :=
    (N4_1Rec.measurable_killAt (W := W_c) (VL := VL_c) (VR := VR_c) (ζ := ζ_c) sq).mono hle_stop le_rfl
  have hW_stop_m : ∀ t : ℝ≥0, Measurable[hstop.measurableSpace] (fun ω => W_stop ω t) := fun t =>
    (measurable_pi_apply t).comp hW_stop_pi
  let η_raw : Ω_c → ℝ≥0 → ℂ := fun ω =>
    StageLaw.ctrace ⟨W_stop ω, fun _ _ _ => 0, (sq : ℝ≥0∞)⟩
  have hη_raw_m : Measurable[hstop.measurableSpace] η_raw :=
    N2_3.measurable_ctrace_comp hW_stop_pi measurable_const
  let clampH : ℂ → ℂ := fun z => ⟨z.re, max 0 z.im⟩
  have hclampH_c : Continuous clampH :=
    ((Complex.continuous_ofReal.comp Complex.continuous_re).add
      ((Complex.continuous_ofReal.comp (continuous_const.max Complex.continuous_im)).mul continuous_const)).congr
      fun z => by ext <;> simp [clampH]
  let η_stop : Ω_c → ℝ≥0 → ℂ := fun ω t => clampH (η_raw ω t - η_raw ω 0)
  have hη_stop_c : ∀ ω, Continuous (η_stop ω) := fun ω =>
    hclampH_c.comp ((StageLaw.continuous_creg _).sub continuous_const)
  have hη_stop_Hbar : ∀ ω t, η_stop ω t ∈ Hbar := fun ω t => le_max_left 0 _
  have hη_stop_0 : ∀ ω, η_stop ω 0 = 0 := fun ω => by ext <;> simp [η_stop, clampH]
  have hη_stop_m : ∀ t : ℝ≥0, Measurable[hstop.measurableSpace] (fun ω => η_stop ω t) := fun t =>
    hclampH_c.measurable.comp (((measurable_pi_apply t).comp hη_raw_m).sub ((measurable_pi_apply 0).comp hη_raw_m))
  -- `p_c.chart (pt z) ≠ pole` for all `z ∈ Hbar` (since `p_c.chart pole = pole` and `p_c.chart` is injective on `closure half`!)
  have hch_ne_pole : ∀ z : ℂ, z ∈ Hbar → p_c.chart (pt z) ≠ pole := fun z hz h => by
    have hcl_z : pt z ∈ closure half := N1_1.pt_mem_cl hz
    have hpol : p_c.chart pole = pole := by
      have h1 := hp_c.2.2.2.2.1.1.2.2
      rw [hp1, hc_half.2.1] at h1; exact h1
    exact OnePoint.coe_ne_infty z (hp_c.2.2.2.2.1.1.1.1 hcl_z N1_1.pole_mem_closure_half (h.trans hpol.symm))
  have hch_cont_Hbar : ContinuousOn (fun z : ℂ => value (p_c.chart (pt z))) Hbar := fun z hz => by
    have hcv : ContinuousAt value (p_c.chart (pt z)) := by
      rw [← N74_1Full.pt_value (hch_ne_pole z hz)]; exact SphereRiemann.continuousAt_value _
    exact hcv.comp_continuousWithinAt ((hp_c.2.2.2.2.1.1.1.2 (pt z) (N1_1.pt_mem_cl hz)).comp
      OnePoint.continuous_coe.continuousWithinAt (fun w hw => N1_1.pt_mem_cl hw))
  have hch0 : value (p_c.chart (pt 0)) = 0 := by
    have h1 := hp_c.2.2.2.2.1.1.2.1
    rw [hp0, hc_half.1] at h1; rw [h1]; rfl
  -- 2. Define the `hstop`-measurable compact connected initial subarc `T_B_prefix ω q` in `Hbar`!
  let T_B_prefix : Ω_c → ℝ≥0 → Set ℂ := fun ω q =>
    (fun z : ℂ => value (p_c.chart (pt z))) '' (η_stop ω '' Icc 0 q)
  have hT_cont : ∀ ω : Ω_c, Continuous (fun t : ℝ≥0 => value (p_c.chart (pt (η_stop ω t)))) := fun ω =>
    hch_cont_Hbar.comp_continuous (hη_stop_c ω) (hη_stop_Hbar ω)
  have hT_comp : ∀ ω q, IsCompact (T_B_prefix ω q) := fun ω q => by
    have heq : T_B_prefix ω q = (fun t : ℝ≥0 => value (p_c.chart (pt (η_stop ω t)))) '' Icc 0 q := by
      ext z; simp [T_B_prefix]
    rw [heq]; exact isCompact_Icc.image (hT_cont ω)
  have h0_T : ∀ ω q, (0 : ℂ) ∈ T_B_prefix ω q := fun ω q =>
    ⟨0, ⟨0, ⟨le_rfl, zero_le⟩, hη_stop_0 ω⟩, hch0⟩
  have hT_pre : ∀ ω q, IsPreconnected (T_B_prefix ω q ∪ Restart.lowerHalf) := fun ω q => by
    have heq : T_B_prefix ω q = (fun t : ℝ≥0 => value (p_c.chart (pt (η_stop ω t)))) '' Icc 0 q := by
      ext z; simp [T_B_prefix]
    have hc1 : IsPreconnected (T_B_prefix ω q) := heq ▸ isPreconnected_Icc.image _ (hT_cont ω).continuousOn
    have hc2 : IsPreconnected Restart.lowerHalf := (convex_halfSpace_im_le 0).isPreconnected
    exact hc1.union (0 : ℂ) (h0_T ω q) (by simp [Restart.lowerHalf]) hc2
  have hA0_comp : IsCompact ((A_st h₀).track s_A) :=
    isCompact_Icc.image (N2_5.continuous_eta_of_generated hga0)
  have h0_A0 : (0 : ℂ) ∈ (A_st h₀).track s_A :=
    ⟨0, ⟨le_rfl, zero_le⟩, by have := hga0.1.2.1; rwa [h00] at this⟩
  have hA0_pre : IsPreconnected ((A_st h₀).track s_A ∪ Restart.lowerHalf) :=
    (isPreconnected_Icc.image _ (N2_5.continuous_eta_of_generated hga0).continuousOn).union (0 : ℂ)
      h0_A0 (by simp [Restart.lowerHalf]) (convex_halfSpace_im_le 0).isPreconnected
  have hAT_comp : ∀ ω q, IsCompact ((A_st h₀).track s_A ∪ T_B_prefix ω q) := fun ω q => hA0_comp.union (hT_comp ω q)
  have hAT_pre : ∀ ω q, IsPreconnected (((A_st h₀).track s_A ∪ T_B_prefix ω q) ∪ Restart.lowerHalf) := fun ω q => by
    have heq : ((A_st h₀).track s_A ∪ T_B_prefix ω q) ∪ Restart.lowerHalf =
        ((A_st h₀).track s_A ∪ Restart.lowerHalf) ∪ (T_B_prefix ω q ∪ Restart.lowerHalf) := by
      ext z; tauto
    rw [heq]; exact hA0_pre.union (0 : ℂ) (Or.inl h0_A0) (Or.inl (h0_T ω q)) (hT_pre ω q)
  have hch_Hbar_m : Measurable (fun z : ℂ => if z ∈ Hbar then value (p_c.chart (pt z)) else 0) :=
    hch_cont_Hbar.measurable (isClosed_le continuous_const Complex.continuous_im).measurableSet
  have hT_pt_m : ∀ t : ℝ≥0, Measurable[hstop.measurableSpace] (fun ω => value (p_c.chart (pt (η_stop ω t)))) := fun t => by
    have heq : (fun ω => value (p_c.chart (pt (η_stop ω t)))) =
        (fun z => if z ∈ Hbar then value (p_c.chart (pt z)) else 0) ∘ (fun ω => η_stop ω t) :=
      funext fun ω => by simp [hη_stop_Hbar ω t]
    rw [heq]; exact hch_Hbar_m.comp (hη_stop_m t)
  have hdyad_pre : ∀ q : ℝ≥0, Restart.IsDyadicHitMeasurable (fun ω => T_B_prefix ω q) := fun q n k_idx => by
    let Q := Restart.dyadicSquare n k_idx
    have heq : {ω | (Q ∩ T_B_prefix ω q).Nonempty} =
        univ ∩ {ω | ∃ t ≤ q, value (p_c.chart (pt (η_stop ω t))) ∈ Q} := by
      ext ω; simp only [mem_setOf_eq, mem_inter_iff, mem_univ, true_and, T_B_prefix, Set.Nonempty]
      exact ⟨fun ⟨_, hzQ, _, ⟨t, ht, rfl⟩, rfl⟩ => ⟨t, ht.2, hzQ⟩,
        fun ⟨t, ht, htQ⟩ => ⟨_, htQ, _, ⟨t, ⟨zero_le, ht⟩, rfl⟩, rfl⟩⟩
    rw [heq]
    exact Restart.measurableSet_inter_exists_mem MeasurableSet.univ hT_pt_m measurable_const
      (fun ω _ => (hT_cont ω).continuousOn) (Restart.isClosed_dyadicSquare n k_idx) (Restart.dyadicSquare_nonempty n k_idx)
  -- 3. Half-plane capacity `hcap_pre ω q` and dyadic hitting times `t_dyad n ω ↓ τ_B ω`!
  let hcap_pre : Ω_c → ℝ≥0 → ℝ := fun ω q =>
    limUnder atTop fun m : ℕ =>
      ((m : ℝ) + 1) * (((m : ℝ) + 1) -
        ({ω' | (((m : ℝ) + 1 : ℂ) * Complex.I) ∈ H \ Restart.fillH (T_B_prefix ω' q)}.indicator
          (fun ω' => ConformalImage.mapOut (Restart.fillH (T_B_prefix ω' q)) (((m : ℝ) + 1 : ℂ) * Complex.I)) ω).im)
  have hhcap_m : ∀ q : ℝ≥0, Measurable[hstop.measurableSpace] (fun ω => hcap_pre ω q) := fun q =>
    (StronglyMeasurable.limUnder fun m =>
      (measurable_const.mul (measurable_const.sub (Complex.continuous_im.measurable.comp
        (Restart.measurable_indicator_mapOut (hdyad_pre q) (fun ω => hT_comp ω q) (fun ω => hT_pre ω q) _)))).stronglyMeasurable).measurable
  let hcap_rat : ℕ → Ω_c → ℝ := fun n ω =>
    ((Nat.find (show ∃ j : ℕ, 2 * (s_B : ℝ) ≤ hcap_pre ω (min ((j : ℝ) / (2 : ℝ) ^ n).toNNReal sq) ∨
        (sq : ℝ) ≤ (j : ℝ) / (2 : ℝ) ^ n from ⟨⌈(sq : ℝ) * (2 : ℝ) ^ n⌉₊, Or.inr (by
          rw [div_le_iff₀ (by positivity)]; exact Nat.le_ceil _)⟩) : ℝ) / (2 : ℝ) ^ n)
  let t_dyad : ℕ → Ω_c → ℝ≥0 := fun n ω => min (hcap_rat n ω).toNNReal sq
  have ht_dyad_m : ∀ n, Measurable[hstop.measurableSpace] (t_dyad n) := fun n => by
    have hnat_m : Measurable[hstop.measurableSpace] (fun ω => Nat.find (show ∃ j : ℕ,
        2 * (s_B : ℝ) ≤ hcap_pre ω (min ((j : ℝ) / (2 : ℝ) ^ n).toNNReal sq) ∨
        (sq : ℝ) ≤ (j : ℝ) / (2 : ℝ) ^ n from ⟨⌈(sq : ℝ) * (2 : ℝ) ^ n⌉₊, Or.inr (by
          rw [div_le_iff₀ (by positivity)]; exact Nat.le_ceil _)⟩)) := by
      refine measurable_to_countable fun m => ?_
      have hP : ∀ j : ℕ, MeasurableSet[hstop.measurableSpace]
          {ω | 2 * (s_B : ℝ) ≤ hcap_pre ω (min ((j : ℝ) / (2 : ℝ) ^ n).toNNReal sq) ∨
            (sq : ℝ) ≤ (j : ℝ) / (2 : ℝ) ^ n} := fun j =>
        (measurableSet_le measurable_const (hhcap_m _)).union measurableSet_const
      have heq : (fun ω => Nat.find _) ⁻¹' {m} =
          {ω | 2 * (s_B : ℝ) ≤ hcap_pre ω (min ((m : ℝ) / (2 : ℝ) ^ n).toNNReal sq) ∨ (sq : ℝ) ≤ (m : ℝ) / (2 : ℝ) ^ n} ∩
          ⋂ j < m, {ω | 2 * (s_B : ℝ) ≤ hcap_pre ω (min ((j : ℝ) / (2 : ℝ) ^ n).toNNReal sq) ∨ (sq : ℝ) ≤ (j : ℝ) / (2 : ℝ) ^ n}ᶜ := by
        ext ω; simp only [mem_preimage, mem_singleton_iff, mem_inter_iff, mem_iInter, mem_compl_iff]
        constructor
        · intro h1; exact ⟨h1 ▸ Nat.find_spec _, fun j hj => Nat.find_min _ (h1 ▸ hj)⟩
        · rintro ⟨hm, hlt⟩; exact le_antisymm (Nat.find_min' _ hm) (by by_contra h; exact hlt _ (not_le.1 h) (Nat.find_spec _))
      rw [heq]; exact (hP m).inter (MeasurableSet.biInter (to_countable _) fun j _ => (hP j).compl)
    exact ((continuous_real_toNNReal.measurable.comp ((Nat.measurable_cast.comp hnat_m).div_const _)).min measurable_const)
  let B_dyad : ℕ → Ω_c → Set ℂ := fun n ω =>
    Restart.fillH ((A_st h₀).track s_A ∪ T_B_prefix ω (t_dyad n ω))
  let mapB_lim : Ω_c → ℂ → ℂ := fun ω z =>
    limUnder atTop fun n : ℕ =>
      ({ω' | z ∈ H \ B_dyad n ω'}.indicator (fun ω' => ConformalImage.mapOut (B_dyad n ω') z) ω)
  let zTipR : Ω_c → ℂ := fun ω => limUnder atTop fun n => value (p_c.chart (pt (η_stop ω (t_dyad n ω))))
  let uTip_lim : (Ω_c → ℂ) → Ω_c → ℝ := fun z_tip ω =>
    limUnder atTop fun m : ℕ =>
      if hx : ∃ idx : ℕ, ‖denseHPt idx - z_tip ω‖ < 1 / ((m : ℝ) + 1) ∧ mapB_lim ω (denseHPt idx) ≠ 0
      then (mapB_lim ω (denseHPt (Nat.find hx))).re else 0
  let uA_stop : Ω_c → ℝ := uTip_lim (fun _ => (A_st h₀).η s_A)
  let uB_stop : Ω_c → ℝ := uTip_lim zTipR
  let uL_stop : Ω_c → ℝ := match s_p with | .right => uA_stop | .left => uB_stop
  let uR_stop : Ω_c → ℝ := match s_p with | .right => uB_stop | .left => uA_stop
  let g_stop : Ω_c → ℝ → ℂ := fun ω t =>
    if _ : t ∈ Ico r 1 ∧ uL_stop ω < uR_stop ω then
      let m_val := mapB_lim ω (value (c.run t))
      let a_inv := (e.select g.x g.y - e.select g.y g.x) / (uR_stop ω - uL_stop ω)
      (a_inv : ℂ) * (m_val - (uL_stop ω : ℂ)) + (e.select g.y g.x : ℂ)
    else 0
  -- Pure rational-`infDist` hitting time `u_hit_rat ω`: unconditionally `hstop`-measurable with ZERO `ContinuousOn` guard!
  let u_hit_rat : Ω_c → ℝ := fun ω =>
    sInf (insert (1 : ℝ) {b : ℝ | ∃ q_b : ℚ, r < (q_b : ℝ) ∧ (q_b : ℝ) = b ∧ b < 1 ∧
      ∀ j : ℕ, ∃ q : ℚ, r ≤ (q : ℝ) ∧ (q : ℝ) ≤ b ∧ Metric.infDist (g_stop ω q) K_n < 1 / ((j : ℝ) + 1)})
  let z_p : Ω_c → ℝ := fun ω => (value (Function.invFunOn p_c.chart (closure half) (c.run (u_hit_rat ω)))).re
  let x_post : Ω_c → ℝ := fun ω =>
    limUnder atTop fun m : ℕ =>
      (limUnder atTop fun k_g : ℕ =>
        ({ω' | gridPt k_g ((z_p ω' : ℂ) + (1 / ((m : ℝ) + 1) : ℂ) * Complex.I) ∈ H \ Restart.fillH (η_stop ω' '' Icc 0 sq)}.indicator
          (fun ω' => ConformalImage.mapOut (Restart.fillH (η_stop ω' '' Icc 0 sq))
            (gridPt k_g ((z_p ω' : ℂ) + (1 / ((m : ℝ) + 1) : ℂ) * Complex.I))) ω)).re - W_stop ω sq
  refine ⟨x_post, ?_, ?_⟩
  · -- `Measurable[hstop.measurableSpace] x_post`!
    have hmapB_m : ∀ z ∈ H, Measurable[hstop.measurableSpace] (fun ω => mapB_lim ω z) := fun z hz => by
      refine (StronglyMeasurable.limUnder fun n => ?_).measurable
      intro S hS
      let q_of : ℕ → ℝ≥0 := fun j => min (((j : ℝ) / (2 : ℝ) ^ n).toNNReal) sq
      have hdyad_j : ∀ j : ℕ, Restart.IsDyadicHitMeasurable (fun ω => (A_st h₀).track s_A ∪ T_B_prefix ω (q_of j)) := fun j n' k_idx => by
        let Q := Restart.dyadicSquare n' k_idx
        by_cases hA_hit : (Q ∩ (A_st h₀).track s_A).Nonempty
        · have : {ω : Ω_c | (Q ∩ ((A_st h₀).track s_A ∪ T_B_prefix ω (q_of j))).Nonempty} = univ :=
            Set.eq_univ_of_forall fun _ => hA_hit.mono (Set.inter_subset_inter_right _ Set.subset_union_left)
          rw [this]; exact MeasurableSet.univ
        · have : {ω : Ω_c | (Q ∩ ((A_st h₀).track s_A ∪ T_B_prefix ω (q_of j))).Nonempty} =
              {ω : Ω_c | (Q ∩ T_B_prefix ω (q_of j)).Nonempty} := by
            ext ω; simp only [mem_setOf_eq, Set.inter_union_distrib_left, Set.nonempty_union]
            exact ⟨fun h => h.resolve_left hA_hit, Or.inr⟩
          rw [this]; exact hdyad_pre (q_of j) n' k_idx
      have heq : (fun ω => ({ω' | z ∈ H \ B_dyad n ω'}.indicator (fun ω' => ConformalImage.mapOut (B_dyad n ω') z) ω)) ⁻¹' S =
          ⋃ j : ℕ, (t_dyad n ⁻¹' {q_of j}) ∩
            ({ω' | z ∈ H \ Restart.fillH ((A_st h₀).track s_A ∪ T_B_prefix ω' (q_of j))}.indicator
              (fun ω' => ConformalImage.mapOut (Restart.fillH ((A_st h₀).track s_A ∪ T_B_prefix ω' (q_of j))) z)) ⁻¹' S := by
        ext ω; simp only [mem_preimage, mem_iUnion, mem_inter_iff, mem_singleton_iff]
        exact ⟨fun h1 => ⟨Nat.find _, rfl, h1⟩, fun ⟨j, hj, h1⟩ => by simpa only [B_dyad, hj] using h1⟩
      rw [heq]
      exact MeasurableSet.iUnion fun j => ((ht_dyad_m n) (measurableSet_singleton _)).inter
        ((Restart.measurable_indicator_mapOut (hdyad_j j)
          (fun ω => hAT_comp ω (q_of j)) (fun ω => hAT_pre ω (q_of j)) z) hS)
    have hKstop_dyad : Restart.IsDyadicHitMeasurable (fun ω => η_stop ω '' Icc 0 sq) := fun n' k_idx => by
      let Q := Restart.dyadicSquare n' k_idx
      have heq : {ω | (Q ∩ (η_stop ω '' Icc 0 sq)).Nonempty} =
          univ ∩ {ω | ∃ t ≤ sq, η_stop ω t ∈ Q} := by
        ext ω; simp only [mem_setOf_eq, mem_inter_iff, mem_univ, true_and, Set.Nonempty]
        exact ⟨fun ⟨_, hzQ, t, ht, rfl⟩ => ⟨t, ht.2, hzQ⟩,
          fun ⟨t, ht, htQ⟩ => ⟨_, htQ, t, ⟨zero_le, ht⟩, rfl⟩⟩
      rw [heq]
      exact Restart.measurableSet_inter_exists_mem MeasurableSet.univ hη_stop_m measurable_const
        (fun ω _ => (hη_stop_c ω).continuousOn) (Restart.isClosed_dyadicSquare n' k_idx) (Restart.dyadicSquare_nonempty n' k_idx)
    have hKstop_pre : ∀ ω : Ω_c, IsPreconnected ((η_stop ω '' Icc 0 sq) ∪ Restart.lowerHalf) := fun ω =>
      (isPreconnected_Icc.image _ (hη_stop_c ω).continuousOn).union (0 : ℂ)
        ⟨0, ⟨le_rfl, zero_le⟩, hη_stop_0 ω⟩ (by simp [Restart.lowerHalf]) (convex_halfSpace_im_le 0).isPreconnected
    have hzTipR_m : Measurable[hstop.measurableSpace] zTipR :=
      (StronglyMeasurable.limUnder fun n => by
        have h1 : Measurable[hstop.measurableSpace] (fun ω => value (p_c.chart (pt (η_stop ω (t_dyad n ω))))) := by
          intro S hS
          let q_of : ℕ → ℝ≥0 := fun j => min (((j : ℝ) / (2 : ℝ) ^ n).toNNReal) sq
          have heq : (fun ω => value (p_c.chart (pt (η_stop ω (t_dyad n ω))))) ⁻¹' S =
              ⋃ j : ℕ, (t_dyad n ⁻¹' {q_of j}) ∩ ((fun ω => value (p_c.chart (pt (η_stop ω (q_of j))))) ⁻¹' S) := by
            ext ω; simp only [mem_preimage, mem_iUnion, mem_inter_iff, mem_singleton_iff]
            exact ⟨fun h => ⟨Nat.find _, rfl, h⟩, fun ⟨j, hj, h⟩ => hj ▸ h⟩
          rw [heq]; exact MeasurableSet.iUnion fun j => ((ht_dyad_m n) (measurableSet_singleton _)).inter ((hT_pt_m (q_of j)) hS)
        exact h1.stronglyMeasurable).measurable
    have huTip_m : ∀ (zt : Ω_c → ℂ), Measurable[hstop.measurableSpace] zt → Measurable[hstop.measurableSpace] (uTip_lim zt) := fun zt hzt =>
      (StronglyMeasurable.limUnder fun m => by
        have hP : ∀ idx : ℕ, MeasurableSet[hstop.measurableSpace]
            {ω | ‖denseHPt idx - zt ω‖ < 1 / ((m : ℝ) + 1) ∧ mapB_lim ω (denseHPt idx) ≠ 0} := fun idx =>
          (measurableSet_lt (measurable_const.sub hzt).norm measurable_const).inter
            (measurableSet_eq_fun (hmapB_m _ (denseHPt_mem_H idx)) measurable_const).compl
        have hidx_m : Measurable[hstop.measurableSpace] (fun ω =>
            if hx : ∃ idx : ℕ, ‖denseHPt idx - zt ω‖ < 1 / ((m : ℝ) + 1) ∧ mapB_lim ω (denseHPt idx) ≠ 0
            then Nat.find hx else 0) :=
          measurable_to_countable fun j => by
            by_cases hj0 : j = 0
            · subst hj0
              have heq : _ ⁻¹' {0} = {ω | ‖denseHPt 0 - zt ω‖ < 1 / ((m : ℝ) + 1) ∧ mapB_lim ω (denseHPt 0) ≠ 0} ∪
                  (⋃ idx, {ω | ‖denseHPt idx - zt ω‖ < 1 / ((m : ℝ) + 1) ∧ mapB_lim ω (denseHPt idx) ≠ 0})ᶜ := by
                ext ω; simp only [mem_preimage, mem_singleton_iff, mem_union, mem_compl_iff, mem_iUnion]
                by_cases hx : ∃ idx, _ < 1 / ((m : ℝ) + 1) ∧ mapB_lim ω (denseHPt idx) ≠ 0
                · simp [dif_pos hx, Nat.find_eq_zero]
                · simp [hx]
              rw [heq]; exact (hP 0).union (MeasurableSet.iUnion hP).compl
            · have heq : _ ⁻¹' {j} = {ω | ‖denseHPt j - zt ω‖ < 1 / ((m : ℝ) + 1) ∧ mapB_lim ω (denseHPt j) ≠ 0} ∩
                  ⋂ i < j, {ω | ‖denseHPt i - zt ω‖ < 1 / ((m : ℝ) + 1) ∧ mapB_lim ω (denseHPt i) ≠ 0}ᶜ := by
                ext ω; simp only [mem_preimage, mem_singleton_iff, mem_inter_iff, mem_iInter, mem_compl_iff]
                constructor
                · intro h1; by_cases hx : ∃ idx, _
                  · rw [dif_pos hx] at h1; exact ⟨h1 ▸ Nat.find_spec hx, fun i hi => Nat.find_min hx (h1 ▸ hi)⟩
                  · rw [dif_neg hx] at h1; exact (hj0 h1.symm).elim
                · rintro ⟨hj, hlt⟩; have hx : ∃ idx, _ := ⟨j, hj⟩; rw [dif_pos hx]
                  exact le_antisymm (Nat.find_min' hx hj) (by by_contra h; exact hlt _ (not_le.1 h) (Nat.find_spec hx))
              rw [heq]; exact (hP j).inter (MeasurableSet.biInter (to_countable _) fun i _ => (hP i).compl)
        have hstep_m : Measurable[hstop.measurableSpace] (fun ω =>
            if hx : ∃ idx : ℕ, ‖denseHPt idx - zt ω‖ < 1 / ((m : ℝ) + 1) ∧ mapB_lim ω (denseHPt idx) ≠ 0
            then (mapB_lim ω (denseHPt (Nat.find hx))).re else 0) := by
          intro S hS
          have heq : _ ⁻¹' S = (⋃ j : ℕ, ((fun ω => if hx : ∃ idx, _ then Nat.find hx else 0) ⁻¹' {j}) ∩
              (⋃ idx, {ω | ‖denseHPt idx - zt ω‖ < 1 / ((m : ℝ) + 1) ∧ mapB_lim ω (denseHPt idx) ≠ 0}) ∩
              ((fun ω => (mapB_lim ω (denseHPt j)).re) ⁻¹' S)) ∪
              ((⋃ idx, {ω | ‖denseHPt idx - zt ω‖ < 1 / ((m : ℝ) + 1) ∧ mapB_lim ω (denseHPt idx) ≠ 0})ᶜ ∩
              (if (0 : ℝ) ∈ S then univ else ∅)) := by
            ext ω; by_cases hx : ∃ idx, ‖denseHPt idx - zt ω‖ < 1 / ((m : ℝ) + 1) ∧ mapB_lim ω (denseHPt idx) ≠ 0
            · simp only [mem_preimage, dif_pos hx, mem_union, mem_iUnion, mem_inter_iff, mem_singleton_iff, mem_compl_iff]
              exact ⟨fun h => Or.inl ⟨Nat.find hx, ⟨rfl, hx⟩, h⟩,
                fun h => h.elim (fun ⟨j, ⟨hj, _⟩, hS'⟩ => hj ▸ hS') (fun ⟨hnx, _⟩ => (hnx hx).elim)⟩
            · simp only [mem_preimage, dif_neg hx, mem_union, mem_iUnion, mem_inter_iff, mem_singleton_iff, mem_compl_iff]
              by_cases h0 : (0 : ℝ) ∈ S <;> simp [hx, h0]
          rw [heq]
          exact (MeasurableSet.iUnion fun j => ((hidx_m (measurableSet_singleton j)).inter (MeasurableSet.iUnion hP)).inter
            ((Complex.continuous_re.measurable.comp (hmapB_m _ (denseHPt_mem_H j))) hS)).union
            ((MeasurableSet.iUnion hP).compl.inter (by split_ifs <;> [exact MeasurableSet.univ; exact MeasurableSet.empty]))
        exact hstep_m.stronglyMeasurable).measurable
    have huA_m : Measurable[hstop.measurableSpace] uA_stop := huTip_m _ measurable_const
    have huB_m : Measurable[hstop.measurableSpace] uB_stop := huTip_m zTipR hzTipR_m
    have huL_m : Measurable[hstop.measurableSpace] uL_stop := by cases s_p <;> assumption
    have huR_m : Measurable[hstop.measurableSpace] uR_stop := by cases s_p <;> assumption
    have hg_stop_m : ∀ q : ℚ, Measurable[hstop.measurableSpace] (fun ω => g_stop ω q) := fun q => by
      by_cases hq : (q : ℝ) ∈ Ico r 1
      · have hcq_H : value (c.run q) ∈ H := by
          obtain ⟨z, hzH, hze⟩ := hc_int ⟨(StrongMarkov.cl_mem (A_st h₀) s_A).1.trans_lt (hr0.trans_le hq.1), hq.2⟩
          rw [hze]; exact hzH
        have hlt_m : MeasurableSet[hstop.measurableSpace] {ω | (q : ℝ) ∈ Ico r 1 ∧ uL_stop ω < uR_stop ω} :=
          MeasurableSet.univ.inter (measurableSet_lt huL_m huR_m)
        refine Measurable.ite hlt_m ?_ measurable_const
        exact ((Complex.continuous_ofReal.measurable.comp (measurable_const.div (huR_m.sub huL_m))).mul
          ((hmapB_m _ hcq_H).sub (Complex.continuous_ofReal.measurable.comp huL_m))).add measurable_const
      · convert measurable_const (a := (0 : ℂ)) using 1; funext ω; simp [g_stop, hq]
    have hu_hit_m : Measurable[hstop.measurableSpace] u_hit_rat := by
      refine measurable_of_Iio fun a => ?_
      by_cases har : a ≤ r
      · have hemp : {ω | u_hit_rat ω < a} = ∅ := by
          ext ω; simp only [mem_setOf_eq, mem_empty_iff_false, iff_false, not_lt]
          exact har.trans (le_csInf (insert_nonempty _ _) fun b hb => by
            rcases hb with rfl | ⟨q_b, hqb, rfl, _, _⟩; exact hr1.le; exact hqb.le)
        rw [hemp]; exact MeasurableSet.empty
      · push_neg at har
        by_cases ha1 : 1 < a
        · have huniv : {ω | u_hit_rat ω < a} = univ := by
            ext ω; simp only [mem_setOf_eq, mem_univ, iff_true]
            exact (csInf_le ⟨r, fun b hb => by rcases hb with rfl | ⟨q_b, hqb, rfl, _, _⟩; exact hr1.le; exact hqb.le⟩ (mem_insert _ _)).trans_lt ha1
          rw [huniv]; exact MeasurableSet.univ
        · push_neg at ha1
          have heq : {ω | u_hit_rat ω < a} =
              ⋃ (q_b : ℚ) (_ : r < (q_b : ℝ) ∧ (q_b : ℝ) < a),
                ⋂ j : ℕ, ⋃ (q : ℚ) (_ : r ≤ (q : ℝ) ∧ (q : ℝ) ≤ (q_b : ℝ)),
                  {ω | Metric.infDist (g_stop ω q) K_n < 1 / ((j : ℝ) + 1)} := by
            ext ω; simp only [mem_setOf_eq, mem_iUnion, mem_iInter]; constructor
            · intro hlt
              obtain ⟨b, hb_mem, hba⟩ := exists_lt_of_csInf_lt (insert_nonempty _ _) hlt
              rcases hb_mem with rfl | ⟨q_b, hqb_r, rfl, _, hall⟩
              · linarith
              · exact ⟨q_b, ⟨hqb_r, hba⟩, hall⟩
            · rintro ⟨q_b, ⟨hqb_r, hqb_a⟩, hall⟩
              exact (csInf_le ⟨r, fun b hb => by rcases hb with rfl | ⟨q', hq', rfl, _, _⟩; exact hr1.le; exact hq'.le⟩
                (mem_insert_of_mem _ ⟨q_b, hqb_r, rfl, hqb_a.trans_le ha1, hall⟩)).trans_lt hqb_a
          rw [heq]
          exact MeasurableSet.iUnion fun q_b => MeasurableSet.iUnion fun _ =>
            MeasurableSet.iInter fun j => MeasurableSet.iUnion fun q => MeasurableSet.iUnion fun _ =>
              measurableSet_lt ((Metric.continuous_infDist_pt K_n).measurable.comp (hg_stop_m q)) measurable_const
    have hzp_m : Measurable[hstop.measurableSpace] z_p := by
      have hinv_m : Measurable (Function.invFunOn p_c.chart (closure half)) :=
        letI : CompactSpace (closure half) := isCompact_iff_compactSpace.1 isClosed_closure.isCompact
        let eP : closure half ≃ₜ p_c.chart '' closure half :=
          Continuous.homeoOfEquivCompactToT2
            (f := Equiv.ofBijective (fun x : closure half => (⟨p_c.chart x.1, ⟨x.1, x.2, rfl⟩⟩ : p_c.chart '' closure half))
              ⟨fun x₁ x₂ h => Subtype.ext (hp_c.2.2.2.2.1.1.1.1 x₁.2 x₂.2 (congrArg Subtype.val h)),
               fun ⟨_, x, hx, rfl⟩ => ⟨⟨x, hx⟩, rfl⟩⟩)
            ((continuousOn_iff_continuous_domRestrict.1 hp_c.2.2.2.2.1.1.1.2).codRestrict _)
        have hrange_c : IsClosed (p_c.chart '' closure half) :=
          (isClosed_closure.isCompact.image_of_continuousOn hp_c.2.2.2.2.1.1.1.2).isClosed
        have heq : Function.invFunOn p_c.chart (closure half) = fun y =>
            if hy : y ∈ p_c.chart '' closure half then (eP.symm ⟨y, hy⟩).1 else Classical.choice (inferInstance : Nonempty Sph) := by
          funext y; by_cases hy : y ∈ p_c.chart '' closure half
          · rw [dif_pos hy]; obtain ⟨x, hx, rfl⟩ := hy
            have h1 : eP ⟨x, hx⟩ = ⟨p_c.chart x, ⟨x, hx, rfl⟩⟩ := rfl
            have h2 : eP.symm ⟨p_c.chart x, ⟨x, hx, rfl⟩⟩ = ⟨x, hx⟩ := by rw [← h1, eP.symm_apply_apply]
            rw [h2, hp_c.2.2.2.2.1.1.1.1.leftInvOn_invFunOn hx]
          · rw [dif_neg hy]; unfold Function.invFunOn; rw [dif_neg (by rintro ⟨x, hx, hxe⟩; exact hy ⟨x, hx, hxe⟩)]; rfl
        have hm_on : ContinuousOn (fun y => if hy : y ∈ p_c.chart '' closure half then (eP.symm ⟨y, hy⟩).1 else Classical.choice inferInstance)
            (p_c.chart '' closure half) := by
          rw [continuousOn_iff_continuous_domRestrict]
          exact (continuous_subtype_val.comp eP.symm.continuous).congr fun y => by simp [y.2]
        rw [heq]
        exact Measurable.ite hrange_c.measurableSet (hm_on.measurable hrange_c.measurableSet) measurable_const
      exact Complex.continuous_re.measurable.comp (N1_1.measurable_value.comp
        (hinv_m.comp ((N17_2Window.continuous_run c).measurable.comp hu_hit_m)))
    refine (StronglyMeasurable.limUnder fun m => ?_).measurable
    refine ((Complex.continuous_re.measurable.comp (StronglyMeasurable.limUnder fun k_g => ?_).measurable).sub (hW_stop_m sq)).stronglyMeasurable
    have hgrid_m : Measurable[hstop.measurableSpace] (fun ω =>
        gridPt k_g ((z_p ω : ℂ) + (1 / ((m : ℝ) + 1) : ℂ) * Complex.I)) :=
      (measurable_gridPt k_g).comp ((Complex.continuous_ofReal.measurable.comp hzp_m).add measurable_const)
    exact (measurable_of_countable_range_comp hgrid_m (countable_range_gridPt k_g)
      (fun z => Restart.measurable_indicator_mapOut hKstop_dyad
        (fun ω => isCompact_Icc.image (hη_stop_c ω)) hKstop_pre z)).stronglyMeasurable
  · -- Prove the a.e. identification on `P_c`!
    obtain ⟨_, _, _, hRq_id⟩ := N4_6RestartActual.restart_identified_with_history hk.1 hwp_ord hC hX (fun _ => sq) hstop
    filter_upwards [N4_6RestartGen.ae_good_stageOfC hk.1 hC, N4_6LandingStop.ae_stageOfC_gen hk.1 hwp_ord hC, hRq_id]
      with ω hgd hgen hRω
    intro h hE hAc_h hbr_h hgp hsub_tr u hu hpre_out hu_in hu_notB t_v htv_gt htv_eq
    have hlife_Q : (Q_c ω).life = ⊤ := N61_1.life_eq_top_of_legal ⟨hwp_ord, fun _ _ _ => by linarith⟩ hgd.2
    have hsq_lt_ζ : (sq : ℝ≥0∞) < ζ_c ω := by change (sq : ℝ≥0∞) < (Q_c ω).life; rw [hlife_Q]; exact ENNReal.coe_lt_top
    obtain ⟨-, hbQ_gen, hbQ_W, hbQ_W0, hbQ_life, hbQ_sh, -⟩ := hRω hsq hsq_lt_ζ
    let b_Q : Stage := N4_6.pvStage w_p W_c VL_c VR_c ζ_c (fun _ => sq) ω
    have hQ_gen : (Q_c ω).generated := N4_6Gen.generated_of_mem hgen
    have hQ_W : Continuous (Q_c ω).W := hgen.1.1.1
    have hQ_W0 : (Q_c ω).W 0 = 0 := hgen.1.2.1
    have hA_same := cl_and_track_eq_of_path_eq
      hgp.2.2.2.2.1 hgp.2.2.2.2.2.1 hgp.2.2.2.2.2.2.1 hgp.2.2.2.2.2.2.2.1
      hga0 hW0 h00 hl0
      (hAc h ▸ hAc_h ▸ hc_simp) (hAc h ▸ hAc_h ▸ hc_half) (hAc h ▸ hAc_h ▸ hc_int)
      (by rw [← hAc h, hAc_h, ← hh₀_c, hAc h₀])
    have hu_oo : u ∈ Ioo (0 : ℝ) 1 := ⟨(StrongMarkov.cl_mem (A_st h₀) s_A).1.trans_lt (hr0.trans hu.1), hu.2⟩
    have hbank : bank p_c.chart s_p.opp = c.openTrace := by
      have hb := hp_c.2.2.2.2.2.2.2.1; rw [hp_s, Pocket.arc, hp0, hp1, N1_1.part_zero_one] at hb; exact hb
    have hcu_bank : c.run u ∈ bank p_c.chart s_p.opp := hbank.symm ▸ ⟨u, hu_oo, rfl⟩
    obtain ⟨_, ⟨z_v, hzv_ray, rfl⟩, hzv_eq⟩ := hcu_bank
    have hzv_ne0 : z_v ≠ 0 := fun h0 => by have : 0 < s_p.opp.sign * z_v := hzv_ray; rw [h0, mul_zero] at this; exact lt_irrefl 0 this
    have hη_zv : (Q_c ω).η t_v = (z_v : ℂ) := by
      have hsc := hp_c.2.2.2.2.1.1.1
      have h1 : p_c.chart (pt ((Q_c ω).η t_v)) = p_c.chart (realPt z_v) := htv_eq.trans hzv_eq.symm
      have hcl_η : pt ((Q_c ω).η t_v) ∈ closure half := N1_1.pt_mem_cl (hQ_gen.2.1 t_v (by simp [hlife_Q]))
      exact OnePoint.coe_injective (hsc.1 hcl_η (N1_1.pt_mem_cl (by simp [Hbar])) h1)
    -- Step A0: `η_stop ω t = (Q_c ω).η (min t sq)` for all `t : ℝ≥0`!
    have hη_stop_eq : ∀ t : ℝ≥0, η_stop ω t = (Q_c ω).η (min t sq) := fun t => by
      have hW_eq_sq : ∀ s : ℝ≥0, (s : ℝ≥0∞) ≤ (sq : ℝ≥0∞) → W_stop ω s = (Q_c ω).W s := fun s hs => by
        have hlt : (s : ℝ≥0∞) < ζ_c ω := hs.trans_lt hsq_lt_ζ
        have hmin : min s sq = s := min_eq_left (by exact_mod_cast hs)
        simp only [W_stop, N4_1Rec.killAt, hmin, if_pos hlt]
        exact (hgd.2.2 s hlt).1.symm
      have hraw_eq : η_raw ω = fun u => (Q_c ω).η (min u sq) := by
        unfold η_raw StageLaw.ctrace
        have htr_sq : (InteractingSLE.LP.drivingTrace ((sq : ℝ≥0∞), W_stop ω)).2 = fun u => (Q_c ω).η (min u sq) := by
          have hgen_sq : InteractingSLE.IsGeneratingTrace (Q_c ω).W (sq : ℝ≥0∞) (Q_c ω).η :=
            hQ_gen.1.mono (by rw [hlife_Q]; exact le_top)
          have h1 := InteractingSLE.LP.drivingTrace_eq hgen_sq (hQ_W.continuousOn.mono (subset_univ _)) hQ_W0
            (w' := W_stop ω) (fun s hs => hW_eq_sq s hs.le)
          simpa [ENNReal.toNNReal_coe] using congrArg Prod.snd h1
        rw [htr_sq]
        exact StageLaw.creg_eq ((N2_5.continuous_eta_of_generated hQ_gen).comp (continuous_id.min continuous_const))
      have h0_Q : (Q_c ω).η 0 = 0 := by have := hQ_gen.1.2.1; rwa [hQ_W0] at this
      have him_Q : 0 ≤ ((Q_c ω).η (min t sq)).im := hQ_gen.2.1 (min t sq) (by simp [hlife_Q])
      simp only [η_stop, hraw_eq, min_eq_left zero_le, h0_Q, sub_zero, clampH]
      exact Complex.ext rfl (max_eq_right him_Q)
    -- Step A1: `t_dyad n ω ↓ τ_B` with `T_B_prefix ω τ_B = (B_st h).track s_B`, `B_dyad n ω ↓ B h`,
    -- `mapB_lim ω = mapOut (B h)` on `H \ B h`, and `(uL_stop ω, uR_stop ω) = (uL_of h, uR_of h)`!
    have hB_eq_A0 : Restart.fillH (Restart.prefixSet (A_st h).η s_A (B_st h).η s_B) =
        Restart.fillH ((A_st h₀).track s_A ∪ (B_st h).track s_B) := by
      simp only [Restart.prefixSet, Stage.track, ← hA_same.2.1]; rfl
    have hbr_simp : (Q_c ω).path.Simple := by
      rw [← hbr_h]; exact (N6_6Branch.branch_geometry hp_c hgp.2.2.2.2.2.2.2.2.2.2.2.2.1
        (hgp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2.2.2.1 p_c hp_c hp_s)).1
    have hT_eq_Q : ∀ q : ℝ≥0, q ≤ sq → T_B_prefix ω q = value '' (p_c.chart '' (pt '' (Q_c ω).track q)) := fun q hq => by
      ext z; simp only [T_B_prefix, Stage.track, mem_image]
      constructor
      · rintro ⟨_, ⟨t, ht, rfl⟩, rfl⟩
        exact ⟨_, ⟨_, ⟨t, ht, by rw [hη_stop_eq t, min_eq_left (ht.2.trans hq)]⟩, rfl⟩, rfl⟩
      · rintro ⟨_, ⟨_, ⟨t, ht, rfl⟩, rfl⟩, rfl⟩
        exact ⟨_, ⟨t, ht, by rw [hη_stop_eq t, min_eq_left (ht.2.trans hq)]⟩, rfl⟩
    have hhcap_eq : ∀ q : ℝ≥0, hcap_pre ω q = HPHull.hcap ⟨Restart.fillH (T_B_prefix ω q),
        Restart.isHPHull_fillH_of_compact (hT_comp ω q) (hT_pre ω q)⟩ := fun q => by
      let Hq : HPHull := ⟨Restart.fillH (T_B_prefix ω q), Restart.isHPHull_fillH_of_compact (hT_comp ω q) (hT_pre ω q)⟩
      have hmo_q := ConformalImage.isMapOut_mapOut Hq.2
      have hlim_nat : Tendsto (fun m : ℕ => (((m : ℝ) + 1 : ℂ) * Complex.I)) atTop (Filter.comap (fun z : ℂ => z.im) atTop) := by
        rw [Filter.tendsto_comap_iff]
        simpa [Complex.mul_im] using (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      have hlim_hcap := (HPHull.tendsto_hcap Hq hmo_q).comp (Hq.2.tendsto_ofReal_mul_I.comp
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
      obtain ⟨R, hR⟩ := Hq.2.exists_subset_ball
      have hev_dom : ∀ᶠ m : ℕ in atTop, (((m : ℝ) + 1 : ℂ) * Complex.I) ∈ H \ Hq.1 := by
        obtain ⟨N, hN⟩ := exists_nat_gt (max R 0)
        filter_upwards [eventually_ge_atTop N] with m hm
        have hgt : R < (m : ℝ) + 1 := (le_max_left R 0).trans_lt (hN.trans_le (by exact_mod_cast (hm.trans (Nat.le_succ m))))
        refine ⟨by change 0 < _; simp; positivity, fun hmem => ?_⟩
        have hb := Metric.mem_ball.1 (hR.2 hmem)
        rw [dist_zero_right, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_of_nonneg (by positivity)] at hb
        linarith
      exact (hlim_hcap.congr' (hev_dom.mono fun m hm => by simp [indicator_of_mem hm, Hq])).limUnder_eq
    -- Existence of unique `τ_B ≤ sq` with `T_B_prefix ω τ_B = (B_st h).track s_B`:
    have hτB_ex : ∃ τ_B : ℝ≥0, τ_B ≤ sq ∧ T_B_prefix ω τ_B = (B_st h).track s_B ∧
        value (p_c.chart (pt (η_stop ω τ_B))) = (B_st h).η s_B ∧
        ∀ q ≤ sq, (T_B_prefix ω q = (B_st h).track s_B ↔ q = τ_B) ∧
          (q < τ_B → hcap_pre ω q < 2 * (s_B : ℝ)) ∧ (τ_B ≤ q → 2 * (s_B : ℝ) ≤ hcap_pre ω q) := by
      have htipB_mem : (B_st h).η s_B ∈ value '' (p_c.chart '' (pt '' (Q_c ω).track sq)) :=
        hsub_tr ⟨s_B, ⟨zero_le, le_rfl⟩, rfl⟩
      obtain ⟨_, ⟨_, ⟨τ_B, hτB_icc, hτB_eq1⟩, rfl⟩, hτB_eq2⟩ := htipB_mem
      have hτB_pt : value (p_c.chart (pt (η_stop ω τ_B))) = (B_st h).η s_B := by
        rw [hη_stop_eq τ_B, min_eq_left hτB_icc.2, hτB_eq1, hτB_eq2]
      have hB_half := hgp.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      have hB_simp := hgp.2.2.2.2.2.2.2.2.2.2.2.2.1
      have hB_int := hgp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      have hB_gen := hgp.2.2.2.2.2.2.2.2.1
      have hB_W := hgp.2.2.2.2.2.2.2.2.2.1
      have hB_W0 := hgp.2.2.2.2.2.2.2.2.2.2.1
      have hB_life := hgp.2.2.2.2.2.2.2.2.2.2.2.1
      -- `p_c.chart (pt ((Q_c ω).η q))` traces the initial part of `B_c h` monotonically (`p_c.branch (B_c h) = (Q_c ω).path`)!
      have hT_eq_B : T_B_prefix ω τ_B = (B_st h).track s_B := by
        rw [hT_eq_Q τ_B hτB_icc.2]
        have hch_map : ∀ q ≤ sq, p_c.chart (pt ((Q_c ω).η q)) ∈ (B_c h).trace := fun q hq => by
          have h1 : pt ((Q_c ω).η q) ∈ (Q_c ω).path.trace :=
            ⟨StrongMarkov.cl (Q_c ω) q, StrongMarkov.cl_mem (Q_c ω) q, StrongMarkov.run_cl_eq_eta hQ_gen hQ_W hQ_W0 hlife_Q q⟩
          rw [← hbr_h] at h1
          have hbg := (N6_6Branch.branch_geometry hp_c hB_simp (hgp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2.2.2.1 p_c hp_c hp_s)).2.2.2.2
          have hmem_btw : p_c.chart (pt ((Q_c ω).η q)) ∈ ((B_c h).between p_c.entry p_c.exit).trace :=
            hbg ▸ mem_image_of_mem p_c.chart h1
          have hsub_btw : ((B_c h).between p_c.entry p_c.exit).trace ⊆ (B_c h).trace := by
            have h1f := (hgp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2.2.2.1 p_c hp_c hp_s).1
            obtain ⟨hu, -⟩ := N17_2Step.firstTime_spec h1f.1
            obtain ⟨hv, -⟩ := N17_2Step.firstTime_spec h1f.2.1
            rw [N4_5B.part_eq, N19_2.trace_ofRaw]
            rintro _ ⟨t, rfl⟩
            refine ⟨(B_c h).firstTime {p_c.entry} + ((B_c h).firstTime {p_c.exit} - (B_c h).firstTime {p_c.entry}) * (t : ℝ),
              ⟨by nlinarith [hu.1, h1f.2.2, t.2.1], by nlinarith [hv.2, h1f.2.2, t.2.2]⟩, rfl⟩
          exact hsub_btw hmem_btw
        -- Both sets are the unique simple arc of `B_c h` from `0` to `(B_st h).η s_B`!
        have hsub_1 : value '' (p_c.chart '' (pt '' (Q_c ω).track τ_B)) ⊆ (B_st h).track s_B := by
          rintro z ⟨_, ⟨_, ⟨q, hq, rfl⟩, rfl⟩, rfl⟩
          have hmem_tr := hch_map q (hq.2.trans hτB_icc.2)
          obtain ⟨t, ht_icc, ht_eq⟩ := hmem_tr
          have htr_B := track_eq_image_run_Icc hB_gen hB_W hB_W0 hB_life (hBc h ▸ hB_simp) (hBc h ▸ hB_half) (hBc h ▸ hB_int) s_B
          rw [htr_B, ← hBc h]
          refine ⟨_, ⟨t, ⟨ht_icc.1, ?_⟩, rfl⟩, by rw [ht_eq]⟩
          -- Monotonicity of simple branch clock: `q ≤ τ_B` implies `t ≤ cl (B_st h) s_B`!
          by_contra hgt; push_neg at hgt
          have hconn : IsPreconnected ((fun r => p_c.chart (pt ((Q_c ω).η r))) '' Icc 0 q) :=
            isPreconnected_Icc.image _ ((hp_c.2.2.2.2.1.1.1.2.comp_continuous (OnePoint.continuous_coe.comp (N2_5.continuous_eta_of_generated hQ_gen))
              fun r => N1_1.pt_mem_cl (hQ_gen.2.1 r (by simp [hlife_Q]))).continuousOn)
          have hcl_lt1 : StrongMarkov.cl (B_st h) s_B < 1 := StrongMarkov.cl_lt_one_of_life_top hB_gen hB_W hB_W0 hB_life s_B
          -- By IVT on the inverse of `B_c h.run`, the arc from `0` to `t > cl (B_st h) s_B` must pass through `cl (B_st h) s_B`,
          -- giving `q' < q ≤ τ_B` with `(Q_c ω).η q' = (Q_c ω).η τ_B`, contradicting `hbr_simp`!
          have hrun_τ : p_c.chart (pt ((Q_c ω).η τ_B)) = (B_c h).run (StrongMarkov.cl (B_st h) s_B) := by
            have hne := hch_ne_pole ((Q_c ω).η τ_B) (hQ_gen.2.1 τ_B (by simp [hlife_Q]))
            rw [← N74_1Full.pt_value hne, hτB_eq1, hτB_eq2, hBc h, ← StrongMarkov.run_cl_eq_eta hB_gen hB_W hB_W0 hB_life s_B]
          have hinv_c : ContinuousOn (Function.invFunOn (B_c h).run (Icc 0 1)) ((B_c h).trace) :=
            N4_1.continuousOn_inverseOn isCompact_Icc (N17_2Window.continuous_run (B_c h)).continuousOn hB_simp.injOn
          have hcomp_c : ContinuousOn (fun r => Function.invFunOn (B_c h).run (Icc 0 1) (p_c.chart (pt ((Q_c ω).η r)))) (Icc 0 q) :=
            hinv_c.comp ((hp_c.2.2.2.2.1.1.1.2.comp_continuous (OnePoint.continuous_coe.comp (N2_5.continuous_eta_of_generated hQ_gen))
              fun r => N1_1.pt_mem_cl (hQ_gen.2.1 r (by simp [hlife_Q]))).continuousOn)
              (fun r hr => hch_map r (hr.2.trans (hq.2.trans hτB_icc.2)))
          have h0_val : Function.invFunOn (B_c h).run (Icc 0 1) (p_c.chart (pt ((Q_c ω).η 0))) = 0 := by
            have h0Q : (Q_c ω).η 0 = 0 := by have := hQ_gen.1.2.1; rwa [hQ_W0] at this
            have hch0' : p_c.chart (pt 0) = (B_c h).run 0 := by rw [hB_half.1]; have := hp_c.2.2.2.2.1.1.2.1; rwa [hp0, hc_half.1] at this
            rw [h0Q, hch0']; exact hB_simp.injOn.leftInvOn_invFunOn ⟨le_rfl, zero_le_one⟩
          have hq_val : Function.invFunOn (B_c h).run (Icc 0 1) (p_c.chart (pt ((Q_c ω).η q))) = t := by
            rw [← ht_eq]; exact hB_simp.injOn.leftInvOn_invFunOn ht_icc
          obtain ⟨q', hq'_icc, hq'_eq⟩ := intermediate_value_Icc (zero_le : (0 : ℝ≥0) ≤ q) hcomp_c
            ⟨by rw [h0_val]; exact (StrongMarkov.cl_mem (B_st h) s_B).1, by rw [hq_val]; exact hgt.le⟩
          have hq'_lt : q' < τ_B := by
            rcases lt_or_eq_of_le (hq'_icc.2.trans hq.2) with hlt' | rfl
            · exact hlt'
            · exfalso; have : q' = q := le_antisymm hq'_icc.2 (hq.2); subst this; linarith [hq'_eq, hq_val]
          have hsame_pt : p_c.chart (pt ((Q_c ω).η q')) = p_c.chart (pt ((Q_c ω).η τ_B)) := by
            rw [hrun_τ, ← hq'_eq]
            exact hB_simp.injOn.rightInvOn_invFunOn (hch_map q' (hq'_icc.2.trans (hq.2.trans hτB_icc.2)))
          have hη_same : (Q_c ω).η q' = (Q_c ω).η τ_B :=
            OnePoint.coe_injective (hp_c.2.2.2.2.1.1.1.1 (N1_1.pt_mem_cl (hQ_gen.2.1 q' (by simp [hlife_Q])))
              (N1_1.pt_mem_cl (hQ_gen.2.1 τ_B (by simp [hlife_Q]))) hsame_pt)
          exact hq'_lt.ne (eta_inj_of_simple_stage hQ_gen hQ_W hQ_W0 hlife_Q hbr_simp hη_same)
        have hsub_2 : (B_st h).track s_B ⊆ value '' (p_c.chart '' (pt '' (Q_c ω).track τ_B)) := by
          intro z hz
          obtain ⟨_, ⟨_, ⟨q, hq, rfl⟩, rfl⟩, hze⟩ := hsub_tr hz
          refine ⟨_, ⟨_, ⟨q, ⟨zero_le, ?_⟩, rfl⟩, rfl⟩, hze⟩
          by_contra hgt; push_neg at hgt
          -- If `τ_B < q ≤ sq`, then `z ∈ T_B_prefix ω q \ T_B_prefix ω τ_B`, contradicting `z ∈ (B_st h).track s_B` via `hinv_c`!
          have hinv_c := N4_1.continuousOn_inverseOn isCompact_Icc (N17_2Window.continuous_run (B_c h)).continuousOn hB_simp.injOn
          have hcomp_c : ContinuousOn (fun r => Function.invFunOn (B_c h).run (Icc 0 1) (p_c.chart (pt ((Q_c ω).η r)))) (Icc 0 q) :=
            hinv_c.comp ((hp_c.2.2.2.2.1.1.1.2.comp_continuous (OnePoint.continuous_coe.comp (N2_5.continuous_eta_of_generated hQ_gen))
              fun r => N1_1.pt_mem_cl (hQ_gen.2.1 r (by simp [hlife_Q]))).continuousOn)
              (fun r hr => hch_map r (hr.2.trans hq.2))
          have hrun_τ : p_c.chart (pt ((Q_c ω).η τ_B)) = (B_c h).run (StrongMarkov.cl (B_st h) s_B) := by
            have hne := hch_ne_pole ((Q_c ω).η τ_B) (hQ_gen.2.1 τ_B (by simp [hlife_Q]))
            rw [← N74_1Full.pt_value hne, hτB_eq1, hτB_eq2, hBc h, ← StrongMarkov.run_cl_eq_eta hB_gen hB_W hB_W0 hB_life s_B]
          have htr_B := track_eq_image_run_Icc hB_gen hB_W hB_W0 hB_life (hBc h ▸ hB_simp) (hBc h ▸ hB_half) (hBc h ▸ hB_int) s_B
          rw [htr_B, ← hBc h] at hz
          obtain ⟨_, ⟨t, ht_icc, rfl⟩, ht_val⟩ := hz
          have hne_q := hch_ne_pole ((Q_c ω).η q) (hQ_gen.2.1 q (by simp [hlife_Q]))
          have hne_t : (B_c h).run t ≠ pole := fun hp => by
            have h1 := StrongMarkov.cl_lt_one_of_life_top hB_gen hB_W hB_W0 hB_life s_B
            have : t = 1 := hB_simp.injOn ⟨ht_icc.1, ht_icc.2.trans h1.le⟩ ⟨zero_le_one, le_rfl⟩ (hp.trans hB_half.2.1.symm)
            linarith [ht_icc.2]
          have hpt_qt : p_c.chart (pt ((Q_c ω).η q)) = (B_c h).run t := by
            rw [← N74_1Full.pt_value hne_q, ← N74_1Full.pt_value hne_t]; exact congrArg pt (hze.trans ht_val.symm)
          have hτ_val : Function.invFunOn (B_c h).run (Icc 0 1) (p_c.chart (pt ((Q_c ω).η τ_B))) = StrongMarkov.cl (B_st h) s_B := by
            rw [hrun_τ]; exact hB_simp.injOn.leftInvOn_invFunOn (StrongMarkov.cl_mem (B_st h) s_B)
          have hq_val : Function.invFunOn (B_c h).run (Icc 0 1) (p_c.chart (pt ((Q_c ω).η q))) = t := by
            rw [hpt_qt]; exact hB_simp.injOn.leftInvOn_invFunOn ⟨ht_icc.1, ht_icc.2.trans (StrongMarkov.cl_mem (B_st h) s_B).2⟩
          have h0_val : Function.invFunOn (B_c h).run (Icc 0 1) (p_c.chart (pt ((Q_c ω).η 0))) = 0 := by
            have h0Q : (Q_c ω).η 0 = 0 := by have := hQ_gen.1.2.1; rwa [hQ_W0] at this
            have hch0' : p_c.chart (pt 0) = (B_c h).run 0 := by rw [hB_half.1]; have := hp_c.2.2.2.2.1.1.2.1; rwa [hp0, hc_half.1] at this
            rw [h0Q, hch0']; exact hB_simp.injOn.leftInvOn_invFunOn ⟨le_rfl, zero_le_one⟩
          obtain ⟨q', hq'_icc, hq'_eq⟩ := intermediate_value_Icc (zero_le : (0 : ℝ≥0) ≤ τ_B)
            (hcomp_c.mono (Icc_subset_Icc_right hgt.le))
            ⟨by rw [h0_val]; exact ht_icc.1, by rw [hτ_val]; exact ht_icc.2⟩
          have hsame : p_c.chart (pt ((Q_c ω).η q')) = p_c.chart (pt ((Q_c ω).η q)) := by
            rw [hpt_qt, ← hq'_eq]
            exact hB_simp.injOn.rightInvOn_invFunOn (hch_map q' (hq'_icc.2.trans hτB_icc.2))
          have hη_same : (Q_c ω).η q' = (Q_c ω).η q :=
            OnePoint.coe_injective (hp_c.2.2.2.2.1.1.1.1 (N1_1.pt_mem_cl (hQ_gen.2.1 q' (by simp [hlife_Q])))
              (N1_1.pt_mem_cl (hQ_gen.2.1 q (by simp [hlife_Q]))) hsame)
          exact (hq'_icc.2.trans_lt hgt).ne (eta_inj_of_simple_stage hQ_gen hQ_W hQ_W0 hlife_Q hbr_simp hη_same)
        exact Subset.antisymm hsub_1 hsub_2
      have hcap_τB : hcap_pre ω τ_B = 2 * (s_B : ℝ) := by
        rw [hhcap_eq τ_B]
        have h0B_eta : (B_st h).η 0 = 0 := by have := hB_gen.1.2.1; rwa [hB_W0] at this
        have hfh := fwdHull_eq_fillH_alive hB_gen (hB_life ▸ ENNReal.coe_lt_top) (s := s_B)
        have hcW : Continuous (B_st h).toDrive.realDriver := hB_W.comp continuous_real_toNNReal
        have hc0 : (B_st h).toDrive.realDriver 0 = 0 := by simp [Drive.realDriver, hB_W0]
        have hcongr : HPHull.hcap ⟨Restart.fillH (T_B_prefix ω τ_B), _⟩ =
            HPHull.hcap ⟨QuantumZipper.fwdHull (B_st h).toDrive.realDriver s_B, isHPHull_fwdHull hcW s_B.coe_nonneg⟩ :=
          HPHull.hcap_congr (by rw [hT_eq_B, ← hfh])
        rw [hcongr, hcap_fwdHull hcW hc0 s_B.coe_nonneg]
      refine ⟨τ_B, hτB_icc.2, hT_eq_B, hτB_pt, fun q hq => ?_⟩
      have hsub_mono : ∀ {a b : ℝ≥0}, a ≤ b → T_B_prefix ω a ⊆ T_B_prefix ω b := fun hab =>
        image_mono (image_mono (Icc_subset_Icc_right hab))
      have hlt_strict : ∀ {a b : ℝ≥0}, a < b → b ≤ sq → hcap_pre ω a < hcap_pre ω b := fun hab hb_sq => by
        rw [hhcap_eq a, hhcap_eq b]
        have hle := HPHull.hcap_mono (A := ⟨Restart.fillH (T_B_prefix ω a), _⟩) (B := ⟨Restart.fillH (T_B_prefix ω b), _⟩)
          (Restart.fillH_mono (hsub_mono hab.le))
        refine lt_of_le_of_ne hle fun heq => ?_
        have hfill_eq := N29_4.hull_eq_of_subset_of_hcap_eq (A := ⟨Restart.fillH (T_B_prefix ω a), _⟩)
          (B := ⟨Restart.fillH (T_B_prefix ω b), _⟩) (Restart.fillH_mono (hsub_mono hab.le)) heq
        -- `value (p_c.chart (pt ((Q_c ω).η b)))` lies in `H` (since `0 < b` and `B_c h` maps `Ioo 0 1` into `half`)
        -- and its unbounded tail along `B_c h` avoids `T_B_prefix ω a`, contradicting `hfill_eq`!
        have hmem_b : value (p_c.chart (pt (η_stop ω b))) ∈ Restart.fillH (T_B_prefix ω a) := by
          rw [hfill_eq]
          have hb_pos : 0 < b := (zero_le : (0 : ℝ≥0) ≤ a).trans_lt hab
          have h1 : pt ((Q_c ω).η b) ∈ (Q_c ω).path.trace :=
            ⟨StrongMarkov.cl (Q_c ω) b, StrongMarkov.cl_mem (Q_c ω) b, StrongMarkov.run_cl_eq_eta hQ_gen hQ_W hQ_W0 hlife_Q b⟩
          rw [← hbr_h] at h1
          have hbg := (N6_6Branch.branch_geometry hp_c hB_simp (hgp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2.2.2.1 p_c hp_c hp_s)).2.2.2.2
          have h1f := (hgp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2.2.2.1 p_c hp_c hp_s).1
          obtain ⟨hu, -⟩ := N17_2Step.firstTime_spec h1f.1
          obtain ⟨hv, -⟩ := N17_2Step.firstTime_spec h1f.2.1
          have htr_b : p_c.chart (pt (η_stop ω b)) ∈ (B_c h).trace := by
            have := hbg ▸ mem_image_of_mem p_c.chart h1
            rw [N4_5B.part_eq, N19_2.trace_ofRaw] at this
            obtain ⟨t, ht⟩ := this
            exact ⟨_, ⟨by nlinarith [hu.1, h1f.2.2, t.2.1], by nlinarith [hv.2, h1f.2.2, t.2.2]⟩, ht⟩
          obtain ⟨t, ht_icc, ht_eq⟩ := htr_b
          have ht_oo : t ∈ Ioo (0 : ℝ) 1 := by
            refine ⟨lt_of_le_of_ne ht_icc.1 fun h0 => ?_, lt_of_le_of_ne ht_icc.2 fun h1' => ?_⟩
            · have hch0' : p_c.chart (pt 0) = (B_c h).run 0 := by rw [hB_half.1]; have := hp_c.2.2.2.2.1.1.2.1; rwa [hp0, hc_half.1] at this
              rw [← h0, ← hch0'] at ht_eq
              have h0Q : (Q_c ω).η 0 = 0 := by have := hQ_gen.1.2.1; rwa [hQ_W0] at this
              have hη0 := OnePoint.coe_injective (hp_c.2.2.2.2.1.1.1.1 (N1_1.pt_mem_cl (hQ_gen.2.1 b (by simp [hlife_Q])))
                (N1_1.pt_mem_cl (by simp [Hbar])) ht_eq.symm)
              exact hb_pos.ne' (eta_inj_of_simple_stage hQ_gen hQ_W hQ_W0 hlife_Q hbr_simp (hη0.trans h0Q.symm))
            · rw [h1', hB_half.2.1] at ht_eq
              exact hch_ne_pole ((Q_c ω).η b) (hQ_gen.2.1 b (by simp [hlife_Q])) ht_eq.symm
          obtain ⟨z, hzH, hze⟩ := hB_int ht_oo
          refine Restart.subset_fillH ⟨by rw [hη_stop_eq b, min_eq_left hb_sq, ← ht_eq, hze]; exact hzH,
            ⟨_, ⟨b, ⟨zero_le, le_rfl⟩, rfl⟩, rfl⟩⟩
        -- And `b` is strictly past `a` along the simple curve `B_c h`, so its tail to `∞` avoids `T_B_prefix ω a`!
        have hch_a : T_B_prefix ω a = value '' (p_c.chart '' (pt '' (Q_c ω).track a)) := hT_eq_Q a (hab.le.trans hb_sq)
        have h1 : pt ((Q_c ω).η b) ∈ (Q_c ω).path.trace :=
          ⟨StrongMarkov.cl (Q_c ω) b, StrongMarkov.cl_mem (Q_c ω) b, StrongMarkov.run_cl_eq_eta hQ_gen hQ_W hQ_W0 hlife_Q b⟩
        rw [← hbr_h] at h1
        have hbg_b := (N6_6Branch.branch_geometry hp_c hB_simp (hgp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2.2.2.1 p_c hp_c hp_s)).2.2.2.2
        have h1f_b := (hgp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2.2.2.1 p_c hp_c hp_s).1
        obtain ⟨hu_b, -⟩ := N17_2Step.firstTime_spec h1f_b.1
        obtain ⟨hv_b, -⟩ := N17_2Step.firstTime_spec h1f_b.2.1
        obtain ⟨t_b, htb_icc, htb_eq⟩ : p_c.chart (pt ((Q_c ω).η b)) ∈ (B_c h).trace := by
          have := hbg_b ▸ mem_image_of_mem p_c.chart h1
          rw [N4_5B.part_eq, N19_2.trace_ofRaw] at this
          obtain ⟨t, ht⟩ := this
          exact ⟨_, ⟨by nlinarith [hu_b.1, h1f_b.2.2, t.2.1], by nlinarith [hv_b.2, h1f_b.2.2, t.2.2]⟩, ht⟩
        have htb_oo : t_b ∈ Ioo (0 : ℝ) 1 := ⟨lt_of_le_of_ne htb_icc.1 fun h0 => by
            have hch0' : p_c.chart (pt 0) = (B_c h).run 0 := by rw [hB_half.1]; have := hp_c.2.2.2.2.1.1.2.1; rwa [hp0, hc_half.1] at this
            rw [← h0, ← hch0'] at htb_eq
            have h0Q : (Q_c ω).η 0 = 0 := by have := hQ_gen.1.2.1; rwa [hQ_W0] at this
            exact ((zero_le : (0 : ℝ≥0) ≤ a).trans_lt hab).ne' (eta_inj_of_simple_stage hQ_gen hQ_W hQ_W0 hlife_Q hbr_simp
              ((OnePoint.coe_injective (hp_c.2.2.2.2.1.1.1.1 (N1_1.pt_mem_cl (hQ_gen.2.1 b (by simp [hlife_Q])))
                (N1_1.pt_mem_cl (by simp [Hbar])) htb_eq.symm)).trans h0Q.symm)),
          lt_of_le_of_ne htb_icc.2 fun h1' => by
            rw [h1', hB_half.2.1] at htb_eq
            exact hch_ne_pole ((Q_c ω).η b) (hQ_gen.2.1 b (by simp [hlife_Q])) htb_eq.symm⟩
        have hX_sub : value '' ((B_c h).run '' Ico t_b 1) ⊆ H \ T_B_prefix ω a := by
          rintro _ ⟨_, ⟨t, ht, rfl⟩, rfl⟩
          obtain ⟨z, hzH, hze⟩ := hB_int ⟨htb_oo.1.trans_le ht.1, ht.2⟩
          refine ⟨by rw [hze]; exact hzH, ?_⟩
          rw [hch_a]; rintro ⟨_, ⟨_, ⟨q, hq, rfl⟩, rfl⟩, hq_eq⟩
          have hne_q := hch_ne_pole ((Q_c ω).η q) (hQ_gen.2.1 q (by simp [hlife_Q]))
          have hpt_eq : p_c.chart (pt ((Q_c ω).η q)) = (B_c h).run t := by
            rw [← N74_1Full.pt_value hne_q, hq_eq, hze]
          -- By IVT on `invFunOn (B_c h).run` along `[0, q]`, since `t ≥ t_b`, `(Q_c ω)` would hit `t_b` on `[0, q]`, impossible since `q ≤ a < b`!
          have hinv_c := N4_1.continuousOn_inverseOn isCompact_Icc (N17_2Window.continuous_run (B_c h)).continuousOn hB_simp.injOn
          have hch_all : ∀ r ≤ q, p_c.chart (pt ((Q_c ω).η r)) ∈ (B_c h).trace := fun r hr => by
            have hr1 : pt ((Q_c ω).η r) ∈ (Q_c ω).path.trace :=
              ⟨StrongMarkov.cl (Q_c ω) r, StrongMarkov.cl_mem (Q_c ω) r, StrongMarkov.run_cl_eq_eta hQ_gen hQ_W hQ_W0 hlife_Q r⟩
            rw [← hbr_h] at hr1
            have := hbg_b ▸ mem_image_of_mem p_c.chart hr1
            rw [N4_5B.part_eq, N19_2.trace_ofRaw] at this
            obtain ⟨t, ht⟩ := this
            exact ⟨_, ⟨by nlinarith [hu_b.1, h1f_b.2.2, t.2.1], by nlinarith [hv_b.2, h1f_b.2.2, t.2.2]⟩, ht⟩
          have hcomp_c : ContinuousOn (fun r => Function.invFunOn (B_c h).run (Icc 0 1) (p_c.chart (pt ((Q_c ω).η r)))) (Icc 0 q) :=
            hinv_c.comp ((hp_c.2.2.2.2.1.1.1.2.comp_continuous (OnePoint.continuous_coe.comp (N2_5.continuous_eta_of_generated hQ_gen))
              fun r => N1_1.pt_mem_cl (hQ_gen.2.1 r (by simp [hlife_Q]))).continuousOn) (fun r hr => hch_all r hr.2)
          have h0_val : Function.invFunOn (B_c h).run (Icc 0 1) (p_c.chart (pt ((Q_c ω).η 0))) = 0 := by
            have h0Q : (Q_c ω).η 0 = 0 := by have := hQ_gen.1.2.1; rwa [hQ_W0] at this
            have hch0' : p_c.chart (pt 0) = (B_c h).run 0 := by rw [hB_half.1]; have := hp_c.2.2.2.2.1.1.2.1; rwa [hp0, hc_half.1] at this
            rw [h0Q, hch0']; exact hB_simp.injOn.leftInvOn_invFunOn ⟨le_rfl, zero_le_one⟩
          have hq_val : Function.invFunOn (B_c h).run (Icc 0 1) (p_c.chart (pt ((Q_c ω).η q))) = t := by
            rw [hpt_eq]; exact hB_simp.injOn.leftInvOn_invFunOn ⟨(htb_oo.1.trans_le ht.1).le, ht.2.le⟩
          obtain ⟨q', hq'_icc, hq'_eq⟩ := intermediate_value_Icc (zero_le : (0 : ℝ≥0) ≤ q) hcomp_c
            ⟨by rw [h0_val]; exact htb_oo.1.le, by rw [hq_val]; exact ht.1⟩
          have hsame : p_c.chart (pt ((Q_c ω).η q')) = p_c.chart (pt ((Q_c ω).η b)) := by
            rw [htb_eq, ← hq'_eq]; exact hB_simp.injOn.rightInvOn_invFunOn (hch_all q' hq'_icc.2)
          have hη_same := OnePoint.coe_injective (hp_c.2.2.2.2.1.1.1.1 (N1_1.pt_mem_cl (hQ_gen.2.1 q' (by simp [hlife_Q])))
            (N1_1.pt_mem_cl (hQ_gen.2.1 b (by simp [hlife_Q]))) hsame)
          exact ((hq'_icc.2.trans hq.2).trans_lt hab).ne (eta_inj_of_simple_stage hQ_gen hQ_W hQ_W0 hlife_Q hbr_simp hη_same)
        have hX_pre : IsPreconnected (value '' ((B_c h).run '' Ico t_b 1)) := by
          have hc_on : ContinuousOn (fun t => value ((B_c h).run t)) (Ico t_b 1) := fun t ht => by
            obtain ⟨z, _, hze⟩ := hB_int ⟨htb_oo.1.trans_le ht.1, ht.2⟩
            exact (by rw [hze]; exact SphereRiemann.continuousAt_value _).comp_continuousWithinAt
              (N17_2Window.continuous_run (B_c h)).continuousOn.continuousWithinAt
          simpa only [image_image] using isPreconnected_Ico.image _ hc_on
        have hX_unb : ¬ Bornology.IsBounded (value '' ((B_c h).run '' Ico t_b 1)) := by
          intro hbd; obtain ⟨R, hR⟩ := hbd.subset_closedBall (0 : ℂ)
          have hlim : Tendsto (B_c h).run (𝓝[<] (1 : ℝ)) (𝓝 pole) := by
            rw [← hB_half.2.1]; exact (N17_2Window.continuous_run (B_c h)).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
          have hopen : IsOpen ((OnePoint.coe '' Metric.closedBall (0 : ℂ) R)ᶜ : Set Sph) :=
            (Metric.isCompact_closedBall (0 : ℂ) R |>.image OnePoint.continuous_coe).isClosed.isOpen_compl
          have hmem_p : pole ∈ ((OnePoint.coe '' Metric.closedBall (0 : ℂ) R)ᶜ : Set Sph) := by
            rintro ⟨w, _, hw⟩; exact OnePoint.coe_ne_infty w hw
          obtain ⟨t, ht1, ht2⟩ := ((hlim (hopen.mem_nhds hmem_p)).and (Ioo_mem_nhdsLT htb_oo.2)).exists
          obtain ⟨z, _, hze⟩ := hB_int ⟨htb_oo.1.trans ht2.1, ht2.2⟩
          have hz_cb : z ∈ Metric.closedBall (0 : ℂ) R := by
            have := hR ⟨_, ⟨t, ⟨ht2.1.le, ht2.2⟩, rfl⟩, rfl⟩; rwa [hze] at this
          exact ht1 ⟨z, hz_cb, hze.symm⟩
        exact (HalfPlaneSep.subset_H_diff_fillH_of_not_isBounded (hT_comp ω a).isClosed hX_pre hX_unb hX_sub
          ⟨_, ⟨t_b, ⟨le_rfl, htb_oo.2⟩, rfl⟩, by rw [htb_eq, ← hη_stop_eq b, min_eq_left hb_sq]⟩).2 hmem_b
      refine ⟨⟨fun hEq => ?_, fun hEq => hEq ▸ hT_eq_B⟩,
        fun hlt => hcap_τB ▸ hlt_strict hlt hτB_icc.2,
        fun hle => hcap_τB ▸ (eq_or_lt_of_le hle).elim (fun h1 => h1 ▸ le_rfl) (fun h1 => (hlt_strict h1 hq).le)⟩
      rcases lt_trichotomy q τ_B with hlt | rfl | hgt
      · exfalso; have := hlt_strict hlt hτB_icc.2; rw [hhcap_eq q, hhcap_eq τ_B, hEq, hT_eq_B] at this; exact lt_irrefl _ this
      · rfl
      · exfalso; have := hlt_strict hgt hq; rw [hhcap_eq τ_B, hhcap_eq q, hEq, hT_eq_B] at this; exact lt_irrefl _ this
    obtain ⟨τ_B, hτB_le, hT_τB, htip_τB, hτB_char⟩ := hτB_ex
    -- `t_dyad n ω` is antitone in `n` with `τ_B ≤ t_dyad n ω ≤ τ_B + 2⁻ⁿ`!
    have ht_dyad_anti : Antitone (fun n => t_dyad n ω) := antitone_nat_of_succ_le fun n => by
      dsimp only [t_dyad, hcap_rat]
      set j_n := Nat.find (show ∃ j : ℕ, 2 * (s_B : ℝ) ≤ hcap_pre ω (min ((j : ℝ) / (2 : ℝ) ^ n).toNNReal sq) ∨
        (sq : ℝ) ≤ (j : ℝ) / (2 : ℝ) ^ n from _)
      have h2j : 2 * (s_B : ℝ) ≤ hcap_pre ω (min (((2 * j_n : ℕ) : ℝ) / (2 : ℝ) ^ (n + 1)).toNNReal sq) ∨
          (sq : ℝ) ≤ ((2 * j_n : ℕ) : ℝ) / (2 : ℝ) ^ (n + 1) := by
        have heq_r : ((2 * j_n : ℕ) : ℝ) / (2 : ℝ) ^ (n + 1) = (j_n : ℝ) / (2 : ℝ) ^ n := by push_cast; rw [pow_succ]; ring
        rw [heq_r]; exact Nat.find_spec _
      have hle_j : Nat.find _ ≤ 2 * j_n := Nat.find_min' _ h2j
      refine min_le_min_right sq (Real.toNNReal_le_toNNReal ?_)
      have hdiv : ((Nat.find _ : ℕ) : ℝ) / (2 : ℝ) ^ (n + 1) ≤ ((2 * j_n : ℕ) : ℝ) / (2 : ℝ) ^ (n + 1) :=
        div_le_div_of_nonneg_right (by exact_mod_cast hle_j) (by positivity)
      have heq_r : ((2 * j_n : ℕ) : ℝ) / (2 : ℝ) ^ (n + 1) = (j_n : ℝ) / (2 : ℝ) ^ n := by push_cast; rw [pow_succ]; ring
      exact hdiv.trans_eq heq_r
    have ht_dyad_bounds : ∀ n : ℕ, τ_B ≤ t_dyad n ω ∧ (t_dyad n ω : ℝ) ≤ (τ_B : ℝ) + 1 / (2 : ℝ) ^ n := fun n => by
      dsimp only [t_dyad, hcap_rat]
      set j_n := Nat.find _
      have hj_spec := Nat.find_spec (show ∃ j : ℕ, 2 * (s_B : ℝ) ≤ hcap_pre ω (min ((j : ℝ) / (2 : ℝ) ^ n).toNNReal sq) ∨
        (sq : ℝ) ≤ (j : ℝ) / (2 : ℝ) ^ n from _)
      have hge : τ_B ≤ min ((j_n : ℝ) / (2 : ℝ) ^ n).toNNReal sq := by
        rcases hj_spec with hcap_ge | hsq_le
        · by_contra hlt; push_neg at hlt
          exact not_lt_of_ge hcap_ge ((hτB_char _ (min_le_right _ _)).2.1 hlt)
        · rw [min_eq_right (Real.le_toNNReal_iff_coe_le (by positivity) |>.2 hsq_le)]; exact hτB_le
      have hle : (min ((j_n : ℝ) / (2 : ℝ) ^ n).toNNReal sq : ℝ) ≤ (τ_B : ℝ) + 1 / (2 : ℝ) ^ n := by
        let k_c := ⌈(τ_B : ℝ) * (2 : ℝ) ^ n⌉₊
        have hk_ge : (τ_B : ℝ) ≤ (k_c : ℝ) / (2 : ℝ) ^ n := by rw [le_div_iff₀ (by positivity)]; exact Nat.le_ceil _
        have hk_lt : (k_c : ℝ) / (2 : ℝ) ^ n < (τ_B : ℝ) + 1 / (2 : ℝ) ^ n := by
          rw [div_lt_iff₀ (by positivity), add_mul, one_div_mul_cancel (by positivity)]
          exact Nat.ceil_lt_add_one (by positivity)
        have hkc_ok : 2 * (s_B : ℝ) ≤ hcap_pre ω (min ((k_c : ℝ) / (2 : ℝ) ^ n).toNNReal sq) ∨ (sq : ℝ) ≤ (k_c : ℝ) / (2 : ℝ) ^ n := by
          by_cases hks : (sq : ℝ) ≤ (k_c : ℝ) / (2 : ℝ) ^ n
          · exact Or.inr hks
          · left; exact (hτB_char _ (min_le_right _ _)).2.2 (le_min (Real.le_toNNReal_iff_coe_le (by positivity) |>.2 hk_ge) hτB_le)
        have hj_le_k : j_n ≤ k_c := Nat.find_min' _ hkc_ok
        calc (min ((j_n : ℝ) / (2 : ℝ) ^ n).toNNReal sq : ℝ) ≤ (((j_n : ℝ) / (2 : ℝ) ^ n).toNNReal : ℝ) := by exact_mod_cast min_le_left _ _
          _ = (j_n : ℝ) / (2 : ℝ) ^ n := Real.coe_toNNReal _ (by positivity)
          _ ≤ (k_c : ℝ) / (2 : ℝ) ^ n := div_le_div_of_nonneg_right (by exact_mod_cast hj_le_k) (by positivity)
          _ ≤ (τ_B : ℝ) + 1 / (2 : ℝ) ^ n := hk_lt.le
      exact ⟨hge, hle⟩
    have ht_dyad_lim : Tendsto (fun n => t_dyad n ω) atTop (𝓝 τ_B) := by
      rw [← NNReal.tendsto_coe]
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        (by simpa using (tendsto_const_nhds (x := (τ_B : ℝ))).add (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num : (1 / 2 : ℝ) < 1) |>.congr fun n => by rw [one_div_pow]))
        (fun n => by exact_mod_cast (ht_dyad_bounds n).1) (fun n => (ht_dyad_bounds n).2)
    have hzTipR_eq : zTipR ω = (B_st h).η s_B := by
      have hlim := ((hT_cont ω).continuousAt.tendsto.comp ht_dyad_lim)
      rw [htip_τB] at hlim; exact hlim.limUnder_eq
    have hB_dyad_anti : Antitone (fun n => B_dyad n ω) := fun m n hmn =>
      Restart.fillH_mono (union_subset_union_right _ (image_mono (image_mono (Icc_subset_Icc_right (ht_dyad_anti hmn)))))
    have hB_dyad_iInter : ⋂ n, B_dyad n ω = Restart.fillH (Restart.prefixSet (A_st h).η s_A (B_st h).η s_B) := by
      rw [hB_eq_A0]
      refine Subset.antisymm (fun z hz => ?_) (subset_iInter fun n => Restart.fillH_mono
        (union_subset_union_right _ (hT_τB ▸ image_mono (image_mono (Icc_subset_Icc_right (ht_dyad_bounds n).1)))))
      have hz0 := mem_iInter.1 hz 0
      by_contra hzK
      let K_lim := (A_st h₀).track s_A ∪ (B_st h).track s_B
      have hK_comp : IsCompact K_lim := hA0_comp.union (hT_τB ▸ hT_comp ω τ_B)
      have hK_ne : K_lim.Nonempty := ⟨0, Or.inl h0_A0⟩
      obtain ⟨R, hR, hKR⟩ := (hAT_comp ω (t_dyad 0 ω)).isBounded.subset_ball_lt 0 0
      have hKR' : K_lim ⊆ ball 0 R := (union_subset_union_right _ (hT_τB ▸ image_mono (image_mono (Icc_subset_Icc_right (ht_dyad_bounds 0).1)))).trans hKR
      set w₀ : ℂ := ((R + 1 : ℝ) : ℂ) * Complex.I
      have hzD : z ∈ H \ Restart.fillH K_lim := ⟨hz0.1, hzK⟩
      rw [Restart.H_diff_fillH hR (by rw [hK_comp.isClosed.closure_eq]; exact hKR'), hK_comp.isClosed.closure_eq] at hzD
      have hCo : IsOpen (connectedComponentIn (H \ K_lim) w₀) := (N1_1.isOpen_H.sdiff hK_comp.isClosed).connectedComponentIn
      have hw₀C : w₀ ∈ connectedComponentIn (H \ K_lim) w₀ :=
        mem_connectedComponentIn (connectedComponentIn_nonempty_iff.1 ⟨z, hzD⟩)
      obtain ⟨p_γ, hp_γ⟩ := (hCo.isConnected_iff_isPathConnected.1 (isConnected_connectedComponentIn_iff.2 (connectedComponentIn_subset _ _ hw₀C))).joinedIn z hzD w₀ hw₀C
      have hpK : ∀ t, p_γ t ∉ K_lim := fun t hm => (connectedComponentIn_subset _ _ (hp_γ t)).2 hm
      obtain ⟨t₀, -, hmin⟩ := isCompact_univ.exists_isMinOn univ_nonempty ((Metric.continuous_infDist_pt K_lim).comp p_γ.continuous).continuousOn
      have hδ : 0 < Metric.infDist (p_γ t₀) K_lim := (hK_comp.isClosed.notMem_iff_infDist_pos hK_ne).1 (hpK t₀)
      -- By continuity of `hT_cont ω` at `τ_B`, for large `n`, every point of `T_B_prefix ω (t_dyad n ω)` is within `δ / 2` of `T_B_prefix ω τ_B ⊆ K_lim`!
      obtain ⟨ρ, hρ, hρ_sub⟩ := Metric.continuousAt_iff.1 (hT_cont ω).continuousAt (hδ / 2) (half_pos hδ)
      obtain ⟨n, hn⟩ := (ht_dyad_lim (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hρ))).exists
      have havoid : ∀ t, p_γ t ∉ (A_st h₀).track s_A ∪ T_B_prefix ω (t_dyad n ω) := fun t hm => by
        rcases hm with hA' | ⟨_, ⟨q, hq, rfl⟩, rfl⟩
        · exact hpK t (Or.inl hA')
        · rcases le_or_gt q τ_B with hle | hgt
          · exact hpK t (Or.inr (hT_τB ▸ ⟨_, ⟨q, ⟨zero_le, hle⟩, rfl⟩, rfl⟩))
          · have hdist_q : dist q τ_B < ρ := by
              rw [NNReal.dist_eq, abs_of_pos (sub_pos.2 hgt)]
              have hdn : dist (t_dyad n ω) τ_B < ρ := Metric.mem_ball.1 hn
              rw [NNReal.dist_eq, abs_of_nonneg (sub_nonneg.2 (ht_dyad_bounds n).1)] at hdn
              linarith [show (q : ℝ) ≤ (t_dyad n ω : ℝ) from hq.2]
            have h1 := hρ_sub hdist_q
            have h2 : Metric.infDist (p_γ t₀) K_lim ≤ Metric.infDist (p_γ t) K_lim := isMinOn_iff.1 hmin t (mem_univ _)
            have h3 : Metric.infDist (p_γ t) K_lim ≤ dist (p_γ t) (value (p_c.chart (pt (η_stop ω τ_B)))) :=
              Metric.infDist_le_dist_of_mem (Or.inr (hT_τB ▸ ⟨_, ⟨τ_B, ⟨zero_le, le_rfl⟩, rfl⟩, rfl⟩))
            linarith
      have hcov : closure ((A_st h₀).track s_A ∪ T_B_prefix ω (t_dyad n ω)) ⊆ ball 0 R := by
        rw [(hAT_comp ω (t_dyad n ω)).isClosed.closure_eq]
        exact (union_subset_union_right _ (image_mono (image_mono (Icc_subset_Icc_right (ht_dyad_anti (Nat.zero_le n)))))).trans hKR
      have hmem_n : z ∈ H \ B_dyad n ω := by
        rw [Restart.H_diff_fillH hR hcov, (hAT_comp ω (t_dyad n ω)).isClosed.closure_eq]
        have hsub : range p_γ ⊆ H \ ((A_st h₀).track s_A ∪ T_B_prefix ω (t_dyad n ω)) := by
          rintro _ ⟨t, rfl⟩; exact ⟨(connectedComponentIn_subset _ _ (hp_γ t)).1, havoid t⟩
        exact ((isPreconnected_range p_γ.continuous).subset_connectedComponentIn ⟨1, p_γ.target⟩ hsub) ⟨0, p_γ.source⟩
      exact hmem_n.2 (mem_iInter.1 hz n)
    have hmapB_eq : ∀ z ∈ H, mapB_lim ω z =
        if z ∈ H \ Restart.fillH (Restart.prefixSet (A_st h).η s_A (B_st h).η s_B)
        then ConformalImage.mapOut (Restart.fillH (Restart.prefixSet (A_st h).η s_A (B_st h).η s_B)) z else 0 := fun z hz => by
      by_cases hD : z ∈ H \ Restart.fillH (Restart.prefixSet (A_st h).η s_A (B_st h).η s_B)
      · rw [if_pos hD]
        have hlu := InteractingSLE.tendstoLocallyUniformlyOn_of_antitone_H hB_dyad_anti
          (fun n => Restart.isHPHull_fillH_of_compact (hAT_comp ω (t_dyad n ω)) (hAT_pre ω (t_dyad n ω)))
          hgp.1 hB_dyad_iInter
          (fun n => ConformalImage.isMapOut_mapOut (Restart.isHPHull_fillH_of_compact (hAT_comp ω (t_dyad n ω)) (hAT_pre ω (t_dyad n ω))))
          (ConformalImage.isMapOut_mapOut hgp.1)
        have hz_not_i : z ∉ ⋂ n, B_dyad n ω := by rw [hB_dyad_iInter]; exact hD.2
        obtain ⟨N, hN⟩ := not_forall.1 fun hall => hz_not_i (mem_iInter.2 hall)
        have hev : ∀ᶠ n in atTop, z ∈ H \ B_dyad n ω := (eventually_ge_atTop N).mono fun n hn =>
          ⟨hz, fun hmem => hN (hB_dyad_anti hn hmem)⟩
        exact ((hlu.tendsto_at hD).congr' (hev.mono fun n hn => by simp [indicator_of_mem hn])).limUnder_eq
      · rw [if_neg hD]
        have h0 : ∀ n, ({ω' | z ∈ H \ B_dyad n ω'}.indicator (fun ω' => ConformalImage.mapOut (B_dyad n ω') z) ω) = 0 := fun n =>
          indicator_of_notMem (fun hn => hD ⟨hz, fun hmem => hn.2 (by rw [← hB_dyad_iInter] at hmem; exact mem_iInter.1 hmem n)⟩) _
        simp [mapB_lim, h0]
    have huTip_eval : ∀ (zt : Ω_c → ℂ) (z₀ : ℂ) (u₀ : ℝ), zt ω = z₀ →
        z₀ ∈ closure (H \ Restart.fillH (Restart.prefixSet (A_st h).η s_A (B_st h).η s_B)) →
        Tendsto (ConformalImage.mapOut (Restart.fillH (Restart.prefixSet (A_st h).η s_A (B_st h).η s_B)))
          (𝓝[H \ Restart.fillH (Restart.prefixSet (A_st h).η s_A (B_st h).η s_B)] z₀) (𝓝 (u₀ : ℂ)) →
        uTip_lim zt ω = u₀ := fun zt z₀ u₀ hzt hz_cl hlim_u => by
      have hmapB_ne0 : ∀ idx : ℕ, mapB_lim ω (denseHPt idx) ≠ 0 ↔
          denseHPt idx ∈ H \ Restart.fillH (Restart.prefixSet (A_st h).η s_A (B_st h).η s_B) := fun idx => by
        rw [hmapB_eq _ (denseHPt_mem_H idx)]
        by_cases hD : denseHPt idx ∈ H \ Restart.fillH (Restart.prefixSet (A_st h).η s_A (B_st h).η s_B)
        · simp only [if_pos hD, iff_true]
          intro h0; have him := (ConformalImage.isMapOut_mapOut hgp.1).1.2.mapsTo hD
          rw [h0] at him; simp [H] at him
        · simp [hD]
      have hex_m : ∀ m : ℕ, ∃ idx : ℕ, ‖denseHPt idx - zt ω‖ < 1 / ((m : ℝ) + 1) ∧ mapB_lim ω (denseHPt idx) ≠ 0 := fun m => by
        rw [hzt]
        obtain ⟨y, hyD, hy_d⟩ := Metric.mem_closure_iff.1 hz_cl (1 / ((m : ℝ) + 1)) (by positivity)
        have hopen_u : IsOpen ((H \ Restart.fillH (Restart.prefixSet (A_st h).η s_A (B_st h).η s_B)) ∩ Metric.ball z₀ (1 / ((m : ℝ) + 1))) :=
          hgp.1.isOpen.inter Metric.isOpen_ball
        obtain ⟨idx, hidx⟩ := dense_denseHPt_H.exists_mem_open hopen_u ⟨y, hyD, Metric.mem_ball.2 (by rw [dist_comm]; exact hy_d)⟩
        exact ⟨idx, by simpa [Metric.mem_ball, dist_eq_norm] using hidx.2, (hmapB_ne0 idx).2 hidx.1⟩
      have hseq_lim : Tendsto (fun m => denseHPt (Nat.find (hex_m m))) atTop
          (𝓝[H \ Restart.fillH (Restart.prefixSet (A_st h).η s_A (B_st h).η s_B)] z₀) :=
        tendsto_nhdsWithin_iff.2 ⟨tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun _ => norm_nonneg _)
            (fun m => by simpa [hzt] using (Nat.find_spec (hex_m m)).1.le) tendsto_one_div_add_atTop_nhds_zero_nat),
          Eventually.of_forall fun m => (hmapB_ne0 _).1 (Nat.find_spec (hex_m m)).2⟩
      have hre_lim : Tendsto (fun m => (mapB_lim ω (denseHPt (Nat.find (hex_m m)))).re) atTop (𝓝 u₀) := by
        have h1 := ((Complex.continuous_re.tendsto _).comp (hlim_u.comp hseq_lim))
        simp only [Complex.ofReal_re] at h1
        exact h1.congr fun m => by rw [hmapB_eq _ (denseHPt_mem_H _), if_pos ((hmapB_ne0 _).1 (Nat.find_spec (hex_m m)).2)]
      exact (hre_lim.congr fun m => by simp only [dif_pos (hex_m m)]).limUnder_eq
    have huA_eq : uA_stop ω = match s_p with | .right => uL_of h | .left => uR_of h := by
      have hA_cl : (A_st h).η s_A ∈ closure (H \ Restart.fillH (Restart.prefixSet (A_st h).η s_A (B_st h).η s_B)) := by
        have hclA := hgp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
        have hne_pt : (A_st h).η s_A ∈ H := eta_mem_H_of_pos hgp.2.2.2.2.1 hgp.2.2.2.2.2.1 hgp.2.2.2.2.2.2.1 hgp.2.2.2.2.2.2.2.1
          (hAc h ▸ hAc_h ▸ hc_simp) (hAc h ▸ hAc_h ▸ hc_half) (hAc h ▸ hAc_h ▸ hc_int) hsA
        have hcl_A : (A_st h).η s_A ∈ closure (H \ Restart.fillH (Restart.prefixSet (A_st h).η s_A (B_st h).η s_B)) := by
          -- Every neighborhood of `η s_A = c.run (cl s_A)` contains `c.run t` for `t > cl s_A`, which lies in `H \ B`!
          rw [Metric.mem_closure_iff]; intro ε hε
          have hcl_lt1 := StrongMarkov.cl_lt_one_of_life_top hgp.2.2.2.2.1 hgp.2.2.2.2.2.1 hgp.2.2.2.2.2.2.1 hgp.2.2.2.2.2.2.2.1 s_A
          have hc_at : ContinuousAt (fun t => value (c.run t)) (StrongMarkov.cl (A_st h) s_A) := by
            have hrun := StrongMarkov.run_cl_eq_eta hgp.2.2.2.2.1 hgp.2.2.2.2.2.1 hgp.2.2.2.2.2.2.1 hgp.2.2.2.2.2.2.2.1 s_A
            rw [← hAc h, hAc_h] at hrun
            exact (by rw [hrun]; exact SphereRiemann.continuousAt_value _).comp (N17_2Window.continuous_run c).continuousAt
          have hval0 : value (c.run (StrongMarkov.cl (A_st h) s_A)) = (A_st h).η s_A := by
            have hrun := StrongMarkov.run_cl_eq_eta hgp.2.2.2.2.1 hgp.2.2.2.2.2.1 hgp.2.2.2.2.2.2.1 hgp.2.2.2.2.2.2.2.1 s_A
            rw [← hAc h, hAc_h] at hrun; rw [hrun]; rfl
          obtain ⟨δ, hδ, hδ_sub⟩ := Metric.continuousAt_iff.1 hc_at ε hε
          let t₁ := min ((StrongMarkov.cl (A_st h) s_A + 1) / 2) (StrongMarkov.cl (A_st h) s_A + δ / 2)
          have ht1_gt : StrongMarkov.cl (A_st h) s_A < t₁ := lt_min (by linarith) (by linarith)
          have ht1_lt : t₁ < 1 := (min_le_left _ _).trans_lt (by linarith)
          have hX_sub : value '' (c.run '' Ico t₁ 1) ⊆ H \ Restart.prefixSet (A_st h).η s_A (B_st h).η s_B := by
            rintro _ ⟨_, ⟨t, ht, rfl⟩, rfl⟩
            have ht_oo : t ∈ Ioo (0 : ℝ) 1 := ⟨((StrongMarkov.cl_mem (A_st h) s_A).1.trans_lt ht1_gt).trans_le ht.1, ht.2⟩
            obtain ⟨z, hzH, hze⟩ := hc_int ht_oo
            refine ⟨by rw [hze]; exact hzH, ?_⟩
            rintro (h1 | h2)
            · have htr_A := track_eq_image_run_Icc hgp.2.2.2.2.1 hgp.2.2.2.2.2.1 hgp.2.2.2.2.2.2.1 hgp.2.2.2.2.2.2.2.1
                (hAc h ▸ hAc_h ▸ hc_simp) (hAc h ▸ hAc_h ▸ hc_half) (hAc h ▸ hAc_h ▸ hc_int) s_A
              rw [htr_A, ← hAc h, hAc_h] at h1
              obtain ⟨_, ⟨s', hs', rfl⟩, hs_eq⟩ := h1
              have hfin_s : c.run s' ≠ pole := fun hp => by
                have : s' = 1 := hc_simp.injOn ⟨hs'.1, hs'.2.trans hcl_lt1.le⟩ ⟨zero_le_one, le_rfl⟩ (hp.trans hc_half.2.1.symm)
                linarith [hs'.2]
              have hrun_eq : c.run s' = c.run t := by rw [← N74_1Full.pt_value hfin_s, hs_eq, hze]
              have := hc_simp.injOn ⟨hs'.1, hs'.2.trans hcl_lt1.le⟩ ⟨ht_oo.1.le, ht.2.le⟩ hrun_eq
              linarith [hs'.2, ht.1]
            · have hz_ne0 : z ≠ 0 := fun h0 => by rw [h0] at hzH; simp [H] at hzH
              exact Set.disjoint_left.1 hgp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 ⟨by rw [← hze]; exact h2, by rw [← hze]; exact hz_ne0⟩
                ⟨c.run t, ⟨t, ⟨ht_oo.1.le, ht.2.le⟩, rfl⟩, by rw [hze]; exact OnePoint.coe_ne_infty z, rfl⟩
          have hX_pre : IsPreconnected (value '' (c.run '' Ico t₁ 1)) := by
            have hc_on : ContinuousOn (fun t => value (c.run t)) (Ico t₁ 1) := fun t ht => by
              obtain ⟨z, _, hze⟩ := hc_int ⟨((StrongMarkov.cl_mem (A_st h) s_A).1.trans_lt ht1_gt).trans_le ht.1, ht.2⟩
              exact (by rw [hze]; exact SphereRiemann.continuousAt_value _).comp_continuousWithinAt (N17_2Window.continuous_run c).continuousOn.continuousWithinAt
            simpa only [image_image] using isPreconnected_Ico.image _ hc_on
          have hX_unb : ¬ Bornology.IsBounded (value '' (c.run '' Ico t₁ 1)) := by
            intro hbd; obtain ⟨R, hR⟩ := hbd.subset_closedBall (0 : ℂ)
            have hlim : Tendsto c.run (𝓝[<] (1 : ℝ)) (𝓝 pole) := by
              rw [← hc_half.2.1]; exact (N17_2Window.continuous_run c).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
            have hopen : IsOpen ((OnePoint.coe '' Metric.closedBall (0 : ℂ) R)ᶜ : Set Sph) :=
              (Metric.isCompact_closedBall (0 : ℂ) R |>.image OnePoint.continuous_coe).isClosed.isOpen_compl
            have hmem_p : pole ∈ ((OnePoint.coe '' Metric.closedBall (0 : ℂ) R)ᶜ : Set Sph) := by
              rintro ⟨w, _, hw⟩; exact OnePoint.coe_ne_infty w hw
            obtain ⟨t, ht1, ht2⟩ := ((hlim (hopen.mem_nhds hmem_p)).and (Ioo_mem_nhdsLT ht1_lt)).exists
            obtain ⟨z, _, hze⟩ := hc_int ⟨((StrongMarkov.cl_mem (A_st h) s_A).1.trans_lt ht1_gt).trans ht2.1, ht2.2⟩
            have hz_cb : z ∈ Metric.closedBall (0 : ℂ) R := by
              have := hR ⟨_, ⟨t, ⟨ht2.1.le, ht2.2⟩, rfl⟩, rfl⟩; rwa [hze] at this
            exact ht1 ⟨z, hz_cb, hze.symm⟩
          have hcl_pref : IsClosed (Restart.prefixSet (A_st h).η s_A (B_st h).η s_B) :=
            ((isCompact_Icc.image (N2_5.continuous_eta_of_generated hgp.2.2.2.2.1)).union
              (isCompact_Icc.image (N2_5.continuous_eta_of_generated hgp.2.2.2.2.2.2.2.2.1))).isClosed
          refine ⟨value (c.run t₁), HalfPlaneSep.subset_H_diff_fillH_of_not_isBounded hcl_pref hX_pre hX_unb hX_sub
            ⟨_, ⟨t₁, ⟨le_rfl, ht1_lt⟩, rfl⟩, rfl⟩, ?_⟩
          rw [dist_comm, ← hval0]; exact hδ_sub (by rw [Real.dist_eq, abs_of_pos (sub_pos.2 ht1_gt)]; linarith [min_le_right ((StrongMarkov.cl (A_st h) s_A + 1) / 2) (StrongMarkov.cl (A_st h) s_A + δ / 2)])
        exact hcl_A
      exact huTip_eval (fun _ => (A_st h₀).η s_A) ((A_st h).η s_A) _ hA_same.2.2.symm hA_cl
        hgp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have huB_eq : uB_stop ω = match s_p with | .right => uR_of h | .left => uL_of h := by
      have hB_cl : (B_st h).η s_B ∈ closure (H \ Restart.fillH (Restart.prefixSet (A_st h).η s_A (B_st h).η s_B)) := by
        -- `B_st h` has `η s_B` in `H \ (A_st h).track s_A` (by `hdisj`), and its tail along `B_c h` after `cl (B_st h) s_B`
        -- enters `H \ B` arbitrarily close to `(B_st h).η s_B`!
        rw [Metric.mem_closure_iff]; intro ε hε
        have hB_gen := hgp.2.2.2.2.2.2.2.2.1
        have hB_W := hgp.2.2.2.2.2.2.2.2.2.1
        have hB_W0 := hgp.2.2.2.2.2.2.2.2.2.2.1
        have hB_life := hgp.2.2.2.2.2.2.2.2.2.2.2.1
        have hB_simp := hgp.2.2.2.2.2.2.2.2.2.2.2.2.1
        have hB_half := hgp.2.2.2.2.2.2.2.2.2.2.2.2.2.1
        have hB_int := hgp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
        have hcl_lt1 := StrongMarkov.cl_lt_one_of_life_top hB_gen hB_W hB_W0 hB_life s_B
        -- Since `(B_st h).η s_B ∈ H` is off the compact set `(A_st h).track s_A`, a small ball around `(B_st h).η s_B` misses `(A_st h).track s_A`,
        -- and on `H \ B` the open set `ball ((B_st h).η s_B) ε` meets `H \ B` since `(B_st h).η s_B` is on the frontier of `H \ B`!
        have htip_H : (B_st h).η s_B ∈ H := eta_mem_H_of_pos hB_gen hB_W hB_W0 hB_life (hBc h ▸ hB_simp) (hBc h ▸ hB_half) (hBc h ▸ hB_int) hsB
        have htip_notA : (B_st h).η s_B ∉ (A_st h).track s_A := fun hA' =>
          Set.disjoint_left.1 hgp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 ⟨htip_H, hA'⟩ ⟨htip_H, ⟨s_B, ⟨zero_le, le_rfl⟩, rfl⟩⟩
        obtain ⟨ρ, hρ, hρ_disj⟩ := Metric.isOpen_iff.1 (N1_1.isOpen_H.sdiff (isCompact_Icc.image (N2_5.continuous_eta_of_generated hgp.2.2.2.2.1)).isClosed)
          ((B_st h).η s_B) ⟨htip_H, htip_notA⟩
        have hne_B : ((B_st h).η s_B) ∈ closure (H \ Restart.fillH (Restart.prefixSet (A_st h).η s_A (B_st h).η s_B)) := by
          -- Directly from `Tendsto (mapOut B) (𝓝[H \ B] ((B_st h).η s_B)) (𝓝 _)`? Wait: if `𝓝[H \ B] z = ⊥` that would be vacuous!
          -- Instead, prove directly: `(B_st h).η s_B` is in `frontier (H \ B)` via `twoSlit_order_and_zero_winding_of_pasted`!
          have hdisj_AB : Disjoint ((B_st h).track s_B \ {0}) (A_c h).finiteTrace := hAc_h ▸ hgp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
          have hdisj_H := hgp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
          obtain ⟨δ', hδ', hsub_B⟩ : ∃ δ' > 0, Metric.ball ((B_st h).η s_B) δ' ∩ (H \ Restart.fillH (Restart.prefixSet (A_st h).η s_A (B_st h).η s_B)) |>.Nonempty := by
            -- By `exists_singleSlit_retChart`, `(B_st h).η s_B` is the tip of `fillH ((B_st h).track s_B)`, so points of `H \ fillH (B.track s_B)`
            -- lie arbitrarily close to `(B_st h).η s_B` and inside `ball ((B_st h).η s_B) ρ`, where `fillH (A ∪ B)` cannot swallow the tip
            -- because `A.track s_A ∪ B.track s_B` is a union of two simple slits disjoint in `H`!
            have hB_hull := N29_3.isHPHull hB_gen.1.1 (by have := hB_gen.1.2.1; rwa [hB_W0] at this) s_B
            have hB_in_AB : Restart.fillH ((B_st h).track s_B) ⊆ Restart.fillH (Restart.prefixSet (A_st h).η s_A (B_st h).η s_B) :=
              Restart.fillH_mono (fun _ hz => Or.inr hz)
            have hE_hull := ConformalImage.isHPHull_image_diff hB_hull hgp.1 hB_in_AB
            obtain ⟨w_b, ψ_b, hψb_c, hψb_bij, hg_ψb, hψb_tip, _⟩ :=
              exists_singleSlit_retChart hsB hB_gen hB_W hB_W0 hB_life (hBc h ▸ hB_simp) (hBc h ▸ hB_half) (hBc h ▸ hB_int)
            have hwb_not : (w_b : ℂ) ∉ closure (ConformalImage.mapOut (Restart.fillH ((B_st h).track s_B)) ''
                (Restart.fillH (Restart.prefixSet (A_st h).η s_A (B_st h).η s_B) \ Restart.fillH ((B_st h).track s_B))) :=
              tip_not_mem_closure_other_hull_image hsB hgp.1 (fillH_prefixSet_comm (A_st h).η (B_st h).η s_A s_B)
                hB_gen hB_W hB_W0 hB_life (hBc h ▸ hB_simp) (hBc h ▸ hB_half) (hBc h ▸ hB_int)
                hgp.2.2.2.2.1 hdisj_H.symm hψb_c hψb_bij hg_ψb hψb_tip
            obtain ⟨r_b, hr_b, hrb_disj⟩ := Metric.isOpen_iff.1 isClosed_closure.isOpen_compl (w_b : ℂ) hwb_not
            obtain ⟨r_c, hr_c, hrc_sub⟩ := Metric.continuousWithinAt_iff.1 (hψb_c (w_b : ℂ) (by simp [Hbar])) (min ε ρ) (lt_min hε hρ)
            let y_b : ℂ := (w_b : ℂ) + ((min (r_b / 2) (r_c / 2) : ℝ) : ℂ) * Complex.I
            have hy_H : y_b ∈ H := by change 0 < _; simp; exact lt_min (half_pos hr_b) (half_pos hr_c)
            have hy_notE : y_b ∉ ConformalImage.mapOut (Restart.fillH ((B_st h).track s_B)) ''
                (Restart.fillH (Restart.prefixSet (A_st h).η s_A (B_st h).η s_B) \ Restart.fillH ((B_st h).track s_B)) := fun hmem =>
              hrb_disj (by rw [Metric.mem_ball, dist_eq_norm, show y_b - (w_b : ℂ) = ((min (r_b / 2) (r_c / 2) : ℝ) : ℂ) * Complex.I by ring,
                norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_of_nonneg (le_min (half_pos hr_b).le (half_pos hr_c).le)]
                exact (min_le_left _ _).trans_lt (half_lt_self hr_b)) (subset_closure hmem)
            have hψy_D : ψ_b y_b ∈ H \ Restart.fillH (Restart.prefixSet (A_st h).η s_A (B_st h).η s_B) :=
              ⟨(hψb_bij.mapsTo hy_H).1, fun hm => hy_notE ⟨ψ_b y_b, ⟨hm, (hψb_bij.mapsTo hy_H).2⟩, hg_ψb y_b hy_H⟩⟩
            have hψy_d : dist (ψ_b y_b) ((B_st h).η s_B) < min ε ρ := by
              rw [← hψb_tip]; exact hrc_sub (H_subset_Hbar hy_H) (by
                rw [dist_eq_norm, show y_b - (w_b : ℂ) = ((min (r_b / 2) (r_c / 2) : ℝ) : ℂ) * Complex.I by ring,
                  norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_of_nonneg (le_min (half_pos hr_b).le (half_pos hr_c).le)]
                exact (min_le_right _ _).trans_lt (half_lt_self hr_c))
            exact ⟨ε, hε, ψ_b y_b, Metric.mem_ball.2 (hψy_d.trans_le (min_le_left _ _)), hψy_D⟩
          exact hsub_B.imp fun y hy => ⟨hy.2, by simpa [Metric.mem_ball, dist_comm] using hy.1⟩
        exact Metric.mem_closure_iff.1 hne_B ε hε
      exact huTip_eval zTipR ((B_st h).η s_B) _ hzTipR_eq hB_cl hgp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
    have huLR_eq : uL_stop ω = uL_of h ∧ uR_stop ω = uR_of h := by
      cases s_p <;> simp only [uL_stop, uR_stop] <;> exact ⟨huB_eq, huA_eq⟩ <|> exact ⟨huA_eq, huB_eq⟩
    -- Step A2: `g_stop ω t = (f₀ h)⁻¹ (value (c.run t))` on `Ico r 1`!
    have hg_eq_inv : ∀ t ∈ Ico r 1, value (c.run t) ∈ H \ Restart.fillH (Restart.prefixSet (A_st h).η s_A (B_st h).η s_B) ∧
        g_stop ω t = Function.invFunOn (f₀ h) H (value (c.run t)) := fun t ht => by
      have ht_oo : t ∈ Ioo (0 : ℝ) 1 := ⟨(StrongMarkov.cl_mem (A_st h₀) s_A).1.trans_lt (hr0.trans_le ht.1), ht.2⟩
      obtain ⟨z_t, hzt_H, hzt_eq⟩ := hc_int ht_oo
      have hzt_notB : value (c.run t) ∉ Restart.fillH (Restart.prefixSet (A_st h).η s_A (B_st h).η s_B) := by
        have hcl_lt1 := StrongMarkov.cl_lt_one_of_life_top hgp.2.2.2.2.1 hgp.2.2.2.2.2.1 hgp.2.2.2.2.2.2.1 hgp.2.2.2.2.2.2.2.1 s_A
        have ht_gt_cl : StrongMarkov.cl (A_st h) s_A < t := by rw [hA_same.1]; exact hr0.trans_le ht.1
        have hX_sub : value '' (c.run '' Ico t 1) ⊆ H \ Restart.prefixSet (A_st h).η s_A (B_st h).η s_B := by
          rintro _ ⟨_, ⟨s', hs', rfl⟩, rfl⟩
          have hs_oo : s' ∈ Ioo (0 : ℝ) 1 := ⟨ht_oo.1.trans_le hs'.1, hs'.2⟩
          obtain ⟨z, hzH, hze⟩ := hc_int hs_oo
          refine ⟨by rw [hze]; exact hzH, ?_⟩
          rintro (h1 | h2)
          · have htr_A := track_eq_image_run_Icc hgp.2.2.2.2.1 hgp.2.2.2.2.2.1 hgp.2.2.2.2.2.2.1 hgp.2.2.2.2.2.2.2.1
              (hAc h ▸ hAc_h ▸ hc_simp) (hAc h ▸ hAc_h ▸ hc_half) (hAc h ▸ hAc_h ▸ hc_int) s_A
            rw [htr_A, ← hAc h, hAc_h] at h1
            obtain ⟨_, ⟨u', hu', rfl⟩, hu_eq⟩ := h1
            have hfin_u : c.run u' ≠ pole := fun hp => by
              have : u' = 1 := hc_simp.injOn ⟨hu'.1, hu'.2.trans hcl_lt1.le⟩ ⟨zero_le_one, le_rfl⟩ (hp.trans hc_half.2.1.symm)
              linarith [hu'.2]
            have hrun_eq : c.run u' = c.run s' := by rw [← N74_1Full.pt_value hfin_u, hu_eq, hze]
            have := hc_simp.injOn ⟨hu'.1, hu'.2.trans hcl_lt1.le⟩ ⟨hs_oo.1.le, hs'.2.le⟩ hrun_eq
            linarith [hu'.2, hs'.1]
          · have hz_ne0 : z ≠ 0 := fun h0 => by rw [h0] at hzH; simp [H] at hzH
            exact Set.disjoint_left.1 hgp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 ⟨by rw [← hze]; exact h2, by rw [← hze]; exact hz_ne0⟩
              ⟨c.run s', ⟨s', ⟨hs_oo.1.le, hs'.2.le⟩, rfl⟩, by rw [hze]; exact OnePoint.coe_ne_infty z, rfl⟩
        have hX_pre : IsPreconnected (value '' (c.run '' Ico t 1)) := by
          have hc_on : ContinuousOn (fun s' => value (c.run s')) (Ico t 1) := fun s' hs' => by
            obtain ⟨z, _, hze⟩ := hc_int ⟨ht_oo.1.trans_le hs'.1, hs'.2⟩
            exact (by rw [hze]; exact SphereRiemann.continuousAt_value _).comp_continuousWithinAt (N17_2Window.continuous_run c).continuousOn.continuousWithinAt
          simpa only [image_image] using isPreconnected_Ico.image _ hc_on
        have hX_unb : ¬ Bornology.IsBounded (value '' (c.run '' Ico t 1)) := by
          intro hbd; obtain ⟨R, hR⟩ := hbd.subset_closedBall (0 : ℂ)
          have hlim : Tendsto c.run (𝓝[<] (1 : ℝ)) (𝓝 pole) := by
            rw [← hc_half.2.1]; exact (N17_2Window.continuous_run c).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
          have hopen : IsOpen ((OnePoint.coe '' Metric.closedBall (0 : ℂ) R)ᶜ : Set Sph) :=
            (Metric.isCompact_closedBall (0 : ℂ) R |>.image OnePoint.continuous_coe).isClosed.isOpen_compl
          have hmem_p : pole ∈ ((OnePoint.coe '' Metric.closedBall (0 : ℂ) R)ᶜ : Set Sph) := by
            rintro ⟨w, _, hw⟩; exact OnePoint.coe_ne_infty w hw
          obtain ⟨s', hs1, hs2⟩ := ((hlim (hopen.mem_nhds hmem_p)).and (Ioo_mem_nhdsLT ht.2)).exists
          obtain ⟨z, _, hze⟩ := hc_int ⟨ht_oo.1.trans hs2.1, hs2.2⟩
          have hz_cb : z ∈ Metric.closedBall (0 : ℂ) R := by
            have := hR ⟨_, ⟨s', ⟨hs2.1.le, hs2.2⟩, rfl⟩, rfl⟩; rwa [hze] at this
          exact hs1 ⟨z, hz_cb, hze.symm⟩
        have hcl_pref : IsClosed (Restart.prefixSet (A_st h).η s_A (B_st h).η s_B) :=
          ((isCompact_Icc.image (N2_5.continuous_eta_of_generated hgp.2.2.2.2.1)).union
            (isCompact_Icc.image (N2_5.continuous_eta_of_generated hgp.2.2.2.2.2.2.2.2.1))).isClosed
        exact (HalfPlaneSep.subset_H_diff_fillH_of_not_isBounded hcl_pref hX_pre hX_unb hX_sub
          ⟨_, ⟨t, ⟨le_rfl, ht.2⟩, rfl⟩, rfl⟩).2
      have ht_D : value (c.run t) ∈ H \ Restart.fillH (Restart.prefixSet (A_st h).η s_A (B_st h).η s_B) :=
        ⟨by rw [hzt_eq]; exact hzt_H, hzt_notB⟩
      refine ⟨ht_D, ?_⟩
      obtain ⟨w_t, hw_H, hfw_eq⟩ := hgp.2.2.2.1.surjOn ht_D
      have hinv_eq : Function.invFunOn (f₀ h) H (value (c.run t)) = w_t := by
        rw [← hfw_eq]; exact hgp.2.2.2.1.injOn.leftInvOn_invFunOn hw_H
      rw [hinv_eq]
      have hmo := hgp.2.2.1 w_t hw_H
      have hu_lt := hgp.2.1
      have hne_u : uR_of h - uL_of h ≠ 0 := (sub_pos.2 hu_lt).ne'
      have hne_x : e.select g.x g.y - e.select g.y g.x ≠ 0 := (sub_pos.2 hxmin).ne'
      have haff_inv : (((e.select g.x g.y - e.select g.y g.x) / (uR_of h - uL_of h) : ℝ) : ℂ) *
          (ConformalImage.mapOut (Restart.fillH (Restart.prefixSet (A_st h).η s_A (B_st h).η s_B)) (f₀ h w_t) - (uL_of h : ℂ)) +
          (e.select g.y g.x : ℂ) = w_t := by
        rw [hmo]; push_cast; field_simp [hne_u, hne_x]; ring
      simp only [g_stop, huLR_eq.1, huLR_eq.2, dif_pos (show t ∈ Ico r 1 ∧ uL_of h < uR_of h from ⟨ht, hu_lt⟩),
        hmapB_eq (value (c.run t)) ht_D.1, if_pos ht_D, ← hfw_eq]
      exact haff_inv
    -- Step B: `u_hit_rat ω = u` because `g_stop ω` is continuous on `Ico r 1`, hits `K_n` at `u`, and avoids `K_n` on `Ico r u`!
    have huhit_eq : u_hit_rat ω = u := by
      have hg_cont : ContinuousOn (g_stop ω) (Ico r 1) := by
        -- `g_stop ω t = invFunOn (f₀ h) H (value (c.run t))`, continuous since `f₀ h` is a homeomorphism `H ≃ H \ B h`!
        have hopen_HB : IsOpen (H \ Restart.fillH (Restart.prefixSet (A_st h).η s_A (B_st h).η s_B)) :=
          N1_1.isOpen_H.sdiff hgp.1.isClosed
        have hinv_c : ContinuousOn (Function.invFunOn (f₀ h) H) (H \ Restart.fillH (Restart.prefixSet (A_st h).η s_A (B_st h).η s_B)) := by
          -- Inverse of the affine-composed `mapOut B` on `H \ B`!
          have hmo_c := (ConformalImage.isMapOut_mapOut hgp.1).1.1.continuousOn
          have hu_lt := hgp.2.1
          have hne_u : uR_of h - uL_of h ≠ 0 := (sub_pos.2 hu_lt).ne'
          have hne_x : e.select g.x g.y - e.select g.y g.x ≠ 0 := (sub_pos.2 hxmin).ne'
          refine (((continuousOn_const.mul (hmo_c.sub continuousOn_const)).add continuousOn_const).congr fun z hz => ?_)
          obtain ⟨w, hwH, rfl⟩ := hgp.2.2.2.1.surjOn hz
          rw [hgp.2.2.2.1.injOn.leftInvOn_invFunOn hwH, hgp.2.2.1 w hwH]
          push_cast; field_simp [hne_u, hne_x]; ring
        have hc_cont : ContinuousOn (fun t => value (c.run t)) (Ico r 1) := fun t ht => by
          have ht_oo : t ∈ Ioo (0 : ℝ) 1 := ⟨(StrongMarkov.cl_mem (A_st h₀) s_A).1.trans_lt (hr0.trans_le ht.1), ht.2⟩
          obtain ⟨z_t, _, hzt_eq⟩ := hc_int ht_oo
          have hcv : ContinuousAt value (c.run t) := by rw [hzt_eq]; exact SphereRiemann.continuousAt_value _
          exact hcv.comp_continuousWithinAt (N17_2Window.continuous_run c).continuousOn.continuousWithinAt
        exact (hinv_c.comp hc_cont (fun t ht => (hg_eq_inv t ht).1)).congr fun t ht => (hg_eq_inv t ht).2
      have hgu_K : g_stop ω u ∈ K_n := by
        obtain ⟨z_k, ⟨hzk_K, hzk_H⟩, hzk_eq⟩ := hu_in
        rw [(hg_eq_inv u ⟨hu.1.le, hu.2⟩).2, ← hzk_eq, hgp.2.2.2.1.injOn.leftInvOn_invFunOn hzk_H]; exact hzk_K
      have hKne : K_n.Nonempty := ⟨g_stop ω u, hgu_K⟩
      refine le_antisymm ?_ (le_csInf (insert_nonempty _ _) ?_)
      · -- For every rational `q_b ∈ (u, 1)`, `u` itself witnesses `infDist (g_stop ω q) K_n < 1/(j+1)` for `q` near `u`!
        by_contra hgt; push_neg at hgt
        obtain ⟨q_b, hqb1, hqb2⟩ := exists_rat_btwn (show u < min 1 (u_hit_rat ω) from lt_min hu.2 hgt)
        have hqb_mem : (q_b : ℝ) ∈ {b : ℝ | ∃ q' : ℚ, r < (q' : ℝ) ∧ (q' : ℝ) = b ∧ b < 1 ∧
            ∀ j : ℕ, ∃ q : ℚ, r ≤ (q : ℝ) ∧ (q : ℝ) ≤ b ∧ Metric.infDist (g_stop ω q) K_n < 1 / ((j : ℝ) + 1)} := by
          refine ⟨q_b, hu.1.trans hqb1, rfl, hqb2.trans_le (min_le_left _ _), fun j => ?_⟩
          have hcont_u : ContinuousWithinAt (fun t => Metric.infDist (g_stop ω t) K_n) (Icc r (q_b : ℝ)) u :=
            (Metric.continuous_infDist_pt K_n).continuousAt.comp_continuousWithinAt
              (hg_cont.mono (fun t ht => ⟨ht.1, ht.2.trans_lt (hqb2.trans_le (min_le_left _ _))⟩) u ⟨hu.1.le, hqb1.le⟩)
          obtain ⟨δ, hδ, hδ_sub⟩ := Metric.continuousWithinAt_iff.1 hcont_u (1 / ((j : ℝ) + 1)) (by positivity)
          obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show max r (u - δ / 2) < min (q_b : ℝ) (u + δ / 2) from
            lt_min (max_lt (hu.1.trans hqb1) (by linarith)) (max_lt (by linarith [hu.1]) (by linarith)))
          have hq_icc : (q : ℝ) ∈ Icc r (q_b : ℝ) := ⟨(le_max_left _ _).trans hq1.le, hq2.le.trans (min_le_left _ _)⟩
          refine ⟨q, hq_icc.1, hq_icc.2, ?_⟩
          have hd := hδ_sub hq_icc (by rw [Real.dist_eq, abs_lt]; exact ⟨by linarith [le_max_right r (u - δ / 2)], by linarith [min_le_right (q_b : ℝ) (u + δ / 2)]⟩)
          rw [Metric.infDist_zero_of_mem hgu_K, Real.dist_eq, sub_zero, abs_of_nonneg Metric.infDist_nonneg] at hd; exact hd
        have hle := csInf_le ⟨r, fun b hb => by rcases hb with rfl | ⟨q', hq', rfl, _, _⟩; exact hr1.le; exact hq'.le⟩ (mem_insert_of_mem _ hqb_mem)
        linarith [hqb2.trans_le (min_le_right _ _)]
      · rintro b (rfl | ⟨q_b, hqb_r, rfl, hqb_1, hall⟩)
        · exact hu.2.le
        · by_contra hlt; push_neg at hlt
          have hseq : ∀ j : ℕ, ∃ q : ℚ, (q : ℝ) ∈ Icc r (q_b : ℝ) ∧ Metric.infDist (g_stop ω q) K_n < 1 / ((j : ℝ) + 1) := fun j => by
            obtain ⟨q, h1, h2, hd⟩ := hall j; exact ⟨q, ⟨h1, h2⟩, hd⟩
          choose q_j hqj_in hqj_d using hseq
          obtain ⟨t₀, ht₀_in, φ, hφ_mono, hφ_lim⟩ := isCompact_Icc.tendsto_subseq (fun j => hqj_in j)
          have hlim_d : Tendsto (fun j => Metric.infDist (g_stop ω (q_j (φ j))) K_n) atTop (𝓝 (Metric.infDist (g_stop ω t₀) K_n)) :=
            ((Metric.continuous_infDist_pt K_n).continuousAt.comp_continuousWithinAt
              (hg_cont.mono (fun t ht => ⟨ht.1, ht.2.trans_lt hqb_1⟩) t₀ ht₀_in)).tendsto.comp
              (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hφ_lim (Eventually.of_forall fun j => hqj_in (φ j)))
          have hlim_0 : Tendsto (fun j => Metric.infDist (g_stop ω (q_j (φ j))) K_n) atTop (𝓝 0) :=
            squeeze_zero (fun _ => Metric.infDist_nonneg) (fun j => (hqj_d (φ j)).le.trans
              (one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right (hφ_mono.id_le j) 1)))
              tendsto_one_div_add_atTop_nhds_zero_nat
          have ht₀_K : g_stop ω t₀ ∈ K_n := (hKn_c.mem_iff_infDist_zero hKne).2 (tendsto_nhds_unique hlim_d hlim_0)
          have ht₀_ico : t₀ ∈ Ico r u := ⟨ht₀_in.1, ht₀_in.2.trans_lt hlt⟩
          have ht₀_inv := hg_eq_inv t₀ ⟨ht₀_in.1, ht₀_in.2.trans_lt hqb_1⟩
          obtain ⟨w₀, hw₀_H, hw₀_eq⟩ := hgp.2.2.2.1.surjOn ht₀_inv.1
          have hg0_eq : g_stop ω t₀ = w₀ := ht₀_inv.2.trans (by rw [← hw₀_eq]; exact hgp.2.2.2.1.injOn.leftInvOn_invFunOn hw₀_H)
          exact hpre_out t₀ ht₀_ico ⟨w₀, ⟨hg0_eq ▸ ht₀_K, hw₀_H⟩, hw₀_eq⟩
    -- Step C: `z_p ω = z_v`, and `x_post ω` is the nonzero real `fwdMap (Q_c ω) sq`-image of `z_v` in `((Q_c ω).liftedFuture sq).trace`!
    have hzp_eq : z_p ω = z_v := by
      rw [show z_p ω = (value (Function.invFunOn p_c.chart (closure half) (c.run u))).re by simp [z_p, huhit_eq]]
      rw [← hzv_eq, hp_c.2.2.2.2.1.1.1.1.leftInvOn_invFunOn (N1_1.pt_mem_cl (by simp [Hbar]))]
      simp [realPt]
    have hKstop_eq : η_stop ω '' Icc 0 sq = (Q_c ω).track sq := by
      ext z; simp only [Stage.track, mem_image]
      exact ⟨fun ⟨t, ht, h⟩ => ⟨t, ht, by rwa [hη_stop_eq t, min_eq_left ht.2] at h⟩,
        fun ⟨t, ht, h⟩ => ⟨t, ht, by rwa [hη_stop_eq t, min_eq_left ht.2]⟩⟩
    have hWstop_sq : W_stop ω sq = (Q_c ω).W sq := by
      simp only [W_stop, N4_1Rec.killAt, min_self, if_pos hsq_lt_ζ]
      exact (hgd.2.2 sq hsq_lt_ζ).1.symm
    have hAQ : ConformalImage.IsHPHull (Restart.fillH ((Q_c ω).track sq)) :=
      N29_3.isHPHull hQ_gen.1.1 (by have := hQ_gen.1.2.1; rwa [hQ_W0] at this) sq
    have hlf_eq : (Q_c ω).liftedFuture sq = b_Q.path :=
      N4_6Lifted.liftedFuture_eq hQ_gen hbQ_gen hQ_W hbQ_W hQ_W0 hbQ_W0 hsq (hlife_Q ▸ ENNReal.coe_lt_top) hbQ_life hbQ_sh
    have hbQ_life_top : b_Q.life = ⊤ := by rw [hbQ_life, hlife_Q]; exact ENNReal.top_sub_coe
    let s_v : ℝ≥0 := t_v - sq
    have hsv_eq : sq + s_v = t_v := add_tsub_cancel_of_le htv_gt.le
    have htip_bQ : (Q_c ω).zipChart sq (pt (b_Q.η s_v)) = pt (z_v : ℂ) := by
      have h1 := N4_6PathTip.tip_eq_before hQ_gen hbQ_gen hQ_W hbQ_W hQ_W0 hbQ_W0 hsq hbQ_life hbQ_sh
        (s := s_v) (hbQ_life_top ▸ ENNReal.coe_lt_top)
      rwa [hsv_eq, hη_zv] at h1
    have htip_bQ_0 : (Q_c ω).zipChart sq (pt (0 : ℂ)) = pt ((Q_c ω).η sq) := by
      have h0b : b_Q.η 0 = 0 := by have := hbQ_gen.1.2.1; rwa [hbQ_W0] at this
      have h1 := N4_6PathTip.tip_eq_before hQ_gen hbQ_gen hQ_W hbQ_W hQ_W0 hbQ_W0 hsq hbQ_life hbQ_sh
        (s := 0) (hbQ_life_top ▸ ENNReal.coe_lt_top)
      rwa [h0b, add_zero] at h1
    obtain ⟨r_g, V_g, γ_g, hrg, hVg, hVg0, hγg, hVEg, hγEg⟩ :=
      N4_6Zip.exists_global_prefix hQ_gen hQ_W hQ_W0 (hlife_Q ▸ ENNReal.coe_lt_top (a := sq))
    have hZ_g := N4_6Zip.zipChart_of_global hsq hγg hVg hVg0 hrg hVEg
    have hfh_Q : QuantumZipper.fwdHull V_g sq = Restart.fillH ((Q_c ω).track sq) := by
      have h1 := fwdHull_eq_fillH_alive hQ_gen (hlife_Q ▸ ENNReal.coe_lt_top) (s := sq)
      rw [← h1]
      exact fwdHull_eq_of_eqOn sq.coe_nonneg hrg hVEg
    have hbQ_im0 : (b_Q.η s_v).im = 0 := by
      have hge := hbQ_gen.2.1 s_v (by simp [hbQ_life_top])
      refine le_antisymm ?_ hge
      by_contra hpos; push_neg at hpos
      have hH_b : b_Q.η s_v ∈ H := hpos
      have h1 := htip_bQ
      rw [hZ_g.2 (N1_1.pt_mem_cl hge), N6_3Inv.uzChart_pt hVg hVg0 sq.coe_nonneg hH_b] at h1
      have h2 := OnePoint.coe_injective h1
      have hH_z : (z_v : ℂ) ∈ H := h2 ▸ QuantumZipper.fwdMapInv_mem_H hVg sq.coe_nonneg hH_b
      simp [H] at hH_z
    let x_v : ℝ := (b_Q.η s_v).re
    have hbv_eq : b_Q.η s_v = (x_v : ℂ) := Complex.ext rfl (by simp [hbQ_im0])
    have hxv_ne0 : x_v ≠ 0 := fun h0 => by
      have h1 : pt ((Q_c ω).η sq) = pt (z_v : ℂ) := by
        rw [← htip_bQ_0, ← htip_bQ, hbv_eq, h0]; simp
      exact htv_gt.ne (eta_inj_of_simple_stage hQ_gen hQ_W hQ_W0 hlife_Q hbr_simp
        ((OnePoint.coe_injective h1).trans hη_zv.symm))
    -- Show `ball (z_v : ℂ) δ_z ∩ H ⊆ H \ fillH ((Q_c ω).track sq)` and `x_post ω = x_v`!
    have hzv_not_tr : (z_v : ℂ) ∉ (Q_c ω).track sq := by
      rintro ⟨q, hq, hqe⟩
      exact (hq.2.trans_lt htv_gt).ne (eta_inj_of_simple_stage hQ_gen hQ_W hQ_W0 hlife_Q hbr_simp (hqe.trans hη_zv.symm))
    obtain ⟨δ_z, hδz, hδz_disj⟩ := Metric.isOpen_iff.1 (isCompact_Icc.image (N2_5.continuous_eta_of_generated hQ_gen)).isClosed.isOpen_compl
      (z_v : ℂ) hzv_not_tr
    have hball_sub_D : Metric.ball (z_v : ℂ) δ_z ∩ H ⊆ H \ Restart.fillH ((Q_c ω).track sq) := by
      -- Since `zipChart sq` is continuous at `pt (x_v : ℂ)` with value `pt (z_v : ℂ)` and maps `half` into `pt '' (H \ AQ)`,
      -- `ball (z_v : ℂ) δ_z ∩ H` meets the connected open domain `H \ AQ`!
      have hopen_b : IsOpen (OnePoint.coe '' Metric.ball (z_v : ℂ) δ_z : Set Sph) :=
        OnePoint.isOpenMap_coe _ Metric.isOpen_ball
      have hmem_zv : pt (z_v : ℂ) ∈ (OnePoint.coe '' Metric.ball (z_v : ℂ) δ_z : Set Sph) :=
        ⟨(z_v : ℂ), Metric.mem_ball_self hδz, rfl⟩
      have hcont_at : ContinuousWithinAt ((Q_c ω).zipChart sq) (closure half) (pt (x_v : ℂ)) :=
        hZ_g.1 (pt (x_v : ℂ)) (N1_1.pt_mem_cl (by simp [Hbar]))
      rw [← hbv_eq, htip_bQ] at hcont_at
      obtain ⟨U, hUo, hxU, hU_sub⟩ := mem_nhdsWithin.1 (hcont_at (hopen_b.mem_nhds hmem_zv))
      have hU_c : ∃ r_u > 0, Metric.ball (x_v : ℂ) r_u ⊆ OnePoint.coe ⁻¹' U :=
        Metric.isOpen_iff.1 (hUo.preimage OnePoint.continuous_coe) (x_v : ℂ) hxU
      obtain ⟨r_u, hru, hru_sub⟩ := hU_c
      let w_u : ℂ := (x_v : ℂ) + ((r_u / 2 : ℝ) : ℂ) * Complex.I
      have hwu_H : w_u ∈ H := by change 0 < _; simp; exact half_pos hru
      have hwu_U : pt w_u ∈ U := hru_sub (by
        rw [Metric.mem_ball, dist_eq_norm, show w_u - (x_v : ℂ) = ((r_u / 2 : ℝ) : ℂ) * Complex.I by ring,
          norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_of_nonneg (half_pos hru).le]
        exact half_lt_self hru)
      have hZ_wu := hU_sub ⟨hwu_U, N1_1.pt_mem_cl (H_subset_Hbar hwu_H)⟩
      rw [hZ_g.2 (N1_1.pt_mem_cl (H_subset_Hbar hwu_H)), N6_3Inv.uzChart_pt hVg hVg0 sq.coe_nonneg hwu_H] at hZ_wu
      obtain ⟨y₀, hy₀_b, hy₀_eq⟩ := hZ_wu
      have hy₀_D : y₀ ∈ H \ Restart.fillH ((Q_c ω).track sq) := by
        rw [← OnePoint.coe_injective hy₀_eq, ← hfh_Q]
        exact ⟨QuantumZipper.fwdMapInv_mem_H hVg sq.coe_nonneg hwu_H,
          QuantumZipper.fwdMapInv_notMem_fwdHull hVg sq.coe_nonneg hwu_H⟩
      -- Connected `ball z_v δ_z ∩ H` is disjoint from `(Q_c ω).track sq` and meets the unbounded component `H \ fillH`!
      have hconn_b : IsPreconnected (Metric.ball (z_v : ℂ) δ_z ∩ H) :=
        ((convex_ball (z_v : ℂ) δ_z).inter (convex_halfSpace_im_gt 0)).isPreconnected
      have hsub_tr : Metric.ball (z_v : ℂ) δ_z ∩ H ⊆ H \ (Q_c ω).track sq := fun w ⟨hwb, hwH⟩ => ⟨hwH, hδz_disj hwb⟩
      have hcl_tr := (isCompact_Icc.image (N2_5.continuous_eta_of_generated hQ_gen)).isClosed
      intro w hw
      have hcc := hconn_b.subset_connectedComponentIn ⟨hy₀_b, hy₀_D.1⟩ hsub_tr hw
      exact (HalfPlaneSep.mem_H_diff_fillH_of_isClosed hcl_tr).2 ⟨hsub_tr hw, fun hbd =>
        ((HalfPlaneSep.mem_H_diff_fillH_of_isClosed hcl_tr).1 hy₀_D).2 (by
          rwa [connectedComponentIn_eq hcc])⟩
    -- Schwarz reflection of `mapOut A_Q - Q.W sq` across `Ioo (z_v - δ_z) (z_v + δ_z)` gives limit `x_v` at `z_v`!
    have hmoA := (ConformalImage.isMapOut_mapOut hAQ).1
    have hτA_im0 : ∀ t ∈ Ioo (z_v - δ_z) (z_v + δ_z),
        Tendsto (fun z => (ConformalImage.mapOut (Restart.fillH ((Q_c ω).track sq)) z - ((Q_c ω).W sq : ℂ)).im) (𝓝[H] (t : ℂ)) (𝓝 0) := fun t ht => by
      have htb : (t : ℂ) ∈ Metric.ball (z_v : ℂ) δ_z := by
        rw [Metric.mem_ball, dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_lt]; exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
      have hlim_D : Tendsto id (𝓝[H] (t : ℂ)) (𝓝[H \ Restart.fillH ((Q_c ω).track sq)] (t : ℂ)) :=
        tendsto_nhdsWithin_iff.2 ⟨tendsto_id.mono_left nhdsWithin_le_nhds,
          Filter.eventually_of_mem (inter_mem (nhdsWithin_le_nhds (Metric.isOpen_ball.mem_nhds htb)) self_mem_nhdsWithin)
            fun z hz => hball_sub_D hz⟩
      simpa using (tendsto_im_mapOut_zero_of_notMem_domain hAQ (fun h' => by have := h'.1; simp [H] at this)).comp hlim_D
    obtain ⟨τ_A, hτA_d, hτA_i, hτA_eq, hτA_real, _, _⟩ :=
      exists_schwarz_inj_extension_of_im_zero hδz (hmoA.1.sub (differentiableOn_const _) |>.mono hball_sub_D)
        (fun z₁ hz₁ z₂ hz₂ hEq => hmoA.2.injOn (hball_sub_D hz₁) (hball_sub_D hz₂) (sub_left_inj.1 hEq))
        (fun z hz => Restart.sub_ofReal_mem_H (hmoA.2.mapsTo (hball_sub_D hz)) _) hτA_im0
    have hτA_zv : τ_A (z_v : ℂ) = (x_v : ℂ) := by
      -- Since `w_k := x_v + i / (k+1) → x_v`, `z_k := fwdMapInv V_g sq w_k ∈ ball z_v δ_z ∩ H` satisfies `z_k → z_v`
      -- and `τ_A z_k = mapOut A_Q z_k - Q.W sq = w_k → x_v`, so `τ_A z_v = x_v`!
      have hcont_Z : ContinuousWithinAt ((Q_c ω).zipChart sq) (closure half) (pt (x_v : ℂ)) :=
        hZ_g.1 (pt (x_v : ℂ)) (N1_1.pt_mem_cl (by simp [Hbar]))
      rw [← hbv_eq, htip_bQ] at hcont_Z
      let w_k : ℕ → ℂ := fun k_n => (x_v : ℂ) + (1 / ((k_n : ℝ) + 1) : ℂ) * Complex.I
      have hwk_H : ∀ k_n, w_k k_n ∈ H := fun k_n => by change 0 < _; simp; positivity
      have hwk_lim : Tendsto w_k atTop (𝓝 (x_v : ℂ)) := by
        simpa using (tendsto_const_nhds (x := (x_v : ℂ))).add
          ((Complex.continuous_ofReal.tendsto 0).comp tendsto_one_div_add_atTop_nhds_zero_nat |>.mul tendsto_const_nhds)
      have hzk_lim : Tendsto (fun k_n => QuantumZipper.fwdMapInv V_g sq (w_k k_n)) atTop (𝓝 (z_v : ℂ)) := by
        have h1 : Tendsto (fun k_n => (Q_c ω).zipChart sq (pt (w_k k_n))) atTop (𝓝 (pt (z_v : ℂ))) :=
          hcont_Z.tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨OnePoint.continuous_coe.continuousAt.tendsto.comp hwk_lim,
            Eventually.of_forall fun k_n => N1_1.pt_mem_cl (H_subset_Hbar (hwk_H k_n))⟩)
        have h2 : ∀ k_n, (Q_c ω).zipChart sq (pt (w_k k_n)) = pt (QuantumZipper.fwdMapInv V_g sq (w_k k_n)) := fun k_n => by
          rw [hZ_g.2 (N1_1.pt_mem_cl (H_subset_Hbar (hwk_H k_n))), N6_3Inv.uzChart_pt hVg hVg0 sq.coe_nonneg (hwk_H k_n)]
        have h3 := (SphereRiemann.continuousAt_value (z_v : ℂ)).tendsto.comp (h1.congr h2)
        simpa using h3
      have hfwd_eq_mo := fwdMap_and_logDerivFwd_eq_mapOut hQ_gen hQ_W hQ_W0 (fwdHull_eq_fillH_alive hQ_gen (hlife_Q ▸ ENNReal.coe_lt_top))
      have hτ_wk : ∀ᶠ k_n in atTop, τ_A (QuantumZipper.fwdMapInv V_g sq (w_k k_n)) = w_k k_n := by
        filter_upwards [hzk_lim (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hδz))] with k_n hkb
        have hzH : QuantumZipper.fwdMapInv V_g sq (w_k k_n) ∈ H := QuantumZipper.fwdMapInv_mem_H hVg sq.coe_nonneg (hwk_H k_n)
        rw [hτA_eq ⟨hkb, hzH⟩]
        have hinv_V : QuantumZipper.fwdMapInv V_g sq (w_k k_n) = QuantumZipper.fwdMapInv (Q_c ω).toDrive.realDriver sq (w_k k_n) :=
          QuantumZipper.fwdMapInv_eqOn_of_drive_eqOn hVg (hQ_W.comp continuous_real_toNNReal)
            hVg0 (by simp [Drive.realDriver, hQ_W0]) sq.coe_nonneg
            (fun r hr => hVEg r ⟨hr.1, hr.2.trans hrg⟩) (hwk_H k_n)
        rw [hinv_V, ← hfwd_eq_mo.1 _ (hinv_V ▸ hball_sub_D ⟨hkb, hzH⟩)]
        exact QuantumZipper.fwdMap_fwdMapInv (hQ_W.comp continuous_real_toNNReal) (by simp [Drive.realDriver, hQ_W0]) sq.coe_nonneg (hwk_H k_n)
      have hlim1 : Tendsto (fun k_n => τ_A (QuantumZipper.fwdMapInv V_g sq (w_k k_n))) atTop (𝓝 (τ_A (z_v : ℂ))) :=
        (hτA_d.continuousOn.continuousAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hδz))).tendsto.comp hzk_lim
      exact tendsto_nhds_unique hlim1 (hwk_lim.congr' (hτ_wk.mono fun _ h => h.symm))
    have hxpost_eq : x_post ω = x_v := by
      have hinner : ∀ᶠ m : ℕ in atTop,
          (limUnder atTop fun k_g : ℕ =>
            ({ω' | gridPt k_g ((z_p ω' : ℂ) + (1 / ((m : ℝ) + 1) : ℂ) * Complex.I) ∈ H \ Restart.fillH (η_stop ω' '' Icc 0 sq)}.indicator
              (fun ω' => ConformalImage.mapOut (Restart.fillH (η_stop ω' '' Icc 0 sq))
                (gridPt k_g ((z_p ω' : ℂ) + (1 / ((m : ℝ) + 1) : ℂ) * Complex.I))) ω)).re - W_stop ω sq =
          (τ_A ((z_v : ℂ) + (1 / ((m : ℝ) + 1) : ℂ) * Complex.I)).re := by
        obtain ⟨N, hN⟩ := exists_nat_gt (1 / δ_z)
        filter_upwards [eventually_ge_atTop N] with m hm
        have hm_b : (z_v : ℂ) + (1 / ((m : ℝ) + 1) : ℂ) * Complex.I ∈ Metric.ball (z_v : ℂ) δ_z := by
          rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_I, mul_one,
            Complex.norm_real, Real.norm_of_nonneg (by positivity)]
          have : 1 / δ_z < (m : ℝ) + 1 := hN.trans_le (by exact_mod_cast (hm.trans (Nat.le_succ m)))
          rwa [div_lt_iff₀ hδz, ← div_lt_iff₀' (by positivity)] at this
        have hm_H : (z_v : ℂ) + (1 / ((m : ℝ) + 1) : ℂ) * Complex.I ∈ H := by change 0 < _; simp; positivity
        have hm_D : (z_v : ℂ) + (1 / ((m : ℝ) + 1) : ℂ) * Complex.I ∈ H \ Restart.fillH ((Q_c ω).track sq) :=
          hball_sub_D ⟨hm_b, hm_H⟩
        have hgrid_lim := tendsto_gridPt ((z_v : ℂ) + (1 / ((m : ℝ) + 1) : ℂ) * Complex.I)
        have hcont_m := hmoA.1.continuousOn.continuousAt (hAQ.isOpen.mem_nhds hm_D)
        have hlim_k : Tendsto (fun k_g =>
            ({ω' | gridPt k_g ((z_p ω' : ℂ) + (1 / ((m : ℝ) + 1) : ℂ) * Complex.I) ∈ H \ Restart.fillH (η_stop ω' '' Icc 0 sq)}.indicator
              (fun ω' => ConformalImage.mapOut (Restart.fillH (η_stop ω' '' Icc 0 sq))
                (gridPt k_g ((z_p ω' : ℂ) + (1 / ((m : ℝ) + 1) : ℂ) * Complex.I))) ω))
            atTop (𝓝 (ConformalImage.mapOut (Restart.fillH ((Q_c ω).track sq)) ((z_v : ℂ) + (1 / ((m : ℝ) + 1) : ℂ) * Complex.I))) := by
          refine (hcont_m.tendsto.comp hgrid_lim).congr' ?_
          filter_upwards [hgrid_lim (hAQ.isOpen.mem_nhds hm_D)] with k_g hkD
          simp only [hzp_eq, hKstop_eq, indicator_of_mem (show ω ∈ {ω' | gridPt k_g ((z_v : ℂ) + (1 / ((m : ℝ) + 1) : ℂ) * Complex.I) ∈ H \ Restart.fillH ((Q_c ω).track sq)} from hkD)]
        rw [hlim_k.limUnder_eq, hWstop_sq, ← Complex.ofReal_re ((Q_c ω).W sq), ← Complex.sub_re, ← hτA_eq ⟨hm_b, hm_H⟩]
      have hlim_m : Tendsto (fun m : ℕ => (τ_A ((z_v : ℂ) + (1 / ((m : ℝ) + 1) : ℂ) * Complex.I)).re) atTop (𝓝 x_v) := by
        have h1 := (Complex.continuous_re.tendsto _).comp
          ((hτA_d.continuousOn.continuousAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hδz))).tendsto.comp
            (by simpa using (tendsto_const_nhds (x := (z_v : ℂ))).add
              ((Complex.continuous_ofReal.tendsto 0).comp tendsto_one_div_add_atTop_nhds_zero_nat |>.mul tendsto_const_nhds)))
        simpa [hτA_zv] using h1
      exact (hlim_m.congr' (hinner.mono fun _ h => h.symm)).limUnder_eq
    have hxp_mem : realPt (x_post ω) ∈ ((Q_c ω).liftedFuture sq).trace := by
      rw [hxpost_eq, hlf_eq]
      exact ⟨StrongMarkov.cl b_Q s_v, StrongMarkov.cl_mem b_Q s_v,
        (StrongMarkov.run_cl_eq_eta hbQ_gen hbQ_W hbQ_W0 hbQ_life_top s_v).trans (congrArg pt hbv_eq)⟩
    exact ⟨hxpost_eq ▸ hxv_ne0, hxp_mem⟩

/-- Along `H \ B`, the mapping-out function of a two-slit hull `B = fillH (prefixSet S_L.η s_L S_R.η s_R)`
converges to the unique tip coordinate `u_L` at `S_L.η s_L` (and `u_R` at `S_R.η s_R`). -/
theorem tendsto_mapOut_at_tip_of_twoSlit
    {x_min x_max uL uR : ℝ} (hxmin : x_min < x_max) (hu_lt : uL < uR)
    {S_L S_R : Stage} {s_L s_R : ℝ≥0} (hsL : 0 < s_L) (hsR : 0 < s_R)
    {B : Set ℂ} (hB : ConformalImage.IsHPHull B)
    (hB_eq : B = Restart.fillH (Restart.prefixSet S_L.η s_L S_R.η s_R))
    (hact : ActiveCapSep S_L S_R (s_L : ℝ) (s_R : ℝ))
    (hgaL : S_L.generated) (hWL : Continuous S_L.W) (h0L : S_L.W 0 = 0) (hlL : S_L.life = ⊤)
    (hsaL : S_L.path.Simple) (hhL : halfChord S_L.path) (hintL : MapsTo S_L.path.run (Ioo 0 1) half)
    (hgaR : S_R.generated) (hWR : Continuous S_R.W) (h0R : S_R.W 0 = 0) (hlR : S_R.life = ⊤)
    (hsaR : S_R.path.Simple) (hhR : halfChord S_R.path) (hintR : MapsTo S_R.path.run (Ioo 0 1) half)
    (hLR : Pasted S_L.path S_R.path .right) (hRL : Pasted S_R.path S_L.path .left)
    {f₀ f_ext : ℂ → ℂ} (hf₀_bij : BijOn f₀ H (H \ B))
    (hmo_f₀ : ∀ w ∈ H, ConformalImage.mapOut B (f₀ w) =
      (((uR - uL) / (x_max - x_min) : ℝ) : ℂ) * w + ((uL - ((uR - uL) / (x_max - x_min)) * x_min : ℝ) : ℂ))
    (hfext_c : ContinuousOn f_ext Hbar) (hfext_eq : EqOn f_ext f₀ H)
    (hfext_L : f_ext (x_min : ℂ) = S_L.η s_L) (hfext_R : f_ext (x_max : ℂ) = S_R.η s_R) :
    Tendsto (ConformalImage.mapOut B) (𝓝[H \ B] (S_L.η s_L)) (𝓝 (uL : ℂ)) ∧
    Tendsto (ConformalImage.mapOut B) (𝓝[H \ B] (S_R.η s_R)) (𝓝 (uR : ℂ)) := by
  subst hB_eq
  obtain ⟨u_L', u_R', _, _, ψ', _, hψ'_c, hψ'_bij, hgB_ψ', hψ'_L, hψ'_R, -⟩ :=
    twoSlit_order_and_zero_winding_of_pasted (x_min := x_min) (x_max := x_max) hxmin
      hgaL hWL h0L hlL hsaL hhL hintL hgaR hWR h0R hlR hsaR hhR hintR hLR hRL hact hact.2.2.2.2.2.1
  have ha_pos := div_pos (sub_pos.2 hu_lt) (sub_pos.2 hxmin)
  have hB_eq_L : ∀ w ∈ H, f₀ w = ψ' ((((uR - uL) / (x_max - x_min) : ℝ) : ℂ) * w +
      ((uL - ((uR - uL) / (x_max - x_min)) * x_min : ℝ) : ℂ)) := fun w hw => by
    have hw' : (((uR - uL) / (x_max - x_min) : ℝ) : ℂ) * w +
        ((uL - ((uR - uL) / (x_max - x_min)) * x_min : ℝ) : ℂ) ∈ H := by
      change 0 < _; simp [Complex.mul_im]; exact mul_pos ha_pos hw
    exact (ConformalImage.isMapOut_mapOut hB).1.2.injOn (hf₀_bij.mapsTo hw) (hψ'_bij.mapsTo hw')
      ((hmo_f₀ w hw).trans (hgB_ψ' _ hw').symm)
  have hψ_uL : ψ' (uL : ℂ) = S_L.η s_L := by
    have hlim1 : Tendsto f₀ (𝓝[H] (x_min : ℂ)) (𝓝 (S_L.η s_L)) := by
      rw [← hfext_L]; exact ((hfext_c _ (by change 0 ≤ _; simp)).mono H_subset_Hbar).congr'
        (eventually_mem_nhdsWithin.mono fun w hw => hfext_eq hw)
    have hlim2 : Tendsto f₀ (𝓝[H] (x_min : ℂ)) (𝓝 (ψ' (uL : ℂ))) := by
      have hval : (((uR - uL) / (x_max - x_min) : ℝ) : ℂ) * (x_min : ℂ) +
          ((uL - ((uR - uL) / (x_max - x_min)) * x_min : ℝ) : ℂ) = (uL : ℂ) := by push_cast; ring
      have hc := (hψ'_c (uL : ℂ) (by change 0 ≤ _; simp)).tendsto.comp
        (tendsto_nhdsWithin_iff.2 ⟨by rw [← hval]; exact ((continuous_const.mul continuous_id).add continuous_const).continuousAt.tendsto.mono_left nhdsWithin_le_nhds,
          eventually_mem_nhdsWithin.mono fun w hw => H_subset_Hbar (by change 0 < _; simp [Complex.mul_im]; exact mul_pos ha_pos hw)⟩)
      exact hc.congr' (eventually_mem_nhdsWithin.mono fun w hw => (hB_eq_L w hw).symm)
    haveI : (𝓝[H] (x_min : ℂ)).NeBot := N4_5X.nhdsWithin_QH_neBot _
    exact (tendsto_nhds_unique hlim1 hlim2).symm
  have hψ_uR : ψ' (uR : ℂ) = S_R.η s_R := by
    have hlim1 : Tendsto f₀ (𝓝[H] (x_max : ℂ)) (𝓝 (S_R.η s_R)) := by
      rw [← hfext_R]; exact ((hfext_c _ (by change 0 ≤ _; simp)).mono H_subset_Hbar).congr'
        (eventually_mem_nhdsWithin.mono fun w hw => hfext_eq hw)
    have hlim2 : Tendsto f₀ (𝓝[H] (x_max : ℂ)) (𝓝 (ψ' (uR : ℂ))) := by
      have hne : x_max - x_min ≠ 0 := sub_ne_zero.2 hxmin.ne'
      have hval : (((uR - uL) / (x_max - x_min) : ℝ) : ℂ) * (x_max : ℂ) +
          ((uL - ((uR - uL) / (x_max - x_min)) * x_min : ℝ) : ℂ) = (uR : ℂ) := by push_cast; field_simp [hne]; ring
      have hc := (hψ'_c (uR : ℂ) (by change 0 ≤ _; simp)).tendsto.comp
        (tendsto_nhdsWithin_iff.2 ⟨by rw [← hval]; exact ((continuous_const.mul continuous_id).add continuous_const).continuousAt.tendsto.mono_left nhdsWithin_le_nhds,
          eventually_mem_nhdsWithin.mono fun w hw => H_subset_Hbar (by change 0 < _; simp [Complex.mul_im]; exact mul_pos ha_pos hw)⟩)
      exact hc.congr' (eventually_mem_nhdsWithin.mono fun w hw => (hB_eq_L w hw).symm)
    haveI : (𝓝[H] (x_max : ℂ)).NeBot := N4_5X.nhdsWithin_QH_neBot _
    exact (tendsto_nhds_unique hlim1 hlim2).symm
  have hlim_tip : ∀ (z₀ : ℂ) (u₀ : ℝ),
      z₀ ∈ Restart.fillH (Restart.prefixSet S_L.η s_L S_R.η s_R) →
      (∀ u : ℝ, ψ' (u : ℂ) = z₀ → u = u₀) →
      Tendsto (ConformalImage.mapOut (Restart.fillH (Restart.prefixSet S_L.η s_L S_R.η s_R)))
        (𝓝[H \ Restart.fillH (Restart.prefixSet S_L.η s_L S_R.η s_R)] z₀) (𝓝 (u₀ : ℂ)) := fun z₀ u₀ hz₀_B huniq => by
    rw [Metric.tendsto_nhdsWithin_nhds]
    intro ε hε
    by_contra hall; push_neg at hall
    have hseq : ∀ n : ℕ, ∃ z ∈ H \ Restart.fillH (Restart.prefixSet S_L.η s_L S_R.η s_R),
        dist z z₀ < 1 / ((n : ℝ) + 1) ∧ ε ≤ dist (ConformalImage.mapOut (Restart.fillH (Restart.prefixSet S_L.η s_L S_R.η s_R)) z) (u₀ : ℂ) :=
      fun n => hall (1 / ((n : ℝ) + 1)) (by positivity)
    choose z_n hzn_D hzn_d hzn_far using hseq
    -- `mapOut B (z_n n)` is bounded (by hydrodynamic expansion `‖mapOut B z - z‖ ≤ C` on `H \ B`!)
    obtain ⟨R, hR⟩ := hB.exists_subset_ball
    obtain ⟨C, hC⟩ := (ConformalImage.isMapOut_mapOut hB).exists_norm_sub_le hB
    have hwn_bd : ∀ n, ConformalImage.mapOut (Restart.fillH (Restart.prefixSet S_L.η s_L S_R.η s_R)) (z_n n) ∈
        Metric.closedBall (0 : ℂ) (‖z₀‖ + 1 + C) ∩ Hbar := fun n => by
      have h1 := hC (z_n n) (hzn_D n)
      have h2 : ‖z_n n - z₀‖ < 1 := (hzn_d n).trans_le (div_le_one_of_le₀ (by linarith) (by positivity))
      have h3 : ‖z_n n‖ ≤ ‖z₀‖ + 1 := by
        calc ‖z_n n‖ = ‖(z_n n - z₀) + z₀‖ := by ring_nf
          _ ≤ ‖z_n n - z₀‖ + ‖z₀‖ := norm_add_le _ _
          _ ≤ 1 + ‖z₀‖ := by linarith
          _ = ‖z₀‖ + 1 := add_comm _ _
      refine ⟨Metric.mem_closedBall.2 (by rw [dist_zero_right]; calc ‖ConformalImage.mapOut _ (z_n n)‖ ≤
          ‖ConformalImage.mapOut _ (z_n n) - z_n n‖ + ‖z_n n‖ := norm_le_insert' _ _
        _ ≤ C + (‖z₀‖ + 1) := add_le_add h1 h3
        _ = ‖z₀‖ + 1 + C := by ring),
        H_subset_Hbar ((ConformalImage.isMapOut_mapOut hB).1.2.mapsTo (hzn_D n))⟩
    have hcomp_S : IsCompact (Metric.closedBall (0 : ℂ) (‖z₀‖ + 1 + C) ∩ Hbar) :=
      (isCompact_closedBall (0 : ℂ) _).inter_right (isClosed_le continuous_const Complex.continuous_im)
    obtain ⟨w_*, hw_mem, φ, hφ_mono, hφ_lim⟩ := hcomp_S.tendsto_subseq hwn_bd
    have hψ_w : ψ' w_* = z₀ := by
      have hlim1 : Tendsto (fun n => ψ' (ConformalImage.mapOut _ (z_n (φ n)))) atTop (𝓝 (ψ' w_*)) :=
        (hψ'_c w_* hw_mem.2).tendsto.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hφ_lim
          (Eventually.of_forall fun n => (hwn_bd (φ n)).2))
      have hlim2 : Tendsto (fun n => z_n (φ n)) atTop (𝓝 z₀) :=
        tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg)
          (fun n => (hzn_d (φ n)).le.trans (one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right (hφ_mono.id_le n) 1)))
          tendsto_one_div_add_atTop_nhds_zero_nat)
      have heq_n : ∀ n, ψ' (ConformalImage.mapOut _ (z_n (φ n))) = z_n (φ n) := fun n => by
        obtain ⟨u, huH, rfl⟩ := hψ'_bij.surjOn (hzn_D (φ n))
        rw [hgB_ψ' u huH]
      exact tendsto_nhds_unique hlim1 (hlim2.congr fun n => (heq_n n).symm)
    have hw_im0 : w_*.im = 0 := le_antisymm (by
      by_contra hpos; push_neg at hpos
      have h1 := hψ'_bij.mapsTo (show w_* ∈ H from hpos)
      rw [hψ_w] at h1; exact h1.2 hz₀_B) hw_mem.2
    have hw_eq_u0 : w_* = (u₀ : ℂ) := by
      have h1 : ψ' (w_*.re : ℂ) = z₀ := by
        have : (w_*.re : ℂ) = w_* := Complex.ext rfl (by simp [hw_im0])
        rwa [this]
      exact Complex.ext (by simp [huniq w_*.re h1]) (by simp [hw_im0])
    have hfar_lim : ε ≤ dist w_* (u₀ : ℂ) :=
      ge_of_tendsto ((continuous_id.dist continuous_const).tendsto w_* |>.comp hφ_lim) (Eventually.of_forall fun n => hzn_far (φ n))
    rw [hw_eq_u0, dist_self] at hfar_lim; linarith
  have hdisj_LR : Disjoint (S_L.track s_L \ {0}) (S_R.track s_R) := by
    refine Set.disjoint_left.2 fun z hzL hzR => ?_
    have hzH : z ∈ H := by
      obtain ⟨⟨t, ht, rfl⟩, hne0⟩ := hzL
      rcases eq_or_lt_of_le ht.1 with rfl | htpos
      · have h0e : S_L.η 0 = 0 := by have := hgaL.1.2.1; rwa [h0L] at this
        exact (hne0 h0e).elim
      · exact eta_mem_H_of_pos hgaL hWL h0L hlL hsaL hhL hintL htpos
    exact Set.disjoint_left.1 hact.2.2.1 ⟨hzH, hzL.1⟩ ⟨hzH, hzR⟩
  have hdisj_RL : Disjoint (S_R.track s_R \ {0}) (S_L.track s_L) := by
    refine Set.disjoint_left.2 fun z hzR hzL => ?_
    have hzH : z ∈ H := by
      obtain ⟨⟨t, ht, rfl⟩, hne0⟩ := hzR
      rcases eq_or_lt_of_le ht.1 with rfl | htpos
      · have h0e : S_R.η 0 = 0 := by have := hgaR.1.2.1; rwa [h0R] at this
        exact (hne0 h0e).elim
      · exact eta_mem_H_of_pos hgaR hWR h0R hlR hsaR hhR hintR htpos
    exact Set.disjoint_left.1 hact.2.2.1 ⟨hzH, hzL⟩ ⟨hzH, hzR.1⟩
  refine ⟨hlim_tip (S_L.η s_L) uL (Restart.subset_fillH ⟨eta_mem_H_of_pos hgaL hWL h0L hlL hsaL hhL hintL hsL, Or.inl ⟨s_L, ⟨zero_le, le_rfl⟩, rfl⟩⟩)
      (fun u hu => tip_coord_unique_of_simple_slit hB rfl hsL hgaL hWL h0L hlL hsaL hhL hintL hgaR hdisj_LR hψ'_c hψ'_bij hgB_ψ' hu hψ_uL),
    hlim_tip (S_R.η s_R) uR (Restart.subset_fillH ⟨eta_mem_H_of_pos hgaR hWR h0R hlR hsaR hhR hintR hsR, Or.inr ⟨s_R, ⟨zero_le, le_rfl⟩, rfl⟩⟩)
      (fun u hu => tip_coord_unique_of_simple_slit (fillH_prefixSet_comm S_L.η S_R.η s_L s_R ▸ hB)
        (fillH_prefixSet_comm S_L.η S_R.η s_L s_R) hsR hgaR hWR h0R hlR hsaR hhR hintR hgaL hdisj_RL hψ'_c
        (fillH_prefixSet_comm S_L.η S_R.η s_L s_R ▸ hψ'_bij) (fillH_prefixSet_comm S_L.η S_R.η s_L s_R ▸ hgB_ψ') hu hψ_uR)⟩

/-- Almost surely on `P_ref.restrict E_cor_m`, for ANY countable sequence of closed sets `K : ℕ → Set ℂ`,
no interior post-cut contact `(u, v)` of `(S_L, S_R)` is a returning time of either curve to
`f₀ h '' (K n ∩ H)`! -/
theorem ae_ref_no_returning_postCut {k d : ℝ} {e : Side} {g : GatePair}
    (hk : flowing k) (hg : g.ordered k e) (hd : d = e.sign * g.height k)
    {t_L t_R : ℚ} (htL : 0 < (t_L : ℝ)) (htR : 0 < (t_R : ℝ))
    {E_cor_m : Set HField} (hEcor_m : MeasurableSet E_cor_m)
    {f₀ : HField → ℂ → ℂ} {uL_of uR_of : HField → ℝ}
    (huL_m : Measurable uL_of) (huR_m : Measurable uR_of)
    (hmap_cor_m : ∀ z ∈ H, Measurable (E_cor_m.indicator fun h =>
      let S_L := N62_4.uniformStageGraph ((k, refWordL k d), h)
      let S_R := N62_4.uniformStageGraph ((k, refWordR k d), shift h (-d))
      ConformalImage.mapOut (Restart.fillH (Restart.prefixSet S_L.η (t_L : ℝ).toNNReal S_R.η (t_R : ℝ).toNNReal)) z))
    (hf₀_det_tracks : ∀ h₁ h₂ : HField, h₁ ∈ E_cor_m → h₂ ∈ E_cor_m →
      (N62_4.uniformStageGraph ((k, refWordL k d), h₁)).track (t_L : ℝ).toNNReal =
        (N62_4.uniformStageGraph ((k, refWordL k d), h₂)).track (t_L : ℝ).toNNReal →
      (N62_4.uniformStageGraph ((k, refWordR k d), shift h₁ (-d))).track (t_R : ℝ).toNNReal =
        (N62_4.uniformStageGraph ((k, refWordR k d), shift h₂ (-d))).track (t_R : ℝ).toNNReal →
      EqOn (f₀ h₁) (f₀ h₂) H)
    (hEcor_geom : ∀ᵐ h ∂((refWordL k d).field k).restrict E_cor_m,
      let S_L := N62_4.uniformStageGraph ((k, refWordL k d), h)
      let S_R := N62_4.uniformStageGraph ((k, refWordR k d), shift h (-d))
      let s_L := (t_L : ℝ).toNNReal
      let s_R := (t_R : ℝ).toNNReal
      let B := Restart.fillH (Restart.prefixSet S_L.η s_L S_R.η s_R)
      let x_min := e.select g.y g.x
      let x_max := e.select g.x g.y
      ActiveCapSep S_L S_R t_L t_R ∧
      ConformalImage.IsHPHull B ∧ uL_of h < uR_of h ∧
      (∀ w ∈ H, ConformalImage.mapOut B (f₀ h w) =
        (((uR_of h - uL_of h) / (x_max - x_min) : ℝ) : ℂ) * w +
          ((uL_of h - ((uR_of h - uL_of h) / (x_max - x_min)) * x_min : ℝ) : ℂ)) ∧
      BijOn (f₀ h) H (H \ B) ∧ ContinuousOn (f₀ h) H ∧
      (∃ f_ext : ℂ → ℂ, ContinuousOn f_ext Hbar ∧ EqOn f_ext (f₀ h) H ∧
        f_ext (x_min : ℂ) = S_L.η s_L ∧ f_ext (x_max : ℂ) = S_R.η s_R) ∧
      S_L.generated ∧ Continuous S_L.W ∧ S_L.W 0 = 0 ∧ S_L.life = ⊤ ∧
      S_L.path.Simple ∧ halfChord S_L.path ∧ MapsTo S_L.path.run (Ioo 0 1) half ∧
      S_R.generated ∧ Continuous S_R.W ∧ S_R.W 0 = 0 ∧ S_R.life = ⊤ ∧
      S_R.path.Simple ∧ halfChord S_R.path ∧ MapsTo S_R.path.run (Ioo 0 1) half ∧
      Pasted S_L.path S_R.path .right ∧ Pasted S_R.path S_L.path .left)
    (K : ℕ → Set ℂ) (hKc : ∀ n, IsClosed (K n)) :
    let P_ref := (refWordL k d).field k
    let S_L : HField → Stage := fun h => N62_4.uniformStageGraph ((k, refWordL k d), h)
    let S_R : HField → Stage := fun h => N62_4.uniformStageGraph ((k, refWordR k d), shift h (-d))
    ∀ᵐ h ∂P_ref.restrict E_cor_m,
      let s_L := (t_L : ℝ).toNNReal
      let s_R := (t_R : ℝ).toNNReal
      ∀ (n : ℕ) (u v : ℝ),
        u ∈ Ioo (0 : ℝ) 1 → v ∈ Ioo (0 : ℝ) 1 →
        (S_L h).path.run u = (S_R h).path.run v →
        value ((S_L h).path.run u) ∉ Restart.fillH (Restart.prefixSet (S_L h).η s_L (S_R h).η s_R) →
        ¬ (boundaryPassage k 0 (S_L h).path).returning u (f₀ h '' (K n ∩ H)) ∧
        ¬ (boundaryPassage k 0 (S_R h).path).returning v (f₀ h '' (K n ∩ H)) := by
  intro P_ref S_L S_R
  have hd_pos : 0 < d := hd ▸ hg.2.2
  have hord : ordinary k := ⟨hk.1, hk.2.le⟩
  have hwL_leg := refWordL_legal hk hd_pos
  have hwR_leg := refWordR_legal hk hd_pos
  obtain ⟨hP, hSL, hSR, hL_path, hR_path⟩ := refPair_couplings hk hd_pos
  haveI : IsProbabilityMeasure P_ref := hP
  let L : HField → Curve := graphPath k (refWordL k d)
  let R : HField → Curve := fun h => graphPath k (refWordR k d) (shift h (-d))
  have h53 := n5_3 P_ref hP k d hord hd_pos (refWordL k d) (refWordR k d) hwL_leg hwR_leg
    (refWord_diffBy (d := d) hk) (fun hk4 => (hk.2.ne hk4).elim) id L R hL_path hR_path
  have hm_gt : -2 < d / lam k - 2 := by linarith [div_pos hd_pos (lam_pos hk.1)]
  have hxmin : e.select g.y g.x < e.select g.x g.y := by
    have h1 := hg.2.1; cases e <;> simp [Side.select, Side.sign] at h1 ⊢ <;> linarith
  -- Core single-side lemma: for `A_c` fixed via `ReadsSecond k s_p wB (d / lam k - 2)`,
  -- a.s. on `P_ref.restrict E_cor_m`, no post-cut contact `(u, v)` is a returning time of `A_c` to `f₀ h '' (K n ∩ H)`!
  have hone_side : ∀ (A_st B_st : HField → Stage) (A_c B_c : HField → Curve) (hB hinv : HField → HField)
      (s_p : Side) (wB : Word) (s_A s_B : ℝ≥0),
      0 < s_A → 0 < s_B →
      Measurable A_st → Measurable A_c → Measurable B_c →
      Measurable hinv → (∀ h, hinv (hB h) = h) →
      (∀ h, A_c h = (A_st h).path) → (∀ h, B_c h = (B_st h).path) →
      (∀ h, Restart.fillH (Restart.prefixSet (A_st h).η s_A (B_st h).η s_B) =
        Restart.fillH (Restart.prefixSet (S_L h).η (t_L : ℝ).toNNReal (S_R h).η (t_R : ℝ).toNNReal)) →
      (∀ r ≥ 0, wB.cum s_p r = 0) →
      Conditional P_ref A_c (fun h => (B_c h, hB h)) (ReadsSecond k s_p wB (d / lam k - 2)) →
      (∀ h₁ h₂ : HField, h₁ ∈ E_cor_m → h₂ ∈ E_cor_m →
        (A_st h₁).track s_A = (A_st h₂).track s_A →
        (B_st h₁).track s_B = (B_st h₂).track s_B →
        EqOn (f₀ h₁) (f₀ h₂) H) →
      (∀ᵐ h ∂P_ref.restrict E_cor_m,
        let B := Restart.fillH (Restart.prefixSet (A_st h).η s_A (B_st h).η s_B)
        ConformalImage.IsHPHull B ∧ uL_of h < uR_of h ∧
        (∀ w ∈ H, ConformalImage.mapOut B (f₀ h w) =
          (((uR_of h - uL_of h) / (e.select g.x g.y - e.select g.y g.x) : ℝ) : ℂ) * w +
            ((uL_of h - ((uR_of h - uL_of h) / (e.select g.x g.y - e.select g.y g.x)) * e.select g.y g.x : ℝ) : ℂ)) ∧
        BijOn (f₀ h) H (H \ B) ∧ ContinuousOn (f₀ h) H ∧
        (A_st h).generated ∧ Continuous (A_st h).W ∧ (A_st h).W 0 = 0 ∧ (A_st h).life = ⊤ ∧
        (A_c h).Simple ∧ halfChord (A_c h) ∧ MapsTo (A_c h).run (Ioo 0 1) half ∧
        (B_st h).generated ∧ Continuous (B_st h).W ∧ (B_st h).W 0 = 0 ∧ (B_st h).life = ⊤ ∧
        (B_c h).Simple ∧ halfChord (B_c h) ∧ MapsTo (B_c h).run (Ioo 0 1) half ∧
        Pasted (A_c h) (B_c h) s_p ∧ Pasted (B_c h) (A_c h) s_p.opp ∧
        Disjoint ((B_st h).track s_B \ {0}) (A_c h).finiteTrace ∧
        Disjoint (H ∩ (A_st h).track s_A) (H ∩ (B_st h).track s_B) ∧
        Tendsto (ConformalImage.mapOut B) (𝓝[H \ B] ((A_st h).η s_A)) (𝓝 (((match s_p with | .right => uL_of h | .left => uR_of h) : ℝ) : ℂ)) ∧
        Tendsto (ConformalImage.mapOut B) (𝓝[H \ B] ((B_st h).η s_B)) (𝓝 (((match s_p with | .right => uR_of h | .left => uL_of h) : ℝ) : ℂ)) ∧
        (∀ z ∈ (B_st h).track s_B, z ≠ 0 → z ∈ H)) →
      ∀ᵐ h ∂P_ref.restrict E_cor_m,
        ∀ (n : ℕ) (u v : ℝ), u ∈ Ioo (0 : ℝ) 1 → v ∈ Ioo (0 : ℝ) 1 →
          (A_c h).run u = (B_c h).run v →
          value ((A_c h).run u) ∉ Restart.fillH (Restart.prefixSet (A_st h).η s_A (B_st h).η s_B) →
          ¬ (boundaryPassage k 0 (A_c h)).returning u (f₀ h '' (K n ∩ H)) := by
    intro A_st B_st A_c B_c hB hinv s_p wB s_A s_B hsA hsB hAst_m hAc_m_orig hBc_m_orig hinv_m hinv_eq hAc hBc hB_same hwB0 hcond hdet_tr hgeom_side
    obtain ⟨κ, hGiven, hRead⟩ := hcond
    let w_p : Word := Word.one s_p.opp 0 (d / lam k - 2)
    have hwp_ord : w_p.ordered := by cases s_p <;> simp [w_p, Side.opp, Word.one, Word.ordered]
    have hwp_leg : w_p.legal := ⟨hwp_ord, fun s' r hr => by
      cases s_p <;> cases s' <;> simp [w_p, Side.opp, Word.one, Word.cum, hr] <;> linarith⟩
    -- Build a Borel null set `N_g` covering `¬ G_prop` on `E_cor_m`, so `E_good := E_cor_m \ N_g` is Borel with `G_prop` everywhere!
    obtain ⟨N_g, hNg_sub, hNg_m, hNg_zero⟩ := exists_measurable_superset_of_null (ae_iff.1 ((ae_restrict_iff' hEcor_m).1 hgeom_side))
    let E_good : Set HField := E_cor_m \ N_g
    have hEgood_m : MeasurableSet E_good := hEcor_m.diff hNg_m
    -- Define the exact Borel bad set `Bad : Set (Curve × (Curve × HField))` using `gridPt` + rational-`infDist` hitting time!
    let mapG : Curve × (Curve × HField) → ℝ → ℂ := fun p t =>
      let h := hinv p.2.2
      limUnder atTop fun m : ℕ =>
        E_cor_m.indicator (fun h' =>
          ConformalImage.mapOut (Restart.fillH (Restart.prefixSet (S_L h').η (t_L : ℝ).toNNReal (S_R h').η (t_R : ℝ).toNNReal))
            (gridPt m (value (p.1.run t)))) h
    let g_bad : Curve × (Curve × HField) → ℝ → ℂ := fun p t =>
      let h := hinv p.2.2
      if _ : uL_of h < uR_of h then
        (((e.select g.x g.y - e.select g.y g.x) / (uR_of h - uL_of h) : ℝ) : ℂ) * (mapG p t - (uL_of h : ℂ)) +
          (e.select g.y g.x : ℂ)
      else 0
    let u_bad : ℕ → {r : ℚ // 0 < r ∧ r < 1} → Curve × (Curve × HField) → ℝ := fun n r p =>
      sInf (insert (1 : ℝ) {b : ℝ | ∃ q_b : ℚ, (r.1 : ℝ) < (q_b : ℝ) ∧ (q_b : ℝ) = b ∧ b < 1 ∧
        ∀ j : ℕ, ∃ q : ℚ, (r.1 : ℝ) ≤ (q : ℝ) ∧ (q : ℝ) ≤ b ∧ Metric.infDist (g_bad p q) (K n) < 1 / ((j : ℝ) + 1)})
    let Bad : Set (Curve × (Curve × HField)) :=
      {p | hinv p.2.2 ∈ E_good ∧ A_c (hinv p.2.2) = p.1 ∧ B_c (hinv p.2.2) = p.2.1} ∩
      ⋃ (n : ℕ) (r : {r : ℚ // 0 < r ∧ r < 1}),
        {p | (K n).Nonempty ∧ (r.1 : ℝ) < u_bad n r p ∧ u_bad n r p < 1 ∧ p.1.run (u_bad n r p) ∈ p.2.1.trace ∧
          StrongMarkov.cl (A_st (hinv p.2.2)) s_A < (r.1 : ℝ)}
    have hBad_m : MeasurableSet Bad := by
      have hAc_m : Measurable (A_c ∘ hinv) := hAc_m_orig.comp hinv_m
      have hBc_m : Measurable (B_c ∘ hinv) := hBc_m_orig.comp hinv_m
      have hcl_m : Measurable (fun h => StrongMarkov.cl (A_st h) s_A) :=
        (StrongMarkov.measurable_phr_at' ((s_A : ℝ) / (1 + (s_A : ℝ)))).comp
          (PathMeasurable.measurable_raw.comp hAst_m)
      have hmapG_m : ∀ q : ℚ, Measurable (fun p : Curve × (Curve × HField) => mapG p q) := fun q =>
        (StronglyMeasurable.limUnder fun m => by
          have hgr : Measurable (fun p : Curve × (Curve × HField) => gridPt m (value (p.1.run q))) :=
            (measurable_gridPt m).comp (N1_1.measurable_value.comp ((N1_1.measurable_run q).comp measurable_fst))
          have h1 : Measurable (fun p : Curve × (Curve × HField) =>
              E_cor_m.indicator (fun h' =>
                ConformalImage.mapOut (Restart.fillH (Restart.prefixSet (S_L h').η (t_L : ℝ).toNNReal (S_R h').η (t_R : ℝ).toNNReal))
                  (gridPt m (value (p.1.run q)))) (hinv p.2.2)) := by
            intro S hS
            haveI : Countable (Set.range (gridPt m)) := countable_range_gridPt m
            have heq : _ ⁻¹' S = ⋃ z : Set.range (gridPt m),
                ((fun p : Curve × (Curve × HField) => gridPt m (value (p.1.run q))) ⁻¹' {z.1}) ∩
                ((fun p : Curve × (Curve × HField) => E_cor_m.indicator (fun h' =>
                  ConformalImage.mapOut (Restart.fillH (Restart.prefixSet (S_L h').η (t_L : ℝ).toNNReal (S_R h').η (t_R : ℝ).toNNReal)) z.1) (hinv p.2.2)) ⁻¹' S) := by
              ext p; simp only [mem_preimage, mem_iUnion, mem_inter_iff, mem_singleton_iff]
              exact ⟨fun hp => ⟨⟨_, mem_range_self _⟩, rfl, hp⟩, fun ⟨z, hz, hp⟩ => hz ▸ hp⟩
            rw [heq]
            exact MeasurableSet.iUnion fun z => (hgr (measurableSet_singleton z.1)).inter
              (((hmap_cor_m z.1 (by obtain ⟨w, rfl⟩ := z.2; exact gridPt_mem_H m w)).comp (hinv_m.comp (measurable_snd.comp measurable_snd))) hS)
          exact h1.stronglyMeasurable).measurable
      have hg_bad_m : ∀ q : ℚ, Measurable (fun p : Curve × (Curve × HField) => g_bad p q) := fun q =>
        Measurable.ite (measurableSet_lt (huL_m.comp (hinv_m.comp (measurable_snd.comp measurable_snd)))
          (huR_m.comp (hinv_m.comp (measurable_snd.comp measurable_snd))))
          (((Complex.continuous_ofReal.measurable.comp (measurable_const.div
            ((huR_m.comp (hinv_m.comp (measurable_snd.comp measurable_snd))).sub
             (huL_m.comp (hinv_m.comp (measurable_snd.comp measurable_snd)))))).mul
            ((hmapG_m q).sub (Complex.continuous_ofReal.measurable.comp (huL_m.comp (hinv_m.comp (measurable_snd.comp measurable_snd)))))).add measurable_const)
          measurable_const
      have hu_bad_m : ∀ n r, Measurable (u_bad n r) := fun n r => by
        refine measurable_of_Iio fun a => ?_
        by_cases har : a ≤ (r.1 : ℝ)
        · have hemp : {p | u_bad n r p < a} = ∅ := by
            ext p; simp only [mem_setOf_eq, mem_empty_iff_false, iff_false, not_lt]
            exact har.trans (le_csInf (insert_nonempty _ _) fun b hb => by rcases hb with rfl | ⟨q_b, hqb, rfl, _, _⟩; exact_mod_cast r.2.2.le; exact hqb.le)
          rw [hemp]; exact MeasurableSet.empty
        · push_neg at har
          by_cases ha1 : 1 < a
          · have huniv : {p | u_bad n r p < a} = univ := by
              ext p; simp only [mem_setOf_eq, mem_univ, iff_true]
              exact (csInf_le ⟨(r.1 : ℝ), fun b hb => by rcases hb with rfl | ⟨q_b, hqb, rfl, _, _⟩; exact_mod_cast r.2.2.le; exact hqb.le⟩ (mem_insert _ _)).trans_lt ha1
            rw [huniv]; exact MeasurableSet.univ
          · push_neg at ha1
            have heq : {p | u_bad n r p < a} =
                ⋃ (q_b : ℚ) (_ : (r.1 : ℝ) < (q_b : ℝ) ∧ (q_b : ℝ) < a),
                  ⋂ j : ℕ, ⋃ (q : ℚ) (_ : (r.1 : ℝ) ≤ (q : ℝ) ∧ (q : ℝ) ≤ (q_b : ℝ)),
                    {p | Metric.infDist (g_bad p q) (K n) < 1 / ((j : ℝ) + 1)} := by
              ext p; simp only [mem_setOf_eq, mem_iUnion, mem_iInter]; constructor
              · intro hlt; obtain ⟨b, hb, hba⟩ := exists_lt_of_csInf_lt (insert_nonempty _ _) hlt
                rcases hb with rfl | ⟨q_b, hqb_r, rfl, _, hall⟩; linarith; exact ⟨q_b, ⟨hqb_r, hba⟩, hall⟩
              · rintro ⟨q_b, ⟨hqb_r, hqb_a⟩, hall⟩
                exact (csInf_le ⟨(r.1 : ℝ), fun b hb => by rcases hb with rfl | ⟨q', hq', rfl, _, _⟩; exact_mod_cast r.2.2.le; exact hq'.le⟩
                  (mem_insert_of_mem _ ⟨q_b, hqb_r, rfl, hqb_a.trans_le ha1, hall⟩)).trans_lt hqb_a
            rw [heq]
            exact MeasurableSet.iUnion fun q_b => MeasurableSet.iUnion fun _ =>
              MeasurableSet.iInter fun j => MeasurableSet.iUnion fun q => MeasurableSet.iUnion fun _ =>
                measurableSet_lt ((Metric.continuous_infDist_pt (K n)).measurable.comp (hg_bad_m q)) measurable_const
      -- `{p | p.1.run (u_bad n r p) ∈ p.2.1.trace}` is Borel via `measurable_uncurry_of_continuous_of_measurable` + `N17_2Moves.continuous_sdist`!
      have hmem_tr_m : ∀ n r, MeasurableSet {p : Curve × (Curve × HField) | p.1.run (u_bad n r p) ∈ p.2.1.trace} := fun n r => by
        letI : MetricSpace Sph := CurveBorel.sphMetric
        haveI : SecondCountableTopology Sph := CurveBorel.sph_secondCountable
        haveI : BorelSpace Sph := PathMeasurable.sph_borel
        have hrun_unc : Measurable (fun q : ℝ × Curve => q.2.run q.1) :=
          measurable_uncurry_of_continuous_of_measurable (u := fun t c => c.run t)
            (fun c => N17_2Window.continuous_run c) N1_1.measurable_run
        have hrun_u : Measurable (fun p : Curve × (Curve × HField) => p.1.run (u_bad n r p)) :=
          hrun_unc.comp ((hu_bad_m n r).prodMk measurable_fst)
        have heq : {p : Curve × (Curve × HField) | p.1.run (u_bad n r p) ∈ p.2.1.trace} =
            ⋂ j : ℕ, ⋃ (q : ℚ) (_ : (0 : ℝ) ≤ (q : ℝ) ∧ (q : ℝ) ≤ 1),
              {p | CurveBorel.sdist (p.2.1.run q) (p.1.run (u_bad n r p)) < 1 / ((j : ℝ) + 1)} := by
          ext p; simp only [mem_setOf_eq, mem_iInter, mem_iUnion]; constructor
          · rintro ⟨t, ht, hteq⟩ j
            have hcont_s : Continuous (fun s : ℝ => CurveBorel.sdist (p.2.1.run s) (p.1.run (u_bad n r p))) :=
              N17_2Moves.continuous_sdist.comp ((N17_2Window.continuous_run p.2.1).prodMk continuous_const)
            obtain ⟨δ, hδ, hδ_sub⟩ := Metric.continuousAt_iff.1 hcont_s.continuousAt (1 / ((j : ℝ) + 1)) (by positivity)
            obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show max 0 (t - δ / 2) < min 1 (t + δ / 2) from
              lt_min (max_lt zero_lt_one (by linarith [ht.2])) (max_lt (by linarith [ht.1]) (by linarith)))
            refine ⟨q, ⟨(le_max_left _ _).trans hq1.le, hq2.le.trans (min_le_left _ _)⟩, ?_⟩
            have hd := hδ_sub (by rw [Real.dist_eq, abs_lt]; exact ⟨by linarith [le_max_right (0 : ℝ) (t - δ / 2)], by linarith [min_le_right (1 : ℝ) (t + δ / 2)]⟩)
            rw [hteq, CurveBorel.sdist_self, Real.dist_eq, sub_zero, abs_of_nonneg (CurveBorel.sdist_nonneg _ _)] at hd
            exact hd
          · intro hall
            choose q_j hqj_in hqj_d using fun j => by obtain ⟨q, hq, hd⟩ := hall j; exact ⟨q, hq, hd⟩
            obtain ⟨t, ht_in, φ, hφ_mono, hφ_lim⟩ := isCompact_Icc.tendsto_subseq (fun j => hqj_in j)
            have hlim1 : Tendsto (fun j => CurveBorel.sdist (p.2.1.run (q_j (φ j))) (p.1.run (u_bad n r p))) atTop
                (𝓝 (CurveBorel.sdist (p.2.1.run t) (p.1.run (u_bad n r p)))) :=
              N17_2Moves.tendsto_sdist ((N17_2Window.continuous_run p.2.1).continuousAt.tendsto.comp hφ_lim) tendsto_const_nhds
            have hlim2 : Tendsto (fun j => CurveBorel.sdist (p.2.1.run (q_j (φ j))) (p.1.run (u_bad n r p))) atTop (𝓝 0) :=
              squeeze_zero (fun _ => CurveBorel.sdist_nonneg _ _)
                (fun j => (hqj_d (φ j)).le.trans (one_div_le_one_div_of_le (by positivity)
                  (by exact_mod_cast Nat.add_le_add_right (hφ_mono.id_le j) 1)))
                tendsto_one_div_add_atTop_nhds_zero_nat
            exact ⟨t, ht_in, CurveBorel.eq_of_sdist_zero (tendsto_nhds_unique hlim1 hlim2)⟩
        rw [heq]
        exact MeasurableSet.iInter fun j => MeasurableSet.iUnion fun q => MeasurableSet.iUnion fun _ =>
          measurableSet_lt (N17_2Moves.continuous_sdist.measurable.comp
            (((N1_1.measurable_run q).comp (measurable_fst.comp measurable_snd)).prodMk hrun_u)) measurable_const
      exact (((hinv_m.comp (measurable_snd.comp measurable_snd)) hEgood_m).inter
        ((measurableSet_eq_fun (hAc_m.comp (measurable_snd.comp measurable_snd)) measurable_fst).inter
          (measurableSet_eq_fun (hBc_m.comp (measurable_snd.comp measurable_snd)) (measurable_fst.comp measurable_snd)))).inter
        (MeasurableSet.iUnion fun n => MeasurableSet.iUnion fun r =>
          (MeasurableSet.const _).inter
            ((measurableSet_lt measurable_const (hu_bad_m n r)).inter
              ((measurableSet_lt (hu_bad_m n r) measurable_const).inter
                ((hmem_tr_m n r).inter (measurableSet_lt (hcl_m.comp (hinv_m.comp (measurable_snd.comp measurable_snd))) measurable_const)))))
    have hfiber_zero : ∀ᵐ c ∂P_ref.map A_c, ∀ᵐ x ∂κ c, (c, x) ∉ Bad := by
      filter_upwards [hRead] with c hcRead
      by_cases hex_c : ∃ h₀ ∈ E_good, A_c h₀ = c
      · obtain ⟨h₀, hh₀_good, hh₀_c⟩ := hex_c
        have hh₀_E : h₀ ∈ E_cor_m := hh₀_good.1
        have hgp0 : _ := by by_contra hn; exact hh₀_good.2 (hNg_sub ⟨hh₀_E, hn⟩)
        obtain ⟨-, -, -, -, -, hga0, hW0, h00, hl0, hc_simp, hc_half, hc_int, -⟩ := hgp0
        obtain ⟨p_c, hp_c, hp_s, hp0, hp1⟩ := exists_single_pocket_of_interior hc_simp hc_half hc_int s_p
        have hbr_law : ((κ c).map (fun x => p_c.branch x.1)) = chordal k w_p :=
          N27_4.readsSecond_single_pocket_branch_law hk hm_gt hwB0 hcRead hp_c hp_s hp0 hp1
        obtain ⟨ν, hπ⟩ := Exist.Param12.exists_canonCond (ρL := w_p.ρL) (ρR := w_p.ρR) hk.1 hwp_ord
        let P_c := Exist.Param12.liftμ.{0} ν
        let Ω_c := ULift.{0} (Sec2.Assembly.XCode w_p.left.length w_p.right.length) × LQGMetric.DistOn upperHalfPlaneOpens
        haveI : StandardBorelSpace Ω_c := N4_6.standardBorel_lift _ _
        haveI : IsProbabilityMeasure P_c := by unfold P_c Exist.Param12.liftμ; infer_instance
        let W_c (t : ℝ≥0) (p : Ω_c) := Exist.Param12.Wl t p.1
        let VL_c (i : Fin w_p.left.length) (t : ℝ≥0) (p : Ω_c) := Sec2.Assembly.cvL p.1.down i t
        let VR_c (j : Fin w_p.right.length) (t : ℝ≥0) (p : Ω_c) := Sec2.Assembly.cvR p.1.down j t
        let B_c' (t : ℝ≥0) (p : Ω_c) := Sec2.Assembly.cb p.1.down t
        let ζ_c (p : Ω_c) := Sec2.Assembly.cζ p.1.down
        let Q_c := N2_3KK.stageOfC w_p W_c VL_c VR_c ζ_c
        have hC := N2_3KK.isOptionalHullCoupling_canon hk.1 hπ
        have hX := InteractingSLE.Coupling.IsIntegratedSLEEvolution.isMeasurableKilledDriving hC.1
        have hper_qnr : ∀ (q_p : {q : ℚ // 0 < q}) (n : ℕ) (r : {r : ℚ // StrongMarkov.cl (A_st h₀) s_A < (r : ℝ) ∧ (r : ℝ) < 1}),
            let sq : ℝ≥0 := (q_p.1 : ℝ).toNNReal
            have hstop : IsStoppingTime (InteractingSLE.drivingFiltration P_c hX) fun _ : Ω_c => (sq : WithTop ℝ≥0) :=
              isStoppingTime_const _ _
            ∀ᵐ ω ∂P_c,
              ∀ (h : HField), h ∈ E_good → A_c h = c → p_c.branch (B_c h) = (Q_c ω).path →
                (B_st h).track s_B ⊆ value '' (p_c.chart '' (pt '' (Q_c ω).track sq)) →
                ∀ (u v : ℝ), u ∈ Ioo (r.1 : ℝ) 1 → v ∈ Ioo (0 : ℝ) 1 →
                  c.run u = (B_c h).run v →
                  (∀ t ∈ Ico (r.1 : ℝ) u, value (c.run t) ∉ f₀ h '' (K n ∩ H)) →
                  value (c.run u) ∈ f₀ h '' (K n ∩ H) →
                  value (c.run u) ∉ Restart.fillH (Restart.prefixSet (A_st h).η s_A (B_st h).η s_B) →
                  ¬ (∃ t_v : ℝ≥0, sq < t_v ∧ p_c.chart (pt ((Q_c ω).η t_v)) = (B_c h).run v) := by
          intro q_p n r sq hstop
          obtain ⟨K_q, hKq_m, R_q, hRq⟩ := N4_6RestartActual.restart_identified_with_history hk.1 hwp_ord hC hX (fun _ => sq) hstop
          obtain ⟨x_post, hx_post_m, hx_post_eq⟩ :=
            exists_measurable_postCut_returning_point hk hg hwp_ord hC hX (Real.toNNReal_pos.2 (by exact_mod_cast q_p.2)) hstop
              hsA hsB hh₀_E hh₀_c hAc hBc hga0 hW0 h00 hl0 hc_simp hc_half hc_int hp_c hp_s hp0 hp1 (hKc n) r.2.1 r.2.2
          have hD_m : MeasurableSet {p : ℝ × (Curve × HField) | p.1 ≠ 0 → realPt p.1 ∉ p.2.1.trace} :=
            (measurableSet_eq_fun measurable_fst measurable_const).union N27_4.measurableSet_realPt_mem_trace.compl
          have htest := N4_6Receiving.ae_receiving_tests (ι := PUnit) (Y := ℝ)
            (m := fun _ => hstop.measurableSpace) (fun _ => R_q) (fun _ => x_post)
            (fun _ => hx_post_m) (fun _ => {p | p.1 ≠ 0 → realPt p.1 ∉ p.2.1.trace}) (fun _ => hD_m)
          filter_upwards [htest, hRq, hx_post_eq, N4_6RestartGen.ae_good_stageOfC hk.1 hC] with ω hω hRω hxp hgood
          have hlife : (Q_c ω).life = ⊤ := N61_1.life_eq_top_of_legal hwp_leg hgood.2
          have hsq_pos : 0 < sq := Real.toNNReal_pos.2 (by exact_mod_cast q_p.2)
          have hsq_lt : (sq : ℝ≥0∞) < ζ_c ω := by change (sq : ℝ≥0∞) < (Q_c ω).life; rw [hlife]; exact ENNReal.coe_lt_top
          obtain ⟨-, -, -, -, -, -, hRF, hRu, hRY⟩ := hRω hsq_pos hsq_lt
          have hleg_u : (R_q.u ω).legal := by
            rw [hRu]
            exact ⟨(N15_1M.ready_reword_of_path hgood.2 (hlife ▸ ENNReal.coe_lt_top)).1,
              fun s' r' hr' => reword_word_one_cum_gt_neg_two hm_gt s_p.opp (Q_c ω) sq s' r' hr'⟩
          have hfull : ∀ᵐ z ∂paired k (R_q.u ω), (x_post ω, z) ∈ {p : ℝ × (Curve × HField) | p.1 ≠ 0 → realPt p.1 ∉ p.2.1.trace} := by
            by_cases hx0 : x_post ω = 0
            · exact ae_of_all _ fun _ h => (h hx0).elim
            · have hpolar := N5_3.ae_ordinary_word_polar hord hleg_u (x := x_post ω) (by rcases lt_or_gt_of_ne hx0 with hlt | hgt <;> [left; right] <;> assumption)
              rw [← N15_6.paired_fst hk.1 hleg_u.1] at hpolar
              exact (ae_of_ae_map measurable_fst.aemeasurable hpolar).mono fun z hz _ => hz
          have hmiss : x_post ω ≠ 0 → realPt (x_post ω) ∉ ((Q_c ω).liftedFuture sq).trace := by
            have := hω PUnit.unit hRF hleg_u.1 hfull; simpa only [hRY] using this
          intro h hh_good hAc_h hbr_h hsub_tr u v hu hv heq_uv hpre_out hu_in hu_notB ⟨t_v, htv_gt, htv_eq⟩
          have hgp : _ := by by_contra hn; exact hh_good.2 (hNg_sub ⟨hh_good.1, hn⟩)
          have ⟨hne, hmem⟩ := hxp h hh_good.1 hAc_h hbr_h
            ⟨hgp.1, hgp.2.1, hgp.2.2.1, hgp.2.2.2.1,
             hgp.2.2.2.2.2.1, hgp.2.2.2.2.2.2.1, hgp.2.2.2.2.2.2.2.1, hgp.2.2.2.2.2.2.2.2.1,
             hgp.2.2.2.2.2.2.2.2.2.2.2.2.1, hgp.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hgp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hgp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
             hgp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hgp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hgp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
             hgp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hgp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
             hgp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hgp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
             hgp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hgp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩
            hsub_tr u hu hpre_out hu_in hu_notB t_v htv_gt (htv_eq.trans heq_uv.symm)
          exact hmiss hne hmem
        have hall_c := ae_all_iff.2 fun q_p => ae_all_iff.2 fun n => ae_all_iff.2 fun r => hper_qnr q_p n r
        have hQc_m : Measurable Q_c := N4_6.measurable_stageOfC hC.1
        have hQ_law : P_c.map Q_c = stageLaw k w_p := by
          have hcoup_eq : P_c.map (fun ω => (Q_c ω, ω.2)) = coupled k w_p :=
            N2_3.isCoupledLaw_unique hk.1 hwp_ord (N2_3KK.isCoupledLaw_of_coupling hk.1 hwp_ord hC)
              (Classical.epsilon_spec (N2_3.exists_isCoupledLaw hk.1 hwp_ord))
          rw [← N15_6.coupled_fst hk.1 hwp_ord, ← hcoup_eq, Measure.map_map measurable_fst (hQc_m.prodMk measurable_snd)]; rfl
        have hall_chord : ∀ᵐ y_p ∂chordal k w_p,
            ∃ a_p : Stage, a_p.generated ∧ Continuous a_p.W ∧ a_p.W 0 = 0 ∧ a_p.life = ⊤ ∧ a_p.path = y_p ∧
              ∀ (q_p : {q : ℚ // 0 < q}) (n : ℕ) (r : {r : ℚ // StrongMarkov.cl (A_st h₀) s_A < (r : ℝ) ∧ (r : ℝ) < 1}),
                let sq : ℝ≥0 := (q_p.1 : ℝ).toNNReal
                ∀ (h : HField), h ∈ E_good → A_c h = c → p_c.branch (B_c h) = y_p →
                  (B_st h).track s_B ⊆ value '' (p_c.chart '' (pt '' a_p.track sq)) →
                  ∀ (u v : ℝ), u ∈ Ioo (r.1 : ℝ) 1 → v ∈ Ioo (0 : ℝ) 1 →
                    c.run u = (B_c h).run v →
                    (∀ t ∈ Ico (r.1 : ℝ) u, value (c.run t) ∉ f₀ h '' (K n ∩ H)) →
                    value (c.run u) ∈ f₀ h '' (K n ∩ H) →
                    value (c.run u) ∉ Restart.fillH (Restart.prefixSet (A_st h).η s_A (B_st h).η s_B) →
                    ¬ (∃ t_v : ℝ≥0, sq < t_v ∧ p_c.chart (pt (a_p.η t_v)) = (B_c h).run v) := by
          have hlaw_Qc : P_c.map (fun ω => (Q_c ω).path) = chordal k w_p := by
            change P_c.map (Stage.path ∘ Q_c) = (stageLaw k w_p).map Stage.path
            rw [← hQ_law, AEMeasurable.map_map_of_aemeasurable (PathMeasurable.aemeasurable_path hk.1 hwp_ord) hQc_m.aemeasurable]
          rw [← hlaw_Qc]
          have hgood_p := (N4_6LandingStop.ae_stageOfC_gen hk.1 hwp_ord hC).and (N4_6RestartGen.ae_good_stageOfC hk.1 hC)
          have hpath_aem : AEMeasurable (fun ω : Ω_c => (Q_c ω).path) P_c :=
            (PathMeasurable.aemeasurable_path hk.1 hwp_ord).comp_measurable (hQ_law ▸ hQc_m)
          exact AeFactor.ae_map_of_aemeasurable hpath_aem
            (by filter_upwards [hall_c, hgood_p] with ω hω ⟨hgen, hgd⟩
                exact ⟨Q_c ω, N4_6Gen.generated_of_mem hgen, hgen.1.1.1, hgen.1.2.1,
                  N61_1.life_eq_top_of_legal hwp_leg hgd.2, rfl, fun q_p n r h hE hAc hbr => hω q_p n r h hE hAc hbr⟩)
        rw [← hbr_law] at hall_chord
        filter_upwards [ae_of_ae_map (aemeasurable_branch_fst hcRead hp_c hp_s) hall_chord] with x ⟨a_p, hga_p, hWa_p, h0a_p, hla_p, hpa_p, hno⟩
        rintro ⟨⟨hh_good, hAc_h, hBc_h⟩, hU⟩
        simp only [mem_iUnion, mem_setOf_eq] at hU
        obtain ⟨n, r, hKne, hr_lt_u, hu_lt1, hu_tr, hcl_lt_r⟩ := hU
        let h := hinv x.2
        have hgp : _ := by by_contra hn; exact hh_good.2 (hNg_sub ⟨hh_good.1, hn⟩)
        let u := u_bad n r (c, x)
        obtain ⟨v, hv_icc, hv_eq⟩ := hu_tr
        have hA_same := cl_and_track_eq_of_path_eq
          hgp.2.2.2.2.2.1 hgp.2.2.2.2.2.2.1 hgp.2.2.2.2.2.2.2.1 hgp.2.2.2.2.2.2.2.2.1
          hga0 hW0 h00 hl0
          (hAc h ▸ hAc_h ▸ hc_simp) (hAc h ▸ hAc_h ▸ hc_half) (hAc h ▸ hAc_h ▸ hc_int)
          (by rw [← hAc h, hAc_h, ← hh₀_c, hAc h₀])
        -- For every `t ∈ Ico (r.1 : ℝ) 1`, `value (c.run t) ∈ H \ B h` and `g_bad (c, x) t = (f₀ h)⁻¹ (value (c.run t))`!
        have hgbad_inv : ∀ t ∈ Ico (r.1 : ℝ) 1,
            value (c.run t) ∈ H \ Restart.fillH (Restart.prefixSet (A_st h).η s_A (B_st h).η s_B) ∧
            g_bad (c, x) t = Function.invFunOn (f₀ h) H (value (c.run t)) := fun t ht => by
          have ht_oo : t ∈ Ioo (0 : ℝ) 1 := ⟨(StrongMarkov.cl_mem (A_st h) s_A).1.trans_lt (hcl_lt_r.trans_le ht.1), ht.2⟩
          obtain ⟨z_t, hzt_H, hzt_eq⟩ := hc_int ht_oo
          have hzt_notB : value (c.run t) ∉ Restart.fillH (Restart.prefixSet (A_st h).η s_A (B_st h).η s_B) := by
            have hcl_lt1 := StrongMarkov.cl_lt_one_of_life_top hgp.2.2.2.2.2.1 hgp.2.2.2.2.2.2.1 hgp.2.2.2.2.2.2.2.1 hgp.2.2.2.2.2.2.2.2.1 s_A
            have hX_sub : value '' (c.run '' Ico t 1) ⊆ H \ Restart.prefixSet (A_st h).η s_A (B_st h).η s_B := by
              rintro _ ⟨_, ⟨s', hs', rfl⟩, rfl⟩
              have hs_oo : s' ∈ Ioo (0 : ℝ) 1 := ⟨ht_oo.1.trans_le hs'.1, hs'.2⟩
              obtain ⟨z, hzH, hze⟩ := hc_int hs_oo
              refine ⟨by rw [hze]; exact hzH, ?_⟩
              rintro (h1 | h2)
              · have htr_A := track_eq_image_run_Icc hgp.2.2.2.2.2.1 hgp.2.2.2.2.2.2.1 hgp.2.2.2.2.2.2.2.1 hgp.2.2.2.2.2.2.2.2.1
                  (hAc h ▸ hAc_h ▸ hc_simp) (hAc h ▸ hAc_h ▸ hc_half) (hAc h ▸ hAc_h ▸ hc_int) s_A
                rw [htr_A, ← hAc h, hAc_h] at h1
                obtain ⟨_, ⟨u', hu', rfl⟩, hu_eq⟩ := h1
                have hfin_u : c.run u' ≠ pole := fun hp => by
                  have : u' = 1 := hc_simp.injOn ⟨hu'.1, hu'.2.trans hcl_lt1.le⟩ ⟨zero_le_one, le_rfl⟩ (hp.trans hc_half.2.1.symm)
                  linarith [hu'.2]
                have hrun_eq : c.run u' = c.run s' := by rw [← N74_1Full.pt_value hfin_u, hu_eq, hze]
                have := hc_simp.injOn ⟨hu'.1, hu'.2.trans hcl_lt1.le⟩ ⟨hs_oo.1.le, hs'.2.le⟩ hrun_eq
                linarith [hu'.2, hs'.1, hcl_lt_r, ht.1]
              · have hz_ne0 : z ≠ 0 := fun h0 => by rw [h0] at hzH; simp [H] at hzH
                exact Set.disjoint_left.1 hgp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
                  ⟨by rw [← hze]; exact h2, by rw [← hze]; exact hz_ne0⟩
                  ⟨c.run s', ⟨s', ⟨hs_oo.1.le, hs'.2.le⟩, rfl⟩, by rw [hze]; exact OnePoint.coe_ne_infty z, rfl⟩
            have hX_pre : IsPreconnected (value '' (c.run '' Ico t 1)) := by
              have hc_on : ContinuousOn (fun s' => value (c.run s')) (Ico t 1) := fun s' hs' => by
                obtain ⟨z, _, hze⟩ := hc_int ⟨ht_oo.1.trans_le hs'.1, hs'.2⟩
                exact (by rw [hze]; exact SphereRiemann.continuousAt_value _).comp_continuousWithinAt (N17_2Window.continuous_run c).continuousOn.continuousWithinAt
              simpa only [image_image] using isPreconnected_Ico.image _ hc_on
            have hX_unb : ¬ Bornology.IsBounded (value '' (c.run '' Ico t 1)) := by
              intro hbd; obtain ⟨R, hR⟩ := hbd.subset_closedBall (0 : ℂ)
              have hlim : Tendsto c.run (𝓝[<] (1 : ℝ)) (𝓝 pole) := by
                rw [← hc_half.2.1]; exact (N17_2Window.continuous_run c).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
              have hopen : IsOpen ((OnePoint.coe '' Metric.closedBall (0 : ℂ) R)ᶜ : Set Sph) :=
                (Metric.isCompact_closedBall (0 : ℂ) R |>.image OnePoint.continuous_coe).isClosed.isOpen_compl
              have hmem_p : pole ∈ ((OnePoint.coe '' Metric.closedBall (0 : ℂ) R)ᶜ : Set Sph) := by
                rintro ⟨w, _, hw⟩; exact OnePoint.coe_ne_infty w hw
              obtain ⟨s', hs1, hs2⟩ := ((hlim (hopen.mem_nhds hmem_p)).and (Ioo_mem_nhdsLT ht.2)).exists
              obtain ⟨z, _, hze⟩ := hc_int ⟨ht_oo.1.trans hs2.1, hs2.2⟩
              have hz_cb : z ∈ Metric.closedBall (0 : ℂ) R := by
                have := hR ⟨_, ⟨s', ⟨hs2.1.le, hs2.2⟩, rfl⟩, rfl⟩; rwa [hze] at this
              exact hs1 ⟨z, hz_cb, hze.symm⟩
            have hcl_pref : IsClosed (Restart.prefixSet (A_st h).η s_A (B_st h).η s_B) :=
              ((isCompact_Icc.image (N2_5.continuous_eta_of_generated hgp.2.2.2.2.2.1)).union
                (isCompact_Icc.image (N2_5.continuous_eta_of_generated hgp.2.2.2.2.2.2.2.2.2.2.2.2.1))).isClosed
            exact (HalfPlaneSep.subset_H_diff_fillH_of_not_isBounded hcl_pref hX_pre hX_unb hX_sub
              ⟨_, ⟨t, ⟨le_rfl, ht.2⟩, rfl⟩, rfl⟩).2
          have ht_D : value (c.run t) ∈ H \ Restart.fillH (Restart.prefixSet (A_st h).η s_A (B_st h).η s_B) :=
            ⟨by rw [hzt_eq]; exact hzt_H, hzt_notB⟩
          refine ⟨ht_D, ?_⟩
          have hmapG_eq : mapG (c, x) t = ConformalImage.mapOut (Restart.fillH (Restart.prefixSet (A_st h).η s_A (B_st h).η s_B)) (value (c.run t)) := by
            have hmo_c := (ConformalImage.isMapOut_mapOut hgp.1).1.1.continuousOn.continuousAt (hgp.1.isOpen.mem_nhds ht_D)
            have hgl := tendsto_gridPt (value (c.run t))
            have hlim : Tendsto (fun m => E_cor_m.indicator (fun h' =>
                ConformalImage.mapOut (Restart.fillH (Restart.prefixSet (S_L h').η (t_L : ℝ).toNNReal (S_R h').η (t_R : ℝ).toNNReal))
                  (gridPt m (value (c.run t)))) h) atTop
                (𝓝 (ConformalImage.mapOut (Restart.fillH (Restart.prefixSet (A_st h).η s_A (B_st h).η s_B)) (value (c.run t)))) :=
              (hmo_c.tendsto.comp hgl).congr' (Eventually.of_forall fun m => by
                simp only [indicator_of_mem hh_good.1, hB_same h])
            exact hlim.limUnder_eq
          obtain ⟨w_t, hw_H, hfw_eq⟩ := hgp.2.2.2.1.surjOn ht_D
          have hinv_eq : Function.invFunOn (f₀ h) H (value (c.run t)) = w_t := by
            rw [← hfw_eq]; exact hgp.2.2.2.1.injOn.leftInvOn_invFunOn hw_H
          rw [hinv_eq]
          have hmo := hgp.2.2.1 w_t hw_H
          have hu_lt := hgp.2.1
          have hne_u : uR_of h - uL_of h ≠ 0 := (sub_pos.2 hu_lt).ne'
          have hne_x : e.select g.x g.y - e.select g.y g.x ≠ 0 := (sub_pos.2 hxmin).ne'
          have haff_inv : (((e.select g.x g.y - e.select g.y g.x) / (uR_of h - uL_of h) : ℝ) : ℂ) *
              (ConformalImage.mapOut (Restart.fillH (Restart.prefixSet (A_st h).η s_A (B_st h).η s_B)) (f₀ h w_t) - (uL_of h : ℂ)) +
              (e.select g.y g.x : ℂ) = w_t := by
            rw [hmo]; push_cast; field_simp [hne_u, hne_x]; ring
          simp only [g_bad, h, dif_pos hu_lt, hmapG_eq, ← hfw_eq]; exact haff_inv
        have hgbad_cont : ContinuousOn (g_bad (c, x)) (Ico (r.1 : ℝ) 1) := by
          have hmo_c := (ConformalImage.isMapOut_mapOut hgp.1).1.1.continuousOn
          have hu_lt := hgp.2.1
          have hne_u : uR_of h - uL_of h ≠ 0 := (sub_pos.2 hu_lt).ne'
          have hne_x : e.select g.x g.y - e.select g.y g.x ≠ 0 := (sub_pos.2 hxmin).ne'
          have hinv_c : ContinuousOn (Function.invFunOn (f₀ h) H) (H \ Restart.fillH (Restart.prefixSet (A_st h).η s_A (B_st h).η s_B)) :=
            (((continuousOn_const.mul (hmo_c.sub continuousOn_const)).add continuousOn_const).congr fun z hz => by
              obtain ⟨w, hwH, rfl⟩ := hgp.2.2.2.1.surjOn hz
              rw [hgp.2.2.2.1.injOn.leftInvOn_invFunOn hwH, hgp.2.2.1 w hwH]; push_cast; field_simp [hne_u, hne_x]; ring)
          have hc_cont : ContinuousOn (fun t => value (c.run t)) (Ico (r.1 : ℝ) 1) := fun t ht => by
            obtain ⟨z_t, _, hzt_eq⟩ := hc_int ⟨(StrongMarkov.cl_mem (A_st h) s_A).1.trans_lt (hcl_lt_r.trans_le ht.1), ht.2⟩
            exact (by rw [hzt_eq]; exact SphereRiemann.continuousAt_value _).comp_continuousWithinAt
              (N17_2Window.continuous_run c).continuousOn.continuousWithinAt
          exact (hinv_c.comp hc_cont (fun t ht => (hgbad_inv t ht).1)).congr fun t ht => (hgbad_inv t ht).2
        have hu_oo : u ∈ Ioo (0 : ℝ) 1 := ⟨(StrongMarkov.cl_mem (A_st h) s_A).1.trans_lt (hcl_lt_r.trans hr_lt_u), hu_lt1⟩
        have hv_oo : v ∈ Ioo (0 : ℝ) 1 := by
          obtain ⟨z_u, hz_H, hz_eq⟩ := hc_int hu_oo
          refine ⟨lt_of_le_of_ne hv_icc.1 fun h0 => ?_, lt_of_le_of_ne hv_icc.2 fun h1 => ?_⟩
          · rw [← h0, hBc_h ▸ hgp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.1] at hv_eq
            have := OnePoint.coe_injective (hv_eq.trans hz_eq); rw [← this] at hz_H; simp [H] at hz_H
          · rw [h1, hBc_h ▸ hgp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2.1] at hv_eq
            exact OnePoint.infty_ne_coe _ (hv_eq.trans hz_eq)
        have hu_notB : value (c.run u) ∉ Restart.fillH (Restart.prefixSet (A_st h).η s_A (B_st h).η s_B) :=
          (hgbad_inv u ⟨hr_lt_u.le, hu_lt1⟩).1.2
        have hpre_out : ∀ t ∈ Ico (r.1 : ℝ) u, value (c.run t) ∉ f₀ h '' (K n ∩ H) := fun t ht ⟨w, ⟨hwK, hwH⟩, hweq⟩ => by
          have hgt_K : g_bad (c, x) t ∈ K n := by
            rw [(hgbad_inv t ⟨ht.1, ht.2.trans hu_lt1⟩).2, ← hweq, hgp.2.2.2.1.injOn.leftInvOn_invFunOn hwH]; exact hwK
          obtain ⟨q_b, hqb1, hqb2⟩ := exists_rat_btwn (show max (r.1 : ℝ) t < u from max_lt hr_lt_u ht.2)
          have hqb_mem : (q_b : ℝ) ∈ {b : ℝ | ∃ q' : ℚ, (r.1 : ℝ) < (q' : ℝ) ∧ (q' : ℝ) = b ∧ b < 1 ∧
              ∀ j : ℕ, ∃ q : ℚ, (r.1 : ℝ) ≤ (q : ℝ) ∧ (q : ℝ) ≤ b ∧ Metric.infDist (g_bad (c, x) q) (K n) < 1 / ((j : ℝ) + 1)} := by
            refine ⟨q_b, lt_of_le_of_lt (le_max_left _ _) hqb1, rfl, hqb2.trans hu_lt1, fun j => ?_⟩
            have hct := (Metric.continuous_infDist_pt (K n)).continuousAt.comp_continuousWithinAt
              (hgbad_cont.mono (fun s' hs' => ⟨hs'.1, hs'.2.trans_lt (hqb2.trans hu_lt1)⟩) t ⟨ht.1, (le_max_right _ _).trans hqb1.le⟩)
            obtain ⟨δ, hδ, hδ_sub⟩ := Metric.continuousWithinAt_iff.1 hct (1 / ((j : ℝ) + 1)) (by positivity)
            obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show max (r.1 : ℝ) (t - δ / 2) < min (q_b : ℝ) (t + δ / 2) from
              lt_min (max_lt (lt_of_le_of_lt (le_max_left _ _) hqb1) (by linarith [lt_of_le_of_lt (le_max_right _ _) hqb1]))
                (max_lt (by linarith [ht.1]) (by linarith)))
            have hq_icc : (q : ℝ) ∈ Icc (r.1 : ℝ) (q_b : ℝ) := ⟨(le_max_left _ _).trans hq1.le, hq2.le.trans (min_le_left _ _)⟩
            refine ⟨q, hq_icc.1, hq_icc.2, ?_⟩
            have hd := hδ_sub hq_icc (by rw [Real.dist_eq, abs_lt]; exact ⟨by linarith [le_max_right (r.1 : ℝ) (t - δ / 2)], by linarith [min_le_right (q_b : ℝ) (t + δ / 2)]⟩)
            rw [Metric.infDist_zero_of_mem hgt_K, Real.dist_eq, sub_zero, abs_of_nonneg Metric.infDist_nonneg] at hd; exact hd
          have hle := csInf_le ⟨(r.1 : ℝ), fun b hb => by rcases hb with rfl | ⟨q', hq', rfl, _, _⟩; exact_mod_cast r.2.2.le; exact hq'.le⟩
            (mem_insert_of_mem _ hqb_mem)
          linarith
        have hu_in : value (c.run u) ∈ f₀ h '' (K n ∩ H) := by
          -- Since `u = u_bad n r (c, x) < 1`, for every `m`, pick `b_m ∈ (u, min 1 (u + 1/(m+1)))` in the sInf set,
          -- giving `q_m ∈ [r.1, b_m]` with `infDist (g_bad (c, x) q_m) (K n) < 1/(m+1)`; any limit point `t₀ ∈ [r.1, u]`
          -- satisfies `g_bad (c, x) t₀ ∈ K n`, hence `t₀ = u` by `hpre_out`!
          have hseq : ∀ m : ℕ, ∃ q : ℚ, (q : ℝ) ∈ Icc (r.1 : ℝ) (min 1 (u + 1 / ((m : ℝ) + 1))) ∧
              Metric.infDist (g_bad (c, x) q) (K n) < 1 / ((m : ℝ) + 1) := fun m => by
            obtain ⟨b, hb_mem, hb_lt⟩ := exists_lt_of_csInf_lt (insert_nonempty _ _)
              (show u < min 1 (u + 1 / ((m : ℝ) + 1)) from lt_min hu_lt1 (by linarith [show (0 : ℝ) < 1 / ((m : ℝ) + 1) by positivity]))
            rcases hb_mem with rfl | ⟨q_b, _, rfl, _, hall⟩
            · exact absurd (lt_of_lt_of_le hb_lt (min_le_left _ _)) (lt_irrefl 1)
            · obtain ⟨q, h1, h2, hd⟩ := hall m; exact ⟨q, ⟨h1, h2.trans hb_lt.le⟩, hd⟩
          choose q_m hqm_in hqm_d using hseq
          obtain ⟨w_u, hw_H, hwu_eq⟩ := hgp.2.2.2.1.surjOn (hgbad_inv u ⟨hr_lt_u.le, hu_lt1⟩).1
          have hgu_eq : g_bad (c, x) u = w_u := (hgbad_inv u ⟨hr_lt_u.le, hu_lt1⟩).2.trans
            (by rw [← hwu_eq]; exact hgp.2.2.2.1.injOn.leftInvOn_invFunOn hw_H)
          -- Bound `q_m` inside compact `Icc r.1 ((u + 1) / 2)` for all large `m`!
          obtain ⟨M, hM⟩ := exists_nat_one_div_lt (show 0 < (1 - u) / 2 by linarith)
          have hqm_in' : ∀ m : ℕ, (q_m (m + M) : ℝ) ∈ Icc (r.1 : ℝ) ((u + 1) / 2) := fun m =>
            ⟨(hqm_in (m + M)).1, (hqm_in (m + M)).2.trans ((min_le_right _ _).trans (by
              have : 1 / (((m + M : ℕ) : ℝ) + 1) ≤ 1 / ((M : ℝ) + 1) :=
                one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right (Nat.le_add_left M m) 1)
              linarith))⟩
          obtain ⟨t₀, ht₀_in, φ, hφ_mono, hφ_lim⟩ := isCompact_Icc.tendsto_subseq hqm_in'
          have ht₀_le_u : t₀ ≤ u :=
            le_of_tendsto_of_tendsto' hφ_lim (by simpa using (tendsto_const_nhds (x := u)).add
              (tendsto_one_div_add_atTop_nhds_zero_nat.comp ((hφ_mono.tendsto_atTop).atTop_add tendsto_const_nhds)))
              (fun j => (hqm_in (φ j + M)).2.trans (min_le_right _ _))
          have hlim_d : Tendsto (fun j => Metric.infDist (g_bad (c, x) (q_m (φ j + M))) (K n)) atTop (𝓝 (Metric.infDist (g_bad (c, x) t₀) (K n))) :=
            ((Metric.continuous_infDist_pt (K n)).continuousAt.comp_continuousWithinAt
              (hgbad_cont.mono (fun s' hs' => ⟨hs'.1, hs'.2.trans_lt (by linarith)⟩) t₀ ht₀_in)).tendsto.comp
              (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hφ_lim (Eventually.of_forall fun j => hqm_in' (φ j)))
          have hlim_0 : Tendsto (fun j => Metric.infDist (g_bad (c, x) (q_m (φ j + M))) (K n)) atTop (𝓝 0) :=
            squeeze_zero (fun _ => Metric.infDist_nonneg) (fun j => (hqm_d (φ j + M)).le.trans
              (one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right ((hφ_mono.id_le j).trans (Nat.le_add_right _ M)) 1)))
              tendsto_one_div_add_atTop_nhds_zero_nat
          have ht₀_K : g_bad (c, x) t₀ ∈ K n := ((hKc n).mem_iff_infDist_zero hKne).2 (tendsto_nhds_unique hlim_d hlim_0)
          have ht₀_eq_u : t₀ = u := eq_of_le_of_not_lt ht₀_le_u fun hlt => by
            obtain ⟨w₀, hw₀_H, hw₀_eq⟩ := hgp.2.2.2.1.surjOn (hgbad_inv t₀ ⟨ht₀_in.1, hlt.trans hu_lt1⟩).1
            have hg0 := (hgbad_inv t₀ ⟨ht₀_in.1, hlt.trans hu_lt1⟩).2.trans (by rw [← hw₀_eq]; exact hgp.2.2.2.1.injOn.leftInvOn_invFunOn hw₀_H)
            exact hpre_out t₀ ⟨ht₀_in.1, hlt⟩ ⟨w₀, ⟨hg0 ▸ ht₀_K, hw₀_H⟩, hw₀_eq⟩
          exact ⟨w_u, ⟨by rw [← hgu_eq, ← ht₀_eq_u]; exact ht₀_K, hw_H⟩, hwu_eq⟩
        obtain ⟨q_p, hqp_pos, hsub_tr, t_v, htv_gt, htv_eq⟩ :=
          exists_rat_pocket_cap_between_track_and_contact hsB hga_p hWa_p h0a_p hla_p (hBc_h ▸ hpa_p)
            hgp.2.2.2.2.2.2.2.2.2.2.2.2.1 hgp.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hgp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
            hgp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hgp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
            hgp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hgp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
            hgp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hgp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
            hgp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 hp_c hp_s hp0 hp1 hv_oo (hv_eq.symm.trans (by rw [hBc_h])) hu_notB
        exact hno ⟨q_p, hqp_pos⟩ n ⟨r.1, by rw [← hA_same.1]; exact hcl_lt_r, by exact_mod_cast r.2.2⟩
          h hh_good hAc_h (hBc_h.symm ▸ hpa_p.symm) hsub_tr u v ⟨hr_lt_u, hu_lt1⟩ hv_oo
          (by rw [hBc_h]; exact hv_eq.symm) hpre_out hu_in hu_notB ⟨t_v, htv_gt, htv_eq⟩
      · refine ae_of_all _ fun x ⟨⟨hh_good, hAc_h, _⟩, _⟩ => hex_c ⟨hinv x.2, hh_good, hAc_h⟩
    -- Integrate `hfiber_zero` via `integrate_readsSecond_fiber_ae`!
    have hEgood_ae : ∀ᵐ h ∂P_ref.restrict E_cor_m, _ := by
      filter_upwards [hgeom_side, (ae_restrict_iff' hEcor_m).2 (measure_eq_zero_iff_ae_notMem.1 hNg_zero |>.mono fun h hn _ => hn)]
        with h hG hnotN; exact ⟨hG, hnotN⟩
    refine integrate_readsSecond_fiber_ae hGiven hEcor_m hEgood_ae hBad_m ?_ hfiber_zero
    intro h hE ⟨hG, hnotN⟩ hnotT
    push_neg at hnotT
    obtain ⟨n, u, v, hu, hv, heq_uv, hu_notB, hret⟩ := hnotT
    obtain ⟨l, hl, hl_sub⟩ := mem_nhdsLT_iff_exists_Ioo_subset.1 hret.2
    have hcl_lt_u : StrongMarkov.cl (A_st h) s_A < u := by
      by_contra hge; push_neg at hge
      obtain ⟨t, ht_le, ht_eq⟩ := exists_eta_le_of_le_cl hG.2.2.2.2.2.1 hG.2.2.2.2.2.2.1 hG.2.2.2.2.2.2.2.1
        hG.2.2.2.2.2.2.2.2.1 (hAc h ▸ hG.2.2.2.2.2.2.2.2.2.1) hge hu.1
      have hzH : value ((A_c h).run u) ∈ H := by
        obtain ⟨z, hzH, hze⟩ := hG.2.2.2.2.2.2.2.2.2.2.2.1 hu; rw [hze]; exact hzH
      exact hu_notB (Restart.subset_fillH ⟨hzH, Or.inl ⟨t, ⟨zero_le, ht_le⟩, by rw [hAc h, ht_eq]; rfl⟩⟩)
    obtain ⟨r, hr1, hr2⟩ := exists_rat_btwn (show max (StrongMarkov.cl (A_st h) s_A) l < u from max_lt hcl_lt_u hl)
    have hr_pos : 0 < (r : ℝ) := lt_of_le_of_lt (StrongMarkov.cl_mem (A_st h) s_A).1 (lt_of_le_of_lt (le_max_left _ _) hr1)
    have hr_lt1 : (r : ℝ) < 1 := hr2.trans hu.2
    let r_sub : {r : ℚ // 0 < r ∧ r < 1} := ⟨r, by exact_mod_cast hr_pos, by exact_mod_cast hr_lt1⟩
    -- Prove `u_bad n r_sub (A_c h, (B_c h, hB h)) = u`!
    have hubad_eq_u : u_bad n r_sub (A_c h, (B_c h, hB h)) = u := by
      have hg_inv : ∀ t ∈ Ico (r : ℝ) 1, value ((A_c h).run t) ∈ H \ Restart.fillH (Restart.prefixSet (A_st h).η s_A (B_st h).η s_B) ∧
          g_bad (A_c h, (B_c h, hB h)) t = Function.invFunOn (f₀ h) H (value ((A_c h).run t)) := fun t ht => by
        have ht_oo : t ∈ Ioo (0 : ℝ) 1 := ⟨(StrongMarkov.cl_mem (A_st h) s_A).1.trans_lt ((lt_of_le_of_lt (le_max_left _ _) hr1).trans_le ht.1), ht.2⟩
        obtain ⟨z_t, hzt_H, hzt_eq⟩ := hG.2.2.2.2.2.2.2.2.2.2.2.1 ht_oo
        have hzt_notB : value ((A_c h).run t) ∉ Restart.fillH (Restart.prefixSet (A_st h).η s_A (B_st h).η s_B) := by
          have hcl_lt1 := StrongMarkov.cl_lt_one_of_life_top hG.2.2.2.2.2.1 hG.2.2.2.2.2.2.1 hG.2.2.2.2.2.2.2.1 hG.2.2.2.2.2.2.2.2.1 s_A
          have hX_sub : value '' ((A_c h).run '' Ico t 1) ⊆ H \ Restart.prefixSet (A_st h).η s_A (B_st h).η s_B := by
            rintro _ ⟨_, ⟨s', hs', rfl⟩, rfl⟩
            have hs_oo : s' ∈ Ioo (0 : ℝ) 1 := ⟨ht_oo.1.trans_le hs'.1, hs'.2⟩
            obtain ⟨z, hzH, hze⟩ := hG.2.2.2.2.2.2.2.2.2.2.2.1 hs_oo
            refine ⟨by rw [hze]; exact hzH, ?_⟩
            rintro (h1 | h2)
            · have htr_A := track_eq_image_run_Icc hG.2.2.2.2.2.1 hG.2.2.2.2.2.2.1 hG.2.2.2.2.2.2.2.1 hG.2.2.2.2.2.2.2.2.1
                (hAc h ▸ hG.2.2.2.2.2.2.2.2.2.1) (hAc h ▸ hG.2.2.2.2.2.2.2.2.2.2.1) (hAc h ▸ hG.2.2.2.2.2.2.2.2.2.2.2.1) s_A
              rw [htr_A, ← hAc h] at h1
              obtain ⟨_, ⟨u', hu', rfl⟩, hu_eq⟩ := h1
              have hfin_u : (A_c h).run u' ≠ pole := fun hp => by
                have : u' = 1 := hG.2.2.2.2.2.2.2.2.2.1.injOn ⟨hu'.1, hu'.2.trans hcl_lt1.le⟩ ⟨zero_le_one, le_rfl⟩ (hp.trans hG.2.2.2.2.2.2.2.2.2.2.1.2.1.symm)
                linarith [hu'.2]
              have hrun_eq : (A_c h).run u' = (A_c h).run s' := by rw [← N74_1Full.pt_value hfin_u, hu_eq, hze]
              have := hG.2.2.2.2.2.2.2.2.2.1.injOn ⟨hu'.1, hu'.2.trans hcl_lt1.le⟩ ⟨hs_oo.1.le, hs'.2.le⟩ hrun_eq
              linarith [hu'.2, hs'.1, le_max_left (StrongMarkov.cl (A_st h) s_A) l, hr1, ht.1]
            · have hz_ne0 : z ≠ 0 := fun h0 => by rw [h0] at hzH; simp [H] at hzH
              exact Set.disjoint_left.1 hG.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
                ⟨by rw [← hze]; exact h2, by rw [← hze]; exact hz_ne0⟩
                ⟨(A_c h).run s', ⟨s', ⟨hs_oo.1.le, hs'.2.le⟩, rfl⟩, by rw [hze]; exact OnePoint.coe_ne_infty z, rfl⟩
          have hX_pre : IsPreconnected (value '' ((A_c h).run '' Ico t 1)) := by
            have hc_on : ContinuousOn (fun s' => value ((A_c h).run s')) (Ico t 1) := fun s' hs' => by
              obtain ⟨z, _, hze⟩ := hG.2.2.2.2.2.2.2.2.2.2.2.1 ⟨ht_oo.1.trans_le hs'.1, hs'.2⟩
              exact (by rw [hze]; exact SphereRiemann.continuousAt_value _).comp_continuousWithinAt (N17_2Window.continuous_run (A_c h)).continuousOn.continuousWithinAt
            simpa only [image_image] using isPreconnected_Ico.image _ hc_on
          have hX_unb : ¬ Bornology.IsBounded (value '' ((A_c h).run '' Ico t 1)) := by
            intro hbd; obtain ⟨R, hR⟩ := hbd.subset_closedBall (0 : ℂ)
            have hlim : Tendsto (A_c h).run (𝓝[<] (1 : ℝ)) (𝓝 pole) := by
              rw [← hG.2.2.2.2.2.2.2.2.2.2.1.2.1]; exact (N17_2Window.continuous_run (A_c h)).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
            have hopen : IsOpen ((OnePoint.coe '' Metric.closedBall (0 : ℂ) R)ᶜ : Set Sph) :=
              (Metric.isCompact_closedBall (0 : ℂ) R |>.image OnePoint.continuous_coe).isClosed.isOpen_compl
            have hmem_p : pole ∈ ((OnePoint.coe '' Metric.closedBall (0 : ℂ) R)ᶜ : Set Sph) := by
              rintro ⟨w, _, hw⟩; exact OnePoint.coe_ne_infty w hw
            obtain ⟨s', hs1, hs2⟩ := ((hlim (hopen.mem_nhds hmem_p)).and (Ioo_mem_nhdsLT ht.2)).exists
            obtain ⟨z, _, hze⟩ := hG.2.2.2.2.2.2.2.2.2.2.2.1 ⟨ht_oo.1.trans hs2.1, hs2.2⟩
            have hz_cb : z ∈ Metric.closedBall (0 : ℂ) R := by
              have := hR ⟨_, ⟨s', ⟨hs2.1.le, hs2.2⟩, rfl⟩, rfl⟩; rwa [hze] at this
            exact hs1 ⟨z, hz_cb, hze.symm⟩
          have hcl_pref : IsClosed (Restart.prefixSet (A_st h).η s_A (B_st h).η s_B) :=
            ((isCompact_Icc.image (N2_5.continuous_eta_of_generated hG.2.2.2.2.2.1)).union
              (isCompact_Icc.image (N2_5.continuous_eta_of_generated hG.2.2.2.2.2.2.2.2.2.2.2.2.1))).isClosed
          exact (HalfPlaneSep.subset_H_diff_fillH_of_not_isBounded hcl_pref hX_pre hX_unb hX_sub
            ⟨_, ⟨t, ⟨le_rfl, ht.2⟩, rfl⟩, rfl⟩).2
        have ht_D : value ((A_c h).run t) ∈ H \ Restart.fillH (Restart.prefixSet (A_st h).η s_A (B_st h).η s_B) :=
          ⟨by rw [hzt_eq]; exact hzt_H, hzt_notB⟩
        refine ⟨ht_D, ?_⟩
        have hmapG_eq : mapG (A_c h, (B_c h, hB h)) t =
            ConformalImage.mapOut (Restart.fillH (Restart.prefixSet (A_st h).η s_A (B_st h).η s_B)) (value ((A_c h).run t)) := by
          have hmo_c := (ConformalImage.isMapOut_mapOut hG.1).1.1.continuousOn.continuousAt (hG.1.isOpen.mem_nhds ht_D)
          exact ((hmo_c.tendsto.comp (tendsto_gridPt _)).congr' (Eventually.of_forall fun m => by
            simp only [hinv_eq, indicator_of_mem hE, hB_same h])).limUnder_eq
        obtain ⟨w_t, hw_H, hfw_eq⟩ := hG.2.2.2.1.surjOn ht_D
        have hinv_f : Function.invFunOn (f₀ h) H (value ((A_c h).run t)) = w_t := by
          rw [← hfw_eq]; exact hG.2.2.2.1.injOn.leftInvOn_invFunOn hw_H
        rw [hinv_f]
        have hmo := hG.2.2.1 w_t hw_H
        have hu_lt := hG.2.1
        have hne_u : uR_of h - uL_of h ≠ 0 := (sub_pos.2 hu_lt).ne'
        have hne_x : e.select g.x g.y - e.select g.y g.x ≠ 0 := (sub_pos.2 hxmin).ne'
        have haff_inv : (((e.select g.x g.y - e.select g.y g.x) / (uR_of h - uL_of h) : ℝ) : ℂ) *
            (ConformalImage.mapOut (Restart.fillH (Restart.prefixSet (A_st h).η s_A (B_st h).η s_B)) (f₀ h w_t) - (uL_of h : ℂ)) +
            (e.select g.y g.x : ℂ) = w_t := by
          rw [hmo]; push_cast; field_simp [hne_u, hne_x]; ring
        simp only [g_bad, hinv_eq, dif_pos hu_lt, hmapG_eq, ← hfw_eq]; exact haff_inv
      have hg_cont : ContinuousOn (g_bad (A_c h, (B_c h, hB h))) (Ico (r : ℝ) 1) := by
        have hmo_c := (ConformalImage.isMapOut_mapOut hG.1).1.1.continuousOn
        have hu_lt := hG.2.1
        have hne_u : uR_of h - uL_of h ≠ 0 := (sub_pos.2 hu_lt).ne'
        have hne_x : e.select g.x g.y - e.select g.y g.x ≠ 0 := (sub_pos.2 hxmin).ne'
        have hinv_c : ContinuousOn (Function.invFunOn (f₀ h) H) (H \ Restart.fillH (Restart.prefixSet (A_st h).η s_A (B_st h).η s_B)) :=
          (((continuousOn_const.mul (hmo_c.sub continuousOn_const)).add continuousOn_const).congr fun z hz => by
            obtain ⟨w, hwH, rfl⟩ := hG.2.2.2.1.surjOn hz
            rw [hG.2.2.2.1.injOn.leftInvOn_invFunOn hwH, hG.2.2.1 w hwH]; push_cast; field_simp [hne_u, hne_x]; ring)
        have hc_cont : ContinuousOn (fun t => value ((A_c h).run t)) (Ico (r : ℝ) 1) := fun t ht => by
          obtain ⟨z_t, _, hzt_eq⟩ := hG.2.2.2.2.2.2.2.2.2.2.2.1 ⟨(StrongMarkov.cl_mem (A_st h) s_A).1.trans_lt ((lt_of_le_of_lt (le_max_left _ _) hr1).trans_le ht.1), ht.2⟩
          exact (by rw [hzt_eq]; exact SphereRiemann.continuousAt_value _).comp_continuousWithinAt
            (N17_2Window.continuous_run (A_c h)).continuousOn.continuousWithinAt
        exact (hinv_c.comp hc_cont (fun t ht => (hg_inv t ht).1)).congr fun t ht => (hg_inv t ht).2
      obtain ⟨w_u, ⟨hwu_K, hwu_H⟩, hwu_eq⟩ := hret.1
      have hgu_K : g_bad (A_c h, (B_c h, hB h)) u ∈ K n := by
        rw [(hg_inv u ⟨hr2.le, hu.2⟩).2, ← hwu_eq, hG.2.2.2.1.injOn.leftInvOn_invFunOn hwu_H]; exact hwu_K
      have hKne : (K n).Nonempty := ⟨_, hgu_K⟩
      refine le_antisymm ?_ (le_csInf (insert_nonempty _ _) ?_)
      · by_contra hgt; push_neg at hgt
        obtain ⟨q_b, hqb1, hqb2⟩ := exists_rat_btwn (show u < min 1 (u_bad n r_sub (A_c h, (B_c h, hB h))) from lt_min hu.2 hgt)
        have hqb_mem : (q_b : ℝ) ∈ {b : ℝ | ∃ q' : ℚ, (r : ℝ) < (q' : ℝ) ∧ (q' : ℝ) = b ∧ b < 1 ∧
            ∀ j : ℕ, ∃ q : ℚ, (r : ℝ) ≤ (q : ℝ) ∧ (q : ℝ) ≤ b ∧ Metric.infDist (g_bad (A_c h, (B_c h, hB h)) q) (K n) < 1 / ((j : ℝ) + 1)} := by
          refine ⟨q_b, hr2.trans hqb1, rfl, hqb2.trans_le (min_le_left _ _), fun j => ?_⟩
          have hct := (Metric.continuous_infDist_pt (K n)).continuousAt.comp_continuousWithinAt
            (hg_cont.mono (fun s' hs' => ⟨hs'.1, hs'.2.trans_lt (hqb2.trans_le (min_le_left _ _))⟩) u ⟨hr2.le, hqb1.le⟩)
          obtain ⟨δ, hδ, hδ_sub⟩ := Metric.continuousWithinAt_iff.1 hct (1 / ((j : ℝ) + 1)) (by positivity)
          obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show max (r : ℝ) (u - δ / 2) < min (q_b : ℝ) (u + δ / 2) from
            lt_min (max_lt (hr2.trans hqb1) (by linarith)) (max_lt (by linarith [hr2]) (by linarith)))
          have hq_icc : (q : ℝ) ∈ Icc (r : ℝ) (q_b : ℝ) := ⟨(le_max_left _ _).trans hq1.le, hq2.le.trans (min_le_left _ _)⟩
          refine ⟨q, hq_icc.1, hq_icc.2, ?_⟩
          have hd := hδ_sub hq_icc (by rw [Real.dist_eq, abs_lt]; exact ⟨by linarith [le_max_right (r : ℝ) (u - δ / 2)], by linarith [min_le_right (q_b : ℝ) (u + δ / 2)]⟩)
          rw [Metric.infDist_zero_of_mem hgu_K, Real.dist_eq, sub_zero, abs_of_nonneg Metric.infDist_nonneg] at hd; exact hd
        have hle := csInf_le ⟨(r : ℝ), fun b hb => by rcases hb with rfl | ⟨q', hq', rfl, _, _⟩; exact hr_lt1.le; exact hq'.le⟩ (mem_insert_of_mem _ hqb_mem)
        linarith [hqb2.trans_le (min_le_right _ _)]
      · rintro b (rfl | ⟨q_b, hqb_r, rfl, hqb_1, hall⟩)
        · exact hu.2.le
        · by_contra hlt; push_neg at hlt
          choose q_j hqj_in hqj_d using fun j => by obtain ⟨q, h1, h2, hd⟩ := hall j; exact ⟨q, ⟨h1, h2⟩, hd⟩
          obtain ⟨t₀, ht₀_in, φ, hφ_mono, hφ_lim⟩ := isCompact_Icc.tendsto_subseq hqj_in
          have hlim_d : Tendsto (fun j => Metric.infDist (g_bad (A_c h, (B_c h, hB h)) (q_j (φ j))) (K n)) atTop
              (𝓝 (Metric.infDist (g_bad (A_c h, (B_c h, hB h)) t₀) (K n))) :=
            ((Metric.continuous_infDist_pt (K n)).continuousAt.comp_continuousWithinAt
              (hg_cont.mono (fun s' hs' => ⟨hs'.1, hs'.2.trans_lt hqb_1⟩) t₀ ht₀_in)).tendsto.comp
              (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hφ_lim (Eventually.of_forall fun j => hqj_in (φ j)))
          have hlim_0 : Tendsto (fun j => Metric.infDist (g_bad (A_c h, (B_c h, hB h)) (q_j (φ j))) (K n)) atTop (𝓝 0) :=
            squeeze_zero (fun _ => Metric.infDist_nonneg) (fun j => (hqj_d (φ j)).le.trans
              (one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right (hφ_mono.id_le j) 1)))
              tendsto_one_div_add_atTop_nhds_zero_nat
          have ht₀_K : g_bad (A_c h, (B_c h, hB h)) t₀ ∈ K n := ((hKc n).mem_iff_infDist_zero hKne).2 (tendsto_nhds_unique hlim_d hlim_0)
          obtain ⟨w₀, hw₀_H, hw₀_eq⟩ := hG.2.2.2.1.surjOn (hg_inv t₀ ⟨ht₀_in.1, ht₀_in.2.trans_lt hqb_1⟩).1
          have hg0 := (hg_inv t₀ ⟨ht₀_in.1, ht₀_in.2.trans_lt hqb_1⟩).2.trans (by rw [← hw₀_eq]; exact hG.2.2.2.1.injOn.leftInvOn_invFunOn hw₀_H)
          exact hl_sub ⟨lt_of_lt_of_le (lt_of_le_of_lt (le_max_right _ _) hr1) ht₀_in.1, ht₀_in.2.trans_lt hlt⟩
            ⟨w₀, ⟨hg0 ▸ ht₀_K, hw₀_H⟩, hw₀_eq⟩
    refine ⟨⟨⟨hE, hnotN⟩, by simp [hinv_eq], by simp [hinv_eq]⟩, ?_⟩
    simp only [mem_iUnion, mem_setOf_eq]
    have hKne : (K n).Nonempty := by obtain ⟨w, ⟨hwK, _⟩, _⟩ := hret.1; exact ⟨w, hwK⟩
    exact ⟨n, r_sub, hKne, by simpa [hubad_eq_u] using hr2, by simpa [hubad_eq_u] using hu.2,
      by rw [hubad_eq_u]; exact ⟨v, ⟨hv.1.le, hv.2.le⟩, heq_uv.symm⟩,
      by simpa [hinv_eq] using lt_of_le_of_lt (le_max_left _ _) hr1⟩
  -- Apply `hone_side` to BOTH `(S_L, S_R)` (via `h53.1`) AND `(S_R, S_L)` (via `h53.2`)!
  have hSL_m : Measurable S_L := N62_4.measurable_uniformStageGraph.comp (measurable_const.prodMk measurable_id)
  have hSR_m : Measurable S_R := N62_4.measurable_uniformStageGraph.comp (measurable_const.prodMk (N25_2.measurable_add_fld _))
  have hL_m : Measurable L := (N15_6.fieldGraph_graphPath hk.1 hwL_leg.1).1
  have hR_m : Measurable R := (N15_6.fieldGraph_graphPath hk.1 hwR_leg.1).1.comp (N25_2.measurable_add_fld _)
  have h1 := hone_side S_L S_R L R (fun h => shift h (-d)) (fun h' => shift h' d) .right (refWordR k d)
    (t_L : ℝ).toNNReal (t_R : ℝ).toNNReal (Real.toNNReal_pos.2 htL) (Real.toNNReal_pos.2 htR)
    hSL_m hL_m hR_m
    (N25_2.measurable_add_fld _) (fun h => by simp [N25_2Pin.shift_shift])
    (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun r hr => by simp [refWordR, Word.one, Word.cum, hr]) h53.1
    hf₀_det_tracks
    (by filter_upwards [hEcor_geom] with h hp
        obtain ⟨hact, hB_h, hu_lt, hmo_f₀, hf₀_bij, hf₀_c, ⟨f_ext, hfext_c, hfext_eq, hfext_L, hfext_R⟩,
          hgaL, hWL, h0L, hlL, hsaL, hhL, hintL, hgaR, hWR, h0R, hlR, hsaR, hhR, hintR, hLR, hRL⟩ := hp
        have htips := tendsto_mapOut_at_tip_of_twoSlit hxmin hu_lt (Real.toNNReal_pos.2 htL) (Real.toNNReal_pos.2 htR)
          hB_h rfl (by simpa [Real.coe_toNNReal _ htL.le, Real.coe_toNNReal _ htR.le] using hact)
          hgaL hWL h0L hlL hsaL hhL hintL hgaR hWR h0R hlR hsaR hhR hintR hLR hRL hf₀_bij hmo_f₀ hfext_c hfext_eq hfext_L hfext_R
        refine ⟨hB_h, hu_lt, hmo_f₀, hf₀_bij, hf₀_c,
          hgaL, hWL, h0L, hlL, hsaL, hhL, hintL,
          hgaR, hWR, h0R, hlR, hsaR, hhR, hintR,
          hLR, hRL, hact.2.2.2.1, hact.2.2.1, htips.1, htips.2, ?_⟩
        intro z ⟨r, hr, hreq⟩ hz0
        rcases eq_or_lt_of_le hr.1 with rfl | hrpos
        · have h0e : (S_R h).η 0 = 0 := by have := hgaR.1.2.1; rwa [h0R] at this
          exact (hz0 (hreq.symm.trans h0e)).elim
        · rw [← hreq]; exact eta_mem_H_of_pos hgaR hWR h0R hlR hsaR hhR hintR hrpos)
  have h2 := hone_side S_R S_L R L id id .left (refWordL k d)
    (t_R : ℝ).toNNReal (t_L : ℝ).toNNReal (Real.toNNReal_pos.2 htR) (Real.toNNReal_pos.2 htL)
    hSR_m hR_m hL_m
    measurable_id (fun _ => rfl)
    (fun _ => rfl) (fun _ => rfl)
    (fun h => fillH_prefixSet_comm (S_R h).η (S_L h).η (t_R : ℝ).toNNReal (t_L : ℝ).toNNReal)
    (fun r hr => by simp [refWordL, Word.one, Word.cum, hr]) h53.2
    (fun h₁ h₂ h1 h2 hR hL => hf₀_det_tracks h₁ h₂ h1 h2 hL hR)
    (by filter_upwards [hEcor_geom] with h hp
        obtain ⟨hact, hB_h, hu_lt, hmo_f₀, hf₀_bij, hf₀_c, ⟨f_ext, hfext_c, hfext_eq, hfext_L, hfext_R⟩,
          hgaL, hWL, h0L, hlL, hsaL, hhL, hintL, hgaR, hWR, h0R, hlR, hsaR, hhR, hintR, hLR, hRL⟩ := hp
        have htips := tendsto_mapOut_at_tip_of_twoSlit hxmin hu_lt (Real.toNNReal_pos.2 htL) (Real.toNNReal_pos.2 htR)
          hB_h rfl (by simpa [Real.coe_toNNReal _ htL.le, Real.coe_toNNReal _ htR.le] using hact)
          hgaL hWL h0L hlL hsaL hhL hintL hgaR hWR h0R hlR hsaR hhR hintR hLR hRL hf₀_bij hmo_f₀ hfext_c hfext_eq hfext_L hfext_R
        have hcomm := fillH_prefixSet_comm (S_L h).η (S_R h).η (t_L : ℝ).toNNReal (t_R : ℝ).toNNReal
        rw [← hcomm]
        refine ⟨hB_h, hu_lt, hmo_f₀, hf₀_bij, hf₀_c,
          hgaR, hWR, h0R, hlR, hsaR, hhR, hintR,
          hgaL, hWL, h0L, hlL, hsaL, hhL, hintL,
          hRL, hLR, hact.2.2.2.2.1, hact.2.2.1.symm, htips.2, htips.1, ?_⟩
        intro z ⟨r, hr, hreq⟩ hz0
        rcases eq_or_lt_of_le hr.1 with rfl | hrpos
        · have h0e : (S_L h).η 0 = 0 := by have := hgaL.1.2.1; rwa [h0L] at this
          exact (hz0 (hreq.symm.trans h0e)).elim
        · rw [← hreq]; exact eta_mem_H_of_pos hgaL hWL h0L hlL hsaL hhL hintL hrpos)
  filter_upwards [h1, h2] with h hh1 hh2 n u v hu hv heq_uv hu_notB
  have hcomm := fillH_prefixSet_comm (S_L h).η (S_R h).η (t_L : ℝ).toNNReal (t_R : ℝ).toNNReal
  exact ⟨hh1 n u v hu hv heq_uv hu_notB,
    hh2 n v u hv hu heq_uv.symm (by rwa [← hcomm, ← heq_uv])⟩

/-! ### 5. Complete `href_order` on `P_ref.restrict E_cor_m` (`ref_corridor_order`) -/

/-- **All five `gateOrder` clauses (`href_order`) on `P_ref.restrict E_cor_m`**:
Combines `ae_ref_corridor_graph_eq`, `pasted_onSide_and_signed`, conformal secant transport
(`slit_support_end_lift`/`slit_tip_secant_eq`/`slit_future_secant_eq`/`sector_diff_invariant`),
`ae_noCommonSubarc_refPair`, `contact_order_of_single_pocket`, and `ae_ref_no_returning_postCut`! -/
theorem ref_corridor_order {k δ_col : ℝ} {e : Side} {g : GatePair}
    (hk : flowing k) (hg : g.ordered k e)
    (t_L t_R : ℚ) (htL : 0 < (t_L : ℝ)) (htR : 0 < (t_R : ℝ)) (hδ : 0 < δ_col)
    {E_cor_m : Set HField} (hEcor_m : MeasurableSet E_cor_m)
    {f₀ : HField → ℂ → ℂ} {a₀ : HField → ℂ → ℝ} {uL_of uR_of : HField → ℝ}
    (huL_m : Measurable uL_of) (huR_m : Measurable uR_of)
    (hmap_cor_m : ∀ z ∈ H, Measurable (E_cor_m.indicator fun h =>
      let d := e.sign * g.height k
      let S_L := N62_4.uniformStageGraph ((k, refWordL k d), h)
      let S_R := N62_4.uniformStageGraph ((k, refWordR k d), shift h (-d))
      ConformalImage.mapOut (Restart.fillH (Restart.prefixSet S_L.η (t_L : ℝ).toNNReal S_R.η (t_R : ℝ).toNNReal)) z))
    (hf₀_det_tracks : ∀ h₁ h₂ : HField, h₁ ∈ E_cor_m → h₂ ∈ E_cor_m →
      (N62_4.uniformStageGraph ((k, refWordL k (e.sign * g.height k)), h₁)).track (t_L : ℝ).toNNReal =
        (N62_4.uniformStageGraph ((k, refWordL k (e.sign * g.height k)), h₂)).track (t_L : ℝ).toNNReal →
      (N62_4.uniformStageGraph ((k, refWordR k (e.sign * g.height k)), shift h₁ (-(e.sign * g.height k)))).track (t_R : ℝ).toNNReal =
        (N62_4.uniformStageGraph ((k, refWordR k (e.sign * g.height k)), shift h₂ (-(e.sign * g.height k)))).track (t_R : ℝ).toNNReal →
      EqOn (f₀ h₁) (f₀ h₂) H)
    (hEcor_geom : ∀ᵐ h ∂((refWordL k (e.sign * g.height k)).field k).restrict E_cor_m,
      let d := e.sign * g.height k
      let S_L := N62_4.uniformStageGraph ((k, refWordL k d), h)
      let S_R := N62_4.uniformStageGraph ((k, refWordR k d), shift h (-d))
      let s_L := (t_L : ℝ).toNNReal
      let s_R := (t_R : ℝ).toNNReal
      let B := Restart.fillH (Restart.prefixSet S_L.η s_L S_R.η s_R)
      let x_min := e.select g.y g.x
      let x_max := e.select g.x g.y
      ActiveCapSep S_L S_R t_L t_R ∧
      ConformalImage.IsHPHull B ∧ uL_of h < uR_of h ∧
      (∀ w ∈ H, ConformalImage.mapOut B (f₀ h w) =
        (((uR_of h - uL_of h) / (x_max - x_min) : ℝ) : ℂ) * w +
          ((uL_of h - ((uR_of h - uL_of h) / (x_max - x_min)) * x_min : ℝ) : ℂ)) ∧
      DifferentiableOn ℂ (f₀ h) H ∧ BijOn (f₀ h) H (H \ B) ∧
      Lift H (f₀ h) (a₀ h) ∧
      (∀ w ∈ H, a₀ h w = -(RLC.G8Det.Late.canonDerivLog B (f₀ h w)).im) ∧
      S_L.generated ∧ Continuous S_L.W ∧ S_L.W 0 = 0 ∧ S_L.life = ⊤ ∧
      S_L.path.Simple ∧ halfChord S_L.path ∧ MapsTo S_L.path.run (Ioo 0 1) half ∧
      S_R.generated ∧ Continuous S_R.W ∧ S_R.W 0 = 0 ∧ S_R.life = ⊤ ∧
      S_R.path.Simple ∧ halfChord S_R.path ∧ MapsTo S_R.path.run (Ioo 0 1) half ∧
      Pasted S_L.path S_R.path .right ∧ Pasted S_R.path S_L.path .left)
    (p : CorridorNestSpec g δ_col)
    {Ψ : Fld p.obsWin → Curve × Curve}
    (hΨ_ref : ∀ᵐ h ∂((refWordL k (e.sign * g.height k)).field k).restrict E_cor_m,
      let d := e.sign * g.height k
      let c_shift := e.select (-g.β * chi k) (-d - g.β * chi k)
      let S_L := N62_4.uniformStageGraph ((k, refWordL k d), h)
      let S_R := N62_4.uniformStageGraph ((k, refWordR k d), shift h (-d))
      let T_p := coordField p.obsWin (f₀ h) (a₀ h) (chi k) (shift h c_shift)
      ∃ f_ext : ℂ → ℂ, ContinuousOn f_ext Hbar ∧ EqOn f_ext (f₀ h) H ∧
        let s_L := (t_L : ℝ).toNNReal
        let s_R := (t_R : ℝ).toNNReal
        let S_x := e.select S_R S_L
        let S_y := e.select S_L S_R
        let s_x := e.select s_R s_L
        let s_y := e.select s_L s_R
        let w_x := e.select (refWordR k d) (refWordL k d)
        let w_y := e.select (refWordL k d) (refWordR k d)
        let Bx := postCutLaunch w_x S_x s_x (f₀ h) f_ext (a₀ h) g.x
        let By := postCutLaunch w_y S_y s_y (f₀ h) f_ext (a₀ h) g.y
        f_ext (g.x : ℂ) = S_x.η s_x ∧ f_ext (g.y : ℂ) = S_y.η s_y ∧
        Bx.valid p.nx.toNest ∧ By.valid p.ny.toNest ∧
        (Ψ T_p).1 = (Bx.segment p.nx.toNest (S_x.liftedFuture s_x)).map (translate g.x) ∧
        (Ψ T_p).2 = (By.segment p.ny.toNest (S_y.liftedFuture s_y)).map (translate g.y))
    (K : ℕ → Set ℂ) (hKc : ∀ n, IsClosed (K n)) :
    let d := e.sign * g.height k
    let c_shift := e.select (-g.β * chi k) (-d - g.β * chi k)
    let P_ref := (refWordL k d).field k
    let T_p : HField → Fld p.obsWin := fun h => coordField p.obsWin (f₀ h) (a₀ h) (chi k) (shift h c_shift)
    ∀ᵐ h ∂P_ref.restrict E_cor_m,
      let c := Ψ (T_p h)
      let a := boundaryPassage k g.α c.1
      let b := boundaryPassage k g.β c.2
      (∀ q ∈ a.gateContacts b, p.captures a b q →
        a.onSide b q.1 q.2 e ∧ a.signed b k q.1 q.2 e (g.height k) ∧
        a.noCommonNear b q.1 q.2 ∧
        (∀ n, ¬ a.returning q.1 (K n) ∧ ¬ b.returning q.2 (K n))) ∧
      (∀ q₁ ∈ a.gateContacts b, ∀ q₂ ∈ a.gateContacts b,
        p.captures a b q₁ → p.captures a b q₂ → (q₁.1 ≤ q₂.1 ↔ q₁.2 ≤ q₂.2)) := by
  intro d c_shift P_ref T_p
  have hd : 0 < d := hg.2.2
  have hxmin : e.select g.y g.x < e.select g.x g.y := by
    have h1 := hg.2.1; cases e <;> simp [Side.select, Side.sign] at h1 ⊢ <;> linarith
  have hnoArc := ae_noCommonSubarc_refPair hk hd
  have hnoRet := ae_ref_no_returning_postCut hk hg rfl htL htR hEcor_m huL_m huR_m hmap_cor_m hf₀_det_tracks
    (by filter_upwards [hEcor_geom, hΨ_ref] with h hp hΨ
        obtain ⟨f_ext, hfext_c, hfext_eq, hfext_x, hfext_y, -⟩ := hΨ
        refine ⟨hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.1, hp.2.2.2.2.2.1, hp.2.2.2.2.1.continuousOn,
          ⟨f_ext, hfext_c, hfext_eq, ?_, ?_⟩,
          hp.2.2.2.2.2.2.2.2.1, hp.2.2.2.2.2.2.2.2.2.1, hp.2.2.2.2.2.2.2.2.2.2.1, hp.2.2.2.2.2.2.2.2.2.2.2.1,
          hp.2.2.2.2.2.2.2.2.2.2.2.2.1, hp.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
          hp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
          hp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
          hp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
          hp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2⟩
        · cases e <;> [exact hfext_y; exact hfext_x]
        · cases e <;> [exact hfext_x; exact hfext_y])
    K hKc
  filter_upwards [hEcor_geom, hΨ_ref, ae_restrict_of_ae hnoArc, hnoRet] with h hp hΨ ⟨hnoL, hnoR⟩ hret
  obtain ⟨hact, hB_h, hu_lt, hmo_f₀, hf₀_d, hf₀_bij, ha₀_l, ha₀_eq,
    hgaL, hWL, h0L, hlL, hsaL, hhL, hintL, hgaR, hWR, h0R, hlR, hsaR, hhR, hintR, hLR, hRL⟩ := hp
  obtain ⟨f_ext, hfext_c, hfext_eq, hfext_x, hfext_y, hBx_v, hBy_v, hΨ1, hΨ2⟩ := hΨ
  let S_L := N62_4.uniformStageGraph ((k, refWordL k d), h)
  let S_R := N62_4.uniformStageGraph ((k, refWordR k d), shift h (-d))
  let s_L := (t_L : ℝ).toNNReal
  let s_R := (t_R : ℝ).toNNReal
  let S_x := e.select S_R S_L
  let S_y := e.select S_L S_R
  let s_x := e.select s_R s_L
  let s_y := e.select s_L s_R
  let a := boundaryPassage k g.α (Ψ (T_p h)).1
  let b := boundaryPassage k g.β (Ψ (T_p h)).2
  let a₀ := boundaryPassage k g.α S_x.path
  let b₀ := boundaryPassage k g.β S_y.path
  -- 1. Conformal reparameterization `τ_a, τ_b : Ico 0 1 → Ioo 0 1` transporting `(a, b)` into `(a₀, b₀)` via `f₀ h`:
  have hAaB : Restart.fillH (S_x.track s_x) ⊆ Restart.fillH (Restart.prefixSet S_L.η s_L S_R.η s_R) := by
    cases e with
    | left => exact Restart.fillH_mono (fun _ hu => Or.inr hu)
    | right => exact Restart.fillH_mono (fun _ hu => Or.inl hu)
  have hAbB : Restart.fillH (S_y.track s_y) ⊆ Restart.fillH (Restart.prefixSet S_L.η s_L S_R.η s_R) := by
    cases e with
    | left => exact Restart.fillH_mono (fun _ hu => Or.inl hu)
    | right => exact Restart.fillH_mono (fun _ hu => Or.inr hu)
  have hxab_ne : g.x ≠ g.y → f_ext (g.x : ℂ) ≠ f_ext (g.y : ℂ) := fun _ heq => by
    rw [hfext_x, hfext_y] at heq
    cases e
    · exact Set.disjoint_left.1 hact.2.2.1 ⟨eta_mem_H_of_pos hgaL hWL h0L hlL hsaL hhL hintL (Real.toNNReal_pos.2 htL),
        ⟨s_L, ⟨zero_le, le_rfl⟩, rfl⟩⟩ ⟨heq.symm ▸ eta_mem_H_of_pos hgaR hWR h0R hlR hsaR hhR hintR (Real.toNNReal_pos.2 htR),
        ⟨s_R, ⟨zero_le, le_rfl⟩, heq⟩⟩
    · exact Set.disjoint_left.1 hact.2.2.1 ⟨eta_mem_H_of_pos hgaL hWL h0L hlL hsaL hhL hintL (Real.toNNReal_pos.2 htL),
        ⟨s_L, ⟨zero_le, le_rfl⟩, rfl⟩⟩ ⟨heq ▸ eta_mem_H_of_pos hgaR hWR h0R hlR hsaR hhR hintR (Real.toNNReal_pos.2 htR),
        ⟨s_R, ⟨zero_le, le_rfl⟩, heq.symm⟩⟩
  obtain ⟨τ_a, τ_b, L_f, hτa_c, hτa_m, hτa_in, hτb_c, hτb_m, hτb_in, hLf_lift, hfa, hfb, hsec_a, hsec_b⟩ :=
    conformal_twoSlit_secant_transport (div_pos (sub_pos.2 hu_lt) (sub_pos.2 hxmin))
      hB_h hAaB hAbB hmo_f₀ hf₀_d hf₀_bij ha₀_l ha₀_eq hfext_c hfext_eq hfext_x hfext_y hxab_ne
      hBx_v hBy_v hΨ1 hΨ2
      (by cases e <;> [exact ⟨hgaR, hWR, h0R, hlR, hsaR, hhR, hintR⟩; exact ⟨hgaL, hWL, h0L, hlL, hsaL, hhL, hintL⟩])
      (by cases e <;> [exact ⟨hgaL, hWL, h0L, hlL, hsaL, hhL, hintL⟩; exact ⟨hgaR, hWR, h0R, hlR, hsaR, hhR, hintR⟩])
      (by cases e <;> [exact Real.toNNReal_pos.2 htR; exact Real.toNNReal_pos.2 htL])
      (by cases e <;> [exact Real.toNNReal_pos.2 htL; exact Real.toNNReal_pos.2 htR])
  -- 2. Global monotonic contact order and no-common-subarc on `(S_x.path, S_y.path)`!
  have hSx_simp : S_x.path.Simple := by cases e <;> [exact hsaR; exact hsaL]
  have hSx_half : halfChord S_x.path := by cases e <;> [exact hhR; exact hhL]
  have hSx_int : MapsTo S_x.path.run (Ioo 0 1) half := by cases e <;> [exact hintR; exact hintL]
  have hSy_simp : S_y.path.Simple := by cases e <;> [exact hsaL; exact hsaR]
  have hSy_half : halfChord S_y.path := by cases e <;> [exact hhL; exact hhR]
  have hSy_int : MapsTo S_y.path.run (Ioo 0 1) half := by cases e <;> [exact hintL; exact hintR]
  have hpaste_xy : Pasted S_x.path S_y.path e := by cases e <;> [exact hRL; exact hLR]
  have hnoSub_xy : ∀ v₁ v₂ : ℝ, 0 < v₁ → v₁ < v₂ → v₂ < 1 → ¬ (S_y.path.run '' Icc v₁ v₂ ⊆ S_x.path.trace) := fun v₁ v₂ hv1 hv12 hv2 hsub => by
    have hmiss : ∃ v ∈ Ioo v₁ v₂, S_y.path.run v ∉ S_x.path.trace := by
      cases e
      · exact hnoL v₁ ⟨hv1, hv12.trans hv2⟩ v₂ ⟨hv1.trans hv12, hv2⟩ hv12
      · exact hnoR v₁ ⟨hv1, hv12.trans hv2⟩ v₂ ⟨hv1.trans hv12, hv2⟩ hv12
    obtain ⟨v, hv, hnot⟩ := hmiss
    exact hnot (hsub ⟨v, ⟨hv.1.le, hv.2.le⟩, rfl⟩)
  have hord_global : ∀ s₁ t₁ s₂ t₂, s₁ ∈ Ioo (0 : ℝ) 1 → t₁ ∈ Ioo (0 : ℝ) 1 →
      s₂ ∈ Ioo (0 : ℝ) 1 → t₂ ∈ Ioo (0 : ℝ) 1 →
      S_x.path.run s₁ = S_y.path.run t₁ → S_x.path.run s₂ = S_y.path.run t₂ → (s₁ ≤ s₂ ↔ t₁ ≤ t₂) := by
    obtain ⟨p_x, hp_x, hpx_s, hpx0, hpx1⟩ := exists_single_pocket_of_interior hSx_simp hSx_half hSx_int e
    have hfol := hpaste_xy.2.2.2.1 p_x hp_x hpx_s
    have hbg := N6_6Branch.branch_geometry hp_x hSy_simp hfol
    have hbr_simp : (p_x.branch S_y.path).Simple := hbg.1
    have hbr_half : halfChord (p_x.branch S_y.path) := ⟨hbg.2.1, hbg.2.2.1, hbg.2.2.2.1⟩
    have hbr_noInt : noRealInterval (p_x.branch S_y.path) e.opp :=
      noRealInterval_of_noCommonSubarc hSx_simp hSx_half hSy_simp hSy_half hp_x hpx_s hpx0 hpx1 hfol hnoSub_xy
    exact (contact_order_of_single_pocket hSx_simp hSx_half hSy_simp hSy_half hp_x hpx_s hpx0 hpx1 hfol hbr_simp hbr_half hbr_noInt).1
  -- 3. Transfer all 5 `gateOrder` clauses back to `(a, b)` via `f₀ h`!
  refine ⟨fun q hq hcap => ?_, fun q₁ hq₁ q₂ hq₂ hcap₁ hcap₂ => ?_⟩
  · have hq1_ioo : q.1 ∈ Ioo (0 : ℝ) 1 := ⟨hq.1.1, hq.1.2.1⟩
    have hq2_ioo : q.2 ∈ Ioo (0 : ℝ) 1 := ⟨hq.2.1.1, hq.2.1.2.1⟩
    have hpt_eq : S_x.path.run (τ_a q.1) = S_y.path.run (τ_b q.2) := by
      have haH := hq.1.2.2.2 ⟨hq.1.1, le_rfl⟩
      have hbH := hq.2.1.2.2.2 ⟨hq.2.1.1, le_rfl⟩
      have h1 : a₀.pos (τ_a q.1) = b₀.pos (τ_b q.2) := by
        rw [← hfa q.1 hq1_ioo, ← hfb q.2 hq2_ioo, hq.2.2]
      have hfin_x : S_x.path.run (τ_a q.1) ≠ pole := fun hp' => by
        obtain ⟨z, _, hz⟩ := hSx_int (hτa_in ⟨hq.1.1.le, hq.1.2.1⟩); rw [hp'] at hz; exact OnePoint.coe_ne_infty z hz
      have hfin_y : S_y.path.run (τ_b q.2) ≠ pole := fun hp' => by
        obtain ⟨z, _, hz⟩ := hSy_int (hτb_in ⟨hq.2.1.1.le, hq.2.1.2.1⟩); rw [hp'] at hz; exact OnePoint.coe_ne_infty z hz
      rw [← N74_1Full.pt_value hfin_x, ← N74_1Full.pt_value hfin_y]; exact congrArg pt h1
    have hps := pasted_onSide_and_signed (k := k) (θ₁ := g.α) (θ₂ := g.β)
      (hτa_in ⟨hq.1.1.le, hq.1.2.1⟩) (hτb_in ⟨hq.2.1.1.le, hq.2.1.2.1⟩)
      hSx_simp hSx_half hSx_int hSy_simp hSy_half hSy_int hpaste_xy hpt_eq hord_global hnoSub_xy
    have hheight_eq : (g.α - g.β) * chi k = g.height k := rfl
    rw [hheight_eq] at hps
    -- Conformal pullback of `onSide` and `signed` along `(f₀ h, L_f)` via `sector_diff_invariant`!
    have ⟨honSide, hsigned⟩ :=
      pullback_onSide_and_signed_of_conformal hB_h.isOpen hf₀_d hf₀_bij hLf_lift
        (continuousAt_boundaryPassage_pos hq1_ioo (by
          -- `a.pos` is continuous on `Ioo 0 1` since `a.pos u = value ((Ψ (T_p h)).1.run u) ∈ H`!
          have hfin : (Ψ (T_p h)).1.run q.1 ≠ pole := fun hp' => by
            have := hq.1.2.2.2 ⟨hq.1.1, le_rfl⟩; simp [a, boundaryPassage, hp', H] at this
          exact hfin))
        hτa_c hτa_m hτa_in hτb_c hτb_m hτb_in rfl rfl
        hfa hfb hsec_a hsec_b hq hps.1 hps.2
    -- `noCommonNear`: follows from `hnoSub_xy` + injectivity of `f₀ h` on `H`!
    have hnoNear : a.noCommonNear b q.1 q.2 := by
      intro ε hε hsub
      let v₁ := max (q.2 / 2) (q.2 - ε / 2)
      let v₂ := min ((q.2 + 1) / 2) (q.2 + ε / 2)
      have hv1 : 0 < v₁ := lt_of_lt_of_le (half_pos hq2_ioo.1) (le_max_left _ _)
      have hv12 : v₁ < v₂ := lt_min (max_lt (by linarith [hq2_ioo.1]) (by linarith)) (max_lt (by linarith [hq2_ioo.2]) (by linarith))
      have hv2 : v₂ < 1 := lt_of_le_of_lt (min_le_left _ _) (by linarith [hq2_ioo.2])
      have hτv1 : 0 < τ_b v₁ := (hτb_in ⟨hv1.le, hv12.trans hv2⟩).1
      have hτv12 : τ_b v₁ < τ_b v₂ := hτb_m ⟨hv1.le, hv12.trans hv2⟩ ⟨(hv1.trans hv12).le, hv2⟩ hv12
      have hτv2 : τ_b v₂ < 1 := (hτb_in ⟨(hv1.trans hv12).le, hv2⟩).2
      refine hnoSub_xy (τ_b v₁) (τ_b v₂) hτv1 hτv12 hτv2 ?_
      rintro _ ⟨w, hw, rfl⟩
      obtain ⟨v, hv_icc, rfl⟩ := intermediate_value_Icc hv12.le (hτb_c.mono (fun t ht => ⟨hv1.le.trans ht.1, ht.2.trans_lt hv2⟩)) hw
      have hvb : |v - q.2| < ε := abs_lt.2 ⟨by linarith [hv_icc.1, le_max_right (q.2 / 2) (q.2 - ε / 2)],
        by linarith [hv_icc.2, min_le_right ((q.2 + 1) / 2) (q.2 + ε / 2)]⟩
      obtain ⟨u, hu_b, hu_eq⟩ := hsub v ⟨hv1.trans_le hv_icc.1, hv_icc.2.trans_lt hv2⟩ hvb
      refine ⟨τ_a u, ⟨(hτa_in ⟨hu_b.1.le, hu_b.2⟩).1.le, (hτa_in ⟨hu_b.1.le, hu_b.2⟩).2.le⟩, ?_⟩
      have h1 : a₀.pos (τ_a u) = b₀.pos (τ_b v) := by
        rw [← hfa u hu_b, ← hfb v ⟨hv1.trans_le hv_icc.1, hv_icc.2.trans_lt hv2⟩, hu_eq]
      have hfin_x : S_x.path.run (τ_a u) ≠ pole := fun hp' => by
        obtain ⟨z, _, hz⟩ := hSx_int (hτa_in ⟨hu_b.1.le, hu_b.2⟩); rw [hp'] at hz; exact OnePoint.coe_ne_infty z hz
      have hfin_y : S_y.path.run (τ_b v) ≠ pole := fun hp' => by
        obtain ⟨z, _, hz⟩ := hSy_int (hτb_in ⟨(hv1.trans_le hv_icc.1).le, hv_icc.2.trans_lt hv2⟩); rw [hp'] at hz; exact OnePoint.coe_ne_infty z hz
      rw [← N74_1Full.pt_value hfin_x, ← N74_1Full.pt_value hfin_y]; exact congrArg pt h1
    -- `¬ a.returning q.1 (K n) ∧ ¬ b.returning q.2 (K n)` from `hret`!
    have hnot_ret : ∀ n, ¬ a.returning q.1 (K n) ∧ ¬ b.returning q.2 (K n) := fun n => by
      have haH : a.pos q.1 ∈ H := hq.1.2.2.2 ⟨hq.1.1, le_rfl⟩
      have hnotB : value (S_x.path.run (τ_a q.1)) ∉ Restart.fillH (Restart.prefixSet S_L.η s_L S_R.η s_R) := by
        change a₀.pos (τ_a q.1) ∉ _; rw [← hfa q.1 hq1_ioo]; exact (hf₀_bij.mapsTo haH).2
      have hret_n : ¬ (boundaryPassage k 0 S_x.path).returning (τ_a q.1) (f₀ h '' (K n ∩ H)) ∧
          ¬ (boundaryPassage k 0 S_y.path).returning (τ_b q.2) (f₀ h '' (K n ∩ H)) := by
        cases e
        · have := hret n (τ_b q.2) (τ_a q.1) (hτb_in ⟨hq.2.1.1.le, hq.2.1.2.1⟩) (hτa_in ⟨hq.1.1.le, hq.1.2.1⟩)
            hpt_eq.symm (by rwa [hpt_eq])
          exact ⟨this.2, this.1⟩
        · exact hret n (τ_a q.1) (τ_b q.2) (hτa_in ⟨hq.1.1.le, hq.1.2.1⟩) (hτb_in ⟨hq.2.1.1.le, hq.2.1.2.1⟩) hpt_eq hnotB
      refine ⟨fun hr => hret_n.1 ?_, fun hr => hret_n.2 ?_⟩
      · refine ⟨by change a₀.pos (τ_a q.1) ∈ _; rw [← hfa q.1 hq1_ioo]; exact ⟨a.pos q.1, ⟨hr.1, haH⟩, rfl⟩, ?_⟩
        obtain ⟨l, hl, hsub⟩ := mem_nhdsLT_iff_exists_Ioo_subset.1 hr.2
        refine mem_nhdsLT_iff_exists_Ioo_subset.2 ⟨τ_a (max 0 l),
          hτa_m ⟨le_max_left _ _, (max_lt hq.1.1 hl).trans hq.1.2.1⟩ ⟨hq.1.1.le, hq.1.2.1⟩ (max_lt hq.1.1 hl), fun t ht ⟨z, ⟨hzK, hzH⟩, hzeq⟩ => ?_⟩
        obtain ⟨u, hu_icc, rfl⟩ := intermediate_value_Icc (max_lt hq.1.1 hl).le
          (hτa_c.mono fun s hs => ⟨(le_max_left _ _).trans hs.1, hs.2.trans_lt hq.1.2.1⟩) ⟨ht.1.le, ht.2.le⟩
        have hu_lt : u < q.1 := lt_of_le_of_ne hu_icc.2 fun hEq => ht.2.ne (hEq ▸ rfl)
        have hu_gt : max 0 l < u := lt_of_le_of_ne hu_icc.1 fun hEq => ht.1.ne (hEq ▸ rfl)
        have huH : a.pos u ∈ H := hq.1.2.2.2 ⟨(le_max_left _ _).trans_lt hu_gt, hu_lt.le⟩
        have hza : z = a.pos u := hf₀_bij.injOn hzH huH (hzeq.trans (hfa u ⟨(le_max_left _ _).trans_lt hu_gt, hu_lt.trans hq.1.2.1⟩).symm)
        exact hsub ⟨(le_max_right _ _).trans_lt hu_gt, hu_lt⟩ (hza ▸ hzK)
      · refine ⟨by change b₀.pos (τ_b q.2) ∈ _; rw [← hfb q.2 hq2_ioo]; exact ⟨b.pos q.2, ⟨hr.1, hq.2.1.2.2.2 ⟨hq.2.1.1, le_rfl⟩⟩, rfl⟩, ?_⟩
        obtain ⟨l, hl, hsub⟩ := mem_nhdsLT_iff_exists_Ioo_subset.1 hr.2
        refine mem_nhdsLT_iff_exists_Ioo_subset.2 ⟨τ_b (max 0 l),
          hτb_m ⟨le_max_left _ _, (max_lt hq.2.1.1 hl).trans hq.2.1.2.1⟩ ⟨hq.2.1.1.le, hq.2.1.2.1⟩ (max_lt hq.2.1.1 hl), fun t ht ⟨z, ⟨hzK, hzH⟩, hzeq⟩ => ?_⟩
        obtain ⟨v, hv_icc, rfl⟩ := intermediate_value_Icc (max_lt hq.2.1.1 hl).le
          (hτb_c.mono fun s hs => ⟨(le_max_left _ _).trans hs.1, hs.2.trans_lt hq.2.1.2.1⟩) ⟨ht.1.le, ht.2.le⟩
        have hv_lt : v < q.2 := lt_of_le_of_ne hv_icc.2 fun hEq => ht.2.ne (hEq ▸ rfl)
        have hv_gt : max 0 l < v := lt_of_le_of_ne hv_icc.1 fun hEq => ht.1.ne (hEq ▸ rfl)
        have hvH : b.pos v ∈ H := hq.2.1.2.2.2 ⟨(le_max_left _ _).trans_lt hv_gt, hv_lt.le⟩
        have hzb : z = b.pos v := hf₀_bij.injOn hzH hvH (hzeq.trans (hfb v ⟨(le_max_left _ _).trans_lt hv_gt, hv_lt.trans hq.2.1.2.1⟩).symm)
        exact hsub ⟨(le_max_right _ _).trans_lt hv_gt, hv_lt⟩ (hzb ▸ hzK)
    exact ⟨honSide, hsigned, hnoNear, hnot_ret⟩
  · -- Monotonic contact order `q₁.1 ≤ q₂.1 ↔ q₁.2 ≤ q₂.2` via `hord_global` + strict monotonicity of `τ_a, τ_b`!
    have hpt1 : S_x.path.run (τ_a q₁.1) = S_y.path.run (τ_b q₁.2) := by
      have h1 : a₀.pos (τ_a q₁.1) = b₀.pos (τ_b q₁.2) := by
        rw [← hfa q₁.1 ⟨hq₁.1.1, hq₁.1.2.1⟩, ← hfb q₁.2 ⟨hq₁.2.1.1, hq₁.2.1.2.1⟩, hq₁.2.2]
      have hfx : S_x.path.run (τ_a q₁.1) ≠ pole := fun hp' => by obtain ⟨z, _, hz⟩ := hSx_int (hτa_in ⟨hq₁.1.1.le, hq₁.1.2.1⟩); rw [hp'] at hz; exact OnePoint.coe_ne_infty z hz
      have hfy : S_y.path.run (τ_b q₁.2) ≠ pole := fun hp' => by obtain ⟨z, _, hz⟩ := hSy_int (hτb_in ⟨hq₁.2.1.1.le, hq₁.2.1.2.1⟩); rw [hp'] at hz; exact OnePoint.coe_ne_infty z hz
      rw [← N74_1Full.pt_value hfx, ← N74_1Full.pt_value hfy]; exact congrArg pt h1
    have hpt2 : S_x.path.run (τ_a q₂.1) = S_y.path.run (τ_b q₂.2) := by
      have h1 : a₀.pos (τ_a q₂.1) = b₀.pos (τ_b q₂.2) := by
        rw [← hfa q₂.1 ⟨hq₂.1.1, hq₂.1.2.1⟩, ← hfb q₂.2 ⟨hq₂.2.1.1, hq₂.2.1.2.1⟩, hq₂.2.2]
      have hfx : S_x.path.run (τ_a q₂.1) ≠ pole := fun hp' => by obtain ⟨z, _, hz⟩ := hSx_int (hτa_in ⟨hq₂.1.1.le, hq₂.1.2.1⟩); rw [hp'] at hz; exact OnePoint.coe_ne_infty z hz
      have hfy : S_y.path.run (τ_b q₂.2) ≠ pole := fun hp' => by obtain ⟨z, _, hz⟩ := hSy_int (hτb_in ⟨hq₂.2.1.1.le, hq₂.2.1.2.1⟩); rw [hp'] at hz; exact OnePoint.coe_ne_infty z hz
      rw [← N74_1Full.pt_value hfx, ← N74_1Full.pt_value hfy]; exact congrArg pt h1
    rw [← hτa_m.le_iff_le ⟨hq₁.1.1.le, hq₁.1.2.1⟩ ⟨hq₂.1.1.le, hq₂.1.2.1⟩,
        ← hτb_m.le_iff_le ⟨hq₁.2.1.1.le, hq₁.2.1.2.1⟩ ⟨hq₂.2.1.1.le, hq₂.2.1.2.1⟩]
    exact hord_global (τ_a q₁.1) (τ_b q₁.2) (τ_a q₂.1) (τ_b q₂.2)
      (hτa_in ⟨hq₁.1.1.le, hq₁.1.2.1⟩) (hτb_in ⟨hq₁.2.1.1.le, hq₁.2.1.2.1⟩)
      (hτa_in ⟨hq₂.1.1.le, hq₂.1.2.1⟩) (hτb_in ⟨hq₂.2.1.1.le, hq₂.2.1.2.1⟩) hpt1 hpt2

end IGBlueprint.Lib.N27_4
